import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosureMarking
import Canon.Other.Proofs.Lemmas.Knot.Tangle.FramedMotion

/-!
# The framing of a closed-up framed motion

A framing of a motion is carried into the disc by the chart of the slab; on the mirrored halves
and on the rim it is the vertical. At every time the moving link is framed, and in the disc it
turns as the framing of the tangle does.
-/

noncomputable section

open scoped ContDiff Real
open Set Filter Topology Complex Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Two loops that lie in the same quadrant or on the same half axis at every time wind equally. -/
lemma HasLogShift.of_signs {f g : ℝ → ℂ} {k : ℤ} (h : HasLogShift f k) (hf : Continuous f)
    (hg : Continuous g) (hfp : Periodic f 1) (hgp : Periodic g 1)
    (hs : ∀ t, ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ g t = ⟨p * (f t).re, q * (f t).im⟩) :
    HasLogShift g k := by
  have h0 : ∀ t, f t ≠ 0 := fun t => by
    obtain ⟨θ, -, e, -⟩ := h
    exact e t ▸ exp_ne_zero _
  set σ : ℝ → ℝ := Real.smoothTransition
  have key := hasLogShift_of_homotopy (F := fun u t => ((1 - σ u : ℝ) : ℂ) * f t + (σ u : ℂ) * g t)
    ?_ (fun u t => by simp only [hfp t, hgp t]) ?_ (a := 0) (k := k) (by simpa [σ] using h) 1
  · simpa [σ] using key
  · exact ((continuous_ofReal.comp ((continuous_const.sub
      Real.smoothTransition.continuous).comp continuous_fst)).mul (hf.comp continuous_snd)).add
      ((continuous_ofReal.comp (Real.smoothTransition.continuous.comp continuous_fst)).mul
        (hg.comp continuous_snd))
  · intro u t e
    obtain ⟨p, q, hp, hq, hgt⟩ := hs t
    have e0 := congrArg Complex.re e
    have e1 := congrArg Complex.im e
    simp [hgt] at e0 e1
    have hσ := Real.smoothTransition.nonneg u
    have hσ' := Real.smoothTransition.le_one u
    have hpos : ∀ r > 0, 0 < 1 - σ u + σ u * r := fun r hr => by
      rcases hσ.eq_or_lt with h | h
      · simp [σ, ← h]
      · nlinarith [mul_pos h hr]
    refine h0 t (Complex.ext ?_ ?_)
    · exact (mul_eq_zero.1 (show (1 - σ u + σ u * p) * (f t).re = 0 by
        linear_combination e0)).resolve_left (hpos p hp).ne'
    · exact (mul_eq_zero.1 (show (1 - σ u + σ u * q) * (f t).im = 0 by
        linear_combination e1)).resolve_left (hpos q hq).ne'

/-- The differential of the map that carries the slab into the disc, eye above. -/
def slabLift (R : ℝ) (p : ℝ × ℝ) (w : E) : E :=
  !₂[(fderiv ℝ (slabChart R) p (frontProjection w)).1,
    (fderiv ℝ (slabChart R) p (frontProjection w)).2, -w 1]

@[simp] lemma slabLift_sightVector (R : ℝ) (p : ℝ × ℝ) :
    slabLift R p sightVector = !₂[0, 0, 1] := by
  simp [slabLift, sightVector, frontProjection_apply, Prod.mk_zero_zero]

/-- The differential multiplies both normal coordinates of the front projection by positive
numbers, also after a change of speed. -/
lemma exists_shadowNormalCoord_slabLift {R : ℝ} {p : ℝ × ℝ} (hp : -R < p.1) {a : ℝ} (ha : 0 < a)
    {v : E} (hv : frontProjection v ≠ 0) (w : E) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ shadowNormalCoord (a • slabLift R p v) (slabLift R p w) =
      ⟨r * (frontNormalCoord v w).re, s * (frontNormalCoord v w).im⟩ := by
  obtain ⟨c, d, hcd, hJ⟩ := exists_fderiv_slabChart hp
  have hP : 0 < v 0 ^ 2 + v 2 ^ 2 := by
    by_contra hc
    refine hv (Prod.ext ?_ ?_) <;> simp [frontProjection_apply] <;>
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
  refine ⟨a * (c ^ 2 + d ^ 2) * (v 0 ^ 2 + v 2 ^ 2),
    a ^ 2 * (c ^ 2 + d ^ 2) * (v 0 ^ 2 + v 2 ^ 2), by positivity, by positivity, ?_⟩
  apply Complex.ext
  · simp [slabLift, hJ, frontNormalCoord, frontProjection_apply, -ofReal_pow, -ofReal_add,
      div_ofReal_re]
    field_simp
    ring
  · simp [slabLift, hJ, frontNormalCoord, frontProjection_apply, -ofReal_pow, -ofReal_add,
      div_ofReal_im]
    field_simp
    ring

lemma slabLift_ne_smul {R : ℝ} {p : ℝ × ℝ} (hp : -R < p.1) {v w : E} (a : ℝ)
    (h : ∀ c : ℝ, w ≠ c • v) (c : ℝ) : slabLift R p w ≠ c • (a • slabLift R p v) := by
  intro e
  have e0 := congrArg (fun x : E => x 0) e
  have e1 := congrArg (fun x : E => x 1) e
  have e2 := congrArg (fun x : E => x 2) e
  simp [slabLift] at e0 e1 e2
  have hf : frontProjection w = (c * a) • frontProjection v := by
    refine injective_fderiv_slabChart hp ?_
    rw [map_smul]
    ext <;> simp [e0, e1] <;> ring
  refine h (c * a) ?_
  ext j
  have f0 := congrArg Prod.fst hf
  have f1 := congrArg Prod.snd hf
  simp [frontProjection_apply] at f0 f1
  fin_cases j <;> simp [f0, f1]
  linear_combination e2

namespace Tangle.Motion

variable {n m : ℕ} {T : Tangle n m} (G : T.Motion) (W : T.Component → ℝ × ℝ → E)

/-- The framing of the closed-up motion. -/
def closureField : Option T.Component → ℝ × ℝ → E
  | some (.inl i), w =>
    if Int.fract w.2 ≤ 1 / 2 then
      slabLift G.closureRange (G.plane (.inl i) (squeezeTime w.1, 2 * Int.fract w.2))
        (W (.inl i) (squeezeTime w.1, 2 * Int.fract w.2))
    else !₂[0, 0, 1]
  | some (.inr i), w => slabLift G.closureRange (G.plane (.inr i) (squeezeTime w.1, w.2))
      (W (.inr i) (squeezeTime w.1, w.2))
  | none, _ => !₂[0, 0, 1]

variable {G W} {η : ℝ} {v : Fin T.numArcs × Fin 2 → ℝ}

lemma contDiffAt_slabLift {f : ℝ × ℝ → ℝ × ℝ} {g : ℝ × ℝ → E} {z : ℝ × ℝ} {R : ℝ}
    (hz : -R < (f z).1) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiffAt ℝ ∞ (fun w => slabLift R (f w) (g w)) z := by
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ (slabChart R)) (f z) :=
    (contDiffAt_slabChart hz).fderiv_right (by simp)
  have h := (hD.comp z hf.contDiffAt).clm_apply (frontProjection.contDiff.comp hg).contDiffAt
  refine (contDiffAt_piLp 2).2 fun j => ?_
  fin_cases j
  exacts [h.fst, h.snd, (contDiff_euclidean.1 hg 1).neg.contDiffAt]

/-- Round an end the framing of the closed-up motion is the vertical. -/
lemma IsFramed.closureField_eventuallyEq_seam (hW : G.IsFramed η W) (hη : 0 < η) (hη' : η ≤ 1 / 2)
    (i : Fin T.numArcs) (b : Fin 2) (τ t : ℝ) (ht : Int.fract t = ((b : ℕ) : ℝ) / 2) :
    ∀ᶠ w in 𝓝 (τ, t), G.closureField W (some (.inl i)) w = !₂[0, 0, 1] := by
  have h0 : 2 * (t - ⌊t⌋) - ((b : ℕ) : ℝ) = 0 := by
    rw [Int.self_sub_floor, ht]; ring
  filter_upwards [((((continuous_snd.sub continuous_const).const_mul 2).sub
    continuous_const).abs.continuousAt (x := ((τ, t) : ℝ × ℝ))).eventually_lt continuousAt_const
      (show |2 * (t - ⌊t⌋) - ((b : ℕ) : ℝ)| < η by rw [h0]; simpa using hη)] with w hw
  simp only [Pi.sub_apply] at hw
  simp only [closureField]
  split_ifs with hle
  · rw [(hW.member _ (squeezeTime_mem w.1)).end_eq i b (2 * Int.fract w.2) ?_, slabLift_sightVector]
    rw [abs_lt] at hw ⊢
    have hf := Int.fract_nonneg w.2
    have hk : Int.fract w.2 = w.2 - ⌊t⌋ := by
      refine Int.fract_eq_iff.2 ⟨?_, ?_, ⌊t⌋, by ring⟩
      · by_contra hlt
        have hk : Int.fract w.2 = w.2 - ⌊t⌋ + 1 := Int.fract_eq_iff.2
          ⟨by fin_cases b <;> simp at hw <;> linarith [hw.1, hw.2],
            by linarith, ⌊t⌋ - 1, by push_cast; ring⟩
        fin_cases b <;> simp at hw <;> linarith [hw.1, hw.2]
      · fin_cases b <;> simp at hw <;> linarith [hw.1, hw.2]
    rw [hk]
    exact hw
  · rfl

/-- The framing of the closed-up motion is smooth. -/
theorem IsFramed.contDiff_closureField (hW : G.IsFramed η W) (hη : 0 < η) (hη' : η ≤ 1 / 2)
    (q : Option T.Component) : ContDiff ℝ ∞ (G.closureField W q) := by
  rcases q with _ | i | i
  · exact contDiff_const
  · refine contDiff_iff_contDiffAt.2 fun ⟨τ, t⟩ => ?_
    rcases fract_cases t with ⟨b, hb⟩ | ⟨h₀, h₁⟩ | h
    · exact contDiffAt_const.congr_of_eventuallyEq
        (hW.closureField_eventuallyEq_seam hη hη' i b τ t hb)
    · have hs : 2 * (t - ⌊t⌋) ∈ Icc (0 : ℝ) 1 :=
        ⟨by rw [Int.self_sub_floor]; linarith, by rw [Int.self_sub_floor]; linarith⟩
      have hin : ContDiff ℝ ∞ fun w : ℝ × ℝ => (squeezeTime w.1, 2 * (w.2 - (⌊t⌋ : ℝ))) :=
        (contDiff_squeezeTime.comp contDiff_fst).prodMk
          (contDiff_const.mul (contDiff_snd.sub contDiff_const))
      have hf : ContDiff ℝ ∞ fun w : ℝ × ℝ =>
          G.plane (.inl i) (squeezeTime w.1, 2 * (w.2 - (⌊t⌋ : ℝ))) :=
        (G.contDiff_plane (.inl i)).comp hin
      have hg : ContDiff ℝ ∞ fun w : ℝ × ℝ =>
          W (.inl i) (squeezeTime w.1, 2 * (w.2 - (⌊t⌋ : ℝ))) :=
        (hW.contDiff (.inl i)).comp hin
      refine (contDiffAt_slabLift (z := (τ, t)) (R := G.closureRange)
        (G.neg_closureRange_lt (squeezeTime_mem τ) (.inl i) hs) hf hg).congr_of_eventuallyEq ?_
      filter_upwards [((by fun_prop : Continuous fun w : ℝ × ℝ => w.2 - (⌊t⌋ : ℝ)).continuousAt
        (x := (τ, t))).eventually_mem (Ioo_mem_nhds (show (0 : ℝ) < t - ⌊t⌋ from h₀)
          (show t - ⌊t⌋ < 1 / 2 from h₁))] with w hw
      have e : Int.fract w.2 = w.2 - ⌊t⌋ :=
        Int.fract_eq_iff.2 ⟨hw.1.le, by linarith [hw.2], ⌊t⌋, by ring⟩
      simp only [closureField, e, if_pos hw.2.le]
    · refine (contDiffAt_const (c := (!₂[0, 0, 1] : E))).congr_of_eventuallyEq ?_
      filter_upwards [((by fun_prop : Continuous fun w : ℝ × ℝ => w.2 - (⌊t⌋ : ℝ)).continuousAt
        (x := (τ, t))).eventually_mem (Ioo_mem_nhds (show (1 / 2 : ℝ) < t - ⌊t⌋ from h)
          (show t - ⌊t⌋ < 1 from Int.fract_lt_one t))] with w hw
      have e : Int.fract w.2 = w.2 - ⌊t⌋ :=
        Int.fract_eq_iff.2 ⟨by linarith [hw.1], hw.2, ⌊t⌋, by ring⟩
      simp only [closureField, e, if_neg (not_le.2 hw.1)]
  · refine contDiff_iff_contDiffAt.2 fun ⟨τ, t⟩ => ?_
    have hin : ContDiff ℝ ∞ fun w : ℝ × ℝ => (squeezeTime w.1, w.2) :=
      (contDiff_squeezeTime.comp contDiff_fst).prodMk contDiff_snd
    have hf : ContDiff ℝ ∞ fun w : ℝ × ℝ => G.plane (.inr i) (squeezeTime w.1, w.2) :=
      (G.contDiff_plane (.inr i)).comp hin
    have hg : ContDiff ℝ ∞ fun w : ℝ × ℝ => W (.inr i) (squeezeTime w.1, w.2) :=
      (hW.contDiff (.inr i)).comp hin
    exact contDiffAt_slabLift (z := (τ, t)) (R := G.closureRange)
      (G.neg_closureRange_lt (squeezeTime_mem τ) (.inr i) (mem_univ t)) hf hg

/-- The velocity of a closed-up component in the disc, away from the ends. -/
lemma deriv_link_upper (hG : G.IsStraight η v) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    {c : T.Component} {t s : ℝ} (h : IsUpperParam c t s)
    (hint : ∀ i, c = .inl i → s ∈ Ioo (0 : ℝ) 1) :
    deriv (((closureFamily hG).link hτ).curve (T.closureIndex (some c))) t =
      upperSpeed c • slabLift G.closureRange (G.plane c (squeezeTime τ, s))
        (deriv (fun x => G.curve c (squeezeTime τ, x)) s) := by
  set L := (closureFamily hG).link hτ
  have hp := (G.closure_jet h hint (τ := τ)).1
  have hd := ((L.smooth (T.closureIndex (some c))).differentiable (by simp) t).hasDerivAt
  have hd2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
  have hsh : deriv (L.shadow (T.closureIndex (some c))) t =
      partialParam (G.closurePlane (some c)) (τ, t) :=
    (CurveFamily.deriv_link_shadow (F := closureFamily hG) hτ _ t).trans (by simp)
  replace hsh := ((L.deriv_shadow _ t).symm.trans hsh).trans hp
  rw [map_smul] at hsh
  have hplane : partialParam (G.plane c) (squeezeTime τ, s) =
      frontProjection (deriv (fun x => G.curve c (squeezeTime τ, x)) s) :=
    G.partialParam_plane _ _ _
  rw [hplane] at hsh
  obtain ⟨k, hsk, hev⟩ := h.eventuallyEq (G := G) hint τ
  have hin : HasDerivAt (fun x : ℝ => upperSpeed c * (x - k)) (upperSpeed c) t := by
    simpa using ((hasDerivAt_id t).sub_const (k : ℝ)).const_mul (upperSpeed c)
  have hc : ContDiff ℝ ∞ fun x => G.curve c (squeezeTime τ, x) := G.contDiff_apply c _
  have hy := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
    (((hc.differentiable (by simp) (upperSpeed c * (t - k))).hasDerivAt).scomp t hin)).neg
  have e2 : deriv (L.curve (T.closureIndex (some c))) t 2 =
      -(upperSpeed c * deriv (fun x => G.curve c (squeezeTime τ, x)) s 1) := by
    refine hd2.unique ((hy.congr_of_eventuallyEq ?_).congr_deriv (by simp [← hsk]))
    filter_upwards [((continuous_const.prodMk continuous_id).tendsto t).eventually hev] with x hx
    show L.curve (T.closureIndex (some c)) x 2 = _
    rw [CurveFamily.link_height]
    simpa [closureFamily] using hx.2
  ext j
  fin_cases j
  · simpa [slabLift] using congrArg Prod.fst hsh
  · simpa [slabLift] using congrArg Prod.snd hsh
  · simpa [slabLift] using e2

variable {hG : G.IsStraight η v}

/-- Where the shadow is immersed the vertical is not tangent. -/
lemma vertical_ne_smul_link {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {q : Option T.Component} {t : ℝ}
    (h : partialParam (G.closurePlane q) (τ, t) ≠ 0) (a : ℝ) :
    (!₂[0, 0, 1] : E) ≠ a • deriv (((closureFamily hG).link hτ).curve (T.closureIndex q)) t := by
  intro e
  have hsh := CurveFamily.deriv_link_shadow (F := closureFamily hG) hτ (T.closureIndex q) t
  replace hsh := (Link.deriv_shadow _ _ t).symm.trans hsh
  simp only [Equiv.symm_apply_apply] at hsh
  refine h (hsh.symm.trans (Prod.ext ?_ ?_))
  all_goals
    rcases eq_or_ne a 0 with rfl | ha
    · simpa using congrArg (fun x : E => x 2) e
  · simpa [ha] using congrArg (fun x : E => x 0) e
  · simpa [ha] using congrArg (fun x : E => x 1) e

/-- Seams and mirrored halves are immersed over a generic initial position. -/
lemma partialParam_closure_ne_zero (hG : G.IsStraight η v)
    (h₀ : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, frontProjection (deriv (fun x => G.curve c (0, x)) t) ≠ 0)
    (i : Fin T.numArcs) (τ t : ℝ) (ht : ¬ (0 < Int.fract t ∧ Int.fract t < 1 / 2)) :
    partialParam (G.closurePlane (some (.inl i))) (τ, t) ≠ 0 := by
  rcases fract_cases t with ⟨b, hb⟩ | h | h
  · intro h0
    rw [hG.partialParam_closure_seam i b τ t hb] at h0
    have := injective_fderiv_slabChart (p := (tangleBoundaryPoint (T.endpoint (i, b)) 0,
      tangleBoundaryPoint (T.endpoint (i, b)) 2)) (seamLine_range (G := G) v i b 0)
      (h0.trans (map_zero _).symm)
    simp [hG.velocity_ne] at this
  · exact absurd h ht
  · have hmem : 2 - 2 * Int.fract t ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [Int.fract_lt_one t], by linarith⟩
    intro h0
    rw [(G.partialParam_closure_lower i τ t h).1] at h0
    have := injective_fderiv_slabChart
      (p := reflectFace (G.plane (.inl i) (0, 2 - 2 * Int.fract t)))
      (G.neg_closureRange_lt ⟨le_rfl, zero_le_one⟩ (.inl i) hmem) (h0.trans (map_zero _).symm)
    simp [Prod.ext_iff] at this
    exact h₀ (.inl i) _ hmem ((G.partialParam_plane _ _ _).symm.trans (Prod.ext this.1 this.2))

/-- At every time the closed-up link is framed. -/
theorem IsFramed.isFraming_closureField (hW : G.IsFramed η W) (hG : G.IsStraight η v)
    (h₀ : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, frontProjection (deriv (fun x => G.curve c (0, x)) t) ≠ 0)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (q : Option T.Component) :
    IsFraming (((closureFamily hG).link hτ).curve (T.closureIndex q))
      fun t => G.closureField W q (τ, t) := by
  have hη' : η ≤ 1 / 2 := by linarith [hG.lt]
  have hM := hW.member _ (squeezeTime_mem τ)
  refine ⟨(hW.contDiff_closureField hG.pos hη' q).comp (contDiff_const.prodMk contDiff_id),
    fun t => ?_, fun t a => ?_⟩
  · rcases q with _ | i | i
    · rfl
    · simp [closureField, Int.fract_add_one]
    · have hc := G.circle_add_int (squeezeTime_mem τ) i t 1
      have hw := hM.periodic i t
      push_cast at hc
      simp only [closureField, hw, plane, hc]
  have hupper : ∀ c s, IsUpperParam c t s → (∀ i, c = .inl i → s ∈ Ioo (0 : ℝ) 1) →
      ∀ k : ℝ, slabLift G.closureRange (G.plane c (squeezeTime τ, s)) (W c (squeezeTime τ, s)) ≠
        k • deriv (((closureFamily hG).link hτ).curve (T.closureIndex (some c))) t :=
    fun c s hs hint k => by
      rw [deriv_link_upper hG hτ hs hint]
      exact slabLift_ne_smul (G.neg_closureRange_lt (squeezeTime_mem τ) c
        (T.Icc_subset_paramSet _ hs.mem)) _ (hM.ne_smul c s hs.mem) k
  rcases q with _ | i | i
  · refine vertical_ne_smul_link hτ (fun h0 => ?_) a
    rcases hG.immersed_closure none τ t with h | h
    · exact h h0
    · exact h (by simp [partialParam, show G.closureHeight none = fun _ => G.closureRange from rfl])
  · by_cases hin : 0 < Int.fract t ∧ Int.fract t < 1 / 2
    · show G.closureField W _ (τ, t) ≠ _
      simp only [closureField]
      rw [if_pos hin.2.le]
      exact hupper (.inl i) _ ⟨hin.2.le, rfl⟩
        (fun j _ => ⟨by linarith [hin.1], by linarith [hin.2]⟩) a
    · have hv : G.closureField W (some (.inl i)) (τ, t) = !₂[0, 0, 1] := by
        rcases fract_cases t with ⟨b, hb⟩ | h | h
        · exact (hW.closureField_eventuallyEq_seam hG.pos hη' i b τ t hb).self_of_nhds
        · exact absurd h hin
        · simp only [closureField]
          rw [if_neg (not_le.2 h)]
      show G.closureField W _ (τ, t) ≠ _
      rw [hv]
      exact vertical_ne_smul_link hτ (partialParam_closure_ne_zero hG h₀ i τ t hin) a
  · have hs : IsUpperParam (T := T) (.inr i) t (Int.fract t) :=
      ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, -⌊t⌋, by
        rw [Int.fract, Int.cast_neg, sub_eq_add_neg]⟩
    have hf : G.closureField W (some (.inr i)) (τ, t) = slabLift G.closureRange
        (G.plane (.inr i) (squeezeTime τ, Int.fract t))
        (W (.inr i) (squeezeTime τ, Int.fract t)) := by
      have hc := G.circle_add_int (squeezeTime_mem τ) i (Int.fract t) ⌊t⌋
      have hw := (hM.periodic i).int_mul ⌊t⌋ (Int.fract t)
      simp only [mul_one] at hw
      rw [Int.fract_add_floor] at hc hw
      simp only [closureField, plane, hc, hw]
    show G.closureField W _ (τ, t) ≠ _
    rw [hf]
    exact hupper (.inr i) _ hs (by simp) a

/-- Over a generic time the closed-up framing turns on each component as the framing of the
member does. -/
theorem IsFramed.hasLogShift_closureField (hW : G.IsFramed η W) (hG : G.IsStraight η v)
    (h₀ : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, frontProjection (deriv (fun x => G.curve c (0, x)) t) ≠ 0)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (himm : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1,
      frontProjection (deriv (fun x => G.curve c (squeezeTime τ, x)) t) ≠ 0)
    (hγ : ∀ q, IsShadowImmersed (((closureFamily hG).link hτ).curve (T.closureIndex q)))
    {c : T.Component} {k : ℤ}
    (hk : HasLogShift (turnLoop (fun c x => G.curve c (squeezeTime τ, x))
      (fun c x => W c (squeezeTime τ, x)) c) k) :
    HasLogShift (fun t => shadowNormalCoord
      (deriv (((closureFamily hG).link hτ).curve (T.closureIndex (some c))) t)
      (G.closureField W (some c) (τ, t))) k := by
  have hM := hW.member _ (squeezeTime_mem τ)
  have hA := G.admits _ (squeezeTime_mem τ)
  obtain ⟨hc, hp, -⟩ := hM.turnLoop_properties hG.pos hA himm c
  have hF := hW.isFraming_closureField hG h₀ hτ (some c)
  refine hk.of_signs hc (continuous_shadowNormalCoord.comp
      ((hγ (some c)).contDiff_deriv.continuous.prodMk hF.smooth.continuous)) hp (fun t => ?_)
    fun t => ?_
  · exact congrArg₂ shadowNormalCoord ((hγ (some c)).periodic_deriv t) (hF.periodic t)
  have hupper : ∀ s, IsUpperParam c t s → (∀ i, c = .inl i → s ∈ Ioo (0 : ℝ) 1) →
      ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ shadowNormalCoord
        (deriv (((closureFamily hG).link hτ).curve (T.closureIndex (some c))) t)
        (slabLift G.closureRange (G.plane c (squeezeTime τ, s)) (W c (squeezeTime τ, s))) =
        ⟨p * (frontNormalCoord (deriv (fun x => G.curve c (squeezeTime τ, x)) s)
            (W c (squeezeTime τ, s))).re,
          q * (frontNormalCoord (deriv (fun x => G.curve c (squeezeTime τ, x)) s)
            (W c (squeezeTime τ, s))).im⟩ := fun s hs hint => by
    rw [deriv_link_upper hG hτ hs hint]
    exact exists_shadowNormalCoord_slabLift (G.neg_closureRange_lt (squeezeTime_mem τ) c
      (T.Icc_subset_paramSet _ hs.mem)) (upperSpeed_pos c) (himm c s hs.mem) _
  rcases c with i | i
  · by_cases hin : 0 < Int.fract t ∧ Int.fract t < 1 / 2
    · simp only [closureField, turnLoop]
      rw [if_pos hin.2.le, if_pos hin.2.le]
      exact hupper _ ⟨hin.2.le, rfl⟩ (fun j _ => ⟨by linarith [hin.1], by linarith [hin.2]⟩)
    · have hvt : G.closureField W (some (.inl i)) (τ, t) = !₂[0, 0, 1] ∧
          turnLoop (fun c x => G.curve c (squeezeTime τ, x))
            (fun c x => W c (squeezeTime τ, x)) (.inl i) t = I := by
        rcases fract_cases t with ⟨b, hb⟩ | h | h
        · refine ⟨(hW.closureField_eventuallyEq_seam hG.pos (by linarith [hG.lt]) i b τ t
            hb).self_of_nhds, ?_⟩
          have he := hM.frontNormalCoord_end hG.pos hA i b
          simp only [turnLoop]
          rw [if_pos (by rw [hb]; fin_cases b <;> simp), hb,
            show 2 * (((b : ℕ) : ℝ) / 2) = ((b : ℕ) : ℝ) by ring]
          exact he
        · exact absurd h hin
        · simp only [closureField, turnLoop]
          rw [if_neg (not_le.2 h), if_neg (not_le.2 h)]
          exact ⟨rfl, rfl⟩
      rw [hvt.1, hvt.2]
      refine ⟨1, _, one_pos, (hγ (some (.inl i))).sq_pos t, ?_⟩
      apply Complex.ext <;> simp
  · have hs : IsUpperParam (T := T) (.inr i) t (Int.fract t) :=
      ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, -⌊t⌋, by
        rw [Int.fract, Int.cast_neg, sub_eq_add_neg]⟩
    have h1 := hupper _ hs (by simp)
    have hc' := G.circle_add_int (squeezeTime_mem τ) i (Int.fract t) ⌊t⌋
    have hw := (hM.periodic i).int_mul ⌊t⌋ (Int.fract t)
    simp only [mul_one] at hw
    rw [Int.fract_add_floor] at hc' hw
    have hd : deriv (fun x => G.curve (.inr i) (squeezeTime τ, x)) (Int.fract t) =
        deriv (fun x => G.curve (.inr i) (squeezeTime τ, x)) t := by
      conv_rhs => rw [← Int.fract_add_floor t, ← deriv_comp_add_const]
      simp only [circle_add_int (squeezeTime_mem τ)]
    simp only [closureField, turnLoop, plane, hc', hw] at h1 ⊢
    rwa [hd] at h1

end Tangle.Motion

end Canon
