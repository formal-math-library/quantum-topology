/-
The almost complex structure in the neck of a handle, for a line that slides.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidingSmooth
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillStructure

/-!
# The structure in the neck

A line slides in the neck of a handle. For each of its places and each speed there is an exact
field, and so an almost complex structure on the product of the neck and the line. We write it in
the coordinates of a strip and of the neck. For each clock this is the structure of the moving
field. Along the lines that rest we know its values and its derivatives.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.exists_neckStructure`: **the almost complex
  structure in the neck.**
-/

open Complex Filter HeegaardFloer Manifold Matrix Metric Set SeibergWitten.VortexSurface Topology
open scoped ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The left multiplication in coordinates is smooth. -/
theorem contDiffAt_neckMul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {c m : ℝ}
    (hc : c ≠ 0) (hm : m ≠ 0) {V : X → Fin 3 → ℝ} {D : X → ℂ × ℝ →L[ℝ] Fin 3 → ℝ} {x : X}
    (hV : ContDiffAt ℝ ∞ V x) (hD : ContDiffAt ℝ ∞ D x) (hi : Function.Injective (D x)) :
    ContDiffAt ℝ ∞ (fun x => neckMul c m (V x) (D x)) x := by
  have h1 : ContDiffAt ℝ ∞ (fun x => neckQuaternion c m (D x)) x :=
    contDiffAt_const.add (contDiffAt_const.clm_comp (hD.clm_comp contDiffAt_const))
  have h2 : ContDiffAt ℝ ∞ (fun x => ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (V x))) x :=
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).contDiff.contDiffAt.comp x
      (imQCLM.contDiff.contDiffAt.comp x hV)
  exact ((isInvertible_neckQuaternion hc hm hi).contDiffAt_map_inverse.comp x h1).clm_comp
    (h2.clm_comp h1)

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

namespace AlignedField

variable (N : AlignedField F A H P ν ε δ μ B) (k : Fin g ⊕ Fin g)

theorem neckTime_eq (z : ℂ) :
    N.neckTime k z = N.neckTime k 0 + -(zeroSign k * (1 - 2 * ε) / μ) * z.re := by
  simp only [neckTime, edgeCoord, zero_re]
  ring

/-- The derivative of the coordinates on the product of the line and a neck. -/
theorem mfderiv_neck_eq (G : ExactField o) {x : ℂ × ℂ}
    (hx : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck k) (x.2, N.neckTime k x.1)) (a : ℂ × ℂ) :
    let f (x : ℂ × ℂ) : ℝ × M := ((1 - 2 * ε) * x.1.im, N.neck k (x.2, N.neckTime k x.1))
    mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f x a = tangentVector G.frame (f x)
      (neckQuaternion (1 - 2 * ε) (-(zeroSign k * (1 - 2 * ε) / μ))
        (G.coordDeriv (N.neck k) (x.2, N.neckTime k x.1)) a) := by
  intro f
  set m := -(zeroSign k * (1 - 2 * ε) / μ)
  let L : ℂ × ℂ →L[ℝ] ℂ × ℝ := (ContinuousLinearMap.snd ℝ ℂ ℂ).prod
    ((m • reCLM).comp (.fst ℝ ℂ ℂ))
  have h0 : HasFDerivAt (N.neckTime k) (m • reCLM) x.1 := by
    rw [show N.neckTime k = _ from funext (N.neckTime_eq k)]
    exact (reCLM.hasFDerivAt.const_mul _).const_add _
  have h1 : HasFDerivAt (fun x : ℂ × ℂ => (x.2, N.neckTime k x.1)) L x :=
    hasFDerivAt_snd.prodMk (h0.comp x hasFDerivAt_fst)
  have h2 := hx.hasMFDerivAt.comp x h1.hasMFDerivAt
  have h3 : HasFDerivAt (fun x : ℂ × ℂ => (1 - 2 * ε) * x.1.im)
      (((1 - 2 * ε) • imCLM).comp (.fst ℝ ℂ ℂ)) x :=
    ((imCLM.hasFDerivAt (x := x.1)).const_mul (1 - 2 * ε)).comp x hasFDerivAt_fst
  refine (congrArg (fun D : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) => D a)
    (h3.hasMFDerivAt.prodMk h2).mfderiv).trans (Prod.ext (re_neckQuaternion a).symm ?_)
  have h5 := imVec_neckQuaternion (c := 1 - 2 * ε) (m := m)
    (D := G.coordDeriv (N.neck k) (x.2, N.neckTime k x.1)) a
  refine (G.vector_coord (N.neck k (x.2, N.neckTime k x.1)) _).symm.trans ?_
  rw [ExactField.vector, Fin.sum_univ_three]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (· • G.frame 0 _) (congrFun h5 0).symm)
    (congrArg (· • G.frame 1 _) (congrFun h5 1).symm))
      (congrArg (· • G.frame 2 _) (congrFun h5 2).symm)

end AlignedField

namespace AlignedField.IsSlide

variable {N : AlignedField F A H P ν ε δ μ B} {k : Fin g ⊕ Fin g} {E : Slide}
  {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K : ℝ → ExactField o} {n : ℂ × ℝ → M} {Z : ℝ → M → Fin 3 → ℝ}
  {ζ : ℝ} {G : ℝ → ℝ → ExactField o}

/-- Off the moving part of the line nothing happens. -/
private theorem field_eq (h : N.IsSlide k E Θ K) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hE : ζ ≤ E.first ∧ E.last + ζ ≤ d) (hn : n = fun p => N.neck k (p.1 + E.curve (0, p.2), p.2))
    (hG : IsSpeedFamily K Θ Z n E.first E.last ζ G)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    (hB' : H.radius (d + 1) + 1 ≤ B) {t : ℝ} (ht : t ∈ Ioo 0 d)
    (ht' : t ∉ Icc (E.first - ζ / 2) (E.last + ζ / 2)) {y : ℂ} (hy : |y.im| ≤ 1) (s r : ℝ) :
    (G s r).field (N.neck k (y, t)) = (K 0).field (N.neck k (y, t)) := by
  have hs := (N.isScaled k).source_eq
  have hm := H.strictMono_radius
  let ρ (q : EuclideanSpace ℝ (Fin 3)) : ℝ := √(q 0 ^ 2 + q 1 ^ 2)
  have hρ : Continuous ρ := by fun_prop
  have hρ' (z : ℂ) {t : ℝ} (ht : 0 ≤ t) : ρ (neckPoint w H.radius (z, t)) = H.radius t := by
    simp only [ρ]
    rw [neckPoint_sq_add_sq, Real.sqrt_sq (H.radius_pos ht).le]
  -- the points of the handle at other distances from the axis
  let W : Set (EuclideanSpace ℝ (Fin 3)) :=
    ball 0 B ∩ ρ ⁻¹' (Icc (H.radius (E.first - ζ / 2)) (H.radius (E.last + ζ / 2)))ᶜ
  have hW : IsOpen (N.handle k '' W) := (N.handle k).isOpen_image_of_subset_source
    (isOpen_ball.inter (isClosed_Icc.isOpen_compl.preimage hρ)) (inter_subset_left.trans hs.ge)
  have hmem : N.neck k (y, t) ∈ N.handle k '' W := by
    refine mem_image_of_mem _ ⟨mem_ball_zero_iff.2 (hB _ hy ⟨ht.1.le, ht.2.le⟩), fun h1 => ht' ?_⟩
    rw [hρ' y ht.1.le] at h1
    exact ⟨hm.le_iff_le.1 h1.1, hm.le_iff_le.1 h1.2⟩
  have hΘ (x : M) (hx : x ∈ N.handle k '' W) (s : ℝ) : Θ s x = x := by
    refine (h.eq_of_notMem x ?_).1 s
    obtain ⟨q, hq, rfl⟩ := hx
    rintro ⟨q', hq', h1⟩
    have h2 : ‖q'‖ ≤ ρ q' + |q' 2| := by
      refine (abs_le_of_sq_le_sq' ?_ (add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))).2
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, add_sq, Real.sq_sqrt (by positivity),
        sq_abs]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [mul_nonneg (Real.sqrt_nonneg (q' 0 ^ 2 + q' 1 ^ 2)) (abs_nonneg (q' 2))]
    have h3 : q' ∈ ball 0 B := by
      refine mem_ball_zero_iff.2 (h2.trans_lt ?_)
      linarith [hq'.1.2, hq'.2, hm (show E.last < d + 1 by linarith)]
    obtain rfl := (N.handle k).injOn (hs.ge h3) (hs.ge hq.1) h1
    exact hq.2 ⟨(hm.monotone (by linarith)).trans hq'.1.1,
      hq'.1.2.trans (hm.monotone (by linarith))⟩
  have hbox (x : M) (hx : x ∈ N.handle k '' W) :
      x ∉ n '' (closedBall 0 (ζ / 2) ×ˢ Icc (E.first - ζ / 2) (E.last + ζ / 2)) := by
    obtain ⟨q, hq, rfl⟩ := hx
    rintro ⟨p, hp, h1⟩
    have h2 : |(p.1 + E.curve (0, p.2)).im| ≤ 1 := by
      rw [add_im, ofReal_im, add_zero]
      linarith [abs_im_le_norm p.1, mem_closedBall_zero_iff.1 hp.1]
    have h3 : 0 ≤ p.2 := by linarith [hp.2.1]
    have h4 := mem_ball_zero_iff.2 (hB (p.1 + E.curve (0, p.2), p.2) h2 ⟨h3, by linarith [hp.2.2]⟩)
    rw [hn] at h1
    obtain rfl := (N.handle k).injOn (hs.ge h4) (hs.ge hq.1) h1
    refine hq.2 ?_
    rw [hρ' _ h3]
    exact ⟨hm.monotone hp.2.1, hm.monotone hp.2.2⟩
  have hform (x : M) (hx : x ∈ N.handle k '' W) : (G s r).form x = (K 0).form x := by
    have h1 := hG.form_eq s r x (hbox x hx)
    rw [hΘ x hx s] at h1
    rw [h1, ← h.pullback_form s, pullback_congr (g := id), pullback_id]
    exact eventually_of_mem (hW.mem_nhds hx) fun x hx => hΘ x hx s
  funext i
  rw [ExactField.field_apply, ExactField.field_apply, extDeriv_congr_of_eqOn hW hform hmem,
    hG.frame_eq]

/-- The fields have no zeros near the line. -/
private theorem exists_field_ne_zero (h : N.IsSlide k E Θ K) (hμ : 0 < μ)
    (hG : IsSpeedFamily K Θ Z n E.first E.last ζ G)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B) {κ : ℝ}
    (hκ : κ ∈ Ioc 0 1) : ∃ r₀ > 0, ∀ s ∈ Ioo (-r₀) (1 + r₀), ∀ r, |r| < r₀ →
      ∀ t ∈ Ioo (1 / 4) (d - 1 / 4), ∀ y : ℂ, ‖y - E.curve (s, t)‖ < r₀ →
        |y.im| < κ ∧ (G s r).field (N.neck k (y, t)) ≠ 0 := by
  let V (q : (ℝ × ℝ) × ℂ × ℝ) : Fin 3 → ℝ := (G q.1.1 q.1.2).field (N.neck k q.2)
  let W : Set ((ℝ × ℝ) × ℂ × ℝ) := {q | |q.2.1.im| < κ ∧ q.2.2 ∈ Ioo 0 d}
  have hW : IsOpen W := by
    have h1 : Continuous fun q : (ℝ × ℝ) × ℂ × ℝ => |q.2.1.im| := by fun_prop
    have h2 : Continuous fun q : (ℝ × ℝ) × ℂ × ℝ => q.2.2 := by fun_prop
    exact (isOpen_lt h1 continuous_const).inter (isOpen_Ioo.preimage h2)
  have hV : ContinuousOn V W := by
    refine (isSmoothFamily_field (F := fun q : ℝ × ℝ => G q.1 q.2) (fun q => hG.frame_eq q.1 q.2)
      hG.contMDiff_form).continuous.comp_continuousOn (continuousOn_fst.prodMk fun q hq => ?_)
    have h1 := (N.contMDiffAt_neck k ⟨hq.2.1, hq.2.2.le⟩ (hq.1.le.trans hκ.2)
      (mem_ball_zero_iff.2 (hB q.2 (hq.1.le.trans hκ.2) ⟨hq.2.1.le, hq.2.2.le⟩))).continuousAt
    exact (h1.comp continuousAt_snd).continuousWithinAt
  have hV0 : IsOpen (W ∩ V ⁻¹' {0}ᶜ) := hV.isOpen_inter_preimage hW isClosed_singleton.isOpen_compl
  let f (p : ℝ × ℝ) : (ℝ × ℝ) × ℂ × ℝ := ((p.1, 0), (E.curve p, p.2))
  have hf : Continuous f := by
    have := h.isFlat.contDiff_curve.continuous
    fun_prop
  have h0 : f '' (Icc (-1) 2 ×ˢ Icc (1 / 4) (d - 1 / 4)) ⊆ W ∩ V ⁻¹' {0}ᶜ := by
    rintro _ ⟨p, hp, rfl⟩
    have ht : p.2 ∈ Ioo 0 d := ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    refine ⟨⟨?_, ht⟩, fun h0 => ?_⟩
    · simpa [f] using hκ.1
    obtain ⟨r, hr, h1, h2⟩ := h.exists_pos
    have hz : |(E.curve p : ℂ).im| < r := by simpa using hr
    have h3 := (h2 p.1 (E.curve p) p.2 ht hz).2 (by simpa using hr)
    have h4 : (K p.1).field (N.neck k (E.curve p, p.2)) = 0 := by
      rw [← hG.eq_static]
      exact h0
    rw [h4, ExactField.vector] at h3
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at h3
    have h5 := h1 (E.curve p) p.2 ht hz (E.vector p.1 (E.curve p, p.2)) 0
      (((smul_eq_zero_iff_right ?_).1 h3.symm).trans ?_)
    · have h6 : 0 < E.width (E.curve p, p.2) := by
        linarith [neg_le_of_abs_le (h.isFlat.abs_width_sub_le (E.curve p) p.2)]
      have h7 : 0 < (E.vector p.1 (E.curve p, p.2)).2 := mul_pos h6 (inv_pos.2
        (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos h6 2))))
      rw [zero_dotProduct] at h5
      exact absurd h5 (by positivity)
    · obtain i | i := k <;> simp [zeroSign, hμ.ne']
    · simp [ExactField.vector]
  obtain ⟨r₀, hr₀, h1⟩ :=
    ((isCompact_Icc.prod isCompact_Icc).image hf).exists_thickening_subset_open hV0 h0
  refine ⟨min r₀ 1, lt_min hr₀ one_pos, fun s hs r hr t ht y hy => ?_⟩
  have h2 : ((s, r), (y, t)) ∈ W ∩ V ⁻¹' {0}ᶜ := by
    refine h1 (mem_thickening_iff.2 ⟨f (s, t), mem_image_of_mem f ⟨?_, ⟨ht.1.le, ht.2.le⟩⟩, ?_⟩)
    · have h2 := min_le_right r₀ 1
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · simpa [f, Prod.dist_eq, dist_eq_norm, hr₀] using ⟨(lt_min_iff.1 hr).1, (lt_min_iff.1 hy).1⟩
  exact ⟨h2.1.1, h2.2⟩

/-- **The almost complex structure in the neck**, for all places `s` and all speeds `r` of the
line. At the point `x` of the strip and the point `y` of the neck it is `J ((s, r, x), y)`. -/
theorem exists_neckStructure (hμ : 0 < μ) (hε : ε ∈ Ioc 0 (1 / 4)) (h : N.IsSlide k E Θ K)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hE : 3 / 4 + ζ ≤ E.first ∧ E.last + ζ ≤ d - 3 / 4)
    (hn : n = fun p => N.neck k (p.1 + E.curve (0, p.2), p.2))
    (hG : IsSpeedFamily K Θ Z n E.first E.last ζ G)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    (hB' : H.radius (d + 1) + 1 ≤ B) :
    let c₁ : ℝ := 1 - 2 * ε
    let C (s x : ℝ) : ℝ := E.curve (s, N.neckTime k x)
    ∃ (r₀ : ℝ) (J : (ℝ × ℝ × ℝ) × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ), 0 < r₀ ∧
      let U : Set ((ℝ × ℝ × ℝ) × ℂ) := {q | q.1.1 ∈ Ioo (-r₀) (1 + r₀) ∧ |q.1.2.1| < r₀ ∧
        N.neckTime k q.1.2.2 ∈ Ioo (1 / 4) (d - 1 / 4) ∧ ‖q.2 - C q.1.1 q.1.2.2‖ < r₀}
      ContDiffOn ℝ ∞ J U ∧ (∀ q ∈ U, ∀ a, J q (J q a) = -a) ∧
      -- off the moving part of the line nothing happens
      (∀ (s r x : ℝ) (y : ℂ), N.neckTime k x ∉ Icc (E.first - ζ / 2) (E.last + ζ / 2) →
        ((s, r, x), y) ∈ U → J ((s, r, x), y) = J ((0, 0, x), y)) ∧
      -- the coordinates, for each clock
      (∀ {c : ℝ → ℝ} {v' : ℝ → M → Fin 3 → ℝ} {Ω : Set (ℂ × ℂ)}, ContDiff ℝ ∞ c →
        (∀ t y, v' t y ⬝ᵥ v' t y = 1) → IsOpen Ω →
        let q (x : ℂ × ℂ) : (ℝ × ℝ × ℝ) × ℂ :=
          ((c (c₁ * x.1.im), deriv c (c₁ * x.1.im), x.1.re), x.2)
        let f (x : ℂ × ℂ) : ℝ × M := (c₁ * x.1.im, N.neck k (x.2, N.neckTime k x.1))
        (∀ x ∈ Ω, q x ∈ U ∧ ∃ l : ℝ, 0 < l ∧
          (G (c (f x).1) (deriv c (f x).1)).field (f x).2 = l • v' (f x).1 (f x).2) →
        IsComplexChart (K 0).isFrame v' Ω f fun x => J (q x)) ∧
      -- the lines that rest
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, N.neckTime k x ∈ Ioo (1 / 4) (d - 1 / 4) →
        let t := N.neckTime k x
        let f (t : ℝ) : ℝ := E.density s (E.curve (s, t)) t
        let b : ℝ := (E.slope s t + E.shear (C s x, t)) / E.width (C s x, t)
        let C' : ℝ := deriv (C s) x
        let j := J ((s, 0, x), C s x)
        let π (a : ℂ × ℂ) : ℂ := a.2 - a.1.re * C'
        let e (t : ℝ) (y : ℂ) : ℂ := y.re / (μ * f t) + zeroSign k * y.im / μ * I
        j (1, C') = (√(b ^ 2 + 1) * I, 0) ∧ ∀ y : ℂ, π (j (0, e t y)) = e t (I * y) ∧
          π (fderiv ℝ J ((s, 0, x), C s x) (0, e t y) (1, C') +
            j (0, deriv (fun x : ℝ => e (N.neckTime k x) y) x)) =
              e t (zeroSign k * (c₁ / μ * (deriv f t / f t)) * I * conj y) := by
  intro c₁ C
  obtain ⟨κ, hκ, hmet, -⟩ := h.exists_pos
  obtain ⟨r₀, hr₀, h0⟩ := h.exists_field_ne_zero hμ hG hB (κ := min κ 1)
    ⟨lt_min hκ one_pos, min_le_right _ _⟩
  have hc0 : c₁ ≠ 0 := (show 0 < 1 - 2 * ε by linarith [hε.2]).ne'
  set m := -(zeroSign k * (1 - 2 * ε) / μ)
  have hm0 : m ≠ 0 := by
    refine neg_ne_zero.2 (div_ne_zero (mul_ne_zero ?_ hc0) hμ.ne')
    obtain i | i := k <;> simp [zeroSign]
  let p (q : (ℝ × ℝ × ℝ) × ℂ) : ℂ × ℝ := (q.2, N.neckTime k q.1.2.2)
  let V (q : (ℝ × ℝ × ℝ) × ℂ) : Fin 3 → ℝ := (G q.1.1 q.1.2.1).field (N.neck k (p q))
  let J (q : (ℝ × ℝ × ℝ) × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    neckMul c₁ m ((√(V q ⬝ᵥ V q))⁻¹ • V q) ((K 0).coordDeriv (N.neck k) (p q))
  refine ⟨r₀, J, hr₀, ?_⟩
  intro U
  -- the points of `U`
  have hU (q) (hq : q ∈ U) : |q.2.im| < min κ 1 ∧ V q ≠ 0 :=
    h0 q.1.1 hq.1 q.1.2.1 hq.2.1 _ hq.2.2.1 q.2 hq.2.2.2
  have hU' (q) (hq : q ∈ U) : |(p q).1.im| < κ ∧ |(p q).1.im| < 1 := lt_min_iff.1 (hU q hq).1
  have ht (q) (hq : q ∈ U) : (p q).2 ∈ Ioo 0 d :=
    ⟨by linarith [hq.2.2.1.1], by linarith [hq.2.2.1.2]⟩
  have hpB (q) (hq : q ∈ U) : neckPoint w H.radius (p q) ∈ ball 0 B :=
    mem_ball_zero_iff.2 (hB _ (hU' q hq).2.le (Ioo_subset_Icc_self (ht q hq)))
  have hDi (q) (hq : q ∈ U) : Function.Injective ((K 0).coordDeriv (N.neck k) (p q)) := by
    have h1 : 0 < E.width ((p q).1.re, (p q).2) := by
      linarith [neg_le_of_abs_le (h.isFlat.abs_width_sub_le (p q).1.re (p q).2)]
    obtain ⟨R, hR, -, h2⟩ := hmet.exists_coordDeriv_eq hμ (ht q hq) (hU' q hq).1 (hU' q hq).2.le
      (hpB q hq) h1
    exact injective_of_forall_eq_smul_mulVec hμ.ne' h1.ne' hR h2
  have hV0 (q) (hq : q ∈ U) : 0 < V q ⬝ᵥ V q :=
    (Finset.sum_nonneg fun i _ => mul_self_nonneg _).lt_of_ne'
      fun h1 => (hU q hq).2 (dotProduct_self_eq_zero.1 h1)
  have hVu (q) (hq : q ∈ U) :
      ((√(V q ⬝ᵥ V q))⁻¹ • V q) ⬝ᵥ ((√(V q ⬝ᵥ V q))⁻¹ • V q) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt (hV0 q hq).le, inv_mul_cancel₀ (hV0 q hq).ne']
  -- smoothness
  have hp : ContDiff ℝ ∞ p := by
    have h1 (q : (ℝ × ℝ × ℝ) × ℂ) : p q = (q.2, N.neckTime k 0 + m * q.1.2.2) :=
      Prod.ext rfl (N.neckTime_eq k _)
    rw [funext h1]
    fun_prop
  have hN (q) (hq : q ∈ U) : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (N.neck k) (p q) :=
    N.contMDiffAt_neck k ⟨(ht q hq).1, (ht q hq).2.le⟩ (hU' q hq).2.le (hpB q hq)
  have hJ (q) (hq : q ∈ U) : ContDiffAt ℝ ∞ J q := by
    refine contDiffAt_neckMul hc0 hm0 ?_ ?_ (hDi q hq)
    · have h1 := isSmoothFamily_field (F := fun q : ℝ × ℝ => G q.1 q.2)
        (fun q => hG.frame_eq q.1 q.2) hG.contMDiff_form
      have h2 : ContDiffAt ℝ ∞ V q := contMDiffAt_iff_contDiffAt.1 ((h1 _).comp q
        ((contDiff_fst.fst.prodMk contDiff_fst.snd.fst).contMDiff.contMDiffAt.prodMk
          ((hN q hq).comp q hp.contMDiff.contMDiffAt)))
      have h3 : ContDiffAt ℝ ∞ (fun q => V q ⬝ᵥ V q) q :=
        ContDiffAt.sum fun i _ => (contDiffAt_pi.1 h2 i).mul (contDiffAt_pi.1 h2 i)
      exact ((h3.sqrt (hV0 q hq).ne').inv (Real.sqrt_pos.2 (hV0 q hq)).ne').smul h2
    · have h1 : IsOpen {p : ℂ × ℝ | |p.1.im| < 1 ∧ p.2 ∈ Ioo 0 d} := by
        have h1 : Continuous fun p : ℂ × ℝ => |p.1.im| := by fun_prop
        exact (isOpen_lt h1 continuous_const).inter (isOpen_Ioo.preimage continuous_snd)
      have h2 := (K 0).contDiffOn_coordDeriv h1 (n := N.neck k) fun p hp =>
        (N.contMDiffAt_neck k ⟨hp.2.1, hp.2.2.le⟩ hp.1.le (mem_ball_zero_iff.2
          (hB p hp.1.le (Ioo_subset_Icc_self hp.2)))).contMDiffWithinAt
      exact (h2.contDiffAt (h1.mem_nhds ⟨(hU' q hq).2, ht q hq⟩)).comp q hp.contDiffAt
  refine ⟨fun q hq => (hJ q hq).contDiffWithinAt, fun q hq a =>
    neckMul_neckMul hc0 hm0 (hDi q hq) (hVu q hq) a, fun s r x y hx hq => ?_,
    fun {c v' Ω} hc hv hΩ => ?_, fun s hs x hx => ?_⟩
  · have h1 := h.field_eq hζ hζ1 ⟨by linarith, by linarith⟩ hn hG hB hB' (ht _ hq) hx
      (hU' _ hq).2.le
    have h2 : V ((s, r, x), y) = V ((0, 0, x), y) := (h1 s r).trans (h1 0 0).symm
    change neckMul c₁ m _ _ = neckMul c₁ m _ _
    rw [h2]
  · intro q f hx
    have hpq (x : ℂ × ℂ) : p (q x) = (x.2, N.neckTime k x.1) :=
      Prod.ext rfl ((N.neckTime_eq k _).trans (N.neckTime_eq k x.1).symm)
    have him : ContDiff ℝ ∞ fun x : ℂ × ℂ => c₁ * x.1.im :=
      contDiff_const.mul (imCLM.contDiff.comp contDiff_fst)
    have hq : ContDiff ℝ ∞ q := ((hc.comp him).prodMk (((contDiff_infty_iff_deriv.1 hc).2.comp
      him).prodMk (reCLM.contDiff.comp contDiff_fst))).prodMk contDiff_snd
    refine ⟨hΩ, fun x hxΩ => ?_, fun x hxΩ =>
      ((hJ _ (hx x hxΩ).1).comp x hq.contDiffAt).contDiffWithinAt, fun x hxΩ a => ?_⟩
    · have h1 := him.contMDiff.contMDiffAt.prodMk
        ((hN _ (hx x hxΩ).1).comp x (hp.comp hq).contMDiff.contMDiffAt)
      refine (h1.congr_of_eventuallyEq (.of_forall fun x => Prod.ext rfl ?_)).contMDiffWithinAt
      exact congrArg (N.neck k) (hpq x).symm
    · have h1 := hN _ (hx x hxΩ).1
      rw [hpq] at h1
      have h2 := N.mfderiv_neck_eq k (K 0) (h1.mdifferentiableAt (by simp))
      obtain ⟨l, hl, h3⟩ := (hx x hxΩ).2
      have h4 : (√(V (q x) ⬝ᵥ V (q x)))⁻¹ • V (q x) = v' (f x).1 (f x).2 := by
        have h4 : V (q x) = l • v' (f x).1 (f x).2 := (congrArg (fun p => (G (c (f x).1)
          (deriv c (f x).1)).field (N.neck k p)) (hpq x)).trans h3
        rw [h4, smul_dotProduct, dotProduct_smul, hv, smul_eq_mul, smul_eq_mul, mul_one,
          Real.sqrt_mul_self hl.le, inv_smul_smul₀ hl.ne']
      refine (congrArg _ (h2 a)).trans ((leftMul_tangentVector _).trans (.trans
        (congrArg _ ?_) (h2 _).symm))
      rw [← h4, ← hpq]
      exact (neckQuaternion_neckMul hc0 hm0 (hDi _ (hx x hxΩ).1) a).symm
  · have hy {y : ℂ} (hy : ‖y - C s x‖ < r₀) : ((s, 0, x), y) ∈ U :=
      ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by simpa using hr₀, hx, hy⟩
    refine h.neckMul_still hμ hε.2 hB ⟨by linarith [hx.1], by linarith [hx.2]⟩
      ((hJ _ (hy (by rwa [sub_self, norm_zero]))).differentiableAt (by simp)) ?_
    filter_upwards [ball_mem_nhds (C s x : ℂ) hr₀] with y hy'
    have h1 := hy (mem_ball_iff_norm.1 hy')
    have h2 := Real.sqrt_pos.2 (hV0 _ h1)
    refine ⟨_, hVu _ h1, ⟨_, h2, ?_⟩, rfl⟩
    rw [smul_inv_smul₀ h2.ne', ← hG.eq_static]

end AlignedField.IsSlide

end SeibergWitten.HeegaardPlug
