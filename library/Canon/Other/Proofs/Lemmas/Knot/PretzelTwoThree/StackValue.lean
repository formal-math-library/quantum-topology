import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.GraphLattice
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.RoundCircle
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.TopCurveLink

/-!
# The value of stacks of cores in the three-sphere

In space the cores are round circles in horizontal planes, and cores of different times or angles
lie at different heights. So each is a trivial circle once the knot is forgotten, and a stack of
`a + b` cores has the value of as many trivial circles.

## Main results

* `Canon.PretzelTwoThree.sphereValue_coreStack`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n : ℤ} {w θ : ℝ}

/-- The radius of a core in space. -/
def coreWidth (θ : ℝ) : ℝ := √(1 - knotRadius θ ^ 2)

lemma coreWidth_pos (θ : ℝ) : 0 < coreWidth θ := sqrt_pos.2 (sub_pos.2 (knotRadius_sq_lt_one θ))

/-- The height of a core in space. -/
def coreHeight (w θ : ℝ) : ℝ := knotRadius θ * cos (2 * π * w)

/-- In space a core is a horizontal round circle. -/
lemma straightPoint_coreCircle (hw : w = 0 ∨ w = 1 / 2) (hθ : θ ≤ 22 / 100) (t : ℝ) :
    straightPoint n (coreCircle w θ t) =
      !₂[coreWidth θ * cos (2 * π * t), coreWidth θ * sin (2 * π * t), coreHeight w θ] := by
  have hs : sin (2 * π * w) = 0 := by
    rcases hw with rfl | rfl
    · simp
    · rw [show 2 * π * (1 / 2) = π by ring, sin_pi]
  rw [straightPoint, coreCircle, levelShear_top hθ]
  ext i
  fin_cases i <;>
    simp [torusPoint, torusVector, stereographicExtension, hs, coreWidth, coreHeight]

/-- Along the time a core widens or narrows. -/
lemma straightField_coreCircle (hw : w = 0 ∨ w = 1 / 2) (hθ : θ ∈ Ioo (3 / 20 : ℝ) (22 / 100))
    (t : ℝ) : ∃ d : ℝ, d ≠ 0 ∧ straightField n (coreCircle w θ t) 0 = d * cos (2 * π * t) ∧
      straightField n (coreCircle w θ t) 1 = d * sin (2 * π * t) := by
  set r := knotRadius θ
  have hr : r ∈ Ioo (0 : ℝ) 1 :=
    knotRadius_mem_Ioo ⟨hθ.1.le, by linarith [hθ.2]⟩
  have hR := hasDerivAt_knotRadius θ
  have hd : 19 / 20 * (cos (π * θ) * π) ≠ 0 := by
    have : 0 < cos (π * θ) := cos_pos_of_mem_Ioo
      ⟨by nlinarith [pi_pos, hθ.1], by nlinarith [pi_pos, hθ.2]⟩
    positivity
  have hS := (((hR.pow 2).const_sub 1).sqrt (sub_pos.2 (knotRadius_sq_lt_one θ)).ne')
  have hl : HasDerivAt (fun s : ℝ => coreCircle w s t) (0, 0, 1) θ :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  have h1 := fun i : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt θ
    (((contDiff_straightPoint (n := n)).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      (f := fun s : ℝ => coreCircle w s t) θ hl)
  have hev : ∀ᶠ s in 𝓝 θ, straightPoint n (coreCircle w s t) =
      !₂[coreWidth s * cos (2 * π * t), coreWidth s * sin (2 * π * t), coreHeight w s] := by
    filter_upwards [Iio_mem_nhds hθ.2] with s hs
    exact straightPoint_coreCircle hw hs.le t
  have hne : -(((2 : ℕ) : ℝ) * knotRadius θ ^ (2 - 1) * (19 / 20 * (cos (π * θ) * π))) /
      (2 * √(1 - (knotRadius ^ 2) θ)) ≠ 0 := by
    refine div_ne_zero ?_ (mul_ne_zero two_ne_zero (coreWidth_pos θ).ne')
    simp [hd, hr.1.ne', r]
  refine ⟨_, hne, ?_, ?_⟩
  · refine (h1 0).unique ((hS.mul_const (cos (2 * π * t))).congr_of_eventuallyEq ?_)
    filter_upwards [hev] with s hs
    simp [hs, coreWidth]
  · refine (h1 1).unique ((hS.mul_const (sin (2 * π * t))).congr_of_eventuallyEq ?_)
    filter_upwards [hev] with s hs
    simp [hs, coreWidth]

/-- Once the knot is forgotten, a core at a height of its own is a trivial circle. -/
theorem sphereValue_union_core (hw : w = 0 ∨ w = 1 / 2) (hθ : θ ∈ Ioo (3 / 20 : ℝ) (22 / 100))
    {L ν : FramedLink (𝓡 3) (modelKnot n).sphereComplement} {H : Set ℝ} (hH : H.Finite)
    (hH' : coreHeight w θ ∉ H)
    (hL : ∀ p ∈ L.image, ∃ q : E, toSphereThree q = p.1 ∧ q 2 ∈ H)
    (hν : IsStraightBand n ν (coreCircle w θ)) (hd : Disjoint L.image ν.image) {R : Type*}
    [CommRing R] (A : Rˣ) :
    (modelKnot n).sphereValue A (SkeinModule.mk _ R A (L.union ν hd)) =
      (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) *
        (modelKnot n).sphereValue A (SkeinModule.mk _ R A L) := by
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hH.isClosed.isOpen_compl _ hH'
  set S := coreWidth θ
  have hS : 0 < S := coreWidth_pos θ
  obtain ⟨hk, ha⟩ := isStraightKnot_coreCircle hw
    (show θ ∈ Icc (3 / 20 : ℝ) (9 / 20) from ⟨hθ.1.le, by linarith [hθ.2]⟩)
  have hs₀ := hk.isSpaceKnot (n := n)
  have hP := straightPoint_coreCircle (n := n) hw hθ.2.le
  have hmissL : ∀ t, ∀ p ∈ L.image, toSphereThree (straightPoint n (coreCircle w θ t)) ≠ p.1 :=
    fun t p hp e => by
      obtain ⟨q, hq, hqH⟩ := hL p hp
      rw [← hq] at e
      rw [← toSphereThree_injective e, hP] at hqH
      exact hH' (by simpa using hqH)
  have hmissK : ∀ t, straightPoint n (coreCircle w θ t) ∉ (modelKnot n).1.image :=
    fun t => straightPoint_notMem ha (hk.time_mem t)
  -- turn the framing to the vertical
  set W : ℝ × ℝ → E := fun x =>
    (1 - smoothTransition x.1) • straightField n (coreCircle w θ x.2) +
      smoothTransition x.1 • !₂[0, 0, η]
  have hind : ∀ s t, LinearIndependent ℝ
      ![deriv (fun t => straightPoint n (coreCircle w θ t)) t, W (s, t)] := by
    intro s t
    obtain ⟨d, hd0, hd1, hd2⟩ := straightField_coreCircle (n := n) hw hθ t
    have ha' : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have hT := fun i : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
      ((hs₀.smooth.differentiable (by simp)) t).hasDerivAt
    have t0 : deriv (fun t => straightPoint n (coreCircle w θ t)) t 0 =
        S * (-sin (2 * π * t) * (2 * π)) :=
      (hT 0).unique ((ha'.cos.const_mul S).congr_of_eventuallyEq
        (.of_forall fun u => by simp [hP, S]))
    have t1 : deriv (fun t => straightPoint n (coreCircle w θ t)) t 1 =
        S * (cos (2 * π * t) * (2 * π)) :=
      (hT 1).unique ((ha'.sin.const_mul S).congr_of_eventuallyEq
        (.of_forall fun u => by simp [hP, S]))
    have t2 : deriv (fun t => straightPoint n (coreCircle w θ t)) t 2 = 0 :=
      (hT 2).unique ((hasDerivAt_const t (coreHeight w θ)).congr_of_eventuallyEq
        (.of_forall fun u => by simp [hP]))
    rcases (smoothTransition.le_one s).lt_or_eq with h | h
    · refine Skein.linearIndependent_pair_of_minor 1 0 ?_
      simp only [W, t0, t1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hd1, hd2]
      simp
      intro e
      have : S * (2 * π) * ((1 - smoothTransition s) * d) = 0 := by
        linear_combination e - S * (2 * π) * ((1 - smoothTransition s) * d) *
          sin_sq_add_cos_sq (2 * π * t)
      exact mul_ne_zero (mul_ne_zero hS.ne' two_pi_pos.ne')
        (mul_ne_zero (sub_pos.2 h).ne' hd0) this
    · rcases eq_or_ne (cos (2 * π * t)) 0 with hc | hc
      · refine Skein.linearIndependent_pair_of_minor 0 2 ?_
        have : sin (2 * π * t) ≠ 0 := fun h0 => by
          simpa [hc, h0] using sin_sq_add_cos_sq (2 * π * t)
        simp [W, h, t0, t2, hS.ne', this, hη.ne', pi_ne_zero]
      · refine Skein.linearIndependent_pair_of_minor 1 2 ?_
        simp [W, h, t1, t2, hS.ne', hc, hη.ne', pi_ne_zero]
  have hvert : Skein.IsSpaceKnot (fun t => straightPoint n (coreCircle w θ t))
      fun _ => !₂[0, 0, η] :=
    ⟨hs₀.smooth, contDiff_const, fun t => ⟨(hs₀.periodic t).1, rfl⟩, hs₀.injective, fun t => by
      simpa [W] using hind 1 t⟩
  obtain ⟨μ, hμ⟩ := (modelKnot n).exists_isSpaceBand hvert hmissK
  have hdμ : Disjoint L.image μ.image := hμ.disjoint hmissL
  have turn : (L.union ν hd).IsIsotopic (L.union μ hdμ) :=
    (modelKnot n).isIsotopic_union_of_family
      (fun x => straightPoint n (coreCircle w θ x.2)) W
      (hs₀.smooth.comp contDiff_snd)
      (((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).smul
        (hs₀.smooth_framing.comp contDiff_snd)).add
          ((smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const))
      (fun s _ => ⟨hs₀.smooth, ((contDiff_const (c := 1 - smoothTransition s)).smul
          hs₀.smooth_framing).add (contDiff_const (c := smoothTransition s • (!₂[0, 0, η] : E))),
        fun t => ⟨(hs₀.periodic t).1, by simp only [W, (hs₀.periodic t).2]⟩, hs₀.injective,
        hind s⟩)
      (fun _ _ => hmissK) (fun _ _ => hmissL)
      (by simpa [W, IsStraightBand] using hν) (by simpa [W] using hμ) hd hdμ
  rw [SkeinModule.mk_eq_mk_of_isIsotopic turn]
  let f : E ≃L[ℝ] E := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => !₂[2 * S * q 0, 2 * S * q 1, η * q 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring
      invFun := fun p => !₂[(2 * S)⁻¹ * p 0, (2 * S)⁻¹ * p 1, η⁻¹ * p 2]
      left_inv := fun p => by ext i; fin_cases i <;> simp [hS.ne', hη.ne'] <;> field_simp
      right_inv := fun p => by ext i; fin_cases i <;> simp [hS.ne', hη.ne'] <;> field_simp }
  have hf : ∀ q : E, f q = !₂[2 * S * q 0, 2 * S * q 1, η * q 2] := fun q => rfl
  refine Knot.sphereValue_union_roundCircle (c := (!₂[0, 0, coreHeight w θ] : E)) (f := f) ?_ ?_
    (fun p hp q hq e => ?_) hdμ A
  · rw [Matrix.det_fin_three]
    simp [hf]
    positivity
  · convert hμ using 1
    · funext t
      rw [hP]
      ext i
      fin_cases i <;> simp [hf, Skein.Closure.cn, Skein.Closure.sn, S] <;> ring
    · funext t
      ext i
      fin_cases i <;> simp [hf, Skein.vertical]
  · obtain ⟨p', hp', hpH⟩ := hL p hp
    rw [← hp'] at e
    rw [← toSphereThree_injective e] at hpH
    refine hball ?_ hpH
    rw [Metric.mem_ball, Real.dist_eq]
    simp [hf, abs_mul, abs_of_pos hη]
    exact mul_lt_of_lt_one_right hη (hq 2)

/-- The heights of a stack of cores. -/
def stackHeights (τ : ℕ → ℝ) (a b : ℕ) : Set ℝ :=
  (fun k => coreHeight 0 (τ k)) '' Iio a ∪ (fun k => coreHeight (1 / 2) (τ k)) '' Iio b

lemma coreHeight_half (θ : ℝ) : coreHeight (1 / 2) θ = -knotRadius θ := by
  rw [coreHeight, show 2 * π * (1 / 2) = π by ring, cos_pi, mul_neg_one]

lemma coreHeight_zero (θ : ℝ) : coreHeight 0 θ = knotRadius θ := by simp [coreHeight]

/-- The points of a stack lie at its heights. -/
lemma exists_height_of_mem_stack {τ : ℕ → ℝ} (hτ : ∀ k, τ k ∈ Ioo (3 / 20 : ℝ) (22 / 100))
    {a b : ℕ} {L : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hL : IsStraightLink n L (coreStack τ a b)) :
    ∀ p ∈ L.image, ∃ q : E, toSphereThree q = p.1 ∧ q 2 ∈ stackHeights τ a b := by
  intro p hp
  obtain ⟨x, hx, e⟩ := hL.image_val.le (mem_image_of_mem _ hp)
  refine ⟨_, e, ?_⟩
  simp only [coreStack, mem_union, mem_iUnion, mem_range] at hx
  rcases hx with ⟨k, hk, t, rfl⟩ | ⟨k, hk, t, rfl⟩
  · exact .inl ⟨k, hk, by rw [straightPoint_coreCircle (.inl rfl) (hτ k).2.le]; rfl⟩
  · exact .inr ⟨k, hk, by rw [straightPoint_coreCircle (.inr rfl) (hτ k).2.le]; rfl⟩

/-- A stack of `a + b` cores has the value of as many trivial circles. -/
theorem sphereValue_coreStack {τ : ℕ → ℝ} (hτi : Injective τ)
    (hτ : ∀ k, τ k ∈ Ioo (3 / 20 : ℝ) (22 / 100)) (a b : ℕ) {R : Type*} [CommRing R] (A : Rˣ) :
    (modelKnot n).sphereValue A (straightClass n R A (coreStack τ a b)) =
      (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ (a + b) := by
  have hτ' : ∀ k, τ k ∈ Icc (3 / 20 : ℝ) (9 / 20) := fun k =>
    ⟨(hτ k).1.le, by linarith [(hτ k).2]⟩
  have hpos : ∀ k, 0 < knotRadius (τ k) := fun k => (knotRadius_mem_Ioo (hτ' k)).1
  have hinj : ∀ {k l}, knotRadius (τ k) = knotRadius (τ l) → k = l := fun {k l} e => by
    refine hτi (mul_left_cancel₀ pi_ne_zero (injOn_sin ?_ ?_
      (mul_left_cancel₀ (by norm_num : (19 / 20 : ℝ) ≠ 0) e)))
    all_goals constructor <;>
      nlinarith [pi_pos, (hτ k).1, (hτ k).2, (hτ l).1, (hτ l).2]
  have step : ∀ {a b : ℕ} {w : ℝ} {k : ℕ}, (w = 0 ∨ w = 1 / 2) →
      coreHeight w (τ k) ∉ stackHeights τ a b →
      (modelKnot n).sphereValue A
          (straightClass n R A (coreStack τ a b ∪ range (coreCircle w (τ k)))) =
        (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) *
          (modelKnot n).sphereValue A (straightClass n R A (coreStack τ a b)) := by
    intro a b w k hw hH
    obtain ⟨-, L, hL⟩ := isStraightSet_coreStack (n := n) hτi hτ' a b
    obtain ⟨hk, ha⟩ := isStraightKnot_coreCircle hw (hτ' k)
    obtain ⟨ν, hν⟩ := exists_isStraightBand (n := n) hk ha
    have hheight := exists_height_of_mem_stack hτ hL
    have hd : Disjoint L.image ν.image := Knot.IsSpaceBand.disjoint hν fun t p hp e => by
      obtain ⟨q, hq, hqH⟩ := hheight p hp
      rw [← hq] at e
      rw [← toSphereThree_injective e, straightPoint_coreCircle hw (hτ k).2.le] at hqH
      exact hH (by simpa using hqH)
    rw [straightClass_eq (hL.union hν.isStraightLink hd), straightClass_eq hL]
    exact sphereValue_union_core hw (hτ k)
      (((finite_Iio a).image _).union ((finite_Iio b).image _)) hH hheight hν hd A
  induction a with
  | zero =>
    induction b with
    | zero =>
      rw [coreStack_zero, straightClass_eq isStraightLink_emptyLink, Knot.sphereValue_mk_empty,
        pow_zero]
    | succ b ih =>
      rw [coreStack_succ_right, step (.inr rfl) ?_, ih, ← pow_succ', add_assoc]
      rintro (⟨j, hj, e⟩ | ⟨j, hj, e⟩)
      · exact absurd hj (Nat.not_lt_zero j)
      · simp only [coreHeight_half, neg_inj] at e
        exact (mem_Iio.1 hj).ne (hinj e)
  | succ a ih =>
    rw [coreStack_succ_left, step (.inl rfl) ?_, ih, ← pow_succ', add_right_comm]
    rintro (⟨j, hj, e⟩ | ⟨j, hj, e⟩)
    · simp only [coreHeight_zero] at e
      exact (mem_Iio.1 hj).ne (hinj e)
    · simp only [coreHeight_zero, coreHeight_half] at e
      linarith [hpos j, hpos a]

end Canon.PretzelTwoThree

end
