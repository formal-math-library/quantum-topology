/-
Absorbing half tubes attached to annuli in the boundary of a manifold.
-/
import Canon.Lemmas.TopManifold.BoundaryCollar
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Complex.Norm

/-!
# Absorbing half tubes

Let the boundary of a compact manifold `X` consist of a closed set `P` and of an annulus
`C × [-1, 1]` that meets `P` in its edges.  Attaching to the annulus the half tube `C × D⁺`, with
`D⁺` the upper half of the unit disc, along its round part gives a space homeomorphic to `X`, the
flat part of the half tube going to the annulus: the half tube consists of the vertical segments
below the points of the annulus.

## Main results

* `StatementNotions.StateSurfaceGuts.exists_absorb`
-/

open Set Filter Topology TopManifold Metric

noncomputable section

namespace StatementNotions.StateSurfaceGuts

/-- The upper half of the closed unit disc. -/
abbrev HalfDisc : Type := {u : ℂ // 0 ≤ u.im ∧ ‖u‖ ≤ 1}

instance : CompactSpace HalfDisc := by
  refine isCompact_iff_compactSpace.1 ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_
    fun u hu => mem_closedBall_zero_iff.2 hu.2)
  exact (isClosed_le continuous_const Complex.continuous_im).inter
    (isClosed_le continuous_norm continuous_const)

/-- The horizontal coordinate of a point of the half disc. -/
def HalfDisc.re (u : HalfDisc) : Icc (-1 : ℝ) 1 :=
  ⟨u.1.re, abs_le.1 ((Complex.abs_re_le_norm u.1).trans u.2.2)⟩

/-- The point of the diameter of the half disc. -/
def HalfDisc.ofReal (x : Icc (-1 : ℝ) 1) : HalfDisc :=
  ⟨(x : ℝ), by simp, by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.2 x.2⟩

variable {n : ℕ} [NeZero n] {X C : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace C] [CompactSpace C]

/-- The depths of the half tube below the points of the annulus. -/
private theorem exists_depth [T2Space X] {A : C × Icc (-1 : ℝ) 1 → X} (hA : Continuous A)
    (hAi : Function.Injective A) {P : Set X} (hP : IsClosed P)
    (hAP : ∀ a, A a ∈ P → (a.2 : ℝ) ^ 2 = 1) :
    ∃ f : C(X, ℝ), (∀ x, f x ≤ 0) ∧ (∀ x ∈ P, f x = 0) ∧ ∀ a, f (A a) = -√(1 - (a.2 : ℝ) ^ 2) := by
  classical
  let f₀ : X → ℝ := fun x => if h : ∃ a, A a = x then -√(1 - (h.choose.2 : ℝ) ^ 2) else 0
  have h1 : ∀ a, f₀ (A a) = -√(1 - (a.2 : ℝ) ^ 2) := fun a => by
    have h : ∃ a', A a' = A a := ⟨a, rfl⟩
    simp only [f₀, dif_pos h, hAi h.choose_spec]
  have h2 : ∀ x ∈ P, f₀ x = 0 := fun x hx => by
    by_cases h : ∃ a, A a = x
    · obtain ⟨a, rfl⟩ := h
      rw [h1, hAP a hx, sub_self, Real.sqrt_zero, neg_zero]
    · exact dif_neg h
  have hcl : IsClosed (range A) := (isCompact_range hA).isClosed
  have hc : ContinuousOn f₀ (P ∪ range A) := by
    refine ContinuousOn.union_of_isClosed (continuousOn_const.congr h2) ?_ hP hcl
    rw [← image_univ]
    refine continuousOn_image_of_isCompact isCompact_univ hA.continuousOn ?_
    refine Continuous.continuousOn ?_
    rw [show f₀ ∘ A = fun a => -√(1 - (a.2 : ℝ) ^ 2) from funext h1]
    fun_prop
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (hP.union hcl)
    ⟨_, continuousOn_iff_continuous_domRestrict.1 hc⟩
  have hg' : ∀ x ∈ P ∪ range A, g x = f₀ x := fun x hx => DFunLike.congr_fun hg ⟨x, hx⟩
  refine ⟨⟨fun x => min (g x) 0, by fun_prop⟩, fun x => min_le_right _ _, fun x hx => ?_,
    fun a => ?_⟩
  · show min (g x) 0 = 0
    rw [hg' x (Or.inl hx), h2 x hx, min_self]
  · show min (g (A a)) 0 = _
    rw [hg' _ (Or.inr (mem_range_self a)), h1]
    exact min_eq_left (neg_nonpos.2 (Real.sqrt_nonneg _))

/-- The height of a point of the half disc lies below the circle. -/
private theorem HalfDisc.im_le (u : HalfDisc) : u.1.im ≤ √(1 - (u.re : ℝ) ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : ‖u.1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) u.2.2
  rw [Complex.sq_norm, Complex.normSq_apply] at h1
  show u.1.im ^ 2 ≤ 1 - u.1.re ^ 2
  linarith

/-- A point of the half disc lies on the circle when its height is that of the circle. -/
theorem HalfDisc.im_eq_iff (u : HalfDisc) : u.1.im = √(1 - (u.re : ℝ) ^ 2) ↔ ‖u.1‖ = 1 := by
  have h0 : (0 : ℝ) ≤ 1 - (u.re : ℝ) ^ 2 := by nlinarith [u.re.2.1, u.re.2.2]
  rw [eq_comm, Real.sqrt_eq_iff_eq_sq h0 u.2.1, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    Complex.sq_norm, Complex.normSq_apply]
  show 1 - u.1.re ^ 2 = _ ↔ _
  constructor <;> intro h <;> linarith

/-- **Absorbing half tubes.**  The manifold with the half tube `C × D⁺` attached along its round
part to an annulus of the boundary is homeomorphic to the manifold: `q` is the map from the two
pieces. It keeps the rest of the boundary and carries the flat part of the half tube to the
annulus. -/
theorem exists_absorb (hX : IsTopologicalManifold n X) {A : C × Icc (-1 : ℝ) 1 → X}
    (hA : Continuous A) (hAi : Function.Injective A) {P : Set X} (hP : IsClosed P)
    (hB : boundary n X = P ∪ range A) (hAP : ∀ a, A a ∈ P → (a.2 : ℝ) ^ 2 = 1) :
    ∃ q : C(X ⊕ C × HalfDisc, X), Function.Surjective q ∧ (∀ x ∈ P, q (Sum.inl x) = x) ∧
      (∀ a : C × Icc (-1 : ℝ) 1, q (Sum.inr (a.1, HalfDisc.ofReal a.2)) = A a) ∧
      (∀ x x', q (Sum.inl x) = q (Sum.inl x') → x = x') ∧
      (∀ a a', q (Sum.inr a) = q (Sum.inr a') → a = a') ∧
      ∀ x a, q (Sum.inl x) = q (Sum.inr a) ↔ ‖a.2.1‖ = 1 ∧ x = A (a.1, a.2.re) := by
  have : T2Space X := hX.t2Space
  obtain ⟨f, hf, hfP, hfA⟩ := exists_depth hA hAi hP hAP
  obtain ⟨e, he⟩ := exists_homeomorph_underGraph hX f.continuous hf
  let j : C × HalfDisc → X × ℝ := fun a => (A (a.1, a.2.re), a.2.1.im - √(1 - (a.2.re : ℝ) ^ 2))
  have hre : Continuous HalfDisc.re := by
    unfold HalfDisc.re
    fun_prop
  have hj : Continuous j := by fun_prop
  have hjm : ∀ a, j a ∈ underGraph (boundary n X) f := fun a => by
    refine Or.inr ⟨hB ▸ Or.inr (mem_range_self _), ?_, sub_nonpos.2 a.2.im_le⟩
    show f (A _) ≤ _
    rw [hfA]
    exact neg_le_sub_iff_le_add.2 (le_add_of_nonneg_left a.2.2.1)
  have hji : Function.Injective j := fun a a' h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (hAi h1)
    have h5 : a.2.re = a'.2.re := h4
    simp only [j, h5, sub_left_inj] at h2
    exact Prod.ext h3 (Subtype.ext (Complex.ext (congrArg Subtype.val h5) h2))
  let q : C(X ⊕ C × HalfDisc, X) :=
    ⟨Sum.elim (fun x => e ⟨(x, 0), Or.inl rfl⟩) fun a => e ⟨j a, hjm a⟩,
      (e.continuous.comp (by fun_prop)).sumElim (e.continuous.comp (hj.subtype_mk _))⟩
  refine ⟨q, fun x => ?_, fun x hx => ?_, fun a => ?_, fun x x' h => ?_, fun a a' h => ?_,
    fun x a => ?_⟩
  · obtain ⟨⟨⟨y, s⟩, hz⟩, rfl⟩ := e.surjective x
    have hflat : s = 0 → ∃ a, q a = e ⟨(y, s), hz⟩ := by
      rintro rfl
      exact ⟨Sum.inl y, rfl⟩
    rcases id hz with h | ⟨hy, h1, h2⟩
    · exact hflat h
    rcases hB ▸ hy with hy | ⟨a, rfl⟩
    · exact hflat (le_antisymm h2 ((hfP y hy).ge.trans h1))
    have h3 : -√(1 - (a.2 : ℝ) ^ 2) ≤ s := hfA a ▸ h1
    have h4 : s ≤ 0 := h2
    have h0 : (0 : ℝ) ≤ 1 - (a.2 : ℝ) ^ 2 := by nlinarith [a.2.2.1, a.2.2.2]
    let u : HalfDisc := ⟨⟨a.2, s + √(1 - (a.2 : ℝ) ^ 2)⟩, by simp only; linarith, by
      rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
      simp only
      nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg (1 - (a.2 : ℝ) ^ 2)]⟩
    refine ⟨Sum.inr (a.1, u), congrArg e (Subtype.ext (Prod.ext rfl ?_))⟩
    show s + √(1 - (a.2 : ℝ) ^ 2) - √(1 - (a.2 : ℝ) ^ 2) = s
    ring
  · exact he ⟨(x, 0), Or.inl rfl⟩ (hB ▸ Or.inl hx) (hfP x hx).symm
  · refine he ⟨j (a.1, HalfDisc.ofReal a.2), hjm _⟩ (hB.superset (Or.inr (mem_range_self _))) ?_
    show (0 : ℝ) - √(1 - (a.2 : ℝ) ^ 2) = f (A a)
    rw [hfA, zero_sub]
  · exact congrArg (fun z => z.1.1) (e.injective h)
  · exact hji (congrArg Subtype.val (e.injective h))
  · show e _ = e _ ↔ _
    rw [e.injective.eq_iff, Subtype.ext_iff, Prod.ext_iff, and_comm, ← a.2.im_eq_iff]
    exact and_congr_left' (eq_comm.trans sub_eq_zero)

end StatementNotions.StateSurfaceGuts
