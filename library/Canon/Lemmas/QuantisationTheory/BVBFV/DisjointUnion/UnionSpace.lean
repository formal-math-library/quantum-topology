/-
The residual fields of a disjoint union.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.CrossForm
import Canon.Lemmas.FieldTheory.BVBFV.WedgeIntegralLinear
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.PairForms
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.SphereLimit
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphStates

/-!
# The sum of gauge-fixing data on a disjoint union

Residual fields and propagators of two pieces make those of their disjoint union.

## Main definitions

* `QuantisationTheory.BVBFV.Union.unionChi`, `QuantisationTheory.BVBFV.Union.unionChiDual`: the forms
  of the residual fields.
* `QuantisationTheory.BVBFV.Union.unionDifferential`: the matrix of the differential.

## Main results

* `QuantisationTheory.BVBFV.Union.unionDuality`: the two families are dual.
* `QuantisationTheory.BVBFV.Union.exists_unionCycle`,
  `QuantisationTheory.BVBFV.Union.exists_unionPrimitive`: they compute the relative cohomology.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open _root_.BVBFV
open FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) [IsEmpty G.S]
  (W₁ : ResidualSpace P₁) (W₂ : ResidualSpace P₂)

/-- The forms of the `A`-fields. -/
def unionChi : ∀ r : W₁.Res ⊕ W₂.Res,
    Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (Sum.elim W₁.deg W₂.deg r)
  | Sum.inl s => unionA G (W₁.chi s) 0
  | Sum.inr s => unionA G 0 (W₂.chi s)

/-- The forms of the `B`-fields. -/
def unionChiDual : ∀ r : W₁.Res ⊕ W₂.Res,
    Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart
      (n + 1 - Sum.elim W₁.deg W₂.deg r)
  | Sum.inl s => unionB G (W₁.chiDual s) 0
  | Sum.inr s => unionB G 0 (W₂.chiDual s)

/-- The matrix of the differential. -/
def unionDifferential : W₁.Res ⊕ W₂.Res → W₁.Res ⊕ W₂.Res → ℝ
  | Sum.inl a, Sum.inl b => W₁.differential a b
  | Sum.inr a, Sum.inr b => W₂.differential a b
  | _, _ => 0

omit [IsEmpty G.S] in
/-- The value of a form on the image of vectors of the first piece. -/
theorem apply_left {q : ℕ} (η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
    (a : P₁.M) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    η ((G.fold ∘ Sum.inl) a)
        (fun i => mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) a (v i)) =
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) η a v := rfl

omit [IsEmpty G.S] in
/-- The pull-back of a form given at one degree, as the product of one factor. -/
theorem wedgeValue_map {A : PolarisedManifold n} (f : A.M → P.M) {q m : ℕ} (hqm : q = m)
    (η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
    {η' : (x : A.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (he : Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f η = η') (a : A.M)
    (v : Fin m → EuclideanSpace ℝ (Fin (n + 1))) :
    wedgeValue [(⟨q, η (f a)⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1))))]
        (fun i => mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f a (v i)) =
      wedgeValue [(⟨q, η' a⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1))))] v := by
  subst hqm he
  exact (wedgeValue_singleton_apply (V := EuclideanSpace ℝ (Fin (n + 1))) _ _).trans
    (wedgeValue_singleton_apply (V := EuclideanSpace ℝ (Fin (n + 1)))
      (Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f η a) v).symm

omit [IsEmpty G.S] in
/-- The product of one zero factor. -/
theorem wedgeValue_zero {q m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin (n + 1))) :
    wedgeValue [(⟨q, (0 : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ)⟩ :
      HomForm (EuclideanSpace ℝ (Fin (n + 1))))] v = 0 := by
  by_cases h : q = m
  · subst h
    rw [wedgeValue_singleton_apply]
    rfl
  · rw [wedgeValue, dif_neg]
    simpa [degreeSum] using h

/-- The forms of the `A`-fields on the first piece. -/
theorem pullback_left_unionChi_inl (s : W₁.Res) :
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl)
      (unionChi G W₁ W₂ (Sum.inl s)).1 = (W₁.chi s).1 := pullback_left_unionForm G _ _

/-- Those of the second piece vanish there. -/
theorem pullback_left_unionChi_inr (s : W₂.Res) :
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl)
      (unionChi G W₁ W₂ (Sum.inr s)).1 = 0 := pullback_left_unionForm G _ _

/-- Those of the first piece vanish on the second. -/
theorem pullback_right_unionChi_inl (s : W₁.Res) :
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr)
      (unionChi G W₁ W₂ (Sum.inl s)).1 = 0 := pullback_right_unionForm G _ _

/-- The forms of the `A`-fields on the second piece. -/
theorem pullback_right_unionChi_inr (s : W₂.Res) :
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr)
      (unionChi G W₁ W₂ (Sum.inr s)).1 = (W₂.chi s).1 := pullback_right_unionForm G _ _

/-- The forms of the `B`-fields on the first piece. -/
theorem pullback_left_unionChiDual_inl (s : W₁.Res) :
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl)
      (unionChiDual G W₁ W₂ (Sum.inl s)).1 = (W₁.chiDual s).1 := pullback_left_unionForm G _ _

/-- Those of the second piece vanish there. -/
theorem pullback_left_unionChiDual_inr (s : W₂.Res) :
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl)
      (unionChiDual G W₁ W₂ (Sum.inr s)).1 = 0 := pullback_left_unionForm G _ _

/-- Those of the first piece vanish on the second. -/
theorem pullback_right_unionChiDual_inl (s : W₁.Res) :
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr)
      (unionChiDual G W₁ W₂ (Sum.inl s)).1 = 0 := pullback_right_unionForm G _ _

/-- The forms of the `B`-fields on the second piece. -/
theorem pullback_right_unionChiDual_inr (s : W₂.Res) :
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr)
      (unionChiDual G W₁ W₂ (Sum.inr s)).1 = (W₂.chiDual s).1 := pullback_right_unionForm G _ _

omit [IsEmpty G.S] in
/-- A product with the zero form integrates to zero. -/
theorem wedgeIntegral_zero_left (A : PolarisedManifold n) {p q : ℕ}
    (ζ : (x : A.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) :
    A.wedgeIntegral (0 : (x : A.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ) ζ = 0 := by
  rw [← zero_smul ℝ (0 : (x : A.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ),
    PolarisedManifold.wedgeIntegral, integral_wedgeForms_smul_left, zero_mul]

omit [IsEmpty G.S] in
/-- A product with the zero form integrates to zero, in either order. -/
theorem wedgeIntegral_zero_right (A : PolarisedManifold n) {p q : ℕ}
    (η : (x : A.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ) :
    A.wedgeIntegral η (0 : (x : A.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) = 0 := by
  rw [← zero_smul ℝ (0 : (x : A.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ),
    PolarisedManifold.wedgeIntegral, integral_wedgeForms_smul_right, zero_mul]

/-- The two families are dual. -/
theorem unionDuality (r s : W₁.Res ⊕ W₂.Res)
    (h : Sum.elim W₁.deg W₂.deg r = Sum.elim W₁.deg W₂.deg s) :
    (r = s → P.wedgeIntegral (unionChiDual G W₁ W₂ r).1 (unionChi G W₁ W₂ s).1 = 1) ∧
      (r ≠ s → P.wedgeIntegral (unionChiDual G W₁ W₂ r).1 (unionChi G W₁ W₂ s).1 = 0) := by
  rw [G.wedgeIntegral_eq_add (unionChiDual G W₁ W₂ r).2.1 (unionChi G W₁ W₂ s).2.1]
  rcases r with a | a <;> rcases s with b | b
  · rw [pullback_left_unionChiDual_inl, pullback_left_unionChi_inl,
      pullback_right_unionChiDual_inl, pullback_right_unionChi_inl]
    obtain ⟨h₁, h₀⟩ := W₁.duality a b h
    exact ⟨fun e => by
        rw [← h₁ (Sum.inl_injective e)]
        exact (congrArg (_ + ·) (wedgeIntegral_zero_left P₂ _)).trans (add_zero _),
      fun e => by
        rw [← h₀ fun he => e (congrArg Sum.inl he)]
        exact (congrArg (_ + ·) (wedgeIntegral_zero_left P₂ _)).trans (add_zero _)⟩
  · rw [pullback_left_unionChi_inr, pullback_right_unionChiDual_inl]
    exact ⟨fun e => absurd e Sum.inl_ne_inr, fun _ => (congrArg₂ (· + ·)
      (wedgeIntegral_zero_right P₁ _) (wedgeIntegral_zero_left P₂ _)).trans (add_zero _)⟩
  · rw [pullback_left_unionChiDual_inr, pullback_right_unionChi_inl]
    exact ⟨fun e => absurd e Sum.inr_ne_inl, fun _ => (congrArg₂ (· + ·)
      (wedgeIntegral_zero_left P₁ _) (wedgeIntegral_zero_right P₂ _)).trans (add_zero _)⟩
  · rw [pullback_left_unionChiDual_inr, pullback_left_unionChi_inr,
      pullback_right_unionChiDual_inr, pullback_right_unionChi_inr]
    obtain ⟨h₁, h₀⟩ := W₂.duality a b h
    exact ⟨fun e => by
        rw [← h₁ (Sum.inr_injective e)]
        exact (congrArg (· + _) (wedgeIntegral_zero_left P₁ _)).trans (zero_add _),
      fun e => by
        rw [← h₀ fun he => e (congrArg Sum.inr he)]
        exact (congrArg (· + _) (wedgeIntegral_zero_left P₁ _)).trans (zero_add _)⟩

omit [IsEmpty G.S] in
/-- A combination of forms read on a piece. -/
theorem sum_wedgeValue_map {A : PolarisedManifold n} (f : A.M → P.M) {K : Type*} [Fintype K]
    {deg : K → ℕ} {m : ℕ} (c : K → ℝ) (hc : ∀ k, deg k ≠ m → c k = 0)
    {η : ∀ k, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (deg k)]→L[ℝ] ℝ}
    {η' : ∀ k, (x : A.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (deg k)]→L[ℝ] ℝ}
    (he : ∀ k, Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (η k) = η' k) (a : A.M)
    (v : Fin m → EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ k, c k * wedgeValue [(⟨deg k, η k (f a)⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1))))]
        (fun i => mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f a (v i)) =
      ∑ k, c k * wedgeValue [(⟨deg k, η' k a⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1))))] v := by
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : deg k = m
  · rw [wedgeValue_map f h (η k) (he k) a v]
  · rw [hc k h, zero_mul, zero_mul]

omit [IsEmpty G.S] in
/-- A combination of forms zero on a piece vanishes there. -/
theorem sum_wedgeValue_map_zero {A : PolarisedManifold n} (f : A.M → P.M) {K : Type*} [Fintype K]
    {deg : K → ℕ} {m : ℕ} (c : K → ℝ) (hc : ∀ k, deg k ≠ m → c k = 0)
    {η : ∀ k, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (deg k)]→L[ℝ] ℝ}
    (he : ∀ k, Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (η k) = 0) (a : A.M)
    (v : Fin m → EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ k, c k * wedgeValue [(⟨deg k, η k (f a)⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1))))]
      (fun i => mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f a (v i)) = 0 :=
  (sum_wedgeValue_map f c hc he a v).trans
    (Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (wedgeValue_zero v))

omit [IsEmpty G.S] in
/-- The derivative of the zero form, at a point. -/
theorem extDeriv_zero_apply (A : PolarisedManifold n) {q : ℕ} (a : A.M)
    (v : Fin (q + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    Manifold.extDeriv (𝓡∂ (n + 1))
      (0 : (x : A.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) a v = 0 :=
  congrArg (fun T : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (q + 1)]→L[ℝ] ℝ => T v)
    (congrFun (Manifold.extDerivLinear (𝓡∂ (n + 1)) A.M q).map_zero a)

/-- The differential of the forms of the `A`-fields. -/
theorem extDeriv_unionChi (r : W₁.Res ⊕ W₂.Res) (x : P.M)
    (w : Fin (Sum.elim W₁.deg W₂.deg r + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (unionChi G W₁ W₂ r).1 x w =
      ∑ s, unionDifferential W₁ W₂ r s *
        wedgeValue [⟨Sum.elim W₁.deg W₂.deg s, (unionChi G W₁ W₂ s).1 x⟩] w := by
  revert x w
  refine (forall_pieces G).2 ⟨fun a => ?_, fun a => ?_⟩
  · intro w
    choose v hv using fun i => (bijective_mfderiv_left G a).2 (w i)
    obtain rfl : (fun i => mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) a (v i)) = w :=
      funext hv
    refine (apply_left G _ a v).trans ?_
    rw [← Manifold.extDeriv_pullback (unionChi G W₁ W₂ r).2.1 G.contMDiff_fold_inl,
      Fintype.sum_sum_type]
    rcases r with r | r
    · rw [pullback_left_unionChi_inl]
      exact (W₁.extDeriv_chi r a v).trans ((add_zero _).symm.trans (congrArg₂ (· + ·)
        (sum_wedgeValue_map (G.fold ∘ Sum.inl) _ (W₁.differential_eq_zero r)
          (η := fun s => (unionChi G W₁ W₂ (Sum.inl s)).1)
          (pullback_left_unionChi_inl G W₁ W₂) a v).symm
        (Finset.sum_eq_zero fun s _ => zero_mul _).symm))
    · rw [pullback_left_unionChi_inr]
      exact (extDeriv_zero_apply P₁ a v).trans ((add_zero (0 : ℝ)).symm.trans (congrArg₂ (· + ·)
        (Finset.sum_eq_zero fun s _ => zero_mul _).symm
        (sum_wedgeValue_map_zero (G.fold ∘ Sum.inl) _ (W₂.differential_eq_zero r)
          (η := fun s => (unionChi G W₁ W₂ (Sum.inr s)).1)
          (pullback_left_unionChi_inr G W₁ W₂) a v).symm))
  · intro w
    choose v hv using fun i => (bijective_mfderiv_right G a).2 (w i)
    obtain rfl : (fun i => mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) a (v i)) = w :=
      funext hv
    show Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr)
      (Manifold.extDeriv (𝓡∂ (n + 1)) (unionChi G W₁ W₂ r).1) a v = _
    rw [← Manifold.extDeriv_pullback (unionChi G W₁ W₂ r).2.1 G.contMDiff_fold_inr,
      Fintype.sum_sum_type]
    rcases r with r | r
    · rw [pullback_right_unionChi_inl]
      exact (extDeriv_zero_apply P₂ a v).trans ((add_zero (0 : ℝ)).symm.trans (congrArg₂ (· + ·)
        (sum_wedgeValue_map_zero (G.fold ∘ Sum.inr) _ (W₁.differential_eq_zero r)
          (η := fun s => (unionChi G W₁ W₂ (Sum.inl s)).1)
          (pullback_right_unionChi_inl G W₁ W₂) a v).symm
        (Finset.sum_eq_zero fun s _ => zero_mul _).symm))
    · rw [pullback_right_unionChi_inr]
      exact (W₂.extDeriv_chi r a v).trans ((zero_add _).symm.trans (congrArg₂ (· + ·)
        (Finset.sum_eq_zero fun s _ => zero_mul _).symm
        (sum_wedgeValue_map (G.fold ∘ Sum.inr) _ (W₂.differential_eq_zero r)
          (η := fun s => (unionChi G W₁ W₂ (Sum.inr s)).1)
          (pullback_right_unionChi_inr G W₁ W₂) a v).symm))

omit [IsEmpty G.S] in
/-- The coefficient of the transposed differential lives in one degree. -/
theorem transposeCoefficient_eq_zero {A : PolarisedManifold n} (W : ResidualSpace A) (s r : W.Res)
    (h : n + 1 - W.deg r ≠ n + 1 - W.deg s + 1) :
    (-1 : ℝ) ^ (n + 1 + W.deg r) * W.differential r s = 0 := by
  have hs := W.deg_le s
  have hr := W.deg_le r
  exact mul_eq_zero_of_right _ (W.differential_eq_zero r s (by omega))

/-- The differential of the forms of the `B`-fields. -/
theorem extDeriv_unionChiDual (s : W₁.Res ⊕ W₂.Res) (x : P.M)
    (w : Fin (n + 1 - Sum.elim W₁.deg W₂.deg s + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (unionChiDual G W₁ W₂ s).1 x w =
      ∑ r, (-1) ^ (n + 1 + Sum.elim W₁.deg W₂.deg r) * unionDifferential W₁ W₂ r s *
        wedgeValue [⟨n + 1 - Sum.elim W₁.deg W₂.deg r, (unionChiDual G W₁ W₂ r).1 x⟩] w := by
  revert x w
  refine (forall_pieces G).2 ⟨fun a => ?_, fun a => ?_⟩
  · intro w
    choose v hv using fun i => (bijective_mfderiv_left G a).2 (w i)
    obtain rfl : (fun i => mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) a (v i)) = w :=
      funext hv
    refine (apply_left G _ a v).trans ?_
    rw [← Manifold.extDeriv_pullback (unionChiDual G W₁ W₂ s).2.1 G.contMDiff_fold_inl,
      Fintype.sum_sum_type]
    rcases s with s | s
    · rw [pullback_left_unionChiDual_inl]
      exact (W₁.extDeriv_chiDual s a v).trans ((add_zero _).symm.trans (congrArg₂ (· + ·)
        (sum_wedgeValue_map (G.fold ∘ Sum.inl) _ (transposeCoefficient_eq_zero W₁ s)
          (η := fun r => (unionChiDual G W₁ W₂ (Sum.inl r)).1)
          (pullback_left_unionChiDual_inl G W₁ W₂) a v).symm
        (Finset.sum_eq_zero fun r _ => mul_eq_zero_of_left (mul_zero _) _).symm))
    · rw [pullback_left_unionChiDual_inr]
      exact (extDeriv_zero_apply P₁ a v).trans ((add_zero (0 : ℝ)).symm.trans (congrArg₂ (· + ·)
        (Finset.sum_eq_zero fun r _ => mul_eq_zero_of_left (mul_zero _) _).symm
        (sum_wedgeValue_map_zero (G.fold ∘ Sum.inl) _ (transposeCoefficient_eq_zero W₂ s)
          (η := fun r => (unionChiDual G W₁ W₂ (Sum.inr r)).1)
          (pullback_left_unionChiDual_inr G W₁ W₂) a v).symm))
  · intro w
    choose v hv using fun i => (bijective_mfderiv_right G a).2 (w i)
    obtain rfl : (fun i => mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) a (v i)) = w :=
      funext hv
    show Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr)
      (Manifold.extDeriv (𝓡∂ (n + 1)) (unionChiDual G W₁ W₂ s).1) a v = _
    rw [← Manifold.extDeriv_pullback (unionChiDual G W₁ W₂ s).2.1 G.contMDiff_fold_inr,
      Fintype.sum_sum_type]
    rcases s with s | s
    · rw [pullback_right_unionChiDual_inl]
      exact (extDeriv_zero_apply P₂ a v).trans ((add_zero (0 : ℝ)).symm.trans (congrArg₂ (· + ·)
        (sum_wedgeValue_map_zero (G.fold ∘ Sum.inr) _ (transposeCoefficient_eq_zero W₁ s)
          (η := fun r => (unionChiDual G W₁ W₂ (Sum.inl r)).1)
          (pullback_right_unionChiDual_inl G W₁ W₂) a v).symm
        (Finset.sum_eq_zero fun r _ => mul_eq_zero_of_left (mul_zero _) _).symm))
    · rw [pullback_right_unionChiDual_inr]
      exact (W₂.extDeriv_chiDual s a v).trans ((zero_add _).symm.trans (congrArg₂ (· + ·)
        (Finset.sum_eq_zero fun r _ => mul_eq_zero_of_left (mul_zero _) _).symm
        (sum_wedgeValue_map (G.fold ∘ Sum.inr) _ (transposeCoefficient_eq_zero W₂ s)
          (η := fun r => (unionChiDual G W₁ W₂ (Sum.inr r)).1)
          (pullback_right_unionChiDual_inr G W₁ W₂) a v).symm))

/-- Closed forms which are combinations on the pieces give one on the union. -/
theorem value_unionClosedA {q : ℕ} {a : W₁.Res → ℝ} {b : W₂.Res → ℝ} {β₁ : P₁.closedA q}
    {β₂ : P₂.closedA q} (ha : ∀ r, W₁.deg r ≠ q → a r = 0) (hb : ∀ r, W₂.deg r ≠ q → b r = 0)
    (h₁ : ∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      β₁.1.1 x w = ∑ r, a r * wedgeValue [⟨W₁.deg r, (W₁.chi r).1 x⟩] w)
    (h₂ : ∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      β₂.1.1 x w = ∑ r, b r * wedgeValue [⟨W₂.deg r, (W₂.chi r).1 x⟩] w)
    (x : P.M) (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    (unionClosedA G β₁ β₂).1.1 x w = ∑ r, Sum.elim a b r *
      wedgeValue [⟨Sum.elim W₁.deg W₂.deg r, (unionChi G W₁ W₂ r).1 x⟩] w := by
  revert x w
  refine (forall_pieces G).2 ⟨fun c => ?_, fun c => ?_⟩
  · intro w
    choose v hv using fun i => (bijective_mfderiv_left G c).2 (w i)
    obtain rfl : (fun i => mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) c (v i)) = w :=
      funext hv
    refine (apply_left G _ c v).trans ?_
    rw [show (unionClosedA G β₁ β₂).1.1 = unionForm G β₁.1.1 β₂.1.1 from rfl,
      pullback_left_unionForm, Fintype.sum_sum_type]
    exact (h₁ c v).trans ((add_zero _).symm.trans (congrArg₂ (· + ·)
      (sum_wedgeValue_map (G.fold ∘ Sum.inl) _ ha
        (η := fun r => (unionChi G W₁ W₂ (Sum.inl r)).1)
        (pullback_left_unionChi_inl G W₁ W₂) c v).symm
      (sum_wedgeValue_map_zero (G.fold ∘ Sum.inl) _ hb
        (η := fun r => (unionChi G W₁ W₂ (Sum.inr r)).1)
        (pullback_left_unionChi_inr G W₁ W₂) c v).symm))
  · intro w
    choose v hv using fun i => (bijective_mfderiv_right G c).2 (w i)
    obtain rfl : (fun i => mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) c (v i)) = w :=
      funext hv
    show Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr)
      (unionClosedA G β₁ β₂).1.1 c v = _
    rw [show (unionClosedA G β₁ β₂).1.1 = unionForm G β₁.1.1 β₂.1.1 from rfl,
      pullback_right_unionForm, Fintype.sum_sum_type]
    exact (h₂ c v).trans ((zero_add _).symm.trans (congrArg₂ (· + ·)
      (sum_wedgeValue_map_zero (G.fold ∘ Sum.inr) _ ha
        (η := fun r => (unionChi G W₁ W₂ (Sum.inl r)).1)
        (pullback_right_unionChi_inl G W₁ W₂) c v).symm
      (sum_wedgeValue_map (G.fold ∘ Sum.inr) _ hb
        (η := fun r => (unionChi G W₁ W₂ (Sum.inr r)).1)
        (pullback_right_unionChi_inr G W₁ W₂) c v).symm))

omit [IsEmpty G.S] in
/-- A sum of cycles is a cycle, and a sum of boundaries a boundary. -/
theorem sum_unionDifferential (a : W₁.Res → ℝ) (b : W₂.Res → ℝ) (s : W₁.Res ⊕ W₂.Res) :
    ∑ r, Sum.elim a b r * unionDifferential W₁ W₂ r s =
      Sum.elim (fun s => ∑ r, a r * W₁.differential r s)
        (fun s => ∑ r, b r * W₂.differential r s) s := by
  rcases s with s | s <;> rw [Fintype.sum_sum_type]
  · exact (congrArg (_ + ·) (Finset.sum_eq_zero fun r _ => mul_zero _)).trans (add_zero _)
  · exact (congrArg (· + _) (Finset.sum_eq_zero fun r _ => mul_zero _)).trans (zero_add _)

/-- Every class of the union is that of a cycle. -/
theorem exists_unionCycle (q : ℕ) (α : P.closedA q) : ∃ a : W₁.Res ⊕ W₂.Res → ℝ,
    (∀ r, Sum.elim W₁.deg W₂.deg r ≠ q → a r = 0) ∧
      (∀ s, ∑ r, a r * unionDifferential W₁ W₂ r s = 0) ∧
      ∃ β : P.closedA q, P.classA q β = P.classA q α ∧
        ∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))), β.1.1 x w =
          ∑ r, a r * wedgeValue [⟨Sum.elim W₁.deg W₂.deg r, (unionChi G W₁ W₂ r).1 x⟩] w := by
  obtain ⟨res₁, -, hres₁, -⟩ := G.exists_restrictionA q
  obtain ⟨res₂, -, hres₂, -⟩ := exists_restrictionA_right G q
  obtain ⟨a, ha, hac, β₁, hβ₁, hv₁⟩ := W₁.exists_cycle q (res₁ α)
  obtain ⟨b, hb, hbc, β₂, hβ₂, hv₂⟩ := W₂.exists_cycle q (res₂ α)
  refine ⟨Sum.elim a b, fun r => ?_, fun s => ?_, unionClosedA G β₁ β₂, ?_,
    value_unionClosedA G W₁ W₂ ha hb hv₁ hv₂⟩
  · rcases r with r | r
    exacts [ha r, hb r]
  · rw [sum_unionDifferential]
    rcases s with s | s
    exacts [hac s, hbc s]
  · refine sub_eq_zero.1 ((map_sub (P.classA q) (unionClosedA G β₁ β₂) α).symm.trans
      ((classA_eq_zero_iff G (unionClosedA G β₁ β₂ - α)
      (α₁ := β₁ - res₁ α) (α₂ := β₂ - res₂ α) ?_ ?_).2 ⟨?_, ?_⟩))
    · show β₁.1.1 - (res₁ α).1.1 = Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl)
        (unionForm G β₁.1.1 β₂.1.1 - α.1.1)
      exact ((Manifold.pullback_sub _ _ _).trans (congrArg₂ (· - ·) (pullback_left_unionForm G _ _)
        (hres₁ α).symm)).symm
    · show β₂.1.1 - (res₂ α).1.1 = Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr)
        (unionForm G β₁.1.1 β₂.1.1 - α.1.1)
      exact ((Manifold.pullback_sub _ _ _).trans (congrArg₂ (· - ·) (pullback_right_unionForm G _ _)
        (hres₂ α).symm)).symm
    · exact (map_sub (P₁.classA q) β₁ (res₁ α)).trans (sub_eq_zero.2 hβ₁)
    · exact (map_sub (P₂.classA q) β₂ (res₂ α)).trans (sub_eq_zero.2 hβ₂)

/-- A cycle with exact form is a boundary. -/
theorem exists_unionPrimitive (q : ℕ) (a : W₁.Res ⊕ W₂.Res → ℝ) (β : P.closedA q)
    (ha : ∀ r, Sum.elim W₁.deg W₂.deg r ≠ q → a r = 0)
    (hβ : ∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))), β.1.1 x w =
      ∑ r, a r * wedgeValue [⟨Sum.elim W₁.deg W₂.deg r, (unionChi G W₁ W₂ r).1 x⟩] w)
    (h0 : P.classA q β = 0) :
    ∃ c : W₁.Res ⊕ W₂.Res → ℝ, ∀ s, ∑ r, c r * unionDifferential W₁ W₂ r s = a s := by
  obtain ⟨res₁, -, hres₁, -⟩ := G.exists_restrictionA q
  obtain ⟨res₂, -, hres₂, -⟩ := exists_restrictionA_right G q
  obtain ⟨z₁, z₂⟩ := (classA_eq_zero_iff G β (hres₁ β) (hres₂ β)).1 h0
  obtain ⟨c₁, hc₁⟩ := W₁.exists_primitive q (a ∘ Sum.inl) (res₁ β) (fun r => ha (Sum.inl r))
    (fun x v => by
      rw [hres₁]
      refine (hβ _ _).trans ?_
      rw [Fintype.sum_sum_type]
      exact (congrArg₂ (· + ·)
        (sum_wedgeValue_map (G.fold ∘ Sum.inl) _ (fun r => ha (Sum.inl r))
          (η := fun r => (unionChi G W₁ W₂ (Sum.inl r)).1)
          (pullback_left_unionChi_inl G W₁ W₂) x v)
        (sum_wedgeValue_map_zero (G.fold ∘ Sum.inl) _ (fun r => ha (Sum.inr r))
          (η := fun r => (unionChi G W₁ W₂ (Sum.inr r)).1)
          (pullback_left_unionChi_inr G W₁ W₂) x v)).trans (add_zero _)) z₁
  obtain ⟨c₂, hc₂⟩ := W₂.exists_primitive q (a ∘ Sum.inr) (res₂ β) (fun r => ha (Sum.inr r))
    (fun x v => by
      rw [hres₂]
      refine (hβ _ _).trans ?_
      rw [Fintype.sum_sum_type]
      exact (congrArg₂ (· + ·)
        (sum_wedgeValue_map_zero (G.fold ∘ Sum.inr) _ (fun r => ha (Sum.inl r))
          (η := fun r => (unionChi G W₁ W₂ (Sum.inl r)).1)
          (pullback_right_unionChi_inl G W₁ W₂) x v)
        (sum_wedgeValue_map (G.fold ∘ Sum.inr) _ (fun r => ha (Sum.inr r))
          (η := fun r => (unionChi G W₁ W₂ (Sum.inr r)).1)
          (pullback_right_unionChi_inr G W₁ W₂) x v)).trans (zero_add _)) z₂
  refine ⟨Sum.elim c₁ c₂, fun s => ?_⟩
  rw [sum_unionDifferential]
  rcases s with s | s
  exacts [hc₁ s, hc₂ s]

end QuantisationTheory.BVBFV.Union
