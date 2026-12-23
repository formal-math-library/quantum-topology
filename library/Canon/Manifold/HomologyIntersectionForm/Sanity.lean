/-
Tests for the intersection form on middle homology.
-/
import Canon.Manifold.HomologyIntersectionForm
import Canon.Lemmas.Manifold.HomologyIntersectionForm
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Bordism.TorusHomologyPairing
import Canon.Manifold.FundamentalCycle.Sanity
import Canon.Manifold.HomologyIntersectionForm.Witnesses.Annulus
import Canon.Manifold.Models.ClosedBallSignature

/-!
# Tests for `Manifold.IsHomologyIntersectionForm`

* **Dimension**: the manifold has twice the degree of the homology, so the real line has no
  intersection form.
* **Uniqueness**: a manifold has at most one intersection form.
* **Symmetry**: the form is symmetric for even and skew for odd `k`, and classes of cycles in
  the boundary are in its radical on both sides.
* **Duality**: the value at `x`, `y` is the value on `y` of a cocycle dual to `x`.
* **Orientation**: reversing the orientation changes the sign of the form.
* **The torus**: the flat torus has an intersection form on its first homology, it is unique, it
  vanishes on the diagonal, and the circle in the first direction meets the circle in the second
  direction with sign `1`.
* **Boundary**: the closed ball of dimension four has the zero form on its second homology, and
  no other; so has the annulus on its first homology, which is not zero: classes that come from
  the boundary pair to zero.
-/

noncomputable section

namespace Manifold

open scoped Manifold
open AlgebraicTopology CategoryTheory

namespace HomologyIntersectionFormTest

universe u

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M} {k : ℕ}
  {Q Q' : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))}

/-- A manifold with an intersection form on `H_k` has dimension `2 k`. -/
theorem finrank_eq (h : IsHomologyIntersectionForm o Q) : Module.finrank ℝ E = k + k := by
  obtain ⟨⟨μ, hμ, -⟩, -⟩ := h
  exact hμ.1

/-- A manifold has at most one intersection form. -/
theorem unique (h : IsHomologyIntersectionForm o Q) (h' : IsHomologyIntersectionForm o Q') :
    Q = Q' := by
  obtain ⟨⟨μ, hμ, hsurj⟩, hQ⟩ := h
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  obtain ⟨α, hα⟩ := hsurj x
  obtain ⟨β, hβ⟩ := hsurj y
  rw [hQ μ α β x y hμ hα hβ, h'.2 μ α β x y hμ hα hβ]

/-- For a cocycle `β` capped with `μ` to the class `y`, the cup product of a cocycle `α` with `β`
takes on `μ` the value of the class of `α` on `y`. -/
theorem linearCombination_cup_eq_kronecker {p q : ℕ} {μ : singularChain M (p + q)}
    {β : singularCochain M ℤ q} {y : ((singularHomologyFunctor (ModuleCat.{u} ℤ) p).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    (h : IsHomologyIntersectionForm.IsCapClass μ β y) (α : singularCocyclesB ℤ M ℤ p) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) p q α.1 β) μ =
      singularCohomologyB.kronecker ℤ M ℤ p (Submodule.Quotient.mk α) y := by
  obtain ⟨c, rfl, hc⟩ := h
  exact (hc α.1).symm.trans (singularCocycleEval_homologyπ ℤ α c).symm

/-- The value at `x`, `y` is the value on `y` of a cocycle dual to `x`. -/
theorem eq_kronecker (h : IsHomologyIntersectionForm o Q) {μ : singularChain M (k + k)}
    (hμ : IsFundamentalCycle o μ) {α β : relativeCocycles ℤ M ℤ (I.boundary M) k}
    {x y : ((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    (hx : IsHomologyIntersectionForm.IsCapClass μ α.1 x)
    (hy : IsHomologyIntersectionForm.IsCapClass μ β.1 y) :
    Q x y = singularCohomologyB.kronecker ℤ M ℤ k
      (Submodule.Quotient.mk ⟨α.1, (Submodule.mem_inf.1 α.2).2⟩) y :=
  (h.2 μ α β x y hμ hx hy).trans (linearCombination_cup_eq_kronecker hy
      ⟨α.1, (Submodule.mem_inf.1 α.2).2⟩)

/-- The zero cochain caps every chain to the zero class. -/
theorem isCapClass_zero {p q : ℕ} (μ : singularChain M (p + q)) :
    IsHomologyIntersectionForm.IsCapClass μ (0 : singularCochain M ℤ q)
      (0 : ((singularHomologyFunctor (ModuleCat.{u} ℤ) p).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) := by
  refine ⟨0, map_zero _, fun φ => ?_⟩
  rw [map_zero, map_zero, map_zero]
  simp

/-- If `H_k` vanishes and there is a fundamental cycle, the zero form is the intersection
form. -/
theorem zero_of_subsingleton
    [Subsingleton (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))]
    {μ : singularChain M (k + k)} (hμ : IsFundamentalCycle o μ) :
    IsHomologyIntersectionForm o (0 : LinearMap.BilinForm ℤ
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) := by
  refine ⟨⟨μ, hμ, fun x => ⟨0, ?_⟩⟩, fun μ' α β x y _ hx hy => ?_⟩
  · rw [Subsingleton.elim x 0]
    exact isCapClass_zero μ
  · rw [linearCombination_cup_eq_kronecker hy ⟨α.1, (Submodule.mem_inf.1 α.2).2⟩,
      Subsingleton.elim y 0]
    exact (map_zero _).symm

/-- The cap class of `-α` with `-μ` is that of `α` with `μ`. -/
theorem isCapClass_neg {p q : ℕ} {μ : singularChain M (p + q)} {α : singularCochain M ℤ q}
    {x : ((singularHomologyFunctor (ModuleCat.{u} ℤ) p).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    (h : IsHomologyIntersectionForm.IsCapClass μ α x) :
    IsHomologyIntersectionForm.IsCapClass (-μ) (-α) x := by
  obtain ⟨c, hc, hev⟩ := h
  refine ⟨c, hc, fun φ => (hev φ).trans ?_⟩
  simp [map_neg, Finsupp.linearCombination_apply, Finsupp.sum]

/-- Reversing the orientation changes the sign of the intersection form. -/
theorem neg_orientation (h : IsHomologyIntersectionForm o Q) :
    IsHomologyIntersectionForm (-o) (-Q) := by
  obtain ⟨⟨μ, hμ, hsurj⟩, hQ⟩ := h
  refine ⟨⟨-μ, isFundamentalCycle_neg_iff.2 (by rwa [neg_neg]), fun x => ?_⟩,
    fun ν α β x y hν hx hy => ?_⟩
  · obtain ⟨α, hα⟩ := hsurj x
    exact ⟨-α, isCapClass_neg hα⟩
  · rw [LinearMap.neg_apply, LinearMap.neg_apply,
      hQ (-ν) (-α) (-β) x y (isFundamentalCycle_neg_iff.1 hν) (isCapClass_neg hx)
        (isCapClass_neg hy), Submodule.coe_neg, Submodule.coe_neg]
    simp [map_neg]

/-- The form is symmetric for even `k` and skew-symmetric for odd `k`. -/
theorem graded_symm (h : IsHomologyIntersectionForm o Q) :
    (∀ x y, Even k → Q x y = Q y x) ∧ ∀ x y, Odd k → Q x y = -Q y x := by
  refine ⟨fun x y hk => ?_, fun x y hk => ?_⟩
  · rw [h.apply_comm, (hk.mul_right k).neg_one_pow, one_mul]
  · rw [h.apply_comm, (hk.mul hk).neg_one_pow, neg_one_mul]

/-- The class of a cycle in the boundary pairs to zero with every class, on both sides. -/
theorem boundary_mem_radical (h : IsHomologyIntersectionForm o Q)
    (x) (c : (singularChainComplexB ℤ M).cycles k)
    (hc : singularChainLinearEquivFinsupp ℤ M k
      (((singularChainComplexB ℤ M).iCycles k).hom c) ∈ singularChainsIn M (I.boundary M) k) :
    Q x (((singularChainComplexB ℤ M).homologyπ k).hom c) = 0 ∧
      Q (((singularChainComplexB ℤ M).homologyπ k).hom c) x = 0 :=
  ⟨h.apply_eq_zero_of_mem_boundary x c hc,
    (h.apply_comm _ x).trans (mul_eq_zero_of_right _ (h.apply_eq_zero_of_mem_boundary x c hc))⟩

end General

section Line

/-- The real line has no intersection form, in any degree. -/
theorem not_real (k : ℕ) (o : Orientation 𝓘(ℝ, ℝ) ℝ)
    (Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ℝ))) :
    ¬ IsHomologyIntersectionForm o Q := fun h => by
  have h1 := finrank_eq h
  rw [Module.finrank_self] at h1
  omega

end Line

section Torus

/-- On a manifold without boundary every cochain is relative to the boundary. -/
theorem mem_relativeCochains_torus {n : ℕ} (φ : singularCochain (FlatTorus 2) ℤ n) :
    φ ∈ relativeCochains ℤ (FlatTorus 2) ℤ ((𝓡 2).boundary (FlatTorus 2)) n := by
  refine LinearMap.mem_ker.2 ((singularCochainMap_restrict_eq_zero_iff ℤ).2 fun σ hσ => ?_)
  have h := hσ stdSimplex.barycenter
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
  exact absurd h (Set.notMem_empty _)

/-- A class of a cap product with a fundamental cycle of the torus is the Poincaré dual. -/
theorem eq_dualMap {μ : singularChain (FlatTorus 2) (1 + 1)}
    (hμ : IsFundamentalCycle (FlatTorus.orientation 2) μ)
    (α : singularCocyclesB ℤ (FlatTorus 2) ℤ 1)
    {x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))}
    (hx : IsHomologyIntersectionForm.IsCapClass μ α.1 x) :
    x = FlatTorus.dualMap (Submodule.Quotient.mk α) := by
  obtain ⟨c, rfl, hc⟩ := hx
  refine (BordismB.ClosedOrientedManifold.isPoincareDual_poincareDualMap
    (M := BordismB.flatTorus) (q := 1) (p := 1) _).eq ?_ |>.symm
  exact ⟨μ, α, c, hμ, rfl, hc, rfl⟩

/-- **The torus.**  The pairing of its two circles by Poincaré duality is the intersection form
of the flat torus with its standard orientation. -/
theorem torus :
    IsHomologyIntersectionForm (FlatTorus.orientation 2) (k := 1) FlatTorus.homologyForm := by
  refine ⟨⟨FlatTorus.fundamentalCycle, FlatTorus.isFundamentalCycle_fundamentalCycle,
    fun x => ?_⟩, fun μ α β x y hμ hx hy => ?_⟩
  · obtain ⟨γ, rfl⟩ := FlatTorus.dualMap_surjective x
    obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
    obtain ⟨c, hc, hcl⟩ := exists_cycles_singularChainEval_eq_cochainCup (p := 1) α.1
      (mem_singularCocycles.1 α.2) FlatTorus.fundamentalCycle
      (FlatTorus.isFundamentalCycle_fundamentalCycle.boundary_eq_zero)
    exact ⟨⟨α.1, mem_relativeCochains_torus _, α.2⟩, c, hcl.trans
      ((BordismB.ClosedOrientedManifold.isPoincareDual_mk_iff (M := BordismB.flatTorus) (q := 1)
        (p := 1) α FlatTorus.isFundamentalCycle_fundamentalCycle).1
          (BordismB.ClosedOrientedManifold.isPoincareDual_poincareDualMap _)).symm, hc⟩
  · have hx' := eq_dualMap hμ ⟨α.1, (Submodule.mem_inf.1 α.2).2⟩ hx
    have hy' := eq_dualMap hμ ⟨β.1, (Submodule.mem_inf.1 β.2).2⟩ hy
    rw [linearCombination_cup_eq_kronecker hy ⟨α.1, (Submodule.mem_inf.1 α.2).2⟩, hx', hy']
    exact (FlatTorus.homologyForm_dualMap _ _).trans (FlatTorus.kronecker_dualMap _ _).symm

/-- The intersection form of the torus with its orientation reversed is minus that of the
torus. -/
theorem torus_neg :
    IsHomologyIntersectionForm (-FlatTorus.orientation 2) (k := 1) (-FlatTorus.homologyForm) :=
  neg_orientation torus

/-- Every intersection form of the torus takes the value `1` on the circle in the first
direction and the circle in the second, `-1` in the other order, and `0` on the diagonal. -/
theorem torus_values
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2)))}
    (h : IsHomologyIntersectionForm (FlatTorus.orientation 2) Q) :
    Q FlatTorus.circleOne FlatTorus.circleTwo = 1 ∧
      Q FlatTorus.circleTwo FlatTorus.circleOne = -1 ∧ ∀ x, Q x x = 0 := by
  rw [unique h torus]
  exact ⟨FlatTorus.homologyForm_circleOne_circleTwo, FlatTorus.homologyForm_circleTwo_circleOne,
    FlatTorus.homologyForm_self⟩

/-- The zero form is not the intersection form of the torus. -/
theorem not_torus_zero : ¬ IsHomologyIntersectionForm (FlatTorus.orientation 2) (k := 1)
    (0 : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2)))) := fun h => by
  have h1 := (torus_values h).1
  simp at h1

/-- The torus with its orientation reversed does not have the form of the torus. -/
theorem not_torus_wrong_orientation :
    ¬ IsHomologyIntersectionForm (-FlatTorus.orientation 2) (k := 1) FlatTorus.homologyForm :=
  fun h => by
  have h1 := congrArg (fun Q => Q FlatTorus.circleOne FlatTorus.circleTwo) (unique h torus_neg)
  simp [FlatTorus.homologyForm_circleOne_circleTwo] at h1

end Torus

section Ball

/-- **A manifold with boundary.**  The closed ball of dimension four has the zero intersection
form on its second homology, and no other. -/
theorem ball_four (Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (ClosedBall 4)))) :
    IsHomologyIntersectionForm (ClosedBall.orientation 4) Q ↔ Q = 0 := by
  have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (ClosedBall 4))) :=
    subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ))
      two_ne_zero (ClosedBall 4)
  have h0 := zero_of_subsingleton (k := 2) (ClosedBall.isFundamentalCycle_ballChain 4)
  exact ⟨fun h => unique h h0, fun h => h ▸ h0⟩

end Ball

section Annulus

/-- **A manifold with boundary and middle homology.**  The first homology of the annulus is not
zero, and its intersection form is the zero form and no other: the form is degenerate. -/
theorem annulus :
    (∃ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Annulus.cyl.carrier), x ≠ 0) ∧
      ∀ Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Annulus.cyl.carrier)),
        IsHomologyIntersectionForm Annulus.cyl.orientation (k := 1) Q ↔ Q = 0 :=
  ⟨Annulus.exists_ne_zero, fun _ =>
    ⟨fun h => unique h Annulus.isHomologyIntersectionForm_zero,
      fun h => h ▸ Annulus.isHomologyIntersectionForm_zero⟩⟩

end Annulus

end HomologyIntersectionFormTest

end Manifold

end
