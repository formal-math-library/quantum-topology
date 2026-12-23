/-
Cap classes of relative cocycles and the intersection form on middle homology.
-/
import Canon.Lemmas.RelativeCohomology.CapCycle
import Canon.Lemmas.RelativeCohomology.CupComm
import Canon.Manifold.HomologyIntersectionForm

/-!
# Cap classes and the intersection form on middle homology

Let `M` be an oriented manifold whose fundamental cycles differ by boundaries and chains in
`∂M`.  Then a relative cocycle of `(M, ∂M)` has one cap class, the same with every fundamental
cycle, and if every middle homology class is a cap class there is exactly one intersection form.
Its value on two classes is the value of a dual cocycle of the first on the second.

## Main results

* `Manifold.IsHomologyIntersectionForm.exists_isCapClass`: every relative cocycle has a cap
  class.
* `Manifold.IsHomologyIntersectionForm.IsCapClass.eq_singularCocycleEval`: cup products on the
  fundamental cycle are values of cocycles on cap classes.
* `Manifold.existsUnique_isHomologyIntersectionForm`: existence and uniqueness of the form.
* `Manifold.IsHomologyIntersectionForm.apply_eq_singularCocycleEval`: the value of the form.
-/

open scoped Manifold
open AlgebraicTopology

noncomputable section

namespace Manifold

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

namespace IsHomologyIntersectionForm

variable {p q : ℕ} {μ : singularChain M (p + q)} {α : singularCochain M ℤ q}

omit [ChartedSpace H M] [IsManifold I 1 M] in
/-- A cap class is the class of the cap product chain. -/
theorem IsCapClass.eq_cycleClass {x} (h : IsCapClass μ α x) :
    x = cycleClass ℤ (singularChainComplexB ℤ M) p
      ((singularChainLinearEquivFinsupp ℤ M p).symm (capChain p q (p + q) α μ)) := by
  obtain ⟨c, rfl, hc⟩ := h
  exact homologyπ_eq_cycleClass_capChain α μ c hc

omit [ChartedSpace H M] [IsManifold I 1 M] in
/-- A cochain has at most one cap class with a given chain. -/
theorem IsCapClass.eq {x y} (hx : IsCapClass μ α x) (hy : IsCapClass μ α y) : x = y :=
  hx.eq_cycleClass.trans hy.eq_cycleClass.symm

omit [IsManifold I 1 M] in
/-- Every relative cocycle has a cap class with a chain whose boundary lies in `∂M`. -/
theorem exists_isCapClass (hα : α ∈ relativeCocycles ℤ M ℤ (I.boundary M) q)
    (hμ : singularChainBoundary M (p + q) μ ∈
      singularChainsIn M (I.boundary M) (p + q - 1)) :
    ∃ x, IsCapClass μ α x := by
  obtain ⟨c, hc, -⟩ := exists_cycles_iCycles_eq_symm (capChain p q (p + q) α μ)
    (singularChainBoundary_capChain_of_mem_relativeCocycles p q _ rfl hα hμ)
  refine ⟨_, c, rfl, fun φ => ?_⟩
  rw [hc, singularChainEval_symm_apply, linearCombination_capChain_eq_cochainCupAux,
    cochainCup_eq_cochainCupAux]

omit [IsManifold I 1 M] in
/-- The cap class of a relative cocycle is the class of the cap product chain. -/
theorem isCapClass_iff (hα : α ∈ relativeCocycles ℤ M ℤ (I.boundary M) q)
    (hμ : singularChainBoundary M (p + q) μ ∈
      singularChainsIn M (I.boundary M) (p + q - 1)) {x} :
    IsCapClass μ α x ↔ x = cycleClass ℤ (singularChainComplexB ℤ M) p
      ((singularChainLinearEquivFinsupp ℤ M p).symm (capChain p q (p + q) α μ)) := by
  refine ⟨IsCapClass.eq_cycleClass, ?_⟩
  rintro rfl
  obtain ⟨y, hy⟩ := exists_isCapClass hα hμ
  rwa [← hy.eq_cycleClass]

omit [IsManifold I 1 M] in
/-- The cap class is the same with chains which differ by a boundary and a chain in `∂M`. -/
theorem IsCapClass.of_sub_sub_mem {x} (h : IsCapClass μ α x)
    (hα : α ∈ relativeCocycles ℤ M ℤ (I.boundary M) q)
    (hμ : singularChainBoundary M (p + q) μ ∈
      singularChainsIn M (I.boundary M) (p + q - 1))
    {μ' : singularChain M (p + q)}
    (hμ' : singularChainBoundary M (p + q) μ' ∈
      singularChainsIn M (I.boundary M) (p + q - 1))
    {v : singularChain M (p + q)} (hv : v ∈ singularChainsIn M (I.boundary M) (p + q))
    {w : singularChain M (p + q + 1)}
    (hw : singularChainBoundary M (p + q + 1) w = μ - μ' - v) : IsCapClass μ' α x := by
  obtain ⟨y, hy⟩ := exists_isCapClass hα hμ'
  have hxy : x = y := by
    rw [h.eq_cycleClass, hy.eq_cycleClass,
      cycleClass_capChain_eq_of_sub_sub_mem hα hμ hμ' hv hw]
  rwa [hxy]

omit [ChartedSpace H M] [IsManifold I 1 M] in
/-- The value on `μ` of the cup product of a cocycle with `α` is the value of the cocycle on the
cap class of `α`. -/
theorem IsCapClass.eq_singularCocycleEval {x} (h : IsCapClass μ α x)
    (φ : singularCocyclesB ℤ M ℤ p) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) p q φ.1 α) μ =
      singularCocycleEval ℤ p φ x := by
  obtain ⟨c, rfl, hc⟩ := h
  rw [singularCocycleEval_homologyπ]
  exact (hc φ.1).symm

end IsHomologyIntersectionForm

open IsHomologyIntersectionForm

variable {k : ℕ} {o : Orientation I M}

omit [IsManifold I 1 M] in
/-- The cup products of two relative cocycles in either order take on a relative cycle values
which differ by the sign `(-1) ^ (k k)`. -/
theorem linearCombination_cochainCup_comm_of_mem_relativeCocycles
    {μ : singularChain M (k + k)} {α β : singularCochain M ℤ k}
    (hμ : singularChainBoundary M (k + k) μ ∈ singularChainsIn M (I.boundary M) (k + k - 1))
    (hα : α ∈ relativeCocycles ℤ M ℤ (I.boundary M) k)
    (hβ : β ∈ relativeCocycles ℤ M ℤ (I.boundary M) k) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k k α β) μ =
      (-1) ^ (k * k) * Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k k β α) μ := by
  have h := linearCombination_eq_zero_of_mem_relativeCoboundaries
    (cochainCup_sub_mem_relativeCoboundaries (LinearMap.mul ℤ ℤ) hα hβ) hμ
  have hflip : (LinearMap.mul ℤ ℤ).flip = LinearMap.mul ℤ ℤ :=
    LinearMap.ext₂ fun a b => mul_comm b a
  rw [linearCombination_sub_fun, linearCombination_zsmul_fun, hflip, sub_eq_zero] at h
  rw [h, smul_eq_mul]

/-- **Existence and uniqueness of the intersection form.**  If the fundamental cycles differ by
boundaries and chains in `∂M` and every class is a cap class with one of them, there is exactly
one intersection form. -/
theorem existsUnique_isHomologyIntersectionForm
    (hrig : ∀ μ μ' : singularChain M (k + k), IsFundamentalCycle o μ → IsFundamentalCycle o μ' →
      ∃ v ∈ singularChainsIn M (I.boundary M) (k + k),
        ∃ w : singularChain M (k + k + 1), singularChainBoundary M (k + k + 1) w = μ - μ' - v)
    {μ : singularChain M (k + k)} (hμ : IsFundamentalCycle o μ)
    (hsurj : ∀ x, ∃ α : relativeCocycles ℤ M ℤ (I.boundary M) k, IsCapClass μ α.1 x) :
    ∃! Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)), IsHomologyIntersectionForm o Q := by
  choose a ha using hsurj
  set f := fun x y => Finsupp.linearCombination ℤ
    (cochainCup (LinearMap.mul ℤ ℤ) k k (a x).1 (a y).1) μ
  have hright : ∀ x y, f x y = singularCocycleEval ℤ k ⟨(a x).1, (a x).2.2⟩ y := fun x y =>
    (ha y).eq_singularCocycleEval ⟨(a x).1, (a x).2.2⟩
  have hsymm : ∀ x y, f x y = (-1) ^ (k * k) * f y x := fun x y =>
    linearCombination_cochainCup_comm_of_mem_relativeCocycles hμ.2.1 (a x).2 (a y).2
  refine ⟨LinearMap.mk₂ ℤ f
    (fun x x' y => by simp only [hsymm _ y, hright, map_add, mul_add])
    (fun r x y => by simp only [hsymm _ y, hright, map_smul, smul_eq_mul]; ring)
    (fun x y y' => by simp only [hright, map_add])
    (fun r x y => by simp only [hright, map_smul]), ⟨⟨μ, hμ, fun x => ⟨a x, ha x⟩⟩, ?_⟩, ?_⟩
  · intro μ' α β x y hμ' hα hβ
    obtain ⟨v, hv, w, hw⟩ := hrig μ' μ hμ' hμ
    have hα' := hα.of_sub_sub_mem α.2 hμ'.2.1 hμ.2.1 hv hw
    have hβ' := hβ.of_sub_sub_mem β.2 hμ'.2.1 hμ.2.1 hv hw
    rw [linearCombination_eq_of_mem_relativeCocycles
      ⟨cochainCup_mem_relativeCochains_left _ k α.2.1 β.1,
        cochainCup_mem_singularCocycles _ α.2.2 β.2.2⟩ hv hw,
      LinearMap.mk₂_apply, hβ'.eq_singularCocycleEval ⟨α.1, α.2.2⟩,
      ← (ha y).eq_singularCocycleEval ⟨α.1, α.2.2⟩,
      linearCombination_cochainCup_comm_of_mem_relativeCocycles hμ.2.1 α.2 (a y).2,
      hα'.eq_singularCocycleEval ⟨(a y).1, (a y).2.2⟩,
      ← (ha x).eq_singularCocycleEval ⟨(a y).1, (a y).2.2⟩]
    exact hsymm x y
  · intro Q' hQ'
    ext x y
    exact hQ'.2 μ (a x) (a y) x y hμ (ha x) (ha y)

/-- **The value of the intersection form**: if the relative cocycle `α` has cap class `x` with a
fundamental cycle, then the form takes on `x` and `y` the value of `α` on `y`. -/
theorem IsHomologyIntersectionForm.apply_eq_singularCocycleEval
    (hrig : ∀ μ μ' : singularChain M (k + k), IsFundamentalCycle o μ → IsFundamentalCycle o μ' →
      ∃ v ∈ singularChainsIn M (I.boundary M) (k + k),
        ∃ w : singularChain M (k + k + 1), singularChainBoundary M (k + k + 1) w = μ - μ' - v)
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))}
    (hQ : IsHomologyIntersectionForm o Q) {μ : singularChain M (k + k)}
    (hμ : IsFundamentalCycle o μ) {α : relativeCocycles ℤ M ℤ (I.boundary M) k} {x}
    (hα : IsCapClass μ α.1 x) (y) :
    Q x y = singularCocycleEval ℤ k ⟨α.1, α.2.2⟩ y := by
  obtain ⟨⟨μ₀, hμ₀, hsurj⟩, hval⟩ := hQ
  obtain ⟨β, hβ⟩ := hsurj y
  obtain ⟨v, hv, w, hw⟩ := hrig μ₀ μ hμ₀ hμ
  have hβ' := hβ.of_sub_sub_mem β.2 hμ₀.2.1 hμ.2.1 hv hw
  exact (hval μ α β x y hμ hα hβ').trans (hβ'.eq_singularCocycleEval ⟨α.1, α.2.2⟩)

end Manifold

namespace Manifold

open IsHomologyIntersectionForm

universe v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M} {k : ℕ}
  {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{v} ℤ) k).obj
    (ModuleCat.of ℤ (ULift.{v} ℤ))).obj (TopCat.of M))}

/-- **Symmetry.**  The intersection form is symmetric in even and skew in odd middle degree. -/
theorem IsHomologyIntersectionForm.apply_comm (hQ : IsHomologyIntersectionForm o Q) (x y) :
    Q x y = (-1) ^ (k * k) * Q y x := by
  obtain ⟨⟨μ, hμ, hsurj⟩, hval⟩ := hQ
  obtain ⟨α, hα⟩ := hsurj x
  obtain ⟨β, hβ⟩ := hsurj y
  rw [hval μ α β x y hμ hα hβ, hval μ β α y x hμ hβ hα]
  exact linearCombination_cochainCup_comm_of_mem_relativeCocycles hμ.2.1 α.2 β.2

/-- **The boundary.**  The class of a cycle in `∂M` pairs to zero with every class. -/
theorem IsHomologyIntersectionForm.apply_eq_zero_of_mem_boundary
    (hQ : IsHomologyIntersectionForm o Q) (x) (c : (singularChainComplexB ℤ M).cycles k)
    (hc : singularChainLinearEquivFinsupp ℤ M k
      (((singularChainComplexB ℤ M).iCycles k).hom c) ∈ singularChainsIn M (I.boundary M) k) :
    Q x (((singularChainComplexB ℤ M).homologyπ k).hom c) = 0 := by
  obtain ⟨⟨μ, hμ, hsurj⟩, hval⟩ := hQ
  obtain ⟨α, hα⟩ := hsurj x
  obtain ⟨β, hβ⟩ := hsurj (((singularChainComplexB ℤ M).homologyπ k).hom c)
  rw [hval μ α β x _ hμ hα hβ, hβ.eq_singularCocycleEval ⟨α.1, α.2.2⟩,
    singularCocycleEval_homologyπ]
  exact linearCombination_eq_zero_of_mem_relativeCochains α.2.1 hc

end Manifold
