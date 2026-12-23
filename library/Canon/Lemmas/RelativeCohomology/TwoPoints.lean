/-
The cohomology of a point relative to itself, and of two points relative to one of them.
-/
import Canon.Lemmas.AlgebraicTopology.CoboundaryClass
import Canon.Lemmas.RelativeCohomology.Excision
import Canon.Lemmas.SingularCohomology.Zero

/-!
# Points and pairs of points

The relative cohomology of a pair `(X, S)` vanishes when `S` is all of `X`.  For a discrete
space `X` with two points `a ≠ b`, the zero-dimensional sphere, the cohomology relative to `a`
is the coefficient module in degree `0`, by evaluation at `b`, and vanishes in the other
degrees, by excision of `a` and the cohomology of a point.  Relative to the empty subset the
cohomology of a nonempty space in degree `0` is not zero.

## Main results

* `AlgebraicTopology.relativeCohomology.subsingleton_of_forall_mem`.
* `AlgebraicTopology.relativeCohomology.subsingleton_empty_of_subsingleton`.
* `AlgebraicTopology.relativeCohomology.subsingleton_of_two_points`.
* `AlgebraicTopology.relativeCohomology.nonempty_linearEquiv_zero_of_two_points`.
* `AlgebraicTopology.relativeCohomology.nontrivial_zero_empty`.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- The relative cohomology of a space relative to a subset containing all its points
vanishes. -/
theorem relativeCohomology.subsingleton_of_forall_mem {S : Set X} (hS : ∀ x, x ∈ S) (n : ℕ) :
    Subsingleton (relativeCohomology R X A S n) := by
  refine relativeCohomology.subsingleton_of_forall fun φ hφ => ?_
  have h0 : φ = 0 := (singularCochainMap_restrict_eq_zero_iff_of_forall_mem R hS).1 hφ.1
  rw [h0]
  exact Submodule.zero_mem _

/-- The cohomology of a space with at most one point, relative to the empty set, vanishes in
positive degrees. -/
theorem relativeCohomology.subsingleton_empty_of_subsingleton [Subsingleton X] {n : ℕ}
    (hn : n ≠ 0) : Subsingleton (relativeCohomology R X A ∅ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have := TopCat.subsingleton_toSSet_obj (X := X) (op ⦋m + 1⦌)
  refine relativeCohomology.subsingleton_of_forall fun φ hφ => ?_
  have hc : singularCoboundary R X A (m + 1) φ = 0 := hφ.2
  rw [mem_relativeCoboundaries_succ_iff]
  by_cases hm : Even m
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [map_zero]
    funext τ
    have := congrFun hc ((TopCat.toSSet.obj (TopCat.of X)).σ 0 τ)
    rw [singularCoboundary_apply_of_subsingleton, if_neg (by simpa [Nat.even_add_one] using hm)]
      at this
    rw [Pi.zero_apply] at this ⊢
    rw [← this]
    exact congrArg _ (Subsingleton.elim _ _)
  · refine ⟨fun ρ => φ ((TopCat.toSSet.obj (TopCat.of X)).σ 0 ρ),
      LinearMap.mem_ker.2 (singularCochainMap_restrict_empty R m _), ?_⟩
    funext τ
    rw [singularCoboundary_apply_of_subsingleton, if_neg hm]
    exact congrArg _ (Subsingleton.elim _ _)

/-- **The sphere of dimension zero, positive degrees.**  The cohomology of a discrete space
with at most two points `a`, `b`, relative to `a`, vanishes in positive degrees. -/
theorem relativeCohomology.subsingleton_of_two_points [DiscreteTopology X] {a b : X}
    (hab : ∀ x, x = a ∨ x = b) {n : ℕ} (hn : n ≠ 0) :
    Subsingleton (relativeCohomology R X A {a} n) := by
  by_cases h : a = b
  · refine relativeCohomology.subsingleton_of_forall_mem R A (fun x => ?_) n
    rcases hab x with hx | hx
    · exact hx
    · exact hx.trans h.symm
  · let ι : C(↥({b} : Set X), X) := (ContinuousMap.id X).restrict {b}
    have hι : Topology.IsEmbedding ι := Topology.IsEmbedding.subtypeVal
    have hrange : Set.range ι = {b} := Subtype.range_coe
    have hUV : interior (Set.range ι) ∪ interior ({a} : Set X) = Set.univ := by
      rw [(isOpen_discrete _).interior_eq, (isOpen_discrete _).interior_eq, hrange,
        Set.eq_univ_iff_forall]
      intro x
      rcases hab x with hx | hx
      · exact Or.inr hx
      · exact Or.inl hx
    have hm : Set.MapsTo ι (ι ⁻¹' {a}) {a} := fun _ hx => hx
    have hexc := relativeCohomology.bijective_map_excision R A ι hι {a} hUV n hm
    have hempty : ι ⁻¹' ({a} : Set X) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro ⟨x, hx⟩ hxa
      exact h ((show x = a from hxa).symm.trans (show x = b from hx))
    have hsub : Subsingleton (relativeCohomology R ↥({b} : Set X) A (ι ⁻¹' {a}) n) := by
      rw [hempty]
      exact relativeCohomology.subsingleton_empty_of_subsingleton R A hn
    exact hexc.injective.subsingleton

/-- **The sphere of dimension zero, degree zero.**  The cohomology in degree `0` of a discrete
space with two points `a ≠ b`, relative to `a`, is the coefficient module: a class is determined
by the value of its cocycles at `b`. -/
theorem relativeCohomology.nonempty_linearEquiv_zero_of_two_points [DiscreteTopology X]
    {a b : X} (hne : a ≠ b) (hab : ∀ x, x = a ∨ x = b) :
    Nonempty (relativeCohomology R X A {a} 0 ≃ₗ[R] A) := by
  classical
  have hJ : ∀ x y : X, Joined x y → x = y := eq_of_joined_of_totallyDisconnectedSpace
  let ev : relativeCohomology R X A {a} 0 →ₗ[R] A :=
    (LinearMap.proj b).comp ((singularCohomologyZeroEquivFun R X A hJ).toLinearMap.comp
      (relativeCohomology.forget R X A {a} 0))
  have hev : ∀ φ : relativeCocycles R X A {a} 0, ev (Submodule.Quotient.mk φ) =
      (φ : singularCochain X A 0) (SingularSimplex.vertexAt b) := fun φ => rfl
  refine ⟨LinearEquiv.ofBijective ev ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [hev] at hc
    rw [relativeCohomology.mk_eq_zero_iff, mem_relativeCoboundaries_zero_iff]
    funext τ
    obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt τ
    rcases hab x with rfl | rfl
    · exact relativeCochains_zero_vertexAt φ.2.1 rfl
    · exact hc
  · intro a₀
    have hg : functionCochain A (fun x : X => if x = a then 0 else a₀) ∈
        relativeCocycles R X A {a} 0 := by
      refine mem_relativeCocycles_iff.2 ⟨?_, ?_⟩
      · rw [relativeCochains, LinearMap.mem_ker, singularCochainMap_restrict_zero_eq_zero_iff]
        intro x hx
        rw [functionCochain_vertexAt, if_pos (show x = a from hx)]
      · exact mem_singularCocycles_iff.1
          (mem_singularCocycles_zero_iff.2 fun x y hxy => by rw [hJ x y hxy])
    refine ⟨Submodule.Quotient.mk ⟨_, hg⟩, ?_⟩
    rw [hev]
    change functionCochain A (fun x : X => if x = a then 0 else a₀)
      (SingularSimplex.vertexAt b) = a₀
    rw [functionCochain_vertexAt, if_neg (Ne.symm hne)]

/-- **Cohomology without a base point does not vanish.**  The cohomology in degree `0` of a
nonempty space relative to the empty subset is not zero when the coefficient module is not zero:
the class of a constant cochain with a value other than zero is not zero. -/
theorem relativeCohomology.nontrivial_zero_empty [Nonempty X] [Nontrivial A] :
    Nontrivial (relativeCohomology R X A ∅ 0) := by
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : A)
  have hg : functionCochain A (fun _ : X => a₀) ∈ relativeCocycles R X A ∅ 0 := by
    refine mem_relativeCocycles_iff.2 ⟨?_, ?_⟩
    · rw [relativeCochains, LinearMap.mem_ker, singularCochainMap_restrict_zero_eq_zero_iff]
      intro x hx
      exact absurd hx (Set.notMem_empty x)
    · exact mem_singularCocycles_iff.1
        (mem_singularCocycles_zero_iff.2 fun x y _ => by
          rw [functionCochain_vertexAt, functionCochain_vertexAt])
  refine ⟨⟨Submodule.Quotient.mk ⟨_, hg⟩, 0, fun h => ha₀ ?_⟩⟩
  rw [relativeCohomology.mk_eq_zero_iff, mem_relativeCoboundaries_zero_iff] at h
  have hx : functionCochain A (fun _ : X => a₀)
      (SingularSimplex.vertexAt (Classical.arbitrary X)) = 0 :=
    congrFun h (SingularSimplex.vertexAt (Classical.arbitrary X))
  rwa [functionCochain_vertexAt] at hx

end AlgebraicTopology
