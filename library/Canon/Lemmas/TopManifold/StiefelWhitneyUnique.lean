/-
Existence and uniqueness of the second Stiefel–Whitney class of a topological four-manifold.
-/
import Canon.Lemmas.OpenCochains.Thom.Quotient
import Canon.Lemmas.TopManifold.DiagonalThom
import Canon.Lemmas.TopManifold.DiagonalThom.Exists

/-!
# Existence and uniqueness of the second Stiefel–Whitney class

A topological four-manifold without boundary has exactly one Thom class of its tangent microbundle
modulo 2, and by the Thom isomorphism exactly one second Stiefel–Whitney class.

* `TopManifold.existsUnique_isDiagonalClass`.
* `TopManifold.existsUnique_isSecondStiefelWhitneyClass`.
-/

open AlgebraicTopology

namespace TopManifold

section Slice

variable {R : Type} [CommRing R] {M : Type} [TopologicalSpace M] {n : ℕ}

/-- The value on a fibre of the product of a function on `M` with a cochain of `M × M`. -/
theorem singularCochainMap_slice_cup (c : singularCochain M R 0) (ψ : singularCochain (M × M) R n)
    (x : M) :
    singularCochainMap R R n (⟨fun y => (x, y), by fun_prop⟩ : C(M, M × M))
        (cochainCupAux (LinearMap.mul R R) 0 n n
          (singularCochainMap R R 0 ⟨Prod.fst, continuous_fst⟩ c) ψ) =
      c (SingularSimplex.vertexAt x) •
        singularCochainMap R R n (⟨fun y => (x, y), by fun_prop⟩ : C(M, M × M)) ψ := by
  funext σ
  rw [singularCochainMap_apply, cochainCupAux_apply, map_backFace_self _ n n rfl,
    singularCochainMap_apply, Pi.smul_apply, singularCochainMap_apply, LinearMap.mul_apply',
    smul_eq_mul, cast_eq]
  congr 2

/-- The product with the constant function `1` is the identity. -/
theorem cup_eq_self {c : singularCochain M R 0} (hc : ∀ v, c v = 1)
    (ψ : singularCochain (M × M) R n) :
    cochainCupAux (LinearMap.mul R R) 0 n n
      (singularCochainMap R R 0 ⟨Prod.fst, continuous_fst⟩ c) ψ = ψ := by
  funext σ
  rw [cochainCupAux_apply, map_backFace_self _ n n rfl, singularCochainMap_apply, hc,
    LinearMap.mul_apply', one_mul, cast_eq]

end Slice

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4)), x ∈ e.source)
include hM

/-- **The Thom class modulo 2 of the tangent microbundle is unique.** -/
theorem IsDiagonalClass.eq {u u' : relativeCohomology (ZMod 2) (M × M) (ZMod 2) (Set.diagonal M)ᶜ 4}
    (hu : IsDiagonalClass 4 M u) (hu' : IsDiagonalClass 4 M u') : u' = u := by
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨ψ', rfl⟩ := Submodule.Quotient.mk_surjective _ u'
  obtain ⟨c, -, h⟩ := exists_sub_cup_mem_of_isDiagonalClass hM hu (m := 0) ψ'.2
  have hc : ∀ v, c v = 1 := by
    intro v
    obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt v
    have h01 : ∀ r : ZMod 2, r ≠ 0 → r = 1 := by decide
    refine h01 _ fun h0 => singularCochainMap_fibreAt_notMem hu' x ?_
    have h2 := OpenCochains.singularCochainMap_mem_relativeCoboundaries (mapsTo_fibreAt x) h
    have h3 := singularCochainMap_slice_cup c ψ.1 x
    rw [h0, zero_smul] at h3
    rw [map_sub] at h2
    exact (congrArg (· ∈ _) (sub_zero _)).mp ((congrArg (_ - · ∈ _) h3).mp h2)
  exact (relativeCohomology.mk_eq_mk_iff _ _).2 ((congrArg (_ - · ∈ _) (cup_eq_self hc ψ.1)).mp h)

/-- **The tangent microbundle of a four-manifold has exactly one Thom class modulo 2.** -/
theorem existsUnique_isDiagonalClass : ∃! u, IsDiagonalClass 4 M u := by
  obtain ⟨ψ, hψ⟩ := exists_diagonalCocycle M hM
  have h : IsDiagonalClass 4 M (Submodule.Quotient.mk ψ) := fun x h0 =>
    hψ x ((relativeCohomology.mk_eq_zero_iff
      (relativeCocycleMap (ZMod 2) (ZMod 2) 4 (fibreAt x) (mapsTo_fibreAt x) ψ)).1 h0)
  exact ⟨_, h, fun u hu => h.eq hM hu⟩

/-- **Existence and uniqueness of the second Stiefel–Whitney class** of a topological four-manifold
without boundary. -/
theorem existsUnique_isSecondStiefelWhitneyClass : ∃! w, IsSecondStiefelWhitneyClass 4 M w := by
  obtain ⟨u, hu, -⟩ := existsUnique_isDiagonalClass hM
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (steenrodSq 2 (Set.diagonal M)ᶜ
    (Nat.add_comm 4 2) (Submodule.Quotient.mk ψ :
      relativeCohomology (ZMod 2) (M × M) (ZMod 2) (Set.diagonal M)ᶜ 4))
  obtain ⟨φ, hφ, h⟩ := exists_sub_cup_mem_of_isDiagonalClass hM hu (m := 2) v.2
  have hvφ : cupLeft (singularCocycleMap (ZMod 2) (ZMod 2) 2 ⟨Prod.fst, continuous_fst⟩ ⟨φ, hφ⟩) _ 4
      (Submodule.Quotient.mk ψ) = Submodule.Quotient.mk v :=
    ((relativeCohomology.mk_eq_mk_iff _ _).2 h).symm
  refine ⟨Submodule.Quotient.mk ⟨φ, hφ⟩, ⟨_, hu, ⟨φ, hφ⟩, rfl, hvφ.trans hv⟩, ?_⟩
  rintro _ ⟨u', hu', φ', rfl, h'⟩
  rw [hu.eq hM hu', ← hv, ← hvφ] at h'
  refine singularCohomologyB.mk_eq_mk_iff.2
    (mem_singularCoboundariesB_of_cup_mem_of_isDiagonalClass hM hu (m := 1)
      (φ := φ'.1 - φ) (Submodule.sub_mem _ φ'.2 hφ) ?_)
  rw [map_sub, map_sub]
  exact (relativeCohomology.mk_eq_mk_iff _ _).1 h'

end TopManifold
