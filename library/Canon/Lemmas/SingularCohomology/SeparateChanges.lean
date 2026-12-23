/-
Changes of a map in two separate places add up in cohomology.
-/
import Canon.Lemmas.SingularCohomology.MayerVietoris

/-!
# Separate changes of a map

Let a map be changed in two places, and let the space be covered by two open sets such that each of
them misses one of the places.  Then the changes add up in cohomology: the pullbacks along the map
with both changes and along the original map have the same sum as those along the two maps with one
change.

## Main result

* `AlgebraicTopology.singularCohomologyB.map_add_map_of_openCover`
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Type v} [AddCommGroup A] [Module R A]

/-- The pullbacks of a simplex in a set on which two maps agree are equal. -/
theorem toSSet_map_eq_of_eqOn {f g : C(X, Y)} {U : Set X} (h : Set.EqOn f g U) {k : ℕ}
    {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌} (hσ : ∀ t, SingularSimplex.toMap σ t ∈ U) :
    (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋k⦌) σ =
      (TopCat.toSSet.map (TopCat.ofHom g)).app (op ⦋k⦌) σ :=
  SingularSimplex.ext_toMap fun t => h (hσ t)

/-- **Separate changes of a map add up in cohomology.**  Let `U` and `V` be open sets that cover the
space, and let `f₁₀` and `f₀₁` be the maps that agree with `f₁₁` on `U` and on `V` and with `f₀₀` on
`V` and on `U`. -/
theorem singularCohomologyB.map_add_map_of_openCover {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) {f₀₀ f₀₁ f₁₀ f₁₁ : C(X, Y)} (h₁₀ : Set.EqOn f₁₁ f₁₀ U)
    (h₀₀ : Set.EqOn f₀₁ f₀₀ U) (h₀₁ : Set.EqOn f₁₁ f₀₁ V) (h₀₀' : Set.EqOn f₁₀ f₀₀ V) {k : ℕ}
    (x : singularCohomologyB R Y A k) :
    singularCohomologyB.map R A k f₁₁ x + singularCohomologyB.map R A k f₀₀ x =
      singularCohomologyB.map R A k f₁₀ x + singularCohomologyB.map R A k f₀₁ x := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq x
  simp only [singularCohomologyB.map_mk, ← singularCohomologyB.mk_add]
  rw [singularCohomologyB.mk_eq_mk_iff]
  set ψ := singularCocycleMap R A k f₁₁ φ + singularCocycleMap R A k f₀₀ φ -
    (singularCocycleMap R A k f₁₀ φ + singularCocycleMap R A k f₀₁ φ) with hψ
  have hval : ∀ σ, ψ.1 σ = φ.1 ((TopCat.toSSet.map (TopCat.ofHom f₁₁)).app (op ⦋k⦌) σ) +
      φ.1 ((TopCat.toSSet.map (TopCat.ofHom f₀₀)).app (op ⦋k⦌) σ) -
      (φ.1 ((TopCat.toSSet.map (TopCat.ofHom f₁₀)).app (op ⦋k⦌) σ) +
        φ.1 ((TopCat.toSSet.map (TopCat.ofHom f₀₁)).app (op ⦋k⦌) σ)) := fun σ => rfl
  have hψU : IsVanishingOn ψ.1 U := fun σ hσ => by
    rw [hval, toSSet_map_eq_of_eqOn h₁₀ hσ, toSSet_map_eq_of_eqOn h₀₀ hσ, sub_self]
  have hψV : IsVanishingOn ψ.1 V := fun σ hσ => by
    rw [hval, toSSet_map_eq_of_eqOn h₀₁ hσ, toSSet_map_eq_of_eqOn h₀₀' hσ, add_comm, sub_self]
  have hd : IsVanishingOn (singularCoboundary R X A k ψ.1) (U ∪ V) := by
    rw [mem_singularCocycles_iff.1 ψ.2]
    exact isVanishingOn_zero _ _
  cases k with
  | zero =>
    have h := isVanishingOn_union_of_isVanishingOn_zero (R := R) hU hV ψ.1 hψU hψV hd
    rw [hUV, isVanishingOn_univ_iff] at h
    exact mem_singularCoboundaries_zero_iff.2 h
  | succ k =>
    obtain ⟨ζ, -, -, h⟩ := exists_isVanishingOn_sub_coboundary_union (R := R) hU hV ψ.1 hψU hψV hd
    rw [hUV, isVanishingOn_univ_iff, sub_eq_zero] at h
    exact mem_singularCoboundaries_succ_iff.2 ⟨ζ, h.symm⟩

end AlgebraicTopology
