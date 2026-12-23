import Canon.Lemmas.InfinityCat.CoreflectiveAnodyne
import Canon.Lemmas.RefinedNotions.ModuleComparison.Comparison

/-!
# The underlying object of the module of an object

Let the objects of a family be turned into modules in one member by a map `R`.  The underlying
object of the module of `x` is `R x`, up to an equivalence natural in `x`.

## Main definitions and results

* `RefinedNotions.atIdentity Γ`: the edges of `Γ` along the identities, from `x` to `R`'s argument in
  the underlying object of the module of `x`.
* `RefinedNotions.IsModuleComparison.ι₁_atIdentity_comp`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat InfinityCat.commutativeModulesOver

namespace RefinedNotions

variable {X S C : SSet.{u}}

/-- The objects with the identities of their positions. -/
def identityPairs (c : X ⟶ NFin.{u}) : X ⟶ matchedPairs c semiInertArrows.source :=
  Subcomplex.lift (lift (𝟙 X) (c ≫ semiInertArrows.diagonal)) (by rintro d _ ⟨x, rfl⟩; rfl)

theorem identityPairs_ι (c : X ⟶ NFin.{u}) :
    identityPairs c ≫ (matchedPairs c semiInertArrows.source).ι =
      lift (𝟙 X) (c ≫ semiInertArrows.diagonal) :=
  Subcomplex.lift_ι _ _

/-- The edges along the identities of a transformation that pushes objects along semi-inert maps. -/
def atIdentity {c : X ⟶ NFin.{u}}
    (Γ : (matchedPairs c semiInertArrows.source : SSet.{u}) ⊗ Δ[1] ⟶ X) : X ⊗ Δ[1] ⟶ X :=
  identityPairs c ▷ Δ[1] ≫ Γ

variable {p : X ⟶ S ⊗ NFin.{u}} {U : S ⊗ NFin.{u} ⟶ X} {q : C ⟶ NFin.{u}}
  {R : X ⟶ C} {Φ : S ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})} {Ψ : X ⟶ commutativeModules q}
  {Γ : (matchedPairs (p ≫ snd _ _) semiInertArrows.source : SSet.{u}) ⊗ Δ[1] ⟶ X}

namespace IsModuleComparison

variable (h : IsModuleComparison p U q R Φ Ψ Γ)
include h

theorem ι₀_atIdentity : ι₀ ≫ atIdentity Γ = 𝟙 X := by
  rw [atIdentity, ι₀_comp_assoc, h.start, reassoc_of% (identityPairs_ι (p ≫ snd S NFin.{u})),
    lift_fst]

theorem atIdentity_comp : atIdentity Γ ≫ p = fst _ _ ≫ p := by
  have hd : semiInertArrows.diagonal.{u} ▷ Δ[1] ≫ arrowPath = fst _ _ :=
    (nerveMap_whiskerRight_nerveHomotopy _ arrowHom).trans (nerveHomotopy_eqToHom rfl)
  have hj := identityPairs_ι (p ≫ snd S NFin.{u})
  rw [atIdentity, Category.assoc, h.push_comp, whiskerRight_along, reassoc_of% hj, reassoc_of% hj,
    along, lift_fst_assoc, Category.id_comp, lift_snd, comp_whiskerRight_assoc,
    comp_whiskerRight_assoc, hd, whiskerRight_fst, whiskerRight_fst_assoc]
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

/-- **The underlying object of the module of `x`** is the value of `R` at the end of an edge. -/
theorem ι₁_atIdentity_comp : ι₁ ≫ atIdentity Γ ≫ R = Ψ ≫ commutativeModules.forget q := by
  rw [atIdentity, Category.assoc, ι₁_comp_assoc]
  ext d x
  have hx := congrArg (fun φ => φ.app d x) h.comp_toFinPointed
  refine (h.value_eq d x (semiInertArrows.diagonal.app d ((p ≫ snd _ _).app d x)) hx rfl).symm.trans
    ?_
  exact commutativeModules.value_congr rfl (congrArg (semiInertArrows.diagonal.app d) hx.symm) _

/-- These edges are coCartesian. -/
theorem isCoCartesianEdge_atIdentity (x : X _⦋0⦌) :
    IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ atIdentity Γ)) := by
  rw [atIdentity, lift_whiskerRight_assoc, const_comp]
  exact h.isCoCartesianEdge _

theorem app_atIdentity (x : X _⦋0⦌) :
    p.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ atIdentity Γ)) =
      (S ⊗ NFin.{u}).σ 0 (p.app _ x) := by
  rw [← SSet.yonedaEquiv_comp, Category.assoc, h.atIdentity_comp, component_fst_comp]

/-- Their images under `R` are coCartesian if `R` keeps inert edges. -/
theorem isCoCartesianEdge_atIdentity_comp
    (hRi : ∀ (e : X _⦋1⦌) (s : S _⦋0⦌), (p.app _ e).1 = S.σ 0 s → NFin.IsInertEdge (p.app _ e).2 →
      IsCoCartesianEdge p e → IsCoCartesianEdge q (R.app _ e)) (x : X _⦋0⦌) :
    IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ atIdentity Γ ≫ R)) := by
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  exact hRi _ (p.app _ x).1 (congrArg Prod.fst (h.app_atIdentity x))
    ((congrArg (fun z => NFin.IsInertEdge z.2) (h.app_atIdentity x)).mpr (NFin.isInertEdge_σ _))
    (h.isCoCartesianEdge_atIdentity x)

end IsModuleComparison

end RefinedNotions
