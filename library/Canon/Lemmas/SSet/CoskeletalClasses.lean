import Canon.Lemmas.FusionFieldTheory.FixedPoints.Shift
import Canon.Lemmas.FurtherNotions.FilteredAlgebras.SphereClasses
import Canon.Lemmas.SSet.CoskeletalMaps
import Canon.Lemmas.SSet.Subtraction

/-!
# Homotopy classes of maps to coskeletal simplicial sets

A map of Kan complexes that is bijective up to degree `N` is bijective on the homotopy classes of
maps from simplicial sets of smaller dimension, and in an `N`-coskeletal simplicial set the spheres
of dimension `N` and above are homotopic to constant ones.

## Main results

* `SSet.bijective_classMap_of_bijective`
* `SSet.exists_classOf_eq_const_of_isCoskeletal`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite DerivedGeometry
open FusionFieldTheory (hasLiftingProperty_subcomplex_of_cells)

namespace SSet

variable {N : ℕ} {X Q : SSet.{u}}

/-- A map that is bijective up to degree `N` lifts the boundaries of simplices of dimension at most
`N`. -/
theorem hasLiftingProperty_boundary_of_bijective_app {f : X ⟶ Q}
    (hf : ∀ k ≤ N, Function.Bijective (f.app (op ⦋k⦌))) {m : ℕ} (hm : m ≤ N) :
    HasLiftingProperty (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι f := by
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨x, hx⟩ := (hf m hm).2 (SSet.yonedaEquiv b)
  have hxb : SSet.yonedaEquiv.symm x ≫ f = b := SSet.yonedaEquiv.injective
    ((SSet.yonedaEquiv_comp _ _).trans
      ((congrArg _ (SSet.yonedaEquiv.apply_symm_apply x)).trans hx))
  refine ⟨⟨{ l := SSet.yonedaEquiv.symm x, fac_left := ?_, fac_right := hxb }⟩⟩
  cases m with
  | zero => ext
  | succ m =>
    refine boundary.hom_ext fun j => SSet.yonedaEquiv.injective ((hf m (by omega)).1 ?_)
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc,
      Category.assoc, hxb, sq.w]

/-- A map of Kan complexes that is bijective up to degree `N` is bijective on classes of maps from
simplicial sets of smaller dimension. -/
theorem bijective_classMap_of_bijective [KanComplex X] [KanComplex Q] {f : X ⟶ Q}
    (hf : ∀ k ≤ N, Function.Bijective (f.app (op ⦋k⦌))) (K : SSet.{u}) {i : ℕ}
    [K.HasDimensionLE i] (hi : i < N) : Function.Bijective (classMap K f) := by
  refine ⟨fun c c' h => ?_, fun c => ?_⟩
  · obtain ⟨a, rfl⟩ := classOf_surjective K c
    obtain ⟨b, rfl⟩ := classOf_surjective K c'
    rw [classMap_classOf, classMap_classOf] at h
    obtain ⟨H⟩ := nonempty_homotopy_of_classOf_eq h
    let A := (⊥ : K.Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
    have : HasLiftingProperty A.ι f :=
      hasLiftingProperty_subcomplex_of_cells A f fun n x _ =>
        hasLiftingProperty_boundary_of_bijective_app hf
          ((dim_le_of_nonDegenerate (K ⊗ Δ[1]) x (i + 1)).trans hi)
    have e : (⊥ : K.Subcomplex).ι ≫ a = (⊥ : K.Subcomplex).ι ≫ b :=
      Subcomplex.isInitialBot.hom_ext _ _
    have sq : CommSq (relEnds ⊥ a b e) A.ι f H.h := ⟨by
      rw [relEnds_comp]
      refine (ι_comp_eq_relEnds _ H.h₀ H.h₁ ?_).symm
      ext _ ⟨⟨_, hx⟩, _⟩
      exact hx.elim⟩
    obtain ⟨h₀, h₁, -⟩ := ends_of_relEnds e sq.fac_left
    exact classOf_eq_of_homotopy K
      { h := sq.lift, h₀ := h₀, h₁ := h₁, rel := by ext _ ⟨⟨_, hx⟩, _⟩; exact hx.elim }
  · obtain ⟨b, rfl⟩ := classOf_surjective K c
    have : HasLiftingProperty (⊥ : K.Subcomplex).ι f :=
      hasLiftingProperty_subcomplex_of_cells ⊥ f fun n x _ =>
        hasLiftingProperty_boundary_of_bijective_app hf
          ((dim_le_of_nonDegenerate K x i).trans hi.le)
    have sq : CommSq (Subcomplex.isInitialBot.to X) (⊥ : K.Subcomplex).ι f b :=
      ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
    exact ⟨classOf K sq.lift, (classMap_classOf K f _).trans (congrArg _ sq.fac_right)⟩

/-- The spheres of dimension at least `N` in an `N`-coskeletal simplicial set are homotopic to
constant ones. -/
theorem exists_classOf_eq_const_of_isCoskeletal [SimplicialObject.IsCoskeletal X N] {m : ℕ}
    (hm : N ≤ m) (g : (∂Δ[m + 1] : SSet.{u}) ⟶ X) :
    ∃ x, classOf (∂Δ[m + 1] : SSet.{u}) g = classOf _ (SSet.const x) := by
  obtain ⟨G, rfl⟩ := FurtherTheory.exists_extension_of_isCoskeletal (N := N)
    (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι
      (fun k hk => InfinityCat.boundary_ι_app_bijective (by omega)) g
  exact ⟨_, (classOf_eq_of_homotopy _ (KanHomotopy.homotopyPrecomp _
    (firstVertexHomotopy G))).symm.trans (congrArg _ (SSet.comp_const _ _))⟩

end SSet
