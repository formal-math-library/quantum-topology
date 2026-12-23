/-
Surjectivity on first homology for a cover by two open sets exchanged by a homeomorphism.
-/
import Canon.Lemmas.SingularHomology.DoubleMayerVietoris
import Canon.Lemmas.SingularHomology.ZerothHomologyMap

/-!
# Mayer–Vietoris for two open sets exchanged by a homeomorphism

Let a space `X` with infinite cyclic first homology be covered by two open sets `V₁`, `V₂` that
a homeomorphism `ρ` of `X` exchanges, and let `V₁ ∩ V₂` be path connected.  Then the inclusion
of `V₁ ∩ V₂` into `X` is surjective on first homology
(`SingularHomology.surjective_map_inter_of_homeomorph_swap`).

The proof is a chase in the Mayer–Vietoris sequence.  Write `j₁`, `j₂` for the maps from the
homology of `V₁`, `V₂` to that of `X`.  The connecting map `H_1(X) → H_0(V₁ ∩ V₂)` vanishes,
because `H_0(V₁ ∩ V₂) → H_0(V₁)` is injective; so every class of `X` is `j₁ u - j₂ v`.  The
homeomorphism acts on `H_1(X) ≅ ℤ` by a sign `ε`, and `j₂ ∘ ρ_* = ρ_* ∘ j₁ = ε j₁`; since `ρ_*`
maps `H_1(V₁)` onto `H_1(V₂)`, every class of `X` is `j₁ a`.  Finally `j₁ a = j₂ (ε ρ_* a)`, so
that `a` comes from `V₁ ∩ V₂` by exactness at the two pieces.

## Main results

* `SingularHomology.injective_map_zero_of_pathConnectedSpace`: a continuous map from a path
  connected space is injective on zeroth homology.
* `SingularHomology.IsCoverSquare.bd_zero_eq_zero`: the connecting map to the zeroth homology of
  a path connected intersection vanishes.
* `SingularHomology.IsCoverSquare.surjective_incl_of_swap`: the chase, for a square of subsets
  and any coefficients.
* `SingularHomology.surjective_map_inter_of_homeomorph_swap`: the statement above.
-/

universe w v t

open CategoryTheory AlgebraicTopology

namespace SingularHomology

/-- A surjective additive endomorphism of an infinite cyclic group is the identity or the
negation. -/
theorem eq_self_or_eq_neg_of_addEquiv_int {G : Type*} [AddCommGroup G] (e : G ≃+ ℤ)
    (φ : G →+ G) (hφ : Function.Surjective φ) : (∀ x, φ x = x) ∨ ∀ x, φ x = -x := by
  let ρ : ℤ →+ ℤ := e.toAddMonoidHom.comp (φ.comp e.symm.toAddMonoidHom)
  have hρ : ∀ m : ℤ, ρ m = m * ρ 1 := fun m => by
    have := map_zsmul ρ m (1 : ℤ)
    simpa using this
  have hx : ∀ x : G, e (φ x) = e x * ρ 1 := fun x => by
    have := hρ (e x)
    change e (φ (e.symm (e x))) = _ at this
    rwa [AddEquiv.symm_apply_apply] at this
  obtain ⟨y, hy⟩ := hφ (e.symm 1)
  have h1 : ρ 1 * e y = 1 := by
    rw [mul_comm, ← hx, hy, AddEquiv.apply_symm_apply]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h2 | h2
  · left
    intro x
    apply e.injective
    rw [hx, h2, mul_one]
  · right
    intro x
    apply e.injective
    rw [hx, h2, map_neg, mul_neg, mul_one]

section Maps

variable {R : Type v} [CommRing R] (M : ModuleCat.{max w t} R)

/-- The map induced on zeroth homology by a continuous map from a path-connected space is
injective. -/
theorem injective_map_zero_of_pathConnectedSpace {Y Y' : Type w} [TopologicalSpace Y]
    [TopologicalSpace Y'] [PathConnectedSpace Y] (f : C(Y, Y')) :
    Function.Injective
      (((singularHomologyFunctor (ModuleCat.{max w t} R) 0).obj M).map (TopCat.ofHom f)).hom := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have h1 := mapDomain_singularHomologyZeroLinearEquiv_map M f (fun _ => ()) (fun _ => ())
    (fun _ => rfl) z
  rw [hz, map_zero, Finsupp.mapDomain_zero] at h1
  have hsub : Subsingleton (ZerothHomotopy Y) := (pathConnectedSpace_iff_zerothHomotopy.1 ‹_›).2
  have hinj : Function.Injective (fun _ : ZerothHomotopy Y => ()) :=
    fun a b _ => Subsingleton.elim a b
  have h2 : singularHomologyZeroLinearEquiv M Y z = 0 :=
    Finsupp.mapDomain_injective hinj (h1.symm.trans Finsupp.mapDomain_zero.symm)
  exact (singularHomologyZeroLinearEquiv M Y).map_eq_zero_iff.1 h2

end Maps

namespace IsCoverSquare

variable {X : Type w} [TopologicalSpace X] {Q A B S : Set X} {R : Type v} [CommRing R]
  (M : ModuleCat.{max w t} R)

/-- The connecting map vanishes in degree zero when the intersection is path connected. -/
theorem bd_zero_eq_zero (h : IsCoverSquare Q A B S) [PathConnectedSpace ↥Q]
    (x : subspaceHomology M S 1) : h.bd M 0 x = 0 :=
  injective_map_zero_of_pathConnectedSpace M (ContinuousMap.inclusion h.subset_left)
    ((h.incl_left_bd M 0 x).trans (map_zero _).symm)

/-- Let `τ` map the two pieces of a square of subsets into each other.  If `τ` is surjective
from the first homology of the first piece to that of the second, acts on the first homology of
the union as the identity or as the negation, and the connecting map to the zeroth homology of
the intersection vanishes, then the inclusion of the intersection into the union is surjective
on first homology. -/
theorem surjective_incl_of_swap (h : IsCoverSquare Q A B S) (τ : C(X, X))
    (hA : Set.MapsTo τ A B) (hB : Set.MapsTo τ B A)
    (hsurj : Function.Surjective (subspaceHomologyMap M τ hA 1))
    (hsign : (∀ x : subspaceHomology M S 1,
        subspaceHomologyMap M τ (h.mapsTo_union h.symm hA hB) 1 x = x) ∨
      ∀ x : subspaceHomology M S 1,
        subspaceHomologyMap M τ (h.mapsTo_union h.symm hA hB) 1 x = -x)
    (hbd : ∀ x : subspaceHomology M S 1, h.bd M 0 x = 0) :
    Function.Surjective (subspaceHomologyIncl M (h.subset_left.trans h.left_subset) 1) := by
  intro x
  obtain ⟨u, v, rfl⟩ := (h.bd_eq_zero_iff M 0 x).1 (hbd x)
  obtain ⟨v', rfl⟩ := hsurj v
  have e1 := subspaceHomologyMap_incl M τ h.left_subset h.right_subset hA
    (h.mapsTo_union h.symm hA hB) 1 v'
  rcases hsign with hs | hs
  · rw [← e1, hs, ← map_sub]
    have h1 := subspaceHomologyMap_incl M τ h.left_subset h.right_subset hA
      (h.mapsTo_union h.symm hA hB) 1 (u - v')
    rw [hs] at h1
    obtain ⟨z, hz, -⟩ := (h.incl_eq_incl_iff M 1 _ _).1 h1
    exact ⟨z, by rw [← hz, subspaceHomologyIncl_incl]⟩
  · rw [← e1, hs, sub_neg_eq_add, ← map_add]
    have h1 := subspaceHomologyMap_incl M τ h.left_subset h.right_subset hA
      (h.mapsTo_union h.symm hA hB) 1 (u + v')
    rw [hs, neg_eq_iff_eq_neg, ← map_neg] at h1
    obtain ⟨z, hz, -⟩ := (h.incl_eq_incl_iff M 1 _ _).1 h1
    exact ⟨z, by rw [← hz, subspaceHomologyIncl_incl]⟩

end IsCoverSquare

/-- **Symmetric Mayer–Vietoris.**  Let a space `X` be covered by two open sets `V₁`, `V₂` that
a homeomorphism `ρ` of `X` exchanges, with path connected intersection.  If the first integral
homology of `X` is infinite cyclic, then the inclusion of `V₁ ∩ V₂` into `X` induces a surjection
on first integral homology. -/
theorem surjective_map_inter_of_homeomorph_swap {X : Type} [TopologicalSpace X] (ρ : X ≃ₜ X)
    {V₁ V₂ : Set X} (h₁ : IsOpen V₁) (h₂ : IsOpen V₂) (hc : V₁ ∪ V₂ = Set.univ)
    (h₁₂ : ρ '' V₁ = V₂) (h₂₁ : ρ '' V₂ = V₁) (hconn : IsPathConnected (V₁ ∩ V₂))
    (e : Nonempty (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X) ≃+ ℤ)) :
    Function.Surjective (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(V₁ ∩ V₂), X)))).hom := by
  obtain ⟨e⟩ := e
  have h : IsCoverSquare (V₁ ∩ V₂) V₁ V₂ Set.univ := ⟨h₁, h₂, rfl, hc⟩
  have : PathConnectedSpace ↥(V₁ ∩ V₂) := isPathConnected_iff_pathConnectedSpace.1 hconn
  have hA : Set.MapsTo (ρ : C(X, X)) V₁ V₂ := fun x hx => h₁₂ ▸ Set.mem_image_of_mem ρ hx
  have hB : Set.MapsTo (ρ : C(X, X)) V₂ V₁ := fun x hx => h₂₁ ▸ Set.mem_image_of_mem ρ hx
  have hA' : Set.MapsTo (ρ.symm : C(X, X)) V₂ V₁ := by
    intro y hy
    rw [← h₁₂] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simpa using hx
  let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  -- the homeomorphism is surjective on the homology of the pieces and of the whole space
  have hsurj : Function.Surjective (subspaceHomologyMap M (ρ : C(X, X)) hA 1) := by
    intro b
    refine ⟨subspaceHomologyMap M (ρ.symm : C(X, X)) hA' 1 b, ?_⟩
    rw [subspaceHomologyMap_comp_apply, subspaceHomologyMap_congr M
      (f := (ρ : C(X, X)).comp (ρ.symm : C(X, X))) (g := ContinuousMap.id X) (hA.comp hA')
      (Set.mapsTo_id V₂) (fun x _ => ρ.apply_symm_apply x) 1, subspaceHomologyMap_id]
    rfl
  have hsurjS : Function.Surjective (subspaceHomologyMap M (ρ : C(X, X))
      (h.mapsTo_union h.symm hA hB) 1) := by
    intro b
    refine ⟨subspaceHomologyMap M (ρ.symm : C(X, X)) (Set.mapsTo_univ _ _) 1 b, ?_⟩
    rw [subspaceHomologyMap_comp_apply, subspaceHomologyMap_congr M
      (f := (ρ : C(X, X)).comp (ρ.symm : C(X, X))) (g := ContinuousMap.id X)
      ((h.mapsTo_union h.symm hA hB).comp (Set.mapsTo_univ _ _))
      (Set.mapsTo_id Set.univ) (fun x _ => ρ.apply_symm_apply x) 1, subspaceHomologyMap_id]
    rfl
  have hsign := eq_self_or_eq_neg_of_addEquiv_int
    ((univHomologyEquiv M 1).toAddEquiv.trans e)
    (subspaceHomologyMap M (ρ : C(X, X)) (h.mapsTo_union h.symm hA hB) 1).toAddMonoidHom hsurjS
  have key := h.surjective_incl_of_swap M (ρ : C(X, X)) hA hB hsurj hsign
    (fun x => h.bd_zero_eq_zero M x)
  intro x
  obtain ⟨z, hz⟩ := key ((univHomologyEquiv M 1).symm x)
  refine ⟨z, ?_⟩
  have h3 := congrArg (univHomologyEquiv M 1) hz
  rw [LinearEquiv.apply_symm_apply] at h3
  rw [← h3]
  have e4 : TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(V₁ ∩ V₂), X)) =
      TopCat.ofHom (restrictPair (ContinuousMap.id X)
        (A := V₁ ∩ V₂) (A' := Set.univ) (h.subset_left.trans h.left_subset)) ≫
      (TopCat.isoOfHomeo (Homeomorph.Set.univ X)).hom := rfl
  rw [e4, Functor.map_comp]
  rfl

end SingularHomology
