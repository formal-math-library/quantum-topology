/-
Actions of the chains on contractible simplicial sets.
-/
import Canon.Lemmas.StatementNotions.ChainPairing.Contractible
import Canon.Lemmas.StatementNotions.ChainPairing.ShuffleMap

/-!
# Chains on contractible simplicial sets that act on complexes

If a simplicial set contracts to a vertex, then its chains act on a complex, up to homotopy, through
the augmentation and any single vertex.

## Main results

* `StatementNotions.ChainPairing.nonempty_homotopy_augmentation`: the homotopy.
* `StatementNotions.ChainPairing.nonempty_homotopy_vertex`: any two vertices act by homotopic maps.
* `StatementNotions.ChainPairing.nonempty_homotopy_of_vertex_eq`: actions that agree on a vertex are
  homotopic.
-/

open CategoryTheory MonoidalCategory Simplicial
open ChainFactorization

universe u

noncomputable section

namespace StatementNotions.ChainPairing

variable {R : Type u} [CommRing R] {X X' Y Y' Z : ChainComplex (ModuleCat.{u} R) ℕ}

/-- The tensor product of two homotopies. -/
def tensorHomotopy {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (h : Homotopy f f') (h' : Homotopy g g') :
    Homotopy (f ⊗ₘ g) (f' ⊗ₘ g') :=
  (HomologicalComplex.mapBifunctorMapHomotopy₁ h g (curriedTensor (ModuleCat.{u} R))
    (.down ℕ)).trans (HomologicalComplex.mapBifunctorMapHomotopy₂ f' h'
      (curriedTensor (ModuleCat.{u} R)) (.down ℕ))

variable {K L : SSet.{u}}

/-- On a contractible simplicial set of families all chains act, up to homotopy, through the
augmentation and any one vertex. -/
theorem nonempty_homotopy_augmentation {v w : L _⦋0⦌} (H : SSet.Homotopy (SSet.const v) (𝟙 L))
    (φ : K ⟶ L) (e : L.chainComplex (ModuleCat.of R R) ⊗ X ⟶ Z) {g : X ⟶ Z}
    (he : unitHom (simplexChain R w) ▷ X ≫ e = (λ_ X).hom ≫ g) :
    Nonempty (Homotopy (SSet.chainComplexMap φ (ModuleCat.of R R) ▷ X ≫ e)
      (augmentation R K ▷ X ≫ (λ_ X).hom ≫ g)) := by
  have h : Homotopy (unitHom (simplexChain R v)) (unitHom (simplexChain R w)) :=
    (Homotopy.ofEq (by rw [← Category.assoc, unitHom_augmentation, Category.id_comp])).trans
      (((augmentationHomotopy R H).compLeft (unitHom (simplexChain R w))).trans
        (Homotopy.ofEq (Category.comp_id _)))
  refine ⟨(homotopyOfVertex H φ e (g := (λ_ X).inv ≫ unitHom (simplexChain R v) ▷ X ≫ e)
    (Iso.hom_inv_id_assoc _ _).symm).trans ?_⟩
  rw [Iso.hom_inv_id_assoc, ← he]
  exact ((whiskerRightHomotopy h X).compRight e).compLeft _

/-- Any two vertices of a contractible simplicial set act by homotopic maps. -/
theorem nonempty_homotopy_vertex {u v w : L _⦋0⦌} (H : SSet.Homotopy (SSet.const u) (𝟙 L))
    (e : L.chainComplex (ModuleCat.of R R) ⊗ X ⟶ Z) {g g' : X ⟶ Z}
    (hv : unitHom (simplexChain R v) ▷ X ≫ e = (λ_ X).hom ≫ g)
    (hw : unitHom (simplexChain R w) ▷ X ≫ e = (λ_ X).hom ≫ g') : Nonempty (Homotopy g g') := by
  obtain ⟨h⟩ := nonempty_homotopy_augmentation H (𝟙 L) e hv
  obtain ⟨h'⟩ := nonempty_homotopy_augmentation H (𝟙 L) e hw
  have k (g : X ⟶ Z) : ((λ_ X).inv ≫ unitHom (simplexChain R v) ▷ X) ≫
      augmentation R L ▷ X ≫ (λ_ X).hom ≫ g = g := by
    rw [Category.assoc, ← comp_whiskerRight_assoc, unitHom_augmentation, id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id_assoc]
  exact ⟨(Homotopy.ofEq (k g).symm).trans (((h.symm.trans h').compLeft _).trans
    (Homotopy.ofEq (k g')))⟩

/-- Two actions of a contractible simplicial set are homotopic if they agree on one vertex. -/
theorem nonempty_homotopy_of_vertex_eq {v w : L _⦋0⦌} (H : SSet.Homotopy (SSet.const v) (𝟙 L))
    {e e' : L.chainComplex (ModuleCat.of R R) ⊗ X ⟶ Z}
    (h : unitHom (simplexChain R w) ▷ X ≫ e = unitHom (simplexChain R w) ▷ X ≫ e') :
    Nonempty (Homotopy e e') := by
  have k {e : L.chainComplex (ModuleCat.of R R) ⊗ X ⟶ Z}
      (he : unitHom (simplexChain R w) ▷ X ≫ e = unitHom (simplexChain R w) ▷ X ≫ e') :=
    nonempty_homotopy_augmentation H (𝟙 L) e (he.trans (Iso.hom_inv_id_assoc (λ_ X) _).symm)
  have hid : SSet.chainComplexMap (𝟙 L) (ModuleCat.of R R) = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  simp only [hid, id_whiskerRight, Category.id_comp] at k
  obtain ⟨k₁⟩ := k h
  obtain ⟨k₂⟩ := k rfl
  exact ⟨k₁.trans k₂.symm⟩

/-- The augmentation of a shuffle product. -/
theorem shuffleMap_augmentation : shuffleMap R K L ≫ augmentation R (K ⊗ L) =
    (augmentation R K ⊗ₘ augmentation R L) ≫ (λ_ _).hom := by
  rw [← ezHom_augmentation R (fun _ => prodSimplex) map_prodSimplex,
    ← shuffleMap_comp R (𝟙 (K ⊗ L)) (fun _ => prodSimplex) map_prodSimplex fun _ _ _ => rfl,
    Category.assoc, chainComplexMap_augmentation]

end StatementNotions.ChainPairing

end
