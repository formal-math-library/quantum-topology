import Canon.Lemmas.DerivedGeometry.DG.TupleSimplices
import Canon.Lemmas.DerivedGeometry.DGModule.Basic
import Canon.DerivedGeometry.DG.OperatorCategory

/-!
# Maps of tuples of dg modules over the identity of the positions

Maps of dg modules at all positions of a tuple give a map of tuples, and composing with it applies
the maps to the members or to the values, without signs.

## Main definitions and results

* `SatakeTheory.familyHom g`, with `SatakeTheory.familyHom_comp_maps` and
  `SatakeTheory.comp_familyHom_maps`.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace SatakeTheory

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- The value of a map of dg modules at a homogeneous element. -/
def applyHomog {M N : DGModule R.obj} (g : M ⟶ N) (x : M.Homog) : N.Homog :=
  ⟨x.degree, g.toLinearMap x.val, g.map_mem x.mem⟩

variable {n : FinPtd.{u}} {M N P : Fin n.card → DGModule R.obj}

/-- Maps of dg modules at all positions, as a map of tuples. -/
def familyHom (g : ∀ a, M a ⟶ N a) :
    (⟨R, n, M⟩ : ModuleTuple.{u} k) ⟶ ⟨R, n, N⟩ where
  algHom := 𝟙 R
  indexHom := 𝟙 n
  maps a := MultilinearMap.ofSemilinear (𝟙 R : R ⟶ R).hom M a (ModuleTuple.fibre_id a) (N a)
    (g a).toLinearMap.toAddMonoidHom (g a).map_mem (fun r u => (g a).toLinearMap.map_smul r u)
    (g a).map_d

/-- Maps of dg modules applied before a map of tuples. -/
lemma familyHom_comp_maps (g : ∀ a, M a ⟶ N a) {Z : ModuleTuple.{u} k}
    (F : (⟨R, n, N⟩ : ModuleTuple.{u} k) ⟶ Z) (j : Fin Z.index.card) (x : ∀ a, (M a).Homog) :
    ((familyHom g ≫ F).maps j).toFun x = (F.maps j).toFun fun a => applyHomog (g a) (x a) := by
  change ((crossing _ _ _).negOnePow : ℤ) • (F.maps j).toFun _ = _
  rw [show crossing (familyHom g).indexHom _ _ = 0 from Koszul.crossing_id_eq_zero _ _,
    Int.negOnePow_zero, Units.val_one, one_smul]
  refine (F.maps j).congr' fun a _ => DGModule.Homog.ext ?_ rfl
  change ∑ b ∈ fibre (𝟙 n : n ⟶ n) a, (x b).degree = _
  exact (Finset.sum_congr rfl fun _ _ => rfl).trans (by
    rw [ModuleTuple.fibre_id, Finset.sum_singleton]; rfl)

/-- Maps of dg modules applied to the values of a map of tuples. -/
lemma comp_familyHom_maps {X : ModuleTuple.{u} k}
    (F : X ⟶ (⟨R, n, M⟩ : ModuleTuple.{u} k)) (g : ∀ a, M a ⟶ N a) (j : Fin n.card)
    (x : ∀ a, (X.obj a).Homog) :
    ((F ≫ familyHom g).maps j).toFun x = (g j).toLinearMap ((F.maps j).toFun x) := by
  change ((crossing F.indexHom _ _).negOnePow : ℤ) • (g j).toLinearMap ((F.maps j).toFun x) = _
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  rintro a ha b hb ⟨-, i, i', hi, hi', h⟩
  have key : ∀ e, e ∈ fibre (F.indexHom ≫ 𝟙 n : X.index ⟶ n) j → F.indexHom e = some j :=
    fun e he => by
      have he' : (F.indexHom e).bind some = some j := mem_fibre.1 he
      rwa [Option.bind_fun_some] at he'
  obtain rfl := Option.some_injective _ (hi.symm.trans (key a ha))
  obtain rfl := Option.some_injective _ (hi'.symm.trans (key b hb))
  exact lt_irrefl _ h

lemma familyHom_id : familyHom (fun a => 𝟙 (M a)) = 𝟙 (⟨R, n, M⟩ : ModuleTuple.{u} k) :=
  ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl

lemma familyHom_comp (g : ∀ a, M a ⟶ N a) (h : ∀ a, N a ⟶ P a) :
    familyHom g ≫ familyHom h = familyHom fun a => g a ≫ h a :=
  ModuleTuple.Hom.ext (Category.comp_id _) (Category.comp_id _) fun j x =>
    (comp_familyHom_maps (familyHom g) h j x).trans rfl

/-- Isomorphisms of dg modules at all positions, as an isomorphism of tuples. -/
@[simps] def familyIso (g : ∀ a, M a ≅ N a) :
    (⟨R, n, M⟩ : ModuleTuple.{u} k) ≅ ⟨R, n, N⟩ where
  hom := familyHom fun a => (g a).hom
  inv := familyHom fun a => (g a).inv
  hom_inv_id := by simp only [familyHom_comp, Iso.hom_inv_id, familyHom_id]
  inv_hom_id := by simp only [familyHom_comp, Iso.inv_hom_id, familyHom_id]

end SatakeTheory
