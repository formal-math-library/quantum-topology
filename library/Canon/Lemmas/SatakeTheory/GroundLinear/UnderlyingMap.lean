import Canon.Lemmas.SatakeTheory.GroundLinear.TotalQuasiIso
import Canon.Lemmas.SatakeTheory.GroundLinear.UnderlyingComplexes

/-!
# Chain maps on the complexes of vector spaces beneath complexes of modules

## Main definitions and results

* `SatakeTheory.underlyingMap f`, with `SatakeTheory.underlyingMap_id` and
  `SatakeTheory.underlyingMap_comp`.
-/

universe u

open CategoryTheory DerivedGeometry

namespace SatakeTheory

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A]
  {K L M : ChainComplex (ModuleCat.{u} A) ℤ}

/-- A chain map of complexes of `A`-modules, on the complexes of vector spaces beneath. -/
noncomputable def underlyingMap (f : K ⟶ L) :
    (ActionEntry.underlying (k := k) (.inr K)).toDGModule ⟶
      (ActionEntry.underlying (k := k) (.inr L)).toDGModule :=
  (ActionEntry.underlyingIso (k := k) (.inr K)).inv ≫ totalHom f ≫
    (ActionEntry.underlyingIso (k := k) (.inr L)).hom

variable (K) in
/-- The identity on the complexes of vector spaces. -/
theorem underlyingMap_id : underlyingMap (k := k) (𝟙 K) = 𝟙 _ := by
  have h : totalHom (k := k) (𝟙 K) = 𝟙 (total k K) :=
    DGModule.hom_ext fun x => DFunLike.congr_fun (DirectSum.lmap_id (M := fun n => K.X n)) x
  rw [underlyingMap, h]
  exact (congrArg ((ActionEntry.underlyingIso (k := k) (.inr K)).inv ≫ ·)
    (Category.id_comp _)).trans (Iso.inv_hom_id _)

/-- Composites on the complexes of vector spaces. -/
theorem underlyingMap_comp (f : K ⟶ L) (g : L ⟶ M) :
    underlyingMap (k := k) (f ≫ g) = underlyingMap f ≫ underlyingMap g := by
  have h : totalHom (k := k) (f ≫ g) = totalHom f ≫ totalHom g :=
    DGModule.hom_ext fun x => DFunLike.congr_fun
      (DirectSum.lmap_comp (fun n => (f.f n).hom) fun n => (g.f n).hom) x
  have key : ∀ {X X' Y Y' Z Z' : DGModule (groundAlgebra k).obj} (a : X ≅ X') (b : Y ≅ Y')
      (c : Z ≅ Z') (f : X ⟶ Y) (g : Y ⟶ Z), a.inv ≫ (f ≫ g) ≫ c.hom =
        (a.inv ≫ f ≫ b.hom) ≫ b.inv ≫ g ≫ c.hom := fun a b c f g => by simp
  rw [underlyingMap, h]
  exact key _ _ _ _ _

end SatakeTheory
