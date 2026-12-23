import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Relative.Layout
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Products of prestacks

The exchange of the factors of a product, products of maps, and the squares of prestacks that come
from products.

## Main definitions

* `SatakeTheory.prodSwap`: the exchange of the factors.

## Main results

* `SatakeTheory.CoarseFunctor.isPullback_points_of_isIso`: prestacks with the projections of a product
* `SatakeTheory.Tori.isPullback_prodMap_id`: products of a map with a prestack
* `SatakeTheory.Tori.hasFiniteProducts_prestack`: prestacks have finite products
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack
open Limits (BinaryFan HasFiniteProducts HasLimit HasTerminal IsTerminal)

noncomputable section

variable {k : Type u} [Field k]

/-- The exchange of the factors of a product. -/
def SatakeTheory.prodSwap (U V : Prestack k) : prod U V ≅ prod V U where
  hom := prod.lift (prod.snd U V) (prod.fst U V)
  inv := prod.lift (prod.snd V U) (prod.fst V U)
  hom_inv_id := prod.hom_ext (by simp only [Category.assoc, Category.id_comp, prod.lift_fst,
    prod.lift_snd]) (by simp only [Category.assoc, Category.id_comp, prod.lift_fst, prod.lift_snd])
  inv_hom_id := prod.hom_ext (by simp only [Category.assoc, Category.id_comp, prod.lift_fst,
    prod.lift_snd]) (by simp only [Category.assoc, Category.id_comp, prod.lift_fst, prod.lift_snd])

/-- Prestacks have finite products. -/
theorem SatakeTheory.Tori.hasFiniteProducts_prestack (k : Type u) [Field k] :
    HasFiniteProducts (Prestack k) := by
  have h {X : Prestack k} (f g : X ⟶ point k) : f = g :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((Category.comp_id _).symm.trans
      ((Over.w _).trans ((Over.w _).symm.trans (Category.comp_id _)))))
  have : HasTerminal (Prestack k) := (IsTerminal.ofUniqueHom toPoint fun _ _ => h _ _).hasTerminal
  have : ∀ {X Y : Prestack k}, HasLimit (Limits.pair X Y) :=
    ⟨⟨_, BinaryFan.isLimitMk (fun s => prod.lift s.fst s.snd) (fun _ => prod.lift_fst _ _)
      (fun _ => prod.lift_snd _ _) fun s m h₁ h₂ => prod.hom_ext
        (h₁.trans (prod.lift_fst _ _).symm) (h₂.trans (prod.lift_snd _ _).symm)⟩⟩
  have := Limits.hasBinaryProducts_of_hasLimit_pair (Prestack k)
  exact hasFiniteProducts_of_has_binary_and_terminal

/-- The product with `Y` of a map to `D` is a strict base change of it. -/
theorem SatakeTheory.Tori.isPullback_prodMap_id {k : Type u} [CommRing k] (Y : Prestack k)
    {U D : Prestack k} (u : U ⟶ D) : IsPullback (Hom.points (prod.map (𝟙 Y) u))
      (Hom.points (prod.snd Y U)) (Hom.points (prod.snd Y D)) (Hom.points u) := by
  refine IsPullback.of_right (h₁₂ := Hom.points (prod.fst Y D)) (v₁₃ := Y.proj) (h₂₂ := D.proj) ?_
    (congrArg (fun m : prod Y U ⟶ D => Hom.points m) (prod.map_snd _ _))
      (IsPullback.of_hasPullback _ _)
  rw [show Hom.points (prod.map (𝟙 Y) u) ≫ Hom.points (prod.fst Y D) = Hom.points (prod.fst Y U)
    from congrArg (fun m : prod Y U ⟶ Y => Hom.points m)
      ((prod.map_fst _ _).trans (Category.comp_id _)), Hom.points_proj]
  exact IsPullback.of_hasPullback _ _

namespace SatakeTheory.CoarseFunctor

/-- The fibre product over the point is the product. -/
theorem exists_iso_fibreProduct_point (Z D : Prestack k) :
    ∃ c : fibreProduct (toPoint Z) (toPoint D) ≅ prod Z D,
      c.hom ≫ prod.fst Z D = fibreProduct.fst (toPoint Z) (toPoint D) ∧
        c.hom ≫ prod.snd Z D = fibreProduct.snd (toPoint Z) (toPoint D) := by
  obtain ⟨c, h₁, h₂⟩ := exists_iso_fibreProduct_prod (W := D) (toPoint Z)
  exact ⟨c ≪≫ prodSwap D Z, by rw [Iso.trans_hom, Category.assoc, prodSwap, prod.lift_fst, h₂],
    by rw [Iso.trans_hom, Category.assoc, prodSwap, prod.lift_snd, h₁]⟩

/-- Products of maps compose. -/
theorem prodMap_comp_prodMap {k : Type u} [CommRing k] {A B C A' B' C' : Prestack k} (f : A ⟶ B)
    (g : B ⟶ C) (f' : A' ⟶ B') (g' : B' ⟶ C') :
    prod.map f f' ≫ prod.map g g' = prod.map (f ≫ g) (f' ≫ g') :=
  prod.hom_ext (by rw [Category.assoc, prod.map_fst, ← Category.assoc, prod.map_fst, prod.map_fst,
    Category.assoc]) (by rw [Category.assoc, prod.map_snd, ← Category.assoc, prod.map_snd,
      prod.map_snd, Category.assoc])

/-- A prestack with the projections of a product is the base change of each factor. -/
theorem isPullback_points_of_isIso {W T Z : Prestack k} {w : Z ⟶ W} {p : Z ⟶ T}
    (hZ : IsIso (prod.lift w p)) : IsPullback (Hom.points p) (Hom.points w) T.proj W.proj := by
  have : IsIso (Hom.points (prod.lift w p)) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map (prod.lift w p)))
  have hp : Hom.points (prod.lift w p) ≫ Hom.points (prod.snd W T) = Hom.points p :=
    congrArg Hom.points (prod.lift_snd w p)
  have hw : Hom.points (prod.lift w p) ≫ Hom.points (prod.fst W T) = Hom.points w :=
    congrArg Hom.points (prod.lift_fst w p)
  exact (LanglandsTheory.isPullback_points_prodSnd W T).of_iso
    (asIso (Hom.points (prod.lift w p))).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [← hp]) (by simp [← hw]) (by simp) (by simp)

end SatakeTheory.CoarseFunctor
