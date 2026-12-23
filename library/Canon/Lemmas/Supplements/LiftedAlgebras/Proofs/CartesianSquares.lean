import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.CoreProducts
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibrewiseCartesian.Squares
import Canon.Lemmas.HigherCat.PiSquares
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting

/-!
# Homotopy cartesian squares of infinity-categories

## Main definition

* `Supplements.IsCartesianSquare`: the spaces of maps to the square form homotopy pullbacks.

## Main results

* `Supplements.IsCartesianSquare.of_isPullback`: strict pullbacks along isofibrations.
* `Supplements.IsCartesianSquare.paste_iff`: pasting.
* `Supplements.IsCartesianSquare.pi`: products.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits HomotopicalAlgebra
  SSet.modelCategoryQuillen
open HigherCat InfinityCat

noncomputable section

namespace Supplements

variable {U V W W' X Y Z : SSet.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- An equivalence gives weak equivalences of the spaces of maps. -/
theorem isWeakEquivalence_coreMap_ihom_map (hf : IsEquivalence f) (K : SSet.{u}) :
    IsWeakEquivalence (coreMap ((ihom K).map f)) := by
  obtain ⟨_, _, -⟩ := id hf
  exact isWeakEquivalence_coreMap_of_isCategoricalEquivalence
    ((isEquivalence_iff_isCategoricalEquivalence _).1 (hf.ihom_map K))

/-- An isofibration gives Kan fibrations of the spaces of maps. -/
theorem fibration_coreMap_ihom_map_of_isIsofibration (hf : IsIsofibration f) (K : SSet.{u}) :
    Fibration (coreMap ((ihom K).map f)) := by
  obtain ⟨_, _, _, h⟩ := hf
  refine fibration_coreMap_ihom_map f (fun x e he hi => ?_) K
  obtain ⟨x', e', ⟨J⟩, he'⟩ := h x _ (SSet.Edge.mk e he rfl) (hi.elim fun I => ⟨I.ofEq rfl⟩)
  exact ⟨e'.edge, e'.src_eq, he', ⟨J.ofEq rfl⟩⟩

/-- The spaces of maps to a finite product are the products of the spaces of maps. -/
theorem isWeakEquivalence_piLift_coreMap_π {ι : Type} [Finite ι] (B : ι → SSet.{u})
    [∀ i, SSet.Quasicategory (B i)] (K : SSet.{u}) :
    IsWeakEquivalence (Pi.lift fun i => coreMap ((ihom K).map (Pi.π B i))) := by
  have : SSet.Quasicategory (∏ᶜ B) := SSet.quasicategory_pi (P := B)
  refine isWeakEquivalence_piLift_coreMap_ihom (Pi.π B)
    ((isEquivalence_iff_isCategoricalEquivalence _).1 ?_) K
  have e : Pi.lift (Pi.π B) = 𝟙 (∏ᶜ B) := Pi.hom_ext _ _ fun i => by simp
  exact e ▸ isEquivalence_of_isIso (𝟙 (∏ᶜ B))

/-- A square of infinity-categories is *homotopy cartesian* if it commutes and the spaces of maps
from each simplicial set to it form a homotopy pullback square. -/
structure IsCartesianSquare (a : W ⟶ X) (b : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) : Prop where
  w : a ≫ f = b ≫ g
  isHomotopyPullback (K : SSet.{u}) : IsHomotopyPullback (coreMap ((ihom K).map a))
    (coreMap ((ihom K).map b)) (coreMap ((ihom K).map f)) (coreMap ((ihom K).map g))

namespace IsCartesianSquare

/-- A strict pullback along an isofibration is homotopy cartesian. -/
theorem of_isPullback [SSet.Quasicategory Y] (h : IsPullback a b f g) (hf : IsIsofibration f) :
    IsCartesianSquare a b f g := ⟨h.w, fun K => by
  obtain ⟨_, _, -⟩ := id hf
  have := (hf.of_isPullback h).1
  have := fibration_coreMap_ihom_map_of_isIsofibration hf K
  have := fun Q : SSet.{u} => fun [SSet.Quasicategory Q] => kanComplex_core ((ihom K).obj Q)
  exact isHomotopyPullback_of_isPullback_of_fibration_left
    (isPullback_coreMap (h.map (ihom K)).flip).flip⟩

/-- The transpose of a homotopy cartesian square is homotopy cartesian. -/
theorem flip (h : IsCartesianSquare a b f g) : IsCartesianSquare b a g f :=
  ⟨h.w.symm, fun K => (isHomotopyPullback_flip_iff _ _ _ _).1 (h.isHomotopyPullback K)⟩

/-- A square with two parallel equivalences is homotopy cartesian. -/
theorem of_isEquivalence (w : a ≫ f = b ≫ g) (ha : IsEquivalence a) (hg : IsEquivalence g) :
    IsCartesianSquare a b f g := ⟨w, fun K =>
  (isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _
    (isWeakEquivalence_coreMap_ihom_map hg K)).2
    ⟨by simp only [← coreMap_comp, ← Functor.map_comp, w], isWeakEquivalence_coreMap_ihom_map ha K⟩⟩

/-- Pasting of homotopy cartesian squares. -/
theorem paste_iff (h : IsCartesianSquare a b f g) {c : V ⟶ W} {d : V ⟶ U} {k : U ⟶ Y}
    (w : c ≫ b = d ≫ k) : IsCartesianSquare c d b k ↔ IsCartesianSquare (c ≫ a) d f (k ≫ g) := by
  have key (K : SSet.{u}) := isHomotopyPullback_paste_iff (h.isHomotopyPullback K)
    (c := coreMap ((ihom K).map c)) (d := coreMap ((ihom K).map d)) (h := coreMap ((ihom K).map k))
    (by simp only [← coreMap_comp, ← Functor.map_comp, w])
  simp only [← coreMap_comp, ← Functor.map_comp] at key
  exact ⟨fun h' => ⟨by rw [Category.assoc, h.w, reassoc_of% w], fun K => (key K).1 (h'.2 K)⟩,
    fun h' => ⟨w, fun K => (key K).2 (h'.2 K)⟩⟩

/-- An infinity-category equivalent to the corner of a homotopy cartesian square is one. -/
theorem comp_isEquivalence [SSet.Quasicategory Y] (h : IsCartesianSquare a b f g) {e : W' ⟶ W}
    (he : IsEquivalence e) : IsCartesianSquare (e ≫ a) (e ≫ b) f g := by
  have := (h.paste_iff (c := e) (d := e ≫ b) (k := 𝟙 Y) (by rw [Category.comp_id])).1
    (.of_isEquivalence (by rw [Category.comp_id]) he (isEquivalence_of_isIso (𝟙 Y)))
  rwa [Category.id_comp] at this

/-- Finite products of homotopy cartesian squares are homotopy cartesian. -/
theorem pi {ι : Type} [Finite ι] {W X Y Z : ι → SSet.{u}} [∀ i, SSet.Quasicategory (W i)]
    [∀ i, SSet.Quasicategory (X i)] [∀ i, SSet.Quasicategory (Y i)] [∀ i, SSet.Quasicategory (Z i)]
    {a : ∀ i, W i ⟶ X i} {b : ∀ i, W i ⟶ Y i} {f : ∀ i, X i ⟶ Z i} {g : ∀ i, Y i ⟶ Z i}
    (h : ∀ i, IsCartesianSquare (a i) (b i) (f i) (g i)) :
    IsCartesianSquare (Limits.Pi.map a) (Limits.Pi.map b) (Limits.Pi.map f)
      (Limits.Pi.map g) := by
  have w : Limits.Pi.map a ≫ Limits.Pi.map f = Limits.Pi.map b ≫ Limits.Pi.map g := by
    simp only [Limits.Pi.map_comp_map, (h _).w]
  refine ⟨w, fun K => ?_⟩
  have := fun Q : SSet.{u} => fun [SSet.Quasicategory Q] => kanComplex_core ((ihom K).obj Q)
  have hn {A B : ι → SSet.{u}} (t : ∀ i, A i ⟶ B i) : coreMap ((ihom K).map (Limits.Pi.map t)) ≫
      (Pi.lift fun i => coreMap ((ihom K).map (Pi.π B i))) =
        (Pi.lift fun i => coreMap ((ihom K).map (Pi.π A i))) ≫
          Limits.Pi.map fun i => coreMap ((ihom K).map (t i)) := Pi.hom_ext _ _ fun i => by
    simp only [Category.assoc, Pi.lift_π, Limits.Pi.map_π, ← coreMap_comp, ← Functor.map_comp,
      Pi.lift_π_assoc]
  have hK := IsHomotopyPullback.pi fun i => (h i).isHomotopyPullback K
  exact (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_piLift_coreMap_π W K)
    (isWeakEquivalence_piLift_coreMap_π X K) (isWeakEquivalence_piLift_coreMap_π Y K)
    (isWeakEquivalence_piLift_coreMap_π Z K) (hn a) (hn b) (hn f) (hn g)
    (by simp only [← coreMap_comp, ← Functor.map_comp, w]) hK.w).2 hK

/-- Spaces of maps from isomorphic simplicial sets to the members of a product. -/
theorem isHomotopyPullback_piLift {ι : Type} [Finite ι] {A B : SSet.{u}} {A' B' : ι → SSet.{u}}
    [∀ i, SSet.Quasicategory (A' i)] [∀ i, SSet.Quasicategory (B' i)] {ρ : ∀ i, A ⟶ A' i}
    {ρ' : ∀ i, B ⟶ B' i} {φ : A ⟶ B} {φ' : ∀ i, A' i ⟶ B' i}
    (h : IsCartesianSquare (Pi.lift ρ) φ (Limits.Pi.map φ') (Pi.lift ρ')) {K : SSet.{u}}
    {K' : ι → SSet.{u}} (e : ∀ i, K' i ⟶ K) [∀ i, IsIso (e i)] :
    IsHomotopyPullback
      (Pi.lift fun i => coreMap ((ihom K).map (ρ i) ≫ (MonoidalClosed.pre (e i)).app _))
      (coreMap ((ihom K).map φ)) (Limits.Pi.map fun i => coreMap ((ihom (K' i)).map (φ' i)))
      (Pi.lift fun i => coreMap ((ihom K).map (ρ' i) ≫ (MonoidalClosed.pre (e i)).app _)) := by
  have hπ (C : ι → SSet.{u}) [∀ i, SSet.Quasicategory (C i)] : IsWeakEquivalence (Pi.lift fun i =>
      coreMap ((ihom K).map (Pi.π C i) ≫ (MonoidalClosed.pre (e i)).app _)) := by
    have (i : ι) : IsIso (coreMap ((MonoidalClosed.pre (e i)).app (C i))) :=
      ⟨coreMap ((MonoidalClosed.pre (inv (e i))).app (C i)),
        by rw [← coreMap_comp, ← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.inv_hom_id,
          MonoidalClosed.pre_id, NatTrans.id_app, coreMap_id],
        by rw [← coreMap_comp, ← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.hom_inv_id,
          MonoidalClosed.pre_id, NatTrans.id_app, coreMap_id]⟩
    have he : (Pi.lift fun i => coreMap ((ihom K).map (Pi.π C i))) ≫
        (Limits.Pi.map fun i => coreMap ((MonoidalClosed.pre (e i)).app (C i))) =
          Pi.lift fun i => coreMap ((ihom K).map (Pi.π C i) ≫ (MonoidalClosed.pre (e i)).app _) :=
      Pi.hom_ext _ _ fun i => by
        rw [Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc, Pi.lift_π, coreMap_comp]
    exact he ▸ (isWeakEquivalence_piLift_coreMap_π C K).comp (isWeakEquivalence_of_isIso _)
  have hc {D : SSet.{u}} {C : ι → SSet.{u}} (t : ∀ i, D ⟶ C i) :
      coreMap ((ihom K).map (Pi.lift t)) ≫ (Pi.lift fun i =>
          coreMap ((ihom K).map (Pi.π C i) ≫ (MonoidalClosed.pre (e i)).app _)) =
        Pi.lift fun i => coreMap ((ihom K).map (t i) ≫ (MonoidalClosed.pre (e i)).app _) :=
    Pi.hom_ext _ _ fun i => by
      rw [Category.assoc, Pi.lift_π, Pi.lift_π, ← coreMap_comp, ← Functor.map_comp_assoc,
        Pi.lift_π]
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _) (hπ A')
    (isWeakEquivalence_id _) (hπ B') ?_ ?_ ?_ ?_ (h.isHomotopyPullback K).w ?_).1
      (h.isHomotopyPullback K)
  · rw [hc, Category.id_comp]
  · rw [Category.id_comp, Category.comp_id]
  · refine Pi.hom_ext _ _ fun i => ?_
    rw [Category.assoc, Pi.lift_π, Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc,
      ← coreMap_comp, ← coreMap_comp, ← Functor.map_comp_assoc, Limits.Pi.map_π,
      Functor.map_comp, Category.assoc, Category.assoc, NatTrans.naturality]
  · rw [hc, Category.id_comp]
  · refine Pi.hom_ext _ _ fun i => ?_
    have hi : ρ i ≫ φ' i = φ ≫ ρ' i := by simpa using congrArg (· ≫ Pi.π B' i) h.w
    rw [Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc, Category.assoc, Pi.lift_π,
      ← coreMap_comp, ← coreMap_comp, ← Functor.map_comp_assoc, ← hi, Functor.map_comp,
      Category.assoc, Category.assoc, NatTrans.naturality]

end IsCartesianSquare

end Supplements

end
