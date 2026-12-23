import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.ComponentArrows
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.SheafPullback
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TupleSheaves
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.MovedPairs
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.EdgeReadings

/-!
# Counits at the positions of a tuple

Sheaves over a tuple are the tuples of the sheaves at its positions, compatibly with pullback along
a map of spaces over the operations.  So arrows through which all arrows from pullbacks factor
uniquely are counits at all positions.

## Main results

* `SatakeTheory.exists_isCounit_position`: the counit at a position.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.MarkedPair InfinityCat.Operators DerivedGeometry LanglandsSpectral
  LanglandsStatement
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open LanglandsTheory.Sections
open SatakeTheory.LocalHecke (colourIdentity)

noncomputable section

namespace SatakeTheory

section Arrow

variable {C D : Type*} [Category* C] [Category* D]

/-- Arrows after an identification of their sources. -/
theorem arrow_mk_eqToHom_comp {X X' Y : C} (h : X = X') (f : X' ⟶ Y) :
    Arrow.mk (eqToHom h ≫ f) = Arrow.mk f := by
  subst h
  simp

/-- Arrows after a component of an identification of functors. -/
theorem arrow_mk_eqToIso_app_comp {F G : C ⥤ D} (h : F = G) (m : C) {Y : D} (f : F.obj m ⟶ Y) :
    Arrow.mk ((eqToIso h).inv.app m ≫ f) = Arrow.mk f := by
  subst h
  simp

/-- **Counits are counits in the components** of products of functors, also after equivalences. -/
theorem exists_isCounit_component {ι : Type*} {C' D' : ι → Type*} [∀ i, Category* (C' i)]
    [∀ i, Category* (D' i)] {E : ∀ i, C ⥤ C' i} {E' : ∀ i, D ⥤ D' i}
    [(Functor.pi' E).IsEquivalence] [(Functor.pi' E').IsEquivalence] {Φ : C ⥤ D}
    {Ψ : ∀ i, C' i ⥤ D' i} (h : ∀ i, Φ ⋙ E' i = E i ⋙ Ψ i) (i : ι) {C₁ D₁ : Type*}
    [Category* C₁] [Category* D₁] {T : C' i ⥤ C₁} {T' : D' i ⥤ D₁} (_ : T.IsEquivalence)
    (_ : T'.IsEquivalence) {Ψ₁ : C₁ ⥤ D₁} (h₁ : T ⋙ Ψ₁ = Ψ i ⋙ T') {a : C} {y : D}
    {c : Φ.obj a ⟶ y} (hc : ∀ b, Function.Bijective fun t : b ⟶ a => Φ.map t ≫ c) :
    ∃ θ : Ψ₁.obj ((E i ⋙ T).obj a) ⟶ (E' i ⋙ T').obj y,
      IsCounit Ψ₁ θ ∧ Arrow.mk θ = Arrow.mk ((E' i ⋙ T').map c) :=
  ⟨_, (bijective_comp_iff_of_square T T' (Ψ i) Ψ₁ h₁ _).2
    (bijective_component (fun j => eqToIso (h j)) hc i), (arrow_mk_eqToHom_comp _ _).trans
      (arrow_mk_map _ (arrow_mk_eqToIso_app_comp (h i) a _))⟩

end Arrow

variable {k : Type u} [Field k] [CharZero k] {V V' : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  {ω' : V' ⟶ nerve FactorisationOperation.{u + 1}} {a' : V' ⟶ animatedAlgebras k}
  (hV : leftFibrations (lift ω a)) (hV' : leftFibrations (lift ω' a')) {g : V' ⟶ V}
  (hω : g ≫ ω = ω') (ha : g ≫ a = a') {Y : FactorisationOperad.{u + 1}}

/-- **Counits over a tuple are counits at its positions.** -/
theorem exists_isCounit_position
    {m : ((truncation 2).obj (sheavesOver ω a (.mk₀ Y))).HomotopyCategory}
    {d : ((truncation 2).obj (sheavesOver ω' a' (.mk₀ Y))).HomotopyCategory}
    (e : (mapHomotopyCategory ((truncation 2).map (pullbackSections (moduleFamilyProj k) (.mk₀ Y)
      (dgPointsOverMap g ha) (dgPointsOverMap_operation hω ha) (pullback.lift_snd _ _ _)))).obj m ⟶
        d)
    (he : ∀ v, Function.Bijective fun t : v ⟶ m => (mapHomotopyCategory ((truncation 2).map
      (pullbackSections (moduleFamilyProj k) (.mk₀ Y) (dgPointsOverMap g ha)
        (dgPointsOverMap_operation hω ha) (pullback.lift_snd _ _ _)))).map t ≫ e)
    (i : Fin Y.index.card) :
    ∃ θ : (colourPullback (operationPrestackMap hω ha hV hV' (colourIdentity Y i))).obj
        ((positionHo hV (.mk₀ Y) i).obj m) ⟶ (positionHo hV' (.mk₀ Y) i).obj d,
      IsCounit (colourPullback _) θ ∧
        Arrow.mk θ = Arrow.mk ((positionHo hV' (.mk₀ Y) i).map e) := by
  let φ := operationPrestackMap hω ha hV hV' (colourIdentity Y i)
  have h₁ : (Functor.pi' fun j => mapHomotopyCategory ((truncation 2).map
      (positionSheaf hV (.mk₀ Y) j))).IsEquivalence := isEquivalence_pi'_positionSheaf hV Y
  have h₂ : (Functor.pi' fun j => mapHomotopyCategory ((truncation 2).map
      (positionSheaf hV' (.mk₀ Y) j))).IsEquivalence := isEquivalence_pi'_positionSheaf hV' Y
  have sq : ∀ j, mapHomotopyCategory ((truncation 2).map (pullbackSections (moduleFamilyProj k)
      (.mk₀ Y) (dgPointsOverMap g ha) (dgPointsOverMap_operation hω ha)
      (pullback.lift_snd _ _ _))) ⋙
        mapHomotopyCategory ((truncation 2).map (positionSheaf hV' (.mk₀ Y) j)) =
      mapHomotopyCategory ((truncation 2).map (positionSheaf hV (.mk₀ Y) j)) ⋙
        mapHomotopyCategory ((truncation 2).map (Prestack.underlyingPullback
          (operationPrestackMap hω ha hV hV' (colourIdentity Y j)))) := fun j =>
    (mapHomotopyCategory_comp _ _).symm.trans ((congrArg (fun F => mapHomotopyCategory
      ((truncation 2).map F)) (pullbackSections_positionSheaf hω ha hV hV' (.mk₀ Y) j)).trans
        (mapHomotopyCategory_comp _ _))
  have hsq : toSheafColours _ ⋙ colourPullback φ =
      mapHomotopyCategory ((truncation 2).map (Prestack.underlyingPullback φ)) ⋙
        toSheafColours _ :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
      (colourPullback_map_toSheafColours φ f).trans ((Category.id_comp _).symm.trans
        (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))
  exact exists_isCounit_component sq i (isEquivalence_underlyingToColours _)
    (isEquivalence_underlyingToColours _) hsq he

end SatakeTheory

end
