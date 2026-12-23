import Canon.Lemmas.MainEquivalence.DegreeParts.ComposedActions
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.SymmetricSheaves
import Canon.Lemmas.MainEquivalence.DegreeParts.TransportedInvariants
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.InvariantKernels
import Canon.Lemmas.MainEquivalence.Quotients.Proofs.ColourQuotient
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SheafWeights

/-!
# Universal invariant arrows in the monoidal categories of sheaves

Sheaves with actions of groups, in the homotopy categories of sheaves, give sheaves with actions in
the monoidal homotopy categories.  So do their inverse images along isomorphisms of prestacks.  Both
carry jointly universal invariant arrows to such arrows.

## Main definitions

* `SatakeTheory.MainEquivalence.ActedSheaf.ofSheaf`: the inverse image of a sheaf with an action, in
  the monoidal homotopy category.

## Main results

* `IsUniversalInvariant.ofSheaf`: universal invariant arrows.
-/

noncomputable section

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

namespace SatakeTheory.MainEquivalence

/-- Two squares of functors, one after the other. -/
theorem comp_squares {A A' B B' C C' : Type*} [Category* A] [Category* A'] [Category* B]
    [Category* B'] [Category* C] [Category* C'] {P : A ⥤ A'} {t : A ⥤ B} {t' : A' ⥤ B'}
    {P' : B ⥤ B'} {p : B ⥤ C} {p' : B' ⥤ C'} {Q : C ⥤ C'} (h : P ⋙ t' = t ⋙ P')
    (h' : P' ⋙ p' = p ⋙ Q) : P ⋙ t' ⋙ p' = (t ⋙ p) ⋙ Q := by
  rw [← Functor.assoc, h, Functor.assoc, h', Functor.assoc]

variable {k : Type u} [Field k] [CharZero k]

section Single

variable {H : Type*} [Group H] {Y Z : Prestack k} {t : H → (Y ⟶ Y)}
  {hP : ∀ σ τ, sheafPullback (t τ) ⋙ sheafPullback (t σ) = sheafPullback (t (σ * τ))}
  {s : H → (Z ⟶ Z)} (hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ))
  {p : Z ⟶ Y} (hp : ∀ σ, s σ ≫ p = p ≫ t σ)

theorem sheafPullback_comp_colourPullback {p : Z ⟶ Y} {s : Z ⟶ Z} {t : Y ⟶ Y} (h : s ≫ p = p ≫ t) :
    sheafPullback t ⋙ toSheafColours Y ⋙ colourPullback p =
      (toSheafColours Y ⋙ colourPullback p) ⋙ colourPullback s :=
  comp_squares (sheafPullback_comp_toSheafColours t)
    ((colourPullback_of_comp h.symm).trans (colourPullback_comp rfl))

variable (c : ActedObject (fun σ => sheafPullback (t σ)) hP)

/-- **The inverse image of a sheaf with an action**, in the monoidal homotopy category. -/
def ActedSheaf.ofSheaf : ActedSheaf hs :=
  c.map (toSheafColours Y ⋙ colourPullback p) fun σ => sheafPullback_comp_colourPullback (hp σ)

/-- Inverse images along composites. -/
theorem ActedSheaf.isEquivariant_ofSheaf {Z' : Prestack k} {s' : H → (Z' ⟶ Z')}
    (hs' : ∀ σ τ, s' σ ≫ s' τ = s' (σ * τ)) {v : Z' ⟶ Z} (hv : ∀ σ, s' σ ≫ v = v ≫ s σ)
    {p' : Z' ⟶ Y} (hp' : ∀ σ, s' σ ≫ p' = p' ≫ t σ) (h : (toSheafColours Y ⋙ colourPullback p) ⋙
      colourPullback v = toSheafColours Y ⋙ colourPullback p') :
    ActedObject.IsEquivariant (ofSheaf hs' hp' c) ((ofSheaf hs hp c).pullback hs' v hv)
      (eqToHom (Functor.congr_obj h c.obj).symm) :=
  c.isEquivariant_eqToHom_map (fun σ => sheafPullback_comp_colourPullback (hp σ))
    (fun σ => (colourPullback_of_comp (hv σ).symm).trans (colourPullback_comp rfl))
    (fun σ => sheafPullback_comp_colourPullback (hp' σ)) h.symm

end Single

variable {I : Type*} {H : I → Type*} [∀ i, Group (H i)] {Y Z : I → Prestack k} {Y₀ Z₀ : Prestack k}
  {t : ∀ i, H i → (Y i ⟶ Y i)}
  {hP : ∀ i σ τ, sheafPullback (t i τ) ⋙ sheafPullback (t i σ) = sheafPullback (t i (σ * τ))}
  {s : ∀ i, H i → (Z i ⟶ Z i)} (hs : ∀ i σ τ, s i σ ≫ s i τ = s i (σ * τ)) {p : ∀ i, Z i ⟶ Y i}
  (hp : ∀ i σ, s i σ ≫ p i = p i ≫ t i σ) {r : ∀ i, Y i ⟶ Y₀} {r' : ∀ i, Z i ⟶ Z₀} {p₀ : Z₀ ⟶ Y₀}
  (w : ∀ i, p i ≫ r i = r' i ≫ p₀)

/-- **Universal invariant arrows** in the monoidal homotopy categories. -/
theorem IsUniversalInvariant.ofSheaf (c : ∀ i, ActedObject (fun σ => sheafPullback (t i σ)) (hP i))
    (hr : ∀ i σ, t i σ ≫ r i = r i) {N : qcohHo.obj (op Y₀)}
    {x : ∀ i, (c i).obj ⟶ (sheafPullback (r i)).obj N}
    (hx : IsUniversalInvariant (fun i => (c i).onArrows fun σ => sheafPullback_of_comp (hr i σ)) x)
    [IsIso p₀] (hpi : ∀ i, IsIso (p i)) (hr' : ∀ i σ, s i σ ≫ r' i = r' i) :
    IsUniversalInvariant (fun i => (ActedSheaf.ofSheaf (hs i) (hp i) (c i)).toBase (hr' i))
      fun i => MainEquivalence.squareArrow (comp_squares (sheafPullback_comp_toSheafColours (r i))
        ((colourPullback_of_comp (w i)).trans (colourPullback_comp rfl))) (x i) := by
  have (Y : Prestack k) : (toSheafColours Y).IsEquivalence := isEquivalence_toSheafColours Y
  have h {Y Z : Prestack k} (f : Y ⟶ Z) (_ : IsIso f) : (colourPullback f).IsEquivalence :=
    Tori.isEquivalence_colourPullback (isPointwiseEquivalence_of_isIso f)
  have := h p₀ inferInstance
  have hE (i : I) : (toSheafColours (Y i) ⋙ colourPullback (p i)).IsEquivalence :=
    have := h (p i) (hpi i)
    inferInstance
  exact hx.map_equivalence c (fun i σ => sheafPullback_of_comp (hr i σ)) hE _ _
    fun i σ => colourPullback_of_comp (hr' i σ)

end SatakeTheory.MainEquivalence

end
