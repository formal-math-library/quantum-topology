import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.MovedOuterPicture
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.WeightedValue
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.HeldColour

/-!
# Normalised values held outside a disc

A normalised value up to a section along an outer picture is held when it is a common map into
the diagram with a fixed code in the disc, followed by the class of the held map divided by its
value from weighted colourings of that diagram, which agree outside the disc with the colouring
of the drawn one. Where columns over the disc all end with arcs alone, those colourings give that
colouring alone. This is kept over maps in the disc that force the middle and changes of the
outer picture by maps of the common diagrams.

## Main definitions

* `LinkCobordism.IsHeldValue`.

## Main results

* `LinkCobordism.IsHeldValue.comp`: through a map over the disc;
* `LinkCobordism.IsHeldValue.comp_outer`: through a map outside it.
-/

noncomputable section

namespace Canon.LinkCobordism

open CategoryTheory BarNatan LinkHomology VirtualTangleDiagram

attribute [local instance] Mat_.linear

variable {κ : ∀ X : DrawnDiagram, PointColouring X.diagram}
  {B : ∀ X : DrawnDiagram, (ofLinkDiagram X.diagram).Layer 0}

/-- The normalised value is a common map, then the held class over its weighted value, the weights
agreeing outside the disc with the colouring; for one sort of columns they give it alone. -/
structure IsHeldValue (hκ : ∀ X, IsCanonicalColour X.diagram (B X).1 (κ X)) (side : Bool)
    {n : ℕ} {P : OuterPicture n} {c : ℝ × ℝ} {r ρ : ℝ} {U X : DrawnDiagram}
    (S : P.Section c r ρ X) {W : VirtualTangleDiagram n} {hW : W.IsPlanar} {D : LinkDiagram}
    (cD : Cut P.code (P.pieces W) (ofLinkDiagram D)) (hD : (ofLinkDiagram D).IsPlanar)
    (θ : (normalisedTheory (colouringCycles hκ)).obj U ⟶ gaussianBracket (ofLinkDiagram D) hD)
    (w : CanonicalWeight D)
    (u : W.bracket ℤ hW ⟶ S.filling.code.bracket ℤ S.filling.isPlanar)
    (ψ : (normalisedTheory (colouringCycles hκ)).obj U ⟶
      (normalisedTheory (colouringCycles hκ)).obj X) : Prop where
  /-- Weighted colourings agree outside the disc with the colouring. -/
  agrees : ∀ C z, w C z ≠ 0 → S.AgreesOutside cD hW z (κ X)
  /-- The value is not zero. -/
  value_ne : weightedValue w (B X) (κ X) (S.heldMap cD hD u) ≠ 0
  /-- They give the colouring alone, where all columns end with arcs alone. -/
  forced : side = false → ∀ (C : (ofLinkDiagram X.diagram).Layer 0) (l : PointColouring X.diagram),
    IsCanonicalColour X.diagram C.1 l → weightedValue w C l (S.heldMap cD hD u) ≠ 0 → l = κ X
  /-- The value through the held map. -/
  eq : ψ = Ring.inverse (weightedValue w (B X) (κ X) (S.heldMap cD hD u)) •
    (θ ≫ gaussianClass (S.heldMap cD hD u))

/-- Maps homotopic up to sign have one class over their value. -/
theorem inverse_smul_gaussianClass_congr {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
    {hD' : (ofLinkDiagram D').IsPlanar} {w : CanonicalWeight D}
    {C : (ofLinkDiagram D').Layer 0} {l : PointColouring D'} (hl : IsCanonicalColour D' C.1 l)
    {f g : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD'}
    (h : Nonempty (Homotopy f g) ∨ Nonempty (Homotopy f (-g))) :
    Ring.inverse (weightedValue w C l f) • gaussianClass f =
        Ring.inverse (weightedValue w C l g) • gaussianClass g ∧
      (weightedValue w C l f ≠ 0 ↔ weightedValue w C l g ≠ 0) := by
  rcases h with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩
  · rw [weightedValue_eq_of_homotopy h hl, gaussianClass_eq_of_homotopy h]
    exact ⟨rfl, Iff.rfl⟩
  · rw [weightedValue_eq_of_homotopy h hl, gaussianClass_eq_of_homotopy h, map_neg,
      gaussianClass_neg]
    refine ⟨?_, not_congr neg_eq_zero⟩
    have hinv : ∀ a : GaussianInt, Ring.inverse (-a) = -Ring.inverse a := fun a => by
      by_cases ha : IsUnit a
      · obtain ⟨v, rfl⟩ := ha
        rw [← Units.val_neg, Ring.inverse_unit, Ring.inverse_unit, inv_neg, Units.val_neg]
      · rw [Ring.inverse_non_unit _ ha, Ring.inverse_non_unit _ (mt (IsUnit.neg_iff _).1 ha),
          neg_zero]
    rw [hinv, neg_smul, smul_neg, neg_neg]

variable {hκ : ∀ X, IsCanonicalColour X.diagram (B X).1 (κ X)} {side : Bool} {n : ℕ}
  {P : OuterPicture n} {c : ℝ × ℝ} {r ρ : ℝ} {U X Y : DrawnDiagram} {S : P.Section c r ρ X}
  {W : VirtualTangleDiagram n} {hW : W.IsPlanar} {D : LinkDiagram}
  {cD : Cut P.code (P.pieces W) (ofLinkDiagram D)} {hD : (ofLinkDiagram D).IsPlanar}
  {θ : (normalisedTheory (colouringCycles hκ)).obj U ⟶ gaussianBracket (ofLinkDiagram D) hD}
  {w : CanonicalWeight D} {u : W.bracket ℤ hW ⟶ S.filling.code.bracket ℤ S.filling.isPlanar}
  {ψ : (normalisedTheory (colouringCycles hκ)).obj U ⟶
    (normalisedTheory (colouringCycles hκ)).obj X}

/-- A held value followed by a map with which values multiply in the middle. -/
theorem IsHeldValue.eq_comp (h : IsHeldValue hκ side S cD hD θ w u ψ)
    (g : drawnBracket X ⟶ drawnBracket Y)
    (hmid : ∀ (C : (ofLinkDiagram X.diagram).Layer 0) (l : PointColouring X.diagram),
      IsCanonicalColour X.diagram C.1 l → weightedValue w C l (S.heldMap cD hD u) ≠ 0 →
        colourEntry l (κ Y) (chainEntry ℤ X.drawing.isPlanar_ofLinkDiagram
          Y.drawing.isPlanar_ofLinkDiagram g 0 C (B Y)) ≠ 0 → l = κ X) :
    ψ ≫ normalised (colouringCycles hκ X) (colouringCycles hκ Y) g =
        Ring.inverse (weightedValue w (B Y) (κ Y) (S.heldMap cD hD u ≫ g)) •
          (θ ≫ gaussianClass (S.heldMap cD hD u ≫ g)) ∧
      (colourPairing (colouringCycles hκ X) (colouringCycles hκ Y) g ≠ 0 →
        weightedValue w (B Y) (κ Y) (S.heldMap cD hD u ≫ g) ≠ 0) := by
  have hm : weightedValue w (B Y) (κ Y) (S.heldMap cD hD u ≫ g) =
      weightedValue w (B X) (κ X) (S.heldMap cD hD u) *
        colourPairing (colouringCycles hκ X) (colouringCycles hκ Y) g :=
    weightedValue_comp_eq_mul g (hκ X) (hκ Y) hmid
  refine ⟨?_, fun hg => hm ▸ mul_ne_zero h.value_ne hg⟩
  rw [h.eq, normalised, hm, gaussianClass_comp, Ring.mul_inverse_rev, Linear.smul_comp,
    Linear.comp_smul, smul_smul, mul_comm, Category.assoc]

/-- **Through a map over the disc** that forces the colouring on the side of all columns. -/
theorem IsHeldValue.comp (h : IsHeldValue hκ side S cD hD θ w u ψ) {φ : ℝ × ℝ → ℝ × ℝ}
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (S₂ : (P.moved φ χ).Section c r ρ Y)
    {v : W.bracket ℤ hW ⟶ S₂.filling.code.bracket ℤ S₂.filling.isPlanar}
    {f : drawnBracket X ⟶ drawnBracket Y}
    (hf : Nonempty (Homotopy (S.heldMap cD hD u ≫ f) (S₂.heldMap cD hD v)) ∨
      Nonempty (Homotopy (S.heldMap cD hD u ≫ f) (-S₂.heldMap cD hD v)))
    (hsource : side = true → IsSourceForced (κ X) (κ Y) f)
    (htarget : side = false → IsTargetForced (κ X) (κ Y) f)
    (hne : colourPairing (colouringCycles hκ X) (colouringCycles hκ Y) f ≠ 0) :
    IsHeldValue hκ side S₂ cD hD θ w v
      (ψ ≫ normalised (colouringCycles hκ X) (colouringCycles hκ Y) f) := by
  obtain ⟨heq, hval⟩ := h.eq_comp f fun C l hl hw hl' => by
    cases side
    exacts [h.forced rfl C l hl hw, hsource rfl C (B Y) l hl (hκ Y) hl']
  have hc := fun {C : (ofLinkDiagram Y.diagram).Layer 0} {l} (hl : IsCanonicalColour
      Y.diagram C.1 l) =>
    inverse_smul_gaussianClass_congr (w := w) hl hf
  refine ⟨fun C z hz => ?_, (hc (hκ Y)).2.1 (hval hne), fun hs C l hl hw => ?_, ?_⟩
  · obtain ⟨C₀, z₀, hz₀, hw₀, hne₀⟩ :=
      exists_of_weightedValue_ne_zero ((hc (hκ Y)).2.1 (hval hne))
    exact fun s => ((h.agrees C z hz s).trans (h.agrees C₀ z₀ hw₀ s).symm).trans
      (S₂.agreesOutside_of_heldMap_ne_zero cD hD hz₀.toIsColoured (hκ Y).toIsColoured hne₀ s)
  · obtain ⟨C', l', hl', hw', hne'⟩ :=
      exists_of_weightedValue_comp_ne_zero f hl ((hc hl).2.2 hw)
    obtain rfl := h.forced hs C' l' hl' hw'
    exact htarget hs C' C l hl' hl hne'
  · rw [heq, ← Linear.comp_smul, (hc (hκ Y)).1, Linear.comp_smul]

/-- **Through a map outside the disc**: the middle is forced, the weights are carried by a map of
the diagrams with the fixed code and restricted to those agreeing outside the disc with the new
colouring. -/
theorem IsHeldValue.comp_outer (h : IsHeldValue hκ side S cD hD θ w u ψ) {P₂ : OuterPicture n}
    (S₂ : P₂.Section c r ρ Y) {D₂ : LinkDiagram}
    {cD₂ : Cut P₂.code (P₂.pieces W) (ofLinkDiagram D₂)} {hD₂ : (ofLinkDiagram D₂).IsPlanar}
    {μ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D₂).bracket ℤ hD₂}
    {v : W.bracket ℤ hW ⟶ S₂.filling.code.bracket ℤ S₂.filling.isPlanar}
    {g : drawnBracket X ⟶ drawnBracket Y}
    (hg : Nonempty (Homotopy (S.heldMap cD hD u ≫ g) (μ ≫ S₂.heldMap cD₂ hD₂ v)) ∨
      Nonempty (Homotopy (S.heldMap cD hD u ≫ g) (-(μ ≫ S₂.heldMap cD₂ hD₂ v))))
    (hne : colourPairing (colouringCycles hκ X) (colouringCycles hκ Y) g ≠ 0)
    (p : (ofLinkDiagram D₂).Layer 0 → PointColouring D₂ → Prop)
    (hp : ∀ C z, p C z ↔ S₂.AgreesOutside cD₂ hW z (κ Y))
    (hmid : ∀ (C : (ofLinkDiagram X.diagram).Layer 0) (l : PointColouring X.diagram),
      IsCanonicalColour X.diagram C.1 l → weightedValue w C l (S.heldMap cD hD u) ≠ 0 →
        colourEntry l (κ Y) (chainEntry ℤ X.drawing.isPlanar_ofLinkDiagram
          Y.drawing.isPlanar_ofLinkDiagram g 0 C (B Y)) ≠ 0 → l = κ X)
    (hout : ∀ (C₀ : (ofLinkDiagram D₂).Layer 0) (C : (ofLinkDiagram Y.diagram).Layer 0) z
      (l : PointColouring Y.diagram), IsCanonicalColour D₂ C₀.1 z →
        IsCanonicalColour Y.diagram C.1 l → S₂.AgreesOutside cD₂ hW z (κ Y) →
          S₂.AgreesOutside cD₂ hW z l →
            colourEntry (κ X) l (chainEntry ℤ X.drawing.isPlanar_ofLinkDiagram
              Y.drawing.isPlanar_ofLinkDiagram g 0 (B X) C) ≠ 0 → l = κ Y) :
    IsHeldValue hκ side S₂ cD₂ hD₂ (θ ≫ gaussianClass μ)
      (restrictWeight p fun C z => weightedValue w C z μ) v
      (ψ ≫ normalised (colouringCycles hκ X) (colouringCycles hκ Y) g) := by
  set w₂ := restrictWeight p fun C z => weightedValue w C z μ
  obtain ⟨heq, hval⟩ := h.eq_comp g hmid
  have hc := fun {C : (ofLinkDiagram Y.diagram).Layer 0} {l} (hl : IsCanonicalColour
      Y.diagram C.1 l) =>
    inverse_smul_gaussianClass_congr (w := w) hl hg
  -- at colourings agreeing outside the disc the restriction changes no value
  have hres : ∀ {C : (ofLinkDiagram Y.diagram).Layer 0} {l : PointColouring Y.diagram},
      IsCanonicalColour Y.diagram C.1 l →
      (∀ (C' : (ofLinkDiagram D₂).Layer 0) z, IsCanonicalColour D₂ C'.1 z →
        S₂.AgreesOutside cD₂ hW z l → S₂.AgreesOutside cD₂ hW z (κ Y)) →
      weightedValue w₂ C l (S₂.heldMap cD₂ hD₂ v) =
        weightedValue w C l (μ ≫ S₂.heldMap cD₂ hD₂ v) := fun {C l} hl hag =>
    weightedValue_restrict _ hl fun C' z hz hne => (hp C' z).2 (hag C' z hz
      (S₂.agreesOutside_of_heldMap_ne_zero cD₂ hD₂ hz.toIsColoured hl.toIsColoured hne))
  have hY := hres (hκ Y) fun _ _ _ hz => hz
  refine ⟨fun C z hz => (hp C z).1 (of_restrictWeight_ne_zero hz),
    hY.symm ▸ (hc (hκ Y)).2.1 (hval hne), fun hs C l hl hw => ?_, ?_⟩
  · obtain ⟨C₀, z₀, hz₀, hw₀, hne₀⟩ := exists_of_weightedValue_ne_zero hw
    have hzY := (hp C₀ z₀).1 (of_restrictWeight_ne_zero hw₀)
    have hzl := S₂.agreesOutside_of_heldMap_ne_zero cD₂ hD₂ hz₀.toIsColoured hl.toIsColoured hne₀
    rw [hres hl fun C' z _ hz s => (hz s).trans ((hzl s).symm.trans (hzY s))] at hw
    obtain ⟨C', l', hl', hw', hne'⟩ :=
      exists_of_weightedValue_comp_ne_zero g hl ((hc hl).2.2 hw)
    obtain rfl := h.forced hs C' l' hl' hw'
    obtain rfl : C' = B X := Subtype.ext ((hκ X).eq_of_isColoured hl'.toIsColoured)
    exact hout C₀ C z₀ l hz₀ hl hzY hzl hne'
  · rw [heq, hY, ← Linear.comp_smul, (hc (hκ Y)).1, Linear.comp_smul, gaussianClass_comp,
      Category.assoc]

end Canon.LinkCobordism

end
