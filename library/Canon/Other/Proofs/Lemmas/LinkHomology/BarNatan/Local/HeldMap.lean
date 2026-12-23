import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.OuterPicture
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.FormalHom
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SlotMaps

/-!
# The map held by an outer picture

A complex put in the first hole of an outer picture, the brackets of its fillings in the others,
gives a complex that refers to no link. A map from that complex into the bracket of the piece over
the first disc gives one into the complex of the diagram cut along the outer picture. So maps over
the disc of two links that share the outer picture are compared in one place.

## Main definitions

* `OuterPicture.heldObj`, `OuterPicture.Section.held`.

## Main results

* `OuterPicture.Section.held_comp_map`, `OuterPicture.Section.held_congr`,
  `OuterPicture.Section.isIso_held`.
-/

noncomputable section

namespace Canon

open CategoryTheory BarNatan

/-- Maps at one hole compose in the hole. -/
theorem BarNatan.Cut.formalHom_slotFamily_comp_map {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0}
    {T₀ T T' : ∀ i, VirtualTangleDiagram (k i)} {D D' : VirtualTangleDiagram 0}
    {hT₀ : ∀ i, (T₀ i).IsPlanar} {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar}
    (c : Cut A T D) (c' : Cut A T' D') (hD : D.IsPlanar) (hD' : D'.IsPlanar) {i₀ : Fin d}
    (h : ∀ i, i ≠ i₀ → T₀ i = T i) (h' : ∀ i, i ≠ i₀ → T i = T' i)
    (u : (T₀ i₀).bracket ℤ (hT₀ i₀) ⟶ (T i₀).bracket ℤ (hT i₀))
    (f : (T i₀).bracket ℤ (hT i₀) ⟶ (T' i₀).bracket ℤ (hT' i₀)) :
    c.formalHom (K := fun i => kobBracket ℤ (T₀ i) (hT₀ i)) hD (slotFamily i₀ u) ≫
        (toKobUpToSign ℤ).map (c.map c' hD hD' (slotFamily i₀ f)) =
      c'.formalHom (K := fun i => kobBracket ℤ (T₀ i) (hT₀ i)) hD' (slotFamily i₀ (u ≫ f)) :=
  (c.formalHom_comp_map c' hD hD' _ _).trans
    (congrArg _ (funext fun i => slotFamily_comp h h' u f i))

end Canon

namespace Canon.OuterPicture

open CategoryTheory BarNatan

variable {n : ℕ} (P : OuterPicture n) {W : VirtualTangleDiagram n}

/-- The pieces outside with a complex in the first hole. -/
def heldObj (hW : W.IsPlanar) : KobUpToSign ℤ :=
  (toKobUpToSign ℤ).obj
    (P.code.kobOp fun i => kobBracket ℤ (P.pieces W i) (P.isPlanar_pieces hW i)).obj

variable {P} {c : ℝ × ℝ} {r ρ : ℝ} {X : DrawnDiagram}

namespace Section

variable (S : P.Section c r ρ X)

/-- The pieces of the cut diagram. -/
abbrev tangle (i : Fin (P.numHoles + 1)) :
    VirtualTangleDiagram (Fin.cons (α := fun _ => ℕ) n P.size i) :=
  (S.fits.parts S.filling i).code

theorem isPlanar_tangle (i : Fin (P.numHoles + 1)) : (S.tangle i).IsPlanar :=
  (S.fits.parts S.filling i).isPlanar

/-- Off the first hole the pieces are those of the outer picture. -/
theorem tangle_eq : ∀ i, i ≠ 0 → P.pieces W i = S.tangle i :=
  Fin.cases (fun h => (h rfl).elim) fun _ _ => rfl

variable (hW : W.IsPlanar)

/-- The maps at the holes given by one into the piece over the disc. -/
def entries (u : W.bracket ℤ hW ⟶ S.filling.code.bracket ℤ S.filling.isPlanar) :
    ∀ i, (P.pieces W i).bracket ℤ (P.isPlanar_pieces hW i) ⟶
      (S.tangle i).bracket ℤ (S.isPlanar_tangle i) :=
  slotFamily (hT := P.isPlanar_pieces hW) (hT' := S.isPlanar_tangle) 0 u

theorem entries_zero (u : W.bracket ℤ hW ⟶ S.filling.code.bracket ℤ S.filling.isPlanar) :
    S.entries hW u 0 = u :=
  slotFamily_self (hT := P.isPlanar_pieces hW) (hT' := S.isPlanar_tangle) 0 u

theorem entries_of_ne {i : Fin (P.numHoles + 1)} (hi : i ≠ 0)
    (u : W.bracket ℤ hW ⟶ S.filling.code.bracket ℤ S.filling.isPlanar) :
    S.entries hW u i = sameMap (P.pieces W) S.tangle _ S.isPlanar_tangle i :=
  slotFamily_of_ne (hT := P.isPlanar_pieces hW) (hT' := S.isPlanar_tangle) hi u

/-- Off the first hole they are identities. -/
theorem entries_succ (u : W.bracket ℤ hW ⟶ S.filling.code.bracket ℤ S.filling.isPlanar)
    (i : Fin P.numHoles) : S.entries hW u i.succ = 𝟙 ((P.tangle i).bracket ℤ (P.isPlanar i)) := by
  rw [S.entries_of_ne hW (Fin.succ_ne_zero i), sameMap,
      dif_pos (S.tangle_eq _ (Fin.succ_ne_zero i))]
  rfl

/-- The map into the diagram from one into the piece over the disc. -/
def held (u : W.bracket ℤ hW ⟶ S.filling.code.bracket ℤ S.filling.isPlanar) :
    P.heldObj hW ⟶ X.undottedBracket ℤ :=
  S.cut.cut.formalHom (hT := S.isPlanar_tangle) X.drawing.isPlanar_ofLinkDiagram
    (K := fun i => kobBracket ℤ (P.pieces W i) (P.isPlanar_pieces hW i)) (S.entries hW u)

variable {hW}

/-- It depends on the map over the disc up to homotopy and sign. -/
theorem held_congr {u v : W.bracket ℤ hW ⟶ S.filling.code.bracket ℤ S.filling.isPlanar}
    (h : Nonempty (Homotopy u v) ∨ Nonempty (Homotopy u (-v))) : S.held hW u = S.held hW v := by
  refine S.cut.cut.formalHom_congr _ fun i => ?_
  rcases eq_or_ne i 0 with rfl | hi
  · rw [S.entries_zero, S.entries_zero]
    exact h
  · rw [S.entries_of_ne hW hi, S.entries_of_ne hW hi]
    exact .inl ⟨Homotopy.refl _⟩

/-- An isomorphism over the disc gives one. -/
theorem isIso_held (u : W.bracket ℤ hW ⟶ S.filling.code.bracket ℤ S.filling.isPlanar) [IsIso u] :
    IsIso (S.held hW u) := by
  have : ∀ i, IsIso (S.entries hW u i) := fun i => by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [S.entries_zero]
      exact ‹IsIso u›
    · rw [S.entries_of_ne hW hi, sameMap, dif_pos (S.tangle_eq i hi)]
      infer_instance
  have := fun i => (kobBracket ℤ (P.pieces W i) (P.isPlanar_pieces hW i)).property
  have := fun i => (kobBracket ℤ (S.tangle i) (S.isPlanar_tangle i)).property
  let e := Functor.tensorMapIso (F := P.code.cobFunctor ℤ) fun i =>
    asIso (S.entries hW u i)
  show IsIso ((toKobUpToSign ℤ).map (e.hom ≫ _))
  infer_instance

end Section

/-- A map over the disc goes along: the map of the diagrams it gives, with the identities at the
other holes, carries one held map to the other. -/
theorem Section.held_comp_map {hW : W.IsPlanar} (S : P.Section c r ρ X)
    (u : W.bracket ℤ hW ⟶ S.filling.code.bracket ℤ S.filling.isPlanar) {Y : DrawnDiagram}
    {T : ∀ i, VirtualTangleDiagram (Fin.cons (α := fun _ => ℕ) n P.size i)}
    {hT : ∀ i, (T i).IsPlanar}
    (c' : Cut P.code T (VirtualTangleDiagram.ofLinkDiagram Y.diagram))
    (hsame : ∀ i, i ≠ 0 → S.tangle i = T i)
    (f : (S.tangle 0).bracket ℤ (S.isPlanar_tangle 0) ⟶ (T 0).bracket ℤ (hT 0)) :
    S.held hW u ≫ (toKobUpToSign ℤ).map (S.cut.cut.map c' X.drawing.isPlanar_ofLinkDiagram
        Y.drawing.isPlanar_ofLinkDiagram
        (slotFamily (hT := S.isPlanar_tangle) (hT' := hT) 0 f)) =
      c'.formalHom (hT := hT) Y.drawing.isPlanar_ofLinkDiagram
        (K := fun i => kobBracket ℤ (P.pieces W i) (P.isPlanar_pieces hW i))
        (slotFamily (hT := P.isPlanar_pieces hW) (hT' := hT) 0 (S.entries hW u 0 ≫ f)) :=
  Cut.formalHom_slotFamily_comp_map (hT₀ := P.isPlanar_pieces hW) (hT := S.isPlanar_tangle)
    (hT' := hT) S.cut.cut c' X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram
    S.tangle_eq hsame (S.entries hW u 0) f

end Canon.OuterPicture

end
