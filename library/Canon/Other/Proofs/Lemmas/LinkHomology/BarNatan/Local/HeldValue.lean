import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.FillingUnique
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.HeldMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Lawful
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.RenumberingMap

/-!
# Values shared outside a disc

Two maps into the complexes of two drawn diagrams are shared outside a disc when one map into the
complex held by a common outer picture, followed by the maps held from two maps over the disc,
gives both. The two maps over the disc are required to stand in a given relation at a given time
and numbering of the rim. At a drawn diagram common to the two sides, where this relation fixes
them up to a renumbering, homotopy and sign, shared maps are equal.

## Main definitions

* `OuterPicture.IsSharedAlong`: maps shared along two sections;
* `OuterPicture.IsSharedValue`: shared along some sections with only crossings outside.

## Main results

* `OuterPicture.Section.exists_held_renumbering`: sections of one drawing differ by a renumbering;
* `OuterPicture.isSharedAlong_id`, `OuterPicture.IsSharedAlong.eq`.
-/

noncomputable section

namespace Canon.OuterPicture

open CategoryTheory BarNatan

variable {n : ℕ} {W : VirtualTangleDiagram n} {hW : W.IsPlanar}

section Along

variable {P : OuterPicture n} {c : ℝ × ℝ} {r ρ : ℝ} {X X' : DrawnDiagram} {A : KobUpToSign ℤ}

/-- Two sections of one drawing along an outer picture with crossings for holes differ by a
renumbering map over the disc. -/
theorem Section.exists_held_renumbering (S S' : P.Section c r ρ X)
    (hplace : ∀ i, ∃ Q, P.place i = .crossing Q) :
    ∃ σ : S.filling.code.bracket ℤ S.filling.isPlanar ⟶
        S'.filling.code.bracket ℤ S'.filling.isPlanar,
      VirtualTangleDiagram.IsRenumberingMap σ ∧ ∀ u, S.held hW u = S'.held hW (u ≫ σ) := by
  choose σ τ hpoint hends hinner hsign hσ using fun i =>
    (S.fits.parts S.filling i).isFilling.exists_renumbering (S'.fits.parts S'.filling i).isFilling
  have hsame : ∀ i, i ≠ 0 → S.tangle i = S'.tangle i :=
    Fin.cases (fun h => (h rfl).elim) fun _ _ => rfl
  have hone : ∀ i, i ≠ 0 → S.tangle i = S'.tangle i ∧ (S.tangle i).numCrossings = 1 ∧
      (S.tangle i).numFreeCircles = 0 := Fin.cases (fun h => (h rfl).elim) fun i hi => by
    refine ⟨hsame _ hi, ?_⟩
    obtain ⟨Q, hQ⟩ := hplace i
    rcases (S.fits.isFilling i).refines with ⟨_, _, hH, -⟩ | ⟨hk, h0⟩
    · simp [hQ] at hH
    · exact ⟨hk.eq_one, h0⟩
  let M : X.diagram.Relabelling X.diagram :=
    ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun x => by simp⟩
  obtain ⟨χ, hχ⟩ := LinkHomology.exists_isFormalStepMap_relabel ℤ
    X.drawing.isPlanar_ofLinkDiagram X.drawing.isPlanar_ofLinkDiagram M
  obtain ⟨f, hf, hmap⟩ := X.drawing.exists_renumberingMap X.drawing S.cut.cut S'.cut.cut
    (hT := S.isPlanar_tangle) (hT' := S'.isPlanar_tangle) (i₀ := 0) (ψ := Homeomorph.refl _)
    (σ := σ) (τ := τ) (M := M) (hole := P.lists) (circle := P.circle)
    (ends := fun i => (S.fits.parts S.filling i).ends)
    (ends' := fun i => (S'.fits.parts S'.filling i).ends)
    (inner := fun i => (S.fits.parts S.filling i).circle)
    (inner' := fun i => (S'.fits.parts S'.filling i).circle)
    (fun i => ⟨i, by simp⟩) (fun x => by simp) hσ hsign (fun i x j => by simp [hends])
    (fun i q => by simp [hinner]) (fun z => S.circle_cut ▸ S.cut.circle_cut z)
    (fun z => by simpa using S'.circle_cut ▸ S'.cut.circle_cut z) (fun f => by simp [M])
    (fun i x => X.drawing.crossingPoint_injective ((S.cut.crossingPoint_cut i x).trans
      ((hpoint i x).symm.trans (S'.cut.crossingPoint_cut i _).symm)))
    hone hχ
  refine ⟨f, hf, fun u => ((Category.comp_id _).symm.trans ?_)⟩
  rw [LinkHomology.eq_id_of_isFormalStepMap_relabel M rfl rfl hχ] at hmap
  refine (congrArg (_ ≫ ·) (((toKobUpToSign ℤ).map_id _).symm.trans hmap)).trans
    ((S.held_comp_map (Y := X) (T := S'.tangle) (hT := S'.isPlanar_tangle) u S'.cut.cut hsame
      f).trans ?_)
  rw [S.entries_zero]
  rfl

variable (R : ℝ → (Fin n → PictureEnd) →
  ∀ (U U' : VirtualTangleDiagram n) (hU : U.IsPlanar) (hU' : U'.IsPlanar),
  (W.bracket ℤ hW ⟶ U.bracket ℤ hU) → (W.bracket ℤ hW ⟶ U'.bracket ℤ hU') → Prop)

/-- One map into the held complex gives both maps, by maps over the disc in the relation `R` at
the time `t` and the numbered rim. -/
def IsSharedAlong (t : ℝ) (S : P.Section c r ρ X) (S' : P.Section c r ρ X')
    (φ : A ⟶ X.undottedBracket ℤ) (φ' : A ⟶ X'.undottedBracket ℤ) : Prop :=
  ∃ (θ : A ⟶ P.heldObj hW)
    (u : W.bracket ℤ hW ⟶ S.filling.code.bracket ℤ S.filling.isPlanar)
    (u' : W.bracket ℤ hW ⟶ S'.filling.code.bracket ℤ S'.filling.isPlanar),
    R t P.rim _ _ S.filling.isPlanar S'.filling.isPlanar u u' ∧
      φ = θ ≫ S.held hW u ∧ φ' = θ ≫ S'.held hW u'

variable (c r ρ) in
/-- The maps are shared along sections of some outer picture whose other holes are crossings. -/
def IsSharedValue (t : ℝ) (φ : A ⟶ X.undottedBracket ℤ) (φ' : A ⟶ X'.undottedBracket ℤ) : Prop :=
  ∃ (P : OuterPicture n) (S : P.Section c r ρ X) (S' : P.Section c r ρ X'),
    (∀ i, ∃ Q, P.place i = .crossing Q) ∧ IsSharedAlong R t S S' φ φ'

variable {R} {t : ℝ}

/-- At one drawing shared maps are equal, where the relation fixes the maps over the disc up to
a renumbering, homotopy and sign. -/
theorem IsSharedAlong.eq {S S' : P.Section c r ρ X} {φ φ' : A ⟶ X.undottedBracket ℤ}
    (h : IsSharedAlong R t S S' φ φ') (hplace : ∀ i, ∃ Q, P.place i = .crossing Q)
    (hfix : ∀ u u' σ, VirtualTangleDiagram.IsRenumberingMap σ →
      R t P.rim _ _ S.filling.isPlanar S'.filling.isPlanar u u' →
        Nonempty (Homotopy (u ≫ σ) u') ∨ Nonempty (Homotopy (u ≫ σ) (-u'))) : φ = φ' := by
  obtain ⟨θ, u, u', hu, rfl, rfl⟩ := h
  obtain ⟨σ, hσ, hheld⟩ := S.exists_held_renumbering (hW := hW) S' hplace
  rw [hheld u, S'.held_congr (hfix u u' σ hσ hu)]

end Along

/-- The identity of a drawn diagram is shared with itself, by the identity of its own filling. -/
theorem isSharedAlong_id {P : OuterPicture n} {c : ℝ × ℝ} {r ρ : ℝ} {X : DrawnDiagram}
    (S : P.Section c r ρ X) {t : ℝ}
    {R : ℝ → (Fin n → PictureEnd) →
      ∀ (U U' : VirtualTangleDiagram n) (hU : U.IsPlanar) (hU' : U'.IsPlanar),
      (S.filling.code.bracket ℤ S.filling.isPlanar ⟶ U.bracket ℤ hU) →
        (S.filling.code.bracket ℤ S.filling.isPlanar ⟶ U'.bracket ℤ hU') → Prop}
    (hR : R t P.rim _ _ S.filling.isPlanar S.filling.isPlanar (𝟙 _) (𝟙 _)) :
    IsSharedAlong R t S S (𝟙 (X.undottedBracket ℤ)) (𝟙 (X.undottedBracket ℤ)) := by
  have := S.isIso_held (hW := S.filling.isPlanar) (𝟙 _)
  exact ⟨inv (S.held _ (𝟙 _)), 𝟙 _, 𝟙 _, hR, (IsIso.inv_hom_id _).symm,
    (IsIso.inv_hom_id _).symm⟩

end Canon.OuterPicture

end
