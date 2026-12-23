/-
Isotopy classes of framed tangles of the plane.
-/
import Canon.Lemmas.Autonomous.WordDual
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Units
import Canon.Lemmas.PlaneTangle.BesidePictures
import Canon.Lemmas.PlaneTangle.CupPictures
import Canon.Lemmas.PlaneTangle.Isotopic
import Canon.Lemmas.PlaneTangle.MirrorPictures
import Canon.Lemmas.PlaneTangle.UprightPictures
import Canon.Lemmas.PlaneTangle.Zigzag

/-!
# Isotopy classes of plane tangles

Framed tangles of the plane are isotopic exactly when they draw words of cups and caps with the same
class.  So every framed tangle of the plane stands for a morphism of the category of words.

## Main definitions

* `PlaneTangle.toHom M`: the morphism that the framed tangle `M` stands for.

## Main results

* `PlaneTangle.toHom_eq_iff`: isotopic tangles stand for the same morphism, and others do not.
-/

open CategoryTheory MonoidalCategory Set FurtherTheorems FurtherTheorems.FramedCurves
  Autonomous.WordCat

noncomputable section

namespace PlaneTangle

variable {a b c d : List Bool} {ω ω' χ χ' : List (Slab strandSig)}

/-! ### Words of isotopic tangles -/

/-- The words `ω` and `χ` are drawn by isotopic framed tangles from `a` to `b`. -/
def Deforms (a : List Bool) (ω χ : List (Slab strandSig)) (b : List Bool) : Prop :=
  ∃ M N : FramedCurves 0 a b, M.IsIsotopic N ∧ Draws M ω ∧ Draws N χ

/-- All tangles that draw the two words are isotopic. -/
theorem Deforms.isIsotopic {M N : FramedCurves 0 a b} (h : Deforms a ω χ b) (hM : Draws M ω)
    (hN : Draws N χ) : M.IsIsotopic N := by
  obtain ⟨M', N', h, hM', hN'⟩ := h
  exact (hM.isIsotopic hM').trans (h.trans (hN'.isIsotopic hN))

theorem Deforms.refl (h : IsPath a ω b) : Deforms a ω ω b := by
  obtain ⟨-, M, -, -, hM, -⟩ := exists_isStack_draws (χ := []) (c := b) h rfl
  exact ⟨M, M, isIsotopic_refl M, hM, hM⟩

theorem Deforms.symm (h : Deforms a ω χ b) : Deforms a χ ω b := by
  obtain ⟨M, N, h, hM, hN⟩ := h
  exact ⟨N, M, h.symm, hN, hM⟩

theorem Deforms.trans (h : Deforms a ω χ b) (h' : Deforms a χ χ' b) : Deforms a ω χ' b := by
  obtain ⟨M, N, h, hM, hN⟩ := h
  obtain ⟨M', N', h', hM', hN'⟩ := h'
  exact ⟨M, N', h.trans ((hN.isIsotopic hM').trans h'), hM, hN'⟩

theorem Deforms.append (h : Deforms a ω ω' b) (h' : Deforms b χ χ' c) :
    Deforms a (ω ++ χ) (ω' ++ χ') c := by
  obtain ⟨_, _, _, h₁, h₂⟩ := id h
  obtain ⟨_, _, _, h₁', h₂'⟩ := id h'
  obtain ⟨L, M, N, hL, hM, hN, hω⟩ := exists_isStack_draws h₁.isPath h₁'.isPath
  obtain ⟨L', M', N', hL', hM', hN', hω'⟩ := exists_isStack_draws h₂.isPath h₂'.isPath
  exact ⟨L, L', hL.isIsotopic hL' (h.isIsotopic hM hM') (h'.isIsotopic hN hN'), hω, hω'⟩

theorem Deforms.beside (h : Deforms a ω ω' b) (h' : Deforms c χ χ' d) :
    Deforms (a ++ c) (ω.map (Slab.addRight c) ++ χ.map (Slab.addLeft b))
      (ω'.map (Slab.addRight c) ++ χ'.map (Slab.addLeft b)) (b ++ d) := by
  obtain ⟨_, _, _, h₁, h₂⟩ := id h
  obtain ⟨_, _, _, h₁', h₂'⟩ := id h'
  obtain ⟨L, M, N, hL, hM, hN, hω⟩ := exists_isBeside_draws h₁.isPath h₁'.isPath
  obtain ⟨L', M', N', hL', hM', hN', hω'⟩ := exists_isBeside_draws h₂.isPath h₂'.isPath
  exact ⟨L, L', hL.isIsotopic hL' (h.isIsotopic hM hM') (h'.isIsotopic hN hN'), hω, hω'⟩

theorem Deforms.addLeft (h : Deforms a ω χ b) (l : List Bool) :
    Deforms (l ++ a) (ω.map (Slab.addLeft l)) (χ.map (Slab.addLeft l)) (l ++ b) :=
  (Deforms.refl (ω := []) rfl).beside h

theorem Deforms.addRight (h : Deforms a ω χ b) (r : List Bool) :
    Deforms (a ++ r) (ω.map (Slab.addRight r)) (χ.map (Slab.addRight r)) (b ++ r) := by
  simpa using h.beside (Deforms.refl (a := r) (ω := []) rfl)

theorem Deforms.mirror (h : Deforms a ω χ b) : Deforms b (mirror ω) (mirror χ) a := by
  obtain ⟨M, N, h, hM, hN⟩ := h
  obtain ⟨M', hM'⟩ := exists_isMirror M
  obtain ⟨N', hN'⟩ := exists_isMirror N
  exact ⟨M', N', hM'.isIsotopic hN' h, hM.mirror hM', hN.mirror hN'⟩

/-- Words side by side exchange their heights. -/
theorem deforms_interchange (h : IsPath a ω b) (h' : IsPath c χ d) :
    Deforms (a ++ c) (ω.map (Slab.addRight c) ++ χ.map (Slab.addLeft b))
      (χ.map (Slab.addLeft a) ++ ω.map (Slab.addRight d)) (b ++ d) := by
  obtain ⟨L, M, N, hL, hM, hN, hω⟩ := exists_isBeside_draws h h'
  obtain ⟨L', M', N', hL', hM', hN', hω'⟩ := exists_isBeside_draws' h h'
  exact ⟨L, L', hL.isIsotopic hL' (hM.isIsotopic hM') (hN.isIsotopic hN'), hω, hω'⟩

/-- The basic relations between words are isotopies. -/
theorem deforms_of_basic (h : Basic ω χ) (hω : IsPath a ω b) : Deforms a ω χ b := by
  cases h with
  | interchange l m r g g' =>
    obtain ⟨rfl, -, rfl⟩ := hω
    have h : IsPath (l ++ (g.dom ++ m)) [⟨l, g, m⟩] (l ++ (g.cod ++ m)) := ⟨rfl, rfl⟩
    have h' : IsPath (g'.dom ++ r) [⟨[], g', r⟩] (g'.cod ++ r) := ⟨rfl, rfl⟩
    simpa [Slab.addLeft, Slab.addRight, Slab.src, Slab.tgt] using deforms_interchange h h'
  | zig l r x =>
    obtain ⟨rfl, -, rfl⟩ := hω
    have h : Deforms [x] [] _ [x] := exists_isIsotopic_zig x
    simpa [Slab.addLeft, Slab.addRight, Slab.src, Slab.tgt, Gen.dom, Gen.cod] using
      (h.symm.addLeft l).addRight r
  | zag l r x =>
    obtain ⟨rfl, -, rfl⟩ := hω
    have h : Deforms [!x] [] _ [!x] := exists_isIsotopic_zig (!x)
    simpa [PlaneTangle.mirror, mirrorGen, Slab.addLeft, Slab.addRight, Slab.src, Slab.tgt,
      Gen.dom, Gen.cod] using (h.symm.mirror.addLeft l).addRight r

theorem deforms_of_step (h : Step ω χ) (hω : IsPath a ω b) : Deforms a ω χ b := by
  obtain ⟨p, q, h⟩ := h
  obtain ⟨a', hp, hω⟩ := isPath_append_iff.1 hω
  obtain ⟨b', hu, hq⟩ := isPath_append_iff.1 hω
  exact (Deforms.refl hp).append ((deforms_of_basic h hu).append (Deforms.refl hq))

/-- **Tangles that draw words with the same class are isotopic.** -/
theorem Same.deforms (h : Same a ω χ b) : Deforms a ω χ b := by
  obtain ⟨h₁, h₂, h⟩ := h
  have key : ∀ {w w' : Word (Obj.mk a : Obj strandSig) (Obj.mk b)}, Relation.EqvGen Word.Rel w w' →
      Deforms a w.slabs w'.slabs b := fun h => by
    induction h with
    | rel w w' h => exact deforms_of_step h w.isPath
    | refl w => exact .refl w.isPath
    | symm w w' _ ih => exact ih.symm
    | trans w w' w'' _ _ ih ih' => exact ih.trans ih'
  exact key (Quot.eqvGen_exact h)

/-- A morphism is determined by what it does to the coevaluation of its source. -/
theorem eq_of_coevaluation_comp {X Y : Obj strandSig} {f g : X ⟶ Y}
    (h : η_ (ᘁX) X ≫ (ᘁX) ◁ f = η_ (ᘁX) X ≫ (ᘁX) ◁ g) : f = g := by
  have key : ∀ f : X ⟶ Y, tensorLeftHomEquiv (𝟙_ _) (ᘁX) X Y ((ρ_ X).hom ≫ f) =
      η_ (ᘁX) X ≫ (ᘁX) ◁ f := fun f => by
    simp [tensorLeftHomEquiv, ← unitors_equal]
  exact (cancel_epi (ρ_ X).hom).1 ((tensorLeftHomEquiv _ _ _ _).injective
    ((key f).trans (h.trans (key g).symm)))

/-- **Isotopic tangles draw words with the same class.** -/
theorem Deforms.same (h : Deforms a ω χ b) : Same a ω χ b := by
  obtain ⟨_, _, _, hω, hχ⟩ := id h
  obtain ⟨hη, e⟩ := exists_coevaluation_eq (Obj.mk a : Obj strandSig)
  obtain ⟨M, N, h', hM, hN⟩ := (Deforms.refl hη).append (h.addLeft (ᘁ(Obj.mk a) : Obj strandSig).as)
  obtain ⟨h₁, h₂, h₃⟩ := hM.same_of_isIsotopic hN h'
  refine ⟨hω.isPath, hχ.isPath, eq_of_coevaluation_comp ?_⟩
  rw [e]
  exact h₃

/-! ### The morphism of a framed tangle -/

variable {X Y Z W : Obj strandSig}

/-- The morphism that a framed tangle of the plane stands for. -/
def toHom (M : FramedCurves 0 X.as Y.as) : X ⟶ Y :=
  homMk ⟨(exists_draws M).choose_spec.choose, (exists_draws M).choose_spec.choose_spec.2.isPath⟩

theorem exists_toHom_eq (M : FramedCurves 0 X.as Y.as) :
    ∃ (M' : FramedCurves 0 X.as Y.as) (ω : _) (h : Draws M' ω), M.IsIsotopic M' ∧
      toHom M = homMk ⟨ω, h.isPath⟩ :=
  have h := (exists_draws M).choose_spec.choose_spec
  ⟨_, _, h.2, h.1, rfl⟩

/-- **Two framed tangles stand for the same morphism exactly when they are isotopic.** -/
theorem toHom_eq_iff {M N : FramedCurves 0 X.as Y.as} : toHom M = toHom N ↔ M.IsIsotopic N := by
  obtain ⟨M', ω, hω, hM, h₁⟩ := exists_toHom_eq M
  obtain ⟨N', χ, hχ, hN, h₂⟩ := exists_toHom_eq N
  rw [h₁, h₂]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' : Same X.as ω χ Y.as := ⟨hω.isPath, hχ.isPath, h⟩
    exact hM.trans ((h'.deforms.isIsotopic hω hχ).trans hN.symm)
  · exact (Deforms.same ⟨M', N', hM.symm.trans (h.trans hN), hω, hχ⟩).2.2

/-- A framed tangle stands for the class of every word that it draws. -/
theorem toHom_eq {M : FramedCurves 0 X.as Y.as} (h : Draws M ω) :
    toHom M = homMk ⟨ω, h.isPath⟩ := by
  obtain ⟨M', χ, hχ, hM, h₁⟩ := exists_toHom_eq M
  rw [h₁]
  exact (Deforms.same ⟨M', M, hM.symm, hχ, h⟩).2.2

/-- Composition stacks tangles. -/
theorem exists_isStack_toHom (f : X ⟶ Y) (g : Y ⟶ Z) : ∃ (L : FramedCurves 0 X.as Z.as)
    (M : FramedCurves 0 X.as Y.as) (N : FramedCurves 0 Y.as Z.as),
      toHom M = f ∧ toHom N = g ∧ toHom L = f ≫ g ∧ L.IsStack M N := by
  induction f using hom_induction with | _ w =>
  induction g using hom_induction with | _ w' =>
  obtain ⟨L, M, N, h, hM, hN, hL⟩ := exists_isStack_draws w.isPath w'.isPath
  exact ⟨L, M, N, toHom_eq hM, toHom_eq hN, toHom_eq hL, h⟩

/-- The tensor product places tangles side by side. -/
theorem exists_isBeside_toHom (f : X ⟶ Y) (g : Z ⟶ W) :
    ∃ (L : FramedCurves 0 (X ⊗ Z).as (Y ⊗ W).as) (M : FramedCurves 0 X.as Y.as)
      (N : FramedCurves 0 Z.as W.as),
        toHom M = f ∧ toHom N = g ∧ toHom L = f ⊗ₘ g ∧ L.IsBeside M N := by
  induction f using hom_induction with | _ w =>
  induction g using hom_induction with | _ w' =>
  obtain ⟨L, M, N, h, hM, hN, hL⟩ := exists_isBeside_draws w.isPath w'.isPath
  exact ⟨L, M, N, toHom_eq hM, toHom_eq hN, toHom_eq hL, h⟩

/-- Adjoints are mirror images. -/
theorem exists_isMirror_toHom (f : X ⟶ Y) :
    ∃ (M : FramedCurves 0 Y.as X.as) (N : FramedCurves 0 X.as Y.as),
      toHom N = f ∧ toHom M = f† ∧ M.IsMirror N := by
  induction f using hom_induction with | _ w =>
  obtain ⟨N, -, -, hN, -⟩ := Deforms.refl w.isPath
  obtain ⟨M, hM⟩ := exists_isMirror N
  exact ⟨M, N, toHom_eq hN, toHom_eq (hN.mirror hM), hM⟩

/-- Empty words are vertical tangles. -/
theorem exists_isUpright_toHom (h : X.as = Y.as) :
    ∃ M : FramedCurves 0 X.as Y.as, toHom M = (isoOfEq h).hom ∧ M.framing.IsUpright univ := by
  obtain rfl : X = Y := Obj.ext h
  obtain ⟨M, hM⟩ := exists_isUpright 0 X.as
  exact ⟨M, toHom_eq (draws_nil hM), hM⟩

/-- The coevaluation of a single strand is a cup. -/
theorem exists_isCup_toHom (hX : X.as.length = 1) :
    ∃ M : FramedCurves 0 (𝟙_ (Obj strandSig)).as ((ᘁX) ⊗ X).as,
      toHom M = η_ (ᘁX) X ∧ M.IsCup := by
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hX
  obtain rfl : X = Obj.mk [x] := Obj.ext hx
  obtain ⟨h, e⟩ := exists_coevaluation_eq (Obj.mk [x] : Obj strandSig)
  obtain ⟨M, -, -, hM, -⟩ := Deforms.refl h
  exact ⟨M, (toHom_eq hM).trans e.symm, hM.isCup⟩

end PlaneTangle
