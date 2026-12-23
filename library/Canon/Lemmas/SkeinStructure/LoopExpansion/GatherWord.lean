/-
Slab words with a strand that only moves sideways.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.GatherLine
import Canon.Lemmas.Kontsevich.Combinatorial.WordEq

/-!
# Slab words with a distinguished strand

A word of slabs keeps the strand of sign `o` after `a` and before `b` when every slab acts on one
side of it or crosses it with a neighbour.  The morphism of such a word is gathered after the
strand is brought to the left behind the others.

## Main definitions

* `SkeinStructure.LoopExpansion.IsLineWord o (a, b) W (a', b')`: the word keeps the strand.
* `SkeinStructure.LoopExpansion.windingWord o P R`: one winding round the block `P`.

## Main results

* `SkeinStructure.LoopExpansion.IsLineWord.exists_isPath_isGatheredLine`.
* `SkeinStructure.LoopExpansion.IsLineWord.exists_wordEq_windingWord`: a word that begins and ends
  with the strand alone is one winding between words that leave it alone.
-/

open CategoryTheory MonoidalCategory Autonomous.WordCat TangleB TangleB.RibbonCat

namespace SkeinStructure.LoopExpansion

/-- The strand `o`, after `a` and before `b`, is kept along the word: every slab acts to its left,
to its right, or is a crossing of it with a neighbour. -/
inductive IsLineWord (o : Bool) :
    List Bool × List Bool → List (Slab RibbonCat.sig) → List Bool × List Bool → Prop
  | nil (p : List Bool × List Bool) : IsLineWord o p [] p
  | left (l r b : List Bool) (g : Gen RibbonCat.sig) {W : List (Slab RibbonCat.sig)}
      {q : List Bool × List Bool} (h : IsLineWord o (l ++ (g.cod ++ r), b) W q) :
      IsLineWord o (l ++ (g.dom ++ r), b) (⟨l, g, r ++ o :: b⟩ :: W) q
  | right (a l r : List Bool) (g : Gen RibbonCat.sig) {W : List (Slab RibbonCat.sig)}
      {q : List Bool × List Bool} (h : IsLineWord o (a, l ++ (g.cod ++ r)) W q) :
      IsLineWord o (a, l ++ (g.dom ++ r)) (⟨a ++ o :: l, g, r⟩ :: W) q
  | moveRight (a b : List Bool) (p t : Bool) {W : List (Slab RibbonCat.sig)}
      {q : List Bool × List Bool} (h : IsLineWord o (a ++ [t], b) W q) :
      IsLineWord o (a, t :: b) (⟨a, Gen.box (S := RibbonCat.sig) (p, o, t), b⟩ :: W) q
  | moveLeft (a b : List Bool) (p t : Bool) {W : List (Slab RibbonCat.sig)}
      {q : List Bool × List Bool} (h : IsLineWord o (a, t :: b) W q) :
      IsLineWord o (a ++ [t], b) (⟨a, Gen.box (S := RibbonCat.sig) (p, t, o), b⟩ :: W) q

variable {o : Bool}

/-- The morphism of a crossing of two strands of either sign is a braiding or an inverse one. -/
theorem proj_map_box (p s t : Bool) :
    proj.map (genHom (Gen.box (S := RibbonCat.sig) (p, s, t))) = (β_ (pt t) (pt s)).inv ∨
      proj.map (genHom (Gen.box (S := RibbonCat.sig) (p, s, t))) = (β_ (pt s) (pt t)).hom := by
  cases p
  · exact Or.inl (by rw [braiding_pt_pt]; rfl)
  · exact Or.inr (by rw [braiding_pt_pt]; rfl)

/-- The morphism of a word with a strand kept is gathered. -/
theorem IsLineWord.exists_isPath_isGatheredLine {p q : List Bool × List Bool}
    {W : List (Slab RibbonCat.sig)} (hW : IsLineWord o p W q) :
    ∃ h : IsPath (p.1 ++ o :: p.2) W (q.1 ++ o :: q.2),
      IsGatheredLine (pt o) (A := ofList p.1) (B := ofList p.2) (A' := ofList q.1)
        (B' := ofList q.2) (ofWord W h) := by
  induction hW with
  | nil p =>
    exact ⟨rfl, isGatheredLine_id (o := pt o) (ofList p.1) (ofList p.2)⟩
  | left l r b g hW ih =>
    obtain ⟨hp, hg⟩ := ih
    have h1 : IsPath ((l ++ (g.dom ++ r)) ++ o :: b) [⟨l, g, r ++ o :: b⟩]
        ((l ++ (g.cod ++ r)) ++ o :: b) :=
      ⟨by simp [Slab.src], by simp [IsPath, Slab.tgt]⟩
    refine ⟨h1.append hp, ?_⟩
    have e : ofWord _ h1 =
        ofWord [⟨l, g, r⟩] (⟨rfl, rfl⟩ : IsPath (S := RibbonCat.sig) (l ++ (g.dom ++ r))
          [⟨l, g, r⟩] (l ++ (g.cod ++ r))) ▷
          ofList (o :: b) :=
      congrArg proj.map (homMk_congr rfl)
    exact ofWord_append h1 hp ▸ IsGatheredLine.comp
      (e ▸ isGatheredLine_left (o := pt o) _ (ofList b)) hg
  | right a l r g hW ih =>
    obtain ⟨hp, hg⟩ := ih
    have h1 : IsPath (a ++ o :: (l ++ (g.dom ++ r))) [⟨a ++ o :: l, g, r⟩]
        (a ++ o :: (l ++ (g.cod ++ r))) :=
      ⟨by simp [Slab.src], by simp [IsPath, Slab.tgt]⟩
    refine ⟨h1.append hp, ?_⟩
    have e : ofWord _ h1 = ofList a ◁ (pt o ◁
        ofWord [⟨l, g, r⟩] (⟨rfl, rfl⟩ : IsPath (S := RibbonCat.sig) (l ++ (g.dom ++ r))
          [⟨l, g, r⟩] (l ++ (g.cod ++ r)))) :=
      congrArg proj.map (homMk_congr rfl)
    exact ofWord_append h1 hp ▸ IsGatheredLine.comp
      (e ▸ isGatheredLine_right (o := pt o) (ofList a) _) hg
  | moveRight a b p t hW ih =>
    obtain ⟨hp, hg⟩ := ih
    have h1 : IsPath (a ++ o :: t :: b) [⟨a, Gen.box (S := RibbonCat.sig) (p, o, t), b⟩]
        ((a ++ [t]) ++ o :: b) :=
      ⟨by simp [Slab.src, Gen.dom], by simp [IsPath, Slab.tgt, Gen.cod]⟩
    refine ⟨h1.append hp, ?_⟩
    let X : pt o ⊗ pt t ⟶ pt t ⊗ pt o :=
      proj.map (genHom (Gen.box (S := RibbonCat.sig) (p, o, t)))
    have e : ofWord _ h1 = ofList a ◁ ((α_ (pt o) (pt t) (ofList b)).inv ≫ X ▷ ofList b ≫
        (α_ (pt t) (pt o) (ofList b)).hom) ≫
        (α_ (ofList a) (pt t) (pt o ⊗ ofList b)).inv :=
      congrArg proj.map (homMk_congr (by
        simp [Slab.addLeft, Slab.addRight, Word.comp, Word.whiskerLeft, Word.whiskerRight,
          Word.ofEq, Word.gen]
        exact ⟨rfl, rfl⟩))
    exact ofWord_append h1 hp ▸ IsGatheredLine.comp
      (e ▸ isGatheredLine_crossRight (o := pt o) (ofList a) (ofList b) (proj_map_box p o t)) hg
  | moveLeft a b p t hW ih =>
    obtain ⟨hp, hg⟩ := ih
    have h1 : IsPath ((a ++ [t]) ++ o :: b) [⟨a, Gen.box (S := RibbonCat.sig) (p, t, o), b⟩]
        (a ++ o :: t :: b) :=
      ⟨by simp [Slab.src, Gen.dom], by simp [IsPath, Slab.tgt, Gen.cod]⟩
    refine ⟨h1.append hp, ?_⟩
    let X : pt t ⊗ pt o ⟶ pt o ⊗ pt t :=
      proj.map (genHom (Gen.box (S := RibbonCat.sig) (p, t, o)))
    have e : ofWord _ h1 = (α_ (ofList a) (pt t) (pt o ⊗ ofList b)).hom ≫
        ofList a ◁ ((α_ (pt t) (pt o) (ofList b)).inv ≫ X ▷ ofList b ≫
          (α_ (pt o) (pt t) (ofList b)).hom) :=
      congrArg proj.map (homMk_congr (by
        simp [Slab.addLeft, Slab.addRight, Word.comp, Word.whiskerLeft, Word.whiskerRight,
          Word.ofEq, Word.gen]
        exact ⟨rfl, rfl⟩))
    exact ofWord_append h1 hp ▸ IsGatheredLine.comp
      (e ▸ isGatheredLine_crossLeft (o := pt o) (ofList a) (ofList b)
        (proj_map_box p t o).symm) hg

/-- Every morphism of the presented category is the morphism of a word. -/
theorem exists_ofWord_eq {v w : List Bool} (f : ofList v ⟶ ofList w) :
    ∃ (W : List (Slab RibbonCat.sig)) (h : IsPath v W w), f = ofWord W h := by
  induction f using MonoidalQuotient.hom_induction with | _ g =>
  induction g using Autonomous.WordCat.hom_induction with | _ x =>
  exact ⟨x.slabs, x.isPath, rfl⟩

/-- One winding of the strand `o` round the block `P`, beside the passive block `R`: the strand
passes the block in front from left to right and returns behind it. -/
def windingWord (o : Bool) (P R : List Bool) : List (Slab RibbonCat.sig) :=
  strandOver o [] P R ++ braidSlabs [] P [o] R

/-- The winding word leads from the word back to itself. -/
theorem isPath_windingWord (o : Bool) (P R : List Bool) :
    IsPath (S := RibbonCat.sig) (o :: (P ++ R)) (windingWord o P R) (o :: (P ++ R)) :=
  (isPath_cast (isPath_strandOver o [] P R) rfl rfl).append
    (isPath_cast (isPath_braidSlabs [] P [o] R) (by simp) (by simp))

/-- A morphism that is one winding between morphisms that leave the strand alone is the morphism
of such a word. -/
theorem exists_wordEq_of_eq_winding {W : List (Slab RibbonCat.sig)} {P R : List Bool}
    (hp : IsPath [o] W [o]) (h : ofList [] ⟶ ofList (P ++ R)) (g : ofList (P ++ R) ⟶ ofList [])
    (e : ofWord W hp = pt o ◁ h ≫
      addStrandsRight (pt o) (Pivotal.monodromy (pt o) (ofList P)) (ofList R) ≫ pt o ◁ g) :
    ∃ H G : List (Slab RibbonCat.sig), IsPath [] H (P ++ R) ∧ IsPath (P ++ R) G [] ∧
      Kontsevich.Plat.WordEq [o] [o] W
        (H.map (Slab.addLeft [o]) ++ (windingWord o P R ++ G.map (Slab.addLeft [o]))) := by
  obtain ⟨H, hH, rfl⟩ := exists_ofWord_eq h
  obtain ⟨G, hG, rfl⟩ := exists_ofWord_eq g
  refine ⟨H, G, hH, hG, hp,
    IsPath.append (S := RibbonCat.sig) (X := [o]) (Y := o :: (P ++ R)) (Z := [o])
      (IsPath.addLeft (S := RibbonCat.sig) (([o] : List Bool)) hH)
      (IsPath.append (S := RibbonCat.sig) (Y := o :: (P ++ R)) (Z := [o])
        (isPath_windingWord o P R) (IsPath.addLeft (S := RibbonCat.sig) ([o] : List Bool) hG)),
    ?_⟩
  have hring : addStrandsRight (pt o) (Pivotal.monodromy (pt o) (ofList P)) (ofList R) =
      ofWord (windingWord o P R) (isPath_windingWord o P R) := by
    simp only [addStrandsRight, Pivotal.monodromy, braiding_hom]
    refine congrArg proj.map (homMk_congr ?_)
    simp [windingWord, Word.comp, Word.whiskerRight, Word.ofEq, braidSlabs_map_addRight]
    rfl
  rw [hring] at e
  exact e

/-- The block of a winding between morphisms that leave the strand alone may be taken nonempty,
unless there is no other strand. -/
theorem exists_wordEq_of_eq_winding_ne_nil {W : List (Slab RibbonCat.sig)} {P R : List Bool}
    (hp : IsPath [o] W [o]) (h : ofList [] ⟶ ofList (P ++ R)) (g : ofList (P ++ R) ⟶ ofList [])
    (e : ofWord W hp = pt o ◁ h ≫
      addStrandsRight (pt o) (Pivotal.monodromy (pt o) (ofList P)) (ofList R) ≫ pt o ◁ g) :
    ∃ (P' R' : List Bool) (H G : List (Slab RibbonCat.sig)),
      IsPath [] H (P' ++ R') ∧ IsPath (P' ++ R') G [] ∧
        Kontsevich.Plat.WordEq [o] [o] W
          (H.map (Slab.addLeft [o]) ++ (windingWord o P' R' ++ G.map (Slab.addLeft [o]))) ∧
        (P' ≠ [] ∨ (H = [] ∧ G = [])) := by
  rcases eq_or_ne P [] with rfl | hP
  swap
  · obtain ⟨H, G, hH, hG, he⟩ := exists_wordEq_of_eq_winding hp h g e
    exact ⟨P, R, H, G, hH, hG, he, Or.inl hP⟩
  -- without a winding the first slab of the other strands is a minimum
  obtain ⟨K, hK, eK⟩ := exists_ofWord_eq (v := []) (w := []) (h ≫ g)
  have e0 : ofWord W hp = pt o ◁ ofWord K hK := by
    rw [← eK, MonoidalCategory.whiskerLeft_comp]
    refine e.trans (congrArg (pt o ◁ h ≫ ·) ?_)
    show addStrandsRight (pt o) (Pivotal.monodromy (pt o) (𝟙_ RibbonCat)) (ofList R) ≫ _ = _
    rw [show Pivotal.monodromy (pt o) (𝟙_ RibbonCat) = 𝟙 _ by simp [Pivotal.monodromy],
      addStrandsRight_id]
    exact Category.id_comp _
  rcases K with _ | ⟨⟨l, γ, r⟩, K⟩
  · exact ⟨[], [], [], [], rfl, rfl, ⟨hp, rfl, e0.trans (congrArg proj.map (homMk_congr rfl))⟩,
      Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨hsrc, hK'⟩ := id hK
  obtain ⟨rfl, hdom, rfl⟩ : l = [] ∧ γ.dom = [] ∧ r = [] := by
    simpa only [Slab.src, List.append_eq_nil_iff, and_assoc] using hsrc.symm
  cases γ with
  | box b => simp [Gen.dom, sig] at hdom
  | cap t => simp [Gen.dom, sig] at hdom
  | cup t =>
    have hc : IsPath (S := sig) [] [⟨[], .cup t, []⟩] ([t, !t] ++ []) := ⟨rfl, rfl⟩
    have hK'' : IsPath (S := sig) ([t, !t] ++ []) K [] := hK'
    have htriv := whiskerLeft_unit_comp_winding (o := pt o) (A := ofList [t, !t]) (ofWord _ hc)
    obtain ⟨H, G, hH, hG, he⟩ := exists_wordEq_of_eq_winding (o := o) hp (ofWord _ hc)
      (ofWord K hK'') (e0.trans (((congrArg (pt o ◁ ·) (ofWord_append hc hK'')).trans
        (MonoidalCategory.whiskerLeft_comp _ _ _)).trans
        ((congrArg (· ≫ pt o ◁ ofWord K hK'') htriv.symm).trans (Category.assoc _ _ _))))
    exact ⟨[t, !t], [], H, G, hH, hG, he, Or.inl (List.cons_ne_nil _ _)⟩

/-- A word that begins and ends with the strand alone is, as a morphism, one winding between
words that leave the strand alone; the block is empty only if these words are empty. -/
theorem IsLineWord.exists_wordEq_windingWord {W : List (Slab RibbonCat.sig)}
    (hW : IsLineWord o ([], []) W ([], [])) :
    ∃ (P R : List Bool) (H G : List (Slab RibbonCat.sig)),
      IsPath [] H (P ++ R) ∧ IsPath (P ++ R) G [] ∧
        Kontsevich.Plat.WordEq [o] [o] W
          (H.map (Slab.addLeft [o]) ++ (windingWord o P R ++ G.map (Slab.addLeft [o]))) ∧
        (P ≠ [] ∨ (H = [] ∧ G = [])) := by
  obtain ⟨hp, P, R, h, g, e⟩ := hW.exists_isPath_isGatheredLine
  have hfront : (lineFront (pt o) (ofList []) (ofList [])).hom = 𝟙 _ := by
    simp only [lineFront, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, ofList_nil,
      braiding_inv_tensorUnit_left]
    rfl
  have hfront' : (lineFront (pt o) (ofList []) (ofList [])).inv = 𝟙 _ := by
    simp only [lineFront, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, ofList_nil,
      braiding_tensorUnit_left]
    rfl
  rw [hfront, hfront'] at e
  exact exists_wordEq_of_eq_winding_ne_nil hp h g
    (((Category.id_comp _).trans (Category.comp_id _)).symm.trans e)

end SkeinStructure.LoopExpansion
