/-
The value of a strand dipping under or over a block of strands with a morphism from the unit put
in, in a ribbon category.
-/
import Canon.Lemmas.Tangle.Coloured.ValuePass
import Canon.Lemmas.Tangle.Coloured.ValueCup

/-!
# A cup whose second strand passes a block

Let `C` be a ribbon category. In the word of slabs

  `⟨l, cup s, w ++ r⟩ :: strandPass p (!s) (l ++ [s]) w r`

a cup is born on the left of the block `w` and its second strand passes the block, in front of
it for `p = true` and behind it for `p = false`. Below any class of framed tangles, and after a
morphism from the unit object put in at the block, the value does not depend on `p`.

* `TangleB.FramedHom.insertMap_comp_cval_comp_wordClass_cup_strandPass`: the value, for the
  colour `X` of the cup.
* `TangleB.FramedHom.insertMap_comp_cval_comp_wordClass_cup_strandPass_eq`: the two values are
  equal.
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat

namespace TangleB

namespace FramedHom

open RibbonCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

/-- A strand passing a block with a morphism from the unit put in, below any class, with one
more coloured passive strand `a` next to the passing strand. -/
theorem insertMap_comp_cval_comp_wordClass_strandPass_cons (p s t : Bool)
    {l w r v v' z : List Bool} (h : IsPath (S := sig) v (strandPass p s (l ++ [t]) w r) v')
    (g : FramedHom v' z)
    (hc : (FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h) g).NoCircles)
    (Lc : List (C × Bool)) (a y : C × Bool) (Wc Rc : List (C × Bool))
    (hl : Lc.map Prod.snd = l) (ha : a.2 = t) (hy : y.2 = s) (hw : Wc.map Prod.snd = w)
    (hr : Rc.map Prod.snd = r) (hv : v = l ++ t :: s :: (w ++ r)) {vt : List (C × Bool)}
    (hA : (FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h) g).Admits
      ((Lc ++ a :: y :: (Wc ++ Rc)).map Prod.fst) (vt.map Prod.fst))
    (hz : vt.map Prod.snd = z) (q : 𝟙_ C ⟶ listObj signedObj Wc) :
    listWhiskerLeft signedObj Lc (a := a :: y :: Rc) (b := a :: y :: (Wc ++ Rc))
        (signedObj a ◁ signedObj y ◁ insertMap signedObj q Rc) ≫
        (FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h) g).cval hθ
          (Lc ++ a :: y :: (Wc ++ Rc)) vt =
      listWhiskerLeft signedObj Lc (a := a :: y :: Rc) (b := a :: (Wc ++ y :: Rc))
          (signedObj a ◁ insertMap signedObj q (y :: Rc)) ≫
        g.cval hθ (Lc ++ a :: (Wc ++ y :: Rc)) vt := by
  have e₁ : Lc ++ a :: y :: (Wc ++ Rc) = (Lc ++ [a]) ++ y :: (Wc ++ Rc) := by simp
  have e₂ : Lc ++ a :: (Wc ++ y :: Rc) = (Lc ++ [a]) ++ (Wc ++ y :: Rc) := by simp
  have key := insertMap_comp_cval_comp_wordClass_strandPass hθ p s h g hc (Lc ++ [a]) y Wc Rc
    (by simp [hl, ha]) hy hw hr (by rw [hv]; simp) (vt := vt) (by rw [← e₁]; exact hA) hz q
  rw [cval_castIso hθ _ e₁ rfl, cval_castIso hθ g e₂ rfl,
    listWhiskerLeft_whiskerLeft signedObj Lc a (a := y :: Rc) (b := y :: (Wc ++ Rc))
      (signedObj y ◁ insertMap signedObj q Rc) (by simp) (by simp),
    listWhiskerLeft_whiskerLeft signedObj Lc a (a := y :: Rc) (b := Wc ++ y :: Rc)
      (insertMap signedObj q (y :: Rc)) (by simp) (by simp)]
  simp only [castIso_refl, Iso.refl_hom, Category.comp_id, Category.assoc,
    castIso_hom_trans_assoc, Category.id_comp]
  rw [key]

/-- **The value of a cup whose second strand passes a block, below any class.** Let a class of
framed tangles be the composite of the class of the word in which a cup of sign `s` is born on
the left of the coloured block `Wc` and its second strand passes the block, in front of it or
behind it, with a class `g` above it, without closed components, where `g` admits the colour `X`
on the two strands of the cup. Its value after a morphism from the unit object put in at the
block is the value of `g` after the cup of colour `X` and the morphism put in between the two
strands of the cup: it does not depend on the side on which the strand passes. -/
theorem insertMap_comp_cval_comp_wordClass_cup_strandPass (p s : Bool)
    {l w r v v' z : List Bool}
    (h : IsPath (S := sig) v
      (⟨l, Gen.cup s, w ++ r⟩ :: strandPass p (!s) (l ++ [s]) w r) v')
    (g : FramedHom v' z)
    (hc : (FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h) g).NoCircles)
    (Lc Wc Rc : List (C × Bool)) (X : C) (hl : Lc.map Prod.snd = l)
    (hw : Wc.map Prod.snd = w) (hr : Rc.map Prod.snd = r) {vt : List (C × Bool)}
    (hg : g.Admits ((Lc ++ (X, s) :: (Wc ++ (X, !s) :: Rc)).map Prod.fst) (vt.map Prod.fst))
    (hz : vt.map Prod.snd = z) (q : 𝟙_ C ⟶ listObj signedObj Wc) :
    listWhiskerLeft signedObj Lc (insertMap signedObj q Rc) ≫
        (FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h) g).cval hθ
          (Lc ++ (Wc ++ Rc)) vt =
      listWhiskerLeft signedObj Lc (a := Rc) (b := (X, s) :: (Wc ++ (X, !s) :: Rc))
          (insertMap signedObj ((FramedHom.cup s).cval hθ [] [(X, s), (X, !s)]) Rc ≫
            signedObj (X, s) ◁ insertMap signedObj q ((X, !s) :: Rc)) ≫
        g.cval hθ (Lc ++ (X, s) :: (Wc ++ (X, !s) :: Rc)) vt := by
  have : Nonempty C := ⟨𝟙_ C⟩
  obtain ⟨h1, h2⟩ := h
  subst h1
  have hcomp : FramedHom.stacking.comp (FramedHom.stacking.wordClass
      (⟨l, Gen.cup s, w ++ r⟩ :: strandPass p (!s) (l ++ [s]) w r) ⟨rfl, h2⟩) g =
      FramedHom.stacking.comp (FramedHom.stacking.slabClass ⟨l, Gen.cup s, w ++ r⟩)
        (FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h2) g) :=
    FramedHom.stacking.comp_assoc _ _ g
  rw [hcomp] at hc ⊢
  obtain ⟨hca, hcbg⟩ := FramedHom.stacking.noCircles_comp hc
  have hgen : (genClass (Gen.cup (S := sig) s)).Admits (([] : List (C × Bool)).map Prod.fst)
      ([(X, s), (X, !s)].map Prod.fst) :=
    (admits_genClass_iff _).2 ⟨X, rfl, rfl⟩
  have hAa : (FramedHom.stacking.slabClass ⟨l, Gen.cup (S := sig) s, w ++ r⟩).Admits
      ((Lc ++ (Wc ++ Rc)).map Prod.fst)
      ((Lc ++ ([(X, s), (X, !s)] ++ (Wc ++ Rc))).map Prod.fst) := by
    refine (admits_slabClass_iff FramedHom.stacking _).2
      ⟨Lc.map Prod.fst, [], [X, X], (Wc ++ Rc).map Prod.fst, by simp, by simp, ?_, ?_,
        X, rfl, rfl⟩
    · rw [← hl]
      simp
    · rw [← hw, ← hr]
      simp
  have hAb : (FramedHom.stacking.wordClass _ h2).Admits
      ((Lc ++ ([(X, s), (X, !s)] ++ (Wc ++ Rc))).map Prod.fst)
      ((Lc ++ (X, s) :: (Wc ++ (X, !s) :: Rc)).map Prod.fst) := by
    have key := admits_wordClass_strandPass p (!s) h2 (by simp [Slab.tgt, Gen.cod])
      (Lc.map Prod.fst ++ [X]) X (Wc.map Prod.fst) (Rc.map Prod.fst)
      (by rw [← hl]; simp) (by rw [← hw]; simp) (by rw [← hr]; simp)
    simpa using key
  have hAbg : (FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h2) g).Admits
      ((Lc ++ ([(X, s), (X, !s)] ++ (Wc ++ Rc))).map Prod.fst) (vt.map Prod.fst) :=
    (FramedHom.stacking.admits_comp_iff _ _).2 ⟨_, hAb, hg⟩
  rw [cval_comp hθ hc hAa hAbg (by rw [← hl, ← hw, ← hr]; simp [Slab.src, Gen.dom])
    (by rw [← hl, ← hw, ← hr]; simp [Slab.tgt, Gen.cod]) hz]
  have hva : (FramedHom.stacking.slabClass ⟨l, Gen.cup (S := sig) s, w ++ r⟩).cval hθ
      (Lc ++ (Wc ++ Rc)) (Lc ++ ([(X, s), (X, !s)] ++ (Wc ++ Rc))) =
      listWhiskerLeft signedObj Lc (insertMap signedObj
        ((FramedHom.cup s).cval hθ [] [(X, s), (X, !s)]) (Wc ++ Rc)) :=
    cval_slabClass hθ ⟨l, Gen.cup (S := sig) s, w ++ r⟩ hca Lc [] [(X, s), (X, !s)]
      (Wc ++ Rc) hl (by simp [hw, hr]) rfl rfl hgen
  have key := insertMap_comp_cval_comp_wordClass_strandPass_cons hθ p (!s) s h2 g hcbg Lc
    (X, s) (X, !s) Wc Rc hl rfl rfl hw hr (by simp [Slab.tgt, Gen.cod]) hAbg hz q
  rw [hva, ← listWhiskerLeft_comp_assoc, insertMap_naturality, listWhiskerLeft_comp,
    Category.assoc]
  refine (congrArg (fun m => listWhiskerLeft signedObj Lc (insertMap signedObj
    ((FramedHom.cup s).cval hθ [] [(X, s), (X, !s)]) Rc) ≫ m) key).trans ?_
  rw [← Category.assoc, ← listWhiskerLeft_comp]

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
/-- Above a cup whose second strand passes a block, a class that completes it to a class
admitting given colours admits one colour on the two strands of the cup. -/
theorem exists_admits_of_admits_comp_wordClass_cup_strandPass (p s : Bool)
    {l w r v v' z : List Bool}
    (h : IsPath (S := sig) v
      (⟨l, Gen.cup s, w ++ r⟩ :: strandPass p (!s) (l ++ [s]) w r) v')
    (g : FramedHom v' z) (Lc Wc Rc : List (C × Bool)) (hl : Lc.map Prod.snd = l)
    (hw : Wc.map Prod.snd = w) {γ : List C}
    (hA : (FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h) g).Admits
      ((Lc ++ (Wc ++ Rc)).map Prod.fst) γ) :
    ∃ X : C, g.Admits ((Lc ++ (X, s) :: (Wc ++ (X, !s) :: Rc)).map Prod.fst) γ := by
  have : Nonempty C := ⟨𝟙_ C⟩
  obtain ⟨h1, h2⟩ := h
  subst h1
  obtain ⟨β₂, hab, hg⟩ := (FramedHom.stacking.admits_comp_iff _ _).1 hA
  have hab' : (FramedHom.stacking.comp
      (FramedHom.stacking.slabClass ⟨l, Gen.cup (S := sig) s, w ++ r⟩)
      (FramedHom.stacking.wordClass _ h2)).Admits ((Lc ++ (Wc ++ Rc)).map Prod.fst) β₂ := hab
  obtain ⟨β₁, ha, hb⟩ := (FramedHom.stacking.admits_comp_iff _ _).1 hab'
  obtain ⟨lα, m, m', rα, e, rfl, hlα, -, X, rfl, rfl⟩ :=
    (admits_slabClass_iff FramedHom.stacking _).1 ha
  have hlα' : lα.length = l.length := hlα
  have e' : Lc.map Prod.fst ++ (Wc ++ Rc).map Prod.fst = lα ++ rα := by
    rw [← List.map_append]
    simpa using e
  obtain ⟨rfl, rfl⟩ := List.append_inj e' (by rw [hlα', ← hl]; simp)
  have hb' : (FramedHom.stacking.wordClass _ h2).Admits
      (((Lc ++ [(X, s)]) ++ (X, !s) :: (Wc ++ Rc)).map Prod.fst) β₂ := by
    simpa using hb
  obtain rfl := eq_of_admits_wordClass_strandPass p (!s) h2 (by simp [Slab.tgt, Gen.cod])
    (Lc ++ [(X, s)]) (X, !s) Wc Rc (by simp [hl]) hw hb'
  exact ⟨X, by simpa using hg⟩

/-- **A strand dipping in front of a block or behind it, with a morphism from the unit put in
at the block.** Let two classes of framed tangles be the composites, with one class `g` above
them and without closed components, of the classes of the two words in which a cup is born on
the left of the coloured block `Wc` and its second strand passes the block, with crossings of
the kinds `p` and `p'`. If the first admits given colours, the two classes have the same value
after a morphism from the unit object put in at the block. -/
theorem insertMap_comp_cval_comp_wordClass_cup_strandPass_eq (p p' s : Bool)
    {l w r v v' z : List Bool}
    (h : IsPath (S := sig) v
      (⟨l, Gen.cup s, w ++ r⟩ :: strandPass p (!s) (l ++ [s]) w r) v')
    (h' : IsPath (S := sig) v
      (⟨l, Gen.cup s, w ++ r⟩ :: strandPass p' (!s) (l ++ [s]) w r) v')
    (g : FramedHom v' z)
    (hc : (FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h) g).NoCircles)
    (hc' : (FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h') g).NoCircles)
    (Lc Wc Rc : List (C × Bool)) (hl : Lc.map Prod.snd = l) (hw : Wc.map Prod.snd = w)
    (hr : Rc.map Prod.snd = r) {vt : List (C × Bool)}
    (hA : (FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h) g).Admits
      ((Lc ++ (Wc ++ Rc)).map Prod.fst) (vt.map Prod.fst))
    (hz : vt.map Prod.snd = z) (q : 𝟙_ C ⟶ listObj signedObj Wc) :
    listWhiskerLeft signedObj Lc (insertMap signedObj q Rc) ≫
        (FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h) g).cval hθ
          (Lc ++ (Wc ++ Rc)) vt =
      listWhiskerLeft signedObj Lc (insertMap signedObj q Rc) ≫
        (FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h') g).cval hθ
          (Lc ++ (Wc ++ Rc)) vt := by
  obtain ⟨X, hg⟩ :=
    exists_admits_of_admits_comp_wordClass_cup_strandPass p s h g Lc Wc Rc hl hw hA
  rw [insertMap_comp_cval_comp_wordClass_cup_strandPass hθ p s h g hc Lc Wc Rc X hl hw hr hg
      hz q,
    insertMap_comp_cval_comp_wordClass_cup_strandPass hθ p' s h' g hc' Lc Wc Rc X hl hw hr hg
      hz q]

end FramedHom

end TangleB
