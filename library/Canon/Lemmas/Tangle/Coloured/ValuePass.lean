/-
The value of a strand passing a block of strands, in a ribbon category.
-/
import Canon.Lemmas.Tangle.Coloured.ValueSlab
import Canon.Lemmas.Tangle.Ribbon.StrandPass

/-!
# The value of a strand passing a block of strands

Let `C` be a ribbon category. The class of the word `TangleB.RibbonCat.strandPass p s l w r`, in
which a strand passes the strands of a block from their left to their right, in front of them or
behind them, admits exactly the colours in which the strand keeps its colour and every other
strand keeps its own, and its value is the crossing of the object of the strand with the product
of the objects of the block, with the colours of the passive strands on the two sides.

* `TangleB.FramedHom.admits_wordClass_strandPass_iff`: the colours that the class admits.
* `TangleB.FramedHom.cval_wordClass_strandPass`: its value.
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat

/-- A word of slabs is a path from a given list to at most one list. -/
theorem Autonomous.WordCat.IsPath.target_eq {S : Sig} {X Y Y' : List S.Label}
    {w : List (Slab S)} (h : IsPath X w Y) (h' : IsPath X w Y') : Y = Y' := by
  induction w generalizing X with
  | nil => exact (show X = Y from h).symm.trans h'
  | cons s w ih => exact ih h.2 h'.2

namespace TangleB

namespace FramedHom

open RibbonCat

section Admits

variable {S : Type*} [Nonempty S]

omit [Nonempty S] in
/-- A list whose length is a sum is a concatenation of two lists of the two lengths. -/
theorem exists_append_of_length_eq_add {α : List S} {m n : ℕ} (h : α.length = m + n) :
    ∃ a b, α = a ++ b ∧ a.length = m ∧ b.length = n :=
  ⟨α.take m, α.drop m, (List.take_append_drop m α).symm, by simp [h], by simp [h]⟩

/-- The class of a strand passing a block admits the colours in which the strand and every
strand of the block and of the two sides keep their colours. -/
theorem admits_wordClass_strandPass (p s : Bool) {l w r v v' : List Bool}
    (h : IsPath (S := sig) v (strandPass p s l w r) v') (hv : v = l ++ s :: (w ++ r))
    (Lα : List S) (y : S) (Wα Rα : List S) (hl : Lα.length = l.length)
    (hw : Wα.length = w.length) (hr : Rα.length = r.length) :
    (FramedHom.stacking.wordClass _ h).Admits (Lα ++ y :: (Wα ++ Rα))
      (Lα ++ (Wα ++ y :: Rα)) := by
  induction w generalizing l v Lα Wα with
  | nil =>
    obtain rfl : Wα = [] := List.length_eq_zero_iff.1 hw
    have hvv : v = v' := h
    subst hvv
    refine (admits_strands_iff v).2 ⟨rfl, ?_⟩
    subst hv
    simp [hl, hr]
  | cons t w ih =>
    obtain ⟨tα, Wα, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
    obtain ⟨h1, h2⟩ := h
    subst h1
    change (FramedHom.stacking.comp (FramedHom.stacking.slabClass
      ⟨l, Gen.box (S := sig) (p, s, t), w ++ r⟩)
      (FramedHom.stacking.wordClass _ h2)).Admits _ _
    refine (FramedHom.stacking.admits_comp_iff _ _).2 ⟨Lα ++ tα :: y :: (Wα ++ Rα), ?_, ?_⟩
    · refine (admits_slabClass_iff FramedHom.stacking _).2
        ⟨Lα, [y, tα], [tα, y], Wα ++ Rα, rfl, rfl, hl, ?_, y, tα, rfl, rfl⟩
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hw
      simp [hw, hr]
    · have key := ih (l := l ++ [t]) h2 (by simp [Slab.tgt, Gen.cod]) (Lα ++ [tα]) Wα
        (by simp [hl]) (by simpa using hw)
      simpa using key

/-- **The colours admitted by a strand passing a block**: the class of the word admits two lists
of colours exactly when the second is the first with the colour of the strand moved behind the
colours of the block. -/
theorem admits_wordClass_strandPass_iff (p s : Bool) {l w r v v' : List Bool}
    (h : IsPath (S := sig) v (strandPass p s l w r) v') (hv : v = l ++ s :: (w ++ r))
    {α β : List S} :
    (FramedHom.stacking.wordClass _ h).Admits α β ↔
      ∃ (Lα : List S) (y : S) (Wα Rα : List S), Lα.length = l.length ∧
        Wα.length = w.length ∧ Rα.length = r.length ∧ α = Lα ++ y :: (Wα ++ Rα) ∧
          β = Lα ++ (Wα ++ y :: Rα) := by
  constructor
  · intro hA
    induction w generalizing l v α with
    | nil =>
      have hvv : v = v' := h
      subst hvv
      obtain ⟨rfl, hlen⟩ := (admits_strands_iff v).1 hA
      subst hv
      obtain ⟨Lα, b, rfl, hL, hb⟩ := exists_append_of_length_eq_add
        (m := l.length) (n := r.length + 1) (by simpa [Nat.add_assoc] using hlen)
      obtain ⟨y, Rα, rfl⟩ := List.exists_cons_of_length_eq_add_one hb
      exact ⟨Lα, y, [], Rα, hL, rfl, by simpa using hb, rfl, rfl⟩
    | cons t w ih =>
      obtain ⟨h1, h2⟩ := h
      subst h1
      have hA' : (FramedHom.stacking.comp (FramedHom.stacking.slabClass
          ⟨l, Gen.box (S := sig) (p, s, t), w ++ r⟩)
          (FramedHom.stacking.wordClass _ h2)).Admits α β := hA
      obtain ⟨β', hs, hrest⟩ := (FramedHom.stacking.admits_comp_iff _ _).1 hA'
      obtain ⟨lα, m, m', rα, rfl, rfl, hlα, hrα, x, z, rfl, rfl⟩ :=
        (admits_slabClass_iff FramedHom.stacking _).1 hs
      obtain ⟨Lα, y, Wα, Rα, hL, hW, hR, e₁, rfl⟩ :=
        ih (l := l ++ [t]) h2 (by simp [Slab.tgt, Gen.cod]) hrest
      have hlα' : lα.length = l.length := hlα
      obtain ⟨Lα', tα, rfl⟩ : ∃ Lα' tα, Lα = Lα' ++ [tα] := by
        rcases List.eq_nil_or_concat' Lα with rfl | ⟨L', b, rfl⟩
        · simp at hL
        · exact ⟨L', b, rfl⟩
      have hL' : Lα'.length = l.length := by simpa using hL
      have e₂ : lα ++ ([z, x] ++ rα) = Lα' ++ (tα :: y :: (Wα ++ Rα)) := by
        rw [e₁]
        simp
      obtain ⟨rfl, e₃⟩ := List.append_inj e₂ (hlα'.trans hL'.symm)
      obtain ⟨rfl, rfl, rfl⟩ : z = tα ∧ x = y ∧ rα = Wα ++ Rα := by
        simpa using e₃
      exact ⟨lα, x, z :: Wα, Rα, hlα', by simp [hW], hR, rfl, by simp⟩
  · rintro ⟨Lα, y, Wα, Rα, hL, hW, hR, rfl, rfl⟩
    exact admits_wordClass_strandPass p s h hv Lα y Wα Rα hL hW hR

end Admits

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

/-- The value of the class of a crossing of two strands, of either kind: the crossing of the
objects of the two strands between the right unitors. -/
theorem cval_crossing (p : Bool) (y t : C × Bool) :
    (crossing p y.2 t.2).cval hθ [y, t] [t, y] =
      signedObj y ◁ (ρ_ (signedObj t)).hom ≫ Autonomous.crossMap p (signedObj y) (signedObj t) ≫
        signedObj t ◁ (ρ_ (signedObj y)).inv := by
  have h := eq_of_heq (cval_crossing_heq hθ p y.2 t.2 y.1 t.1)
  cases p
  · exact h
  · exact h

/-- The value of vertical strands at a coloured word with their signs is the identity. -/
theorem cval_strands_of_eq (vb : List (C × Bool)) {u : List Bool} (hu : vb.map Prod.snd = u) :
    (strands u).cval hθ vb vb = 𝟙 _ := by
  subst hu
  exact cval_strands hθ vb

/-- **The value of a strand passing a block of strands.** The value of the class of the word in
which a strand of colour and sign `y` passes the strands of the coloured block `Wc` from their
left to their right, in front of them for `p = true` and behind them for `p = false`, between
the coloured passive strands `Lc` and `Rc`, is the crossing of the object of `y` with the
product of the objects of `Wc`, with the objects of `Lc` as passive factors on the left. -/
theorem cval_wordClass_strandPass (p s : Bool) {l w r v v' : List Bool}
    (h : IsPath (S := sig) v (strandPass p s l w r) v')
    (hc : (FramedHom.stacking.wordClass _ h).NoCircles) (Lc : List (C × Bool)) (y : C × Bool)
    (Wc Rc : List (C × Bool)) (hl : Lc.map Prod.snd = l) (hy : y.2 = s)
    (hw : Wc.map Prod.snd = w) (hr : Rc.map Prod.snd = r) (hv : v = l ++ s :: (w ++ r))
    {vb vt : List (C × Bool)} (hvb : vb = Lc ++ y :: (Wc ++ Rc))
    (hvt : vt = Lc ++ (Wc ++ y :: Rc)) :
    (FramedHom.stacking.wordClass _ h).cval hθ vb vt =
      (castIso signedObj hvb).hom ≫ listWhiskerLeft signedObj Lc (passMap signedObj p y Wc Rc) ≫
        (castIso signedObj hvt.symm).hom := by
  have : Nonempty C := ⟨𝟙_ C⟩
  induction w generalizing l v Lc Wc vb vt with
  | nil =>
    obtain rfl : Wc = [] := List.map_eq_nil_iff.1 hw
    have hvv : v = v' := h
    subst hvv hvb hvt
    have e : (strands v).cval hθ (Lc ++ y :: Rc) (Lc ++ y :: Rc) = 𝟙 _ :=
      cval_strands_of_eq hθ _ (by subst hv hl hy hr; simp)
    refine e.trans ?_
    rw [passMap_nil]
    simp only [castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]
    exact (listWhiskerLeft_id signedObj Lc (y :: Rc)).symm
  | cons t w ih =>
    obtain ⟨tc, Wc, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hw
    obtain ⟨h1, h2⟩ := h
    subst h1 hvb hvt hy
    have hc' : (FramedHom.stacking.comp (FramedHom.stacking.slabClass
        ⟨l, Gen.box (S := sig) (p, y.2, tc.2), Wc.map Prod.snd ++ r⟩)
        (FramedHom.stacking.wordClass _ h2)).NoCircles := hc
    obtain ⟨hcs, hcr⟩ := FramedHom.stacking.noCircles_comp hc'
    have hgen : (genClass (Gen.box (S := sig) (p, y.2, tc.2))).Admits
        ([y, tc].map Prod.fst) ([tc, y].map Prod.fst) :=
      (admits_genClass_iff _).2 ⟨y.1, tc.1, rfl, rfl⟩
    have hAs : (FramedHom.stacking.slabClass
        ⟨l, Gen.box (S := sig) (p, y.2, tc.2), Wc.map Prod.snd ++ r⟩).Admits
        ((Lc ++ ([y, tc] ++ (Wc ++ Rc))).map Prod.fst)
        ((Lc ++ ([tc, y] ++ (Wc ++ Rc))).map Prod.fst) := by
      refine (admits_slabClass_iff FramedHom.stacking _).2
        ⟨Lc.map Prod.fst, [y.1, tc.1], [tc.1, y.1], (Wc ++ Rc).map Prod.fst, by simp, by simp,
          ?_, ?_, y.1, tc.1, rfl, rfl⟩
      · rw [← hl]
        simp
      · rw [← hr]
        simp
    have hAr : (FramedHom.stacking.wordClass _ h2).Admits
        ((Lc ++ ([tc, y] ++ (Wc ++ Rc))).map Prod.fst)
        ((Lc ++ (tc :: Wc ++ y :: Rc)).map Prod.fst) := by
      have key := admits_wordClass_strandPass p y.2 h2 (by simp [Slab.tgt, Gen.cod])
        (Lc.map Prod.fst ++ [tc.1]) y.1 (Wc.map Prod.fst) (Rc.map Prod.fst)
        (by rw [← hl]; simp) (by simp) (by rw [← hr]; simp)
      simpa using key
    have ht : v' = (l ++ [tc.2]) ++ (Wc.map Prod.snd ++ y.2 :: r) :=
      h2.target_eq (isPath_cast (isPath_strandPass p y.2 (l ++ [tc.2]) (Wc.map Prod.snd) r)
        (by simp [Slab.tgt, Gen.cod]) rfl)
    have step := cval_wordClass_cons hθ
      ⟨l, Gen.box (S := sig) (p, y.2, tc.2), Wc.map Prod.snd ++ r⟩ _ ⟨rfl, h2⟩ hc hAs hAr
      (by rw [← hl, ← hr]; simp [Slab.src, Gen.dom])
      (by rw [← hl, ← hr]; simp [Slab.tgt, Gen.cod])
      (by rw [ht, ← hl, ← hr]; simp)
    refine step.trans ?_
    rw [cval_slabClass hθ _ hcs Lc [y, tc] [tc, y] (Wc ++ Rc) hl (by simp [hr]) rfl rfl hgen]
    have hgenval : (genClass (Gen.box (S := sig) (p, y.2, tc.2))).cval hθ [y, tc] [tc, y] =
        signedObj y ◁ (ρ_ (signedObj tc)).hom ≫
          Autonomous.crossMap p (signedObj y) (signedObj tc) ≫
            signedObj tc ◁ (ρ_ (signedObj y)).inv := cval_crossing hθ p y tc
    rw [hgenval, appIso_pair_conj]
    rw [ih (l := l ++ [tc.2]) h2 hcr (Lc ++ [tc]) Wc (by simp [hl]) rfl
      (by simp [Slab.tgt, Gen.cod]) (vb := Lc ++ ([tc, y] ++ (Wc ++ Rc)))
      (vt := Lc ++ (tc :: Wc ++ y :: Rc)) (by simp) (by simp)]
    simp only [castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]
    exact listWhiskerLeft_passMap_step signedObj p Lc y tc Wc Rc _ _

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
/-- The colours on the upper line of a strand passing a block are determined by the colours on
the lower line. -/
theorem eq_of_admits_wordClass_strandPass (p s : Bool) {l w r v v' : List Bool}
    (h : IsPath (S := sig) v (strandPass p s l w r) v') (hv : v = l ++ s :: (w ++ r))
    (Lc : List (C × Bool)) (y : C × Bool) (Wc Rc : List (C × Bool))
    (hl : Lc.map Prod.snd = l) (hw : Wc.map Prod.snd = w) {β : List C}
    (hA : (FramedHom.stacking.wordClass _ h).Admits ((Lc ++ y :: (Wc ++ Rc)).map Prod.fst) β) :
    β = (Lc ++ (Wc ++ y :: Rc)).map Prod.fst := by
  have : Nonempty C := ⟨𝟙_ C⟩
  obtain ⟨Lα, y', Wα, Rα, hL, hW, -, e, rfl⟩ :=
    (admits_wordClass_strandPass_iff p s h hv).1 hA
  have e' : Lc.map Prod.fst ++ y.1 :: (Wc.map Prod.fst ++ Rc.map Prod.fst) =
      Lα ++ y' :: (Wα ++ Rα) := by
    rw [← e]
    simp
  obtain ⟨rfl, e₂⟩ := List.append_inj e' (by rw [hL, ← hl]; simp)
  obtain ⟨rfl, e₃⟩ := List.cons.inj e₂
  obtain ⟨rfl, rfl⟩ := List.append_inj e₃ (by rw [hW, ← hw]; simp)
  simp

/-- **A morphism from the unit put in at a block lets a strand pass the block freely.** A
morphism from the unit object into the product of the objects of the coloured block `Wc`, put
in behind the strand `y`, followed by the value of the class of the word in which `y` passes
the block, in front of it or behind it, is the morphism put in before `y`. -/
theorem insertMap_comp_cval_wordClass_strandPass (p s : Bool) {l w r v v' : List Bool}
    (h : IsPath (S := sig) v (strandPass p s l w r) v')
    (hc : (FramedHom.stacking.wordClass _ h).NoCircles) (Lc : List (C × Bool)) (y : C × Bool)
    (Wc Rc : List (C × Bool)) (hl : Lc.map Prod.snd = l) (hy : y.2 = s)
    (hw : Wc.map Prod.snd = w) (hr : Rc.map Prod.snd = r) (hv : v = l ++ s :: (w ++ r))
    (q : 𝟙_ C ⟶ listObj signedObj Wc) :
    listWhiskerLeft signedObj Lc (a := y :: Rc) (b := y :: (Wc ++ Rc))
        (signedObj y ◁ insertMap signedObj q Rc) ≫
        (FramedHom.stacking.wordClass _ h).cval hθ (Lc ++ y :: (Wc ++ Rc))
          (Lc ++ (Wc ++ y :: Rc)) =
      listWhiskerLeft signedObj Lc (insertMap signedObj q (y :: Rc)) := by
  rw [cval_wordClass_strandPass hθ p s h hc Lc y Wc Rc hl hy hw hr hv rfl rfl]
  simp only [castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]
  rw [← listWhiskerLeft_comp, insertMap_comp_passMap]

/-- **A strand passes a block with a morphism from the unit put in, below any class.** Let a
class of framed tangles be the composite of the class of the word in which the strand `y`
passes the coloured block `Wc`, in front of it or behind it, with a class `g` above it, without
closed components. Its value after a morphism from the unit object put in at the block behind
`y` is the value of `g` after the morphism put in before `y`: it does not depend on the side on
which the strand passes. -/
theorem insertMap_comp_cval_comp_wordClass_strandPass (p s : Bool) {l w r v v' z : List Bool}
    (h : IsPath (S := sig) v (strandPass p s l w r) v') (g : FramedHom v' z)
    (hc : (FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h) g).NoCircles)
    (Lc : List (C × Bool)) (y : C × Bool) (Wc Rc : List (C × Bool))
    (hl : Lc.map Prod.snd = l) (hy : y.2 = s) (hw : Wc.map Prod.snd = w)
    (hr : Rc.map Prod.snd = r) (hv : v = l ++ s :: (w ++ r)) {vt : List (C × Bool)}
    (hA : (FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h) g).Admits
      ((Lc ++ y :: (Wc ++ Rc)).map Prod.fst) (vt.map Prod.fst))
    (hz : vt.map Prod.snd = z) (q : 𝟙_ C ⟶ listObj signedObj Wc) :
    listWhiskerLeft signedObj Lc (a := y :: Rc) (b := y :: (Wc ++ Rc))
        (signedObj y ◁ insertMap signedObj q Rc) ≫
        (FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h) g).cval hθ
          (Lc ++ y :: (Wc ++ Rc)) vt =
      listWhiskerLeft signedObj Lc (insertMap signedObj q (y :: Rc)) ≫
        g.cval hθ (Lc ++ (Wc ++ y :: Rc)) vt := by
  obtain ⟨β, h₁, h₂⟩ := (FramedHom.stacking.admits_comp_iff _ _).1 hA
  obtain rfl := eq_of_admits_wordClass_strandPass p s h hv Lc y Wc Rc hl hw h₁
  have hv' : v' = l ++ (w ++ s :: r) :=
    h.target_eq (isPath_cast (isPath_strandPass p s l w r) hv.symm rfl)
  rw [cval_comp hθ hc h₁ h₂ (by rw [hv, ← hl, ← hy, ← hw, ← hr]; simp)
    (by rw [hv', ← hl, ← hy, ← hw, ← hr]; simp) hz,
    ← insertMap_comp_cval_wordClass_strandPass hθ p s h
      (FramedHom.stacking.noCircles_comp hc).1 Lc y Wc Rc hl hy hw hr hv q, Category.assoc]

end FramedHom

end TangleB
