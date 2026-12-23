/-
The value of a cable passing in front of a block of strands with a morphism from the unit put
in, in a ribbon category.
-/
import Canon.Lemmas.Tangle.Coloured.ValueDip
import Canon.Lemmas.Tangle.Ribbon.WordClass

/-!
# A cable passing a block

Let `C` be a ribbon category. In the word of slabs `braidSlabs l v w r` the strands of the cable
`v` cross over the strands of the block `w`, one after the other. Below any class of framed
tangles, a morphism from the unit object put in at the block lets the cable pass freely: the
value is the value of the class above with the morphism put in before the cable.

* `TangleB.FramedHom.eq_of_admits_wordClass_braidSlabs`: the colours on the upper line of the
  word.
* `TangleB.FramedHom.insertMap_comp_cval_comp_wordClass_braidSlabs`: the value after a morphism
  from the unit put in at the block.
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat

namespace TangleB

namespace FramedHom

open RibbonCat

/-- A coloured word whose signs form a word with a first letter has a first letter. -/
theorem exists_cons_of_map_snd_eq_cons {α : Type*} {Vc : List (α × Bool)} {s : Bool}
    {v : List Bool} (h : Vc.map Prod.snd = s :: v) :
    ∃ (y : α × Bool) (Vc' : List (α × Bool)), Vc = y :: Vc' ∧ y.2 = s ∧
      Vc'.map Prod.snd = v := by
  cases Vc with
  | nil => exact absurd h (by simp)
  | cons y Vc' =>
    rw [List.map_cons, List.cons.injEq] at h
    exact ⟨y, Vc', rfl, h.1, h.2⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

/-- The class of a concatenation of two words of slabs, for any proofs that the words are
paths. -/
theorem wordClass_append_eq {W W' : List (Slab sig)} {x m x' : List Bool}
    (h : IsPath x (W ++ W') x') (h₁ : IsPath x W m) (h₂ : IsPath m W' x') :
    FramedHom.stacking.wordClass (W ++ W') h =
      FramedHom.stacking.comp (FramedHom.stacking.wordClass W h₁)
        (FramedHom.stacking.wordClass W' h₂) :=
  FramedHom.stacking.wordClass_append h₁ h₂

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
/-- **The colours above a cable passing a block**: the colours of the cable and of the block
are exchanged. -/
theorem eq_of_admits_wordClass_braidSlabs {l v w r x x' : List Bool}
    (h : IsPath (S := sig) x (braidSlabs l v w r) x') (hx : x = l ++ (v ++ (w ++ r)))
    (Lc Vc Wc Rc : List (C × Bool)) (hl : Lc.map Prod.snd = l) (hv : Vc.map Prod.snd = v)
    (hw : Wc.map Prod.snd = w) {β : List C}
    (hA : (FramedHom.stacking.wordClass _ h).Admits
      ((Lc ++ (Vc ++ (Wc ++ Rc))).map Prod.fst) β) :
    β = (Lc ++ (Wc ++ (Vc ++ Rc))).map Prod.fst := by
  have : Nonempty C := ⟨𝟙_ C⟩
  induction v generalizing l x x' Lc Vc β with
  | nil =>
    obtain rfl : Vc = [] := List.map_eq_nil_iff.1 hv
    obtain rfl : x = x' := h
    exact (((admits_strands_iff x).1 hA).1).symm
  | cons s v ih =>
    obtain ⟨y, Vc', rfl, hy, hv'⟩ := exists_cons_of_map_snd_eq_cons hv
    obtain ⟨m, h₁, h₂⟩ := isPath_append_iff.1
      (show IsPath x (braidSlabs (l ++ [s]) v w r ++ strandOver s l w (v ++ r)) x' from h)
    have hm : m = l ++ s :: (w ++ (v ++ r)) := by
      subst hx
      exact (h₁.target_eq (isPath_cast (isPath_braidSlabs (l ++ [s]) v w r)
        (by simp) rfl)).trans (by simp)
    have hA' : (FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h₁)
        (FramedHom.stacking.wordClass _ h₂)).Admits
          ((Lc ++ (y :: Vc' ++ (Wc ++ Rc))).map Prod.fst) β := by
      have e₀ : FramedHom.stacking.wordClass (braidSlabs l (s :: v) w r) h =
          FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h₁)
            (FramedHom.stacking.wordClass _ h₂) :=
        wordClass_append_eq (W := braidSlabs (l ++ [s]) v w r)
          (W' := strandOver s l w (v ++ r)) h h₁ h₂
      rw [← e₀]
      exact hA
    obtain ⟨γ, hγ₁, hγ₂⟩ := (FramedHom.stacking.admits_comp_iff _ _).1 hA'
    have e₁ : Lc ++ (y :: Vc' ++ (Wc ++ Rc)) = (Lc ++ [y]) ++ (Vc' ++ (Wc ++ Rc)) := by simp
    rw [e₁] at hγ₁
    obtain rfl := ih h₁ (by rw [hx]; simp) (Lc ++ [y]) Vc' (by simp [hl, hy]) hv' hγ₁
    have h₂' : IsPath (S := sig) m (strandPass true s l w (v ++ r)) x' := by
      rw [strandPass_true]
      exact h₂
    have e₂ : (Lc ++ [y]) ++ (Wc ++ (Vc' ++ Rc)) = Lc ++ y :: (Wc ++ (Vc' ++ Rc)) := by simp
    rw [e₂] at hγ₂
    have hγ₂' : (FramedHom.stacking.wordClass _ h₂').Admits
        ((Lc ++ y :: (Wc ++ (Vc' ++ Rc))).map Prod.fst) β := by
      rw [FramedHom.stacking.wordClass_congr (strandPass_true s l w (v ++ r)) h₂' h₂]
      exact hγ₂
    exact eq_of_admits_wordClass_strandPass true s h₂' hm Lc y Wc (Vc' ++ Rc) hl hw hγ₂'

/-- **A morphism from the unit put in at a block lets a cable pass, below any class.** Let a
class of framed tangles be the composite of the class of the word in which the strands of the
coloured cable `Vc` cross over the strands of the coloured block `Wc`, with a class `g` above
it, without closed components. Its value after a morphism from the unit object put in at the
block, behind the cable, is the value of `g` after the morphism put in before the cable. -/
theorem insertMap_comp_cval_comp_wordClass_braidSlabs {l v w r x x' z : List Bool}
    (h : IsPath (S := sig) x (braidSlabs l v w r) x') (g : FramedHom x' z)
    (hc : (FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h) g).NoCircles)
    (Lc Vc Wc Rc : List (C × Bool)) (hl : Lc.map Prod.snd = l) (hv : Vc.map Prod.snd = v)
    (hw : Wc.map Prod.snd = w) (hr : Rc.map Prod.snd = r) (hx : x = l ++ (v ++ (w ++ r)))
    {vt : List (C × Bool)}
    (hA : (FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h) g).Admits
      ((Lc ++ (Vc ++ (Wc ++ Rc))).map Prod.fst) (vt.map Prod.fst))
    (hz : vt.map Prod.snd = z) (q : 𝟙_ C ⟶ listObj signedObj Wc) :
    listWhiskerLeft signedObj Lc (listWhiskerLeft signedObj Vc (insertMap signedObj q Rc)) ≫
        (FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h) g).cval hθ
          (Lc ++ (Vc ++ (Wc ++ Rc))) vt =
      listWhiskerLeft signedObj Lc (insertMap signedObj q (Vc ++ Rc)) ≫
        g.cval hθ (Lc ++ (Wc ++ (Vc ++ Rc))) vt := by
  induction v generalizing l x x' Lc Vc with
  | nil =>
    obtain rfl : Vc = [] := List.map_eq_nil_iff.1 hv
    have hxx : x = x' := h
    subst hxx
    have e : FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h) g = g :=
      FramedHom.stacking.strands_comp g
    rw [e]
    rfl
  | cons s v ih =>
    obtain ⟨y, Vc', rfl, hy, hv'⟩ := exists_cons_of_map_snd_eq_cons hv
    obtain ⟨m, h₁, h₂⟩ := isPath_append_iff.1
      (show IsPath x (braidSlabs (l ++ [s]) v w r ++ strandOver s l w (v ++ r)) x' from h)
    have hm : m = l ++ s :: (w ++ (v ++ r)) := by
      subst hx
      exact (h₁.target_eq (isPath_cast (isPath_braidSlabs (l ++ [s]) v w r)
        (by simp) rfl)).trans (by simp)
    have h₂' : IsPath (S := sig) m (strandPass true s l w (v ++ r)) x' := by
      rw [strandPass_true]
      exact h₂
    have ecl : FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h) g =
        FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h₁)
          (FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h₂') g) := by
      have e₀ : FramedHom.stacking.wordClass (braidSlabs l (s :: v) w r) h =
          FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h₁)
            (FramedHom.stacking.wordClass _ h₂) :=
        wordClass_append_eq (W := braidSlabs (l ++ [s]) v w r)
          (W' := strandOver s l w (v ++ r)) h h₁ h₂
      rw [e₀, FramedHom.stacking.wordClass_congr (strandPass_true s l w (v ++ r)) h₂' h₂]
      exact FramedHom.stacking.comp_assoc _ _ g
    rw [ecl] at hc hA ⊢
    have e₁ : Lc ++ (y :: Vc' ++ (Wc ++ Rc)) = (Lc ++ [y]) ++ (Vc' ++ (Wc ++ Rc)) := by simp
    have e₂ : (Lc ++ [y]) ++ (Wc ++ (Vc' ++ Rc)) = Lc ++ y :: (Wc ++ (Vc' ++ Rc)) := by simp
    have hA₁ : (FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h₁)
        (FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h₂') g)).Admits
          (((Lc ++ [y]) ++ (Vc' ++ (Wc ++ Rc))).map Prod.fst) (vt.map Prod.fst) := by
      rw [← e₁]
      exact hA
    have key₁ := ih h₁ (FramedHom.stacking.comp (FramedHom.stacking.wordClass _ h₂') g) hc
      (Lc ++ [y]) Vc' (by simp [hl, hy]) hv' (by rw [hx]; simp) hA₁
    obtain ⟨γ, hγ₁, hγ₂⟩ := (FramedHom.stacking.admits_comp_iff _ _).1 hA₁
    obtain rfl := eq_of_admits_wordClass_braidSlabs h₁ (by rw [hx]; simp) (Lc ++ [y]) Vc' Wc Rc
      (by simp [hl, hy]) hv' hw hγ₁
    rw [e₂] at hγ₂
    have key₂ := insertMap_comp_cval_comp_wordClass_strandPass hθ true s h₂' g
      (FramedHom.stacking.noCircles_comp hc).2 Lc y Wc (Vc' ++ Rc) hl hy hw
      (by simp [hv', hr]) hm hγ₂ hz q
    rw [cval_castIso hθ _ e₁ rfl, listWhiskerLeft_cons,
      listWhiskerLeft_whiskerLeft signedObj Lc y
        (listWhiskerLeft signedObj Vc' (insertMap signedObj q Rc)) (by simp) (by simp)]
    simp only [castIso_refl, Iso.refl_hom, Category.comp_id, Category.assoc,
      castIso_hom_trans_assoc, Category.id_comp]
    rw [key₁]
    refine Eq.trans ?_ key₂
    rw [cval_castIso hθ _ e₂ rfl,
      listWhiskerLeft_whiskerLeft signedObj Lc y (insertMap signedObj q (Vc' ++ Rc))
        (by simp) (by simp)]
    simp only [castIso_refl, Iso.refl_hom, Category.comp_id, Category.assoc]

end FramedHom

end TangleB
