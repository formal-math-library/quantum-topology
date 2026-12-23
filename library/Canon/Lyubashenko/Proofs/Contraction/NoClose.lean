import Canon.Lemmas.Tangle.Coloured.NoCircles
import Canon.Lemmas.Tangle.Coloured.Tensor
import Canon.Lyubashenko.Proofs.CutExistence
import Canon.Lyubashenko.Proofs.Contraction.SlabEvents

/-!
# Words without closing minima

A word of slabs in which no minimum closes an arc on itself has a class without closed
components: the colours above every slab are determined by those below it.

## Main definitions

* `Lyubashenko.Contraction.NoClose`

## Main results

* `Lyubashenko.Contraction.noCircles_of_noClose`
-/

open Autonomous Autonomous.WordCat TangleB TangleB.RibbonCat
open Canon Canon.SlicedTangle

namespace Lyubashenko.Contraction

universe u

/-- No minimum of the word closes an arc on itself. -/
def NoClose : List Ev → Prop
  | [] => True
  | .cup i _ :: w => mate w i ≠ i + 1 ∧ NoClose w
  | _ :: w => NoClose w

/-- The class of a slab has no closed component. -/
theorem noCircles_slabClass (x : Slab sig) : (FramedHom.stacking.slabClass x).NoCircles := by
  refine FramedHom.stacking.noCircles_tensor_of ⟨_, _, FramedHom.isClassOf_mk _ _⟩
    (FramedHom.stacking.noCircles_tensor_of ?_ ⟨_, _, FramedHom.isClassOf_mk _ _⟩)
  obtain ⟨l, g, r⟩ := x
  rcases g with ⟨p, s, t⟩ | s | s <;> exact ⟨_, _, FramedHom.isClassOf_mk _ _⟩

/-- **A word without closing minima has no closed component.** -/
theorem noCircles_of_noClose : ∀ {W : List (Slab sig)} {v : List Bool}
    (h : WordCat.IsPath v W []), NoClose (W.map evOfSlab) →
    (FramedHom.stacking.wordClass W h).NoCircles
  | [], _, h, _ => by obtain rfl := h; exact ⟨_, _, FramedHom.isClassOf_mk _ _⟩
  | ⟨l, g, r⟩ :: W, _, ⟨rfl, h⟩, hc => by
    have hW : NoClose (W.map evOfSlab) := by cases g <;> first | exact hc | exact hc.2
    refine FramedHom.stacking.noCircles_comp_of_mid_unique (noCircles_slabClass _)
      (noCircles_of_noClose h hW) fun α γ β β' hs hg hs' hg' => ?_
    obtain rfl : γ = [] := List.eq_nil_of_length_eq_zero (by simpa using hg.length_eq.2)
    obtain ⟨a, m, n, c, rfl, rfl, hla, hlc, hm⟩ :=
      (admits_slabClass_iff FramedHom.stacking ⟨l, g, r⟩).1 hs
    obtain ⟨a', m', n', c', e, rfl, hla', hlc', hm'⟩ :=
      (admits_slabClass_iff FramedHom.stacking ⟨l, g, r⟩).1 hs'
    obtain ⟨rfl, e'⟩ := List.append_inj e (hla.trans hla'.symm)
    have hml : m.length = m'.length :=
      (FramedHom.length_eq_of_genAdmits hm).1.trans (FramedHom.length_eq_of_genAdmits hm').1.symm
    obtain ⟨rfl, rfl⟩ := List.append_inj e' hml
    suffices n = n' by rw [this]
    cases g with
    | box g =>
      obtain ⟨p, s, t⟩ := g
      obtain ⟨x, y, rfl, rfl⟩ := hm
      obtain ⟨x', y', e', rfl⟩ := hm'
      simp only [List.cons.injEq, and_true] at e'
      rw [e'.1, e'.2]
    | cap s =>
      obtain ⟨x, -, rfl⟩ := hm
      obtain ⟨x', -, rfl⟩ := hm'
      rfl
    | cup s =>
      obtain ⟨x, rfl, rfl⟩ := hm
      obtain ⟨x', -, rfl⟩ := hm'
      obtain ⟨La, rfl, hl⟩ := FramedHom.exists_coloured a l hla
      obtain ⟨Lc, rfl, hr⟩ := FramedHom.exists_coloured c r hlc
      have hcol : ∀ y : Bool, (FramedHom.stacking.wordClass W h).Admits
          ((La ++ (y, s) :: (y, !s) :: Lc).map Prod.fst) ([] : List Bool) →
          La.length < (La ++ (y, s) :: (y, !s) :: Lc).length ∧
          ∃ k, mate (W.map evOfSlab) La.length = ins2 La.length k ∧
            (La ++ Lc)[k]?.map Prod.fst = some y := by
        intro y hy
        obtain ⟨w, hp, he⟩ := exists_slices_of_admits h
          (vb := La ++ (y, s) :: (y, !s) :: Lc) (by simp [Slab.tgt, Gen.cod, hl, hr]) hy
        have hV := (he ▸ valid_evs hp : Valid (W.map evOfSlab) _).mate
        have hl' : La.length < (La ++ (y, s) :: (y, !s) :: Lc).length := by simp
        have h0 : La.length < ((La ++ (y, s) :: (y, !s) :: Lc).map Prod.snd).length := by simp
        have hlt := hV.lt _ h0
        have hne := hV.ne h0
        have hne' : mate (W.map evOfSlab) La.length ≠ La.length + 1 := by
          have := hc.1
          simpa [← hl] using this
        obtain ⟨k, hk⟩ : ∃ k, mate (W.map evOfSlab) La.length = ins2 La.length k :=
          ⟨del2 La.length (mate (W.map evOfSlab) La.length), by
            unfold ins2 del2; split_ifs <;> omega⟩
        have e := (he ▸ fit_evs hp : Fit (mate (W.map evOfSlab)) _) _ hl'
        rw [hk, ← insert2_append, getElem?_insert2 (by simp)] at e
        exact ⟨hl', k, hk, by simpa [insert2_append] using e⟩
      obtain ⟨-, k, hk, e₁⟩ := hcol x (by simp at hg ⊢; exact hg)
      obtain ⟨-, k', hk', e₂⟩ := hcol x' (by simp at hg' ⊢; exact hg')
      obtain rfl : k = k' := by
        rw [hk] at hk'
        unfold ins2 at hk'
        split_ifs at hk' <;> omega
      obtain rfl : x = x' := Option.some_injective _ (e₁.symm.trans e₂)
      rfl

end Lyubashenko.Contraction
