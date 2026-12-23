import Canon.Other.Proofs.Lemmas.Braid.BlockCable.Successor
import Canon.Other.Proofs.Lemmas.Braid.Burau.Coloured
import Canon.Other.Proofs.Lemmas.Knot.Linking.Colour
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Alexander.Closure

/-!
# The coloured Burau matrix at the strands of colour one

Below a word, the row of a position whose colour is one has a single entry, in the column of the
same strand above: the product over the crossings where the strand goes under of the colour of
the strand over, to the sign. Over the positions of one component of a labelled closure these
products multiply to the colours to the linking numbers.

## Main results

* `Canon.BraidWord.burauMatrix_apply_of_labelThrough_eq_one`
* `Canon.BraidGroup.IsLabelledClosure.exists_prod_underWeight`
-/

noncomputable section

namespace Canon

namespace BraidWord

open BraidGroup Matrix

variable {n : ℕ} {A R : Type*} [CommGroup A] [CommRing R]

/-- For the strand below each position: the product over the crossings where it goes under of
the colour of the strand over, to the sign of the crossing. -/
def underWeight : BraidWord n → (Fin n → A) → Fin n → A
  | [], _ => 1
  | l :: w, T => fun p => underWeight w (labelBelow l T) p *
      Pi.mulSingle (M := fun _ => A) (bif l.2 then right l.1 else left l.1)
        (bif l.2 then T (right l.1) else (T (left l.1))⁻¹) (toPerm (ofWord w) p)

/-- The weights of colours one are one. -/
theorem underWeight_one : ∀ (w : BraidWord n), underWeight w (1 : Fin n → A) = 1
  | [] => rfl
  | (i, b) :: w => funext fun p => by
    have h : labelBelow (i, b) (1 : Fin n → A) = 1 := rfl
    rw [underWeight, h, underWeight_one w]
    cases b <;> simp

private theorem ite_mul_one_distrib (P : Prop) [Decidable P] (x y : A) :
    (if P then x * y else 1) = (if P then x else 1) * (if P then y else 1) := by
  split_ifs <;> simp

/-- At one crossing the row below of a strand of colour one has one entry. -/
theorem burauLetter_apply_of_eq_one (T : Fin n → Rˣ) (i : Fin (n - 1)) (b : Bool) {r : Fin n}
    (hr : labelBelow (i, b) T r = 1) :
    burauLetter T (i, b) r = Pi.single (Equiv.swap (left i) (right i) r)
      ((Pi.mulSingle (M := fun _ => Rˣ) (bif b then right i else left i)
        (bif b then T (right i) else (T (left i))⁻¹) r : Rˣ) : R) := by
  have hne := left_ne_right i
  funext q
  simp only [labelBelow, Function.comp_apply] at hr
  rcases em (r = left i) with rfl | h₁
  · cases b <;> simp_all [burauLetter, Pi.single_apply]
  rcases em (r = right i) with rfl | h₂
  · cases b <;> simp_all [burauLetter, Pi.single_apply]
  · cases b <;> simp_all [burauLetter, Pi.single_apply, Equiv.swap_apply_of_ne_of_ne]

/-- Below a word, the row of a strand of colour one has one entry, at the same strand above. -/
theorem burauMatrix_apply_of_labelThrough_eq_one : ∀ (w : BraidWord n) (T : Fin n → Rˣ)
    {p : Fin n},
    labelThrough w T p = 1 →
      burauMatrix w T p = Pi.single (toPerm (ofWord w) p) ((underWeight w T p : Rˣ) : R)
  | [], T, p, _ => by
    funext q
    simp [burauMatrix, underWeight, Matrix.one_apply, Pi.single_apply, eq_comm]
  | (i, b) :: w, T, p, hp => by
    rw [labelThrough] at hp
    have hr : labelBelow (i, b) T (toPerm (ofWord w) p) = 1 := by
      rwa [labelThrough_eq_comp_toPerm] at hp
    funext q
    rw [burauMatrix, Matrix.mul_apply,
      burauMatrix_apply_of_labelThrough_eq_one w _ hp, Finset.sum_eq_single (toPerm (ofWord w) p)
        (fun r _ h => by simp [Pi.single_eq_of_ne h]) (by simp),
      burauLetter_apply_of_eq_one T i b hr, Pi.single_eq_same, toPerm_ofWord_cons,
      Equiv.Perm.mul_apply, underWeight,
      Units.val_mul]
    simp [Pi.single_apply]

/-- The product of the weights of the strands with one label is the product, over the crossings
where such a strand goes under, of the colours of the strands over to the signs. -/
theorem prod_underWeight {κ : Type*} [DecidableEq κ] : ∀ (w : BraidWord n) (T : Fin n → A)
    (f : Fin n → κ) (j : κ),
    (∏ p, if f (toPerm (ofWord w) p) = j then underWeight w T p else 1) =
      ∏ c : Fin w.length,
        if f (topOf w c (if false = (w.get c).2 then right (w.get c).1 else left (w.get c).1)) = j
        then T (topOf w c (if true = (w.get c).2 then right (w.get c).1 else left (w.get c).1)) ^
          (if (w.get c).2 then (1 : ℤ) else -1)
        else 1
  | [], T, f, j => by simp [underWeight]
  | (i, b) :: w, T, f, j => by
    have htop : ∀ (c : ℕ) (p : Fin n), topOf ((i, b) :: w) (c + 1) p =
        Equiv.swap (left i) (right i) (topOf w c p) := fun c p => by
      cases b <;> simp [topOf, Equiv.Perm.inv_def]
    refine Eq.trans ?_ (Fin.prod_univ_succ (n := w.length) _).symm
    have hrec := prod_underWeight w (labelBelow (i, b) T) (f ∘ Equiv.swap (left i) (right i)) j
    simp only [Function.comp_apply] at hrec
    simp only [Fin.val_succ, htop, List.get_eq_getElem, List.getElem_cons_succ,
      Fin.val_zero, List.getElem_cons_zero, toPerm_ofWord_cons, Equiv.Perm.mul_apply, underWeight]
    rw [mul_comm, Finset.prod_congr rfl fun p _ =>
      ite_mul_one_distrib _ _ _, Finset.prod_mul_distrib]
    refine congrArg₂ (· * ·) ?_ ?_
    · exact hrec.trans rfl
    · refine (Equiv.prod_comp (toPerm (ofWord w))
        (fun r => if f (Equiv.swap (left i) (right i) r) = j then
          Pi.mulSingle (M := fun _ => A) (bif b then right i else left i)
            (bif b then T (right i) else (T (left i))⁻¹) r else 1)).trans ?_
      rw [Finset.prod_eq_single (bif b then right i else left i)
        (fun r _ h => by simp [Pi.mulSingle_eq_of_ne h]) (by simp)]
      cases b <;> simp [topOf]

end BraidWord

namespace BraidGroup

open BraidWord

variable {n : ℕ} {A : Type*} [CommGroup A] {F : SpatialFramedLink} {β : BraidGroup n}
  {f : Fin n → Fin F.numComponents}

private theorem prod_zpow_eq {ι : Type*} (s : Finset ι) (x : A) (e : ι → ℤ) :
    ∏ i ∈ s, x ^ e i = x ^ ∑ i ∈ s, e i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih => simp [ih, zpow_add]

/-- A labelled closure has a word on which the weights of the positions of a component multiply
to the product of the colours of the components to their entries of the linking matrix with it. -/
theorem IsLabelledClosure.exists_prod_underWeight (h : IsLabelledClosure β F f) :
    ∃ w : BraidWord n, ofWord w = β ∧ ∀ (j : Fin F.numComponents) (x : Fin F.numComponents → A),
      (∏ p, if f p = j then underWeight w (x ∘ f) p else 1) =
        ∏ U, x U ^ F.linkingMatrix U j := by
  classical
  have hperm : ∀ p, f (toPerm β p) = f p := fun p => (h.apply_eq_iff _ _).2 ⟨-1, by simp⟩
  obtain ⟨w, rfl, L, hg, strand, e, hs, hf, he⟩ := h
  refine ⟨w, rfl, fun j x => ?_⟩
  let V : w.closureDiagram.Visits L := ⟨hg, strand, hs.1, hs.2.1, fun c => (hs.2.2.1 c).1,
    fun c => (hs.2.2.1 c).2.1, fun c => (hs.2.2.1 c).2.2, hs.2.2.2.1, hs.2.2.2.2⟩
  have hlab : ∀ (c : Fin w.length) (b : Bool), f (topOf w c
      (if b = (w.get c).2 then right (w.get c).1 else left (w.get c).1)) = e (strand (c, b)).1 := by
    intro c b
    refine (e.eq_symm_apply.1 ?_).symm
    refine ((component_inSlot c b).symm.trans (hf.component_eq_slotTop hs
      (c, w.closureDiagram.inSlot c b))).trans ((congrArg (fun p => e.symm (f p))
        (slotTop_inSlot c b)).trans ?_)
    erw [slotPos_inSlot_eq_ite]
  obtain ⟨j, rfl⟩ := e.surjective j
  conv_lhs => enter [2, p]; rw [← hperm p]
  rw [BraidWord.prod_underWeight, ← e.prod_comp]
  refine Eq.trans ?_ (Finset.prod_congr rfl fun U _ => (congrArg (x (e U) ^ ·)
    ((he.linkingMatrix_eq U j).trans (V.linkingMatrix_eq_sum_sign U j))).symm)
  simp only [← prod_zpow_eq]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [Function.comp_apply, hlab, hlab]
  show _ = ∏ U, x (e U) ^ (if (strand (c, true)).1 = U ∧ (strand (c, false)).1 = j then
    (if (w.get c).2 then (1 : ℤ) else -1) else 0)
  generalize strand (c, true) = so, strand (c, false) = su
  generalize (if (w.get c).2 then (1 : ℤ) else -1) = ε
  rw [Finset.prod_eq_single so.1 (fun U _ hU => by simp [Ne.symm hU]) (by simp)]
  by_cases h2 : su.1 = j <;> simp [h2]

end BraidGroup

end Canon
