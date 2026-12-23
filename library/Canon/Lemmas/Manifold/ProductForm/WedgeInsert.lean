/-
Products of alternating maps with some arguments fixed in the kernel of the first factor.
-/
import Canon.Lemmas.Manifold.ProductForm.Slots
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-!
# The product with a factor that does not see the fixed arguments

If `a` vanishes when one of its arguments is among `w`, then fixing the arguments `w` last in
`a ∧ b` is fixing them last in `b`.

## Main results

* `Manifold.WedgeAlgebra.wedgeAt_cons_of_kills`: one argument, put first.
* `Manifold.WedgeAlgebra.wedgeAt_append_of_kills`: any number of arguments, put last.
-/

open Equiv Finset ContinuousAlternatingMap

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.WedgeAlgebra

variable {p q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **An argument which the first factor does not see** passes into the second. -/
theorem wedgeAt_cons_of_kills (a : E [⋀^Fin p]→L[ℝ] ℝ) (b : E [⋀^Fin (q + 1)]→L[ℝ] ℝ) (f : E)
    (ha : ∀ u i, u i = f → a u = 0) (x : Fin (p + q) → E) :
    wedgeAt a b (Fin.cons f x : Fin (p + q + 1) → E) =
      (-1 : ℝ) ^ p * wedgeAt a (b.curryLeft f) x := by
  let ext : Perm (Fin (p + q)) → Perm (Fin (p + q + 1)) := fun τ => Perm.decomposeFin.symm (0, τ)
  let σ : Fin (p + q + 1) × Perm (Fin (p + q)) → Perm (Fin (p + q + 1)) := fun x =>
    ext x.2 * x.1.cycleRange
  have ext0 : ∀ τ, ext τ 0 = 0 := fun τ => by simp [ext]
  have extS : ∀ τ i, ext τ (Fin.succ i) = Fin.succ (τ i) := fun τ i => by simp [ext]
  have hσj : ∀ j τ, σ (j, τ) j = 0 := fun j τ => by simp [σ, ext0]
  have hσs : ∀ j τ i, σ (j, τ) (j.succAbove i) = Fin.succ (τ i) := fun j τ i => by
    simp [σ, extS, Fin.cycleRange_succAbove]
  have hbij : Function.Bijective σ := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
    · rintro ⟨i, τ⟩ ⟨j, ρ⟩ h
      have hj : i = j := (σ (j, ρ)).injective (by rw [hσj j ρ, ← h, hσj i τ])
      subst hj
      have h1 : ext τ = ext ρ := mul_right_cancel h
      have h2 : ((0 : Fin (p + q + 1)), τ) = (0, ρ) := Perm.decomposeFin.symm.injective h1
      exact Prod.ext rfl (congrArg Prod.snd h2 :)
    · simp [Fintype.card_perm, Nat.factorial_succ]
  set v : Fin (p + q + 1) → E := Fin.cons f x
  have hv0 : ∀ j τ, v (σ (j, τ) j) = f := fun j τ => by rw [hσj]; rfl
  have hvs : ∀ j τ i, v (σ (j, τ) (j.succAbove i)) = x (τ i) := fun j τ i => by rw [hσs]; simp [v]
  have hsign : ∀ j τ, ((Perm.sign (σ (j, τ)) : ℤ) : ℝ) =
      ((Perm.sign τ : ℤ) : ℝ) * (-1 : ℝ) ^ (j : ℕ) := fun j τ => by
    simp [σ, ext, Fin.sign_cycleRange]
  set G : (Fin (p + (q + 1)) → E) → ℝ := fun u =>
    a (u ∘ Fin.castAdd (q + 1)) * b (u ∘ Fin.natAdd p)
  have hterm : ∀ (j : Fin (p + (q + 1))) (τ : Perm (Fin (p + q))),
      ((Perm.sign (σ (j, τ)) : ℤ) : ℝ) * G (v ∘ ⇑(σ (j, τ))) =
        if (j : ℕ) < p then 0 else (-1 : ℝ) ^ p * (((Perm.sign τ : ℤ) : ℝ) *
          (a (x ∘ ⇑τ ∘ Fin.castAdd q) * b.curryLeft f (x ∘ ⇑τ ∘ Fin.natAdd p))) := by
    intro j τ
    induction j using Fin.addCases with
    | left i =>
      rw [if_pos (by simp)]
      exact mul_eq_zero_of_right _ (mul_eq_zero_of_left (ha _ i (hv0 _ τ)) _)
    | right i =>
      rw [if_neg (by simp), hsign]
      have h1 : (v ∘ ⇑(σ (Fin.natAdd p i, τ))) ∘ Fin.castAdd (q + 1) =
          x ∘ ⇑τ ∘ Fin.castAdd q := funext fun k => by
        refine Eq.trans ?_ (hvs (Fin.natAdd p i) τ (Fin.castAdd q k))
        simp only [Function.comp_apply]
        refine congrArg (fun z => v (σ _ z)) ?_
        rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]
        ext; simp
      have h2 : (v ∘ ⇑(σ (Fin.natAdd p i, τ))) ∘ Fin.natAdd p =
          i.insertNth f (x ∘ ⇑τ ∘ Fin.natAdd p) := by
        funext k
        induction k using Fin.succAboveCases i with
        | x => rw [Fin.insertNth_apply_same]; exact hv0 _ τ
        | p k =>
          rw [Fin.insertNth_apply_succAbove]
          refine Eq.trans ?_ (hvs (Fin.natAdd p i) τ (Fin.natAdd p k))
          simp only [Function.comp_apply]
          refine congrArg (fun z => v (σ _ z)) (Fin.ext ?_)
          rcases lt_or_ge k.castSucc i with hk | hk
          · rw [Fin.succAbove_of_castSucc_lt _ _ hk,
              Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def] at hk ⊢; omega)]
            simp
          · rw [Fin.succAbove_of_le_castSucc _ _ hk,
              Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def] at hk ⊢; omega)]
            simp [Nat.add_assoc]
      have hii : (-1 : ℝ) ^ (i : ℕ) * (-1) ^ (i : ℕ) = 1 := by rw [← mul_pow]; norm_num
      simp only [G, h1, h2, map_insertNth, Fin.val_natAdd, pow_add]
      show _ = (-1 : ℝ) ^ p * (((Perm.sign τ : ℤ) : ℝ) * (_ * b (Matrix.vecCons f _)))
      linear_combination ((Perm.sign τ : ℤ) : ℝ) * (-1 : ℝ) ^ p *
        a (x ∘ ⇑τ ∘ Fin.castAdd q) * b (Matrix.vecCons f (x ∘ ⇑τ ∘ Fin.natAdd p)) *
        hii
  rw [wedgeAt_apply, wedgeAt_apply, smul_eq_mul, smul_eq_mul]
  show _ * (∑ s : Perm (Fin (p + q + 1)), ((Perm.sign s : ℤ) : ℝ) * G (v ∘ ⇑s)) = _
  rw [← Fintype.sum_bijective σ hbij (fun y => ((Perm.sign (σ y) : ℤ) : ℝ) * G (v ∘ ⇑(σ y))) _
    fun _ => rfl, Fintype.sum_prod_type]
  have hcount : ∑ j : Fin (p + (q + 1)), ∑ τ : Perm (Fin (p + q)),
      ((Perm.sign (σ (j, τ)) : ℤ) : ℝ) * G (v ∘ ⇑(σ (j, τ))) =
      (q + 1 : ℝ) * ((-1 : ℝ) ^ p *
        altSum (fun u => a (u ∘ Fin.castAdd q) * b.curryLeft f (u ∘ Fin.natAdd p)) x) := by
    simp only [hterm]
    rw [Fin.sum_univ_add, sum_eq_zero fun i _ => sum_eq_zero fun τ _ => if_pos (by simp), zero_add]
    simp only [Fin.val_natAdd, not_lt.2 (Nat.le_add_right p _), if_false, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, altSum, mul_sum, Function.comp_assoc]
    push_cast
    rfl
  refine (congrArg _ hcount).trans ?_
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-- An alternating map takes its last argument first up to the sign of a rotation. -/
theorem map_rotate {m : ℕ} (φ : E [⋀^Fin (m + 1)]→L[ℝ] ℝ) (f : E) (x : Fin m → E) :
    φ ((Fin.cons f x : Fin (m + 1) → E) ∘ finRotate (m + 1)) =
      (-1 : ℝ) ^ m * φ (Fin.cons f x) := by
  refine (φ.toAlternatingMap.map_perm _ _).trans ?_
  rw [sign_finRotate, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ]
  push_cast
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A family which ends in `w` is, after a rotation, the last vector followed by the others. -/
theorem cons_comp_finRotate {a n m : ℕ} (h : a + (n + 1) = m + 1) (h' : a + n = m)
    (v : Fin a → E) (w : Fin (n + 1) → E) :
    (Fin.cons (w (Fin.last n))
        (Sum.elim v (w ∘ Fin.castSucc) ∘ (appendSlots h').symm) : Fin (m + 1) → E) ∘
        finRotate (m + 1) = Sum.elim v w ∘ (appendSlots h).symm := by
  funext i
  obtain ⟨s, rfl⟩ := (appendSlots h).surjective i
  have hlast : ∀ j : Fin (m + 1), (j : ℕ) = m → j = Fin.last m := fun j hj => Fin.ext hj
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rcases s with b | b
  · have hb := b.isLt
    rw [show finRotate (m + 1) (appendSlots h (Sum.inl b)) =
        (appendSlots h' (Sum.inl b)).succ by
      ext; simp [Fin.val_add_one, appendSlots, Fin.ext_iff]; omega]
    simp
  · induction b using Fin.lastCases with
    | last =>
      rw [hlast (appendSlots h (Sum.inr (Fin.last n))) (by simp [appendSlots]; omega),
        finRotate_last]
      simp
    | cast b =>
      have hb := b.isLt
      rw [show finRotate (m + 1) (appendSlots h (Sum.inr b.castSucc)) =
          (appendSlots h' (Sum.inr b)).succ by
        ext; simp [Fin.val_add_one, appendSlots, Fin.ext_iff]; omega]
      simp

/-- **Arguments which the first factor does not see**, put last, pass into the second. -/
theorem wedgeAt_append_of_kills : ∀ {n : ℕ} (a : E [⋀^Fin p]→L[ℝ] ℝ)
    (b : E [⋀^Fin (q + n)]→L[ℝ] ℝ) (w : Fin n → E), (∀ u i j, u i = w j → a u = 0) →
    ∀ v : Fin (p + q) → E,
      wedgeAt a b (Sum.elim v w ∘ (appendSlots (Nat.add_assoc p q n)).symm) =
        wedgeAt a (insertSlots (ContinuousLinearMap.id ℝ E) (appendSlots rfl) w b) v
  | 0, a, b, w, _, v => by
    have hs : ∀ {k m : ℕ} (h : k + 0 = m) (z : Fin k → E) (i : Fin m),
        Sum.elim z w ((appendSlots h).symm i) = z (Fin.cast h.symm i) := by
      intro k m h z i
      rw [show (appendSlots h).symm i = Sum.inl (Fin.cast h.symm i) by
        rw [Equiv.symm_apply_eq]; ext; exact (Fin.val_castAdd 0 (Fin.cast h.symm i)).symm]
      rfl
    have hb : insertSlots (ContinuousLinearMap.id ℝ E) (appendSlots rfl) w b = b := by
      ext u
      rw [insertSlots_apply]
      exact congrArg b (funext fun i => hs rfl _ i)
    rw [hb]
    exact congrArg (wedgeAt a b) (funext fun i => hs _ v i)
  | n + 1, a, b, w, hw, v => by
    set f := w (Fin.last n)
    set w' := w ∘ Fin.castSucc
    have hb : insertSlots (ContinuousLinearMap.id ℝ E) (appendSlots rfl) w' (b.curryLeft f) =
        (-1 : ℝ) ^ (q + n) • insertSlots (ContinuousLinearMap.id ℝ E) (appendSlots rfl) w b := by
      ext u
      rw [ContinuousAlternatingMap.smul_apply, insertSlots_apply, insertSlots_apply, smul_eq_mul]
      show b (Fin.cons f _) = _
      refine Eq.trans ?_ (congrArg (fun z => (-1 : ℝ) ^ (q + n) * b z)
        (cons_comp_finRotate (n := n) (m := q + n) rfl rfl (ContinuousLinearMap.id ℝ E ∘ u) w))
      refine Eq.trans ?_ (congrArg ((-1 : ℝ) ^ (q + n) * ·) (map_rotate (m := q + n)
        (show E [⋀^Fin (q + n + 1)]→L[ℝ] ℝ from b) f _)).symm
      rw [← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]
    refine (congrArg (show E [⋀^Fin (p + (q + n) + 1)]→L[ℝ] ℝ from
      wedgeAt (p := p) (q := q + (n + 1)) a b)
      (cons_comp_finRotate (n := n) (m := p + (q + n))
      (Nat.add_assoc p q (n + 1)) (Nat.add_assoc p q n) v w).symm).trans ?_
    refine (map_rotate (m := p + (q + n))
      (show E [⋀^Fin (p + (q + n) + 1)]→L[ℝ] ℝ from
      wedgeAt (p := p) (q := q + (n + 1)) a b) f _).trans ?_
    rw [wedgeAt_cons_of_kills (q := q + n) a b f (fun u i hu => hw u i _ hu),
      wedgeAt_append_of_kills a (b.curryLeft f) w' (fun u i j hu => hw u i _ hu) v, hb,
      congrArg (fun T : E [⋀^Fin (p + q)]→L[ℝ] ℝ => T v) (wedgeAt_smul_right _ a _),
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
      Even.neg_one_pow ⟨p + q + n, by omega⟩, one_mul]

end Manifold.WedgeAlgebra
