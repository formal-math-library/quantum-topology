import Canon.Other.Proofs.Lemmas.Algebra.NilHeckeDecomposition
import Canon.Other.Proofs.Lemmas.Algebra.NilHeckeSandwich
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset

/-!
# Two blocks of strands split into copies of the idempotent of all strands

In a nilHecke algebra on `a + b` strands the product of the idempotents of the first `a` and of
the last `b` strands is a sum of `(a + b).choose a` orthogonal copies of the idempotent of all
strands, one for each set of `b` exponents below `a + b`: the exponents of the set sit on the last
strands, those of the complement on the first, and the sandwich between two longest words pairs
them by a sign.

## Main statements

* `Canon.NilHeckeRelations.exists_blockSplitting`
-/

namespace Canon

open Finset

variable {A : Type*} [Ring A]

namespace NilHeckeRelations

variable {n : ℕ} {t x : ℕ → A}

/-- The relations on the strands after the first `a`. -/
lemma shiftBy {a b : ℕ} (h : NilHeckeRelations (a + b) t x) :
    NilHeckeRelations b (fun p => t (a + p)) (fun p => x (a + p)) where
  sq i hi := h.sq _ (by omega)
  braid i hi := h.braid (a + i) (by omega)
  far i j hij hj := h.far _ _ (by omega) (by omega)
  dots i j hi hj := h.dots _ _ (by omega) (by omega)
  dot_far i j hi hj hne hne' := h.dot_far _ _ (by omega) (by omega) (by omega) (by omega)
  dot_cross i hi := h.dot_cross (a + i) (by omega)
  cross_dot i hi := h.cross_dot (a + i) (by omega)

/-- The idempotent of the first strands is absorbed by the longest word on more strands. -/
lemma longestWord_staircase_absorb (h : NilHeckeRelations n t x) :
    ∀ {m : ℕ}, m ≤ n → longestWord t m * staircase x m * longestWord t n = longestWord t n := by
  intro m hm
  induction n, hm using Nat.le_induction with
  | base => exact h.longestWord_staircase_longestWord
  | succ n _ ih =>
    conv_lhs => arg 2; rw [← h.staircase_longestWord_succ]
    rw [← mul_assoc, ← mul_assoc, ih (h.mono n.le_succ), h.staircase_longestWord_succ]

/-- The idempotent of the last strands is absorbed by the longest word on all strands. -/
lemma shift_longestWord_staircase_absorb : ∀ {a b : ℕ} {t x : ℕ → A},
    NilHeckeRelations (a + b) t x →
      longestWord (fun p => t (a + p)) b * staircase (fun p => x (a + p)) b *
          longestWord t (a + b) = longestWord t (a + b) ∧
      longestWord t (a + b) * staircase (fun p => x (a + p)) b *
          longestWord (fun p => t (a + p)) b = longestWord t (a + b)
  | 0, b, t, x, h => by
    simp only [Nat.zero_add] at h ⊢
    exact ⟨h.longestWord_staircase_longestWord, h.longestWord_staircase_longestWord⟩
  | a + 1, b, t, x, h => by
    rw [show a + 1 + b = a + b + 1 by omega] at h ⊢
    obtain ⟨h₁, h₂⟩ := shift_longestWord_staircase_absorb h.shift
    simp only [show ∀ p, a + 1 + p = a + p + 1 by omega]
    constructor
    · conv_lhs => arg 2; rw [← h.shift_longestWord_staircase_longestWord]
      rw [← mul_assoc, ← mul_assoc, h₁, h.shift_longestWord_staircase_longestWord]
    · conv_lhs => arg 1; arg 1; rw [← h.longestWord_staircase_longestWord_shift]
      rw [mul_assoc, mul_assoc, ← mul_assoc (longestWord (fun p => t (p + 1)) (a + b)), h₂,
        h.longestWord_staircase_longestWord_shift]

/-- A monomial splits along two blocks of strands. -/
lemma dotMonomial_add (x : ℕ → A) (e : ℕ → ℕ) (a : ℕ) : ∀ b : ℕ,
    dotMonomial x (a + b) e =
      dotMonomial x a e * dotMonomial (fun p => x (a + p)) b fun p => e (a + p)
  | 0 => (mul_one _).symm
  | b + 1 => by
    rw [← Nat.add_assoc, dotMonomial, dotMonomial_add x e a b, dotMonomial, mul_assoc]

/-- The longest word on the first `a` strands is a combination of monomials on the other `b`
strands with exponents below `a + b`, times the longest word on all strands, times anything. -/
lemma longestWord_mem_closure {a : ℕ} : ∀ {b : ℕ}, NilHeckeRelations (a + b) t x →
    longestWord t a ∈ AddSubgroup.closure {y | ∃ g : ℕ → ℕ, (∀ j < b, g j < a + b) ∧ ∃ z,
      y = dotMonomial (fun p => x (a + p)) b g * longestWord t (a + b) * z}
  | 0, _ => AddSubgroup.subset_closure ⟨0, by omega, 1, by simp [dotMonomial]⟩
  | b + 1, h => by
    refine (AddSubgroup.closure_le _).2 ?_
      (longestWord_mem_closure (h.mono (show a + b ≤ a + (b + 1) by omega)))
    rintro _ ⟨g, hg, z, rfl⟩
    rw [h.longestWord_eq_sum (n := a + b), mul_sum, sum_mul]
    refine sum_mem fun r hr => AddSubgroup.subset_closure
      ⟨Function.update g b r, fun j hj => ?_, (-1) ^ r * elementaryWord x (a + b) (a + b - r) * z,
        ?_⟩
    · rw [mem_range] at hr
      rcases eq_or_ne j b with rfl | hne
      · rw [Function.update_self]; omega
      · rw [Function.update_of_ne hne]; have := hg j (by omega); omega
    · rw [dotMonomial, dotMonomial_congr _ (e := Function.update g b r) (e' := g) fun j hj =>
        Function.update_of_ne hj.ne _ _, Function.update_self, neg_pow,
        ((Commute.neg_one_left (x (a + b) ^ r)).pow_left r).eq, ← Nat.add_assoc]
      have hc : ∀ c : A, Commute ((-1) ^ r) c := fun c => (Commute.neg_one_left c).pow_left r
      simp only [mul_assoc, (hc _).left_comm]

/-- The product of the idempotents, staircase first, of two neighbouring blocks of `a` and `b`
strands splits into `(a + b).choose a` copies of that of all strands. -/
theorem exists_blockSplitting {a b : ℕ} (h : NilHeckeRelations (a + b) t x) :
    let g := staircase x a * longestWord t a *
      (staircase (fun p => x (a + p)) b * longestWord (fun p => t (a + p)) b)
    let e := staircase x (a + b) * longestWord t (a + b)
    ∃ u v : {T : Finset (Fin (a + b)) // T.card = b} → A,
      (∀ T, g * u T = u T ∧ u T * e = u T ∧ e * v T = v T ∧ v T * g = v T) ∧
      (∀ S T, v S * u T = if S = T then e else 0) ∧ ∑ T, u T * v T = g := by
  intro g' e'
  classical
  set g := nilHeckeIdempotent t x a *
    nilHeckeIdempotent (fun p => t (a + p)) (fun p => x (a + p)) b
  set e := nilHeckeIdempotent t x (a + b)
  set t' : ℕ → A := fun p => t (a + p)
  set x' : ℕ → A := fun p => x (a + p)
  have ha : NilHeckeRelations a t x := h.mono (by omega)
  have hb : NilHeckeRelations b t' x' := h.shiftBy
  set L := longestWord t (a + b)
  set La := longestWord t a
  set Lb := longestWord t' b
  set da := staircase x a
  set db := staircase x' b
  set dN := staircase x (a + b)
  have hda : dotMonomial x a (fun j => a - 1 - j) = da := ha.dotMonomial_staircase le_rfl
  have hdb : dotMonomial x' b (fun j => b - 1 - j) = db := hb.dotMonomial_staircase le_rfl
  have htt : ∀ q, q + 1 < b → Commute (t' q) La := fun q hq => semiconjBy_longestWord fun p hp =>
    (h.far p (a + q) (by omega) (by omega)).symm
  have hLL : Commute La Lb := semiconjBy_longestWord fun q hq => (htt q hq).symm
  have hLaMb : ∀ f, Commute La (dotMonomial x' b f) := fun f => commute_dotMonomial fun q hq _ =>
    (semiconjBy_longestWord fun p hp =>
      (h.dot_far p (a + q) (by omega) (by omega) (by omega) (by omega)).symm :
        Commute (x' q) La).symm
  have hLbMa : ∀ f, Commute Lb (dotMonomial x a f) := fun f => commute_dotMonomial fun p hp _ =>
    (semiconjBy_longestWord fun q hq =>
      (h.dot_far (a + q) p (by omega) (by omega) (by omega) (by omega)).symm :
        Commute (x p) Lb).symm
  have hMM : ∀ f f', Commute (dotMonomial x a f) (dotMonomial x' b f') := fun f f' =>
    commute_dotMonomial fun q hq _ => ((commute_dotMonomial fun p hp _ =>
      h.dots (a + q) p (by omega) (by omega)) : Commute (x' q) _).symm
  have hLadb : Commute La db := hdb ▸ hLaMb _
  have hLbda : Commute Lb da := hda ▸ hLbMa _
  have hdd : Commute da db := by rw [← hda, ← hdb]; exact hMM _ _
  have hA : Commute (La * da) (Lb * db) :=
    (hLL.mul_right hLadb).mul_left (hLbda.symm.mul_right hdd)
  have hAMb : ∀ f, Commute (La * da) (Lb * dotMonomial x' b f) := fun f =>
    (hLL.mul_right (hLaMb f)).mul_left (hLbda.symm.mul_right (hda ▸ hMM _ f))
  have hBMa : ∀ f, Commute (db * Lb) (dotMonomial x a f) := fun f =>
    (hdb ▸ (hMM f _).symm).mul_left (hLbMa f)
  have hdbA : Commute (La * da) (db * Lb) :=
    (hLadb.mul_right hLL).mul_left (hdd.mul_right hLbda.symm)
  have hLaL : La * da * L = L := h.longestWord_staircase_absorb (Nat.le_add_right a b)
  have hLbL : Lb * db * L = L := (h.shift_longestWord_staircase_absorb).1
  have hLLb : L * db * Lb = L := (h.shift_longestWord_staircase_absorb).2
  have hL : L * dN * L = L := h.longestWord_staircase_longestWord
  have hLa : La * da * La = La := ha.longestWord_staircase_longestWord
  have hLb : Lb * db * Lb = Lb := hb.longestWord_staircase_longestWord
  let nu (T : {T : Finset (Fin (a + b)) // T.card = b}) (j : ℕ) : ℕ :=
    if hj : j < b then (T.1.orderEmbOfFin T.2 ⟨j, hj⟩ : ℕ) else 0
  have hco : ∀ T : {T : Finset (Fin (a + b)) // T.card = b}, T.1ᶜ.card = a := fun T => by
    rw [card_compl, Fintype.card_fin, T.2]; omega
  let mu (T : {T : Finset (Fin (a + b)) // T.card = b}) (j : ℕ) : ℕ :=
    if hj : j < a then (T.1ᶜ.orderEmbOfFin (hco T) ⟨j, hj⟩ : ℕ) else 0
  let u T := Lb * dotMonomial x' b (nu T) * (L * dN)
  let v T := L * dotMonomial x a (mu T) * (La * da) * db
  have huL : ∀ T, u T * L = Lb * dotMonomial x' b (nu T) * L := fun T => by
    simp only [u, mul_assoc] at hL ⊢
    rw [hL]
  have hgu : ∀ T, g * u T = u T := fun T => by
    show La * da * (Lb * db) * (Lb * dotMonomial x' b (nu T) * (L * dN)) = _
    rw [mul_assoc (La * da), ← mul_assoc (Lb * db), ← mul_assoc (Lb * db), hLb, ← mul_assoc,
      (hAMb _).eq, mul_assoc, ← mul_assoc (La * da), hLaL]
  have hue : ∀ T, u T * e = u T := fun T => by
    show u T * (L * dN) = u T
    rw [← mul_assoc, huL, mul_assoc]
  have hev : ∀ T, e * v T = v T := fun T => by
    show L * dN * v T = v T
    simp only [v, ← mul_assoc, hL]
  have hvg : ∀ T, v T * g = v T := fun T => by
    have e1 : La * da * db * (La * da * (Lb * db)) = db * Lb * (La * da) * db := by
      calc La * da * db * (La * da * (Lb * db))
          = La * da * (db * (Lb * db) * (La * da)) := by
            rw [hA.eq]; simp only [mul_assoc]
        _ = (La * da) * (db * Lb) * (db * (La * da)) := by simp only [mul_assoc]
        _ = db * Lb * (La * da) * (La * da * db) := by
            rw [hdbA.eq, ← (hLadb.mul_left hdd).eq]
        _ = db * Lb * (La * da * La * da) * db := by simp only [mul_assoc]
        _ = db * Lb * (La * da) * db := by rw [hLa]
    show L * dotMonomial x a (mu T) * (La * da) * db * (La * da * (Lb * db)) = _
    rw [show L * dotMonomial x a (mu T) * (La * da) * db * (La * da * (Lb * db)) =
        L * dotMonomial x a (mu T) * (La * da * db * (La * da * (Lb * db))) by
          simp only [mul_assoc], e1,
      show L * dotMonomial x a (mu T) * (db * Lb * (La * da) * db) =
        L * (dotMonomial x a (mu T) * (db * Lb)) * (La * da) * db by simp only [mul_assoc],
      ← (hBMa _).eq, ← mul_assoc L, ← mul_assoc L, hLLb]
  let ex (S T : {T : Finset (Fin (a + b)) // T.card = b}) (j : ℕ) : ℕ :=
    if j < a then mu S j else nu T (j - a)
  have hvu : ∀ S T, v S * u T = L * dotMonomial x (a + b) (ex S T) * L * dN := by
    intro S T
    have hex : dotMonomial x (a + b) (ex S T) =
        dotMonomial x a (mu S) * dotMonomial x' b (nu T) := by
      rw [dotMonomial_add, dotMonomial_congr x (e := ex S T) (e' := mu S) fun j hj => if_pos hj,
        dotMonomial_congr _ (e := fun p => ex S T (a + p)) (e' := nu T) fun j hj => by
          simp [ex]]
    calc v S * u T = L * dotMonomial x a (mu S) *
          ((La * da) * (db * Lb) * dotMonomial x' b (nu T) * (L * dN)) := by
          simp only [u, v, mul_assoc]
      _ = L * dotMonomial x a (mu S) *
          ((db * Lb) * (La * da) * dotMonomial x' b (nu T) * (L * dN)) := by rw [hdbA.eq]
      _ = L * (dotMonomial x a (mu S) * (db * Lb)) *
          ((La * da) * dotMonomial x' b (nu T) * (L * dN)) := by simp only [mul_assoc]
      _ = L * dotMonomial x a (mu S) * (dotMonomial x' b (nu T) * ((La * da) * L) * dN) := by
          rw [← (hBMa _).eq, ← mul_assoc L, ← mul_assoc L, hLLb,
            ((hLaMb (nu T)).mul_left (hda ▸ hMM _ (nu T))).eq]
          simp only [mul_assoc]
      _ = L * dotMonomial x (a + b) (ex S T) * L * dN := by
          rw [hLaL, hex]; simp only [mul_assoc]
  have hdiag : ∀ T, ∃ c : ℤˣ, v T * u T = (c : ℤ) • e := by
    intro T
    let f : Fin (a + b) → Fin (a + b) :=
      Fin.append (T.1ᶜ.orderEmbOfFin (hco T)) (T.1.orderEmbOfFin T.2)
    have hf : Function.Injective f := by
      refine Fin.append_injective_iff.2 ⟨(T.1ᶜ.orderEmbOfFin _).injective,
        (T.1.orderEmbOfFin _).injective, fun i j hij => ?_⟩
      have h1 := T.1ᶜ.orderEmbOfFin_mem (hco T) i
      rw [hij, mem_compl] at h1
      exact h1 (T.1.orderEmbOfFin_mem T.2 j)
    obtain ⟨c, hc⟩ := h.longestWord_dotMonomial_of_perm
      (Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩) (e := ex T T) fun j => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · show ex T T _ = (f _ : ℕ)
          simp [ex, mu, f]
        · show ex T T _ = (f _ : ℕ)
          simp [ex, nu, f]
    exact ⟨c, by rw [hvu, hc, smul_mul_assoc]; rfl⟩
  have hoff : ∀ S T, S ≠ T → v S * u T = 0 := by
    intro S T hne
    obtain ⟨y, hyT, hyS⟩ := not_subset.1 fun hsub : T.1 ⊆ S.1 =>
      hne (Subtype.ext (eq_of_subset_of_card_le hsub (by rw [S.2, T.2])).symm)
    obtain ⟨j, hj⟩ : y ∈ Set.range (T.1.orderEmbOfFin T.2) := by simpa using hyT
    obtain ⟨i, hi⟩ : y ∈ Set.range (S.1ᶜ.orderEmbOfFin (hco S)) := by simpa using hyS
    rw [hvu, h.longestWord_dotMonomial_eq_zero_of_eq (a := Fin.castAdd b i)
      (b := Fin.natAdd a j) (Fin.lt_def.2 (by simp; omega))
      (by simp [ex, mu, nu, hi, hj]), zero_mul]
  choose c hc using hdiag
  have horth : ∀ S T, (c S : ℤ) • v S * u T = if S = T then e else 0 := by
    intro S T
    rw [smul_mul_assoc]
    split_ifs with hST
    · subst hST
      rw [hc, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    · rw [hoff S T hST, smul_zero]
  suffices hsum : ∑ T, u T * ((c T : ℤ) • v T) = g by
    have hg₀ : g = La * Lb * (da * db) := by
      show La * da * (Lb * db) = _
      rw [mul_assoc, ← mul_assoc da, ← hLbda.eq]
      simp only [mul_assoc]
    have hg₁ : g' = da * db * (La * Lb) := by
      show da * La * (db * Lb) = _
      rw [mul_assoc, ← mul_assoc La db, hLadb.eq]
      simp only [mul_assoc]
    refine ⟨fun T => da * db * u T * L, fun T => dN * ((c T : ℤ) • v T) * (La * Lb),
      fun T => ⟨?_, ?_, ?_, ?_⟩, fun S T => ?_, ?_⟩
    · calc g' * (da * db * u T * L) = da * db * (g * u T) * L := by
            rw [hg₁, hg₀]; simp only [mul_assoc]
        _ = _ := by rw [hgu]
    · show da * db * u T * L * (dN * L) = _
      rw [mul_assoc _ L, ← mul_assoc L, hL]
    · show dN * L * (dN * ((c T : ℤ) • v T) * (La * Lb)) = _
      calc dN * L * (dN * ((c T : ℤ) • v T) * (La * Lb))
          = dN * (e * ((c T : ℤ) • v T)) * (La * Lb) := by
            show _ = dN * (L * dN * _) * _
            simp only [mul_assoc]
        _ = _ := by rw [mul_smul_comm, hev]
    · calc dN * ((c T : ℤ) • v T) * (La * Lb) * g'
          = dN * ((c T : ℤ) • v T * g) * (La * Lb) := by rw [hg₁, hg₀]; simp only [mul_assoc]
        _ = _ := by rw [smul_mul_assoc, hvg]
    · calc dN * ((c S : ℤ) • v S) * (La * Lb) * (da * db * u T * L)
          = dN * ((c S : ℤ) • v S * g * u T) * L := by rw [hg₀]; simp only [mul_assoc]
        _ = dN * ((c S : ℤ) • v S * u T) * L := by rw [mul_assoc _ g, hgu]
        _ = if S = T then dN * L else 0 := by
            rw [horth]
            split_ifs
            · show dN * (L * dN) * L = _
              rw [mul_assoc, hL]
            · simp
    · calc ∑ T, da * db * u T * L * (dN * ((c T : ℤ) • v T) * (La * Lb))
          = ∑ T, da * db * (u T * e * ((c T : ℤ) • v T)) * (La * Lb) :=
            sum_congr rfl fun T _ => by
              show _ = da * db * (u T * (L * dN) * _) * _
              simp only [mul_assoc]
        _ = da * db * (∑ T, u T * ((c T : ℤ) • v T)) * (La * Lb) := by
            simp only [hue, mul_sum, sum_mul]
        _ = da * db * (La * Lb) * (da * db * (La * Lb)) := by
            rw [hsum, hg₀]; simp only [mul_assoc]
        _ = da * db * (g * (La * Lb)) := by rw [hg₀]; simp only [mul_assoc]
        _ = g' := by
            rw [hg₁]
            refine congrArg _ ?_
            show La * da * (Lb * db) * (La * Lb) = _
            rw [hLL.eq, mul_assoc, ← mul_assoc (Lb * db), hLb, ← hLL.eq, ← mul_assoc, hLa]
  set P := ∑ T, u T * ((c T : ℤ) • v T) with hP
  have hPu : ∀ T, P * u T = u T := fun T => by
    simp only [hP, sum_mul, mul_assoc, horth]
    simp [hue]
  have hPg : P * g = P := by
    simp only [hP, sum_mul, mul_assoc, smul_mul_assoc, hvg]
  have hterm : ∀ q : ℕ → ℕ, (∀ j < b, q j < a + b) →
      P * (Lb * dotMonomial x' b q * L) = Lb * dotMonomial x' b q * L := by
    intro q hq
    let f : Fin b → Fin (a + b) := fun j => ⟨q j, hq j j.isLt⟩
    have hsand : Lb * dotMonomial x' b q * L = Lb * dotMonomial x' b q * Lb * (db * L) := by
      conv_lhs => arg 2; rw [← hLbL]
      simp only [mul_assoc]
    by_cases hf : Function.Injective f
    · let T : {T : Finset (Fin (a + b)) // T.card = b} :=
        ⟨univ.map ⟨f, hf⟩, by simp⟩
      have hmem : ∀ j, ∃ i, T.1.orderEmbOfFin T.2 i = f j := fun j => by
        have : f j ∈ Set.range (T.1.orderEmbOfFin T.2) := by simp [T]
        exact this
      choose σ hσ using hmem
      have hσi : Function.Injective σ := fun i j hij => hf (by rw [← hσ i, ← hσ j, hij])
      have hperm := hb.longestWord_dotMonomial_comp_perm
        (Equiv.ofBijective σ ⟨hσi, Finite.surjective_of_injective hσi⟩) (e := nu T) (e' := q)
        fun j => by
          show q j = nu T (σ j)
          simp [nu, hσ, f]
      have hs : Lb * dotMonomial x' b q * L = ((Equiv.Perm.sign (Equiv.ofBijective σ
          ⟨hσi, Finite.surjective_of_injective hσi⟩) : ℤˣ) : ℤ) • (u T * L) := by
        rw [hsand, hperm, huL, smul_mul_assoc, mul_assoc _ Lb, ← mul_assoc Lb db, hLbL]
      rw [hs, mul_smul_comm, ← mul_assoc, hPu]
    · obtain ⟨i, j, hij, hne⟩ : ∃ i j, f i = f j ∧ i < j := by
        simp only [Function.Injective, not_forall] at hf
        obtain ⟨i, j, hij, hne⟩ := hf
        rcases lt_or_gt_of_ne hne with hlt | hgt
        exacts [⟨i, j, hij, hlt⟩, ⟨j, i, hij.symm, hgt⟩]
      rw [hsand, hb.longestWord_dotMonomial_eq_zero_of_eq hne (congrArg Fin.val hij), zero_mul,
        mul_zero]
  have hcl : ∀ y ∈ AddSubgroup.closure {y | ∃ q : ℕ → ℕ, (∀ j < b, q j < a + b) ∧ ∃ z,
      y = dotMonomial x' b q * L * z}, ∀ z, P * (Lb * (y * z)) = Lb * (y * z) := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨q, hq, z', rfl⟩ := hy
      intro z
      have := congrArg (· * (z' * z)) (hterm q hq)
      simpa only [mul_assoc] using this
    | zero => simp
    | add y y' _ _ hy hy' => intro z; simp [add_mul, mul_add, hy, hy']
    | neg y _ hy => intro z; simp [neg_mul, mul_neg, hy]
  have hg : g = Lb * (La * (da * db)) := by
    show La * da * (Lb * db) = _
    rw [← mul_assoc (La * da), mul_assoc La da Lb, ← hLbda.eq, ← mul_assoc La, hLL.eq]
    simp only [mul_assoc]
  rw [← hPg, hg]
  exact hcl La (longestWord_mem_closure h) (da * db)

end NilHeckeRelations

end Canon
