/-
The graphical vectors of quantum `sl₂` in the coordinates of words: invariance.
-/
import Canon.Skein.Spider.TemperleyLieb
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Graphical vectors in word coordinates

Let `k` be a field and `q` a unit of `k`. A word is a function `f : Fin m → Fin 2`; the letter `0`
has weight `1` and the letter `1` has weight `-1`. On the functions on words the operators

* `raiseOp q m`, `(E c)(g) = ∑_{i, g i = 0} q ^ (weight of the letters before i) c(g with 1 at i)`,
* `lowerOp q m`, `(F c)(g) = ∑_{i, g i = 1} q ^ (-weight of the letters after i) c(g with 0 at i)`

are the generators `E` and `F` of quantum `sl₂` on the `m`-th tensor power of the two-dimensional
module, for the coproduct `Δ E = E ⊗ 1 + K ⊗ E`, `Δ F = F ⊗ K⁻¹ + 1 ⊗ F`, in the coordinates of
the product basis.

For a crossingless matching `a` of the `m` positions, `arcCoeff q a` is the function on words that
is the product over the arcs `i < a i` of `cupCoeff q (f i) (f (a i))`, where `cupCoeff q` is `1`
at `(0, 1)`, `-q` at `(1, 0)` and `0` at the two other pairs.

## Main results

* `QuantumSl2.WordModel.raiseOp_arcCoeff`, `QuantumSl2.WordModel.lowerOp_arcCoeff`: both operators
  kill `arcCoeff q a`.
* `QuantumSl2.WordModel.totalWeight_eq_zero_of_arcCoeff_ne_zero`: `arcCoeff q a` lives on the
  words of weight zero.
-/

namespace QuantumSl2

namespace WordModel

variable {k : Type*} [Field k] (q : kˣ)

/-- The weight of a letter: `1` for the letter `0`, `-1` for the letter `1`. -/
def letterWeight (x : Fin 2) : ℤ := if x = 0 then 1 else -1

/-- The power `q ^ c` of the unit `q`, as an element of the field. -/
def qpow (c : ℤ) : k := ((q ^ c : kˣ) : k)

theorem qpow_add (c d : ℤ) : qpow q (c + d) = qpow q c * qpow q d := by
  rw [qpow, qpow, qpow, zpow_add, Units.val_mul]

theorem qpow_zero : qpow q 0 = 1 := by
  rw [qpow, zpow_zero, Units.val_one]

theorem qpow_one : qpow q 1 = (q : k) := by
  rw [qpow, zpow_one]

theorem qpow_ne_zero (c : ℤ) : qpow q c ≠ 0 :=
  Units.ne_zero _

/-- The total weight of the letters of the word `f` before the position `i`. -/
def prefixWeight {m : ℕ} (f : Fin m → Fin 2) (i : Fin m) : ℤ :=
  ∑ j, if j < i then letterWeight (f j) else 0

/-- The total weight of the letters of the word `f` after the position `i`. -/
def suffixWeight {m : ℕ} (f : Fin m → Fin 2) (i : Fin m) : ℤ :=
  ∑ j, if i < j then letterWeight (f j) else 0

/-- The weight of a word: the sum of the weights of its letters. -/
def totalWeight {m : ℕ} (f : Fin m → Fin 2) : ℤ := ∑ j, letterWeight (f j)

/-- The coordinates of the invariant vector of the tensor square of the two-dimensional module,
for the coproduct `Δ E = E ⊗ 1 + K ⊗ E`: `1` at `(0, 1)`, `-q` at `(1, 0)`, and `0` elsewhere. -/
def cupCoeff (x y : Fin 2) : k :=
  if x = 0 ∧ y = 1 then 1 else if x = 1 ∧ y = 0 then -(q : k) else 0

theorem cupCoeff_zero_one : cupCoeff q 0 1 = 1 := by
  simp [cupCoeff]

theorem cupCoeff_one_zero : cupCoeff q 1 0 = -(q : k) := by
  simp [cupCoeff]

theorem cupCoeff_self (x : Fin 2) : cupCoeff q x x = 0 := by
  fin_cases x <;> simp [cupCoeff]

section Cancel

variable {m : ℕ} (a : Spider.CrossinglessMatching m)

/-- The graphical vector of the matching `a` in word coordinates: the product over the arcs
`i < a i` of `cupCoeff q (f i) (f (a i))`. -/
def arcCoeff (f : Fin m → Fin 2) : k :=
  ∏ i, if i < a.partner i then cupCoeff q (f i) (f (a.partner i)) else 1

/-- The same product without the arc that starts at `l`. -/
def restCoeff (l : Fin m) (f : Fin m → Fin 2) : k :=
  ∏ j ∈ Finset.univ.erase l, if j < a.partner j then cupCoeff q (f j) (f (a.partner j)) else 1

theorem arcCoeff_eq_mul_restCoeff {l : Fin m} (hl : l < a.partner l) (f : Fin m → Fin 2) :
    arcCoeff q a f = cupCoeff q (f l) (f (a.partner l)) * restCoeff q a l f := by
  rw [arcCoeff, restCoeff, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), if_pos hl]

theorem restCoeff_comp_swap {l : Fin m} (hl : l < a.partner l) (f : Fin m → Fin 2) :
    restCoeff q a l (f ∘ Equiv.swap l (a.partner l)) = restCoeff q a l f := by
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjl : j ≠ l := (Finset.mem_erase.1 hj).1
  split_ifs with h
  · have h1 : j ≠ a.partner l := fun e => by
      rw [e, a.involutive l] at h
      exact lt_asymm h hl
    have h2 : a.partner j ≠ l := fun e => h1 (by rw [← e, a.involutive j])
    have h3 : a.partner j ≠ a.partner l := fun e => hjl (a.involutive.injective e)
    simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hjl h1,
      Equiv.swap_apply_of_ne_of_ne h2 h3]
  · rfl

theorem ne_of_restCoeff_ne_zero {l : Fin m} {f : Fin m → Fin 2}
    (h : restCoeff q a l f ≠ 0) {j : Fin m} (hjl : j ≠ l) (hj : j < a.partner j) :
    f j ≠ f (a.partner j) := by
  intro e
  refine h (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hjl, Finset.mem_univ j⟩) ?_)
  rw [if_pos hj, e, cupCoeff_self]

/-- No arc crosses the arc from `l` to `a l`: the points strictly under it are matched among
themselves. -/
theorem partner_mem_Ioo {l j : Fin m} (h : l < j ∧ j < a.partner l) :
    l < a.partner j ∧ a.partner j < a.partner l := by
  constructor
  · by_contra hc
    have hne : a.partner j ≠ l := fun e => by
      have e' := congrArg a.partner e
      rw [a.involutive j] at e'
      exact ne_of_lt h.2 e'
    exact a.noncrossing (a.partner j) l ⟨lt_of_le_of_ne (not_lt.1 hc) hne,
      by rw [a.involutive j]; exact h.1, by rw [a.involutive j]; exact h.2⟩
  · by_contra hc
    have hne : a.partner l ≠ a.partner j := fun e => ne_of_lt h.1 (a.involutive.injective e)
    exact a.noncrossing l j ⟨h.1, h.2, lt_of_le_of_ne (not_lt.1 hc) hne⟩

theorem letterWeight_add_of_ne {x y : Fin 2} (h : x ≠ y) : letterWeight x + letterWeight y = 0 := by
  revert h
  fin_cases x <;> fin_cases y <;> simp [letterWeight]

/-- The points strictly under an arc have total weight zero in every word whose other arcs carry
different letters at their ends. -/
theorem sum_letterWeight_Ioo {l : Fin m} {f : Fin m → Fin 2}
    (hf : ∀ j, j ≠ l → j < a.partner j → f j ≠ f (a.partner j)) :
    ∑ j, (if l < j ∧ j < a.partner l then letterWeight (f j) else 0) = 0 := by
  have hopp : ∀ j, l < j ∧ j < a.partner l →
      letterWeight (f j) + letterWeight (f (a.partner j)) = 0 := by
    intro j hj
    refine letterWeight_add_of_ne ?_
    rcases lt_or_gt_of_ne (a.ne_self j) with h | h
    · have h' := hf (a.partner j) (ne_of_gt (partner_mem_Ioo a hj).1)
        (by rw [a.involutive j]; exact h)
      rw [a.involutive j] at h'
      exact h'.symm
    · exact hf j (ne_of_gt hj.1) h
  have hre : ∑ j, (if l < j ∧ j < a.partner l then letterWeight (f j) else 0) =
      ∑ j, (if l < j ∧ j < a.partner l then letterWeight (f (a.partner j)) else 0) := by
    rw [← Equiv.sum_comp a.involutive.toPerm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff : (l < a.partner j ∧ a.partner j < a.partner l) ↔ (l < j ∧ j < a.partner l) :=
      ⟨fun h => by simpa only [a.involutive j] using partner_mem_Ioo a h, partner_mem_Ioo a⟩
    simp only [Function.Involutive.coe_toPerm]
    exact if_congr hiff rfl rfl
  have h2 : (2 : ℤ) * ∑ j, (if l < j ∧ j < a.partner l then letterWeight (f j) else 0) = 0 := by
    rw [two_mul]
    nth_rw 2 [hre]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · exact hopp j h
    · exact add_zero 0
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

theorem eq_of_ne_of_ne {val val' x : Fin 2} (hv : val ≠ val') (hx : x ≠ val) : x = val' := by
  revert hv hx
  fin_cases val <;> fin_cases val' <;> fin_cases x <;> simp

/-- The cancellation behind the invariance of the graphical vectors: the terms in which a
generator moves one end of an arc cancel against those in which it moves the other end. -/
theorem sum_arcCoeff_cancel {M : Type*} [AddCommGroup M] [Module k M]
    (e : (Fin m → Fin 2) → M) (val val' : Fin 2) (hv : val ≠ val')
    (W : (Fin m → Fin 2) → Fin m → k)
    (hW : ∀ f i, i < a.partner i → f i = val → f (a.partner i) = val' → restCoeff q a i f ≠ 0 →
      cupCoeff q val val' * W f i +
        cupCoeff q val' val * W (f ∘ Equiv.swap i (a.partner i)) (a.partner i) = 0) :
    ∑ f, ∑ i, (if f i = val then (arcCoeff q a f * W f i) • e (Function.update f i val')
      else 0) = 0 := by
  classical
  set T : (Fin m → Fin 2) × Fin m → M := fun p =>
    if p.1 p.2 = val then (arcCoeff q a p.1 * W p.1 p.2) • e (Function.update p.1 p.2 val')
    else 0 with hT
  have key : ∀ f i, i < a.partner i →
      T (f, i) + T (f ∘ Equiv.swap i (a.partner i), a.partner i) = 0 := by
    intro f i hi
    simp only [hT, Function.comp_apply, Equiv.swap_apply_right]
    by_cases h1 : f i = val
    · rw [if_pos h1, if_pos h1]
      by_cases h2 : f (a.partner i) = val
      · rw [arcCoeff_eq_mul_restCoeff q a hi, arcCoeff_eq_mul_restCoeff q a hi]
        simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, h1, h2,
          cupCoeff_self, zero_mul, zero_smul, add_zero]
      · have h2' : f (a.partner i) = val' := eq_of_ne_of_ne hv h2
        have hupd : Function.update (f ∘ Equiv.swap i (a.partner i)) (a.partner i) val' =
            Function.update f i val' := by
          funext j
          by_cases hj : j = a.partner i
          · subst hj
            rw [Function.update_self, Function.update_of_ne (a.ne_self i), h2']
          · rw [Function.update_of_ne hj]
            by_cases hj' : j = i
            · subst hj'
              rw [Function.update_self, Function.comp_apply, Equiv.swap_apply_left, h2']
            · rw [Function.update_of_ne hj', Function.comp_apply,
                Equiv.swap_apply_of_ne_of_ne hj' hj]
        rw [hupd, ← add_smul, arcCoeff_eq_mul_restCoeff q a hi,
          arcCoeff_eq_mul_restCoeff q a hi, restCoeff_comp_swap q a hi]
        simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, h1, h2']
        by_cases hR : restCoeff q a i f = 0
        · rw [hR]
          simp
        · have h := hW f i hi h1 h2' hR
          rw [show cupCoeff q val val' * restCoeff q a i f * W f i +
              cupCoeff q val' val * restCoeff q a i f *
                W (f ∘ Equiv.swap i (a.partner i)) (a.partner i) =
              restCoeff q a i f * (cupCoeff q val val' * W f i +
                cupCoeff q val' val * W (f ∘ Equiv.swap i (a.partner i)) (a.partner i)) by ring,
            h, mul_zero, zero_smul]
    · rw [if_neg h1, if_neg h1, add_zero]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_ninvolution
    (fun p => (p.1 ∘ Equiv.swap p.2 (a.partner p.2), a.partner p.2)) ?_ ?_
    (fun _ => Finset.mem_univ _) ?_
  · rintro ⟨f, i⟩
    rcases lt_or_gt_of_ne (a.ne_self i) with h | h
    · have h' := key (f ∘ Equiv.swap i (a.partner i)) (a.partner i)
        (by rw [a.involutive i]; exact h)
      have hf : (f ∘ Equiv.swap i (a.partner i)) ∘
          Equiv.swap (a.partner i) (a.partner (a.partner i)) = f := by
        funext j
        simp only [Function.comp_apply, a.involutive i, Equiv.swap_comm (a.partner i) i,
          Equiv.swap_apply_self]
      rw [hf, a.involutive i, add_comm] at h'
      exact h'
    · exact key f i h
  · rintro ⟨f, i⟩ - h
    exact a.ne_self i (congrArg Prod.snd h)
  · rintro ⟨f, i⟩
    refine Prod.ext ?_ (a.involutive i)
    funext j
    simp only [Function.comp_apply, a.involutive i, Equiv.swap_comm (a.partner i) i,
      Equiv.swap_apply_self]

/-- Moving the two ends of an arc past the letters before them: the weights of the two prefixes
differ by the weight `1` of the letter `0` left at the first end. -/
theorem prefixWeight_comp_swap {i : Fin m} (hi : i < a.partner i) {f : Fin m → Fin 2}
    (hk : f (a.partner i) = 0) (hR : restCoeff q a i f ≠ 0) :
    prefixWeight (f ∘ Equiv.swap i (a.partner i)) (a.partner i) = prefixWeight f i + 1 := by
  have hpt : ∀ j, (if j < a.partner i then
        letterWeight ((f ∘ Equiv.swap i (a.partner i)) j) else 0) =
      (if j < i then letterWeight (f j) else 0) + (if j = i then 1 else 0) +
        (if i < j ∧ j < a.partner i then letterWeight (f j) else 0) := by
    intro j
    rcases lt_trichotomy j i with h | h | h
    · rw [if_pos (h.trans hi), if_pos h, if_neg (ne_of_lt h), if_neg (fun h' => lt_asymm h h'.1),
        Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (ne_of_lt h) (ne_of_lt (h.trans hi)),
        add_zero, add_zero]
    · subst h
      rw [if_pos hi, if_neg (lt_irrefl j), if_pos rfl, if_neg (fun h' => lt_irrefl j h'.1),
        Function.comp_apply, Equiv.swap_apply_left, hk, zero_add, add_zero]
      rfl
    · by_cases hjk : j < a.partner i
      · rw [if_pos hjk, if_neg (lt_asymm h), if_neg (ne_of_gt h), if_pos ⟨h, hjk⟩,
          Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (ne_of_gt h) (ne_of_lt hjk),
          zero_add, zero_add]
      · rw [if_neg hjk, if_neg (lt_asymm h), if_neg (ne_of_gt h), if_neg (fun h' => hjk h'.2),
          add_zero, add_zero]
  have h0 := sum_letterWeight_Ioo a (l := i) (f := f) fun j hj hlt =>
    ne_of_restCoeff_ne_zero q a hR hj hlt
  rw [prefixWeight, prefixWeight, Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i), h0,
    add_zero]

/-- The same for the letters after the two ends of an arc: the weights of the two suffixes differ
by the weight `-1` of the letter `1` at the second end. -/
theorem suffixWeight_comp_swap {i : Fin m} (hi : i < a.partner i) {f : Fin m → Fin 2}
    (hk : f (a.partner i) = 1) (hR : restCoeff q a i f ≠ 0) :
    suffixWeight f i = suffixWeight (f ∘ Equiv.swap i (a.partner i)) (a.partner i) - 1 := by
  have hpt : ∀ j, (if i < j then letterWeight (f j) else 0) =
      (if i < j ∧ j < a.partner i then letterWeight (f j) else 0) +
        (if j = a.partner i then -1 else 0) +
        (if a.partner i < j then letterWeight ((f ∘ Equiv.swap i (a.partner i)) j) else 0) := by
    intro j
    rcases lt_trichotomy j (a.partner i) with h | h | h
    · by_cases hij : i < j
      · rw [if_pos hij, if_pos ⟨hij, h⟩, if_neg (ne_of_lt h), if_neg (lt_asymm h), add_zero,
          add_zero]
      · rw [if_neg hij, if_neg (fun h' => hij h'.1), if_neg (ne_of_lt h), if_neg (lt_asymm h),
          add_zero, add_zero]
    · subst h
      rw [if_pos hi, if_neg (fun h' => lt_irrefl _ h'.2), if_pos rfl, if_neg (lt_irrefl _), hk,
        zero_add, add_zero]
      rfl
    · rw [if_pos (hi.trans h), if_neg (fun h' => lt_asymm h h'.2), if_neg (ne_of_gt h), if_pos h,
        Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (ne_of_gt (hi.trans h)) (ne_of_gt h),
        zero_add, zero_add]
  have h0 := sum_letterWeight_Ioo a (l := i) (f := f) fun j hj hlt =>
    ne_of_restCoeff_ne_zero q a hR hj hlt
  rw [suffixWeight, suffixWeight, Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (a.partner i),
    if_pos (Finset.mem_univ _), h0]
  ring

end Cancel

section Operators

variable (m : ℕ)

/-- The generator `E` on the functions on words of length `m`, for the coproduct
`Δ E = E ⊗ 1 + K ⊗ E`: the value at the word `g` collects the values at the words with one `0`
of `g` turned into `1`, with the power of `q` given by the weight of the letters before it. -/
def raiseOp : ((Fin m → Fin 2) → k) →ₗ[k] ((Fin m → Fin 2) → k) where
  toFun c g := ∑ i, if g i = 0 then qpow q (prefixWeight g i) * c (Function.update g i 1) else 0
  map_add' c d := by
    funext g
    simp only [Pi.add_apply, mul_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rfl
    · rw [add_zero]
  map_smul' x c := by
    funext g
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · ring
    · rw [mul_zero]

theorem raiseOp_apply (c : (Fin m → Fin 2) → k) (g : Fin m → Fin 2) :
    raiseOp q m c g = ∑ i, if g i = 0 then qpow q (prefixWeight g i) *
      c (Function.update g i 1) else 0 := rfl

/-- The generator `F` on the functions on words of length `m`, for the coproduct
`Δ F = F ⊗ K⁻¹ + 1 ⊗ F`: the value at the word `g` collects the values at the words with one `1`
of `g` turned into `0`, with the power of `q` given by minus the weight of the letters after
it. -/
def lowerOp : ((Fin m → Fin 2) → k) →ₗ[k] ((Fin m → Fin 2) → k) where
  toFun c g := ∑ i, if g i = 1 then qpow q (-suffixWeight g i) * c (Function.update g i 0) else 0
  map_add' c d := by
    funext g
    simp only [Pi.add_apply, mul_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rfl
    · rw [add_zero]
  map_smul' x c := by
    funext g
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · ring
    · rw [mul_zero]

theorem lowerOp_apply (c : (Fin m → Fin 2) → k) (g : Fin m → Fin 2) :
    lowerOp q m c g = ∑ i, if g i = 1 then qpow q (-suffixWeight g i) *
      c (Function.update g i 0) else 0 := rfl

variable {m}

theorem prefixWeight_update (g : Fin m → Fin 2) (i : Fin m) (x : Fin 2) :
    prefixWeight (Function.update g i x) i = prefixWeight g i := by
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rw [Function.update_of_ne (ne_of_lt hj)]
  · rfl

theorem suffixWeight_update (g : Fin m → Fin 2) (i : Fin m) (x : Fin 2) :
    suffixWeight (Function.update g i x) i = suffixWeight g i := by
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rw [Function.update_of_ne (ne_of_gt hj)]
  · rfl

variable (a : Spider.CrossinglessMatching m)

/-- The cancellation of `sum_arcCoeff_cancel`, read at one word `g`. -/
theorem sum_arcCoeff_update_eq_zero (val val' : Fin 2) (hv : val ≠ val')
    (W : (Fin m → Fin 2) → Fin m → k)
    (hW : ∀ f i, i < a.partner i → f i = val → f (a.partner i) = val' → restCoeff q a i f ≠ 0 →
      cupCoeff q val val' * W f i +
        cupCoeff q val' val * W (f ∘ Equiv.swap i (a.partner i)) (a.partner i) = 0)
    (g : Fin m → Fin 2) :
    ∑ i, (if g i = val' then
      arcCoeff q a (Function.update g i val) * W (Function.update g i val) i else 0) = 0 := by
  classical
  have h := sum_arcCoeff_cancel q a (fun f => if f = g then (1 : k) else 0) val val' hv W hW
  rw [Finset.sum_comm] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  by_cases hg : g i = val'
  · rw [if_pos hg, Finset.sum_eq_single (Function.update g i val)]
    · have h1 : Function.update (Function.update g i val) i val' = g := by
        rw [Function.update_idem, ← hg, Function.update_eq_self]
      rw [if_pos (Function.update_self i val g), h1, if_pos rfl, smul_eq_mul, mul_one]
    · intro f _ hf
      by_cases h1 : f i = val
      · rw [if_pos h1, if_neg, smul_zero]
        intro h2
        apply hf
        rw [← h2, Function.update_idem, ← h1, Function.update_eq_self]
      · rw [if_neg h1]
    · intro h1
      exact absurd (Finset.mem_univ _) h1
  · rw [if_neg hg, eq_comm]
    apply Finset.sum_eq_zero
    intro f _
    split_ifs with h1 h2
    · exact absurd (by rw [← h2, Function.update_self]) hg
    · rw [smul_zero]
    · rfl

/-- The generator `E` kills the graphical vector of every crossingless matching: moving the two
ends of an arc gives the coefficients `-q` and `q`, which cancel. -/
theorem raiseOp_arcCoeff : raiseOp q m (arcCoeff q a) = 0 := by
  funext g
  rw [raiseOp_apply, Pi.zero_apply]
  have h := sum_arcCoeff_update_eq_zero q a 1 0 (by decide)
    (fun f i => qpow q (prefixWeight f i)) (fun f i hi _ hk hR => by
      rw [prefixWeight_comp_swap q a hi hk hR, qpow_add, qpow_one, cupCoeff_one_zero,
        cupCoeff_zero_one]
      ring) g
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [prefixWeight_update, mul_comm]

/-- The generator `F` kills the graphical vector of every crossingless matching. -/
theorem lowerOp_arcCoeff : lowerOp q m (arcCoeff q a) = 0 := by
  funext g
  rw [lowerOp_apply, Pi.zero_apply]
  have h := sum_arcCoeff_update_eq_zero q a 0 1 (by decide)
    (fun f i => qpow q (-suffixWeight f i)) (fun f i hi _ hk hR => by
      rw [suffixWeight_comp_swap q a hi hk hR,
        show -(suffixWeight (f ∘ Equiv.swap i (a.partner i)) (a.partner i) - 1) =
          -suffixWeight (f ∘ Equiv.swap i (a.partner i)) (a.partner i) + 1 by ring,
        qpow_add, qpow_one, cupCoeff_one_zero, cupCoeff_zero_one]
      ring) g
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [suffixWeight_update, mul_comm]

/-- A word at which the graphical vector of a matching does not vanish carries different letters
at the two ends of every arc. -/
theorem ne_of_arcCoeff_ne_zero {f : Fin m → Fin 2} (h : arcCoeff q a f ≠ 0) (i : Fin m) :
    f i ≠ f (a.partner i) := by
  have harc : ∀ j, j < a.partner j → f j ≠ f (a.partner j) := fun j hj e => by
    refine h (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
    rw [if_pos hj, e, cupCoeff_self]
  rcases lt_or_gt_of_ne (a.ne_self i) with hlt | hgt
  · have h1 := harc (a.partner i) (by rw [a.involutive i]; exact hlt)
    rw [a.involutive i] at h1
    exact h1.symm
  · exact harc i hgt

/-- The graphical vector of a matching lives on the words of weight zero: the two ends of each
arc carry opposite weights. -/
theorem totalWeight_eq_zero_of_arcCoeff_ne_zero {f : Fin m → Fin 2} (h : arcCoeff q a f ≠ 0) :
    totalWeight f = 0 := by
  have hs : totalWeight f = -totalWeight f := by
    unfold totalWeight
    conv_lhs => rw [← Equiv.sum_comp a.involutive.toPerm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact letterWeight_add_of_ne (ne_of_arcCoeff_ne_zero q a h i)
  omega

end Operators

section Snoc

variable (m : ℕ)

/-- `K` on the functions on words of length `m`: multiplication by `q` to the weight of the
word. -/
def diagOp : ((Fin m → Fin 2) → k) →ₗ[k] ((Fin m → Fin 2) → k) where
  toFun c g := qpow q (totalWeight g) * c g
  map_add' c d := by
    funext g
    simp only [Pi.add_apply, mul_add]
  map_smul' x c := by
    funext g
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem diagOp_apply (c : (Fin m → Fin 2) → k) (g : Fin m → Fin 2) :
    diagOp q m c g = qpow q (totalWeight g) * c g := rfl

/-- The values of a function on words of length `m + 1` at the words with the last letter
`x`. -/
def lastOp (x : Fin 2) : ((Fin (m + 1) → Fin 2) → k) →ₗ[k] ((Fin m → Fin 2) → k) :=
  LinearMap.funLeft k k fun f : Fin m → Fin 2 => (Fin.snoc f x : Fin (m + 1) → Fin 2)

theorem lastOp_apply (x : Fin 2) (c : (Fin (m + 1) → Fin 2) → k) (f : Fin m → Fin 2) :
    lastOp (k := k) m x c f = c (Fin.snoc f x) := rfl

variable {m}

theorem prefixWeight_snoc_castSucc (g : Fin m → Fin 2) (x : Fin 2) (i : Fin m) :
    prefixWeight (Fin.snoc g x : Fin (m + 1) → Fin 2) i.castSucc = prefixWeight g i := by
  unfold prefixWeight
  rw [Fin.sum_univ_castSucc, if_neg (not_lt.2 (Fin.le_last _)), add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.snoc_castSucc, Fin.castSucc_lt_castSucc_iff]

theorem prefixWeight_snoc_last (g : Fin m → Fin 2) (x : Fin 2) :
    prefixWeight (Fin.snoc g x : Fin (m + 1) → Fin 2) (Fin.last m) = totalWeight g := by
  unfold prefixWeight totalWeight
  rw [Fin.sum_univ_castSucc, if_neg (lt_irrefl _), add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.snoc_castSucc, if_pos (Fin.castSucc_lt_last j)]

theorem suffixWeight_snoc_castSucc (g : Fin m → Fin 2) (x : Fin 2) (i : Fin m) :
    suffixWeight (Fin.snoc g x : Fin (m + 1) → Fin 2) i.castSucc =
      suffixWeight g i + letterWeight x := by
  unfold suffixWeight
  rw [Fin.sum_univ_castSucc, if_pos (Fin.castSucc_lt_last i), Fin.snoc_last]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.snoc_castSucc, Fin.castSucc_lt_castSucc_iff]

theorem suffixWeight_snoc_last (g : Fin m → Fin 2) (x : Fin 2) :
    suffixWeight (Fin.snoc g x : Fin (m + 1) → Fin 2) (Fin.last m) = 0 := by
  unfold suffixWeight
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [if_neg (not_lt.2 (Fin.le_last j))]

theorem totalWeight_snoc (g : Fin m → Fin 2) (x : Fin 2) :
    totalWeight (Fin.snoc g x : Fin (m + 1) → Fin 2) = totalWeight g + letterWeight x := by
  unfold totalWeight
  rw [Fin.sum_univ_castSucc, Fin.snoc_last]
  simp only [Fin.snoc_castSucc]

variable (m)

/-- On the words ending with `1`, `E` acts on the first `m` letters only. -/
theorem lastOp_one_raiseOp (c : (Fin (m + 1) → Fin 2) → k) :
    lastOp m 1 (raiseOp q (m + 1) c) = raiseOp q m (lastOp m 1 c) := by
  funext g
  rw [lastOp_apply, raiseOp_apply, raiseOp_apply, Fin.sum_univ_castSucc, Fin.snoc_last,
    if_neg (by decide), add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.snoc_castSucc, prefixWeight_snoc_castSucc, lastOp_apply, Fin.snoc_update]

/-- On the words ending with `0`, `E` also turns the last letter into `1`, with `K` on the
first `m` letters. -/
theorem lastOp_zero_raiseOp (c : (Fin (m + 1) → Fin 2) → k) :
    lastOp m 0 (raiseOp q (m + 1) c) =
      raiseOp q m (lastOp m 0 c) + diagOp q m (lastOp m 1 c) := by
  funext g
  rw [Pi.add_apply, lastOp_apply, raiseOp_apply, raiseOp_apply, Fin.sum_univ_castSucc,
    Fin.snoc_last, if_pos rfl, prefixWeight_snoc_last, Fin.update_snoc_last, diagOp_apply,
    lastOp_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.snoc_castSucc, prefixWeight_snoc_castSucc, lastOp_apply, Fin.snoc_update]

/-- On the words ending with `x`, `F` acts on the first `m` letters, with `K⁻¹` on the last
letter, and turns a last letter `1` into `0`. -/
theorem lastOp_lowerOp (x : Fin 2) (c : (Fin (m + 1) → Fin 2) → k) :
    lastOp m x (lowerOp q (m + 1) c) =
      qpow q (-letterWeight x) • lowerOp q m (lastOp m x c) +
        if x = 1 then lastOp m 0 c else 0 := by
  funext g
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lastOp_apply, lowerOp_apply, lowerOp_apply,
    Fin.sum_univ_castSucc, Fin.snoc_last, suffixWeight_snoc_last, neg_zero, qpow_zero, one_mul,
    Fin.update_snoc_last, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.snoc_castSucc, suffixWeight_snoc_castSucc, lastOp_apply, Fin.snoc_update]
    split_ifs
    · rw [neg_add, qpow_add]
      ring
    · rw [mul_zero]
  · split_ifs
    · rfl
    · rfl

end Snoc

end WordModel

end QuantumSl2
