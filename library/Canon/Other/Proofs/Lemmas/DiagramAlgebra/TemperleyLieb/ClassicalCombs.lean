import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.BundleSums

/-!
# Combs at `A = -1` are triangular on classes of letters

Sum the letters of each bundle of a comb with the numbers of ones for which the weights in front
of the bundles are the colours of another path. The sum vanishes unless that path is below the
path of the comb, and it is one for the path of the comb itself.

## Main definitions

* `Canon.IsCombPath`: the colours of a comb meet at every vertex;
* `Canon.pathOnes`: the numbers of ones that follow a path.

## Main results

* `Canon.combClassSum_self`, `Canon.pathColour_le_of_combClassSum_ne_zero`
-/

noncomputable section

namespace Canon

open Finset Matrix StrandShift

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The sums of a class kill cups in the bundle. -/
theorem classSum_mul_sh_cup {n i : ℕ} (k : ℕ) (h : i + 2 ≤ n) :
    classSum n k * (classicalStrands R).sh i (classicalStrands R).cup = 0 := by
  refine LinearMap.ext fun φ => funext fun s => ?_
  simp only [classSum, Module.End.mul_apply, bundleForm_apply, LinearMap.zero_apply,
    Pi.zero_apply]
  let e : Fin n ≃ Fin n := Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩
  refine sum_involution (fun a _ => a ∘ e) (fun a _ => ?_) (fun a _ ha e' => ha ?_)
    (fun a _ => mem_univ _) fun a _ => funext fun p => by simp [e]
  · have hcard : #{p | (a ∘ e) p = 1} = #{p | a p = 1} :=
      card_equiv e fun p => by simp
    simp only [classicalStrands_sh_apply, classicalStrands_cup_apply, hcard]
    have h0 : ∀ b : Fin n → Fin 2,
        trailingLetters i (prependLetters b s) 0 = b ⟨i, by omega⟩ ∧
          trailingLetters i (prependLetters b s) 1 = b ⟨i + 1, by omega⟩ := fun b => by
      constructor <;>
        simp [trailingLetters, prependLetters, show i < n by omega, show i + 1 < n by omega]
    have h1 : prependLetters (leadingLetters i (prependLetters (a ∘ e) s))
          (trailingLetters 2 (trailingLetters i (prependLetters (a ∘ e) s))) =
        prependLetters (leadingLetters i (prependLetters a s))
          (trailingLetters 2 (trailingLetters i (prependLetters a s))) := by
      funext p
      simp only [prependLetters, leadingLetters, trailingLetters, Function.comp_apply]
      split_ifs <;> first
        | rfl
        | (refine congrArg a (Equiv.swap_apply_of_ne_of_ne ?_ ?_) <;> simp [Fin.ext_iff] <;> omega)
    rw [(h0 a).1, (h0 a).2, (h0 (a ∘ e)).1, (h0 (a ∘ e)).2, h1]
    simp only [Function.comp_apply, e, Equiv.swap_apply_left, Equiv.swap_apply_right]
    generalize a ⟨i, _⟩ = x
    generalize a ⟨i + 1, _⟩ = y
    split_ifs <;> fin_cases x <;> fin_cases y <;> simp [skewForm]
  · have hx : a ⟨i, by omega⟩ = a ⟨i + 1, by omega⟩ := by
      simpa [e] using congrFun e'.symm ⟨i, by omega⟩
    rw [classicalStrands_sh_apply, classicalStrands_cup_apply]
    have h0 : trailingLetters i (prependLetters a s) 0 = a ⟨i, by omega⟩ := by
      simp [trailingLetters, prependLetters, show i < n by omega]
    have h1 : trailingLetters i (prependLetters a s) 1 = a ⟨i + 1, by omega⟩ := by
      simp [trailingLetters, prependLetters, show i + 1 < n by omega]
    rw [h0, h1, hx]
    generalize a ⟨i + 1, _⟩ = y
    fin_cases y <;> simp [skewForm]

/-- The sums of a class absorb the idempotent of the bundle. -/
theorem classSum_mul_projection (q : ℂˣ) (n k : ℕ) :
    classSum n k * (classicalStrands R).projection q n = classSum (R := R) n k := by
  have key : ∀ {m : ℕ} (E : StrandOperator R), m ≤ n →
      (∀ i, i + 2 ≤ n → E * (classicalStrands R).sh i (classicalStrands R).cup = 0) →
        E * (classicalStrands R).projection q m = E := by
    intro m E hm hE
    induction m with
    | zero => simp
    | succ m ih =>
      rcases m with - | m
      · simp [StrandShift.projection, qInt, qNat]
      · rw [StrandShift.projection, mul_add, ih (by omega), mul_smul_comm, ← mul_assoc,
          ← mul_assoc, ih (by omega), map_mul, ← mul_assoc,
          show m + 1 - 1 = m from rfl, hE m (by omega), zero_mul, zero_mul, smul_zero, add_zero]
  exact key _ le_rfl fun i hi => classSum_mul_sh_cup k hi

omit [Algebra ℂ R] in
theorem classSum_zero_apply (n : ℕ) (φ : (ℕ → Fin 2) → R) (s : ℕ → Fin 2) :
    classSum n 0 φ s = φ (prependLetters (fun _ : Fin n => 0) s) := by
  rw [classSum, bundleForm_apply, Finset.sum_eq_single (fun _ => 0)]
  · simp
  · intro a _ ha
    obtain ⟨p, hp⟩ := Function.ne_iff.1 ha
    rw [if_neg, zero_mul]
    rw [card_eq_zero, filter_eq_empty_iff, not_forall]
    exact ⟨p, fun h => h (mem_univ p) (by omega)⟩
  · simp

theorem classSum_zero_add (n m : ℕ) : classSum (R := R) (n + m) 0 =
    classSum n 0 * (classicalStrands R).sh n (classSum m 0) := by
  refine LinearMap.ext fun φ => funext fun s => ?_
  simp only [Module.End.mul_apply, classSum_zero_apply, classicalStrands_sh_apply,
    leadingLetters_prependLetters, trailingLetters_prependLetters]
  rw [← prependLetters_append]
  exact congrArg φ (congrArg (prependLetters · s) (funext fun i => by
    induction i using Fin.addCases <;> simp))

/-- A cup between a zero and a bundle takes away a one. -/
theorem classSum_mul_shift_classSum_mul_cup (m k : ℕ) :
    classSum 1 0 * (classicalStrands R).shift (classSum (m + 1) (k + 1)) *
      (classicalStrands R).cup = classSum (R := R) m k := by
  refine LinearMap.ext fun φ => funext fun s => ?_
  simp only [Module.End.mul_apply]
  rw [classSum_zero_apply, classicalStrands_shift_apply]
  simp only [classSum, bundleForm_apply, classicalStrands_cup_apply, leadingLetters_prependLetters,
    trailingLetters_prependLetters]
  rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
  set z : Fin 1 → Fin 2 := fun _ => 0
  have h0 : ∀ t : ℕ → Fin 2, prependLetters z t 0 = 0 := fun _ => rfl
  have h1 : ∀ (x : Fin 2) (a : Fin m → Fin 2), prependLetters z
      (prependLetters (Fin.cons x a : Fin (m + 1) → Fin 2) s) 1 = x := fun _ _ => rfl
  have h2 : ∀ (x : Fin 2) (a : Fin m → Fin 2), trailingLetters 2 (prependLetters z
      (prependLetters (Fin.cons x a : Fin (m + 1) → Fin 2) s)) = prependLetters a s := fun x a => by
    funext p
    simp only [trailingLetters, prependLetters]
    rw [dif_neg (show ¬2 + p < 1 by omega)]
    by_cases hp : p < m
    · rw [dif_pos (show 2 + p - 1 < m + 1 by omega), dif_pos hp,
        show (⟨2 + p - 1, _⟩ : Fin (m + 1)) = Fin.succ ⟨p, hp⟩ from Fin.ext (by simp; omega),
        Fin.cons_succ]
    · rw [dif_neg (show ¬2 + p - 1 < m + 1 by omega), dif_neg hp]
      exact congrArg s (by omega)
  have he : ∀ x a, (Fin.consEquiv fun _ : Fin (m + 1) => Fin 2) (x, a) = Fin.cons x a :=
    fun _ _ => rfl
  simp only [he, h0, h1, h2, Fin.card_filter_univ_succ', Fin.cons_zero, Fin.cons_succ,
    zero_ne_one, if_false, if_true, zero_add]
  simp [skewForm, add_comm 1]

/-- The sums that follow a vertex read its top colour. -/
theorem classSum_mul_fork (q : ℂˣ) (x y z : ℕ) :
    classSum (x + y) 0 * (classicalStrands R).sh (x + y) (classSum (y + z) y) *
      (classicalStrands R).fork q x y z = classSum (R := R) (x + z) 0 := by
  set S := classicalStrands R
  have harc : ∀ y, classSum (x + y) 0 * S.sh (x + y) (classSum (y + z) y) *
      S.sh x (S.arcCup y) = classSum (R := R) (x + z) 0 := by
    intro y
    induction y with
    | zero => simp [classSum_zero_add, S]
    | succ y ih =>
      rw [arcCup_succ, map_mul, S.sh_sh (rfl : x + y = _), ← add_assoc, classSum_zero_add,
        ← S.sh_sh (rfl : x + y + 1 = _), mul_assoc (classSum _ _), ← map_mul, ← mul_assoc,
        mul_assoc (classSum _ _), ← map_mul, show y + 1 + z = y + z + 1 by omega]
      exact (congrArg (fun E => classSum (x + y) 0 * S.sh (x + y) E * S.sh x (S.arcCup y))
        (classSum_mul_shift_classSum_mul_cup (y + z) y)).trans ih
  have hP := isHom_projection q S (x + y)
  rw [StrandShift.fork, mul_assoc (classSum _ _), ← mul_assoc (S.sh (x + y) _),
    ← mul_assoc (S.sh (x + y) _), ← mul_assoc (S.sh (x + y) _), ← hP, mul_assoc (S.projection _ _),
    ← map_mul, classSum_mul_projection, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    classSum_mul_projection, harc, classSum_mul_projection]

/-- The colours round a vertex. -/
def IsVertex (a b c : ℕ) : Prop :=
  a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ (a + b + c) % 2 = 0

variable {g j : ℕ} (σ : Fin g ⊕ Fin (2 * g - 3) → ℤ) (l : Fin (j + 1))

/-- The colour of the comb before bundle `t`. -/
def combColour (t : ℕ) : ℕ := (pathColour j σ l t).toNat

/-- The colours of a comb meet at every vertex. -/
def IsCombPath : Prop :=
  ∀ t < 2 * g,
    IsVertex (combColour σ l t) (bundleSize (petalColours σ) t) (combColour σ l (t + 1))

theorem combColour_zero : combColour σ l 0 = j := by
  simp [combColour, pathColour]

theorem comb_succ (q : ℂˣ) (t : ℕ) : (classicalStrands R).comb q j σ l (t + 1) =
    (classicalStrands R).comb q j σ l t * (classicalStrands R).forkOf q (combColour σ l t)
      (bundleSize (petalColours σ) t) (combColour σ l (t + 1)) :=
  rfl

theorem exists_comb_eq_mul (q : ℂˣ) {t n : ℕ} (h : t ≤ n) : ∃ X : StrandOperator R,
    (classicalStrands R).comb q j σ l n = (classicalStrands R).comb q j σ l t * X := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨1, (mul_one _).symm⟩
  | succ n _ ih =>
    obtain ⟨X, hX⟩ := ih
    exact ⟨X * _, by rw [comb_succ, hX, mul_assoc]⟩

/-- The numbers of ones for which the weights in front of the bundles are the colours of the
comb. -/
def pathOnes (t : ℕ) : ℕ :=
  (bundleSize (petalColours σ) t + combColour σ l t - combColour σ l (t + 1)) / 2

/-- The sums over the class of a path on a row of the colours `a`, behind zeros on the handle, of
a comb. -/
def combClassSum (q : ℂˣ) (a : Fin g → ℕ) (k : ℕ → ℕ) : ℂ :=
  ((classicalStrands ℂ).sh j (bundleRow a (fun t b => classSum b (k t)) (2 * g)) *
    (classicalStrands ℂ).comb q j σ l (2 * g)) 1 fun _ => 0

variable {σ l}

theorem IsCombPath.pathOnes_le (h : IsCombPath σ l) {t : ℕ} (ht : t < 2 * g) :
    pathOnes σ l t ≤ bundleSize (petalColours σ) t := by
  obtain ⟨h1, h2, h3, h4⟩ := h t ht
  rw [pathOnes]
  omega

theorem IsCombPath.isClassical_comb {K : Type*} [Field K] [Algebra ℂ K] (h : IsCombPath σ l)
    (q : ℂˣ) : ∀ {t : ℕ}, t ≤ 2 * g → IsClassical (combColour σ l t)
      (j + bundleEnd (petalColours σ) t) ((classicalStrands K).comb q j σ l t)
  | 0, _ => by
    rw [combColour_zero, bundleEnd, sum_range_zero, add_zero]
    exact IsClassical.projection q j
  | t + 1, ht => by
    obtain ⟨h1, h2, h3, h4⟩ := h t (by omega)
    rw [bundleEnd_succ, ← add_assoc, comb_succ]
    refine ((h.isClassical_comb q (t := t) (by omega)).stable _).mul ?_
    exact IsClassical.fork q (by omega) (by omega) (by omega)

/-- The sum over the class of its own path is one. -/
theorem combClassSum_self (h : IsCombPath σ l) (q : ℂˣ) (hlast : combColour σ l (2 * g) = 0) :
    combClassSum σ l q (petalColours σ) (pathOnes σ l) = 1 := by
  set S := classicalStrands ℂ
  set row := bundleRow (R := ℂ) (petalColours σ) fun t b => classSum b (pathOnes σ l t)
  have key : ∀ t, t ≤ 2 * g → classSum j 0 * (S.sh j (row t) * S.comb q j σ l t) =
      classSum (combColour σ l t) 0 := by
    intro t ht
    induction t with
    | zero =>
      simp only [row, bundleRow, map_one, one_mul, combColour_zero]
      exact classSum_mul_projection q j 0
    | succ t ih =>
      obtain ⟨h1, h2, h3, h4⟩ := h t (by omega)
      set p := combColour σ l t
      set p' := combColour σ l (t + 1)
      set b := bundleSize (petalColours σ) t
      rw [show S.comb q j σ l (t + 1) = _ from comb_succ σ l q t]
      simp only [row, bundleRow, map_mul]
      rw [S.sh_sh rfl, mul_assoc, ← mul_assoc (S.sh (j + _) _),
        ← (h.isClassical_comb q (t := t) (by omega)).isHom, mul_assoc, ← mul_assoc (S.sh j _),
        ← mul_assoc, ih (by omega), ← mul_assoc,
        S.forkOf_eq q (x := (p + p' - b) / 2) (y := (p + b - p') / 2) (z := (b + p' - p) / 2)
          (a := p) (b := b) (c := p') (by omega) (by omega) (by omega)]
      rw [show pathOnes σ l t = (p + b - p') / 2 by rw [pathOnes, add_comm b]]
      have := classSum_mul_fork (R := ℂ) q ((p + p' - b) / 2) ((p + b - p') / 2) ((b + p' - p) / 2)
      rwa [show (p + p' - b) / 2 + (p + b - p') / 2 = p by omega,
        show (p + b - p') / 2 + (b + p' - p) / 2 = b by omega,
        show (p + p' - b) / 2 + (b + p' - p) / 2 = p' by omega] at this
  have hval := congrFun (LinearMap.congr_fun (key (2 * g) le_rfl) 1) fun _ => 0
  rw [hlast, classSum_zero_apply, Module.End.mul_apply, classSum_zero_apply] at hval
  rw [combClassSum]
  refine (congrArg _ (funext fun i => ?_)).trans hval
  simp [prependLetters]

/-- The weight of a word in two parts. -/
theorem letterWeight_append {n m : ℕ} (a : Fin n → Fin 2) (b : Fin m → Fin 2) :
    letterWeight (Fin.append a b) = letterWeight a + letterWeight b := by
  simp [letterWeight, Fin.sum_univ_add]

theorem letterWeight_eq {n : ℕ} (a : Fin n → Fin 2) :
    letterWeight a = (n : ℤ) - 2 * #{p | a p = 1} := by
  have h : ∀ p, (if a p = 0 then (1 : ℤ) else -1) = 1 - 2 * if a p = 1 then 1 else 0 := fun p => by
    generalize a p = x
    fin_cases x <;> simp
  rw [letterWeight, sum_congr rfl fun p _ => h p, sum_sub_distrib, ← mul_sum, sum_boole]
  simp

/-- In the class of a path the weight in front of each bundle is its colour. -/
theorem IsCombPath.letterWeight_inClass (h : IsCombPath σ l) {s : ℕ → Fin 2} (hs₀ : ∀ i < j,
    s i = 0) :
    ∀ {t : ℕ}, t ≤ 2 * g →
      InClass (petalColours σ) (pathOnes σ l) t (trailingLetters j s) →
      letterWeight (leadingLetters (j + bundleEnd (petalColours σ) t) s) = combColour σ l t
  | 0, _, _ => by
    rw [combColour_zero, letterWeight_eq, bundleEnd, sum_range_zero, add_zero,
      card_eq_zero.2 (filter_eq_empty_iff.2 fun p _ => by simp [leadingLetters, hs₀ p p.isLt])]
    simp
  | t + 1, ht, hc => by
    obtain ⟨h1, h2, h3, h4⟩ := h t (by omega)
    rw [bundleEnd_succ, ← add_assoc, leadingLetters_add, letterWeight_append,
      h.letterWeight_inClass hs₀ (t := t) (by omega) (fun u hu => hc u (by omega)), letterWeight_eq]
    have e : #{p | leadingLetters (bundleSize (petalColours σ) t)
        (trailingLetters (j + bundleEnd (petalColours σ) t) s) p = 1} = pathOnes σ l t := by
      rw [← hc t (by omega)]
      simp only [leadingLetters, trailingLetters, add_assoc]
      rfl
    rw [e, pathOnes]
    omega

/-- A comb with a non-zero sum over the class of a path of the same colours is above that path. -/
theorem pathColour_le_of_combClassSum_ne_zero {σ' : Fin g ⊕ Fin (2 * g - 3) → ℤ}
    {l' : Fin (j + 1)} (h : IsCombPath σ l) (h' : IsCombPath σ' l')
    (ha : petalColours σ' = petalColours σ) (q : ℂˣ)
    (hne : combClassSum σ' l' q (petalColours σ) (pathOnes σ l) ≠ 0) {t : ℕ} (ht : t ≤ 2 * g) :
    combColour σ l t ≤ combColour σ' l' t := by
  by_contra hlt
  refine hne ?_
  obtain ⟨X, hX⟩ := exists_comb_eq_mul (R := ℂ) σ' l' q ht
  rw [combClassSum, hX, Module.End.mul_apply, classicalStrands_sh_apply]
  refine bundleRow_classSum_eq_zero _ _ _ _ _ fun s hs => ?_
  refine (h'.isClassical_comb q ht).apply_eq_zero _ _ fun w hw => absurd hw ?_
  set u := prependLetters (leadingLetters j fun _ => (0 : Fin 2)) s with hu
  have hweight := h.letterWeight_inClass (s := u)
    (fun i hi => by simp [hu, prependLetters, leadingLetters, hi]) ht
    (by rw [hu, trailingLetters_prependLetters]; exact fun v hv => hs v (by omega))
  rw [ha, hweight, letterWeight_eq]
  omega

end Canon

end
