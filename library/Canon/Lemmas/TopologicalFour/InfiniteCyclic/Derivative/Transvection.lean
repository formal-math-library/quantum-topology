/-
The transvections along the curves of a row of handles carry every symplectic frame to every other.
-/
import Canon.Lemmas.Surface.ChainTransvection
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.LinearCombination

/-!
# Transvections along a row of handles

On `ℤ ^ 2g` with the standard form, the classes round the holes, across the holes, and the sum or
difference of the classes across two neighbouring holes give transvections. Their products carry
the standard basis to every symplectic frame: Euclid's algorithm in one handle, and the mixing
`c_k += m a_(k+1)`, `c_(k+1) += m a_k` of two neighbouring handles.

## Main results

* `TopologicalFour.InfiniteCyclic.Derivative.IsGenerator`: the classes of the curves.
* `TopologicalFour.InfiniteCyclic.Derivative.symplecticFrame_induction`: what holds for the
  standard basis and is kept by the transvections holds for every symplectic frame.
-/

open Surface.Chain

namespace TopologicalFour.InfiniteCyclic.Derivative

variable {g : ℕ}

/-- The classes along which we twist, from the handle `lo` on: round a hole, across a hole, and
across two neighbouring holes, joined with the sign `s`. -/
inductive IsGenerator (s : ℕ → ℤ) (lo : ℕ) : (Fin g ⊕ Fin g → ℤ) → Prop
  | round {j : ℕ} (hlo : lo ≤ j) (hj : j < g) : IsGenerator s lo (round ℤ g j)
  | across {j : ℕ} (hlo : lo ≤ j) (hj : j < g) : IsGenerator s lo (across ℤ g j)
  | join {j : ℕ} (hlo : lo ≤ j) (hj : j + 1 < g) :
      IsGenerator s lo (across ℤ g j + s j • across ℤ g (j + 1))

/-- The `n`-th power of the transvection along a class. -/
noncomputable def transvect (v : Fin g ⊕ Fin g → ℤ) (n : ℤ) (x : Fin g ⊕ Fin g → ℤ) :
    Fin g ⊕ Fin g → ℤ :=
  x + (n * form ℤ g v x) • v

/-- A product of transvections along generators from the handle `lo` on. -/
inductive Reach (s : ℕ → ℤ) (lo : ℕ) : ((Fin g ⊕ Fin g → ℤ) → Fin g ⊕ Fin g → ℤ) → Prop
  | refl : Reach s lo id
  | step {φ : (Fin g ⊕ Fin g → ℤ) → Fin g ⊕ Fin g → ℤ} {v : Fin g ⊕ Fin g → ℤ} (n : ℤ)
      (hv : IsGenerator s lo v) (hφ : Reach s lo φ) : Reach s lo (transvect v n ∘ φ)

/-- Transvections keep the form. -/
theorem form_transvect (v : Fin g ⊕ Fin g → ℤ) (n : ℤ) (x y : Fin g ⊕ Fin g → ℤ) :
    form ℤ g (transvect v n x) (transvect v n y) = form ℤ g x y := by
  simp only [transvect, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    form_isAlt v]
  rw [← form_isAlt.neg_eq x v]
  ring

/-- A transvection fixes what is orthogonal to its class. -/
theorem transvect_of_form_eq_zero {v : Fin g ⊕ Fin g → ℤ} (n : ℤ) {x : Fin g ⊕ Fin g → ℤ}
    (h : form ℤ g v x = 0) : transvect v n x = x := by simp [transvect, h]

/-- Opposite powers cancel. -/
theorem transvect_neg (v : Fin g ⊕ Fin g → ℤ) (n : ℤ) (x : Fin g ⊕ Fin g → ℤ) :
    transvect v (-n) (transvect v n x) = x := by
  simp only [transvect, map_add, map_smul, smul_eq_mul, form_isAlt v, mul_zero, add_zero,
    add_assoc, ← add_smul, neg_mul, add_neg_cancel, zero_smul]

variable {s : ℕ → ℤ} {lo : ℕ} {φ ψ : (Fin g ⊕ Fin g → ℤ) → Fin g ⊕ Fin g → ℤ}

/-- One transvection is a product of transvections. -/
theorem Reach.single {v : Fin g ⊕ Fin g → ℤ} (n : ℤ) (hv : IsGenerator s lo v) :
    Reach s lo (transvect v n) :=
  Reach.step n hv Reach.refl

/-- Products compose. -/
theorem Reach.trans (hψ : Reach s lo ψ) (hφ : Reach s lo φ) : Reach s lo (ψ ∘ φ) := by
  induction hψ with
  | refl => exact hφ
  | step n hv _ ih => exact ih.step n hv

/-- A product of transvections from a higher handle is one from a lower handle. -/
theorem Reach.mono {lo' : ℕ} (h : lo' ≤ lo) (hφ : Reach s lo φ) : Reach s lo' φ := by
  induction hφ with
  | refl => exact .refl
  | step n hv _ ih =>
    refine ih.step n ?_
    cases hv with
    | round a b => exact .round (h.trans a) b
    | across a b => exact .across (h.trans a) b
    | join a b => exact .join (h.trans a) b

/-- The inverse of a product is a product. -/
theorem Reach.exists_leftInverse (hφ : Reach s lo φ) :
    ∃ ψ, Reach s lo ψ ∧ ∀ x, ψ (φ x) = x := by
  induction hφ with
  | refl => exact ⟨id, .refl, fun _ => rfl⟩
  | @step φ v n hv _ ih =>
    obtain ⟨ψ, hψ, h⟩ := ih
    exact ⟨ψ ∘ transvect v (-n), hψ.trans (.single _ hv), fun x => by simp [transvect_neg, h]⟩

/-- Products keep the form. -/
theorem Reach.form_eq (hφ : Reach s lo φ) (x y : Fin g ⊕ Fin g → ℤ) :
    form ℤ g (φ x) (φ y) = form ℤ g x y := by
  induction hφ with
  | refl => rfl
  | step n _ _ ih => exact (form_transvect _ n _ _).trans ih

/-- The coordinates below `lo` are kept. -/
theorem Reach.apply_eq (hφ : Reach s lo φ) (x : Fin g ⊕ Fin g → ℤ) {i : Fin g}
    (hi : (i : ℕ) < lo) : φ x (.inl i) = x (.inl i) ∧ φ x (.inr i) = x (.inr i) := by
  induction hφ with
  | refl => exact ⟨rfl, rfl⟩
  | step n hv _ ih =>
    cases hv with
    | @round j a b => simpa [transvect, Surface.Chain.round, show (i : ℕ) ≠ j by omega] using ih
    | @across j a b => simpa [transvect, Surface.Chain.across, show (i : ℕ) ≠ j by omega] using ih
    | @join j a b =>
      simpa [transvect, Surface.Chain.across, show (i : ℕ) ≠ j by omega,
        show (i : ℕ) ≠ j + 1 by omega] using ih

/-- Products are additive. -/
theorem Reach.map_add (hφ : Reach s lo φ) (u w : Fin g ⊕ Fin g → ℤ) : φ (u + w) = φ u + φ w := by
  induction hφ with
  | refl => rfl
  | step n _ _ ih =>
    simp only [Function.comp_apply, ih, transvect, _root_.map_add, mul_add, add_smul]
    abel

/-- The pairing with a class across two neighbouring holes. -/
theorem form_join_left {j : ℕ} (hj : j + 1 < g) (c : ℤ) (x : Fin g ⊕ Fin g → ℤ) :
    form ℤ g (across ℤ g j + c • across ℤ g (j + 1)) x =
      -(x (.inl ⟨j, by omega⟩) + c * x (.inl ⟨j + 1, hj⟩)) := by
  rw [_root_.map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    form_across_left (show j < g by omega), form_across_left hj, smul_eq_mul]
  ring

/-- Vectors supported below `lo` are fixed. -/
theorem Reach.apply_of_support (hφ : Reach s lo φ) {x : Fin g ⊕ Fin g → ℤ}
    (hx : ∀ i : Fin g, lo ≤ (i : ℕ) → x (.inl i) = 0 ∧ x (.inr i) = 0) : φ x = x := by
  induction hφ with
  | refl => rfl
  | step n hv _ ih =>
    rw [Function.comp_apply, ih]
    refine transvect_of_form_eq_zero n ?_
    cases hv with
    | round a b => rw [form_round_left b, (hx _ a).2]
    | across a b => rw [form_across_left b, (hx _ a).1, neg_zero]
    | @join j a b =>
      rw [form_join_left b, (hx ⟨j, by omega⟩ a).1,
        (hx ⟨j + 1, b⟩ (show lo ≤ j + 1 by omega)).1, mul_zero, add_zero, neg_zero]

/-- The vector with the coordinates `(a, c)` in the handle `j` and those of `x` elsewhere. -/
def setHandle (x : Fin g ⊕ Fin g → ℤ) (j : Fin g) (a c : ℤ) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun i => if i = j then a else x (.inl i)) fun i => if i = j then c else x (.inr i)

/-- The first coordinates. -/
@[simp] theorem setHandle_inl (x : Fin g ⊕ Fin g → ℤ) (j : Fin g) (a c : ℤ) (i : Fin g) :
    setHandle x j a c (.inl i) = if i = j then a else x (.inl i) := rfl

/-- The second coordinates. -/
@[simp] theorem setHandle_inr (x : Fin g ⊕ Fin g → ℤ) (j : Fin g) (a c : ℤ) (i : Fin g) :
    setHandle x j a c (.inr i) = if i = j then c else x (.inr i) := rfl

/-- The twists round a handle. -/
theorem transvect_round (j : Fin g) (n : ℤ) (x : Fin g ⊕ Fin g → ℤ) :
    transvect (round ℤ g j) n x = setHandle x j (x (.inl j) + n * x (.inr j)) (x (.inr j)) := by
  simp only [transvect, form_round_left j.2]
  funext i
  rcases i with i | i <;> by_cases h : i = j <;>
    simp [Surface.Chain.round, h, Fin.val_inj]

/-- The twists across a handle. -/
theorem transvect_across (j : Fin g) (n : ℤ) (x : Fin g ⊕ Fin g → ℤ) :
    transvect (across ℤ g j) n x = setHandle x j (x (.inl j)) (x (.inr j) - n * x (.inl j)) := by
  simp only [transvect, form_across_left j.2]
  funext i
  rcases i with i | i <;> by_cases h : i = j <;>
    simp [Surface.Chain.across, h, Fin.val_inj, sub_eq_add_neg]

/-- The twists across two neighbouring handles. -/
theorem transvect_join {j k : Fin g} (hjk : (k : ℕ) = j + 1) (c n : ℤ) (x : Fin g ⊕ Fin g → ℤ) :
    transvect (across ℤ g j + c • across ℤ g k) n x =
      setHandle (setHandle x j (x (.inl j)) (x (.inr j) - n * (x (.inl j) + c * x (.inl k)))) k
        (x (.inl k)) (x (.inr k) - c * n * (x (.inl j) + c * x (.inl k))) := by
  have hb : (j : ℕ) + 1 < g := hjk ▸ k.2
  have hne : j ≠ k := fun h => by simp [h] at hjk
  have hk : (⟨(j : ℕ) + 1, hb⟩ : Fin g) = k := Fin.ext hjk.symm
  simp only [transvect, hjk, form_join_left hb, hk, Fin.eta]
  funext i
  rcases i with i | i <;> by_cases h : i = j <;> by_cases h' : i = k <;>
    simp [Surface.Chain.across, ← hjk, h, h', hne, hne.symm, Fin.val_inj] <;> ring

/-- **The quarter turn of a handle.** -/
theorem exists_turn (j : Fin g) (hj : lo ≤ (j : ℕ)) :
    ∃ φ, Reach s lo φ ∧ ∀ x, φ x = setHandle x j (x (.inr j)) (-x (.inl j)) := by
  have hr : IsGenerator (g := g) s lo (round ℤ g j) := .round hj j.2
  have hc : IsGenerator (g := g) s lo (across ℤ g j) := .across hj j.2
  refine ⟨_, ((Reach.single 1 hr).trans ((Reach.single 1 hc).trans (Reach.single 1 hr))),
    fun x => ?_⟩
  simp only [Function.comp_apply, transvect_round, transvect_across]
  funext i
  rcases i with i | i <;> by_cases h : i = j <;> simp [h]

/-- **Euclid's algorithm in one handle.** -/
theorem exists_handle_normal (j : Fin g) (hj : lo ≤ (j : ℕ)) (N : ℕ) :
    ∀ a c : ℤ, c.natAbs ≤ N → ∃ φ, Reach s lo φ ∧
      ∀ x : Fin g ⊕ Fin g → ℤ, x (.inl j) = a → x (.inr j) = c →
        φ x = setHandle x j (Int.gcd a c) 0 := by
  obtain ⟨R, hR, hRx⟩ := exists_turn (s := s) j hj
  induction N with
  | zero =>
    intro a c hc
    obtain rfl : c = 0 := Int.natAbs_eq_zero.1 (Nat.le_zero.1 hc)
    rcases le_or_gt 0 a with ha | ha
    · refine ⟨id, .refl, fun x hxa hxc => ?_⟩
      funext i
      rcases i with i | i <;> by_cases h : i = j <;> simp [h, hxa, hxc, abs_of_nonneg ha]
    · refine ⟨R ∘ R, hR.trans hR, fun x hxa hxc => ?_⟩
      simp only [Function.comp_apply, hRx]
      funext i
      rcases i with i | i <;> by_cases h : i = j <;> simp [h, hxa, hxc, abs_of_neg ha]
  | succ N ih =>
    intro a c hc
    by_cases h0 : c.natAbs ≤ N
    · exact ih a c h0
    have hc0 : c ≠ 0 := fun h => h0 (by simp [h])
    have hlt : (-(a % c)).natAbs ≤ N := by
      have h1 := Int.emod_nonneg a hc0
      have h2 := Int.emod_lt_abs a hc0
      rw [Int.abs_eq_natAbs] at h2
      omega
    obtain ⟨φ, hφ, hφx⟩ := ih c (-(a % c)) hlt
    refine ⟨φ ∘ R ∘ transvect (round ℤ g j) (-(a / c)),
      hφ.trans (hR.trans (.single _ (.round hj j.2))), fun x hxa hxc => ?_⟩
    have hm : a + -(a / c) * c = a % c := by rw [Int.emod_def]; ring
    have hgcd : Int.gcd c (-(a % c)) = Int.gcd a c := by
      rw [Int.gcd_neg, Int.gcd_comm c, ← hm, Int.gcd_add_mul_right_left]
    simp only [Function.comp_apply, transvect_round, hxa, hxc, hm, hRx]
    rw [hφx _ (by simp) (by simp), hgcd]
    funext i
    rcases i with i | i <;> by_cases h : i = j <;> simp [h]

/-- Every handle has a normal form. -/
theorem exists_handle_gcd (j : Fin g) (hj : lo ≤ (j : ℕ)) (a c : ℤ) :
    ∃ φ, Reach s lo φ ∧ ∀ x : Fin g ⊕ Fin g → ℤ, x (.inl j) = a → x (.inr j) = c →
      φ x = setHandle x j (Int.gcd a c) 0 :=
  exists_handle_normal j hj _ a c le_rfl

/-- **The mixing of two neighbouring handles.** -/
theorem exists_mix (hs : ∀ j, s j * s j = 1) {j k : Fin g} (hjk : (k : ℕ) = j + 1)
    (hj : lo ≤ (j : ℕ)) (m : ℤ) :
    ∃ φ, Reach s lo φ ∧ ∀ x, φ x =
      setHandle (setHandle x j (x (.inl j)) (x (.inr j) + m * x (.inl k))) k (x (.inl k))
        (x (.inr k) + m * x (.inl j)) := by
  have hne : j ≠ k := fun h => by simp [h] at hjk
  have hδ : IsGenerator (g := g) s lo (across ℤ g j + s j • across ℤ g k) :=
    hjk ▸ .join hj (hjk ▸ k.2)
  refine ⟨_, ((Reach.single (-(m * s j)) hδ).trans
    ((Reach.single (m * s j) (.across hj j.2)).trans
      (Reach.single (m * s j) (.across (show lo ≤ (k : ℕ) by omega) k.2)))), fun x => ?_⟩
  simp only [Function.comp_apply, transvect_join hjk, transvect_across]
  funext i
  rcases i with i | i <;> by_cases h : i = j <;> by_cases h' : i = k <;>
    simp [h, h', hne, hne.symm]
  all_goals first
    | linear_combination (m * x (.inl k)) * hs j
    | linear_combination (m * x (.inl j)) * hs j
    | linear_combination (m * s j * x (.inl k) + m * x (.inl j)) * hs j

/-- The multiples of the class round a hole, as a vector with one handle set. -/
theorem setHandle_zero_eq (j : Fin g) (d : ℤ) : setHandle 0 j d 0 = d • round ℤ g j := by
  funext i
  rcases i with i | i <;> by_cases h : i = j <;> simp [Surface.Chain.round, h, Fin.val_inj]

/-- A vector supported at one handle. -/
theorem eq_setHandle_zero {x : Fin g ⊕ Fin g → ℤ} (j : Fin g)
    (hx : ∀ i, i ≠ j → x (.inl i) = 0 ∧ x (.inr i) = 0) :
    x = setHandle 0 j (x (.inl j)) (x (.inr j)) := by
  funext i
  rcases i with i | i <;> by_cases h : i = j <;> simp [h]
  exacts [(hx i h).1, (hx i h).2]

/-- A vector supported at two neighbouring handles is carried to a multiple of the class round
the first. -/
theorem exists_merge (hs : ∀ j, s j * s j = 1) {j k : Fin g} (hjk : (k : ℕ) = j + 1)
    (hj : lo ≤ (j : ℕ)) (d d' : ℕ) :
    ∃ φ, Reach s lo φ ∧
      φ (setHandle (setHandle 0 j d 0) k d' 0) = (Int.gcd d d' : ℤ) • round ℤ g j := by
  have hne : j ≠ k := fun h => by simp [h] at hjk
  obtain ⟨E, hE, hEx⟩ := exists_mix (lo := lo) hs hjk hj 1
  obtain ⟨A, hA, hAx⟩ := exists_handle_gcd (s := s) j hj (d : ℤ) d'
  obtain ⟨B, hB, hBx⟩ := exists_handle_gcd (s := s) k (show lo ≤ (k : ℕ) by omega) (d' : ℤ) d
  obtain ⟨R, hR, hRx⟩ := exists_turn (s := s) k (show lo ≤ (k : ℕ) by omega)
  obtain ⟨E', hE', hE'x⟩ := exists_mix (lo := lo) hs hjk hj (1 : ℤ)
  refine ⟨E' ∘ R ∘ B ∘ A ∘ E, hE'.trans (hR.trans (hB.trans (hA.trans hE))), ?_⟩
  simp only [Function.comp_apply]
  rw [hEx, hAx _ (by simp [hne]) (by simp [hne]),
    hBx _ (by simp [hne, hne.symm]) (by simp [hne, hne.symm]), hRx, hE'x]
  funext i
  rcases i with i | i <;> by_cases h : i = j <;> by_cases h' : i = k <;>
    simp_all [Surface.Chain.round, Int.gcd_comm, Fin.val_inj]

/-- A vector supported from `lo` on is carried to a non-negative multiple of the class round the
handle `lo`. -/
theorem exists_reduce (hs : ∀ j, s j * s j = 1) (x : Fin g ⊕ Fin g → ℤ)
    (hx : ∀ i : Fin g, (i : ℕ) < lo → x (.inl i) = 0 ∧ x (.inr i) = 0) (hlo : lo < g) :
    ∃ φ, Reach s lo φ ∧ ∃ d : ℕ, φ x = (d : ℤ) • round ℤ g lo := by
  obtain ⟨n, hn⟩ : ∃ n, lo + n + 1 = g := ⟨g - lo - 1, by omega⟩
  induction n generalizing lo x with
  | zero =>
    obtain ⟨φ, hφ, hφx⟩ := exists_handle_gcd (s := s) (⟨lo, hlo⟩ : Fin g) le_rfl
      (x (.inl ⟨lo, hlo⟩)) (x (.inr ⟨lo, hlo⟩))
    refine ⟨φ, hφ, Int.gcd (x (.inl ⟨lo, hlo⟩)) (x (.inr ⟨lo, hlo⟩)), ?_⟩
    rw [hφx x rfl rfl, ← setHandle_zero_eq ⟨lo, hlo⟩]
    funext i
    rcases i with i | i <;> by_cases h : i = ⟨lo, hlo⟩ <;> simp [h]
    all_goals
      have h' : (i : ℕ) < lo := by
        have := Fin.val_ne_of_ne h
        simp only at this
        omega
    exacts [(hx i h').1, (hx i h').2]
  | succ n ih =>
    set j : Fin g := ⟨lo, hlo⟩
    set k : Fin g := ⟨lo + 1, by omega⟩
    obtain ⟨φ₁, hφ₁, hφ₁x⟩ := exists_handle_gcd (s := s) j le_rfl (x (.inl j)) (x (.inr j))
    -- the part from the next handle on
    have hysupp : ∀ i : Fin g, (i : ℕ) < lo + 1 →
        setHandle x j 0 0 (.inl i) = 0 ∧ setHandle x j 0 0 (.inr i) = 0 := by
      intro i hi
      by_cases h : i = j
      · simp [h]
      · have h' : (i : ℕ) < lo := by
          have := Fin.val_ne_of_ne h
          simp only [j] at this
          omega
        simp [h, (hx i h').1, (hx i h').2]
    obtain ⟨φ₂, hφ₂, d', hφ₂y⟩ := ih _ hysupp (by omega) (by omega)
    obtain ⟨M, hM, hMx⟩ := exists_merge hs (show (k : ℕ) = j + 1 from rfl) (le_refl lo)
      (Int.gcd (x (.inl j)) (x (.inr j))) d'
    refine ⟨M ∘ φ₂ ∘ φ₁, hM.trans ((hφ₂.mono (by omega)).trans hφ₁),
      Int.gcd (Int.gcd (x (.inl j)) (x (.inr j)) : ℤ) d', ?_⟩
    have hjk : j ≠ k := by simp [j, k, Fin.ext_iff]
    have hsplit : setHandle x j (Int.gcd (x (.inl j)) (x (.inr j)) : ℤ) 0 =
        (Int.gcd (x (.inl j)) (x (.inr j)) : ℤ) • round ℤ g j + setHandle x j 0 0 := by
      rw [← setHandle_zero_eq]
      funext i
      rcases i with i | i <;> by_cases h : i = j <;> simp [h]
    simp only [Function.comp_apply]
    rw [hφ₁x x rfl rfl, hsplit, hφ₂.map_add, hφ₂y, hφ₂.apply_of_support, ← hMx]
    · congr 1
      rw [← setHandle_zero_eq j, show (lo + 1 : ℕ) = (k : ℕ) from rfl, ← setHandle_zero_eq k]
      funext i
      rcases i with i | i <;> by_cases h : i = j <;> by_cases h' : i = k <;>
        simp [h, h', hjk, hjk.symm]
    · intro i hi
      simp [Surface.Chain.round, show (i : ℕ) ≠ j by simp only [j]; omega]

/-- A vector pairing to `1` with the class round the handle `k` is carried to the class across it,
with the class round it kept. -/
theorem exists_second (hs : ∀ j, s j * s j = 1) (k : Fin g) (w : Fin g ⊕ Fin g → ℤ)
    (hw : ∀ i : Fin g, (i : ℕ) < k → w (.inl i) = 0 ∧ w (.inr i) = 0) (hwk : w (.inr k) = 1) :
    ∃ β, Reach s k β ∧ β (round ℤ g k) = round ℤ g k ∧ β w = across ℤ g k := by
  set T := transvect (round ℤ g k) (-(w (.inl k))) with hT
  have hTr : Reach s k T := .single _ (.round le_rfl k.2)
  have hTv : T (round ℤ g k) = round ℤ g k := transvect_of_form_eq_zero _ (form_round_round _ _)
  have hTw : T w = across ℤ g k + setHandle w k 0 0 := by
    rw [hT, transvect_round]
    funext i
    rcases i with i | i <;> by_cases h : i = k <;>
      simp [Surface.Chain.across, h, hwk, Fin.val_inj]
  rcases Nat.lt_or_ge ((k : ℕ) + 1) g with hk1 | hk1
  · set l : Fin g := ⟨k + 1, hk1⟩
    have hne : k ≠ l := by simp [l, Fin.ext_iff]
    have hys : ∀ i : Fin g, (i : ℕ) < k + 1 →
        setHandle w k 0 0 (.inl i) = 0 ∧ setHandle w k 0 0 (.inr i) = 0 := by
      intro i hi
      by_cases h : i = k
      · simp [h]
      · have h' : (i : ℕ) < k := by
          have := Fin.val_ne_of_ne h
          omega
        simp [h, (hw i h').1, (hw i h').2]
    obtain ⟨γ, hγ, e, hγy⟩ := exists_reduce hs _ hys hk1
    have hfix : γ (across ℤ g k) = across ℤ g k := hγ.apply_of_support fun i hi => by
      simp [Surface.Chain.across, show (i : ℕ) ≠ k by omega]
    have hfix' : γ (round ℤ g k) = round ℤ g k := hγ.apply_of_support fun i hi => by
      simp [Surface.Chain.round, show (i : ℕ) ≠ k by omega]
    obtain ⟨Q, hQ, hQx⟩ := exists_turn (s := s) l (show (k : ℕ) ≤ k + 1 by omega)
    obtain ⟨R, hR, hRx⟩ := exists_turn (s := s) k (le_refl (k : ℕ))
    obtain ⟨R', hR', hR'x⟩ := hR.exists_leftInverse
    obtain ⟨E, hE, hEx⟩ := exists_mix (lo := (k : ℕ)) hs (show (l : ℕ) = k + 1 from rfl) le_rfl
      (e : ℤ)
    refine ⟨R' ∘ E ∘ R ∘ Q ∘ γ ∘ T, hR'.trans (hE.trans (hR.trans (hQ.trans
      ((hγ.mono (by omega)).trans hTr)))), ?_, ?_⟩
    · simp only [Function.comp_apply, hTv, hfix']
      refine Eq.trans (congrArg R' ?_) (hR'x _)
      simp only [hQx, hRx, hEx]
      funext i
      rcases i with i | i <;> by_cases h : i = k <;> by_cases h' : i = l <;>
        simp [Surface.Chain.round, h, h', hne, hne.symm, Fin.val_inj]
    · simp only [Function.comp_apply, hTw, hγ.map_add, hfix, hγy]
      refine Eq.trans (congrArg R' ?_) (hR'x _)
      rw [show (k : ℕ) + 1 = (l : ℕ) from rfl]
      simp only [hQx, hRx, hEx]
      funext i
      rcases i with i | i <;> by_cases h : i = k <;> by_cases h' : i = l <;>
        simp [Surface.Chain.round, Surface.Chain.across, h, h', hne, hne.symm, Fin.val_inj]
  · refine ⟨T, hTr, hTv, ?_⟩
    rw [hTw, add_eq_left]
    funext i
    rcases i with i | i <;> by_cases h : i = k <;> simp [h]
    all_goals
      have h' : (i : ℕ) < k := by
        have := Fin.val_ne_of_ne h
        omega
    exacts [(hw i h').1, (hw i h').2]

/-- The standard basis. -/
def standardFrame (i : Fin g ⊕ Fin g) : Fin g ⊕ Fin g → ℤ := Pi.single i 1

/-- The members of the standard basis are the classes round and across the holes. -/
theorem standardFrame_eq (i : Fin g) :
    standardFrame (.inl i) = round ℤ g i ∧ standardFrame (.inr i) = across ℤ g i := by
  constructor <;> funext j <;> rcases j with j | j <;>
    simp [standardFrame, Surface.Chain.round, Surface.Chain.across, Pi.single_apply, Fin.ext_iff]

/-- **The products of transvections are transitive on symplectic frames.**  A property of the
standard basis which is kept by the transvections along the generators holds for every family with
the values of the standard form. -/
theorem symplecticFrame_induction (hs : ∀ j, s j * s j = 1)
    (P : (Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℤ) → Prop) (h₀ : P standardFrame)
    (hstep : ∀ f v (n : ℤ), IsGenerator s 0 v → P f → P fun i => transvect v n (f i))
    (f : Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℤ)
    (hf : ∀ i j, form ℤ g (f i) (f j) = form ℤ g (standardFrame i) (standardFrame j)) : P f := by
  have key : ∀ k ≤ g, ∃ φ, Reach s 0 φ ∧ ∀ i : Fin g, (i : ℕ) < k →
      φ (f (.inl i)) = round ℤ g i ∧ φ (f (.inr i)) = across ℤ g i := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨id, .refl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨φ, hφ, hφf⟩ := ih (by omega)
      set i₀ : Fin g := ⟨k, by omega⟩
      have hvw : form ℤ g (φ (f (.inl i₀))) (φ (f (.inr i₀))) = 1 := by
        rw [hφ.form_eq, hf, (standardFrame_eq i₀).1, (standardFrame_eq i₀).2,
          form_round_across i₀.2, if_pos rfl]
      have hsupp : ∀ (u : Fin g ⊕ Fin g),
          (∀ i : Fin g, (i : ℕ) < k → form ℤ g (standardFrame (.inl i)) (standardFrame u) = 0 ∧
            form ℤ g (standardFrame (.inr i)) (standardFrame u) = 0) →
          ∀ i : Fin g, (i : ℕ) < k → φ (f u) (.inl i) = 0 ∧ φ (f u) (.inr i) = 0 := by
        intro u hu i hi
        obtain ⟨h1, h2⟩ := hu i hi
        rw [← hf, ← hφ.form_eq, (hφf i hi).1, form_round_left i.2] at h1
        rw [← hf, ← hφ.form_eq, (hφf i hi).2, form_across_left i.2, neg_eq_zero] at h2
        exact ⟨h2, h1⟩
      have hsv := hsupp (.inl i₀) fun i hi => by
        rw [(standardFrame_eq i).1, (standardFrame_eq i).2, (standardFrame_eq i₀).1,
          form_round_round, form_across_round _ i₀.2, if_neg (show k ≠ i by omega)]
        exact ⟨rfl, rfl⟩
      have hsw := hsupp (.inr i₀) fun i hi => by
        rw [(standardFrame_eq i).1, (standardFrame_eq i).2, (standardFrame_eq i₀).2,
          form_across_across, form_round_across i.2, if_neg (show (i : ℕ) ≠ k by omega)]
        exact ⟨rfl, rfl⟩
      obtain ⟨α, hα, d, hαv⟩ := exists_reduce hs _ hsv (show k < g by omega)
      set w₁ := α (φ (f (.inr i₀)))
      have hd : (d : ℤ) * w₁ (.inr i₀) = 1 := by
        rw [← hvw, ← hα.form_eq, hαv, map_smul, LinearMap.smul_apply, form_round_left i₀.2,
          smul_eq_mul]
      have hd1 : d = 1 := by
        exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg d) hd
      rw [hd1, Nat.cast_one, one_mul] at hd
      rw [hd1, Nat.cast_one, one_smul] at hαv
      obtain ⟨β, hβ, hβv, hβw⟩ := exists_second hs i₀ w₁ (fun i hi => by
        simp only [w₁, (hα.apply_eq (φ (f (.inr i₀))) hi).1, (hα.apply_eq (φ (f (.inr i₀))) hi).2]
        exact hsw i hi) hd
      refine ⟨β ∘ α ∘ φ, (hβ.mono (Nat.zero_le _)).trans ((hα.mono (Nat.zero_le _)).trans hφ),
        fun i hi => ?_⟩
      simp only [Function.comp_apply]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · rw [(hφf i h).1, (hφf i h).2]
        have hfix : ∀ z : Fin g ⊕ Fin g → ℤ,
            (∀ j : Fin g, k ≤ (j : ℕ) → z (.inl j) = 0 ∧ z (.inr j) = 0) → β (α z) = z :=
          fun z hz => by rw [hα.apply_of_support hz, hβ.apply_of_support hz]
        exact ⟨hfix _ fun j hj => by simp [Surface.Chain.round, show (j : ℕ) ≠ i by omega],
          hfix _ fun j hj => by simp [Surface.Chain.across, show (j : ℕ) ≠ i by omega]⟩
      · obtain rfl : i = i₀ := Fin.ext h
        exact ⟨(congrArg β hαv).trans hβv, hβw⟩
  obtain ⟨φ, hφ, hφf⟩ := key g le_rfl
  obtain ⟨ψ, hψ, hψφ⟩ := hφ.exists_leftInverse
  have hrun : ∀ ψ, Reach s 0 ψ → P fun i => ψ (standardFrame i) := by
    intro ψ hψ
    induction hψ with
    | refl => exact h₀
    | step n hv _ ih => exact hstep _ _ n hv ih
  convert hrun ψ hψ with i
  rcases i with i | i
  · rw [(standardFrame_eq i).1, ← (hφf i i.2).1, hψφ]
  · rw [(standardFrame_eq i).2, ← (hφf i i.2).2, hψφ]

end TopologicalFour.InfiniteCyclic.Derivative
