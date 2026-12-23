/-
The matrices of one cup over one cap between two neighbouring sites of a two-colour row.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.BigOperators

/-!
# The matrices of the arcs between neighbouring sites

On two-colourings of `n` sites let `arcMat n s` be the matrix of a cup over a cap on the sites
`s`, `s + 1`, with strands elsewhere. These matrices satisfy the Temperley–Lieb relations with
loop value `2`, and a matrix that leaves the site `s + 1` untouched has the trace of its product
with `arcMat n s` equal to half its trace.

## Main results

* `TemperleyLiebB.ArcMatrix.arcMat_mul_self`, `arcMat_braid`, `arcMat_comm`: the relations.
* `TemperleyLiebB.ArcMatrix.two_mul_trace_mul_arcMat`: the Markov property.
-/

namespace TemperleyLiebB.ArcMatrix

variable {n : ℕ}


/-- The colouring `α` with the colour `b` at the sites `s` and `s + 1`. -/
def setPair (s : Fin n) (α : Fin n → Bool) (b : Bool) : Fin n → Bool :=
  fun t => if (t : ℕ) = s ∨ (t : ℕ) = s + 1 then b else α t

open Classical in
/-- The matrix of a cup over a cap on the sites `s`, `s + 1` of `n` sites. -/
noncomputable def arcMat (n : ℕ) (s : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℤ :=
  fun α β =>
    if (∀ t u : Fin n, (t : ℕ) = s → (u : ℕ) = s + 1 → α t = α u ∧ β t = β u) ∧
      (∀ t : Fin n, (t : ℕ) ≠ s → (t : ℕ) ≠ s + 1 → α t = β t) then 1 else 0

/-- A row of `arcMat` is supported on the colourings `setPair s α b`. -/
theorem arcMat_mul_apply {s : Fin n} (hs : (s : ℕ) + 1 < n)
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℤ) (α γ : Fin n → Bool) :
    (arcMat n s * M) α γ =
      if α s = α ⟨s + 1, hs⟩ then M (setPair s α true) γ + M (setPair s α false) γ else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases hα : α s = α ⟨s + 1, hs⟩
  · rw [if_pos hα]
    have hne : setPair s α true ≠ setPair s α false := fun e => by
      have := congrFun e s
      simp [setPair] at this
    rw [Finset.sum_eq_add (setPair s α true) (setPair s α false) hne]
    · have h1 : ∀ b, arcMat n s α (setPair s α b) = 1 := fun b => by
        refine if_pos ⟨fun t u ht hu => ?_, fun t h1 h2 => (if_neg (by simp [h1, h2])).symm⟩
        rw [show t = s from Fin.ext ht, show u = ⟨s + 1, hs⟩ from Fin.ext hu]
        simp [setPair, hα]
      rw [h1, h1, one_mul, one_mul]
    · intro β _ hβ
      rw [arcMat, if_neg ?_, zero_mul]
      rintro ⟨h1, h2⟩
      have key : β = setPair s α (β s) := funext fun t => by
        by_cases ht : (t : ℕ) = s
        · rw [setPair, if_pos (Or.inl ht), Fin.ext ht]
        · by_cases ht' : (t : ℕ) = s + 1
          · rw [setPair, if_pos (Or.inr ht'), ← (h1 s t rfl ht').2]
          · rw [setPair, if_neg (by simp [ht, ht']), h2 t ht ht']
      cases hb : β s <;> rw [hb] at key
      exacts [hβ.2 key, hβ.1 key]
    · simp
    · simp
  · rw [if_neg hα]
    refine Finset.sum_eq_zero fun β _ => ?_
    rw [arcMat, if_neg fun h => hα (h.1 s ⟨s + 1, hs⟩ rfl rfl).1, zero_mul]

/-- An entry of `arcMat` at a pair of the sites. -/
theorem arcMat_apply {s : Fin n} (hs : (s : ℕ) + 1 < n) (α β : Fin n → Bool) :
    arcMat n s α β = if α s = α ⟨s + 1, hs⟩ ∧ β s = β ⟨s + 1, hs⟩ ∧
      (∀ t : Fin n, (t : ℕ) ≠ s → (t : ℕ) ≠ s + 1 → α t = β t) then 1 else 0 := by
  classical
  refine if_congr ⟨fun h => ⟨(h.1 s ⟨s + 1, hs⟩ rfl rfl).1, (h.1 s ⟨s + 1, hs⟩ rfl rfl).2, h.2⟩,
    fun h => ⟨fun t u ht hu => ?_, h.2.2⟩⟩ rfl rfl
  rw [show t = s from Fin.ext ht, show u = ⟨s + 1, hs⟩ from Fin.ext hu]
  exact ⟨h.1, h.2.1⟩

/-- A cup over a cap squares to twice itself. -/
theorem arcMat_mul_self {s : ℕ} (hs : s + 1 < n) : arcMat n s * arcMat n s = 2 • arcMat n s := by
  obtain ⟨s, rfl⟩ : ∃ t : Fin n, (t : ℕ) = s := ⟨⟨s, by omega⟩, rfl⟩
  ext α γ
  rw [arcMat_mul_apply hs, Matrix.smul_apply, arcMat_apply hs α γ]
  have h1 : ∀ b, arcMat n s (setPair s α b) γ =
      if γ s = γ ⟨s + 1, hs⟩ ∧ (∀ t : Fin n, (t : ℕ) ≠ s → (t : ℕ) ≠ s + 1 → α t = γ t)
      then 1 else 0 := fun b => by
    rw [arcMat_apply hs]
    refine if_congr ⟨fun h => ⟨h.2.1, fun t ht ht' => ?_⟩,
      fun h => ⟨by simp [setPair], h.1, fun t ht ht' => ?_⟩⟩ rfl rfl
    · simpa [setPair, ht, ht'] using h.2.2 t ht ht'
    · simpa [setPair, ht, ht'] using h.2 t ht ht'
  rw [h1, h1]
  by_cases hα : α s = α ⟨s + 1, hs⟩
  · simp only [hα, true_and, if_true]
    split_ifs <;> simp
  · simp [hα]

/-- The braid relation with the left site in the middle. -/
theorem arcMat_braid {s : ℕ} (hs : s + 2 < n) :
    arcMat n (s + 1) * arcMat n s * arcMat n (s + 1) = arcMat n (s + 1) := by
  obtain ⟨x, rfl⟩ : ∃ t : Fin n, (t : ℕ) = s := ⟨⟨s, by omega⟩, rfl⟩
  let y : Fin n := ⟨x + 1, by omega⟩
  have hy : (y : ℕ) + 1 < n := hs
  show arcMat n y * arcMat n x * arcMat n y = arcMat n y
  ext α γ
  rw [Matrix.mul_assoc, arcMat_mul_apply hy, arcMat_apply hy α γ]
  simp only [arcMat_mul_apply (show (x : ℕ) + 1 < n by omega)]
  have e1 : ∀ b, setPair y α b x = α x ∧ setPair y α b ⟨x + 1, by omega⟩ = b := fun b => by
    simp only [setPair, y]
    exact ⟨if_neg (by omega), if_pos (by simp)⟩
  have e2 : ∀ b c, α x = b → arcMat n y (setPair x (setPair y α b) c) γ =
      if c = b ∧ (γ y = γ ⟨y + 1, hy⟩ ∧
        (∀ t : Fin n, (t : ℕ) ≠ y → (t : ℕ) ≠ y + 1 → α t = γ t)) then 1 else 0 := fun b c hb => by
    rw [arcMat_apply hy]
    have h1 : setPair x (setPair y α b) c y = c := by simp [setPair, y]
    have h2 : setPair x (setPair y α b) c ⟨y + 1, hy⟩ = b := by
      simp only [setPair, y]
      rw [if_neg (by omega), if_pos (by simp)]
    rw [h1, h2]
    refine if_congr (and_congr_right fun hcb => and_congr Iff.rfl (forall_congr' fun t =>
      imp_congr_right fun ht => imp_congr_right fun ht' => ?_)) rfl rfl
    by_cases htx : t = x
    · simp [setPair, htx, hcb, hb]
    · have htx' : (t : ℕ) ≠ x := fun h => htx (Fin.ext h)
      simp only [setPair, y] at ht ht' ⊢
      rw [if_neg (by omega), if_neg (by omega)]
  simp only [e1]
  have e4 : ∀ b, (if α x = b then arcMat n y (setPair x (setPair y α b) true) γ +
      arcMat n y (setPair x (setPair y α b) false) γ else 0) = if α x = b ∧
        (γ y = γ ⟨y + 1, hy⟩ ∧ (∀ t : Fin n, (t : ℕ) ≠ y → (t : ℕ) ≠ y + 1 → α t = γ t))
        then 1 else 0 := fun b => by
    by_cases hb : α x = b
    · rw [if_pos hb, e2 b _ hb, e2 b _ hb]
      cases b <;> simp [hb]
    · rw [if_neg hb, if_neg fun h => hb h.1]
  rw [e4, e4]
  cases α x <;> simp [ite_and]

/-- The braid relation with the right site in the middle. -/
theorem arcMat_braid_left {s : ℕ} (hs : s + 2 < n) :
    arcMat n s * arcMat n (s + 1) * arcMat n s = arcMat n s := by
  obtain ⟨y, rfl⟩ : ∃ t : Fin n, (t : ℕ) = s := ⟨⟨s, by omega⟩, rfl⟩
  let x : Fin n := ⟨y + 1, by omega⟩
  have hx : (x : ℕ) + 1 < n := hs
  have hy : (y : ℕ) + 1 < n := by omega
  let z : Fin n := ⟨x + 1, hx⟩
  show arcMat n y * arcMat n x * arcMat n y = arcMat n y
  ext α γ
  rw [Matrix.mul_assoc, arcMat_mul_apply hy, arcMat_apply hy α γ]
  simp only [arcMat_mul_apply hx]
  have e1 : ∀ b, setPair y α b x = b ∧ setPair y α b z = α z := fun b => by
    simp only [setPair, x, z]
    exact ⟨if_pos (by simp), if_neg (by omega)⟩
  have e2 : ∀ b c, α z = b → arcMat n y (setPair x (setPair y α b) c) γ =
      if c = b ∧ (γ y = γ x ∧
        (∀ t : Fin n, (t : ℕ) ≠ y → (t : ℕ) ≠ y + 1 → α t = γ t)) then 1 else 0 := fun b c hb => by
    rw [arcMat_apply hy]
    have h1 : setPair x (setPair y α b) c y = b := by
      simp only [setPair, x]
      rw [if_neg (by omega), if_pos (by simp)]
    have h2 : setPair x (setPair y α b) c ⟨y + 1, hy⟩ = c := by simp [setPair, x]
    rw [h1, h2]
    refine if_congr ((and_congr eq_comm Iff.rfl).trans (and_congr_right fun hcb =>
      and_congr Iff.rfl (forall_congr' fun t => imp_congr_right fun ht =>
        imp_congr_right fun ht' => ?_))) rfl rfl
    by_cases htz : t = z
    · simp [setPair, htz, z, x, hcb, hb]
    · have htz' : (t : ℕ) ≠ (x : ℕ) + 1 := fun h => htz (Fin.ext h)
      simp only [setPair, x] at ht ht' htz' ⊢
      rw [if_neg (by omega), if_neg (by omega)]
  have e4 : ∀ b, (if b = α z then arcMat n y (setPair x (setPair y α b) true) γ +
      arcMat n y (setPair x (setPair y α b) false) γ else 0) = if b = α z ∧
        (γ y = γ x ∧ (∀ t : Fin n, (t : ℕ) ≠ y → (t : ℕ) ≠ y + 1 → α t = γ t))
        then 1 else 0 := fun b => by
    by_cases hb : b = α z
    · rw [if_pos hb, e2 b _ hb.symm, e2 b _ hb.symm]
      cases b <;> simp [← hb]
    · rw [if_neg hb, if_neg fun h => hb h.1]
  simp only [show (⟨(x : ℕ) + 1, hx⟩ : Fin n) = z from rfl, e1]
  rw [e4, e4]
  cases α z <;> simp [ite_and, show (⟨(y : ℕ) + 1, hy⟩ : Fin n) = x from rfl]

/-- Cups over caps two or more sites apart commute. -/
theorem arcMat_comm {s t : ℕ} (hst : s + 2 ≤ t) (ht : t + 1 < n) :
    arcMat n s * arcMat n t = arcMat n t * arcMat n s := by
  obtain ⟨x, rfl⟩ : ∃ u : Fin n, (u : ℕ) = s := ⟨⟨s, by omega⟩, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ u : Fin n, (u : ℕ) = t := ⟨⟨t, by omega⟩, rfl⟩
  have hs : (x : ℕ) + 1 < n := by omega
  have key : ∀ (p q : Fin n) (hp : (p : ℕ) + 1 < n) (hq : (q : ℕ) + 1 < n)
      (_ : (p : ℕ) + 2 ≤ q ∨ (q : ℕ) + 2 ≤ p) (α γ : Fin n → Bool),
      (arcMat n p * arcMat n q) α γ =
        if (α p = α ⟨p + 1, hp⟩ ∧ α q = α ⟨q + 1, hq⟩) ∧
          (γ p = γ ⟨p + 1, hp⟩ ∧ γ q = γ ⟨q + 1, hq⟩) ∧
          ∀ u : Fin n, ((u : ℕ) ≠ p ∧ (u : ℕ) ≠ p + 1) → ((u : ℕ) ≠ q ∧ (u : ℕ) ≠ q + 1) →
            α u = γ u then 1 else 0 := by
    intro p q hp hq hpq α γ
    rw [arcMat_mul_apply hp]
    by_cases hα : α p = α ⟨p + 1, hp⟩
    · rw [if_pos hα, arcMat_apply hq, arcMat_apply hq]
      have h1 : ∀ b, setPair p α b q = α q ∧ setPair p α b ⟨q + 1, hq⟩ = α ⟨q + 1, hq⟩ := fun b =>
        ⟨if_neg (by omega), if_neg (by simp only; omega)⟩
      have h2 : ∀ b, (∀ u : Fin n, (u : ℕ) ≠ q → (u : ℕ) ≠ q + 1 → setPair p α b u = γ u) ↔
          (γ p = b ∧ γ ⟨p + 1, hp⟩ = b) ∧ ∀ u : Fin n, ((u : ℕ) ≠ p ∧ (u : ℕ) ≠ p + 1) →
            ((u : ℕ) ≠ q ∧ (u : ℕ) ≠ q + 1) → α u = γ u := fun b => by
        constructor
        · intro h
          refine ⟨⟨?_, ?_⟩, fun u hu hu' => ?_⟩
          · rw [← h p (by omega) (by omega)]; simp [setPair]
          · rw [← h ⟨p + 1, hp⟩ (by simp only; omega) (by simp only; omega)]; simp [setPair]
          · simpa [setPair, hu.1, hu.2] using h u hu'.1 hu'.2
        · rintro ⟨⟨g1, g2⟩, h⟩ u hu hu'
          by_cases a1 : (u : ℕ) = p
          · rw [Fin.ext a1, g1]; simp [setPair]
          · by_cases a2 : (u : ℕ) = p + 1
            · rw [show u = ⟨p + 1, hp⟩ from Fin.ext a2, g2]; simp [setPair]
            · rw [← h u ⟨a1, a2⟩ ⟨hu, hu'⟩]; simp [setPair, a1, a2]
      simp only [h1, h2, hα, true_and]
      cases hγp : γ p <;> cases hγp' : γ ⟨p + 1, hp⟩ <;> simp
    · simp [hα]
  ext α γ
  rw [key x y hs ht (Or.inl hst), key y x ht hs (Or.inr hst)]
  refine if_congr ⟨fun h => ⟨h.1.symm, h.2.1.symm, fun u a b => h.2.2 u b a⟩,
    fun h => ⟨h.1.symm, h.2.1.symm, fun u a b => h.2.2 u b a⟩⟩ rfl rfl

/-- The colouring with the colour at the site `t` changed. -/
def flipSite (t : Fin n) (α : Fin n → Bool) : Fin n → Bool :=
  Function.update α t (!α t)

/-- A matrix does not touch the site `t`: it keeps the colour there and does not depend on it. -/
structure IsFreeAt (t : Fin n) (M : Matrix (Fin n → Bool) (Fin n → Bool) ℤ) : Prop where
  /-- The colour at `t` is kept. -/
  diag : ∀ α β, α t ≠ β t → M α β = 0
  /-- The colour at `t` does not matter. -/
  flip : ∀ α β, M (flipSite t α) (flipSite t β) = M α β

/-- Changing the colour at a site twice gives the colouring back. -/
theorem flipSite_flipSite (t : Fin n) (α : Fin n → Bool) : flipSite t (flipSite t α) = α := by
  simp [flipSite]

/-- The unit touches no site. -/
theorem isFreeAt_one (t : Fin n) : IsFreeAt t 1 := by
  refine ⟨fun α β h => Matrix.one_apply_ne fun e => h (by rw [e]), fun α β => ?_⟩
  by_cases h : α = β
  · rw [h, Matrix.one_apply_eq, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne fun e => h ?_]
    rw [← flipSite_flipSite t α, e, flipSite_flipSite]

/-- The product of two matrices that do not touch a site does not touch it. -/
theorem IsFreeAt.mul {t : Fin n} {M M' : Matrix (Fin n → Bool) (Fin n → Bool) ℤ}
    (h : IsFreeAt t M) (h' : IsFreeAt t M') : IsFreeAt t (M * M') := by
  refine ⟨fun α γ hne => ?_, fun α γ => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun β _ => ?_
    by_cases h1 : α t = β t
    · rw [h'.diag β γ (h1 ▸ hne), mul_zero]
    · rw [h.diag α β h1, zero_mul]
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    exact (Fintype.sum_bijective (flipSite t) (Function.Involutive.bijective (flipSite_flipSite t))
      _ _ fun β => by rw [h.flip, h'.flip]).symm

/-- A matrix with a nonzero multiple that does not touch a site does not touch it. -/
theorem IsFreeAt.of_smul {t : Fin n} {M : Matrix (Fin n → Bool) (Fin n → Bool) ℤ} {c : ℤ}
    (hc : c ≠ 0) (h : IsFreeAt t (c • M)) : IsFreeAt t M := by
  refine ⟨fun α β hne => ?_, fun α β => ?_⟩
  · simpa [hc] using h.diag α β hne
  · simpa [hc] using h.flip α β

/-- A cup over a cap touches only its two sites. -/
theorem isFreeAt_arcMat {s : ℕ} {t : Fin n} (h1 : (t : ℕ) ≠ s)
    (h2 : (t : ℕ) ≠ s + 1) : IsFreeAt t (arcMat n s) := by
  classical
  have hu : ∀ (α : Fin n → Bool) {u : Fin n}, u ≠ t → flipSite t α u = α u := fun α u h =>
    Function.update_of_ne h _ _
  refine ⟨fun α β hne => if_neg fun h => hne (h.2 t h1 h2), fun α β => if_congr ?_ rfl rfl⟩
  refine and_congr (forall_congr' fun u => forall_congr' fun v => imp_congr_right fun a =>
    imp_congr_right fun b => ?_) (forall_congr' fun u => imp_congr_right fun a =>
    imp_congr_right fun b => ?_)
  · rw [hu α (u := u) (by rintro rfl; exact h1 a), hu α (u := v) (by rintro rfl; exact h2 b),
      hu β (u := u) (by rintro rfl; exact h1 a), hu β (u := v) (by rintro rfl; exact h2 b)]
  · by_cases h : u = t
    · subst h; simp [flipSite]
    · rw [hu α h, hu β h]

/-- **The Markov property.** A matrix that does not touch the site `s + 1` has twice the trace of
its product with the cup over the cap on `s`, `s + 1` equal to its trace. -/
theorem two_mul_trace_mul_arcMat {s : Fin n} (hs : (s : ℕ) + 1 < n)
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℤ} (hM : IsFreeAt ⟨s + 1, hs⟩ M) :
    2 * (M * arcMat n s).trace = M.trace := by
  classical
  let t : Fin n := ⟨s + 1, hs⟩
  have hst : s ≠ t := fun e => by simpa [t] using congrArg Fin.val e
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag, arcMat_mul_apply hs]
  have hz : ∀ α b, b ≠ α t → M (setPair s α b) α = 0 := fun α b hb =>
    hM.diag _ _ (by simp [setPair, t, hb])
  have hself : ∀ α, α s = α t → setPair s α (α t) = α := fun α h => funext fun u => by
    unfold setPair
    split_ifs with hu
    · rcases hu with hu | hu
      · rw [Fin.ext hu, h]
      · rw [show u = t from Fin.ext hu]
    · rfl
  have e : ∀ α : Fin n → Bool,
      (if α s = α t then M (setPair s α true) α + M (setPair s α false) α else 0) =
        if α s = α t then M α α else 0 := fun α => by
    split_ifs with h
    · cases hb : α t <;> have hs' := hself α h <;> rw [hb] at hs'
      · rw [hz α true (by simp [hb]), zero_add, hs']
      · rw [hz α false (by simp [hb]), add_zero, hs']
    · rfl
  rw [Finset.sum_congr rfl fun α _ => e α, two_mul]
  have hflip : ∑ α : Fin n → Bool, (if α s = α t then M α α else 0) =
      ∑ α : Fin n → Bool, (if α s = α t then 0 else M α α) :=
    Fintype.sum_bijective (flipSite t) (Function.Involutive.bijective (flipSite_flipSite t)) _ _
      fun α => by
        have h1 : flipSite t α s = α s := Function.update_of_ne hst _ _
        have h2 : flipSite t α t = !α t := Function.update_self _ _ _
        rw [h1, h2, hM.flip]
        cases α s <;> cases α t <;> simp
  conv_lhs => arg 2; rw [hflip]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => by split_ifs <;> simp

end TemperleyLiebB.ArcMatrix
