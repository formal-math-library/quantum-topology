import Canon.Lemmas.CubicCode.LatticeExcitation
import Canon.Quantum.CubicCode.Lattice
import Mathlib.Tactic.FinCases

/-!
# Point and line operators against the cubic code

A Pauli operator on the qubits of `ℤ³`, taken up to phase, may have infinite support; it is then a
function to `ZMod 2 × ZMod 2`. Its anticommutation with a generator of the cubic code is the finite
sum over the eight corners of a cube. Nothing but the identity commutes with all generators among
the operators on one site and among the operators on a line of period one.

## Main results

* `StandardForms.CubicCode.eq_zero_of_site`: operators on one site.
* `StandardForms.CubicCode.eq_zero_of_line`: operators on a line of period one.
-/

open Quantum Quantum.CubicCode

namespace StandardForms

namespace CubicCode

/-- The pattern of a generator of `X`-type against any function on the qubits is a syndrome. -/
theorem sum_generator_inl (l : Qubit ℤ → ZMod 2 × ZMod 2) (v : Fin 3 → ℤ) :
    ((generator (Sum.inl v)).sum fun i a => a.1 * (l i).2 + a.2 * (l i).1) =
      _root_.CubicCode.syndrome (fun u => (l (-u, 1)).2) (fun u => (l (-u, 0)).2) (-v) := by
  classical
  rw [generator, Sum.elim_inl, Finsupp.sum_mapRange_index (by simp)]
  simp [xPattern, xOffsets, _root_.CubicCode.syndrome, Fin.sum_univ_two, Finsupp.sum_add_index',
    Finsupp.sum_single_index, add_mul, sub_eq_add_neg]
  ring_nf

/-- The pattern of a generator of `Z`-type against any function on the qubits is a syndrome. -/
theorem sum_generator_inr (l : Qubit ℤ → ZMod 2 × ZMod 2) (v : Fin 3 → ℤ) :
    ((generator (Sum.inr v)).sum fun i a => a.1 * (l i).2 + a.2 * (l i).1) =
      _root_.CubicCode.syndrome (fun u => (l (u, 0)).1) (fun u => (l (u, 1)).1) v := by
  classical
  rw [generator, Sum.elim_inr, Finsupp.sum_mapRange_index (by simp)]
  simp [zPattern, zOffsets, _root_.CubicCode.syndrome, Fin.sum_univ_two, Finsupp.sum_add_index',
    Finsupp.sum_single_index, add_mul, sub_eq_add_neg]
  ring_nf

/-- Two patterns of flips on one site have no syndrome only if both are empty. -/
theorem syndrome_site_eq_zero {p q : (Fin 3 → ℤ) → ZMod 2} {c : Fin 3 → ℤ}
    (hp : ∀ u, u ≠ c → p u = 0) (hq : ∀ u, u ≠ c → q u = 0)
    (h : ∀ v, _root_.CubicCode.syndrome p q v = 0) : p = 0 ∧ q = 0 := by
  have hne : ∀ a : Fin 3 → ℤ, a ≠ 0 → c + a ≠ c := fun a ha he => ha (add_eq_left.mp he)
  have h1 := h (c + Pi.single 0 1)
  have h2 := h (c + (Pi.single 0 1 + Pi.single 1 1))
  simp only [_root_.CubicCode.syndrome, add_sub_assoc, sub_self, add_zero] at h1 h2
  rw [hp _ (hne _ (by decide)), hp _ (hne _ (by decide)), hp _ (hne _ (by decide)),
    hq _ (hne _ (by decide)), hq _ (hne _ (by decide)), hq _ (hne _ (by decide)),
    hq _ (hne _ (by decide))] at h1
  rw [hp _ (hne _ (by decide)), hp _ (hne _ (by decide)), hp _ (hne _ (by decide)),
    hp _ (hne _ (by decide)), hq _ (hne _ (by decide)), hq _ (hne _ (by decide)),
    hq _ (hne _ (by decide))] at h2
  simp only [zero_add, add_zero] at h1 h2
  exact ⟨funext fun u => if hu : u = c then hu ▸ h1 else hp u hu,
    funext fun u => if hu : u = c then hu ▸ h2 else hq u hu⟩

/-- The bit at a nearby site of a pattern that repeats `x` along the line through `0` in direction
`d`: nearby, the line has no points but `0`, `d` and `-d`. -/
def lineBit (d : Fin 3 → ℤ) (x : ZMod 2) (u : Fin 3 → ℤ) : ZMod 2 :=
  if u = 0 ∨ u = d ∨ u = -d then x else 0

/-- In each direction of period one some corner of the cube separates the two bits of a line. -/
theorem lineBit_check : ∀ e : Fin 3 → Fin 3, e ≠ 1 → ∀ x y : ZMod 2,
    (∀ o : Fin 3 → Fin 2,
      _root_.CubicCode.syndrome (lineBit (fun i => (e i : ℕ) - 1) x)
        (lineBit (fun i => (e i : ℕ) - 1) y) (fun i => (o i : ℕ)) = 0) →
      x = 0 ∧ y = 0 := by
  decide +kernel

/-- A pattern supported on a line and invariant along it is constant on the line. -/
theorem apply_line {M : Type*} (p : (Fin 3 → ℤ) → M) (c d : Fin 3 → ℤ)
    (hinv : ∀ u, p (u + d) = p u) (t : ℤ) : p (c + t • d) = p c := by
  induction t using Int.induction_on with
  | zero => simp
  | succ t ih => rw [add_smul, one_smul, ← add_assoc, hinv, ih]
  | pred t ih =>
    rw [← hinv, ← ih]
    congr 1
    rw [sub_smul, one_smul]
    abel

/-- At a site near `c`, a pattern on a line through `c` is given by `lineBit`. -/
theorem apply_near_line {p : (Fin 3 → ℤ) → ZMod 2} {c d : Fin 3 → ℤ}
    (hd : ∀ i, |d i| ≤ 1) (hd0 : d ≠ 0) (hinv : ∀ u, p (u + d) = p u)
    (hsupp : ∀ u, p u ≠ 0 → ∃ t : ℤ, u = c + t • d) {w : Fin 3 → ℤ} (hw : ∀ i, |w i| ≤ 1) :
    p (c + w) = lineBit d (p c) w := by
  rw [lineBit]
  split_ifs with h
  · rcases h with rfl | rfl | rfl
    · rw [add_zero]
    · exact hinv c
    · rw [← hinv]
      congr 1
      abel
  · by_contra hne
    obtain ⟨t, ht⟩ := hsupp _ hne
    have hwt : w = t • d := add_left_cancel ht
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hd0
    have hi' : |d i| = 1 := le_antisymm (hd i) (Int.one_le_abs hi)
    have htb : |t| ≤ 1 := by
      have := hw i
      rw [hwt] at this
      simpa [abs_mul, hi'] using this
    obtain ⟨ht1, ht2⟩ := abs_le.1 htb
    interval_cases t <;> simp [hwt] at h

/-- Two patterns on a line of period one, invariant along it, have no syndrome only if both are
empty. -/
theorem syndrome_line_eq_zero {p q : (Fin 3 → ℤ) → ZMod 2} {c d : Fin 3 → ℤ}
    (hd : ∀ i, |d i| ≤ 1) (hd0 : d ≠ 0)
    (hpi : ∀ u, p (u + d) = p u) (hqi : ∀ u, q (u + d) = q u)
    (hps : ∀ u, p u ≠ 0 → ∃ t : ℤ, u = c + t • d) (hqs : ∀ u, q u ≠ 0 → ∃ t : ℤ, u = c + t • d)
    (h : ∀ v, _root_.CubicCode.syndrome p q v = 0) : p = 0 ∧ q = 0 := by
  obtain ⟨e, he⟩ : ∃ e : Fin 3 → Fin 3, d = fun i => ((e i : ℕ) : ℤ) - 1 := by
    have hb : ∀ i, (d i + 1).toNat < 3 := fun i => by have := abs_le.1 (hd i); omega
    refine ⟨fun i => ⟨(d i + 1).toNat, hb i⟩, funext fun i => ?_⟩
    have := abs_le.1 (hd i)
    simp only
    omega
  have he1 : e ≠ 1 := fun h1 => hd0 (by subst he h1; funext i; simp)
  have key : p c = 0 ∧ q c = 0 := by
    refine lineBit_check e he1 _ _ fun o => ?_
    rw [← he]
    refine Eq.trans ?_ (h (c + fun i => ((o i : ℕ) : ℤ)))
    have ho : ∀ i, ((o i : ℕ) : ℤ) ≤ 1 := fun i => by have := (o i).isLt; omega
    have hb : ∀ a : Fin 3 → ℤ, (∀ i, a i = 0 ∨ a i = 1) →
        ∀ i, |((fun i => ((o i : ℕ) : ℤ)) - a) i| ≤ 1 := fun a ha i => by
      rw [Pi.sub_apply, abs_le]
      have := ho i
      rcases ha i with e | e <;> rw [e] <;> omega
    have hb0 : ∀ i, |((o i : ℕ) : ℤ)| ≤ 1 := fun i => by
      rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact ho i
    simp only [_root_.CubicCode.syndrome, add_sub_assoc]
    rw [apply_near_line hd hd0 hpi hps hb0, apply_near_line hd hd0 hpi hps (hb _ (by decide)),
      apply_near_line hd hd0 hpi hps (hb _ (by decide)),
      apply_near_line hd hd0 hpi hps (hb _ (by decide)),
      apply_near_line hd hd0 hqi hqs hb0, apply_near_line hd hd0 hqi hqs (hb _ (by decide)),
      apply_near_line hd hd0 hqi hqs (hb _ (by decide)),
      apply_near_line hd hd0 hqi hqs (hb _ (by decide))]
  constructor <;> funext u <;> by_contra hu
  · obtain ⟨t, rfl⟩ := hps u hu
    exact hu ((apply_line p c d hpi t).trans key.1)
  · obtain ⟨t, rfl⟩ := hqs u hu
    exact hu ((apply_line q c d hqi t).trans key.2)

/-- An operator on one site that commutes with every generator is the identity up to phase. -/
theorem eq_zero_of_site {l : Qubit ℤ → ZMod 2 × ZMod 2} {c : Fin 3 → ℤ}
    (hsupp : ∀ q, l q ≠ 0 → q.1 = c)
    (h : ∀ t, ((generator t).sum fun i a => a.1 * (l i).2 + a.2 * (l i).1) = 0) : l = 0 := by
  have hoff : ∀ u j, u ≠ c → l (u, j) = 0 := fun u j hu => by_contra fun hl => hu (hsupp _ hl)
  have hneg : ∀ {u : Fin 3 → ℤ}, u ≠ -c → -u ≠ c := fun hu he => hu (by rw [← he, neg_neg])
  obtain ⟨hx0, hx1⟩ := syndrome_site_eq_zero (p := fun u => (l (u, 0)).1)
    (q := fun u => (l (u, 1)).1) (c := c) (fun u hu => by simp [hoff u 0 hu])
    (fun u hu => by simp [hoff u 1 hu]) fun v => by rw [← sum_generator_inr]; exact h _
  obtain ⟨hz1, hz0⟩ := syndrome_site_eq_zero (p := fun u => (l (-u, 1)).2)
    (q := fun u => (l (-u, 0)).2) (c := -c) (fun u hu => by simp [hoff _ 1 (hneg hu)])
    (fun u hu => by simp [hoff _ 0 (hneg hu)]) fun v => by
      rw [← neg_neg v, ← sum_generator_inl]; exact h _
  funext ⟨u, j⟩
  refine Prod.ext ?_ ?_ <;> fin_cases j
  exacts [congrFun hx0 u, congrFun hx1 u, by simpa using congrFun hz0 (-u),
    by simpa using congrFun hz1 (-u)]

/-- An operator on a line of period one that is invariant along it and commutes with every
generator is the identity up to phase. -/
theorem eq_zero_of_line {l : Qubit ℤ → ZMod 2 × ZMod 2} {c d : Fin 3 → ℤ}
    (hd : ∀ i, |d i| ≤ 1) (hd0 : d ≠ 0)
    (hsupp : ∀ q, l q ≠ 0 → ∃ t : ℤ, q.1 = c + t • d) (hinv : ∀ u j, l (u + d, j) = l (u, j))
    (h : ∀ t, ((generator t).sum fun i a => a.1 * (l i).2 + a.2 * (l i).1) = 0) : l = 0 := by
  have hs : ∀ u j (f : ZMod 2 × ZMod 2 → ZMod 2), f 0 = 0 → f (l (u, j)) ≠ 0 →
      ∃ t : ℤ, u = c + t • d :=
    fun u j f hf hne => hsupp (u, j) fun hl => hne (by rw [hl, hf])
  have hs' : ∀ u j, (l (-u, j)).2 ≠ 0 → ∃ t : ℤ, u = -c + t • d := fun u j hne => by
    obtain ⟨t, ht⟩ := hs _ j Prod.snd rfl hne
    exact ⟨-t, by rw [← neg_neg u, ht, neg_add, neg_smul]⟩
  have hinv' : ∀ u j, (l (-(u + d), j)).2 = (l (-u, j)).2 := fun u j => by
    rw [← hinv (-(u + d)) j, neg_add, add_assoc, neg_add_cancel, add_zero]
  obtain ⟨hx0, hx1⟩ := syndrome_line_eq_zero (p := fun u => (l (u, 0)).1)
    (q := fun u => (l (u, 1)).1) (c := c) hd hd0 (fun u => by simp [hinv]) (fun u => by simp [hinv])
    (fun u => hs u 0 Prod.fst rfl) (fun u => hs u 1 Prod.fst rfl) fun v => by
      rw [← sum_generator_inr]; exact h _
  obtain ⟨hz1, hz0⟩ := syndrome_line_eq_zero (p := fun u => (l (-u, 1)).2)
    (q := fun u => (l (-u, 0)).2) (c := -c) hd hd0 (fun u => hinv' u 1) (fun u => hinv' u 0)
    (fun u => hs' u 1) (fun u => hs' u 0) fun v => by
      rw [← neg_neg v, ← sum_generator_inl]; exact h _
  funext ⟨u, j⟩
  refine Prod.ext ?_ ?_ <;> fin_cases j
  exacts [congrFun hx0 u, congrFun hx1 u, by simpa using congrFun hz0 (-u),
    by simpa using congrFun hz1 (-u)]

end CubicCode

end StandardForms
