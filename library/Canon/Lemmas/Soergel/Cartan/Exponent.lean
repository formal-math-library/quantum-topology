import Canon.Lemmas.Soergel.Cartan.Words

/-!
# The exponent sum of a word is an invariant of its complex

Forgetting the left action, `F_s^{±1} ⊗ X` is `X` moved in internal degree alone, so the complex
of every word has homology in homological degree zero. In the centred normalisation this determines
the exponent sum.

* `Soergel.exists_cycle_rouquierCartan`: the non-trivial class in homological degree zero.
* `Soergel.wordExponent_eq_zero`: a centred complex equivalent to `R` has exponent sum zero.
-/

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {C : QuantumGroup.CartanDatum (Fin n)}

/-- A cycle of homological degree zero that is not a boundary. -/
def HasClassZero (X : BimoduleComplex k n) : Prop :=
  ∃ a, ∃ m ∈ X.piece a 0, X.d m = 0 ∧ ∀ z, X.d z ≠ m

omit [CharZero k] in
theorem HasClassZero.of_htpyData {X Y : BimoduleComplex k n} (e : HtpyData X Y)
    (h : HasClassZero X) : HasClassZero Y := by
  obtain ⟨a, m, hm, hd, hb⟩ := h
  refine ⟨a, e.f m, by simpa using e.hf.mem a 0 m hm, by rw [← e.f_d, hd, map_zero],
    fun z hz => hb (e.g z - e.h m) ?_⟩
  have := e.gf m
  rw [hd, map_zero, add_zero] at this
  rw [map_sub, ← e.g_d, hz, ← this, sub_sub_cancel]

omit [CharZero k] in
theorem hasClassZero_CFm (i : Fin n) {X : BimoduleComplex k n} (h : HasClassZero X) :
    HasClassZero (CFm C i X) := by
  obtain ⟨a, m, hm, hd, hb⟩ := h
  refine ⟨a - 1, CFm.lift C i 0 LinearMap.id 0 m,
    (CFm.mem_piece_iff C i _ _ _).2 ⟨?_, ?_, ?_⟩,
    CFm.ext C i ?_ ?_ ?_, fun z hz => hb (CFm.p1 C i z - X.xl i (CFm.p2 C i z)) ?_⟩
  · simp [CFm.p0_lift]
  · simpa [CFm.p1_lift] using hm
  · simp [CFm.p2_lift]
  · simp [CFm.p0_d, CFm.p0_lift]
  · simp [CFm.p1_d, CFm.p0_lift, CFm.p1_lift, hd]
  · simp [CFm.p2_d, CFm.p0_lift, CFm.p2_lift]
  · have h1 := congrArg (CFm.p1 C i) hz
    have h2 := congrArg (CFm.p2 C i) hz
    rw [CFm.p1_d, CFm.p1_lift] at h1
    rw [CFm.p2_d, CFm.p2_lift, LinearMap.zero_apply, add_eq_zero_iff_eq_neg] at h2
    rw [map_sub, X.d_xl_apply, sub_eq_add_neg, ← map_neg, ← h2, add_comm]
    exact h1

omit [CharZero k] in
theorem hasClassZero_CFp (i : Fin n) {X : BimoduleComplex k n} (h : HasClassZero X) :
    HasClassZero (CFp C i X) := by
  obtain ⟨a, m, hm, hd, hb⟩ := h
  refine ⟨a + 1, CFp.lift C i (-X.xl i) LinearMap.id 0 m,
    (CFp.mem_piece_iff C i _ _ _).2 ⟨?_, ?_, ?_⟩, CFp.ext C i ?_ ?_ ?_,
    fun z hz => hb (CFp.p1 C i z) ?_⟩
  · simpa [CFp.p0_lift, add_assoc] using X.xl_mem i _ _ _ hm
  · simpa [CFp.p1_lift] using hm
  · simp [CFp.p2_lift]
  · simp [CFp.p0_d, CFp.p0_lift, X.d_xl_apply, hd]
  · simp [CFp.p1_d, CFp.p1_lift, hd]
  · simp [CFp.p2_d, CFp.p0_lift, CFp.p1_lift, CFp.p2_lift]
  · have h1 := congrArg (CFp.p1 C i) hz
    rwa [CFp.p1_d, CFp.p1_lift] at h1

variable (k C) in
/-- The complex of every word has a class in homological degree zero. -/
theorem exists_cycle_rouquierCartan (w : List (Fin n × Bool)) :
    HasClassZero (rouquierCartan k (C.rootRealization k) w) := by
  induction w with
  | nil =>
    show HasClassZero (regular k n)
    refine ⟨0, ofPoly 1, ofPoly_one_mem_piece, rfl, fun z hz => ?_⟩
    rw [regular_d_apply] at hz
    exact one_ne_zero (ofPoly.injective (hz.symm.trans (map_zero ofPoly).symm))
  | cons x w ih =>
    obtain ⟨i, _ | _⟩ := x
    · obtain ⟨e⟩ := cartanNegative_tensor k C i (rouquierCartan k (C.rootRealization k) w)
      exact (hasClassZero_CFm i ih).of_htpyData e.symm
    · obtain ⟨e⟩ := cartanPositive_tensor k C i (rouquierCartan k (C.rootRealization k) w)
      exact (hasClassZero_CFp i ih).of_htpyData e.symm

/-- A word whose complex, lowered by the exponent sum, is equivalent to `R` has exponent sum zero. -/
theorem wordExponent_eq_zero {w : List (Fin n × Bool)}
    (h : HtpyEquiv ((rouquierCartan k (C.rootRealization k) w).shift 0 (-wordExponent w))
      (regular k n)) : wordExponent w = 0 := by
  obtain ⟨e⟩ := h
  set M := rouquierCartan k (C.rootRealization k) w
  obtain ⟨a, m, hm, hd, hb⟩ : HasClassZero M := exists_cycle_rouquierCartan k C w
  have hm' := e.hf.mem _ _ _ ((shiftIn_isRHom 0 (-wordExponent w) M).mem a 0 m hm)
  by_contra hne
  have hpiece : ∀ b : ℤ, (regular k n).piece a b = if b = 0 then polyPiece k n a else ⊥ :=
    fun _ => rfl
  simp only [add_zero, zero_add] at hm'
  rw [hpiece, if_neg (by simpa using hne)] at hm'
  have hf : e.f (shiftIn 0 (-wordExponent w) M m) = 0 := hm'
  set s : k := ((((-wordExponent w).negOnePow : ℤˣ) : ℤ) : k)
  have hd' : (M.shift 0 (-wordExponent w)).d (shiftIn 0 (-wordExponent w) M m) = 0 := by
    show s • M.d m = 0
    rw [hd, smul_zero]
  have hgf := e.gf (shiftIn 0 (-wordExponent w) M m)
  rw [hd', map_zero, add_zero, hf, map_zero, zero_sub] at hgf
  refine hb (-(s • shiftOut 0 (-wordExponent w) M (e.h (shiftIn 0 (-wordExponent w) M m)))) ?_
  rw [map_neg, map_smul, neg_eq_iff_eq_neg]
  exact hgf.symm

end Soergel
