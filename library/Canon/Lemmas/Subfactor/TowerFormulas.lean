import Canon.Lemmas.Subfactor.TowerPresentation
import Canon.Lemmas.PlanarAlgebra.PresentationCongr

/-!
# Values of the presentation of the relative commutants of a Jones tower

For a presentation `Φ` of the relative commutants `(T 0)' ∩ T k` of a Jones tower whose values
on tangles are the values of lists of slices in the tower
(`Subfactor.Tower.IsTowerPresentation`), with `tr (e 1) = δ⁻²`: a box goes to its label, the
tangle `E i` to `δ • e i`, closing the last string around the right is `δ` times the conditional
expectation, and the adjoint of a tangle goes to the adjoint.
-/

open PlanarAlgebraB

namespace Subfactor

namespace Tower

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {δ : ℝ}
  {incl : ∀ k, Label T k →ₐ[ℂ] Label T (k + 1)} {Φ : Presentation ℂ (Label T) (Label T) incl}

/-! ### Values of lists of slices -/

/-- The value of a cup above a cap on the strings `i` and `i + 1`, counted from one, is
`δ • e i`. -/
theorem value_cup_cap (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ)
    (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) {k i : ℕ} (hi : 1 ≤ i) (hik : i + 1 ≤ k) :
    value T e tr δ k [(Slice.cup (i - 1) : Slice (Label T)), Slice.cap (i - 1)] =
      (δ : ℂ) • e i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = j + 2 + m := ⟨k - (j + 2), by omega⟩
  have hδ0 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hw : Valid (L := Label T) false (j + 2 + m) [Slice.cup (j + 1 - 1), Slice.cap (j + 1 - 1)]
      (j + 2 + m) := valid_cup_cap false (by omega)
  have hN : Even (j + 2 + m + 4 + (j + 2 + m)) := ⟨j + 2 + m + 2, by ring⟩
  have hem : e (j + 1) ∈ T (j + 2 + m) := h.e_mem_of_le (by omega)
  refine value_eq h hw hN (by simp) ((T _).smul_mem hem _) ?_
  obtain ⟨N, hNdef⟩ : ∃ N, N = j + 2 + m + 4 := ⟨_, rfl⟩
  rw [← hNdef]
  have e1 : eval T e tr δ N (j + 2 + m)
      [(Slice.cup (j + 1 - 1) : Slice (Label T)), Slice.cap (j + 1 - 1)] =
      (δ : ℂ) ^ m • (up e (j + 1) (m + 1) * padTo e (j + 2 + m) N) *
        ((δ : ℂ) ^ (m + 1) • (down e (j + 1) (m + 1) * padTo e (j + 2 + m) N) *
          padTo e (j + 2 + m) N) := by
    show (δ : ℂ) ^ (j + 2 + m - 2 - (j + 1 - 1)) •
        (up e (j + 1 - 1 + 1) (j + 2 + m - 1 - (j + 1 - 1)) * padTo e (j + 2 + m) N) *
      ((δ : ℂ) ^ (j + 2 + m - 2 + 0 + 1 - (j + 1 - 1)) •
        (down e (j + 1 - 1 + 1) (j + 2 + m - 2 + 0 + 1 - (j + 1 - 1)) *
          padTo e (j + 2 + m - 2 + 0 + 2) N) * padTo e (j + 2 + m - 2 + 0 - 0 + 2) N) = _
    have a1 : j + 2 + m - 2 - (j + 1 - 1) = m := by omega
    have a2 : j + 1 - 1 + 1 = j + 1 := by omega
    have a3 : j + 2 + m - 1 - (j + 1 - 1) = m + 1 := by omega
    have a4 : j + 2 + m - 2 + 0 + 1 - (j + 1 - 1) = m + 1 := by omega
    have a5 : j + 2 + m - 2 + 0 + 2 = j + 2 + m := by omega
    have a6 : j + 2 + m - 2 + 0 - 0 + 2 = j + 2 + m := by omega
    rw [a1, a2, a3, a4, a5, a6]
  have hU : up e (j + 1) (m + 1) ∈ T (j + 2 + m) := by
    have := up_mem h (i := j + 1) (by omega) (m + 1)
    rwa [show j + 1 + (m + 1) = j + 2 + m by omega] at this
  have hD : down e (j + 1) (m + 1) ∈ T (j + 2 + m) := by
    have := down_mem h (i := j + 1) (by omega) (m + 1)
    rwa [show j + 1 + (m + 1) = j + 2 + m by omega] at this
  have hpD := padTo_mul_comm_of_mem h (j + 2 + m) N hD
  have hpp := padTo_mul_self h (e := e) (j + 2 + m) N
  have hUD := up_mul_down h (i := j + 1) (by omega) m
  have hscal : (δ : ℂ) ^ m * (δ : ℂ) ^ (m + 1) * tr (e 1) ^ m = δ := by
    rw [hτ, inv_pow, ← pow_mul, pow_succ, ← mul_assoc, ← pow_add, ← two_mul, mul_right_comm,
      mul_inv_cancel₀ (pow_ne_zero _ hδ0), one_mul]
  calc eval T e tr δ N (j + 2 + m) [Slice.cup (j + 1 - 1), Slice.cap (j + 1 - 1)]
      = ((δ : ℂ) ^ m * (δ : ℂ) ^ (m + 1)) • (up e (j + 1) (m + 1) *
          (padTo e (j + 2 + m) N * down e (j + 1) (m + 1)) *
          (padTo e (j + 2 + m) N * padTo e (j + 2 + m) N)) := by
        rw [e1]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
        rw [mul_comm ((δ : ℂ) ^ (m + 1))]
    _ = ((δ : ℂ) ^ m * (δ : ℂ) ^ (m + 1)) • (up e (j + 1) (m + 1) * down e (j + 1) (m + 1) *
          padTo e (j + 2 + m) N) := by
        rw [hpD, hpp, mul_assoc, mul_assoc, mul_assoc, hpp]
    _ = (δ : ℂ) • e (j + 1) * padTo e (j + 2 + m) N := by
        rw [hUD, smul_mul_assoc, smul_smul, hscal, smul_mul_assoc]

/-- The value of a list of slices with its last string closed around the right is `δ` times the
conditional expectation of its value. -/
theorem value_closeRight (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ)
    (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) {k : ℕ} {w : List (Slice (Label T))}
    (hw : Valid false (k + 1) w (k + 1)) :
    value T e tr δ k (Slice.cap k :: (w ++ [Slice.cup k])) =
      (δ : ℂ) • cexp T tr k (value T e tr δ (k + 1) w) := by
  have hw2 : Valid false (k + 2) w (k + 2) := hw.add_right 1
  have hcup : Valid (L := Label T) false (k + 2) [Slice.cup k] k := ⟨Nat.le_refl (k + 2), rfl⟩
  have hall : Valid false k (Slice.cap k :: (w ++ [Slice.cup k])) k :=
    ⟨Nat.le_refl k, hw2.append hcup⟩
  obtain ⟨N, hNdef⟩ : ∃ N, N = k + 2 * (w.length + 2) := ⟨_, rfl⟩
  have hN : Even (N + k) := ⟨k + (w.length + 2), by rw [hNdef]; ring⟩
  have hN2 : Even (N + (k + 2)) := ⟨k + (w.length + 2) + 1, by rw [hNdef]; ring⟩
  have hlen : (Slice.cap k :: (w ++ [Slice.cup k])).length = w.length + 2 := by
    simp only [List.length_cons, List.length_append, List.length_nil]
  have hX1 : value T e tr δ (k + 1) w ∈ T (k + 1) :=
    (inf_le_right : relativeCommutant (T 0) (T (k + 1)) ≤ T (k + 1)) (value_mem T e tr δ (k + 1) w)
  have hX2 : value T e tr δ (k + 1) w ∈ T (k + 2) := h.mono (k + 1) hX1
  refine value_eq h hall hN (by rw [hlen, hNdef]) ((T k).smul_mem (cexp_mem T tr k _) _) ?_
  -- the three factors
  have e1 : eval T e tr δ N k (Slice.cap k :: (w ++ [Slice.cup k])) =
      (δ : ℂ) ^ (k + 1 - k) • (down e (k + 1) (k + 1 - k) * padTo e (k + 2) N) *
        eval T e tr δ N (k - 0 + 2) (w ++ [Slice.cup k]) := rfl
  have a1 : k + 1 - k = 1 := by omega
  have a2 : k - 0 + 2 = k + 2 := by omega
  have e2 : eval T e tr δ N (k + 2) [(Slice.cup k : Slice (Label T))] =
      (δ : ℂ) ^ (k + 2 - 2 - k) • (up e (k + 1) (k + 2 - 1 - k) * padTo e (k + 2) N) *
        padTo e (k + 2 - 2 + 0) N := rfl
  have a3 : k + 2 - 2 - k = 0 := by omega
  have a4 : k + 2 - 1 - k = 1 := by omega
  have a5 : k + 2 - 2 + 0 = k := by omega
  have e3 : eval T e tr δ N (k + 2) w = value T e tr δ (k + 1) w * padTo e (k + 2) N := by
    rw [← value_succ h hδ hτ hw, value_mul_padTo h hw2 hN2 (by rw [hNdef]; omega)]
  have hd : down e (k + 1) 1 = e (k + 1) := by rw [down_succ, down_zero, one_mul]
  have hu : up e (k + 1) 1 = e (k + 1) := by rw [up_succ, up_zero, mul_one]
  have hp0 : padTo e k N = e (k + 1) * padTo e (k + 2) N :=
    padTo_eq_e_mul e (by rw [hNdef]; omega)
  have hp2X := padTo_mul_comm_of_mem h (k + 2) N hX2
  have hp2e := padTo_mul_comm_of_mem h (k + 2) N (h.e_mem k)
  have hpp := padTo_mul_self h (e := e) (k + 2) N
  have hee := h.e_mul_self (e := e) k
  have hexp := e_mul_mul_e_eq_cexp h hX1
  rw [e1, a1, a2, eval_append h hw2 hcup hN2 (by
    rw [List.length_append, List.length_singleton, hNdef]; omega), e2, a3, a4, a5, e3, hd, hu,
    pow_one, pow_zero, one_smul, hp0, smul_mul_assoc, smul_mul_assoc]
  congr 1
  have hpX' : ∀ z, padTo e (k + 2) N * (value T e tr δ (k + 1) w * z) =
      value T e tr δ (k + 1) w * (padTo e (k + 2) N * z) := fun z => by
    rw [← mul_assoc, hp2X, mul_assoc]
  have hpe' : ∀ z, padTo e (k + 2) N * (e (k + 1) * z) = e (k + 1) * (padTo e (k + 2) N * z) :=
    fun z => by rw [← mul_assoc, hp2e, mul_assoc]
  have hee' : ∀ z, e (k + 1) * (e (k + 1) * z) = e (k + 1) * z := fun z => by
    rw [← mul_assoc, hee]
  calc e (k + 1) * padTo e (k + 2) N * (value T e tr δ (k + 1) w * padTo e (k + 2) N *
        (e (k + 1) * padTo e (k + 2) N * (e (k + 1) * padTo e (k + 2) N)))
      = e (k + 1) * value T e tr δ (k + 1) w * e (k + 1) * padTo e (k + 2) N := by
        simp only [mul_assoc, hpX', hpe', hpp, hee']
    _ = cexp T tr k (value T e tr δ (k + 1) w) * (e (k + 1) * padTo e (k + 2) N) := by
        rw [hexp, mul_assoc]

/-! ### Values of the presentation -/

/-- The tangle made of one box goes to the label of the box. -/
theorem IsTowerPresentation.toFun_box (hΦ : IsTowerPresentation T e tr δ Φ)
    (h : IsAlgebraicJonesTower T e tr) {k : ℕ} (x : Label T k) :
    Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x :=
  Subtype.ext ((hΦ k [Slice.box 0 x] _).trans (value_box h x))

/-- The tangle `E i` goes to `δ • e i`. -/
theorem IsTowerPresentation.toFun_jonesE (hΦ : IsTowerPresentation T e tr δ Φ)
    (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ) (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) {k i : ℕ}
    (hi : 1 ≤ i) (hik : i + 1 ≤ k) :
    (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.jonesE k i)) : B) = (δ : ℂ) • e i := by
  rw [TangleB.jonesE, dif_pos ⟨hi, hik⟩]
  exact (hΦ k _ _).trans (value_cup_cap h hδ hτ hi hik)

/-- Closing the last string around the right is `δ` times the conditional expectation. -/
theorem IsTowerPresentation.toFun_closeRight (hΦ : IsTowerPresentation T e tr δ Φ)
    (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ) (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) {k : ℕ}
    (S : TangleB (Label T) false (k + 1) (k + 1)) :
    (Φ.toFun k (MonoidAlgebra.of ℂ _ S.closeRight) : B) =
      (δ : ℂ) • cexp T tr k (Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ S)) := by
  obtain ⟨w, hw⟩ := S
  have h2 : (Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (Quot.mk _ ⟨w, hw⟩)) : B) =
      value T e tr δ (k + 1) w := hΦ (k + 1) w hw
  rw [h2]
  exact (hΦ k (Slice.cap k :: (w ++ [Slice.cup k])) _).trans (value_closeRight h hδ hτ hw)

/-- The adjoint of a tangle goes to the adjoint of its image. -/
theorem IsTowerPresentation.toFun_star (hΦ : IsTowerPresentation T e tr δ Φ)
    (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ) {k : ℕ} (S : TangleB (Label T) false k k) :
    Φ.toFun k (MonoidAlgebra.of ℂ _ S.star) = star (Φ.toFun k (MonoidAlgebra.of ℂ _ S)) := by
  obtain ⟨w, hw⟩ := S
  refine Subtype.ext ?_
  exact ((hΦ k (starWord w) hw.star).trans (value_starWord h hδ hw)).trans
    (congrArg star (hΦ k w hw).symm)

end Tower

end Subfactor
