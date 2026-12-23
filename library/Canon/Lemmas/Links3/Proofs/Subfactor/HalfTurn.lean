/-
The half turn of a level of a standard λ-lattice as a power of the Jones–Ocneanu rotation.
-/
import Canon.Lemmas.SmallIndexSubfactors.Duality.Click
import Canon.Lemmas.Subfactor.TowerMatching
import Canon.Lemmas.Subfactor.TowerRotation
import Canon.Lemmas.Subfactor.TowerRotationExpectation
import Canon.Subfactor.Rotation
import Canon.Subfactor.Witnesses.RelativeCommutantFinite

/-!
# The half turn and the Jones–Ocneanu rotation

The rotation of a level of a standard λ-lattice in the proofs on subfactors of small index is a
half turn: it reverses products. At the even level `2 m` it is the `m`-th power of the rotation by
two strings, the Jones–Ocneanu rotation, when the λ-lattice is that of the relative commutants of a
Jones tower; the value at an odd level is that at the next even level.

## Main results

* `twoClicks_iterate`: in the λ-lattice, `m` double clicks make the half turn.
* `rot_eq`: in the tower, a double click is the rotation by two strings.
* `rotation_eq_iterate`: the half turn is a power of the Jones–Ocneanu rotation.
-/

namespace Published3.Links.Subfactor

open LambdaLattice SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

section Clicks

variable (L : LambdaLattice 𝔄)

/-- Two clicks after a shift: a rotation by two strings, up to a scalar. -/
noncomputable def twoClicks (k : ℕ) (x : 𝔄) : 𝔄 :=
  click L 0 k (click L 1 k (L.shift x))

variable {L}

/-- One click lengthens the half word. -/
theorem click_mul_halfWord {k j : ℕ} (hj : j < k) {y : 𝔄} (hy : y ∈ L.alg (j + 1) (j + k + 1)) :
    click L j k y * halfWord L 0 j * star (L.asc (2 * j) (k - j)) =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ (k - 1 - j) • (y * halfWord L 0 (j + 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = j + n + 1 := ⟨k - 1 - j, by omega⟩
  have hH : halfWord L 0 j ∈ L.alg 0 (2 * j) :=
    L.alg_mono _ _ _ _ le_rfl (by omega) (halfWord_mem (L := L) 0 j)
  have hc : Commute (star (L.asc (2 * j) (n + 1))) (halfWord L 0 j) := by
    have h := (asc_commute_of_mem L le_rfl (n + 1) (star_mem hH)).star_star
    rwa [star_star] at h
  rw [show j + n + 1 - j = n + 1 by omega, show j + n + 1 - 1 - j = n by omega, mul_assoc, ← hc.eq,
    ← mul_assoc, L.asc_succ, star_mul,
    (L.e_isStarProjection (2 * j + n + 1) (by omega)).isSelfAdjoint.star_eq, ← mul_assoc,
    show 2 * j + n + 1 = j + (j + n + 1) by omega, click_mul_e (by omega) hy,
    show j + n + 1 = j + (n + 1) by omega, asc_add, show j + j = 2 * j by omega]
  have h1 : L.asc (2 * j) (n + 1) * star (L.asc (2 * j) n) =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ n • L.e (2 * j + 1) := by
    rw [← L.asc_mul_star_asc, L.asc_succ, star_mul,
      (L.e_isStarProjection (2 * j + n + 1) (by omega)).isSelfAdjoint.star_eq]
    conv_rhs => rw [mul_assoc, ← mul_assoc (L.e _),
      (L.e_isStarProjection (2 * j + n + 1) (by omega)).isIdempotentElem.eq, ← mul_assoc]
  rw [mul_assoc y, mul_assoc (L.asc j j), h1, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
    halfWord, Nat.zero_add, L.asc_succ, show j + j + 1 = 2 * j + 1 by omega]
  simp only [mul_assoc]

/-- The shifted click is the click of the shifted row. -/
theorem iterate_shift_click {k j : ℕ} (hk : 1 ≤ k) {y : 𝔄} (hy : y ∈ L.alg (j + 1) (j + k + 1))
    (i : ℕ) : L.shift^[i] (click L j k y) = click L (2 * i + j) k (L.shift^[i] y) := by
  induction i with
  | zero => rw [Nat.mul_zero, Nat.zero_add]; rfl
  | succ i ih =>
    have h : L.shift^[i] y ∈ L.alg (2 * i + j + 1) (2 * i + j + k + 1) :=
      L.alg_mono _ _ _ _ (by omega) (by omega) ((iterate_shift_mem_iff i).2 hy)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, ← click_shift hk h,
      show 2 * (i + 1) + j = 2 * i + j + 2 by omega]

/-- The level is kept. -/
theorem twoClicks_mem (k : ℕ) (x : 𝔄) : twoClicks L k x ∈ L.alg 0 k :=
  L.alg_mono _ _ _ _ le_rfl (by omega) (click_mem 0 k _)

/-- `i` double clicks, against the words of `2 i` clicks. -/
theorem twoClicks_iterate_mul {k i : ℕ} (hi : 2 * i ≤ k) {x : 𝔄} (hx : x ∈ L.alg 0 k) :
    (twoClicks L k)^[i] x * star (prefixWord L k (2 * i)) =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ (∑ j ∈ Finset.range (2 * i), (k - 1 - j)) •
        (L.shift^[i] x * halfWord L 0 (2 * i)) := by
  induction i generalizing x with
  | zero => simp [prefixWord, halfWord]
  | succ i ih =>
    set u := L.shift^[i + 1] x with hu
    have hum : u ∈ L.alg (2 * i + 2) (2 * i + 2 + k) :=
      L.alg_mono _ _ _ _ (by omega) (by omega) ((iterate_shift_mem_iff (i + 1)).2 hx)
    have hs : L.shift x ∈ L.alg 2 (k + 2) := shift_mem hx
    have hw : L.shift^[i] (twoClicks L k x) = click L (2 * i) k (click L (2 * i + 1) k u) := by
      rw [twoClicks, iterate_shift_click (by omega)
        (L.alg_mono _ _ _ _ le_rfl (by omega) (click_mem 1 k _)), iterate_shift_click (by omega)
        (L.alg_mono _ _ _ _ le_rfl (by omega) hs), hu, Function.iterate_succ_apply, Nat.add_zero]
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega, prefixWord, prefixWord, star_mul, star_mul,
      Function.iterate_succ_apply, ← mul_assoc, ← mul_assoc, ih (by omega) (twoClicks_mem k x), hw,
      smul_mul_assoc, smul_mul_assoc, click_mul_halfWord (by omega)
        (L.alg_mono _ _ _ _ le_rfl (by omega) (click_mem (2 * i + 1) k u)), smul_mul_assoc,
      click_mul_halfWord (by omega) (L.alg_mono _ _ _ _ (by omega) (by omega) hum),
      Finset.sum_range_succ, Finset.sum_range_succ, smul_smul, smul_smul, pow_add, pow_add]

/-- The sum of the lengths of the words. -/
theorem sum_range_sub (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), (2 * m - 1 - j) = m * (2 * m - 1) := by
  have h := Finset.sum_range_reflect (fun j => j) (2 * m)
  have h2 := Finset.sum_range_id_mul_two (2 * m)
  have h3 : (∑ j ∈ Finset.range (2 * m), (2 * m - 1 - j)) * 2 = m * (2 * m - 1) * 2 := by
    rw [h, h2]
    ring
  exact Nat.eq_of_mul_eq_mul_right two_pos h3

/-- **Double clicks make the half turn.** -/
theorem twoClicks_iterate (hst : L.IsStandard) (m : ℕ) {x : 𝔄} (hx : x ∈ L.alg 0 (2 * m)) :
    (twoClicks L (2 * m))^[m] x =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ (m * (2 * m - 1)) • SmallIndexSubfactors.rotation L (2 * m) x := by
  set r := SmallIndexSubfactors.rotation L (2 * m) x with hr
  have hrm : r ∈ L.alg 0 (2 * m) := rotation_mem_of_even (even_two_mul m) x
  have hu : reflect L (2 * m) r = L.shift^[m] x := by
    rw [← iterate_shift_rotation, hr, rotation_rotation hst (even_two_mul m) hx,
      Nat.mul_div_cancel_left m two_pos]
  obtain ⟨c, hc⟩ := exists_multiJones_eq_smul_halfWord L (2 * m)
  have h1 := twoClicks_iterate_mul (i := m) le_rfl hx
  rw [prefixWord_self, star_star, sum_range_sub] at h1
  refine sub_eq_zero.1 (L.eq_zero_of_mul_multiJones_eq_zero
    (sub_mem ?_ ((L.alg 0 (2 * m)).smul_mem hrm _)) ?_)
  · rcases m with _ | m
    · exact hx
    · rw [Function.iterate_succ_apply']
      exact twoClicks_mem _ _
  · rw [sub_mul, smul_mul_assoc, ← reflect_mul_multiJones (mem_alg_two_mul hrm), hu, hc,
      mul_smul_comm, mul_smul_comm, ← mul_assoc, ← mul_assoc, h1, smul_mul_assoc, smul_comm,
      sub_self]

end Clicks

section Tower

open _root_.Subfactor

universe u w

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] {N M : VonNeumannAlgebra H}
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} (hT : IsJonesTower N M T e tr)
  {L : LambdaLattice 𝔄}
  (φ : 𝔄 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B))
  (hφ : ∀ i j x, x ∈ L.alg i j ↔ (φ x : B) ∈ relativeCommutant (T i) (T j))
  (hφe : ∀ j, (φ (L.e j) : B) = e j) (hφtr : ∀ x, L.tr x = tr (φ x))

omit [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] in
/-- On the relative commutant the Jones–Ocneanu rotation is the rotation by two strings. -/
theorem coe_rotation_eq_rot (h : IsJonesTower N M T e tr) (hext : IsExtremal N M) (k : ℕ)
    (x : T (k + 1)) (hx : (x : B) ∈ relativeCommutant (T 0) (T (k + 1))) :
    (_root_.Subfactor.rotation h k x : B) = Tower.rot T e tr (k + 1) x := by
  have hle : relativeCommutant (T 1) (T (k + 2)) ≤ relativeCommutant (T 0) (T (k + 2)) :=
    fun x hx => Tower.mem_relativeCommutant_of_le (h.level_le_succ 0) le_rfl hx
  have hfin : Module.Finite ℂ (relativeCommutant (T 0) (T (k + 2))) :=
    h.finite_relativeCommutant (k + 2)
  have hfin' : Module.Finite ℂ (relativeCommutant (T 1) (T (k + 2))) :=
    Module.Finite.of_injective (StarSubalgebra.inclusion hle).toAlgHom.toLinearMap
      (StarSubalgebra.inclusion_injective hle)
  exact rotationFormula_eq_rot h hext
    (isTraceExpectation_traceExpectationOnto
      ⟨_, Tower.isTraceExpectation_cexp h.isAlgebraic (k + 1)⟩)
    (isTraceExpectation_traceExpectationOnto
      (exists_isTraceExpectation_of_finite (fun x hx => Tower.mem_of_mem_relativeCommutant hx)
        (h.isAlgebraic.tr_mul_comm (k + 2)) (h.isAlgebraic.tr_star_mul_self_pos (k + 2)))) hx

omit [StarModule ℂ 𝔄] in
/-- The identification is homogeneous. -/
theorem coe_smul (c : ℂ) (x : 𝔄) : (φ (c • x) : B) = c • (φ x : B) := by
  rw [map_smul]
  rfl

include hφe in
/-- Ascending words go to ascending words. -/
theorem coe_asc (i n : ℕ) : (φ (L.asc i n) : B) = Tower.up e (i + 1) n := by
  induction n with
  | zero => rw [L.asc_zero, map_one]; rfl
  | succ n ih =>
    rw [L.asc_succ, map_mul, MulMemClass.coe_mul, ih, hφe, Tower.up_succ_right,
      show i + n + 1 = i + 1 + n by omega]

include hT hφe in
/-- Their adjoints go to descending words. -/
theorem coe_star_asc (i n : ℕ) : (φ (star (L.asc i n)) : B) = Tower.down e (i + 1) n := by
  rw [map_star, StarMemClass.coe_star, coe_asc φ hφe, Tower.star_up hT.isAlgebraic (by omega)]

include hφe hφtr in
/-- The Markov constants agree. -/
theorem tr_e_one_eq : tr (e 1) = (L.modulus : ℂ)⁻¹ ^ 2 := by
  rw [← hφe, ← hφtr, L.tr_e le_rfl]

include hT hφ hφe hφtr in
/-- The shifts agree. -/
theorem coe_shift {k : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 k) :
    (φ (L.shift x) : B) = Tower.shift T e tr (φ x) := by
  refine (Tower.IsShiftAt.shift_eq hT.isAlgebraic (k := k) ⟨(hφ 0 k x).1 hx,
    (hφ 1 (k + 2) _).1 (L.alg_mono _ _ _ _ (by omega) le_rfl (shift_mem hx)), ?_⟩).symm
  have h := congrArg (fun y => (φ y : B)) (isShift_shift hx).smul_mul_e
  simp only [coe_smul, map_mul, MulMemClass.coe_mul, coe_asc φ hφe, coe_star_asc hT φ hφe, hφe,
    Nat.zero_add] at h
  rw [tr_e_one_eq φ hφe hφtr, ← h, smul_smul, ← mul_pow, inv_mul_cancel₀ L.inv_modulus_sq_ne_zero,
    one_pow, one_smul]

include hT hφ hφe hφtr in
/-- **A double click is the rotation by two strings**, up to adjoints and a scalar. -/
theorem rot_eq {k : ℕ} (hk : 1 ≤ k) {x : 𝔄} (hx : x ∈ L.alg 0 k) :
    Tower.rot T e tr k (φ x) =
      ((L.modulus : ℂ) ^ 2) ^ (k - 1) • (φ (star (twoClicks L k (star x))) : B) := by
  set D : ℂ := (L.modulus : ℂ) ^ 2 with hD
  have hD0 : D ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 L.modulus_pos.ne')
  have hDs : star D = D := by simp [hD]
  have hDi : ((L.modulus : ℂ)⁻¹ ^ 2)⁻¹ = D := by rw [inv_pow, inv_inv]
  set y := L.cond 1 (k + 1) (star (L.asc 1 k) * L.shift x) with hy
  have hs : L.shift x ∈ L.alg 1 (k + 2) := L.alg_mono _ _ _ _ (by omega) le_rfl (shift_mem hx)
  have h1 : (φ y : B) = Tower.cexp T tr (k + 1) (Tower.down e 2 k * Tower.shift T e tr (φ x)) := by
    rw [hy, Tower.apply_cond_eq_cexp_of_matching hT φ hφ hφtr (by omega)
      (mul_mem (star_mem (L.alg_mono _ _ _ _ le_rfl (by omega) (L.asc_mem 1 k))) hs), map_mul,
      MulMemClass.coe_mul, coe_star_asc hT φ hφe, coe_shift hT φ hφ hφe hφtr hx]
  have h2 : (φ (L.cond 0 k (star (L.asc 0 k) * y)) : B) =
      Tower.cexp T tr k (Tower.down e 1 k * φ y) := by
    rw [Tower.apply_cond_eq_cexp_of_matching hT φ hφ hφtr (Nat.zero_le k)
      (mul_mem (star_mem (L.alg_mono _ _ _ _ le_rfl (by omega) (L.asc_mem 0 k)))
        (L.alg_mono _ _ _ _ (by omega) le_rfl (L.cond_mem 1 (k + 1) _))), map_mul,
      MulMemClass.coe_mul, coe_star_asc hT φ hφe]
  have h3 : star (twoClicks L k (star x)) = (D * D) • L.cond 0 k (star (L.asc 0 k) * y) := by
    rw [twoClicks, click_apply, click_apply, shift_star, Nat.zero_add, Nat.add_comm 1 k,
      show star (L.shift x) * L.asc 1 k = star (star (L.asc 1 k) * L.shift x) by
        rw [star_mul, star_star], L.cond_star, ← hy, smul_mul_assoc,
      show star y * L.asc 0 k = star (star (L.asc 0 k) * y) by rw [star_mul, star_star], map_smul,
      L.cond_star, smul_smul, star_smul, star_star, star_mul, hDs]
  rw [Tower.rot, ← h1, ← h2, h3, coe_smul, smul_smul, tr_e_one_eq φ hφe hφtr, hDi]
  congr 1
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  ring

include hT hφ hφe hφtr in
/-- Repeated double clicks are repeated rotations by two strings. -/
theorem rot_iterate_eq {k : ℕ} (hk : 1 ≤ k) {x : 𝔄} (hx : x ∈ L.alg 0 k) (i : ℕ) :
    (Tower.rot T e tr k)^[i] (φ x) = (((L.modulus : ℂ) ^ 2) ^ (k - 1)) ^ i •
      (φ (star ((twoClicks L k)^[i] (star x))) : B) := by
  induction i with
  | zero => rw [pow_zero, one_smul]; simp
  | succ i ih =>
    set z := (twoClicks L k)^[i] (star x) with hz
    have hzm : z ∈ L.alg 0 k := by
      rcases i with _ | i
      · exact star_mem hx
      · rw [hz, Function.iterate_succ_apply']
        exact twoClicks_mem _ _
    set c := (((L.modulus : ℂ) ^ 2) ^ (k - 1)) ^ i with hc
    have hcs : star c = c := by simp [hc]
    have h1 : twoClicks L k (c • z) = c • twoClicks L k z := by
      rw [twoClicks, twoClicks, shift_smul, map_smul, map_smul]
    rw [Function.iterate_succ_apply', ih, ← coe_smul,
      rot_eq hT φ hφ hφe hφtr hk ((L.alg 0 k).smul_mem (star_mem hzm) c), star_smul, star_star, hcs,
      h1, star_smul, hcs, coe_smul, smul_smul, Function.iterate_succ_apply', ← hz,
      pow_succ' (((L.modulus : ℂ) ^ 2) ^ (k - 1)) i]

include hT hφ hφe hφtr in
/-- **The half turn is a power of the rotation by two strings.** -/
theorem coe_rotation (hst : L.IsStandard) {m : ℕ} (hm : 1 ≤ m) {x : 𝔄} (hx : x ∈ L.alg 0 (2 * m)) :
    (φ (SmallIndexSubfactors.rotation L (2 * m) x) : B) =
      (Tower.rot T e tr (2 * m))^[m] (φ x) := by
  have hl : star (((L.modulus : ℂ)⁻¹ ^ 2) ^ (m * (2 * m - 1))) =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ (m * (2 * m - 1)) := by simp
  have h0 : (L.modulus : ℂ) ^ 2 * (L.modulus : ℂ)⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 L.modulus_pos.ne'), one_pow]
  rw [rot_iterate_eq hT φ hφ hφe hφtr (by omega) hx, twoClicks_iterate hst m (star_mem hx),
    rotation_star hst hx, star_smul, star_star, hl, coe_smul, smul_smul, ← pow_mul, mul_comm m,
    ← mul_pow, h0, one_pow, one_smul]

include hφ hφe hφtr in
/-- **The half turn is a power of the Jones–Ocneanu rotation.** Let the λ-lattice be matched with
the relative commutants of a Jones tower. On the level `n` the rotation of the λ-lattice is the
`m`-th power of the Jones–Ocneanu rotation of the level `2 m`, where `n` is `2 m` or `2 m - 1`. -/
theorem rotation_eq_iterate (hst : L.IsStandard) {n k m : ℕ} (hk : k + 1 = 2 * m)
    (hn : n = k ∨ n = k + 1) {x : 𝔄} (hx : x ∈ L.alg 0 n) (y : T (k + 1)) (hy : (y : B) = φ x) :
    (φ (SmallIndexSubfactors.rotation L n x) : B) = (_root_.Subfactor.rotation hT k)^[m] y := by
  have hext := Tower.isExtremal_of_matching hT φ hφ hφe hφtr
  have hx' : x ∈ L.alg 0 (k + 1) := L.alg_mono _ _ _ _ le_rfl (by omega) hx
  have h1 : SmallIndexSubfactors.rotation L n x = SmallIndexSubfactors.rotation L (k + 1) x := by
    rcases hn with rfl | rfl
    · exact (rotation_succ_of_odd (by rw [← Nat.not_even_iff_odd, ← Nat.even_add_one, hk]; simp)
        hx).symm
    · rfl
  have hmem : ∀ i, (Tower.rot T e tr (k + 1))^[i] y ∈ relativeCommutant (T 0) (T (k + 1)) := by
    intro i
    induction i with
    | zero => rw [hy]; exact (hφ 0 (k + 1) x).1 hx'
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact Tower.rot_mem hT.isAlgebraic ih
  have key : ∀ i, (((_root_.Subfactor.rotation hT k)^[i] y : T (k + 1)) : B) =
      (Tower.rot T e tr (k + 1))^[i] y := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      exact coe_rotation_eq_rot hT hext k _ (by rw [ih]; exact hmem i)
  rw [key, hy, h1, hk]
  rw [hk] at hx'
  exact coe_rotation hT φ hφ hφe hφtr hst (by omega) hx'

end Tower

end Published3.Links.Subfactor
