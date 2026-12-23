import Canon.Lemmas.Subfactor.Chirality.CupGram
import Canon.Lemmas.Subfactor.Gap.DualGraph
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.DihedralWindow
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.Windows
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The generator of a lattice with the graphs of the dihedral subfactor of index five

A generator of such a lattice is a self-adjoint `x` of `A 0 2` with `x² = 1 - e 1`, trace zero,
spanning `A 0 2` with the Temperley-Lieb part, such that the corners of `A 0 3` at the two
projections `P s = (1 - e 1 + s x) / 2` have at most two dimensions. If the dual lattice has one
too, the side element `y` of `x` is `c` times that of the dual with `|c| = 1`, and `w = c²` is
found to be `1`: writing `W = P b P - P / 5` for `b = e 2`, the corner relation is `P y P = β W`
with `β = - s d (1 + w) / 2` by a trace computation, and the standard condition, in the form
`y e 3 = d w (shift x) e 2 e 3` with `shift x` commuting with `P`, gives `β² = 5 w²`.

## Main definitions

* `SmallIndexSubfactors.IsDihedralGenerator`: the hypotheses on `x`.
* `SmallIndexSubfactors.branchProj`: the projection `P s`.

## Main results

* `SmallIndexSubfactors.IsDihedralGenerator.isDihedralWindow`: `(e 1, x)` and `(e 2, y)` satisfy
  the window relations.
* `SmallIndexSubfactors.IsDihedralGenerator.side_mul_e_three`: `y e 3 = d (shift x) e 2 e 3`.
-/

open Module LambdaLattice
open scoped ComplexConjugate

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- The projection `(1 - a + s x) / 2`. -/
noncomputable def branchProj (a x : 𝔄) (s : ℂ) : 𝔄 :=
  (2 : ℂ)⁻¹ • (1 - a + s • x)

/-- The hypotheses on the new element of `A 0 2` of a lattice with the graphs of the dihedral
subfactor of index five. -/
structure IsDihedralGenerator (L : LambdaLattice 𝔄) (x : 𝔄) : Prop where
  /-- The index is five. -/
  modulus_sq : L.modulus ^ 2 = 5
  /-- The lattice is irreducible. -/
  alg_one : L.alg 0 1 = ⊥
  /-- The element lies in `A 0 2`. -/
  mem : x ∈ L.alg 0 2
  /-- The element is self-adjoint. -/
  star_eq : star x = x
  /-- Its square is the complement of the Jones projection. -/
  mul_self : x * x = 1 - L.e 1
  /-- The two branches have the same trace. -/
  tr_eq_zero : L.tr x = 0
  /-- With the Temperley-Lieb part it spans `A 0 2`. -/
  span : ∀ z ∈ L.alg 0 2, z ∈ dihedralSpan (L.e 1) x
  /-- Two branches meet in at most two vertices of the next level, by single edges. -/
  finrank_corner : ∀ s t : ℂ, s = 1 ∨ s = -1 → t = 1 ∨ t = -1 →
    finrank ℂ (L.corner 3 (branchProj (L.e 1) x s) (branchProj (L.e 1) x t)) ≤ 2

/-- Two independent elements of a subspace of dimension at most two span it. -/
theorem exists_eq_add_of_finrank_le_two {M : Type*} [AddCommGroup M] [Module ℂ M]
    {S : Submodule ℂ M} [FiniteDimensional ℂ S] (hS : finrank ℂ S ≤ 2) {u v z : M} (hu : u ∈ S)
    (hv : v ∈ S) (hz : z ∈ S) (hind : ∀ α β : ℂ, α • u + β • v = 0 → α = 0 ∧ β = 0) :
    ∃ α β : ℂ, z = α • u + β • v := by
  have hle : Submodule.span ℂ (Set.range ![u, v]) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> assumption
  have heq : Submodule.span ℂ (Set.range ![u, v]) = S := by
    refine Submodule.eq_of_le_of_finrank_le hle (hS.trans ?_)
    rw [finrank_span_eq_card (LinearIndependent.pair_iff.2 hind)]
    simp
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (heq.ge hz)
  exact ⟨f 0, f 1, by simpa [Fin.sum_univ_two] using hf.symm⟩

namespace IsDihedralGenerator

variable {L : LambdaLattice 𝔄} {x : 𝔄} (h : IsDihedralGenerator L x)
include h

/-- `d⁻² = 1 / 5`. -/
theorem inv_modulus_sq : (L.modulus : ℂ)⁻¹ ^ 2 = (5 : ℂ)⁻¹ := by
  rw [inv_pow, ← Complex.ofReal_pow, h.modulus_sq, Complex.ofReal_ofNat]

/-- `d * d = 5`. -/
theorem modulus_mul_self : (L.modulus : ℂ) * L.modulus = 5 := by
  rw [← sq, ← Complex.ofReal_pow, h.modulus_sq, Complex.ofReal_ofNat]

/-- The cap kills the element. -/
theorem mul_e : x * L.e 1 = 0 := by
  refine L.star_mul_self_eq_zero_iff.1 ?_
  have he := L.e_isStarProjection 1 le_rfl
  rw [star_mul, he.isSelfAdjoint.star_eq, h.star_eq, mul_assoc, ← mul_assoc x x, h.mul_self,
    sub_mul, one_mul, he.isIdempotentElem.eq, sub_self, mul_zero]

/-- The cap kills the element on the left. -/
theorem e_mul : L.e 1 * x = 0 := by
  have := congrArg star h.mul_e
  rwa [star_mul, h.star_eq, (L.e_isStarProjection 1 le_rfl).isSelfAdjoint.star_eq, star_zero]
    at this

/-- Both expectations of an element of `A 0 2` into the first level are its trace. -/
theorem cond_eq_tr_smul {i : ℕ} (z : 𝔄) : L.cond i (i + 1) z = L.tr z • (1 : 𝔄) := by
  have h2 := L.cond_mem i (i + 1) z
  rw [alg_succ_eq_bot_of_alg_one h.alg_one i, StarSubalgebra.mem_bot] at h2
  obtain ⟨c, hc⟩ := h2
  rw [← L.tr_cond i (i + 1) z, ← hc, L.tr_algebraMap, Algebra.algebraMap_eq_smul_one]

/-- The element is capless. -/
theorem isCapless : L.IsCapless 2 x where
  mem := h.mem
  star_eq := h.star_eq
  mul_e j hj hj' := by
    obtain rfl : j = 1 := by omega
    exact h.mul_e
  cond_right := by rw [show 2 - 1 = 0 + 1 from rfl, h.cond_eq_tr_smul, h.tr_eq_zero, zero_smul]
  cond_left := by rw [show (2 : ℕ) = 1 + 1 from rfl, h.cond_eq_tr_smul, h.tr_eq_zero, zero_smul]

/-- The second Jones projection compresses an element of `A 0 2` to its trace. -/
theorem e_two_mul_mul_e_two {z : 𝔄} (hz : z ∈ L.alg 0 2) :
    L.e 2 * z * L.e 2 = L.tr z • L.e 2 := by
  rw [L.e_mul_mul_e 0 2 (by omega) z hz, show 2 - 1 = 0 + 1 from rfl, h.cond_eq_tr_smul,
    smul_mul_assoc, one_mul]

/-- One click of rotation. -/
theorem side_mul_e : L.cupSide 2 x * L.e 1 = (L.modulus : ℂ) • (x * L.e 2 * L.e 1) := by
  obtain ⟨a, -, hxv, hy⟩ := h.isCapless.exists_side_mul_e one_le_two
  have hasc : star (L.asc 0 2) = L.e 2 * L.e 1 := by
    rw [L.asc_succ, L.asc_succ, L.asc_zero, one_mul, star_mul,
      (L.e_isStarProjection 2 (by omega)).isSelfAdjoint.star_eq,
      (L.e_isStarProjection 1 le_rfl).isSelfAdjoint.star_eq]
  rw [cupSide, hy, smul_smul, smul_mul_assoc, ← hxv, hasc, ← mul_assoc, h.inv_modulus_sq]
  congr 1
  linear_combination ((L.modulus : ℂ) / 5) * h.modulus_mul_self

/-- The branch projections. -/
theorem branchProj_mem (s : ℂ) : branchProj (L.e 1) x s ∈ L.alg 0 2 :=
  StarSubalgebra.smul_mem _ (add_mem (sub_mem (one_mem _) (L.e_mem 1 le_rfl))
    (StarSubalgebra.smul_mem _ h.mem _)) _

/-- The branches are projections. -/
theorem branchProj_isStarProjection {s : ℂ} (hs : s = 1 ∨ s = -1) :
    IsStarProjection (branchProj (L.e 1) x s) := by
  have he := L.e_isStarProjection 1 le_rfl
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨?_, ?_⟩
  · change branchProj (L.e 1) x s * branchProj (L.e 1) x s = _
    simp only [branchProj, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul,
      mul_one, one_mul, he.isIdempotentElem.eq, h.mul_e, h.e_mul, h.mul_self, smul_zero]
    match_scalars <;>
      first
      | linear_combination ((4 : ℂ)⁻¹) * hss
      | linear_combination (-(4 : ℂ)⁻¹) * hss
      | ring
  · change star (branchProj (L.e 1) x s) = _
    rcases hs with rfl | rfl <;>
      simp [branchProj, star_smul, he.isSelfAdjoint.star_eq, h.star_eq]

/-- The trace of a branch is `2 / 5`. -/
theorem tr_branchProj (s : ℂ) : L.tr (branchProj (L.e 1) x s) = 2 / 5 := by
  rw [branchProj, map_smul, map_add, map_sub, map_smul, L.tr_one, L.tr_e le_rfl, h.tr_eq_zero,
    h.inv_modulus_sq, smul_zero, add_zero, smul_eq_mul]
  norm_num

/-- The trace of a branch against the second Jones projection. -/
theorem tr_e_two_mul_branchProj (s : ℂ) : L.tr (L.e 2 * branchProj (L.e 1) x s) = 2 / 25 := by
  rw [L.tr_mul_comm, L.tr_mul_e (by omega) (h.branchProj_mem s), h.tr_branchProj, h.inv_modulus_sq]
  norm_num

/-- The trace of a compressed Jones projection against itself. -/
theorem tr_e_two_mul_compress (s t : ℂ) :
    L.tr (L.e 2 * (branchProj (L.e 1) x s * L.e 2 * branchProj (L.e 1) x t)) = 4 / 125 := by
  rw [← mul_assoc, ← mul_assoc, h.e_two_mul_mul_e_two (h.branchProj_mem s), smul_mul_assoc,
    map_smul, h.tr_e_two_mul_branchProj, h.tr_branchProj, smul_eq_mul]
  norm_num

/-- A branch and its compressed Jones projection are independent. -/
theorem eq_zero_of_smul_add_smul {s : ℂ} (hs : s = 1 ∨ s = -1) {α β : ℂ}
    (h0 : α • branchProj (L.e 1) x s + β • (branchProj (L.e 1) x s * L.e 2 *
      branchProj (L.e 1) x s) = 0) : α = 0 ∧ β = 0 := by
  set P := branchProj (L.e 1) x s
  have hP := h.branchProj_isStarProjection hs
  have h1 := congrArg L.tr h0
  have h2 := congrArg (fun z => L.tr (L.e 2 * z)) h0
  simp only [map_add, map_smul, map_zero, mul_add, mul_smul_comm, mul_zero, smul_eq_mul] at h1 h2
  rw [h.tr_branchProj, L.tr_mul_comm, ← mul_assoc, hP.isIdempotentElem.eq, L.tr_mul_comm,
    h.tr_e_two_mul_branchProj] at h1
  rw [h.tr_e_two_mul_branchProj, h.tr_e_two_mul_compress] at h2
  constructor
  · linear_combination 5 * h1 - (25 / 2) * h2
  · linear_combination (125 / 2) * h2 - (25 / 2) * h1

/-- The 2-shift of the element squares to the complement of the third Jones projection. -/
theorem shift_mul_self : L.shift x * L.shift x = 1 - L.e 3 := by
  rw [← shift_mul, h.mul_self]
  change L.shiftHom (1 - L.e 1) = _
  rw [map_sub, map_one]
  exact congrArg (1 - ·) (shift_e le_rfl)

/-- The 2-shift of the element is killed by the third Jones projection. -/
theorem shift_mul_e_three : L.shift x * L.e 3 = 0 := by
  rw [← shift_e (L := L) le_rfl, ← shift_mul, h.mul_e, shift_zero]

variable {k : L.dualCarrier} (hk : IsDihedralGenerator L.dual k)
include hk

/-- The side element is a unimodular multiple of the generator of the dual, so its square is a
unimodular multiple of the complement of the second Jones projection. -/
theorem exists_side_eq_smul :
    ∃ c : ℂ, conj c * c = 1 ∧ L.cupSide 2 x = c • (k : 𝔄) ∧ L.cupSide 2 x * L.e 2 = 0 ∧
      L.e 2 * L.cupSide 2 x = 0 ∧
      L.cupSide 2 x * L.cupSide 2 x = (c * c) • (1 - L.e 2) := by
  have hke : (k : 𝔄) * L.e 2 = 0 := by
    have := congrArg Subtype.val hk.mul_e
    rwa [MulMemClass.coe_mul, L.dual_e le_rfl] at this
  have hek : L.e 2 * (k : 𝔄) = 0 := by
    have := congrArg Subtype.val hk.e_mul
    rwa [MulMemClass.coe_mul, L.dual_e le_rfl] at this
  have hkk : (k : 𝔄) * k = 1 - L.e 2 := by
    have := congrArg Subtype.val hk.mul_self
    rwa [MulMemClass.coe_mul, AddSubgroupClass.coe_sub, OneMemClass.coe_one, L.dual_e le_rfl]
      at this
  have hks : star (k : 𝔄) = k := congrArg Subtype.val hk.star_eq
  have htk : L.tr (k : 𝔄) = 0 := hk.tr_eq_zero
  have hymem : L.cupSide 2 x ∈ L.alg 1 3 := IsCapless.side_mem
  have hy' : L.cupSide 2 x ∈ Submodule.span ℂ ({1, L.e 2, (k : 𝔄)} : Set 𝔄) := by
    have hyc : L.cupSide 2 x ∈ L.dualCarrier := ⟨3, hymem⟩
    have := Submodule.apply_mem_span_image_of_mem_span L.dualCarrier.subtype.toAlgHom.toLinearMap
      (hk.span ⟨_, hyc⟩ hymem)
    simpa [Set.image_insert_eq, L.dual_e le_rfl] using this
  simp only [Submodule.mem_span_insert, Submodule.mem_span_singleton] at hy'
  obtain ⟨α, _, ⟨β, _, ⟨c, rfl⟩, rfl⟩, hy⟩ := hy'
  have he2 : L.e 2 ∈ L.jonesAlg 0 3 := L.e_mem_jonesAlg (by omega) (by omega)
  have h1 := (h.isCapless.tr_mul_side (one_mem _)).1
  have h2 := (h.isCapless.tr_mul_side he2).1
  have he := L.e_isStarProjection 2 (by omega)
  simp only [hy, mul_add, mul_smul_comm, mul_one, one_mul, he.isIdempotentElem.eq, hek, map_add,
    map_smul, htk, L.tr_one, L.tr_e (show 1 ≤ 2 by omega), h.inv_modulus_sq,
    smul_eq_mul, mul_zero, add_zero, smul_zero] at h1 h2
  have hα : α = 0 := by linear_combination (5 / 4 : ℂ) * h1 - (5 / 4 : ℂ) * h2
  have hβ : β = 0 := by linear_combination (25 / 4 : ℂ) * h2 - (5 / 4 : ℂ) * h1
  rw [hα, hβ, zero_smul, zero_smul, zero_add, zero_add] at hy
  have hn := h.isCapless.tr_side_self one_le_two
  rw [hy, star_smul, hks, smul_mul_smul_comm, map_smul, hkk, h.mul_self, map_sub, map_sub,
    L.tr_one, L.tr_e le_rfl, L.tr_e (show 1 ≤ 2 by omega), h.inv_modulus_sq, smul_eq_mul,
    Complex.star_def] at hn
  refine ⟨c, ?_, hy, ?_, ?_, ?_⟩
  · linear_combination (5 / 4 : ℂ) * hn
  · rw [hy, smul_mul_assoc, hke, smul_zero]
  · rw [hy, mul_smul_comm, hek, smul_zero]
  · rw [hy, smul_mul_smul_comm, hkk]

variable {y : 𝔄} {c : ℂ} (hy : y = L.cupSide 2 x) (hc : conj c * c = 1)
  (hyk : L.cupSide 2 x = c • (k : 𝔄))
include hy hc hyk

/-- The cap on the side element, one click back. -/
theorem e_mul_side : L.e 1 * y = (c * c * L.modulus) • (L.e 1 * L.e 2 * x) := by
  have hks : star (k : 𝔄) = k := congrArg Subtype.val hk.star_eq
  have h2 := congrArg star h.side_mul_e
  simp only [star_mul, star_smul, Complex.star_def, Complex.conj_ofReal, h.star_eq, hks, hyk,
    (L.e_isStarProjection 1 le_rfl).isSelfAdjoint.star_eq,
    (L.e_isStarProjection 2 (by omega)).isSelfAdjoint.star_eq, mul_smul_comm, ← mul_assoc] at h2
  calc L.e 1 * y = (c * c) • (conj c • (L.e 1 * (k : 𝔄))) := by
        rw [hy, hyk, mul_smul_comm, smul_smul]
        congr 1
        linear_combination -c * hc
    _ = (c * c * L.modulus) • (L.e 1 * L.e 2 * x) := by rw [h2, smul_smul]

/-- The side element against the third Jones projection: the standard condition enters through
the 2-shift of `x`. -/
theorem side_mul_e_three_aux :
    y * L.e 3 = (L.modulus * (c * c)) • (L.shift x * L.e 2 * L.e 3) := by
  have hasc : L.asc 0 3 = L.e 1 * L.e 2 * L.e 3 := by
    rw [L.asc_succ, L.asc_succ, L.asc_succ, L.asc_zero, one_mul]
  have hs := (isShift_shift (L := L) h.mem).2
  rw [hasc] at hs
  have hz : L.shift x ∈ L.alg 2 4 := shift_mem h.mem
  have hcomm : L.e 1 * L.shift x = L.shift x * L.e 1 := L.e_mul_comm_of_mem' le_rfl le_rfl hz
  have hcx : L.e 3 * x = x * L.e 3 := L.e_mul_comm_of_mem le_rfl h.mem
  set E := y * L.e 3 - (L.modulus * (c * c)) • (L.shift x * L.e 2 * L.e 3) with hE
  have hyA : y ∈ L.alg 1 4 := hy ▸ L.alg_mono _ _ _ _ le_rfl (by omega) IsCapless.side_mem
  have hEm : E ∈ L.alg 1 4 := by
    refine sub_mem (mul_mem hyA ?_) (StarSubalgebra.smul_mem _ (mul_mem (mul_mem ?_ ?_) ?_) _)
    · exact L.alg_mono _ _ _ _ (by omega) le_rfl (L.e_mem 3 (by omega))
    · exact L.alg_mono _ _ _ _ (by omega) le_rfl hz
    · exact L.alg_mono _ _ _ _ (by omega) (by omega) (L.e_mem 2 (by omega))
    · exact L.alg_mono _ _ _ _ (by omega) le_rfl (L.e_mem 3 (by omega))
  have h0 : L.e 1 * E = 0 := by
    rw [hE, mul_sub, mul_smul_comm, ← mul_assoc, h.e_mul_side hk hy hc hyk, smul_mul_assoc,
      show L.e 1 * (L.shift x * L.e 2 * L.e 3) = L.shift x * (L.e 1 * L.e 2 * L.e 3) by
        simp only [← mul_assoc, hcomm],
      hs, mul_assoc _ x, ← hcx, ← mul_assoc, mul_comm (L.modulus : ℂ), sub_self]
  have h1 : star E * L.e 1 = 0 := by
    have := congrArg star h0
    rwa [star_mul, (L.e_isStarProjection 1 le_rfl).isSelfAdjoint.star_eq, star_zero] at this
  have hE0 := L.eq_zero_of_mul_e_eq_zero' le_rfl (star_mem hEm) h1
  rwa [star_eq_zero, hE, sub_eq_zero] at hE0

variable (hst : L.IsStandard) (hye : y * L.e 2 = 0) (hey : L.e 2 * y = 0)
  (hyy : y * y = (c * c) • (1 - L.e 2))
include hye hey hyy

omit hst hye in
/-- The traces of the words that enter the corner relation. -/
theorem tr_e_two_mul_words :
    L.tr (L.e 2 * (L.e 1 * y * x)) = 4 / 125 * (c * c * L.modulus) ∧
      L.tr (L.e 2 * (x * y * L.e 1)) = 4 / 125 * L.modulus ∧
      L.tr (L.e 2 * (x * y * x)) = 0 := by
  have he := L.e_isStarProjection 1 le_rfl
  have he' := L.e_isStarProjection 2 (by omega)
  have haba := L.e_mul_e_succ_mul_e 1 le_rfl
  have hbab := L.e_succ_mul_e_mul_e_succ 1 le_rfl
  rw [h.inv_modulus_sq, show 1 + 1 = 2 from rfl] at haba hbab
  have hab : L.tr (L.e 1 * L.e 2) = 25⁻¹ := by
    rw [L.tr_e_one_mul_e_two, h.inv_modulus_sq]; norm_num
  have hye1 : y * L.e 1 = (L.modulus : ℂ) • (x * L.e 2 * L.e 1) := hy ▸ h.side_mul_e
  have hey1 := h.e_mul_side hk hy hc hyk
  have hbay : L.e 2 * L.e 1 * y = (c * c * L.modulus / 5) • (L.e 2 * x) := by
    rw [mul_assoc, hey1, mul_smul_comm, ← mul_assoc, ← mul_assoc, hbab, smul_mul_assoc, smul_smul,
      div_eq_mul_inv]
  have hbxxb : L.e 2 * (x * x) * L.e 2 = (4 / 5 : ℂ) • L.e 2 := by
    rw [h.mul_self, mul_sub, mul_one, sub_mul, he'.isIdempotentElem.eq, hbab]
    match_scalars
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_assoc, ← mul_assoc, hbay, smul_mul_assoc, map_smul, mul_assoc (L.e 2) x x,
      h.mul_self, mul_sub,
      mul_one, map_sub, L.tr_e (show 1 ≤ 2 by omega), L.tr_mul_comm, hab, h.inv_modulus_sq,
      smul_eq_mul]
    ring
  · rw [mul_assoc x, hye1, mul_smul_comm, mul_smul_comm, map_smul,
      show L.e 2 * (x * (x * L.e 2 * L.e 1)) = L.e 2 * (x * x) * L.e 2 * L.e 1 by
        simp only [mul_assoc],
      hbxxb, smul_mul_assoc, map_smul, L.tr_mul_comm, hab, smul_eq_mul, smul_eq_mul]
    ring
  · have hd : (L.modulus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 L.modulus_pos.ne'
    have hc0 : c * c * (L.modulus : ℂ) / 5 ≠ 0 := by
      have : c ≠ 0 := fun h0 => by simp [h0] at hc
      exact div_ne_zero (mul_ne_zero (mul_ne_zero this this) hd) (by norm_num)
    have hbx : L.e 2 * x = (c * c * L.modulus / 5)⁻¹ • (L.e 2 * L.e 1 * y) := by
      rw [hbay, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have hxba : x * L.e 2 * L.e 1 = (L.modulus : ℂ)⁻¹ • (y * L.e 1) := by
      rw [hye1, smul_smul, inv_mul_cancel₀ hd, one_smul]
    have hy3 : y * y * y = (c * c) • y := by
      rw [hyy, smul_mul_assoc, sub_mul, one_mul, hey, sub_zero]
    have hay : L.tr (L.e 1 * y) = 0 := by
      rw [L.tr_mul_comm, hye1, map_smul, L.tr_mul_comm, ← mul_assoc, h.e_mul, zero_mul, map_zero,
        smul_zero]
    rw [← mul_assoc, ← mul_assoc, hbx, smul_mul_assoc, smul_mul_assoc, map_smul, L.tr_mul_comm,
      show x * (L.e 2 * L.e 1 * y * y) = x * L.e 2 * L.e 1 * (y * y) by simp only [mul_assoc],
      hxba, smul_mul_assoc, map_smul, L.tr_mul_comm (y * L.e 1), ← mul_assoc, hy3, smul_mul_assoc,
      map_smul, L.tr_mul_comm, hay, smul_zero, smul_zero, smul_zero]

omit hst in
/-- The corner of the side element at a branch is `β (P b P - P / 5)`. -/
theorem branch_side_branch {s : ℂ} (hs : s = 1 ∨ s = -1) :
    branchProj (L.e 1) x s * y * branchProj (L.e 1) x s =
      (-s * L.modulus * (1 + c * c) / 2) • (branchProj (L.e 1) x s * L.e 2 *
        branchProj (L.e 1) x s - (5 : ℂ)⁻¹ • branchProj (L.e 1) x s) := by
  set P := branchProj (L.e 1) x s with hPdef
  have hP := h.branchProj_isStarProjection hs
  have hPm : P ∈ L.alg 0 3 := L.alg_mono _ _ _ _ le_rfl (by omega) (h.branchProj_mem s)
  have hym : y ∈ L.alg 1 3 := hy ▸ IsCapless.side_mem
  have hyA : y ∈ L.alg 0 3 := L.alg_mono _ _ _ _ (by omega) le_rfl hym
  have hbA : L.e 2 ∈ L.alg 0 3 := L.alg_mono _ _ _ _ (by omega) le_rfl (L.e_mem 2 (by omega))
  have := L.finiteDimensional_corner 3 P P
  obtain ⟨α, β, hαβ⟩ := exists_eq_add_of_finrank_le_two (h.finrank_corner s s hs hs)
    (u := P) (v := P * L.e 2 * P) (z := P * y * P)
    ((L.mem_corner 3).2 ⟨1, one_mem _, by rw [mul_one, hP.isIdempotentElem.eq]⟩)
    ((L.mem_corner 3).2 ⟨_, hbA, rfl⟩) ((L.mem_corner 3).2 ⟨_, hyA, rfl⟩)
    (fun α β h0 => h.eq_zero_of_smul_add_smul hs h0)
  have hty : L.tr y = 0 := by
    have := (h.isCapless.tr_mul_side (one_mem _)).1
    rwa [one_mul, ← hy] at this
  have h1 := congrArg L.tr hαβ
  rw [L.tr_mul_comm, ← mul_assoc, hP.isIdempotentElem.eq, map_add, map_smul, map_smul,
    tr_mul_of_alg_eq_bot h.alg_one (k := 1) (by omega) (h.branchProj_mem s) hym, hty, mul_zero,
    h.tr_branchProj, L.tr_mul_comm, ← mul_assoc, hP.isIdempotentElem.eq, L.tr_mul_comm,
    h.tr_e_two_mul_branchProj, smul_eq_mul, smul_eq_mul] at h1
  obtain ⟨t1, t2, t3⟩ := h.tr_e_two_mul_words hk hy hc hyk hey hyy
  have hbyz : ∀ z, L.tr (L.e 2 * (y * z)) = 0 := fun z => by
    rw [← mul_assoc, hey, zero_mul, map_zero]
  have hbzy : ∀ z, L.tr (L.e 2 * (z * y)) = 0 := fun z => by
    rw [L.tr_mul_comm, mul_assoc, hye, mul_zero, map_zero]
  have haya : L.e 1 * y * L.e 1 = 0 := by
    rw [mul_assoc, hy, h.side_mul_e, mul_smul_comm, ← mul_assoc, ← mul_assoc, h.e_mul, zero_mul,
      zero_mul, smul_zero]
  have h2 := congrArg (fun z => L.tr (L.e 2 * z)) hαβ
  have hexp : P * y * P = (4 : ℂ)⁻¹ • (y * (1 - L.e 1 + s • x) + (s • x - L.e 1) * y +
      L.e 1 * y * L.e 1 - s • (L.e 1 * y * x) - s • (x * y * L.e 1) +
      (s * s) • (x * y * x)) := by
    simp only [hPdef, branchProj, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub,
      sub_mul, mul_one, one_mul]
    match_scalars <;> ring
  simp only [hexp, mul_add, mul_sub, mul_smul_comm, map_add, map_sub, map_smul, haya, mul_zero,
    map_zero, t1, t2, t3, smul_eq_mul, mul_one, sub_mul, smul_mul_assoc, hbyz, hbzy,
    L.tr_mul_comm (L.e 2) y] at h2
  have e1 : L.tr (L.e 2 * P) = 2 / 25 := h.tr_e_two_mul_branchProj s
  have e2 : L.tr (L.e 2 * (P * L.e 2 * P)) = 4 / 125 := h.tr_e_two_mul_compress s s
  have hb0 : L.tr (L.e 2 * y) = 0 := by rw [hey, map_zero]
  simp only [L.tr_mul_comm y (L.e 2), hb0, e1, e2] at h2
  rw [hαβ, smul_sub, smul_smul]
  have hβ : β = -s * L.modulus * (1 + c * c) / 2 := by
    linear_combination -(125 / 2) * h2 + (25 / 2) * h1
  have hα : α = -(β * (5 : ℂ)⁻¹) := by linear_combination -(5 / 2) * h1
  rw [← hβ, hα, neg_smul, neg_add_eq_sub]

include hst in
/-- The phase of the side element is one. -/
theorem mul_self_eq_one : c * c = 1 := by
  obtain ⟨s, hsdef⟩ : ∃ s : ℂ, s = 1 := ⟨1, rfl⟩
  have hs : s = 1 ∨ s = -1 := Or.inl hsdef
  set P := branchProj (L.e 1) x s with hPdef
  set W := P * L.e 2 * P - (5 : ℂ)⁻¹ • P with hW
  set β := -s * (L.modulus : ℂ) * (1 + c * c) / 2 with hβ
  set κ := (L.modulus : ℂ) * (c * c) with hκ
  set z := L.shift x with hzdef
  have hPm := h.branchProj_mem s
  have hPm' : P ∈ L.alg 0 3 := L.alg_mono _ _ _ _ le_rfl (by omega) hPm
  have hWm : W ∈ L.alg 0 3 := sub_mem (mul_mem (mul_mem hPm'
    (L.alg_mono _ _ _ _ (by omega) le_rfl (L.e_mem 2 (by omega)))) hPm')
    (StarSubalgebra.smul_mem _ hPm' _)
  have hcP : L.e 3 * P = P * L.e 3 := L.e_mul_comm_of_mem le_rfl hPm
  have hPz : P * z = z * P :=
    hst 0 2 2 4 le_rfl (by omega) (by omega) _ hPm _ (shift_mem h.mem)
  have hze : z * L.e 3 = 0 := h.shift_mul_e_three
  have hzPc : z * P * L.e 3 = 0 := by rw [mul_assoc, ← hcP, ← mul_assoc, hze, zero_mul]
  have hzW : z * W * L.e 3 = z * P * L.e 2 * P * L.e 3 := by
    rw [hW, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hzPc, smul_zero, sub_zero]
    simp only [mul_assoc]
  have hrel : β • (W * L.e 3) = κ • (z * W * L.e 3) := by
    rw [← smul_mul_assoc, ← h.branch_side_branch hk hy hc hyk hye hey hyy hs, hzW,
      mul_assoc _ P, ← hcP, ← mul_assoc, mul_assoc P y, h.side_mul_e_three_aux hk hy hc hyk,
      ← hzdef, mul_smul_comm, smul_mul_assoc, ← hκ]
    congr 1
    calc P * (z * L.e 2 * L.e 3) * P = P * z * L.e 2 * (L.e 3 * P) := by simp only [mul_assoc]
      _ = z * P * L.e 2 * P * L.e 3 := by rw [hPz, hcP]; simp only [mul_assoc]
  have hcWc : L.e 3 * W * L.e 3 = 0 := by
    rw [L.e_mul_mul_e 0 3 (by omega) W hWm, hW, map_sub, map_smul, show 3 - 1 = 2 from rfl,
      L.cond_mul_of_mem_right _ hPm, L.cond_mul_of_mem_left hPm, L.cond_e 0 2 (by omega),
      h.inv_modulus_sq, mul_smul_comm, mul_one, smul_mul_assoc,
      (h.branchProj_isStarProjection hs).isIdempotentElem.eq, L.cond_of_mem hPm, sub_self,
      zero_mul]
  have hzzW : z * (z * W * L.e 3) = W * L.e 3 := by
    rw [← mul_assoc, ← mul_assoc, h.shift_mul_self, sub_mul, one_mul, sub_mul, hcWc, sub_zero]
  have hne : W * L.e 3 ≠ 0 := fun h0 => by
    have hW0 := L.eq_zero_of_mul_e_eq_zero (by omega) hWm h0
    rw [hW, sub_eq_add_neg, add_comm, ← neg_smul] at hW0
    have := (h.eq_zero_of_smul_add_smul hs (α := -(5 : ℂ)⁻¹) (β := 1)
      (by simpa [one_smul] using hW0)).2
    exact one_ne_zero this
  have h1 := congrArg (z * ·) hrel
  simp only [mul_smul_comm, hzzW, ← mul_assoc z W] at h1
  have h2 : (β * β) • (W * L.e 3) = (κ * κ) • (W * L.e 3) := by
    rw [← smul_smul, hrel, smul_comm, h1, smul_smul]
  have h3 := smul_left_injective ℂ hne h2
  have h4 : ((c * c) - 1) * (3 * (c * c) + 1) = 0 := by
    rw [hβ, hκ, hsdef] at h3
    linear_combination (-(4 : ℂ) / 5) * h3 + ((1 + c * c) ^ 2 - 4 * (c * c) ^ 2) / 5 *
      h.modulus_mul_self
  refine sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right fun h5 => ?_)
  have e1 : 3 * (c * c) = -1 := by linear_combination h5
  have e2 : 3 * (conj c * conj c) = -1 := by
    simpa [map_mul, Complex.conj_ofReal, map_ofNat] using congrArg conj e1
  have : (9 : ℂ) = 1 := by
    linear_combination (3 * (conj c * conj c)) * e1 + (-1 : ℂ) * e2 - 9 * (conj c * c + 1) * hc
  norm_num at this

end IsDihedralGenerator

namespace IsDihedralGenerator

variable {L : LambdaLattice 𝔄} {x : 𝔄} (h : IsDihedralGenerator L x) (hst : L.IsStandard)
  {k : L.dualCarrier} (hk : IsDihedralGenerator L.dual k)
include h hst hk

/-- The side element is, up to sign, the generator of the dual. -/
theorem side_eq_or_eq_neg :
    L.cupSide 2 x = (k : 𝔄) ∨ L.cupSide 2 x = -(k : 𝔄) := by
  obtain ⟨c, hc, hyk, hye, hey, hyy⟩ := h.exists_side_eq_smul hk
  rcases mul_self_eq_one_iff.1 (h.mul_self_eq_one hk rfl hc hyk hst hye hey hyy) with rfl | rfl
  · exact Or.inl (by rwa [one_smul] at hyk)
  · exact Or.inr (by rwa [neg_one_smul] at hyk)

/-- The side element against the third Jones projection. -/
theorem side_mul_e_three :
    L.cupSide 2 x * L.e 3 = (L.modulus : ℂ) • (L.shift x * L.e 2 * L.e 3) := by
  obtain ⟨c, hc, hyk, hye, hey, hyy⟩ := h.exists_side_eq_smul hk
  rw [h.side_mul_e_three_aux hk rfl hc hyk, h.mul_self_eq_one hk rfl hc hyk hst hye hey hyy,
    mul_one]

/-- **The window relations at the bottom of the lattice.** -/
theorem isDihedralWindow :
    IsDihedralWindow (L.modulus : ℂ) (L.e 1) (L.e 2) x (L.cupSide 2 x) := by
  obtain ⟨c, hc, hyk, hye, hey, hyy⟩ := h.exists_side_eq_smul hk
  have hw := h.mul_self_eq_one hk rfl hc hyk hst hye hey hyy
  have hd : (L.modulus : ℂ) * L.modulus = 5 := h.modulus_mul_self
  have he := L.e_isStarProjection 1 le_rfl
  have he' := L.e_isStarProjection 2 (by omega)
  have haba := L.e_mul_e_succ_mul_e 1 le_rfl
  have hbab := L.e_succ_mul_e_mul_e_succ 1 le_rfl
  rw [h.inv_modulus_sq, show 1 + 1 = 2 from rfl] at haba hbab
  have hay := h.e_mul_side hk rfl hc hyk
  rw [hw, one_mul] at hay
  set y := L.cupSide 2 x with hy
  have hys : star y = y := by
    rcases h.side_eq_or_eq_neg hst hk with hy' | hy' <;> rw [hy, hy'] <;>
      simp only [star_neg, show star (k : 𝔄) = k from congrArg Subtype.val hk.star_eq]
  have hbay : L.e 2 * x = (L.modulus : ℂ) • (L.e 2 * L.e 1 * y) := by
    rw [mul_assoc (L.e 2), hay, mul_smul_comm, ← mul_assoc, ← mul_assoc, hbab, smul_mul_assoc,
      smul_smul, smul_smul, show (L.modulus : ℂ) * L.modulus * (5 : ℂ)⁻¹ = 1 by
        linear_combination (5 : ℂ)⁻¹ * hd, one_smul]
  refine
    { modulus_sq := by rw [sq, hd]
      a_mul_a := he.isIdempotentElem.eq
      b_mul_b := he'.isIdempotentElem.eq
      a_b_a := haba
      b_a_b := hbab
      x_mul_x := h.mul_self
      a_mul_x := h.e_mul
      x_mul_a := h.mul_e
      y_mul_y := by rw [hyy, hw, one_smul]
      b_mul_y := hey
      y_mul_b := hye
      y_mul_a := h.side_mul_e
      a_mul_y := hay
      x_mul_b := ?_
      b_mul_x := hbay
      x_y_x := ?_ }
  · have := congrArg star hbay
    simpa [star_mul, star_smul, h.star_eq, hys, he.isSelfAdjoint.star_eq,
      he'.isSelfAdjoint.star_eq, mul_assoc] using this
  · have h1 := h.branch_side_branch hk rfl hc hyk hye hey hyy (s := 1) (Or.inl rfl)
    have h2 := h.branch_side_branch hk rfl hc hyk hye hey hyy (s := -1) (Or.inr rfl)
    have h3 := congrArg₂ (· + ·) h1 h2
    have haya : L.e 1 * y * L.e 1 = 0 := by
      rw [mul_assoc, hy, h.side_mul_e, mul_smul_comm, ← mul_assoc, ← mul_assoc, h.e_mul, zero_mul,
        zero_mul, smul_zero]
    simp only [hw, branchProj, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul,
      mul_one, one_mul, haya, ← hy] at h3
    have hya : y * L.e 1 = (L.modulus : ℂ) • (x * L.e 2 * L.e 1) := h.side_mul_e
    rw [hya, hay] at h3
    linear_combination (norm := skip) (2 : ℂ) • h3
    match_scalars <;> ring

end IsDihedralGenerator

end SmallIndexSubfactors
