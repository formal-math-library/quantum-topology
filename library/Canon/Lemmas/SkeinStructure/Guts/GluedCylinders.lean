/-
A periodic chain of cylinders glued by symmetries of the disc.
-/
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# Chains of cylinders

Cylinders `D² × [0, 1]`, the top of each glued to the bottom of the next by a symmetry of the
disc, and periodic with period `k`, make a tube `D² × ℝ` that repeats after the product of the
symmetries of one period.  When the symmetries come from rotations by `n`th roots of unity and
the conjugation, so does the product.

## Main results

* `SkeinStructure.Guts.exists_tube_of_chain`.
* `SkeinStructure.Guts.exists_rotation_or_reflection`.
-/

open Set Metric Topology ComplexConjugate
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- A linear isometry of the plane moves the disc. -/
def discAct (A : ℂ ≃ₗᵢ[ℝ] ℂ) (z : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  ⟨A z, by rw [mem_closedBall_zero_iff, A.norm_map]; exact mem_closedBall_zero_iff.1 z.2⟩

/-- A composite moves the disc by composition. -/
theorem discAct_mul (A B : ℂ ≃ₗᵢ[ℝ] ℂ) (z : closedBall (0 : ℂ) 1) :
    discAct (A * B) z = discAct A (discAct B z) :=
  rfl

/-- The identity moves nothing. -/
theorem discAct_one (z : closedBall (0 : ℂ) 1) : discAct 1 z = z :=
  rfl

/-- A linear isometry moves the disc continuously. -/
theorem continuous_discAct (A : ℂ ≃ₗᵢ[ℝ] ℂ) : Continuous (discAct A) :=
  (A.continuous.comp continuous_subtype_val).subtype_mk _

/-- A linear isometry moves the disc injectively. -/
theorem discAct_injective (A : ℂ ≃ₗᵢ[ℝ] ℂ) : Function.Injective (discAct A) := fun _ _ h =>
  Subtype.ext (A.injective (congrArg Subtype.val h))

/-- **A periodic chain of cylinders is a tube.**  It repeats after the symmetry `G` of a period,
is injective on a period, and keeps every set that each cylinder keeps along its lines. -/
theorem exists_tube_of_chain {X : Type*} [TopologicalSpace X] {k : ℕ} (hk : 0 < k)
    (A : ℤ → ℂ ≃ₗᵢ[ℝ] ℂ) (hA : ∀ j, A (j + k) = A j) (F : ℤ → closedBall (0 : ℂ) 1 × I → X)
    (hF : ∀ j, Continuous (F j)) (hper : ∀ j, F (j + k) = F j)
    (hglue : ∀ j z, F j (z, 1) = F (j + 1) (discAct (A j) z, 0))
    (hsep : ∀ j j' : ℕ, j < k → j' < k → ∀ z z' (u u' : I), u < 1 → u' < 1 →
      F j (z, u) = F j' (z', u') → j = j' ∧ z = z' ∧ u = u') :
    ∃ (G : ℂ ≃ₗᵢ[ℝ] ℂ) (h : closedBall (0 : ℂ) 1 × ℝ → X),
      (∀ M : Submonoid (ℂ ≃ₗᵢ[ℝ] ℂ), (∀ j, A j ∈ M) → G ∈ M) ∧ Continuous h ∧
      (∀ z t, h (z, t + 1) = h (discAct G z, t)) ∧ InjOn h {p | p.2 ∈ Ico (0 : ℝ) 1} ∧
      range h = ⋃ j, range (F j) ∧
      ∀ S : Set X, (∀ j z u, F j (z, u) ∈ S ↔ F j (z, 0) ∈ S) →
        ∀ z t, (h (z, t) ∈ S ↔ h (z, 0) ∈ S) := by
  -- the symmetries up to each cylinder
  let P : ℤ → ℂ ≃ₗᵢ[ℝ] ℂ := fun n => Int.rec
    (fun a => Nat.rec 1 (fun i B => A i * B) a)
    (fun a => Nat.rec (A (-1))⁻¹ (fun i B => (A (-((i : ℤ) + 2)))⁻¹ * B) a) n
  have hP0 : P 0 = 1 := rfl
  have hP : ∀ n, P (n + 1) = A n * P n := by
    intro n
    cases n with
    | ofNat a => rfl
    | negSucc a =>
      cases a with
      | zero =>
        show (1 : ℂ ≃ₗᵢ[ℝ] ℂ) = A (-1) * (A (-1))⁻¹
        rw [mul_inv_cancel]
      | succ a =>
        rw [show (Int.negSucc (a + 1) : ℤ) + 1 = Int.negSucc a by omega]
        show P (Int.negSucc a) =
          A (Int.negSucc (a + 1)) * ((A (-((a : ℤ) + 2)))⁻¹ * P (Int.negSucc a))
        rw [show (Int.negSucc (a + 1) : ℤ) = -((a : ℤ) + 2) by omega, mul_inv_cancel_left]
  have hPk : ∀ n : ℤ, P (n + k) = P n * P k := fun n => by
    induction n using Int.induction_on with
    | zero => rw [zero_add, hP0, one_mul]
    | succ a ih => rw [add_right_comm, hP, hP, hA, ih, mul_assoc]
    | pred a ih =>
      have e1 := hP (-(a : ℤ) - 1 + k)
      have e2 := hP (-(a : ℤ) - 1)
      rw [show -(a : ℤ) - 1 + k + 1 = -(a : ℤ) + k by ring, ih, hA] at e1
      rw [sub_add_cancel] at e2
      rw [e2, mul_assoc] at e1
      exact (mul_left_cancel e1).symm
  let piece : ℤ → closedBall (0 : ℂ) 1 × ℝ → X := fun j p =>
    F j (discAct (P j) p.1, projIcc 0 1 zero_le_one ((k : ℝ) * p.2 - j))
  let h : closedBall (0 : ℂ) 1 × ℝ → X := fun p => piece ⌊(k : ℝ) * p.2⌋ p
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  -- on a closed window it is one piece
  have hwin : ∀ (j : ℤ) z t, (k : ℝ) * t ∈ Icc (j : ℝ) (j + 1) → h (z, t) = piece j (z, t) := by
    intro j z t ht
    rcases ht.2.eq_or_lt with e | e
    · simp only [h, piece]
      rw [show ⌊(k : ℝ) * t⌋ = j + 1 by rw [e]; exact_mod_cast Int.floor_intCast (j + 1), e]
      push_cast
      rw [sub_self, add_sub_cancel_left, projIcc_left, projIcc_right, hP, discAct_mul]
      exact (hglue j _).symm
    · simp only [h]
      rw [Int.floor_eq_iff.2 ⟨ht.1, e⟩]
  have hfloor : ∀ t : ℝ, (k : ℝ) * t ∈ Icc (⌊(k : ℝ) * t⌋ : ℝ) (⌊(k : ℝ) * t⌋ + 1) := fun t =>
    ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  refine ⟨P k, h, fun M hM => ?_, ?_, fun z t => ?_, ?_, ?_, fun S hS z t => ?_⟩
  · suffices key : ∀ a : ℕ, P a ∈ M from key k
    intro a
    induction a with
    | zero => exact one_mem M
    | succ a ih =>
      rw [Nat.cast_succ, hP]
      exact mul_mem (hM _) ih
  · have hc : Continuous fun p : closedBall (0 : ℂ) 1 × ℝ => (k : ℝ) * p.2 :=
      continuous_const.mul continuous_snd
    refine LocallyFinite.continuous
      (f := fun j : ℤ => {p : closedBall (0 : ℂ) 1 × ℝ | (k : ℝ) * p.2 ∈ Icc (j : ℝ) (j + 1)})
      ?_ ?_ (fun j => isClosed_Icc.preimage hc) fun j => ?_
    · intro p
      refine ⟨_, hc.continuousAt.preimage_mem_nhds (ball_mem_nhds _ one_pos),
        ((finite_Icc (⌊(k : ℝ) * p.2⌋ - 3) (⌊(k : ℝ) * p.2⌋ + 3))).subset ?_⟩
      rintro j ⟨q, hq, hq'⟩
      rw [mem_preimage, mem_ball, Real.dist_eq, abs_lt] at hq'
      have h1 := hfloor p.2
      obtain ⟨h2, h3⟩ := hq
      constructor
      · have : ((⌊(k : ℝ) * p.2⌋ - 3 : ℤ) : ℝ) ≤ j := by
          push_cast
          linarith [h1.1, h1.2]
        exact_mod_cast this
      · have : (j : ℝ) ≤ ((⌊(k : ℝ) * p.2⌋ + 3 : ℤ) : ℝ) := by
          push_cast
          linarith [h1.1, h1.2]
        exact_mod_cast this
    · exact eq_univ_of_forall fun p => mem_iUnion.2 ⟨_, hfloor p.2⟩
    · refine ContinuousOn.congr (f := piece j) ?_ fun p hp => hwin j p.1 p.2 hp
      exact ((hF j).comp (((continuous_discAct _).comp continuous_fst).prodMk
        (continuous_projIcc.comp (hc.sub continuous_const)))).continuousOn
  · simp only [h, piece]
    rw [mul_add, mul_one, Int.floor_add_natCast, hper, hPk, discAct_mul, Int.cast_add,
      Int.cast_natCast, add_sub_add_right_eq_sub]
  · rintro ⟨z, t⟩ ⟨ht0, ht1⟩ ⟨z', t'⟩ ⟨ht0', ht1'⟩ e
    have hlt : ∀ {t : ℝ}, 0 ≤ t → t < 1 → ∃ a : ℕ, a < k ∧ ⌊(k : ℝ) * t⌋ = a := fun {t} h0 h1 => by
      obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.2 (mul_nonneg hk'.le h0))
      refine ⟨a, ?_, ha⟩
      have h2 : (k : ℝ) * t < k := mul_lt_of_lt_one_right hk' h1
      have h3 := Int.floor_le ((k : ℝ) * t)
      rw [ha] at h3
      exact_mod_cast h3.trans_lt h2
    obtain ⟨a, hak, ha⟩ := hlt ht0 ht1
    obtain ⟨a', hak', ha'⟩ := hlt ht0' ht1'
    obtain ⟨l1, l2⟩ : (a : ℝ) ≤ k * t ∧ k * t < a + 1 := by
      have := Int.floor_eq_iff.1 ha
      exact_mod_cast this
    obtain ⟨l1', l2'⟩ : (a' : ℝ) ≤ k * t' ∧ k * t' < a' + 1 := by
      have := Int.floor_eq_iff.1 ha'
      exact_mod_cast this
    simp only [h, piece, ha, ha'] at e
    rw [projIcc_of_mem _ ⟨by push_cast; linarith, by push_cast; linarith⟩,
      projIcc_of_mem _ ⟨by push_cast; linarith, by push_cast; linarith⟩] at e
    obtain ⟨rfl, hz, hu⟩ := hsep a a' hak hak' _ _ _ _
      (Subtype.coe_lt_coe.1 (by push_cast; linarith))
      (Subtype.coe_lt_coe.1 (by push_cast; linarith)) e
    have hu' := congrArg Subtype.val hu
    simp only [sub_left_inj] at hu'
    exact Prod.ext (discAct_injective _ hz) (mul_left_cancel₀ hk'.ne' hu')
  · refine Subset.antisymm ?_ (iUnion_subset fun j => ?_)
    · rintro _ ⟨p, rfl⟩
      exact mem_iUnion.2 ⟨_, mem_range_self _⟩
    · rintro _ ⟨⟨z, u⟩, rfl⟩
      refine ⟨(discAct (P j)⁻¹ z, ((j : ℝ) + u) / k), ?_⟩
      rw [hwin j _ _ (by rw [mul_div_cancel₀ _ hk'.ne']; constructor <;> linarith [u.2.1, u.2.2])]
      simp only [piece]
      rw [← discAct_mul, mul_inv_cancel, discAct_one, mul_div_cancel₀ _ hk'.ne',
        add_sub_cancel_left, projIcc_val]
  · have hj : ∀ (j : ℤ) t, (k : ℝ) * t ∈ Icc (j : ℝ) (j + 1) →
        (h (z, t) ∈ S ↔ F j (discAct (P j) z, 0) ∈ S) := fun j t ht => by
      rw [hwin j z t ht]
      exact hS _ _ _
    have hstep : ∀ j : ℤ, F (j + 1) (discAct (P (j + 1)) z, 0) ∈ S ↔
        F j (discAct (P j) z, 0) ∈ S := fun j => by
      rw [hP, discAct_mul, ← hglue]
      exact hS _ _ _
    have hall : ∀ j : ℤ, F j (discAct (P j) z, 0) ∈ S ↔ F 0 (discAct (P 0) z, 0) ∈ S := fun j => by
      induction j using Int.induction_on with
      | zero => exact Iff.rfl
      | succ a ih => exact (hstep _).trans ih
      | pred a ih =>
        have := hstep (-(a : ℤ) - 1)
        rw [sub_add_cancel] at this
        exact this.symm.trans ih
    exact ((hj _ t (hfloor t)).trans (hall _)).trans (hj 0 0 (by simp)).symm

/-- The symmetries of the disc made of rotations by `n`th roots of unity and the conjugation
are rotations by such roots or their composites with the conjugation. -/
theorem exists_rotation_or_reflection {n : ℕ} {ω : ℂ} (hn : 0 < n) (hω : ω ^ n = 1) :
    ∃ M : Submonoid (ℂ ≃ₗᵢ[ℝ] ℂ), ∀ A, A ∈ M ↔
      ∃ (r : ℕ) (b : Bool), ∀ z, A z = ω ^ r * (bif b then conj z else z) := by
  have hnorm : ‖ω‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg ω) hn.ne').1 ?_
    rw [← norm_pow, hω, norm_one]
  have hconj : conj ω = ω ^ (n - 1) := by
    have h1 : ω * conj ω = 1 := by rw [Complex.mul_conj', hnorm]; norm_num
    have h2 : ω * ω ^ (n - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel hn, hω]
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1) (h1.trans h2.symm)
  refine ⟨{
    carrier := {A | ∃ (r : ℕ) (b : Bool), ∀ z, A z = ω ^ r * (bif b then conj z else z)}
    one_mem' := ⟨0, false, fun z => by simp⟩
    mul_mem' := ?_ }, fun A => Iff.rfl⟩
  rintro A B ⟨r, b, hA⟩ ⟨r', b', hB⟩
  refine ⟨r + (bif b then (n - 1) * r' else r'), xor b b', fun z => ?_⟩
  show A (B z) = _
  rw [hA, hB]
  cases b <;> cases b' <;> simp [map_mul, map_pow, hconj, pow_add, pow_mul, mul_assoc]

/-- A tube that is injective on one period is injective on every window of that length. -/
theorem injOn_window_of_periodic {X : Type*} {h : closedBall (0 : ℂ) 1 × ℝ → X} {G : ℂ ≃ₗᵢ[ℝ] ℂ}
    (hper : ∀ z t, h (z, t + 1) = h (discAct G z, t))
    (hinj : InjOn h {p | p.2 ∈ Ico (0 : ℝ) 1}) (a : ℝ) :
    InjOn h {p | p.2 ∈ Ico a (a + 1)} := by
  have hturn : ∀ (n : ℤ) z t, h (z, t + n) = h (discAct (G ^ n) z, t) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp [discAct_one]
    | succ i ih =>
      intro z t
      rw [Int.cast_add, Int.cast_one, ← add_assoc, hper, ih, ← discAct_mul, zpow_add_one]
    | pred i ih =>
      intro z t
      have h1 := hper (discAct G⁻¹ z) (t + ((-(i : ℤ) - 1 : ℤ) : ℝ))
      rw [← discAct_mul, mul_inv_cancel, discAct_one] at h1
      rw [← h1, show t + ((-(i : ℤ) - 1 : ℤ) : ℝ) + 1 = t + ((-(i : ℤ) : ℤ) : ℝ) by push_cast; ring,
        ih, ← discAct_mul, zpow_sub_one]
  rintro ⟨z, t⟩ ⟨h1, h2⟩ ⟨z', t'⟩ ⟨h1', h2'⟩ e
  have hf : ∀ z t, h (z, t) = h (discAct (G ^ ⌊t⌋) z, Int.fract t) := fun z t => by
    rw [← hturn, Int.fract_add_floor]
  rw [hf, hf z'] at e
  obtain ⟨hz, ht⟩ := Prod.mk.inj (hinj (x₁ := (_, _)) ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    (x₂ := (_, _)) ⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩ e)
  have hfl : ⌊t⌋ = ⌊t'⌋ := by
    by_contra hne
    rcases Int.lt_or_lt_of_ne hne with hlt | hlt <;>
      · have h3 : (⌊t⌋ : ℝ) + Int.fract t = t := Int.floor_add_fract t
        have h4 : (⌊t'⌋ : ℝ) + Int.fract t' = t' := Int.floor_add_fract t'
        have h5 := Int.cast_le (R := ℝ).2 hlt
        push_cast at h5
        simp only at h1 h2 h1' h2'
        linarith
  rw [← hfl] at hz ht
  exact Prod.ext (discAct_injective _ hz) (sub_left_injective ht)

end SkeinStructure.Guts

end
