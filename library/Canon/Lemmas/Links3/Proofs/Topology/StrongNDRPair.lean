/-
Well-pointed spaces and strong NDR-pairs.
-/
import Canon.Lemmas.Links3.Proofs.Topology.WellPointed
import Canon.Topology.Homotopy.NDRPair
import Mathlib.Topology.Separation.PerfectlyNormal

/-!
# Well-pointed spaces and strong NDR-pairs

The neighbourhood of the base point of a well-pointed space is contracted by a deformation of the
space that keeps it in itself. May's strong NDR-pairs have the same deformation, and also a function
that vanishes at the base point only and is `1` outside the neighbourhood. Such a function exists
exactly when the base point and the complement of the neighbourhood are zero sets of continuous
functions. In a perfectly normal space, such as a metric space, they always are. In a cube with
uncountably many coordinates the origin is not a zero set.

## Main results

* `Published3.Links.WellPointed.exists_isStrong_iff`
* `Published3.Links.WellPointed.isWellPointed_iff_exists_isStrong`
* `Published3.Links.WellPointed.exists_isWellPointed_not_nonempty_ndrPair`
-/

open Canon.ModTwoCochain Set unitInterval

namespace Published3.Links.WellPointed

variable {X : Type} [TopologicalSpace X] {x₀ : X}

/-- **Strong NDR-pairs of a point** are the deformations of a well-pointed space for which the base
point and the complement of its neighbourhood are zero sets of continuous functions. -/
theorem exists_isStrong_iff :
    (∃ R : ContinuousMap.NDRPair ({x₀} : Set X), R.IsStrong) ↔
      ∃ (f g : C(X, ℝ)) (h : C(I × X, X)), (∀ x, f x = 0 ↔ x = x₀) ∧ g x₀ ≠ 0 ∧
        (∀ x, h (0, x) = x) ∧ (∀ t, h (t, x₀) = x₀) ∧ (∀ t x, g x ≠ 0 → g (h (t, x)) ≠ 0) ∧
          ∀ x, g x ≠ 0 → h (1, x) = x₀ := by
  constructor
  · rintro ⟨R, hR⟩
    have h0 (x : X) : R.u x = 0 ↔ x = x₀ := Set.ext_iff.1 R.preimage_u_zero x
    have h1 (x : X) : (1 - R.u x : ℝ) ≠ 0 ↔ R.u x < 1 := by
      rw [sub_ne_zero, ne_comm, ← (R.u x).2.2.lt_iff_ne, ← Subtype.coe_lt_coe, Set.Icc.coe_one]
    refine ⟨⟨fun x => R.u x, by fun_prop⟩, ⟨fun x => 1 - R.u x, by fun_prop⟩, R.h,
      fun x => Set.Icc.coe_eq_zero.trans (h0 x), (h1 x₀).2 (((h0 x₀).2 rfl).trans_lt zero_lt_one),
      R.h_zero, fun t => R.h_of_mem t x₀ rfl, fun t x hx => (h1 _).2 (hR t x ((h1 x).1 hx)),
      fun x hx => R.h_one_mem x ((h1 x).1 hx)⟩
  · rintro ⟨f, g, h, hf, hg, h0, hx₀, hhV, h1⟩
    have hfg (x : X) : 0 < |f x| + |g x| := by
      obtain rfl | hx := eq_or_ne x x₀
      · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.2 hg)
      · exact add_pos_of_pos_of_nonneg (abs_pos.2 ((hf x).not.2 hx)) (abs_nonneg _)
    let u : C(X, I) := ⟨fun x => ⟨|f x| / (|f x| + |g x|), div_nonneg (abs_nonneg _) (hfg x).le,
      div_le_one_of_le₀ (le_add_of_nonneg_right (abs_nonneg _)) (hfg x).le⟩,
      (f.continuous.abs.div₀ (f.continuous.abs.add g.continuous.abs)
        fun x => (hfg x).ne').subtype_mk _⟩
    have hu (x : X) : u x < 1 ↔ g x ≠ 0 := by
      rw [← Subtype.coe_lt_coe]
      exact (div_lt_one (hfg x)).trans (lt_add_iff_pos_right _ |>.trans abs_pos)
    refine ⟨⟨u, h, Set.ext fun x => ?_, h0, ?_, fun x hx => h1 x ((hu x).1 hx)⟩,
      fun t x hx => (hu _).2 (hhV t x ((hu x).1 hx))⟩
    · rw [mem_preimage, mem_singleton_iff, mem_singleton_iff, ← hf, ← Subtype.coe_inj]
      exact (div_eq_zero_iff.trans (or_iff_left (hfg x).ne')).trans abs_eq_zero
    · rintro t x rfl
      exact hx₀ t

/-- A space is well-pointed if its base point forms a strong NDR-pair with it. -/
theorem isWellPointed_of_isStrong {R : ContinuousMap.NDRPair {x₀}} (hR : R.IsStrong) :
    IsWellPointed X x₀ := by
  obtain ⟨f, g, h, hf, hg, h0, hx₀, hhV, h1⟩ := exists_isStrong_iff.1 ⟨R, hR⟩
  have hc : IsClosed ({x₀} : Set X) := by
    convert isClosed_singleton (x := (0 : ℝ)).preimage f.continuous
    exact Set.ext fun x => (hf x).symm
  exact isWellPointed_iff.2 ⟨hc, {x | g x ≠ 0}, h, isOpen_ne_fun g.continuous continuous_const, hg,
    h0, hx₀, hhV, h1⟩

/-- **Well-pointed perfectly normal spaces** are those whose base point forms a strong NDR-pair with
the space. -/
theorem isWellPointed_iff_exists_isStrong [PerfectlyNormalSpace X] :
    IsWellPointed X x₀ ↔ ∃ R : ContinuousMap.NDRPair ({x₀} : Set X), R.IsStrong := by
  refine ⟨fun h => exists_isStrong_iff.2 ?_, fun ⟨_, hR⟩ => isWellPointed_of_isStrong hR⟩
  obtain ⟨hc, V, h, hV, hx, h0, hx₀, hhV, h1⟩ := isWellPointed_iff.1 h
  have hX := perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.1 ‹PerfectlyNormalSpace X›
  obtain ⟨f, hf, -⟩ := hX _ hc
  obtain ⟨g, hg, -⟩ := hX _ hV.isClosed_compl
  have hg0 (x : X) : g x ≠ 0 ↔ x ∈ V := not_iff_comm.1 (Set.ext_iff.1 hg x)
  exact ⟨f, g, h, fun x => (Set.ext_iff.1 hf x).symm, (hg0 _).2 hx, h0, hx₀,
    fun t x hxV => (hg0 _).2 (hhV t x ((hg0 x).1 hxV)), fun x hxV => h1 x ((hg0 x).1 hxV)⟩

/-- **Not every well-pointed space gives an NDR-pair.**  The cube with uncountably many coordinates
is contracted to its origin, which is not the zero set of a continuous function. -/
theorem exists_isWellPointed_not_nonempty_ndrPair : ∃ (X : Type) (_ : TopologicalSpace X) (x₀ : X),
    IsWellPointed X x₀ ∧ ¬ Nonempty (ContinuousMap.NDRPair ({x₀} : Set X)) := by
  let h : C(I × (ℝ → I), ℝ → I) := ⟨fun p i => σ p.1 * p.2 i, by fun_prop⟩
  refine ⟨ℝ → I, inferInstance, 0, isWellPointed_iff.2 ⟨isClosed_singleton (X := ℝ → I), univ, h,
    isOpen_univ, mem_univ _, fun x => ?_, fun t => ?_, fun _ _ _ => mem_univ _, fun x _ => ?_⟩,
    fun ⟨R⟩ => ?_⟩
  · exact funext fun i => (congrArg (· * x i) symm_zero).trans (one_mul _)
  · exact funext fun i => mul_zero _
  · exact funext fun i => (congrArg (· * x i) symm_one).trans (zero_mul _)
  · have h0 (x : ℝ → I) : R.u x = 0 ↔ x = 0 := Set.ext_iff.1 R.preimage_u_zero x
    have hu (n : ℕ) : IsOpen {x : ℝ → I | (R.u x : ℝ) < 1 / (n + 1)} :=
      isOpen_lt (by fun_prop) continuous_const
    have h (n : ℕ) : ∃ J : Finset ℝ, ∀ x : ℝ → I, (∀ i ∈ J, x i = 0) →
        (R.u x : ℝ) < 1 / (n + 1) := by
      obtain ⟨J, U, hJ, hJU⟩ := isOpen_pi_iff.1 (hu n) 0 (by
        rw [mem_ofPred, (h0 0).2 rfl]
        exact Nat.one_div_pos_of_nat)
      exact ⟨J, fun x hx => hJU fun i hi => hx i hi ▸ (hJ i hi).2⟩
    choose J hJ using h
    obtain ⟨i, hi⟩ := nonempty_compl.2 fun e => not_countable_univ (α := ℝ)
      (e ▸ countable_iUnion fun n => (J n).countable_toSet)
    have hy (n : ℕ) : (R.u (Pi.single i 1) : ℝ) < 1 / (n + 1) := hJ n _ fun j hj =>
      Pi.single_eq_of_ne (fun e : j = i => hi (mem_iUnion.2 ⟨n, mem_of_eq_of_mem e.symm hj⟩)) _
    have hu1 : R.u (Pi.single i 1) ≠ 0 := fun e =>
      one_ne_zero (α := I) (Pi.single_eq_zero_iff.1 ((h0 _).1 e))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) (unitInterval.pos_iff_ne_zero.2 hu1)
    exact (hy n).not_gt hn

end Published3.Links.WellPointed
