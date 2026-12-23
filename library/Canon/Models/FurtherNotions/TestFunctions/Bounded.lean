/-
Bounded sets of test functions on the line, and the linear forms bounded on them.
-/
import Canon.Models.FieldTheory.CompactFunctions
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Bounded sets of test functions

A set of test functions on an open subset of the line is bounded when its members have support in
one compact set and each derivative has a common bound. By the uniform boundedness principle it is
enough that each distribution, that is each linear form bounded on bounded sets, is bounded on it.
-/

open TopologicalSpace Set PrefactorizationAlgebra.CompactFunctions
open scoped ContDiff

noncomputable section

namespace FurtherNotions.TestFunctions

/-- **Uniform boundedness.** Let `𝔅` be a set of subsets of the subspace `S` and `B ⊆ S` such that
each linear form bounded on the members of `𝔅` is bounded on `B`. Then a family of linear forms
that is uniformly bounded on each member of `𝔅` is uniformly bounded on `B`. -/
theorem exists_forall_abs_le {E Y : Type*} [AddCommGroup E] [Module ℝ E] (S : Submodule ℝ E)
    (𝔅 : Set (Set E)) (h𝔅 : ∀ A ∈ 𝔅, A ⊆ S) (u : Y → E →ₗ[ℝ] ℝ)
    (hS : ∀ v ∈ S, ∃ C, ∀ y, |u y v| ≤ C) (hu : ∀ A ∈ 𝔅, ∃ C, ∀ a ∈ A, ∀ y, |u y a| ≤ C)
    {B : Set E} (hBS : B ⊆ S)
    (hB : ∀ φ : E →ₗ[ℝ] ℝ, (∀ A ∈ 𝔅, ∃ C, ∀ a ∈ A, |φ a| ≤ C) → ∃ C, ∀ b ∈ B, |φ b| ≤ C) :
    ∃ C, ∀ b ∈ B, ∀ y, |u y b| ≤ C := by
  let _ : TopologicalSpace Y := ⊥
  have _ : DiscreteTopology Y := ⟨rfl⟩
  choose C hC using hS
  let J : S →ₗ[ℝ] BoundedContinuousFunction Y ℝ :=
    { toFun := fun v => .ofNormedAddCommGroupDiscrete (fun y => u y v) (C v v.2) (hC v v.2)
      map_add' := fun v w => by ext y; simp
      map_smul' := fun c v => by ext y; simp }
  have hJ : ∀ ψ : StrongDual ℝ (BoundedContinuousFunction Y ℝ), ∃ C, ∀ b : B,
      ‖NormedSpace.inclusionInDoubleDual ℝ _ (J ⟨b, hBS b.2⟩) ψ‖ ≤ C := fun ψ => by
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (ψ.toLinearMap.comp J)
    have hφ' : ∀ v : S, φ v = ψ (J v) := fun v => LinearMap.congr_fun hφ v
    obtain ⟨C', hC'⟩ := hB φ fun A hA => by
      obtain ⟨c, hc⟩ := hu A hA
      refine ⟨‖ψ‖ * |c|, fun a ha => ?_⟩
      rw [hφ' ⟨a, h𝔅 A hA ha⟩]
      refine (ψ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg ψ))
      exact (BoundedContinuousFunction.norm_le (abs_nonneg c)).2 fun y =>
        (hc a ha y).trans (le_abs_self c)
    refine ⟨C', fun b => ?_⟩
    rw [NormedSpace.dual_def, ← hφ' ⟨b, hBS b.2⟩]
    exact hC' b b.2
  obtain ⟨C', hC'⟩ := banach_steinhaus hJ
  refine ⟨C', fun b hb y => ?_⟩
  have h := (NormedSpace.inclusionInDoubleDualLi ℝ).norm_map (J ⟨b, hBS hb⟩)
  exact ((J ⟨b, hBS hb⟩).norm_coe_le_norm y).trans (h.symm.le.trans (hC' ⟨b, hb⟩))

/-- The test functions on an open subset of the line. -/
def testFunctions (U : Opens Line) : Submodule ℝ smooth where
  carrier := {f | IsSupportedIn U f}
  add_mem' := IsSupportedIn.add
  zero_mem' := IsSupportedIn.zero U
  smul_mem' := fun c _ => IsSupportedIn.smul c

/-- A bounded set of test functions on `U`: the supports lie in one compact subset of `U` and each
derivative has a common bound. -/
def IsBounded (U : Opens Line) (B : Set smooth) : Prop :=
  (∃ K : Set Line, IsCompact K ∧ K ⊆ U ∧ ∀ f ∈ B, tsupport (f : Line → ℝ) ⊆ K) ∧
    ∀ m : ℕ, ∃ C : ℝ, ∀ f ∈ B, ∀ y, |((slope ^ m) f : Line → ℝ) y| ≤ C

/-- The distributions on `U`, each extended to all smooth functions: the linear forms that are
bounded on bounded sets of test functions. -/
def distributions (U : Opens Line) : Set (smooth →ₗ[ℝ] ℝ) :=
  {L | ∀ B, IsBounded U B → ∃ C, ∀ f ∈ B, |L f| ≤ C}

variable {U : Opens Line}

theorem IsBounded.subset {B : Set smooth} (hB : IsBounded U B) : B ⊆ testFunctions U := by
  obtain ⟨K, hK, hKU, hs⟩ := hB.1
  exact fun f hf => ⟨hK.of_isClosed_subset (isClosed_tsupport _) (hs f hf), (hs f hf).trans hKU⟩

theorem tsupport_slope_subset (f : smooth) :
    tsupport (slope f : Line → ℝ) ⊆ tsupport (f : Line → ℝ) := by
  refine closure_minimal (fun y hy => by_contra fun h => hy ?_) (isClosed_tsupport _)
  change fderiv ℝ (f : Line → ℝ) y direction = 0
  rw [fderiv_of_notMem_tsupport ℝ h]
  rfl

theorem isSupportedIn_slope_pow {f : smooth} (hf : IsSupportedIn U f) :
    ∀ m : ℕ, IsSupportedIn U ((slope ^ m) f)
  | 0 => hf
  | m + 1 => by
    rw [pow_succ', Module.End.mul_apply]
    exact (isSupportedIn_slope_pow hf m).slope

/-- The values of a test function and of each of its derivatives are bounded. -/
theorem exists_forall_abs_slope_pow_le {f : smooth} (hf : IsSupportedIn U f) (m : ℕ) :
    ∃ C, ∀ y, |((slope ^ m) f : Line → ℝ) y| ≤ C :=
  (contDiff_coe ((slope ^ m) f)).continuous.bounded_above_of_compact_support
    (isSupportedIn_slope_pow hf m).1

/-- The value at a point, as a linear form. -/
def eval (y : Line) : smooth →ₗ[ℝ] ℝ := (LinearMap.proj y).comp smooth.subtype

theorem eval_mem_distributions (y : Line) : eval y ∈ distributions U := fun _ hB =>
  (hB.2 0).imp fun _ hC f hf => hC f hf y

/-- A distribution restricts to smaller open subsets. -/
theorem distributions_anti {V : Opens Line} (h : U ≤ V) : distributions V ⊆ distributions U :=
  fun _ hL B hB => hL B ⟨hB.1.imp fun _ hK => ⟨hK.1, hK.2.1.trans h, hK.2.2⟩, hB.2⟩

/-- A distribution has a derivative. -/
theorem comp_slope_mem_distributions {L : smooth →ₗ[ℝ] ℝ} (hL : L ∈ distributions U) :
    L.comp slope ∈ distributions U := fun B hB => by
  obtain ⟨⟨K, hK, hKU, hs⟩, hd⟩ := hB
  have hb : IsBounded U (slope '' B) := by
    refine ⟨⟨K, hK, hKU, ?_⟩, fun m => (hd (m + 1)).imp fun C hC => ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact (tsupport_slope_subset f).trans (hs f hf)
    · rintro _ ⟨f, hf, rfl⟩ y
      rw [← Module.End.mul_apply, ← pow_succ]
      exact hC f hf y
  exact (hL _ hb).imp fun C hC f hf => hC _ ⟨f, hf, rfl⟩

/-- **A set of test functions is bounded as soon as each distribution is bounded on it.** -/
theorem isBounded_of_distributions {B : Set smooth} (hBU : B ⊆ testFunctions U)
    (hB : ∀ L ∈ distributions U, ∃ C, ∀ f ∈ B, |L f| ≤ C) : IsBounded U B := by
  refine ⟨?_, fun m => ?_⟩
  · have _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
    let K := CompactExhaustion.choice U
    by_contra! hK
    -- functions with a value outside the compact sets of an exhaustion
    have hx : ∀ n, ∃ f ∈ B, ∃ x ∉ (↑) '' K n, (f : Line → ℝ) x ≠ 0 := fun n => by
      have hc : IsCompact ((↑) '' K n : Set Line) := (K.isCompact n).image continuous_subtype_val
      obtain ⟨f, hf, h⟩ := hK _ hc (by rintro _ ⟨x, -, rfl⟩; exact x.2)
      by_contra! h'
      exact h (closure_minimal (fun x hx => by_contra fun hxK => hx (h' f hf x hxK)) hc.isClosed)
    choose f hf x hx hfx using hx
    have hN : ∀ A : Set Line, IsCompact A → A ⊆ U → ∃ N, ∀ n, N ≤ n → x n ∉ A := fun A hA hAU => by
      obtain ⟨N, hN⟩ := K.exists_superset_of_isCompact
        ((Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by simpa using hAU)).2 hA)
      exact ⟨N, fun n hn hxA => hx n ⟨⟨x n, hAU hxA⟩, K.subset hn (hN hxA), rfl⟩⟩
    let w (n : ℕ) : ℝ := n / (f n : Line → ℝ) (x n)
    let u (n : ℕ) : smooth →ₗ[ℝ] ℝ := w n • eval (x n)
    have h1 : ∀ v ∈ testFunctions U, ∃ C, ∀ n, |u n v| ≤ C := fun v hv => by
      obtain ⟨N, hN⟩ := hN _ hv.1 hv.2
      refine ⟨∑ n ∈ Finset.range N, |u n v|, fun n => ?_⟩
      rcases lt_or_ge n N with hn | hn
      · exact Finset.single_le_sum (f := fun n => |u n v|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.2 hn)
      · have h0 : u n v = 0 := by
          simp [u, eval, image_eq_zero_of_notMem_tsupport (hN n hn)]
        rw [h0, abs_zero]
        exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : ∀ A ∈ {A | IsBounded U A}, ∃ C, ∀ a ∈ A, ∀ n, |u n a| ≤ C := fun A hA => by
      obtain ⟨⟨K', hK', hKU, hs⟩, hd⟩ := hA
      obtain ⟨N, hN⟩ := hN K' hK' hKU
      obtain ⟨C, hC⟩ := hd 0
      refine ⟨∑ n ∈ Finset.range N, |w n| * |C|, fun a ha n => ?_⟩
      rcases lt_or_ge n N with hn | hn
      · refine le_trans ?_ (Finset.single_le_sum (f := fun n => |w n| * |C|)
          (fun _ _ => by positivity) (Finset.mem_range.2 hn))
        simp only [u, eval, LinearMap.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left ((hC a ha (x n)).trans (le_abs_self C)) (abs_nonneg _)
      · have h0 : u n a = 0 := by
          simp [u, eval, image_eq_zero_of_notMem_tsupport fun h => hN n hn (hs a ha h)]
        rw [h0, abs_zero]
        exact Finset.sum_nonneg fun _ _ => by positivity
    obtain ⟨C, hC⟩ := exists_forall_abs_le _ _ (fun A hA => hA.subset) u h1 h2 hBU hB
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have := hC (f n) (hf n) n
    simp only [u, w, eval, LinearMap.smul_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.proj_apply, smul_eq_mul, div_mul_cancel₀ _ (hfx n), Nat.abs_cast] at this
    linarith
  · exact exists_forall_abs_le (testFunctions U) {A | IsBounded U A} (fun A hA => hA.subset)
      (fun y => (eval y).comp (slope ^ m)) (fun v hv => exists_forall_abs_slope_pow_le hv m)
      (fun A hA => hA.2 m) hBU hB

end FurtherNotions.TestFunctions
