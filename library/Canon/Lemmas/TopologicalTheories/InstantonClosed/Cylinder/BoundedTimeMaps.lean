/-
Maps of the time and the position with derivatives bounded while the position is bounded.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.BoundedSmooth
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Maps of the time and a bounded position

Maps of the time and the position whose derivatives are bounded while the position is bounded,
whatever the time, contain the bounded smooth paths and the position and are closed under bounded
bilinear maps, sums and composition in the position.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_bound_time`: paths.
* `FarTopology.InstantonClosed.Cylinder.exists_bound_position`: the position.
* `FarTopology.InstantonClosed.Cylinder.exists_bound_timeMap_bilinear`: bilinear maps.
* `FarTopology.InstantonClosed.Cylinder.exists_bound_timeMap_add`: sums.
* `FarTopology.InstantonClosed.Cylinder.exists_bound_timeMap_comp`: composition.
-/

open Set
open scoped ContDiff

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {X Y Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- A bounded smooth path, as a map of the time and the position. -/
theorem exists_bound_time {L : ℝ → Y} (hL : ∀ j, IsBddSmooth j L) (l : ℕ) (r : ℝ) :
    ∃ C, ∀ z : ℝ × X, ‖z.2‖ ≤ r → ‖iteratedFDeriv ℝ l (fun z : ℝ × X => L z.1) z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (forall_isBddSmooth_iteratedDeriv hL l 0).exists_bound
  refine ⟨C, fun z _ => ?_⟩
  rw [show (fun z : ℝ × X => L z.1) = L ∘ ContinuousLinearMap.fst ℝ ℝ X from rfl,
    (ContinuousLinearMap.fst ℝ ℝ X).iteratedFDeriv_comp_right
      (contDiff_of_forall_isBddSmooth hL) z (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
    fun _ _ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      simpa using norm_fst_le x)).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hC z.1

/-- The derivatives of a linear map after the first vanish, and the first is bounded. -/
theorem norm_iteratedFDeriv_succ_clm_le (L : X →L[ℝ] Y) (l : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ (l + 1) L x‖ ≤ ‖L‖ := by
  rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ L = fun _ => L from funext fun _ => L.fderiv]
  rcases l with _ | l
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne l.succ_ne_zero, Pi.zero_apply, norm_zero]
    exact norm_nonneg L

/-- The position. -/
theorem exists_bound_position (l : ℕ) (r : ℝ) :
    ∃ C, ∀ z : ℝ × X, ‖z.2‖ ≤ r → ‖iteratedFDeriv ℝ l (fun z : ℝ × X => z.2) z‖ ≤ C := by
  refine ⟨max r ‖ContinuousLinearMap.snd ℝ ℝ X‖, fun z hz => ?_⟩
  rcases l with _ | l
  · exact norm_iteratedFDeriv_zero.trans_le (hz.trans (le_max_left _ _))
  · exact (norm_iteratedFDeriv_succ_clm_le (ContinuousLinearMap.snd ℝ ℝ X) l z).trans
      (le_max_right _ _)

/-- Bounded bilinear maps. -/
theorem exists_bound_timeMap_bilinear (B : Y →L[ℝ] Z →L[ℝ] W) {f : ℝ × X → Y} {g : ℝ × X → Z}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfb : ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × X, ‖z.2‖ ≤ r → ‖iteratedFDeriv ℝ l f z‖ ≤ C)
    (hgb : ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × X, ‖z.2‖ ≤ r → ‖iteratedFDeriv ℝ l g z‖ ≤ C)
    (l : ℕ) (r : ℝ) :
    ∃ C, ∀ z : ℝ × X, ‖z.2‖ ≤ r → ‖iteratedFDeriv ℝ l (fun z => B (f z) (g z)) z‖ ≤ C := by
  choose A hA using fun i => hfb i r
  choose D hD using fun i => hgb i r
  refine ⟨‖B‖ * ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * |A i| * |D (l - i)|, fun z hz => ?_⟩
  refine (B.norm_iteratedFDeriv_le_of_bilinear hf hg z (by exact_mod_cast le_top)).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (norm_nonneg B))
  exact mul_le_mul (mul_le_mul_of_nonneg_left ((hA i z hz).trans (le_abs_self _))
    (Nat.cast_nonneg _)) ((hD _ z hz).trans (le_abs_self _)) (norm_nonneg _) (by positivity)

/-- Sums. -/
theorem exists_bound_timeMap_add {f g : ℝ × X → Y} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfb : ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × X, ‖z.2‖ ≤ r → ‖iteratedFDeriv ℝ l f z‖ ≤ C)
    (hgb : ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × X, ‖z.2‖ ≤ r → ‖iteratedFDeriv ℝ l g z‖ ≤ C)
    (l : ℕ) (r : ℝ) :
    ∃ C, ∀ z : ℝ × X, ‖z.2‖ ≤ r → ‖iteratedFDeriv ℝ l (fun z => f z + g z) z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hfb l r
  obtain ⟨D, hD⟩ := hgb l r
  refine ⟨C + D, fun z hz => ?_⟩
  rw [fun_iteratedFDeriv_add_apply (hf.contDiffAt.of_le (by exact_mod_cast le_top))
    (hg.contDiffAt.of_le (by exact_mod_cast le_top))]
  exact (norm_add_le _ _).trans (add_le_add (hC z hz) (hD z hz))

/-- The derivatives of a map kept beside the time. -/
theorem norm_iteratedFDeriv_succ_graph_le {f : ℝ × X → Y} (hf : ContDiff ℝ ∞ f) (i : ℕ)
    (z : ℝ × X) :
    ‖iteratedFDeriv ℝ (i + 1) (fun z => (z.1, f z)) z‖ ≤
      ‖(ContinuousLinearMap.inl ℝ ℝ Y).comp (ContinuousLinearMap.fst ℝ ℝ X)‖ +
        ‖ContinuousLinearMap.inr ℝ ℝ Y‖ * ‖iteratedFDeriv ℝ (i + 1) f z‖ := by
  set Lt := (ContinuousLinearMap.inl ℝ ℝ Y).comp (ContinuousLinearMap.fst ℝ ℝ X)
  set Li := ContinuousLinearMap.inr ℝ ℝ Y
  have hle : ((i + 1 : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have h : (fun z : ℝ × X => (z.1, f z)) = ⇑Lt + Li ∘ f := funext fun z => by simp [Lt, Li]
  rw [h, iteratedFDeriv_add_apply (Lt.contDiff.contDiffAt)
    ((Li.contDiff.comp hf).contDiffAt.of_le hle)]
  exact (norm_add_le _ _).trans (add_le_add (norm_iteratedFDeriv_succ_clm_le Lt i z)
    (Li.norm_iteratedFDeriv_comp_left hf.contDiffAt hle))

/-- Composition in the position. -/
theorem exists_bound_timeMap_comp {Ψ : ℝ × Y → Z} {f : ℝ × X → Y} (hΨ : ContDiff ℝ ∞ Ψ)
    (hf : ContDiff ℝ ∞ f)
    (hΨb : ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × Y, ‖z.2‖ ≤ r → ‖iteratedFDeriv ℝ l Ψ z‖ ≤ C)
    (hfb : ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × X, ‖z.2‖ ≤ r → ‖iteratedFDeriv ℝ l f z‖ ≤ C)
    (l : ℕ) (r : ℝ) :
    ∃ C, ∀ z : ℝ × X, ‖z.2‖ ≤ r → ‖iteratedFDeriv ℝ l (fun z => Ψ (z.1, f z)) z‖ ≤ C := by
  choose A hA using fun i => hfb i r
  choose B hB using fun i => hΨb i (A 0)
  set C := ∑ i ∈ Finset.range (l + 1), |B i|
  set a := ‖(ContinuousLinearMap.inl ℝ ℝ Y).comp (ContinuousLinearMap.fst ℝ ℝ X)‖
  set b := ‖ContinuousLinearMap.inr ℝ ℝ Y‖
  set D := 1 + ∑ i ∈ Finset.range (l + 1), (a + b * |A i|)
  refine ⟨l.factorial * C * D ^ l, fun z hz => ?_⟩
  have hF : ContDiff ℝ ∞ fun z : ℝ × X => (z.1, f z) := contDiff_fst.prodMk hf
  rw [show (fun z : ℝ × X => Ψ (z.1, f z)) = Ψ ∘ fun z => (z.1, f z) from rfl]
  refine norm_iteratedFDeriv_comp_le hΨ hF (WithTop.coe_le_coe.2 le_top) z (fun i hi => ?_)
    fun i hi1 hil => ?_
  · refine (hB i (z.1, f z) (by
      simpa [norm_iteratedFDeriv_zero] using hA 0 z hz)).trans
      ((le_abs_self _).trans ?_)
    exact Finset.single_le_sum (fun i _ => abs_nonneg (B i)) (Finset.mem_range.2 (by lia))
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : i ≠ 0)
    have hD : (1 : ℝ) ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by positivity)
    refine ((norm_iteratedFDeriv_succ_graph_le hf i z).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ((hA _ z hz).trans (le_abs_self _)) (norm_nonneg _)))).trans
      (le_trans ?_ (le_self_pow₀ hD i.succ_ne_zero))
    exact le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (f := fun i => a + b * |A i|) (fun i _ => by positivity)
        (Finset.mem_range.2 (by lia)))

end FarTopology.InstantonClosed.Cylinder

end
