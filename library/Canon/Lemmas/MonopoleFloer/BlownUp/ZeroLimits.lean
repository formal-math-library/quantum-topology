/-
Zeros of gradients subconverge modulo gauge.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.SmallEnergy

/-!
# Limits of zeros of the gradient

Zeros of the gradient are trajectories which do not move.  So by the compactness theorem for
trajectories zeros subconverge modulo gauge with all derivatives, also if the perturbation changes
from one to the next.

## Main result

* `FurtherProofs.MonopoleKnot.IsTameFamily.exists_subseq_gradient_eq_zero`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {p : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- **Zeros of the gradient** subconverge modulo gauge to a zero. -/
theorem IsTameFamily.exists_subseq_gradient_eq_zero (hp : IsTameFamily he u ⊤ fun n _ => p n)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hq : IsTame he u q) (hlim : ∀ x, IsSmoothField x →
      Tendsto (fun n => fieldNorm e 0 (p n x - q x)) atTop (𝓝 0))
    {x : ℕ → MonopoleFloer.Field Y} (hx : ∀ n, IsSmoothField (x n))
    (h0 : ∀ n, gradient he u (p n) (x n) = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧
      ∃ w, IsSmoothField w ∧ gradient he u q w = 0 ∧ ∀ k,
        Tendsto (fun n => fieldNorm e k (gaugeField he u (g n) (x (φ n)) - w)) atTop (𝓝 0) := by
  have hn := contMDiff_direction he u hu hu0
  have hconst (y : MonopoleFloer.Field Y) : timeDeriv 1 (fun _ : ℝ => y) = 0 := funext fun t =>
    Prod.ext (funext fun y => by simp [timeDeriv]) (funext fun y => by simp [timeDeriv])
  have hturn (g : Y → ℂ) : turnField he u g (0 : MonopoleFloer.Field Y) = 0 :=
    Prod.ext rfl (funext fun y => by simp [turnField, spinorSMul])
  have hJ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨φ, hφ, g, hg, w, hw, h⟩ := hp.exists_tendsToPath he hu hu0 (z := fun n _ => x n)
    (isClosed_Icc (a := (0 : ℝ)) (b := 1)) ordConnected_Icc ⟨0, hJ.1⟩ (E := fun _ _ => 0)
    (fun n => isSmoothFamily_const (hx n)) fun a _ b _ _ => .of_forall fun n =>
      ⟨⟨isSmoothFamily_const (hx n), fun t _ => by rw [hconst, h0]; simp⟩,
        by simp [hconst, fieldNorm, derivNormSq]⟩
  have hs (n : ℕ) := isSmoothField_gaugeField (he := he) hn (hg n) (hx (φ n))
  have hflow : IsFlowOn he u (fun _ => q) (Icc 0 1) w :=
    hp.isFlowOn_of_tendsToPath he hu hu0 hφ.tendsto_atTop
      (fun z hz => IsSmoothMap.isSmoothFamily hq.smooth hz) (fun _ => hlim) ordConnected_Icc
      ⟨0, hJ.1, 1, hJ.2, zero_ne_one⟩ (fun n => isSmoothFamily_const (hs n)) hw h fun t _ =>
        .of_forall fun n => by
          rw [hconst, gradient_gaugeField_of_equivariant hu0 hn (hg n) (hx (φ n))
            (hp.apply_gaugeField (φ n) t _ (hg n) _ (hx (φ n))), h0, hturn, neg_zero]
          rfl
  have hlim' (k : ℕ) {ε : ℝ} (hε : 0 < ε) := h.eventually_fieldNorm_le he
    (fun n => isSmoothFamily_const (hs n)) hw hJ.1 hJ.2 (by norm_num) k hε
  have hw0 : ∀ t ∈ Icc (0 : ℝ) 1, w t = w 0 := fun t ht =>
    eq_of_fieldNorm_sub_le_zero he (k := 0) (isSmoothField_slice hw t) (isSmoothField_slice hw 0)
      (le_of_forall_pos_le_add fun ε hε => by
        obtain ⟨n, h1⟩ := (hlim' 0 (half_pos hε)).exists
        have h2 := fieldNorm_sub_le he (isSmoothField_slice hw t) (hs n)
          (isSmoothField_slice hw 0) 0
        rw [fieldNorm_sub_comm he (isSmoothField_slice hw t) (hs n)] at h2
        linarith [h1 t ht, h1 0 hJ.1])
  refine ⟨φ, hφ, g, hg, w 0, isSmoothField_slice hw 0, ?_, fun k => ?_⟩
  · have h1 : w =ᶠ[𝓝 (1 / 2)] fun _ => w 0 := eventuallyEq_of_mem
      (Ioo_mem_nhds (a := 0) (b := 1) (by norm_num) (by norm_num)) fun t ht =>
        hw0 t (Ioo_subset_Icc_self ht)
    have h2 := hflow.2 (1 / 2) (by constructor <;> norm_num)
    rw [hw0 _ (by constructor <;> norm_num), timeDeriv_one] at h2
    refine neg_eq_zero.1 (h2.symm.trans (Prod.ext (funext fun y => ?_) (funext fun y => ?_)))
    · exact ((h1.fun_comp fun x => x.1 y).deriv_eq).trans (deriv_const _ _)
    · exact ((h1.fun_comp fun x => x.2 y).deriv_eq).trans (deriv_const _ _)
  · refine tendsto_order.2 ⟨fun a ha => .of_forall fun _ => ha.trans_le (Real.sqrt_nonneg _),
      fun ε hε => (hlim' k (half_pos hε)).mono fun n h1 => ?_⟩
    exact (h1 0 hJ.1).trans_lt (half_lt_self hε)

end FurtherProofs.MonopoleKnot
