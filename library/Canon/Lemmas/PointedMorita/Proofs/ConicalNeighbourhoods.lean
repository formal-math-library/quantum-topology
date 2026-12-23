import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.DiscLevels
import Canon.Lemmas.Topology.OpenConeScale
import Canon.Topology.Stratified.Filtered
import Mathlib.Topology.CompactOpen

/-!
# Scaling conical neighbourhoods

A conical neighbourhood in a stratified space is homeomorphic to `ℝ^q × C(L)`, where `C(L)` is the
open cone over a compact space.  It can be scaled towards each point of its smallest stratum.

## Main definitions

* `FactorizationHomology.ConicalScaling.ofCone`: the scalings of an open subset of `ℝⁿ` that is a
  conical neighbourhood.
-/

universe u

open NNReal Set Topology

noncomputable section

namespace Topology

variable {L : Type u}

namespace OpenCone

/-- Points of small radius are near the cone point, over a compact space. -/
theorem exists_forall_radius_lt [TopologicalSpace L] [CompactSpace L] {A : Set (OpenCone L)}
    (hA : A ∈ nhds apex) : ∃ s > 0, ∀ c : OpenCone L, (radius c : ℝ) < s → c ∈ A := by
  have h := tendsto_nhds_apex (f := id) (X := L) (l := Filter.comap radius (nhds 0))
    Filter.tendsto_comap
  obtain ⟨B, hB, h⟩ := Filter.mem_comap.1 (h hA)
  obtain ⟨s, hs, h'⟩ := Metric.mem_nhds_iff.1 hB
  refine ⟨s, hs, fun c hc => h (h' ?_)⟩
  rwa [Metric.mem_ball, dist_comm, NNReal.dist_eq, NNReal.coe_zero, zero_sub, abs_neg,
    NNReal.abs_eq]

/-- The scaling of a cone is continuous in the factor and the point. -/
theorem continuous_scale_uncurry [TopologicalSpace L] :
    Continuous fun q : ℝ≥0 × OpenCone L => scale q.1 q.2 := by
  refine isQuotientMap_quotient_mk'.continuous_lift_prod_right ?_
  refine (Homeomorph.prodSumDistrib (X := ℝ≥0) (Y := PUnit.{u + 1})
    (Z := ℝ≥0 × L)).symm.comp_continuous_iff'.1 ?_
  refine continuous_sum_dom.2 ⟨?_, ?_⟩
  · exact continuous_const (y := apex)
  · exact continuous_mk.comp ((continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))

theorem injective_scale {r : ℝ≥0} (hr : r ≠ 0) :
    Function.Injective (scale r : OpenCone L → OpenCone L) :=
  Function.LeftInverse.injective (g := scale r⁻¹) fun c => by
    rw [scale_scale, inv_mul_cancel₀ hr, scale_one]

end OpenCone

/-- Scaling by a positive number preserves the strata of a cone. -/
theorem coneLevel_scale {p : ℕ} {sL : L → ℕ} {r : ℝ≥0} (hr : r ≠ 0) (c : OpenCone L) :
    coneLevel p sL (OpenCone.scale r c) = coneLevel p sL c := by
  obtain rfl | ⟨t, l, ht, rfl⟩ := OpenCone.eq_apex_or_eq_mk c
  · rfl
  · exact (if_neg (mul_ne_zero hr ht.ne')).trans (if_neg ht.ne').symm

end Topology

namespace FactorizationHomology

/-- A conical neighbourhood can be scaled towards any point of its smallest stratum. -/
def ConicalScaling.ofCone {n q : ℕ} {S : Fin n → Finset ℝ} {𝒯 : Set (Set (Fin n))}
    {V : Set (Fin n → ℝ)} {p : Fin n → ℝ} {L : Type u} [TopologicalSpace L] [CompactSpace L]
    {sL : L → ℕ} (e : V ≃ₜ EuclideanSpace ℝ (Fin q) × OpenCone L) (hp : p ∈ V)
    (hpe : (e ⟨p, hp⟩).2 = OpenCone.apex)
    (he : ∀ x y : V, coneLevel q sL (e x).2 = coneLevel q sL (e y).2 → ∀ T ∈ 𝒯,
      (∀ d ∈ T, x.1 d ∈ S d) ↔ ∀ d ∈ T, y.1 d ∈ S d) : ConicalScaling S 𝒯 V p :=
  let v := (e ⟨p, hp⟩).1
  let g (t : Ioc (0 : ℝ) 1) (x : V) : EuclideanSpace ℝ (Fin q) × OpenCone L :=
    (v + (t : ℝ) • ((e x).1 - v), OpenCone.scale ⟨t, t.2.1.le⟩ (e x).2)
  have hc : Continuous fun x : V => (e x).1 - v :=
    (continuous_fst.comp e.continuous).sub continuous_const
  { radius := fun x => ‖(e x).1 - v‖ + OpenCone.radius (e x).2
    continuous_radius := hc.norm.add (NNReal.continuous_coe.comp
      (OpenCone.continuous_radius.comp (continuous_snd.comp e.continuous)))
    radius_nonneg := fun x => by positivity
    mem := hp
    radius_centre := by simp [v, hpe]
    exists_subset := fun W hW hpW => by
      have h : e.symm ⁻¹' (Subtype.val ⁻¹' W) ∈ nhds (v, (OpenCone.apex : OpenCone L)) := by
        refine ((hW.preimage (continuous_subtype_val)).preimage e.symm.continuous).mem_nhds ?_
        rw [← hpe]
        show (e.symm (e _)).1 ∈ W
        rwa [e.symm_apply_apply]
      obtain ⟨A, hA, B, hB, h⟩ := mem_nhds_prod_iff.1 h
      obtain ⟨s, hs, hsA⟩ := Metric.mem_nhds_iff.1 hA
      obtain ⟨t, ht, htB⟩ := OpenCone.exists_forall_radius_lt hB
      refine ⟨min s t, lt_min hs ht, fun x hx => ?_⟩
      have h₁ := norm_nonneg ((e x).1 - v)
      have h₂ := (OpenCone.radius (e x).2).2
      have := h (mk_mem_prod (hsA (mem_ball_iff_norm.2
        ((le_add_of_nonneg_right h₂).trans_lt (hx.trans_le (min_le_left _ _)))))
          (htB _ ((le_add_of_nonneg_left h₁).trans_lt (hx.trans_le (min_le_right _ _)))))
      rwa [mem_preimage, mem_preimage, Prod.mk.eta, e.symm_apply_apply] at this
    scale := fun t x => e.symm (g t x)
    continuous_scale := e.symm.continuous.comp <|
      (continuous_const.add ((continuous_subtype_val.comp continuous_fst).smul
        (hc.comp continuous_snd))).prodMk (OpenCone.continuous_scale_uncurry.comp
          (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
            (continuous_snd.comp (e.continuous.comp continuous_snd))))
    scale_one := fun x => e.symm_apply_eq.2 (Prod.ext (by simp [g]) (OpenCone.scale_one _))
    injective_scale := fun t x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (e.symm.injective h)
      refine e.injective (Prod.ext (sub_left_injective (smul_right_injective _ t.2.1.ne'
        (add_left_cancel h₁))) ?_)
      exact OpenCone.injective_scale (ne_of_gt t.2.1) h₂
    radius_scale := fun t x => by
      simp only [g, Homeomorph.apply_symm_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos t.2.1, mul_add]
      exact congrArg (_ + ·) (congrArg NNReal.toReal (OpenCone.radius_scale _ _))
    mem_flat_iff := fun t x => he _ _ (by
      rw [e.apply_symm_apply]
      exact coneLevel_scale (ne_of_gt t.2.1) _) }

end FactorizationHomology
