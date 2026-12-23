/-
Shears which separate the directions of finitely many strands at the origin of the half-plane.
-/
import Canon.Lemmas.MarkedSurface.AngularShear
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Fintype.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# Separating the directions of strands

Strands which meet the half-circles of radius at most `δ` once each, at distinct points, keep
their order from one half-circle to the other, so an angular shear carries them to distinct
directions near the origin.

## Main definitions and results

* `MarkedSurface.shearCutoff δ`: a smooth cut-off, `1` up to `δ / 2` and `0` from `δ` on.
* `MarkedSurface.exists_strandShear`: the shears.
-/

noncomputable section

open Set Filter
open scoped Topology Real ContDiff

namespace MarkedSurface

/-- A smooth cut-off function, `1` up to `δ / 2` and `0` from `δ` on. -/
def shearCutoff (δ r : ℝ) : ℝ := Real.smoothTransition ((δ - r) / (δ / 2))

theorem contDiff_shearCutoff (δ : ℝ) : ContDiff ℝ ∞ (shearCutoff δ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem shearCutoff_eq_zero {δ r : ℝ} (hδ : 0 < δ) (hr : δ ≤ r) : shearCutoff δ r = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem shearCutoff_eq_one {δ r : ℝ} (hδ : 0 < δ) (hr : r ≤ δ / 2) : shearCutoff δ r = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (half_pos hδ)]; linarith)

/-- Two continuous functions which are nowhere equal on an interval keep their order. -/
theorem lt_of_forall_ne {f g : ℝ → ℝ} {s : Set ℝ} (hs : IsPreconnected s) (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) (hne : ∀ r ∈ s, f r ≠ g r) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (h : f a < g a) : f b < g b := by
  refine (hne b hb).lt_or_gt.resolve_right fun h' => ?_
  obtain ⟨r, hr, he⟩ := hs.intermediate_value₂ ha hb hf hg h.le h'.le
  exact hne r hr he

/-- **Shears separating strands.**  Strands with distinct angles `x a r` at every radius `r ≤ δ`
are carried by an isotopy of the half-plane, supported in the half-disc of radius `δ` and
keeping the norm and the order of the angles, to the distinct directions `c a` near the origin. -/
theorem exists_strandShear {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ) {x : ι → ℝ → ℝ}
    (hx : ∀ a, ContinuousOn (x a) (Ioc 0 δ)) (hx0 : ∀ a, ∀ r ∈ Ioc 0 δ, x a r ∈ Ioo 0 π)
    (hne : ∀ a b, a ≠ b → ∀ r ∈ Ioc 0 δ, x a r ≠ x b r) :
    ∃ c : ι → ℝ, Function.Injective c ∧ (∀ a, c a ∈ Ioo 0 π) ∧
    ∃ G G' : unitInterval → halfPlane → halfPlane,
      Continuous (fun p : unitInterval × halfPlane => G p.1 p.2) ∧ (∀ u, Continuous (G' u)) ∧
      (∀ u z, G' u (G u z) = z) ∧ (∀ u z, G u (G' u z) = z) ∧
      (∀ u (z : halfPlane), δ ≤ ‖(z : ℂ)‖ → G u z = z) ∧ (∀ z, G 0 z = z) ∧
      (∀ u z, ‖(G u z : ℂ)‖ = ‖(z : ℂ)‖) ∧
      (∀ u (z z' : halfPlane), (z : ℂ) ≠ 0 → ‖(z : ℂ)‖ = ‖(z' : ℂ)‖ →
        upperAngle z < upperAngle z' → upperAngle (G u z) < upperAngle (G u z')) ∧
      ∀ (u : unitInterval) a r, r ∈ Ioc 0 δ → ∀ z : halfPlane, (z : ℂ) = polarPoint r (x a r) →
        (G u z : ℂ) = polarPoint r
          ((1 - u * shearCutoff δ r) * x a r + u * shearCutoff δ r * c a) := by
  classical
  have hδ' : δ ∈ Ioc 0 δ := ⟨hδ, le_rfl⟩
  have hinj : Function.Injective fun a => x a δ := fun a b h =>
    by_contra fun hab => hne a b hab δ hδ' h
  let _ : LinearOrder ι := LinearOrder.lift' _ hinj
  set m := Fintype.card ι with hmι
  let σ : Fin m ≃o ι := monoEquivOfFin ι hmι.symm
  have hord : ∀ k l, k < l → ∀ r ∈ Ioc 0 δ, x (σ k) r < x (σ l) r := fun k l hkl r hr =>
    lt_of_forall_ne isPreconnected_Ioc (hx _) (hx _)
      (hne _ _ (σ.injective.ne hkl.ne)) hδ' hr (σ.strictMono hkl)
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let c : Fin m → ℝ := fun k => π * ((k : ℕ) + 1) / (m + 1)
  have hc : ∀ k, c k ∈ Ioo 0 π := fun k => by
    refine ⟨div_pos (mul_pos Real.pi_pos (by positivity)) hm, ?_⟩
    rw [div_lt_iff₀ hm]
    refine mul_lt_mul_of_pos_left ?_ Real.pi_pos
    have : (k : ℕ) < m := k.2
    exact_mod_cast Nat.succ_lt_succ this
  have hcm : StrictMono c := fun k l h => by
    refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ?_ Real.pi_pos) hm
    exact_mod_cast Nat.succ_lt_succ (Fin.lt_def.1 h)
  obtain ⟨G, G', hG, hG', hl, hr, hout, h0, hn, hang, hnode⟩ := exists_angularShear hδ
    (x := fun k => x (σ k)) (fun k => hx _) (fun k => hx0 _) hord hc hcm
    (contDiff_shearCutoff δ).continuous
    (fun r => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    (fun r hr => shearCutoff_eq_zero hδ hr)
  refine ⟨c ∘ σ.symm, hcm.injective.comp σ.symm.injective, fun a => hc _, G, G', hG, hG', hl, hr,
    hout, h0, hn, hang, fun u a r hr z hz => ?_⟩
  have := hnode u (σ.symm a) r hr z (by rw [σ.apply_symm_apply]; exact hz)
  rwa [σ.apply_symm_apply] at this

end MarkedSurface

end
