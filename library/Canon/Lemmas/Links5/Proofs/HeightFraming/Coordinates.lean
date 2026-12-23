/-
Charts of a submanifold and smooth embeddings onto it near a point.
-/
import Canon.CobordismGeneral.Generation.Proofs.Classes.ChartJets
import Canon.Lemmas.Links5.Proofs.HeightFraming.CriticalTypes
import Canon.Lemmas.FurtherNotions.KirbyFullness.CurveGerms

/-!
# Reading a chart in coordinates

A map into the range of a smooth embedding factors through it by a smooth map.  So the data of a
chart of a submanifold are those of the height in any coordinates near the point.

## Main results

* `Links5.HeightFraming.exists_comp_eq`: the smooth map to the coordinates.
* `Links5.HeightFraming.isReadIn_criticalData`: the data of the chart.
-/

open Set Filter Topology Module Function CobordismGeneral Manifold
open CobordismLow.DimensionTwo.Framed (fderiv_fderiv_comp_of_fderiv_eq_zero
  iteratedDeriv_three_line)
open scoped Manifold ContDiff

noncomputable section

namespace Links5.HeightFraming

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {m : ℕ}

/-- **The smooth map to the coordinates**: a map into the range of a smooth embedding which is
regular at a point, between spaces of one dimension, factors through a change of coordinates. -/
theorem exists_comp_eq {φ : EuclideanSpace ℝ (Fin m) → V}
    (hφ : IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, V) ∞ φ) {γ : W → V} (hγ : ContDiffAt ℝ ∞ γ 0)
    (h0 : γ 0 = φ 0) (hr : ∀ᶠ ξ in 𝓝 0, γ ξ ∈ range φ) (hinj : Injective (fderiv ℝ γ 0))
    (hm : finrank ℝ W = m) :
    ∃ (ψ : W → EuclideanSpace ℝ (Fin m)) (L : W ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
      ContDiffAt ℝ ∞ ψ 0 ∧ ψ 0 = 0 ∧ HasFDerivAt ψ (L : W →L[ℝ] EuclideanSpace ℝ (Fin m)) 0 ∧
        γ =ᶠ[𝓝 0] φ ∘ ψ ∧ ∀ w, fderiv ℝ φ 0 (L w) = fderiv ℝ γ 0 w := by
  have hc : ContDiff ℝ ∞ φ := hφ.contMDiff.contDiff
  have hφinj : Injective (fderiv ℝ φ 0) := by
    have h6 := hφ.isImmersion.injective_mfderiv (by simp) 0
    rwa [mfderiv_eq_fderiv] at h6
  obtain ⟨h, hh, hhφ⟩ := FurtherNotions.KirbyFullness.exists_contDiff_leftInverse
    (Eventually.of_forall fun x => hc.contDiffAt) hφinj
  have hψ : ContDiffAt ℝ ∞ (h ∘ γ) 0 := hh.contDiffAt.comp 0 hγ
  have hψ0 : (h ∘ γ) 0 = 0 := by rw [comp_apply, h0, hhφ.self_of_nhds]
  have hev : γ =ᶠ[𝓝 0] φ ∘ h ∘ γ := by
    have h1 : ∀ᶠ u in 𝓝 (φ 0), ∀ x, φ x = u → h (φ x) = x := by
      obtain ⟨U, hU, hUφ⟩ := (hφ.isEmbedding.isInducing.nhds_eq_comap 0).symm ▸ hhφ
      filter_upwards [hU] with u hu x hx using hUφ (show φ x ∈ U from hx ▸ hu)
    have h2 : Tendsto γ (𝓝 0) (𝓝 (φ 0)) := h0 ▸ hγ.continuousAt
    filter_upwards [hr, h2.eventually h1] with ξ ⟨x, hx⟩ hξ
    rw [comp_apply, comp_apply, ← hx, hξ x hx]
  have hd : ∀ w, fderiv ℝ φ 0 (fderiv ℝ (h ∘ γ) 0 w) = fderiv ℝ γ 0 w := fun w => by
    conv_rhs => rw [hev.fderiv_eq, fderiv_comp 0 (hc.differentiable (by simp) _)
      (hψ.differentiableAt (by simp)), hψ0]
    rfl
  have hbij : Bijective (fderiv ℝ (h ∘ γ) 0) := by
    have h3 : Injective (fderiv ℝ (h ∘ γ) 0) := fun w w' hw => hinj (by rw [← hd, ← hd, hw])
    exact ⟨h3, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hm.trans finrank_euclideanSpace_fin.symm)).1 h3⟩
  let L : W ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (LinearEquiv.ofBijective (fderiv ℝ (h ∘ γ) 0).toLinearMap hbij).toContinuousLinearEquiv
  exact ⟨h ∘ γ, L, hψ, hψ0, (hψ.differentiableAt (by simp)).hasFDerivAt, hev, hd⟩

/-- **The data of a chart** are those of a function of which the last time is a composite. -/
theorem isReadIn_criticalData {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)}
    (hc : ContDiffAt ℝ ∞ (fun ξ => (c ξ).2) 0) (a : Fin (n + 1) → Fin (n + 1) → ℝ) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) {ψ : (Fin (n + 1) → ℝ) → E} (hψ : ContDiffAt ℝ ∞ ψ 0) {p : E}
    (hp : ψ 0 = p) {L : (Fin (n + 1) → ℝ) ≃L[ℝ] E}
    (hL : HasFDerivAt ψ (L : (Fin (n + 1) → ℝ) →L[ℝ] E) 0)
    (hcf : (fun ξ => (c ξ).2 (Fin.last n)) =ᶠ[𝓝 0] f ∘ ψ) (h0 : fderiv ℝ f p = 0) :
    IsReadIn (criticalData c a) f p L := by
  subst hp
  have hψ3 : ContDiffAt ℝ 3 ψ 0 := hψ.of_le (by norm_cast)
  have hf3 : ∀ x, ContDiffAt ℝ 3 f x := fun x => (hf.of_le (by norm_cast)).contDiffAt
  refine ⟨h0, fun u v => ?_, fun u hu => ?_⟩
  · rw [criticalData_eq_ofJet hc]
    change fderiv ℝ (fderiv ℝ fun ξ => (c ξ).2 (Fin.last n)) 0 u v = _
    rw [hcf.fderiv.fderiv_eq, fderiv_fderiv_comp_of_fderiv_eq_zero (hf3 _) hψ3 h0, hL.fderiv]
    rfl
  · have h1 : (fun r : ℝ => (c (r • u)).2 (Fin.last n)) =ᶠ[𝓝 0] fun r => f (ψ (r • u)) :=
      ((continuous_id.smul continuous_const).tendsto' (0 : ℝ) 0 (zero_smul ℝ u)).eventually hcf
    have hid : fderiv ℝ (fun x => ψ 0 + x) 0 = ContinuousLinearMap.id ℝ E :=
      ((hasFDerivAt_id 0).const_add _).fderiv
    have h2 := iteratedDeriv_three_line (t := f) (ψ := fun x => ψ 0 + x) (v := L u)
      (hf3 _) (contDiffAt_const.add contDiffAt_id) (by rwa [add_zero])
      (fun y => by rw [hid, add_zero]; exact DFunLike.congr_fun hu y)
    rw [hid, add_zero] at h2
    change iteratedDeriv 3 (fun r : ℝ => (c (r • u)).2 (Fin.last n)) 0 = _
    rw [h1.iteratedDeriv_eq, iteratedDeriv_three_line (hf3 _) hψ3 h0 (fun y => by
      rw [hL.fderiv]
      exact DFunLike.congr_fun hu y), hL.fderiv, h2]
    rfl

end Links5.HeightFraming
