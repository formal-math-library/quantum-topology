import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule
import Canon.Lemmas.VonNeumann.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology

/-!
# Normal maps on bounded sets

The unit ball of a von Neumann algebra is compact in the weak operator topology, so an injective
normal representation has a normal inverse on bounded sets.

## Main results

* `VonNeumannAlgebra.isClosed_toStarSubalgebra`: a von Neumann algebra is norm closed.
* `VonNeumannAlgebra.exists_tendsto_ultrafilter`: compactness of the unit ball.
* `VonNeumannAlgebra.tendsto_toWOT_of_injective`: normality of the inverse of an injective normal
  representation on bounded sets.
* `VonNeumannAlgebra.IsNormalMap.tendsto`: a normal representation is continuous on bounded sets.
* `VonNeumannAlgebra.isNormalMap_of_dense`: normality tested on a total set of vectors.
-/

universe u

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A von Neumann algebra is closed in the norm topology. -/
theorem isClosed_toStarSubalgebra (M : VonNeumannAlgebra H) :
    IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) := by
  change IsClosed (M : Set (H →L[ℂ] H))
  rw [← M.centralizer_centralizer]
  exact Set.isClosed_centralizer _

/-- A representation of a von Neumann algebra does not increase the norm. -/
theorem norm_starAlgHom_le {M : VonNeumannAlgebra H}
    (f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) (x : M.toStarSubalgebra) :
    ‖f x‖ ≤ ‖(x : H →L[ℂ] H)‖ := by
  have := M.isClosed_toStarSubalgebra
  exact NonUnitalStarAlgHom.norm_apply_le f x

/-- An injective representation of a von Neumann algebra is isometric. -/
theorem norm_starAlgHom_eq {M : VonNeumannAlgebra H}
    (f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) (hf : Function.Injective f)
    (x : M.toStarSubalgebra) : ‖f x‖ = ‖(x : H →L[ℂ] H)‖ := by
  have := M.isClosed_toStarSubalgebra
  exact NonUnitalStarAlgHom.norm_map f hf x

/-- The unit ball of a von Neumann algebra is compact for the weak operator topology: a family
in the ball has a limit along every ultrafilter. -/
theorem exists_tendsto_ultrafilter {M : VonNeumannAlgebra H} {α : Type*} (U : Ultrafilter α)
    (g : α → M.toStarSubalgebra) (hg : ∀ᶠ a in (U : Filter α), ‖(g a : H →L[ℂ] H)‖ ≤ 1) :
    ∃ z : M.toStarSubalgebra, ‖(z : H →L[ℂ] H)‖ ≤ 1 ∧
      Tendsto (fun a => toWOT (g a)) U (𝓝 (toWOT z)) := by
  have hlim : ∀ v w : H, ∃ c : ℂ, ‖c‖ ≤ ‖v‖ * ‖w‖ ∧
      Tendsto (fun a => ⟪(g a : H →L[ℂ] H) v, w⟫_ℂ) U (𝓝 c) := by
    intro v w
    obtain ⟨c, hc, hle⟩ := (isCompact_closedBall (0 : ℂ) (‖v‖ * ‖w‖)).ultrafilter_le_nhds
      (U.map fun a => ⟪(g a : H →L[ℂ] H) v, w⟫_ℂ) <| by
        rw [le_principal_iff, Ultrafilter.coe_map, mem_map]
        filter_upwards [hg] with a ha
        simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
        refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact ((g a : H →L[ℂ] H).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) ha)
    exact ⟨c, by simpa using hc, hle⟩
  choose B hBnorm hB using hlim
  let β : H →L⋆[ℂ] H →L[ℂ] ℂ := LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) B
      (fun u v w => tendsto_nhds_unique (hB (u + v) w)
        (((hB u w).add (hB v w)).congr fun a => by rw [map_add, inner_add_left]))
      (fun c v w => tendsto_nhds_unique (hB (c • v) w)
        (((hB v w).const_mul (starRingEnd ℂ c)).congr fun a => by
          rw [map_smul, inner_smul_left]))
      (fun v u w => tendsto_nhds_unique (hB v (u + w))
        (((hB v u).add (hB v w)).congr fun a => by rw [inner_add_right]))
      (fun c v w => tendsto_nhds_unique (hB v (c • w))
        (((hB v w).const_mul c).congr fun a => by rw [inner_smul_right]))) 1
    (fun v w => by simpa using hBnorm v w)
  let T : H →L[ℂ] H := InnerProductSpace.continuousLinearMapOfBilin β
  have hT : ∀ v w, ⟪T v, w⟫_ℂ = B v w := fun v w =>
    InnerProductSpace.continuousLinearMapOfBilin_apply β v w
  have hT1 : ‖T‖ ≤ 1 := by
    refine T.opNorm_le_bound zero_le_one fun v => ?_
    have h := hBnorm v (T v)
    rw [← hT v (T v), inner_self_eq_norm_sq_to_K, norm_pow] at h
    simp only [RCLike.norm_ofReal, abs_norm] at h
    rw [one_mul]
    nlinarith [norm_nonneg (T v), norm_nonneg v]
  have hTM : T ∈ M.toStarSubalgebra := by
    change T ∈ (M : Set (H →L[ℂ] H))
    rw [← M.centralizer_centralizer, Set.mem_centralizer_iff]
    intro z hz
    refine ContinuousLinearMap.ext fun v => ext_inner_right ℂ fun w => ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right, hT, hT]
    refine tendsto_nhds_unique (hB _ _) ((hB (z v) w).congr fun a => ?_)
    rw [ContinuousLinearMap.adjoint_inner_right, ← mul_apply_eq_comp z,
      ← Set.mem_centralizer_iff.1 hz _ (g a).2]
    rfl
  refine ⟨⟨T, hTM⟩, hT1, ?_⟩
  rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
  intro v w
  have h := (Complex.continuous_conj.tendsto _).comp (hB v w)
  show Tendsto (fun a => ⟪w, (g a : H →L[ℂ] H) v⟫_ℂ) U (𝓝 ⟪w, T v⟫_ℂ)
  rw [← inner_conj_symm w (T v), hT]
  exact h.congr fun a => inner_conj_symm _ _

/-- Scaling of the limits in the weak operator topology. -/
theorem tendsto_toWOT_smul_iff {M : VonNeumannAlgebra H} {α : Type*} {l : Filter α}
    {g : α → M.toStarSubalgebra} {g₀ : M.toStarSubalgebra} {c : ℂ} (hc : c ≠ 0) :
    Tendsto (fun a => toWOT (c • g a)) l (𝓝 (toWOT (c • g₀))) ↔
      Tendsto (fun a => toWOT (g a)) l (𝓝 (toWOT g₀)) := by
  simp only [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
  refine forall₂_congr fun v w => ?_
  show Tendsto (fun a => ⟪w, (c • (g a : H →L[ℂ] H)) v⟫_ℂ) l
    (𝓝 ⟪w, (c • (g₀ : H →L[ℂ] H)) v⟫_ℂ) ↔ _
  simp only [smul_apply, inner_smul_right]
  exact ⟨fun h => by
    have := h.const_mul c⁻¹
    simp only [inv_mul_cancel_left₀ hc] at this
    exact this, fun h => h.const_mul c⟩

/-- A positive scale bringing a bounded family and one further element into the unit ball. -/
theorem exists_scale {M : VonNeumannAlgebra H} (r : ℝ) (g₀ : M.toStarSubalgebra) :
    ∃ c : ℂ, c ≠ 0 ∧ ‖((c • g₀ : M.toStarSubalgebra) : H →L[ℂ] H)‖ ≤ 1 ∧
      ∀ g : M.toStarSubalgebra, ‖(g : H →L[ℂ] H)‖ ≤ r →
        ‖((c • g : M.toStarSubalgebra) : H →L[ℂ] H)‖ ≤ 1 := by
  set s := |r| + ‖(g₀ : H →L[ℂ] H)‖ + 1 with hs
  have hs0 : 0 < s := by positivity
  have key : ∀ g : M.toStarSubalgebra, ‖(g : H →L[ℂ] H)‖ ≤ s →
      ‖((((s⁻¹ : ℝ) : ℂ) • g : M.toStarSubalgebra) : H →L[ℂ] H)‖ ≤ 1 := by
    intro g hg
    show ‖((s⁻¹ : ℝ) : ℂ) • (g : H →L[ℂ] H)‖ ≤ 1
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hs0, ← div_eq_inv_mul,
      div_le_one hs0]
    exact hg
  refine ⟨((s⁻¹ : ℝ) : ℂ), by simp [hs0.ne'], key g₀ (by linarith [abs_nonneg r]),
    fun g hg => key g (hg.trans ?_)⟩
  linarith [le_abs_self r, norm_nonneg (g₀ : H →L[ℂ] H)]

/-- A normal representation is continuous on bounded sets for the weak operator topologies. -/
theorem IsNormalMap.tendsto {M : VonNeumannAlgebra H} {F : Type*}
    [FunLike F M.toStarSubalgebra (K →L[ℂ] K)]
    [LinearMapClass F ℂ M.toStarSubalgebra (K →L[ℂ] K)] (f : F) (hf : IsNormalMap fun x => f x)
    {α : Type*} {l : Filter α} {g : α → M.toStarSubalgebra} {g₀ : M.toStarSubalgebra} {r : ℝ}
    (hr : ∀ᶠ a in l, ‖(g a : H →L[ℂ] H)‖ ≤ r)
    (hg : Tendsto (fun a => toWOT (g a)) l (𝓝 (toWOT g₀))) :
    ∀ v w, Tendsto (fun a => ⟪w, f (g a) v⟫_ℂ) l (𝓝 ⟪w, f g₀ v⟫_ℂ) := by
  obtain ⟨c, hc, hc₀, hcg⟩ := exists_scale r g₀
  have h1 : Tendsto (fun a => c • g a) l
      (comap toWOT (𝓝 (toWOT (c • g₀))) ⊓ 𝓟 {y | ‖(y : H →L[ℂ] H)‖ ≤ 1}) :=
    tendsto_inf.2 ⟨tendsto_comap_iff.2 ((tendsto_toWOT_smul_iff hc).2 hg),
      tendsto_principal.2 (hr.mono fun a ha => hcg _ ha)⟩
  intro v w
  have h2 := ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
    ((hf.2 _ hc₀).comp h1) v w
  have h3 := h2.const_mul c⁻¹
  simpa [map_smul, inner_smul_right, inv_mul_cancel_left₀ hc] using h3

/-- An injective normal representation has a normal inverse on bounded sets. -/
theorem tendsto_toWOT_of_injective {M : VonNeumannAlgebra H}
    (f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) (hinj : Function.Injective f)
    (hf : IsNormalMap fun x => f x)
    {α : Type*} {l : Filter α} {g : α → M.toStarSubalgebra} {g₀ : M.toStarSubalgebra} {r : ℝ}
    (hr : ∀ᶠ a in l, ‖(g a : H →L[ℂ] H)‖ ≤ r)
    (hg : ∀ v w, Tendsto (fun a => ⟪w, f (g a) v⟫_ℂ) l (𝓝 ⟪w, f g₀ v⟫_ℂ)) :
    Tendsto (fun a => toWOT (g a)) l (𝓝 (toWOT g₀)) := by
  obtain ⟨c, hc, hc₀, hcg⟩ := exists_scale r g₀
  rw [← tendsto_toWOT_smul_iff hc, tendsto_iff_ultrafilter]
  intro U hU
  have hball : ∀ᶠ a in (U : Filter α), ‖((c • g a : M.toStarSubalgebra) : H →L[ℂ] H)‖ ≤ 1 :=
    hU (hr.mono fun a ha => hcg _ ha)
  obtain ⟨z, -, hz⟩ := exists_tendsto_ultrafilter U (fun a => c • g a) hball
  have hzc : z = c • g₀ := by
    refine hinj (ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_)
    refine tendsto_nhds_unique (IsNormalMap.tendsto f hf hball hz v w) ?_
    simpa [map_smul, inner_smul_right] using ((hg v w).mono_left hU).const_mul c
  exact hzc ▸ hz

/-- A representation is normal as soon as its matrix coefficients on a set with dense span are
continuous on the unit ball. -/
theorem isNormalMap_of_dense {M : VonNeumannAlgebra H}
    (f : M.toStarSubalgebra → (K →L[ℂ] K)) (hbound : ∀ x, ‖f x‖ ≤ ‖(x : H →L[ℂ] H)‖)
    {s : Set K} (hs : Dense (Submodule.span ℂ s : Set K))
    (h : ∀ x : M.toStarSubalgebra, ‖(x : H →L[ℂ] H)‖ ≤ 1 → ∀ v ∈ s, ∀ w ∈ s,
      Tendsto (fun y => ⟪w, f y v⟫_ℂ)
        (comap toWOT (𝓝 (toWOT x)) ⊓ 𝓟 {y | ‖(y : H →L[ℂ] H)‖ ≤ 1}) (𝓝 ⟪w, f x v⟫_ℂ)) :
    IsNormalMap f := by
  refine ⟨hbound, fun x hx => ?_⟩
  rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
  set l := comap toWOT (𝓝 (toWOT x)) ⊓ 𝓟 {y : M.toStarSubalgebra | ‖(y : H →L[ℂ] H)‖ ≤ 1}
  let W : Set (K × K) := {p | Tendsto (fun y => ⟪p.2, f y p.1⟫_ℂ) l (𝓝 ⟪p.2, f x p.1⟫_ℂ)}
  have hl : ∀ᶠ y in l, ‖f y‖ ≤ 1 :=
    mem_inf_of_right (mem_principal.2 fun y hy => (hbound y).trans hy)
  have hsub : ∀ v ∈ Submodule.span ℂ s, ∀ w ∈ Submodule.span ℂ s, (v, w) ∈ W := by
    intro v hv w hw
    induction hv using Submodule.span_induction with
    | mem v hv =>
      induction hw using Submodule.span_induction with
      | mem w hw => exact h x hx v hv w hw
      | zero =>
        show Tendsto _ l _
        simpa using tendsto_const_nhds
      | add a b _ _ ha hb =>
        show Tendsto _ l _
        simpa [inner_add_left] using Tendsto.add ha hb
      | smul t a _ ha =>
        show Tendsto _ l _
        simpa [inner_smul_left] using Tendsto.const_mul (starRingEnd ℂ t) ha
    | zero =>
      show Tendsto _ l _
      simpa using tendsto_const_nhds
    | add a b _ _ ha hb =>
      show Tendsto _ l _
      simpa [inner_add_right] using Tendsto.add ha hb
    | smul t a _ ha =>
      show Tendsto _ l _
      simpa [inner_smul_right] using Tendsto.const_mul t ha
  intro v w
  show Tendsto (fun y => ⟪w, f y v⟫_ℂ) l (𝓝 ⟪w, f x v⟫_ℂ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C := ‖v‖ + ‖w‖ + 2
  have hC : 0 < C := by positivity
  set δ := min 1 (ε / (4 * C))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨v', hv', hvv⟩ := Metric.mem_closure_iff.1 (hs v) δ hδ
  obtain ⟨w', hw', hww⟩ := Metric.mem_closure_iff.1 (hs w) δ hδ
  rw [dist_eq_norm] at hvv hww
  have hw'n : ‖w'‖ ≤ ‖w‖ + 1 := by
    have h1 := norm_sub_norm_le w' w
    rw [norm_sub_rev] at h1
    linarith [min_le_left (1 : ℝ) (ε / (4 * C))]
  have hδε : δ * C * 2 ≤ ε / 2 := by
    have h4 : δ ≤ ε / (4 * C) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h4
    linarith
  have key : ∀ T : K →L[ℂ] K, ‖T‖ ≤ 1 →
      ‖⟪w, T v⟫_ℂ - ⟪w', T v'⟫_ℂ‖ < δ * C := by
    intro T hT
    have hTle : ∀ u, ‖T u‖ ≤ ‖u‖ := fun u =>
      (T.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) hT)
    have : ⟪w, T v⟫_ℂ - ⟪w', T v'⟫_ℂ = ⟪w - w', T v⟫_ℂ + ⟪w', T (v - v')⟫_ℂ := by
      rw [map_sub, inner_sub_left, inner_sub_right]
      abel
    rw [this]
    calc ‖⟪w - w', T v⟫_ℂ + ⟪w', T (v - v')⟫_ℂ‖
        ≤ ‖w - w'‖ * ‖v‖ + ‖w'‖ * ‖v - v'‖ := (norm_add_le _ _).trans (add_le_add
          ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hTle _) (norm_nonneg _)))
          ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hTle _) (norm_nonneg _))))
      _ ≤ δ * ‖v‖ + (‖w‖ + 1) * δ := by gcongr
      _ < δ * C := by
        rw [show δ * C = δ * ‖v‖ + (‖w‖ + 1) * δ + δ by simp only [C]; ring]
        linarith
  filter_upwards [hl, Metric.tendsto_nhds.1 (hsub v' hv' w' hw') (ε / 2) (half_pos hε)]
    with y hy hy'
  have hfx : ‖f x‖ ≤ 1 := (hbound x).trans hx
  rw [dist_eq_norm] at hy' ⊢
  calc ‖⟪w, f y v⟫_ℂ - ⟪w, f x v⟫_ℂ‖
      = ‖(⟪w, f y v⟫_ℂ - ⟪w', f y v'⟫_ℂ) + (⟪w', f y v'⟫_ℂ - ⟪w', f x v'⟫_ℂ)
          - (⟪w, f x v⟫_ℂ - ⟪w', f x v'⟫_ℂ)‖ := by congr 1; abel
    _ ≤ ‖⟪w, f y v⟫_ℂ - ⟪w', f y v'⟫_ℂ‖ + ‖⟪w', f y v'⟫_ℂ - ⟪w', f x v'⟫_ℂ‖
          + ‖⟪w, f x v⟫_ℂ - ⟪w', f x v'⟫_ℂ‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε := by linarith [key _ hy, key _ hfx]

end VonNeumannAlgebra
