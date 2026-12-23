/-
Smooth forms on configurations in the coordinates of a piece.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.Parameters
import Canon.Lemmas.Manifold.CompactConfigurations.Transition
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Orthant.Extension

/-!
# Forms on configurations in the coordinates of a piece

A form on the configurations of distinct points extends smoothly in the parameters near a point of a
stratum if and only if it does in the coordinates of the piece of this point, on the quadrant.

## Main results

* `Manifold.IsStratumPoint.exists_alternating`
* `Manifold.IsStratumPoint.exists_contDiffOn_of_alternating`
-/

open Set Filter Jacobi.PointClusters Gauge.AxelrodSinger FurtherNotions.StratumCoordinates
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-! ### Alternating forms -/

section Alternating

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}

/-- An alternating form on a space of finite dimension is continuous. -/
theorem exists_continuousAlternatingMap_eq (f : V [⋀^Fin k]→ₗ[ℝ] ℝ) :
    ∃ g : V [⋀^Fin k]→L[ℝ] ℝ, ∀ v, g v = f v := by
  have hc : Continuous f := by
    let b := Module.finBasis ℝ V
    have h : ∀ v : Fin k → V, f v = ∑ l : Fin k → Fin (Module.finrank ℝ V),
        (∏ j, b.coord (l j) (v j)) • f fun j => b (l j) := fun v => by
      conv_lhs => rw [show v = fun j => ∑ i, b.coord i (v j) • b i from
        funext fun j => (b.sum_repr (v j)).symm]
      exact (f.toMultilinearMap.map_sum fun j i => b.coord i (v j) • b i).trans
        (Finset.sum_congr rfl fun l _ => f.toMultilinearMap.map_smul_univ _ _)
    rw [show (f : (Fin k → V) → ℝ) = _ from funext h]
    refine continuous_finsetSum _ fun l _ => Continuous.fun_smul
      (continuous_finsetProd _ fun j _ => ?_) continuous_const
    exact (b.coord (l j)).continuous_of_finiteDimensional.comp (continuous_apply j)
  exact ⟨{ f with cont := hc }, fun v => rfl⟩

/-- Alternating forms whose values on fixed vectors extend smoothly extend smoothly. -/
theorem exists_contDiffOn_alternating {N P : Set W} {B : W → V [⋀^Fin k]→L[ℝ] ℝ}
    (h : ∀ a : Fin k → V, ∃ g : W → ℝ, ContDiffOn ℝ ∞ g N ∧ ∀ q ∈ N, q ∈ P → g q = B q a) :
    ∃ B' : W → V [⋀^Fin k]→L[ℝ] ℝ, ContDiffOn ℝ ∞ B' N ∧ ∀ q ∈ N, q ∈ P → B' q = B q := by
  let b := Module.finBasis ℝ V
  let val : (V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ((Fin k → Fin (Module.finrank ℝ V)) → ℝ) :=
    ContinuousLinearMap.pi fun l => ContinuousAlternatingMap.apply ℝ V ℝ fun i => b (l i)
  have hinj : Function.Injective val := fun p q hpq =>
    ContinuousAlternatingMap.toContinuousMultilinearMap_injective
      (ContinuousMultilinearMap.toMultilinearMap_injective
        (Module.Basis.ext_multilinear (fun _ => b) fun l => congrFun hpq l))
  obtain ⟨L, hL⟩ := val.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  choose g hg hgB using fun l : Fin k → Fin (Module.finrank ℝ V) => h fun i => b (l i)
  refine ⟨fun q => L fun l => g l q, (LinearMap.toContinuousLinearMap L).contDiff.comp_contDiffOn
    (contDiffOn_pi.2 hg), fun q hq hqP => ?_⟩
  exact (congrArg L (funext fun l => hgB l q hq hqP)).trans (DFunLike.congr_fun hL (B q))

end Alternating

/-- A function smooth on the quadrant near a point extends to a smooth function. -/
theorem exists_contDiff_eqOn_quadrant {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → W} (hf : ContDiffOn ℝ ∞ f (U ∩ {z | ∀ l, 0 ≤ z l}))
    {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀ : z₀ ∈ U) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → W), IsOpen V ∧ z₀ ∈ V ∧
      V ⊆ U ∧ ContDiff ℝ ∞ g ∧ EqOn g f (V ∩ {z | ∀ l, 0 ≤ z l}) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let i : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ) × (Fin 0 → ℝ) := fun z => (e z, 0)
  have hi : ContDiff ℝ ∞ i := e.contDiff.prodMk contDiff_const
  have hr : ContDiff ℝ ∞ fun q : (Fin n → ℝ) × (Fin 0 → ℝ) => e.symm q.1 :=
    e.symm.contDiff.comp contDiff_fst
  obtain ⟨V, g, hV, hzV, hVU, hg, -, hgf⟩ :=
    QuantisationTheory.BVBFV.exists_contDiff_eqOn_orthant_nhds (hU.preimage hr.continuous)
      (f := fun q : (Fin n → ℝ) × (Fin 0 → ℝ) => f (e.symm q.1))
      (hf.comp hr.contDiffOn fun q hq => ⟨hq.1, hq.2⟩) (x₀ := i z₀) hz₀
  exact ⟨i ⁻¹' V, g ∘ i, hV.preimage hi.continuous, hzV, fun z hz => hVU hz, hg.comp hi,
    fun z hz => hgf ⟨hz.1, hz.2⟩⟩

/-! ### Forms along families of configurations -/

universe v

variable {m k : ℕ} {M : Type v} [TopologicalSpace M] [ChartedSpace E3 M]

section Along

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The form `F` on configurations, pulled back to the parameters of the configurations `G`. -/
def formAlong (F : (x : Fin m → M) → (Fin k → (i : Fin m) → TangentSpace (𝓡 3) (x i)) → ℝ)
    (G : V → Fin m → M) (q : V) (a : Fin k → V) : ℝ :=
  F (G q) fun j i => mfderiv 𝓘(ℝ, V) (𝓡 3) (fun q' => G q' i) q (a j)

variable {F : (x : Fin m → M) → (Fin k → (i : Fin m) → TangentSpace (𝓡 3) (x i)) → ℝ}
  {G : V → Fin m → M}

/-- The pull-back only depends on the configurations near the parameters. -/
theorem formAlong_congr {G' : V → Fin m → M} {q : V} (h : G =ᶠ[𝓝 q] G') (a : Fin k → V) :
    formAlong F G q a = formAlong F G' q a := by
  let F' : (Fin m → M) → (Fin k → Fin m → E3) → ℝ := F
  refine congrArg₂ F' h.eq_of_nhds (funext₂ fun j i => ?_)
  have h1 : (fun q' => G q' i) =ᶠ[𝓝 q] fun q' => G' q' i := h.mono fun q' hq' => congrFun hq' i
  exact DFunLike.congr_fun (h1.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓡 3)) (a j)

/-- The pull-back along a composition. -/
theorem formAlong_comp {f : W → V} {q : W}
    (hG : ∀ i, MDifferentiableAt 𝓘(ℝ, V) (𝓡 3) (fun q' => G q' i) (f q))
    (hf : DifferentiableAt ℝ f q) (a : Fin k → W) :
    formAlong F (fun q => G (f q)) q a = formAlong F G (f q) fun j => fderiv ℝ f q (a j) := by
  refine congrArg (F (G (f q))) (funext₂ fun j i => ?_)
  have h := mfderiv_comp (I := 𝓘(ℝ, W)) q (hG i) hf.mdifferentiableAt
  rw [mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h (a j)

/-- The pull-back of an alternating form is alternating. -/
theorem exists_formAlong_eq [FiniteDimensional ℝ V] {q : V}
    (hF : ∃ η : ((i : Fin m) → TangentSpace (𝓡 3) (G q i)) [⋀^Fin k]→ₗ[ℝ] ℝ, ∀ w, F (G q) w = η w) :
    ∃ B : V [⋀^Fin k]→L[ℝ] ℝ, ∀ a, B a = formAlong F G q a := by
  obtain ⟨η, hη⟩ := hF
  let L : V →ₗ[ℝ] (i : Fin m) → TangentSpace (𝓡 3) (G q i) := LinearMap.pi fun i =>
    (mfderiv 𝓘(ℝ, V) (𝓡 3) (fun q' => G q' i) q).toLinearMap
  obtain ⟨B, hB⟩ := exists_continuousAlternatingMap_eq (η.compLinearMap L)
  exact ⟨B, fun a => (hB a).trans (hη _).symm⟩

end Along

/-! ### Forms near a point of a stratum -/

namespace IsStratumPoint

variable [IsManifold (𝓡 3) ∞ M] {𝒮 : Finset (Finset (Fin m))} {x c : Fin m → M}
  {u : ↥𝒮 → Fin m → E3}
  {F : (x : Fin m → M) → (Fin k → (i : Fin m) → TangentSpace (𝓡 3) (x i)) → ℝ}

/-- The configurations near a stratum depend differentiably on the parameters. -/
theorem mdifferentiableAt_stratumCoordinates {q : StratumParameters 𝒮} (hq : q ∈ screenDomain 𝒮)
    {i : Fin m} (hi : stratumDisplacement q i ∈ (extChartAt (𝓡 3) (c i)).target) :
    MDifferentiableAt 𝓘(ℝ, StratumParameters 𝒮) (𝓡 3) (fun q' => stratumCoordinates c q' i) q :=
  (((contMDiffOn_extChartAt_symm (n := ∞) (c i)).contMDiffAt
    ((isOpen_extChartAt_target _).mem_nhds hi)).comp q
      ((contDiffOn_stratumDisplacement i).contDiffAt
        (isOpen_screenDomain.mem_nhds hq)).contMDiffAt).mdifferentiableAt (by simp)

variable [T2Space M]

/-- **A form that extends in the parameters near a point of a stratum extends in the coordinates**
of the piece of this point. -/
theorem exists_alternating (h : IsStratumPoint 𝒮 x u) (hc : ∀ i j, x i = x j → c i = c j)
    (χ : h.screenFamily.Chart) {z₀ : EuclideanSpace ℝ (Fin (3 * m))}
    (hz : z₀ ∈ (h.piece hc χ).domain) {p : Fin m → E3} (hp : χ.toFun z₀ = (p, u, 0))
    (hF : ∀ x : Fin m → M, Function.Injective x →
      ∃ η : ((i : Fin m) → TangentSpace (𝓡 3) (x i)) [⋀^Fin k]→ₗ[ℝ] ℝ, ∀ w, F x w = η w)
    {N : Set (StratumParameters 𝒮)} (hN : N ∈ 𝓝 ((p, u, 0) : StratumParameters 𝒮))
    (hext : ∀ a : Fin k → StratumParameters 𝒮, ∃ g : StratumParameters 𝒮 → ℝ, ContDiffOn ℝ ∞ g N ∧
      ∀ q ∈ N, (∀ S, 0 < q.2.2 S) → g q = formAlong F (stratumCoordinates c) q a) :
    ∃ (A : EuclideanSpace ℝ (Fin (3 * m)) → EuclideanSpace ℝ (Fin (3 * m)) [⋀^Fin k]→L[ℝ] ℝ)
      (U : Set (EuclideanSpace ℝ (Fin (3 * m)))), IsOpen U ∧ z₀ ∈ U ∧ ContDiffOn ℝ ∞ A U ∧
        ∀ z ∈ U, (∀ l, 0 < z l) → ∀ w, A z w = formAlong F (h.piece hc χ).points z w := by
  obtain ⟨Λ, hΛ, hΛ'⟩ := χ.exists_parameters
  have hpts : (h.piece hc χ).points = fun z => stratumCoordinates c (Λ z) :=
    funext fun z => funext fun i =>
      congrArg (extChartAt (𝓡 3) (c i)).symm (congrFun (hΛ' z).1 i).symm
  have hΛ₀ : Λ z₀ = (p, u, 0) := (hΛ' z₀).2.1 p hp
  -- the form as an alternating form on the parameters
  have hB : ∀ q : StratumParameters 𝒮, ∃ B : StratumParameters 𝒮 [⋀^Fin k]→L[ℝ] ℝ,
      Function.Injective (stratumCoordinates c q) →
        ∀ a, B a = formAlong F (stratumCoordinates c) q a := fun q => by
    by_cases hq : Function.Injective (stratumCoordinates c q)
    · obtain ⟨B, hB⟩ := exists_formAlong_eq (hF _ hq)
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose B hB using hB
  obtain ⟨B', hB', hBB⟩ := exists_contDiffOn_alternating (N := N) (B := B)
    (P := {q | (∀ S, 0 < q.2.2 S) ∧ Function.Injective (stratumCoordinates c q)}) fun a => by
      obtain ⟨g, hg, hgF⟩ := hext a
      exact ⟨g, hg, fun q hq hqP => (hgF q hq hqP.1).trans (hB q hqP.2 a).symm⟩
  refine ⟨fun z => (B' (Λ z)).compContinuousLinearMap (fderiv ℝ Λ z),
    Λ ⁻¹' (interior N ∩ screenDomain 𝒮) ∩ (h.piece hc χ).domain,
    ((isOpen_interior.inter isOpen_screenDomain).preimage hΛ.continuous).inter
      (h.piece hc χ).isOpen_domain, ⟨?_, hz⟩, ?_, fun z hz hpos w => ?_⟩
  · rw [mem_preimage, hΛ₀]
    exact ⟨mem_interior_iff_mem_nhds.2 hN, mem_screenDomain h p 0⟩
  · exact contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((hB'.comp hΛ.contDiffOn fun z hz => interior_subset hz.1.1).prodMk
        (hΛ.fderiv_right (m := ∞) (by simp)).contDiffOn)
  · have hinj : Function.Injective (stratumCoordinates c (Λ z)) := fun i j hij => by
      by_contra hne
      refine ConfigurationPiece.points_ne hz.2 hne (commonScale_pos (fun S => ?_) _).ne' ?_
      · exact (χ.scale_toFun z S).symm ▸ hpos _
      · rw [hpts]
        exact hij
    have h1 := hBB (Λ z) (interior_subset hz.1.1) ⟨fun S => (hΛ' z).2.2 S (hpos _), hinj⟩
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, h1, hpts]
    refine (hB _ hinj _).trans (formAlong_comp (fun i => ?_)
      (hΛ.differentiable (by simp)).differentiableAt w).symm
    exact mdifferentiableAt_stratumCoordinates hz.1.2
      (mem_of_eq_of_mem (congrFun (hΛ' z).1 i) (hz.2.2.1 i))

/-- **A form that extends in the coordinates of the piece** of a point of a stratum, on the
quadrant, **extends in the parameters** near this point. -/
theorem exists_contDiffOn_of_alternating (h : IsStratumPoint 𝒮 x u)
    (hc : ∀ i j, x i = x j → c i = c j) (χ : h.screenFamily.Chart)
    {z₀ : EuclideanSpace ℝ (Fin (3 * m))} (hz : z₀ ∈ (h.piece hc χ).domain) {p : Fin m → E3}
    (hxp : ∀ i j, x i = x j → p i = p j) (hp : χ.toFun z₀ = (p, u, 0))
    {A : EuclideanSpace ℝ (Fin (3 * m)) → EuclideanSpace ℝ (Fin (3 * m)) [⋀^Fin k]→L[ℝ] ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (3 * m)))} (hU : IsOpen U) (hzU : z₀ ∈ U)
    (hA : ContDiffOn ℝ ∞ A (U ∩ {z | ∀ l, 0 ≤ z l}))
    (hAF : ∀ z ∈ U, (∀ l, 0 < z l) → ∀ w, A z w = formAlong F (h.piece hc χ).points z w) :
    ∃ N ∈ 𝓝 ((p, u, 0) : StratumParameters 𝒮), ∀ a : Fin k → StratumParameters 𝒮,
      ∃ g : StratumParameters 𝒮 → ℝ, ContDiffOn ℝ ∞ g N ∧
        ∀ q ∈ N, (∀ S, 0 < q.2.2 S) → g q = formAlong F (stratumCoordinates c) q a := by
  obtain ⟨V, B, hV, hzV, hVU, hB, hBA⟩ := exists_contDiff_eqOn_quadrant hU hA hzU
  obtain ⟨N, Ψ, hN, hqN, hΨ, hΨq, hΨ'⟩ := χ.exists_coordinates (p := p) fun S hS i hi j hj =>
    hxp i j ((h.eq_iff i j).2 (Or.inr ⟨S, hS, hi, hj⟩))
  have hΨ₀ : Ψ (p, u, 0) = z₀ := by
    rw [← χ.left_inv z₀, hp]
    exact (χ.left_inv _).symm.trans (congrArg χ.invFun hΨq)
  have hN' : IsOpen (N ∩ Ψ ⁻¹' (V ∩ (h.piece hc χ).domain)) :=
    hΨ.continuousOn.isOpen_inter_preimage hN (hV.inter (h.piece hc χ).isOpen_domain)
  refine ⟨N ∩ Ψ ⁻¹' (V ∩ (h.piece hc χ).domain), hN'.mem_nhds ⟨hqN, ?_⟩, fun a =>
    ⟨fun q => B (Ψ q) fun j => fderiv ℝ Ψ q (a j), ?_, fun q hq hpos => ?_⟩⟩
  · show Ψ (p, u, 0) ∈ V ∩ (h.piece hc χ).domain
    rw [hΨ₀]
    exact ⟨hzV, hz⟩
  · refine (ContinuousAlternatingMap.apply ℝ _ ℝ a).contDiff.comp_contDiffOn
      (contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
        ((hB.comp_contDiffOn hΨ).prodMk (hΨ.fderiv_of_isOpen (m := ∞) hN (by simp)))) |>.mono
          inter_subset_left
  · have h1 : stratumCoordinates c =ᶠ[𝓝 q] fun q' => (h.piece hc χ).points (Ψ q') := by
      filter_upwards [hN.mem_nhds hq.1] with q' hq'
      exact funext fun i => congrArg (extChartAt (𝓡 3) (c i)).symm (congrFun (hΨ' q' hq').1 i).symm
    have h2 : ∀ l, 0 < Ψ q l := fun l => by
      by_cases hl : l ∈ range χ.face
      · obtain ⟨S, rfl⟩ := hl
        exact (hΨ' q hq.1).2 S (hpos S)
      · exact hq.2.2.1 l hl
    rw [formAlong_congr h1 a, formAlong_comp (fun i =>
      (ConfigurationPiece.contMDiffAt_points (hq.2.2.2.1 i)).mdifferentiableAt (by simp))
        ((hΨ.contDiffAt (hN.mem_nhds hq.1)).differentiableAt (by simp)),
      ← hAF (Ψ q) (hVU hq.2.1) h2]
    exact DFunLike.congr_fun (hBA ⟨hq.2.1, fun l => (h2 l).le⟩) _

end IsStratumPoint

end Manifold

end
