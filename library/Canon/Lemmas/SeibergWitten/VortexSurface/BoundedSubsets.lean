/-
Functions on open subsets of the product of the line with a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Ambient
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedFields
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscDensity

/-!
# Functions with bounded derivatives on open sets

Functions on an open subset of the product of the line with a framed three-manifold may have bounded
derivatives of all orders there. They keep this property under smooth maps between such subsets, if
the components of the differentials in the frames have it, too.

## Main definition

* `SeibergWitten.VortexSurface.HasBoundedDerivsOn`: these functions.

## Main result

* `SeibergWitten.VortexSurface.HasBoundedDerivsOn.comp`: **compositions with smooth maps**.
-/

open Manifold FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y Y' : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {e' : Fin 3 → (y : Y') → TangentSpace (𝓡 3) y}
  {V V' W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The function `f` is smooth on `U`, with bounded derivatives of all orders. -/
structure HasBoundedDerivsOn (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (U : Set (ℝ × Y))
    (f : ℝ → Y → W) : Prop where
  contMDiffAt (p : ℝ × Y) (hp : p ∈ U) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ (fun p : ℝ × Y => f p.1 p.2) p
  exists_norm_le (l : List (Fin 4)) : ∃ C, ∀ p ∈ U, ‖pathDerivs e f l p.1 p.2‖ ≤ C

/-- Functions with bounded derivatives on the whole product. -/
theorem HasBoundedDerivs.hasBoundedDerivsOn {f : ℝ → Y → W} (hf : HasBoundedDerivs e f)
    (U : Set (ℝ × Y)) : HasBoundedDerivsOn e U f :=
  ⟨fun p _ => hf.contMDiff p, fun l => (hf.exists_norm_le l).imp fun _ h p _ => h p.1 p.2⟩

variable [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ Y']
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)

include he in
/-- The derivatives are smooth where the function is. -/
theorem contMDiffAt_pathDeriv {f : ℝ → Y → W} {p : ℝ × Y}
    (hf : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ (fun p : ℝ × Y => f p.1 p.2) q)
    (k : Fin 4) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞
      (fun p : ℝ × Y => pathDeriv e f p.1 p.2 (unit k)) p := by
  refine (contMDiffAt_frameDeriv (i := k) (contMDiff_totalSpace_of_isLocalFrameOn
    (isLocalFrameOn_product he) k p) hf.self_of_nhds).congr_of_eventuallyEq ?_
  filter_upwards [hf] with q hq
  exact pathDeriv_unit_eq_frameDeriv (hq.mdifferentiableAt (by simp)) k

variable {U : Set (ℝ × Y)} (hU : IsOpen U)

include he hU in
/-- The derivatives of a function with bounded derivatives. -/
theorem HasBoundedDerivsOn.pathDeriv {f : ℝ → Y → W} (hf : HasBoundedDerivsOn e U f) (k : Fin 4) :
    HasBoundedDerivsOn e U fun t y => pathDeriv e f t y (unit k) :=
  ⟨fun p hp => contMDiffAt_pathDeriv he ((hU.eventually_mem hp).mono hf.contMDiffAt) k, fun l => by
    change ∃ C, ∀ p ∈ U, ‖pathDerivs e (pathDerivs e f [k]) l p.1 p.2‖ ≤ C
    rw [← pathDerivs_append]
    exact hf.exists_norm_le _⟩

include he hU in
private theorem HasBoundedDerivsOn.contMDiffAt_pathDerivs {f : ℝ → Y → W}
    (hf : HasBoundedDerivsOn e U f) (l : List (Fin 4)) {p : ℝ × Y} (hp : p ∈ U) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ (fun p : ℝ × Y => pathDerivs e f l p.1 p.2) p := by
  induction l generalizing p with
  | nil => exact hf.contMDiffAt p hp
  | cons k l ih => exact contMDiffAt_pathDeriv he ((hU.eventually_mem hp).mono fun q hq => ih hq) k

include he hU in
/-- Pairs of functions with bounded derivatives. -/
theorem HasBoundedDerivsOn.prodMk {f : ℝ → Y → V} {g : ℝ → Y → W} (hf : HasBoundedDerivsOn e U f)
    (hg : HasBoundedDerivsOn e U g) : HasBoundedDerivsOn e U fun t y => (f t y, g t y) := by
  refine ⟨fun p hp => (hf.contMDiffAt p hp).prodMk_space (hg.contMDiffAt p hp), fun l => ?_⟩
  obtain ⟨C, hC⟩ := hf.exists_norm_le l
  obtain ⟨D, hD⟩ := hg.exists_norm_le l
  have h1 (p : ℝ × Y) (hp : p ∈ U) : pathDerivs e (fun t y => (f t y, g t y)) l p.1 p.2 =
      (pathDerivs e f l p.1 p.2, pathDerivs e g l p.1 p.2) := by
    clear hC hD
    induction l generalizing p with
    | nil => rfl
    | cons k l ih =>
      refine (congrFun (pathDeriv_congr (g := fun t y => (pathDerivs e f l t y,
        pathDerivs e g l t y)) ((hU.eventually_mem hp).mono ih)) (unit k)).trans ?_
      exact pathDeriv_prodMk
        ((hf.contMDiffAt_pathDerivs he hU l hp).mdifferentiableAt (by simp))
        ((hg.contMDiffAt_pathDerivs he hU l hp).mdifferentiableAt (by simp)) (unit k)
  exact ⟨max C D, fun p hp => (h1 p hp).symm ▸ max_le_max (hC p hp) (hD p hp)⟩

include he he' hU in
/-- **Functions with bounded derivatives and smooth maps.** The map `F` has the differential `B` in
the frames. -/
theorem HasBoundedDerivsOn.comp [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']
    {U' : Set (ℝ × Y')} (hU' : IsOpen U') {F : ℝ × Y' → ℝ × Y}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F U') (hFU : MapsTo F U' U)
    {B : ℝ → Y' → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hB : HasBoundedDerivsOn e' U' B)
    (hFB : ∀ p ∈ U', ∀ h, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) F p
      (tangentVector e' p h) = tangentVector e (F p) (B p.1 p.2 h)) {f : ℝ → Y → V}
    (hf : HasBoundedDerivsOn e U f) {g : ℝ → Y' → V'} (hg : HasBoundedDerivsOn e' U' g)
    {Φ : V × V' → W} (hΦ : ContDiff ℝ ∞ Φ) :
    HasBoundedDerivsOn e' U' fun t y => Φ (f (F (t, y)).1 (F (t, y)).2, g t y) := by
  have hFp {p : ℝ × Y'} (hp : p ∈ U') := hF.contMDiffAt (hU'.mem_nhds hp)
  have h0 {X : Type _} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ → Y → X}
      (hf : HasBoundedDerivsOn e U f) {p : ℝ × Y'} (hp : p ∈ U') :
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, X) ∞ (fun p : ℝ × Y' => f (F p).1 (F p).2) p :=
    (hf.contMDiffAt (F p) (hFU hp)).comp p (hFp hp)
  refine ⟨fun p hp => hΦ.contMDiff.contMDiffAt.comp p ((h0 hf hp).prodMk_space
    (hg.contMDiffAt p hp)), fun l => ?_⟩
  induction l using List.reverseRecOn generalizing V V' with
  | nil =>
    obtain ⟨C, hC⟩ := hf.exists_norm_le []
    obtain ⟨D, hD⟩ := hg.exists_norm_le []
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : V × V') (max C D)).exists_bound_of_continuousOn
      hΦ.continuous.continuousOn
    exact ⟨K, fun p hp => hK _ (mem_closedBall_zero_iff.2 (max_le_max (hC _ (hFU hp)) (hD p hp)))⟩
  | append_singleton l k ih =>
    have hfk (k : Fin 4) := hf.pathDeriv he hU k
    obtain ⟨C, hC⟩ := ih (hf.prodMk he hU (((hfk 0).prodMk he hU (hfk 1)).prodMk he hU
      ((hfk 2).prodMk he hU (hfk 3)))) ((hg.prodMk he' hU' (hg.pathDeriv he' hU' k)).prodMk he' hU'
        hB) (Φ := fun p => fderiv ℝ Φ (p.1.1, p.2.1.1)
          (⟪unit 0, p.2.2 (unit k)⟫ • p.1.2.1.1 + ⟪unit 1, p.2.2 (unit k)⟫ • p.1.2.1.2 +
            ⟪unit 2, p.2.2 (unit k)⟫ • p.1.2.2.1 + ⟪unit 3, p.2.2 (unit k)⟫ • p.1.2.2.2,
              p.2.1.2)) (by
      have h1 (j : Fin 4) : ContDiff ℝ ∞ fun p : (V × (V × V) × V × V) × (V' × V') ×
          (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) => ⟪unit j, p.2.2 (unit k)⟫ :=
        contDiff_const.inner ℝ (contDiff_snd.snd.clm_apply contDiff_const)
      exact ((hΦ.fderiv_right (m := ∞) (by simp)).comp (by fun_prop)).clm_apply
        ((((h1 0).smul (by fun_prop)).add ((h1 1).smul (by fun_prop)) |>.add
          ((h1 2).smul (by fun_prop)) |>.add ((h1 3).smul (by fun_prop))).prodMk (by fun_prop)))
    refine ⟨C, fun p hp => ?_⟩
    rw [pathDerivs_append]
    refine le_of_eq_of_le (congrArg norm (pathDerivs_congr ?_ l).self_of_nhds) (hC p hp)
    filter_upwards [hU'.mem_nhds hp] with q hq
    have h1 := (h0 hf hq).mdifferentiableAt (by simp)
    have h2 := (hg.contMDiffAt q hq).mdifferentiableAt (by simp)
    refine (pathDeriv_comp (f := fun t y => (f (F (t, y)).1 (F (t, y)).2, g t y))
      (h1.prodMk_space h2) (hΦ.differentiable (by simp) _) _).trans (congrArg (fderiv ℝ Φ _) ?_)
    refine (pathDeriv_prodMk h1 h2 (unit k)).trans (Prod.ext ?_ rfl)
    have h3 := mfderiv_comp q (I' := 𝓘(ℝ, ℝ).prod (𝓡 3))
      ((hf.contMDiffAt (F q) (hFU hq)).mdifferentiableAt (by simp))
      ((hFp hq).mdifferentiableAt (by simp))
    refine (pathDeriv_eq_mfderiv_apply (f := fun t y => f (F (t, y)).1 (F (t, y)).2) h1 _).trans
      ((congrArg (fun A => A (tangentVector e' q (unit k))) h3).trans ((congrArg _
        (hFB q hq (unit k))).trans ((pathDeriv_eq_mfderiv_apply ((hf.contMDiffAt (F q)
          (hFU hq)).mdifferentiableAt (by simp)) _).symm.trans ?_)))
    rw [pathDeriv_eq_sum, Fin.sum_univ_four]

end SeibergWitten.VortexSurface
