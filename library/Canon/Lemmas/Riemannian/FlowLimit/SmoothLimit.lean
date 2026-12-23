/-
Limits of smooth maps all of whose derivatives converge locally uniformly.
-/
import Canon.Lemmas.Riemannian.FlowLimit.SmoothLimit.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Smooth limits of families of maps

* `SmoothLimit.uniformCauchySeqOn_of_dominated`: a family whose time derivative is dominated by
  that of a function with uniformly small tails is uniformly Cauchy at the final time.
* `SmoothLimit.hasDerivAt_iteratedFDeriv`: time derivatives commute with iterated space derivatives.
* `SmoothLimit.contDiffOn_of_tendsto`: smooth limits and their derivatives.
* `SmoothLimit.exists_limit`: if all derivatives are uniformly Cauchy on compact sets, the maps
  converge with all derivatives to a smooth map.
-/

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

open Set Filter Topology
open scoped ContDiff

set_option maxSynthPendingDepth 3

namespace SmoothLimit

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {U : Set E}

section Dominated

variable {X : Type*} {T a : ℝ} {f f' : ℝ → X → F} {Φ Φ' : ℝ → X → ℝ}

/-- If the time derivative is dominated by that of `Φ`, increments are dominated by those of
`Φ`. -/
theorem norm_sub_le_of_dominated
    (hf : ∀ t ∈ Ico a T, ∀ x, HasDerivAt (fun s => f s x) (f' t x) t)
    (hΦ : ∀ t ∈ Ico a T, ∀ x, HasDerivAt (fun s => Φ s x) (Φ' t x) t)
    (hle : ∀ t ∈ Ico a T, ∀ x, ‖f' t x‖ ≤ Φ' t x) {s t : ℝ} (has : a ≤ s) (hst : s ≤ t)
    (htT : t < T) (x : X) : ‖f t x - f s x‖ ≤ Φ t x - Φ s x := by
  have hm : ∀ r ∈ Icc s t, r ∈ Ico a T := fun r hr => ⟨has.trans hr.1, hr.2.trans_lt htT⟩
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun r => f r x - f s x)
    (f' := fun r => f' r x) (B := fun r => Φ r x - Φ s x) (B' := fun r => Φ' r x)
    ?_ ?_ (by simp) ?_ ?_ (fun r hr => hle r (hm r (Ico_subset_Icc_self hr)) x)
    (right_mem_Icc.2 hst)
  · exact fun r hr => ((hf r (hm r hr) x).sub_const _).continuousAt.continuousWithinAt
  · exact fun r hr => ((hf r (hm r (Ico_subset_Icc_self hr)) x).sub_const _).hasDerivWithinAt
  · exact fun r hr => ((hΦ r (hm r hr) x).sub_const _).continuousAt.continuousWithinAt
  · exact fun r hr => ((hΦ r (hm r (Ico_subset_Icc_self hr)) x).sub_const _).hasDerivWithinAt

/-- A family with time derivative dominated by that of `Φ`, where `Φ` has uniformly small tails on
a set, is uniformly Cauchy there at the final time. -/
theorem uniformCauchySeqOn_of_dominated {S : Set X} 
    (hf : ∀ t ∈ Ico a T, ∀ x ∈ S, HasDerivAt (fun s => f s x) (f' t x) t)
    (hΦ : ∀ t ∈ Ico a T, ∀ x ∈ S, HasDerivAt (fun s => Φ s x) (Φ' t x) t)
    (hle : ∀ t ∈ Ico a T, ∀ x ∈ S, ‖f' t x‖ ≤ Φ' t x)
    (htail : ∀ ε > 0, ∃ s ∈ Ico a T, ∀ t ∈ Ico s T, ∀ x ∈ S, Φ t x - Φ s x ≤ ε) :
    UniformCauchySeqOn f (𝓝[<] T) S := by
  intro u hu
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨s, hs, hsε⟩ := htail (ε / 3) (by positivity)
  have hmem : Ico s T ∈ 𝓝[<] T := Ico_mem_nhdsLT hs.2
  filter_upwards [prod_mem_prod hmem hmem] with p hp x hx
  refine hεu ?_
  have key : ∀ t ∈ Ico s T, ‖f t x - f s x‖ ≤ ε / 3 := fun t ht =>
    (norm_sub_le_of_dominated (X := S) (f := fun t x => f t x) (f' := fun t x => f' t x)
      (Φ := fun t x => Φ t x) (Φ' := fun t x => Φ' t x) (fun t ht x => hf t ht x x.2)
      (fun t ht x => hΦ t ht x x.2) (fun t ht x => hle t ht x x.2) hs.1 ht.1 ht.2 ⟨x, hx⟩).trans
      (hsε t ht x hx)
  calc dist (f p.1 x) (f p.2 x) ≤ dist (f p.1 x) (f s x) + dist (f p.2 x) (f s x) :=
        dist_triangle_right _ _ _
    _ ≤ ε / 3 + ε / 3 := by
        rw [dist_eq_norm, dist_eq_norm]
        exact add_le_add (key _ hp.1) (key _ hp.2)
    _ < ε := by linarith

end Dominated

section Time

variable {I : Set ℝ}

/-- Time derivatives commute with iterated derivatives in space, and both are jointly smooth. -/
theorem hasDerivAt_iteratedFDeriv {f f' : ℝ → E → F} (hI : IsOpen I) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (I ×ˢ U))
    (hd : ∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun s => f s x) (f' t x) t) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => iteratedFDeriv ℝ k (f p.1) p.2) (I ×ˢ U) ∧
      ∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun s => iteratedFDeriv ℝ k (f s) x)
        (iteratedFDeriv ℝ k (f' t) x) t := by
  induction k with
  | zero =>
    let L := (continuousMultilinearCurryFin0 ℝ E F).symm
    refine ⟨L.toContinuousLinearEquiv.contDiff.comp_contDiffOn hf, fun t ht x hx => ?_⟩
    exact L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hd t ht x hx)
  | succ k ih =>
    obtain ⟨hsm, hdk⟩ := ih
    let G : ℝ × E → E [×k]→L[ℝ] F := fun p => iteratedFDeriv ℝ k (f p.1) p.2
    have hO : IsOpen (I ×ˢ U) := hI.prod hU
    have hdG : ContDiffOn ℝ ∞ (fderiv ℝ G) (I ×ˢ U) := hsm.fderiv_of_isOpen hO (by simp)
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F).symm
    let P : (ℝ × E →L[ℝ] E [×k]→L[ℝ] F) →L[ℝ] E →L[ℝ] E [×k]→L[ℝ] F :=
      (ContinuousLinearMap.compL ℝ E (ℝ × E) (E [×k]→L[ℝ] F)).flip (ContinuousLinearMap.inr ℝ ℝ E)
    have hpart : ∀ t ∈ I, ∀ x ∈ U,
        fderiv ℝ (iteratedFDeriv ℝ k (f t)) x = P (fderiv ℝ G (t, x)) := by
      intro t ht x hx
      exact ((hsm.differentiableOn (by simp) _ ⟨ht, hx⟩).differentiableAt
        (hO.mem_nhds ⟨ht, hx⟩)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x) |>.fderiv
    have heq : EqOn (fun p : ℝ × E => iteratedFDeriv ℝ (k + 1) (f p.1) p.2)
        (fun p => L (P (fderiv ℝ G p))) (I ×ˢ U) := fun p hp => by
      exact congrArg L (hpart p.1 hp.1 p.2 hp.2)
    have hsm' : ContDiffOn ℝ ∞ (fun p : ℝ × E => iteratedFDeriv ℝ (k + 1) (f p.1) p.2)
        (I ×ˢ U) :=
      ((L.toContinuousLinearEquiv.contDiff.comp P.contDiff).comp_contDiffOn hdG).congr heq
    refine ⟨hsm', fun t ht x hx => ?_⟩
    have hGd : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (t, x)) (t, x) :=
      ((hdG.differentiableOn (by simp) _ ⟨ht, hx⟩).differentiableAt
        (hO.mem_nhds ⟨ht, hx⟩)).hasFDerivAt
    have hline : ∀ z : E, HasDerivAt (fun s : ℝ => (s, z)) ((1 : ℝ), (0 : E)) t := fun z =>
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t z)
    have htime := hGd.comp_hasDerivAt t (hline x)
    have hG' : ∀ z ∈ U, fderiv ℝ G (t, z) ((1 : ℝ), (0 : E)) = iteratedFDeriv ℝ k (f' t) z := by
      intro z hz
      exact ((((hsm.differentiableOn (by simp) _ ⟨ht, hz⟩).differentiableAt
        (hO.mem_nhds ⟨ht, hz⟩)).hasFDerivAt).comp_hasDerivAt t (hline z)).unique (hdk t ht z hz)
    have hsp : fderiv ℝ (iteratedFDeriv ℝ k (f' t)) x =
        P (fderiv ℝ (fderiv ℝ G) (t, x) ((1 : ℝ), (0 : E))) := by
      have h1 := (((hGd.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : E)) (t, x))).comp x
        (hasFDerivAt_prodMk_right t x)).congr_of_eventuallyEq
          (eventually_of_mem (hU.mem_nhds hx) fun z hz => (hG' z hz).symm)).fderiv
      rw [h1]
      have hsymm : IsSymmSndFDerivAt ℝ G (t, x) :=
        ((hsm.contDiffAt (hO.mem_nhds ⟨ht, hx⟩)).of_le (m := 2)
          (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp)
      ext v
      simp [P, hsymm.eq (0, v)]
    have h2 := ((L.toContinuousLinearEquiv.toContinuousLinearMap.comp P).hasFDerivAt).comp_hasDerivAt
      t htime
    have h2' : HasDerivAt (fun s => L (P (fderiv ℝ G (s, x))))
        (iteratedFDeriv ℝ (k + 1) (f' t) x) t := by
      refine h2.congr_deriv ?_
      show L (P _) = _
      rw [← hsp]
      rfl
    exact h2'.congr_of_eventuallyEq
      (eventually_of_mem (hI.mem_nhds ht) fun s hs => heq (show (s, x) ∈ I ×ˢ U from ⟨hs, hx⟩))

end Time

end SmoothLimit
