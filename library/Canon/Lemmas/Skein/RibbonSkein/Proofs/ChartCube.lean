/-
Oriented cubes in a chart of a manifold as maps of space into the chart.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Pullback
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Skein.CompressInterval
import Canon.Skein.Module.RibbonCoefficients

/-!
# Oriented cubes in a chart

An oriented coordinate cube of a manifold that lies in the image of a chart of space is, near the
closed cube, an embedding of space into the domain of the chart followed by the chart.

## Main results

* `RibbonSkein.exists_chartCube`: the embedding of space.
-/

open Set Filter Function RibbonGraphB RibbonGraphB.Exists
open LatticeConjectures.Skein
open scoped ContDiff Manifold Topology

noncomputable section

namespace RibbonSkein

/-- Every open set that contains the closed cube contains the image of an embedding of space with
positive Jacobian that is the identity near the cube. -/
theorem exists_squeeze_nhds_cube {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O)
    (hcO : Icc (0 : ℝ × ℝ × ℝ) 1 ⊆ O) :
    ∃ κ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ κ ∧ Injective κ ∧
      (∀ x, 0 < det3 (fderiv ℝ κ x (1, 0, 0)) (fderiv ℝ κ x (0, 1, 0)) (fderiv ℝ κ x (0, 0, 1))) ∧
      (∀ x, κ x ∈ O) ∧ ∀ᶠ x in 𝓝ˢ (Icc 0 1), κ x = x := by
  obtain ⟨δ, hδ, hδO⟩ := isCompact_Icc.exists_cthickening_subset_open hO hcO
  obtain ⟨f, hf, hfd, hfm, hfi⟩ := _root_.Skein.Bigon.exists_compressLineIcc
    (l := -δ) (lo := -(δ / 2)) (hi := 1 + δ / 2) (r := 1 + δ) (by linarith) (by linarith)
    (by linarith)
  refine ⟨fun p => (f p.1, f p.2.1, f p.2.2), by fun_prop, fun p q h => ?_, fun p => ?_,
    fun p => hδO ?_, ?_⟩
  · have hi := (strictMono_of_deriv_pos hfd).injective
    obtain ⟨h0, h12⟩ := Prod.mk.inj h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h12
    exact Prod.ext (hi h0) (Prod.ext (hi h1) (hi h2))
  · have k : ∀ t, HasDerivAt f (deriv f t) t := fun t => (hf.differentiable (by simp) t).hasDerivAt
    have q0 := HasDerivAt.comp_hasFDerivAt (f := fun q : ℝ × ℝ × ℝ => q.1) p (k p.1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt
    have q1 := HasDerivAt.comp_hasFDerivAt (f := fun q : ℝ × ℝ × ℝ => q.2.1) p (k p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    have q2 := HasDerivAt.comp_hasFDerivAt (f := fun q : ℝ × ℝ × ℝ => q.2.2) p (k p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    have H : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (f p.1, f p.2.1, f p.2.2)) _ p :=
      q0.prodMk (q1.prodMk q2)
    have h0 := hfd p.1
    have h1 := hfd p.2.1
    have h2 := hfd p.2.2
    rw [H.fderiv]
    simp [det3]
    positivity
  · let m : ℝ → ℝ := fun t => max 0 (min 1 t)
    have hm : ∀ t, 0 ≤ m t ∧ m t ≤ 1 := fun t =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have key : ∀ t ∈ Ioo (-δ) (1 + δ), |t - m t| ≤ δ := fun t ht => by
      rcases le_total t 1 with h | h
      · rcases le_total 0 t with h' | h'
        · simp [m, min_eq_right h, max_eq_right h', hδ.le]
        · simp only [m, min_eq_right h, max_eq_left h', abs_le]
          constructor <;> linarith [ht.1]
      · simp only [m, min_eq_left h, max_eq_right (zero_le_one (α := ℝ)), abs_le]
        constructor <;> linarith [ht.2]
    refine Metric.mem_cthickening_of_dist_le _ (m (f p.1), m (f p.2.1), m (f p.2.2)) _ _
      ⟨⟨(hm _).1, (hm _).1, (hm _).1⟩, (hm _).2, (hm _).2, (hm _).2⟩ ?_
    simp only [Prod.dist_eq, Real.dist_eq, max_le_iff]
    exact ⟨key _ (hfm _), key _ (hfm _), key _ (hfm _)⟩
  · have hU : IsOpen {p : ℝ × ℝ × ℝ | p.1 ∈ Ioo (-(δ / 2)) (1 + δ / 2) ∧
        p.2.1 ∈ Ioo (-(δ / 2)) (1 + δ / 2) ∧ p.2.2 ∈ Ioo (-(δ / 2)) (1 + δ / 2)} :=
      (isOpen_Ioo.preimage continuous_fst).inter
        ((isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).inter
          (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)))
    filter_upwards [hU.mem_nhdsSet.2 fun p (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) => by
      obtain ⟨⟨a, b, c⟩, a', b', c'⟩ := hp
      simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at a b c a' b' c'
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith] with p hp
    obtain ⟨h0, h1, h2⟩ := hp
    exact Prod.ext (hfi _ (Ioo_subset_Icc_self h0))
      (Prod.ext (hfi _ (Ioo_subset_Icc_self h1)) (hfi _ (Ioo_subset_Icc_self h2)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {ψ β : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)}

/-- **An oriented cube in the image of a chart** is, near the closed cube, an embedding of space
into the domain of the chart, followed by the chart. -/
theorem exists_chartCube (hψ : IsSpaceChart o ψ N) (hβ : IsOrientedCube o β)
    (hβN : β '' Icc 0 1 ⊆ ψ '' N) :
    ∃ τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ τ ∧ Injective τ ∧
      (∀ x, 0 < det3 (fderiv ℝ τ x (1, 0, 0)) (fderiv ℝ τ x (0, 1, 0)) (fderiv ℝ τ x (0, 0, 1))) ∧
      (∀ x, τ x ∈ N) ∧ ∀ᶠ x in 𝓝ˢ (Icc 0 1), ψ (τ x) = β x := by
  obtain ⟨hsm, hor, hinj⟩ := hβ
  obtain ⟨hopen, hinv⟩ := hψ.inverse
  obtain ⟨O₀, hO₀, hcO₀, hinj₀⟩ := hinj.exists_isOpen_superset isCompact_Icc
    (fun x _ => hsm.continuous.continuousAt) fun x _ => by
      refine IsLocalDiffeomorphAt.exists_injOn (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
        (by simp) BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hsm y) ?_)
      obtain ⟨L, hL, -⟩ := hor x
      rw [show ⇑(mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I β x) = ⇑L from funext fun v => (hL v).symm]
      exact L.bijective
  obtain ⟨κ, hκ, hκi, hκd, hκO, hκid⟩ := exists_squeeze_nhds_cube
    (hO₀.inter (hopen.preimage hsm.continuous))
    fun x hx => ⟨hcO₀ hx, hβN (mem_image_of_mem β hx)⟩
  have hmem : ∀ x, β (κ x) ∈ ψ '' N := fun x => (hκO x).2
  have hτ : ContDiff ℝ ∞ (fun x => invFunOn ψ N (β (κ x))) :=
    contMDiff_iff_contDiff.1 (hinv.comp_contMDiff (hsm.comp hκ.contMDiff) hmem)
  refine ⟨fun x => invFunOn ψ N (β (κ x)), hτ, fun x y h => ?_, fun x => ?_,
    fun x => invFunOn_mem (hmem x), ?_⟩
  · refine hκi (hinj₀ (hκO x).1 (hκO y).1 ?_)
    rw [← invFunOn_eq (hmem x), ← invFunOn_eq (hmem y)]
    exact congrArg ψ h
  · obtain ⟨q, hq, hqx⟩ := hmem x
    have h1 := hψ.preservesAt_inverse hq
    have h2 := (hinv.contMDiffAt (hopen.mem_nhds (mem_image_of_mem ψ hq))).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    rw [hqx] at h1 h2
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) κ x :=
      (hκ.differentiable (by simp) x).mdifferentiableAt
    exact det3_fderiv_pos_of_preservesAt_space (h1.comp (f := β ∘ κ)
      ((hor (κ x)).comp (preservesAt_space_of_det3_pos (hκd x))
        ((hsm _).mdifferentiableAt (by simp)) hd) h2
      (((hsm _).mdifferentiableAt (by simp)).comp x hd))
  · filter_upwards [hκid] with x hx
    rw [invFunOn_eq (hmem x), hx]

end RibbonSkein

end
