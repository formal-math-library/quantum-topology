/-
Circles on a surface moved into general position off a closed set where they are transverse.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.ISO.BandField
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.Lemmas.FloerAnalysis.ISO.Transversal
import Canon.Lemmas.Manifold.SmoothFlow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# General position relative to a closed set

Disjoint circles that cross finitely many others transversally in a closed set `K` cross them
transversally everywhere after an isotopy whose support is compact and misses `K`: in band
coordinates they are pushed by a small multiple of a function that is one near the crossings
that are not transverse and vanishes near `K`.

## Main results

* `Sutured.exists_bandPush`: functions on disjoint bands push the points along the second
  coordinate by an isotopy.
* `Sutured.eventually_transverse_graph`: transversality to a graph in a band is open.
* `Sutured.exists_transversalIsotopy_off`: the circles in general position.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff ComplexConjugate Real
open FloerAnalysis FloerAnalysis.Isotopy

noncomputable section

namespace Sutured

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

omit [RiemannSurface S] in
/-- Every angle has a representative in `[0, 2π]` with the same band point. -/
theorem exists_Icc_band_eq {G : ℝ × ℝ → S} (hG : IsBand G) (θ : ℝ) :
    ∃ θ' ∈ Icc 0 (2 * π), ∀ y, G (θ', y) = G (θ, y) ∧
      ∀ (F : ℝ → ℝ), Periodic F (2 * π) → F θ' = F θ := by
  obtain ⟨m, hm, -⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos θ (0 : ℝ)
  rw [zero_add, zsmul_eq_mul] at hm
  refine ⟨θ - m * (2 * π), Ico_subset_Icc_self hm, fun y => ⟨?_, fun F hF => ?_⟩⟩
  · conv_rhs => rw [show θ = (θ - m * (2 * π)) + m * (2 * π) by ring]
    exact (hG.periodic_int m _ y).symm
  · exact hF.sub_int_mul_eq m

/-- **Pushing along bands.**  A function on each of finitely many disjoint bands that vanishes
near the edges gives an isotopy, supported over the closures of the sets where the functions are
not zero, that moves a point at time `σ ∈ [0, 1]` by `σ * a` along the second coordinate if the
function is `a` on the way. -/
theorem exists_bandPush [SigmaCompactSpace S] {n : Type*} [Fintype n] {G : n → ℝ × ℝ → S}
    (hG : ∀ i, IsBand (G i))
    (hsame : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j)
    {f : n → ℝ × ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hfp : ∀ i s t, f i (s + 2 * π, t) = f i (s, t)) {r : ℝ} (hr : r < 1)
    (hf0 : ∀ i q, r ≤ |q.2| → f i q = 0) :
    ∃ Φ : AmbientIsotopy 𝓘(ℝ, ℂ)
        (⋃ i, G i '' ((Icc 0 (2 * π) ×ˢ Icc (-r) r) ∩ closure {q | f i q ≠ 0}))ᶜ,
      ∀ i θ y a, (∀ t ∈ Ioo (-1 : ℝ) 2, |y + t * a| < 1 ∧ f i (θ, y + t * a) = a) →
        ∀ σ ∈ Icc (0 : ℝ) 1, Φ.map σ (G i (θ, y)) = G i (θ, y + σ * a) := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  set C : n → Set S := fun i =>
    G i '' ((Icc 0 (2 * π) ×ˢ Icc (-r) r) ∩ closure {q | f i q ≠ 0}) with hC
  have hCc : ∀ i, IsCompact (C i) := fun i =>
    ((isCompact_Icc.prod isCompact_Icc).inter_right isClosed_closure).image
      (hG i).contMDiff.continuous
  let Y : n → S → ℂ := fun i x =>
    if h : ∃ q : ℝ × ℝ, |q.2| < 1 ∧ G i q = x then
      f i h.choose • bandDeriv (G i) h.choose (0, 1) else 0
  have hYeq : ∀ i (q : ℝ × ℝ), |q.2| < 1 →
      Y i (G i q) = f i q • bandDeriv (G i) q (0, 1) := by
    intro i q hq
    have h : ∃ q' : ℝ × ℝ, |q'.2| < 1 ∧ G i q' = G i q := ⟨q, hq, rfl⟩
    show dite _ _ _ = _
    rw [dif_pos h]
    obtain ⟨h1, h2⟩ := h.choose_spec
    generalize h.choose = q' at h1 h2
    rw [(hG i).bandDeriv_eq_of_apply_eq h1 hq h2]
    obtain ⟨h3, k, hk⟩ := (hG i).injective q' q h1 hq h2
    congr 1
    rw [show q' = (q.1 + k * (2 * π), q.2) from Prod.ext (by simp only; linarith) h3]
    exact (show Periodic (fun u => f i (u, q.2)) (2 * π) from fun u => hfp i u q.2).int_mul k q.1
  have hYout : ∀ i x, (∀ q : ℝ × ℝ, |q.2| < 1 → G i q ≠ x) → Y i x = (0 : ℂ) := fun i x hx =>
    dif_neg fun ⟨q, hq, he⟩ => hx q hq he
  have hYC : ∀ i x, x ∉ C i → Y i x = (0 : ℂ) := by
    intro i x hx
    by_cases hin : ∃ q : ℝ × ℝ, |q.2| < 1 ∧ G i q = x
    · obtain ⟨q, hq, rfl⟩ := hin
      rw [hYeq i q hq]
      obtain ⟨θ', hθ', he⟩ := exists_Icc_band_eq (hG i) q.1
      obtain ⟨he1, he2⟩ := he q.2
      rw [← he2 (fun u => f i (u, q.2)) fun u => hfp i u q.2]
      by_contra h0
      have hne : f i (θ', q.2) ≠ 0 := fun h => h0 (by simp [h])
      exact hx ⟨(θ', q.2), ⟨⟨hθ', abs_le.1 (le_of_not_ge fun h => hne (hf0 i _ h))⟩,
        subset_closure hne⟩, he1⟩
    · exact hYout i x fun q hq he => hin ⟨q, hq, he⟩
  have hYs : ∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      fun x => (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, ℂ) S) := by
    intro i x
    by_cases hx : x ∈ C i
    swap
    · exact ((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℂ) : S → Type _)) x
        ).congr_of_eventuallyEq (eventually_of_mem ((hCc i).isClosed.isOpen_compl.mem_nhds hx)
          fun y hy => by simp [hYC i y hy]; rfl)
    obtain ⟨p, ⟨⟨-, hp⟩, -⟩, rfl⟩ := hx
    have hp1 : |p.2| < 1 := (abs_le.2 hp).trans_lt hr
    have hloc := (hG i).isLocalDiffeomorphAt p hp1
    have hsrc := hloc.localInverse_mem_source
    have hval : hloc.localInverse (G i p) = p :=
      hloc.localInverse_left_inv hloc.localInverse_mem_target
    have hinv : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ hloc.localInverse (G i p) :=
      hloc.localInverse_contMDiffOn.contMDiffAt (hloc.localInverse_open_source.mem_nhds hsrc)
    have hsec : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
        fun q : ℝ × ℝ => (⟨q, ((0 : ℝ), f i q)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
      contMDiff_vectorSpace_iff_contDiff.2 (contDiff_const.prodMk (hf i))
    refine ((((hG i).contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp hsec).contMDiffAt.comp
      (G i p) hinv).congr_of_eventuallyEq ?_
    filter_upwards [hloc.localInverse_open_source.mem_nhds hsrc,
      (continuous_abs.continuousAt.comp (continuous_snd.continuousAt.comp
        hinv.continuousAt)).eventually_lt continuousAt_const (by simpa [hval] using hp1)]
      with y hy hy1
    have he : G i (hloc.localInverse y) = y := hloc.localInverse_right_inv hy
    refine Bundle.TotalSpace.ext he.symm (heq_of_eq ?_)
    conv_lhs => rw [← he]
    rw [hYeq i _ hy1, ← map_smul]
    show bandDeriv (G i) _ _ = bandDeriv (G i) _ _
    simp
  let Z : ∀ x : S, TangentSpace 𝓘(ℝ, ℂ) x := fun x => (∑ i, Y i x : ℂ)
  have hZs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      fun x => (⟨x, Z x⟩ : TangentBundle 𝓘(ℝ, ℂ) S) :=
    ContMDiff.sum_section fun i _ => hYs i
  have hZC : ∀ x, x ∉ ⋃ i, C i → Z x = (0 : ℂ) := fun x hx =>
    Finset.sum_eq_zero fun i _ => hYC i x fun h => hx (mem_iUnion.2 ⟨i, h⟩)
  obtain ⟨Θ, hΘ, h0, hint, hadd, hfix, -, huniq⟩ := Manifold.exists_contMDiff_flow hZs
    (isCompact_iUnion hCc) (fun x _ => BoundarylessManifold.isInteriorPoint) hZC
  have hneg : ∀ t x, Θ (-t) (Θ t x) = x ∧ Θ t (Θ (-t) x) = x := fun t x =>
    ⟨by rw [← hadd, neg_add_cancel, h0], by rw [← hadd, add_neg_cancel, h0]⟩
  let D : ℝ → S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S := fun t =>
    { toFun := Θ t
      invFun := Θ (-t)
      left_inv := fun x => (hneg t x).1
      right_inv := fun x => (hneg t x).2
      contMDiff_toFun := hΘ.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hΘ.comp (contMDiff_const.prodMk contMDiff_id) }
  refine ⟨⟨D, hΘ, hΘ.comp ((contMDiff_fst.neg).prodMk contMDiff_snd), h0,
    fun t x hx => hfix t x hx⟩, fun i θ y a ha σ hσ => ?_⟩
  have hc : IsMIntegralCurveOn (fun t => G i (θ, y + t * a)) Z (Ioo (-1 : ℝ) 2) := by
    intro t ht
    refine HasMFDerivAt.hasMFDerivWithinAt ?_
    have hq : HasDerivAt (fun t : ℝ => (θ, y + t * a)) ((0 : ℝ), a) t :=
      (hasDerivAt_const t θ).prodMk (by simpa using ((hasDerivAt_id t).mul_const a).const_add y)
    refine (((hG i).contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      hq.hasFDerivAt.hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    show bandDeriv (G i) (θ, y + t * a) ((1 : ℝ) • ((0 : ℝ), a)) =
      (1 : ℝ) • Z (G i (θ, y + t * a))
    rw [one_smul, one_smul, show Z (G i (θ, y + t * a)) = Y i (G i (θ, y + t * a)) from
      Finset.sum_eq_single i (fun j _ hji => hYout j _ fun q hq he =>
        hji (hsame j i q _ hq (ha t ht).1 he)) fun h => absurd (Finset.mem_univ i) h,
      hYeq i _ (ha t ht).1, (ha t ht).2, ← map_smul]
    simp
  have := huniq _ (-1) 2 ⟨by norm_num, by norm_num⟩ hc σ
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  simp only [zero_mul, add_zero] at this
  exact this.symm

/-- Transversality of a curve to the graph of a small multiple of a function in a band is open in
the multiple, the time and the angle. -/
theorem eventually_transverse_graph {G : ℝ × ℝ → S} (hG : IsBand G) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) {α : ℝ → S} (hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ α) {σ θ : ℝ}
    (h : α σ = G (θ, 0) →
      signedArea (curveVelocity α σ) (curveVelocity (fun u => G (u, (0 : ℝ))) θ) ≠ 0) :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, σ, θ), α p.2.1 = G (p.2.2, p.1 * χ p.2.2) →
      signedArea (curveVelocity α p.2.1)
        (curveVelocity (fun u => G (u, p.1 * χ u)) p.2.2) ≠ 0 := by
  have hσ : Continuous fun p : ℝ × ℝ × ℝ => p.2.1 := continuous_fst.comp continuous_snd
  have hθ : Continuous fun p : ℝ × ℝ × ℝ => p.2.2 := continuous_snd.comp continuous_snd
  have hgr : Continuous fun p : ℝ × ℝ × ℝ => ((p.2.2, p.1 * χ p.2.2) : ℝ × ℝ) :=
    hθ.prodMk (continuous_fst.mul (hχ.continuous.comp hθ))
  by_cases heq : α σ = G (θ, 0)
  swap
  · refine (((isClosed_eq (hα.continuous.comp hσ)
      (hG.contMDiff.continuous.comp hgr)).isOpen_compl).eventually_mem ?_).mono
      fun p hp h' => absurd h' hp
    simpa using heq
  obtain ⟨Q, hQ, hQσ, hev, -⟩ := hG.exists_lift (g := fun _ => (0 : ℝ)) (fun _ => rfl) hα
    (q := (θ, 0)) (by simp) heq.symm
  have hQ1 : ∀ᶠ s in 𝓝 σ, HasDerivAt Q (deriv Q s) s :=
    ((hQ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono fun s hs =>
      (hs.differentiableAt (by simp)).hasDerivAt
  have hne : (deriv Q σ).2 ≠ 0 := fun h0 => h heq (by
    rw [hG.curveVelocity_eq hQ1.self_of_nhds hev,
      hG.curveVelocity_eq (γ := fun u => G (u, (0 : ℝ))) (q := fun u => (u, (0 : ℝ)))
        (v := ((1 : ℝ), (0 : ℝ))) ((hasDerivAt_id θ).prodMk
        (hasDerivAt_const θ (0 : ℝ))) EventuallyEq.rfl, hQσ, signedArea_map]
    simp [h0])
  have hdQ : ContinuousAt (deriv Q) σ := by
    rw [show deriv Q = fun s => fderiv ℝ Q s (1 : ℝ) from
      funext fun s => fderiv_apply_one_eq_deriv.symm]
    exact ((hQ.continuousAt_fderiv (by simp)).clm_apply continuousAt_const)
  have hd : Continuous (deriv χ) := hχ.continuous_deriv (by simp)
  have hQc : ContinuousAt (fun p : ℝ × ℝ × ℝ => Q p.2.1) (0, σ, θ) :=
    ContinuousAt.comp (g := Q) hQ.continuousAt hσ.continuousAt
  have hexpr : ContinuousAt (fun p : ℝ × ℝ × ℝ => (deriv Q p.2.1).1 * (p.1 * deriv χ p.2.2) -
      (deriv Q p.2.1).2 * 1) (0, σ, θ) := by
    have hu : ContinuousAt (fun p : ℝ × ℝ × ℝ => deriv Q p.2.1) (0, σ, θ) :=
      ContinuousAt.comp (g := deriv Q) hdQ hσ.continuousAt
    exact ((continuous_fst.continuousAt.comp hu).mul
      (continuous_fst.mul (hd.comp hθ)).continuousAt).sub
      ((continuous_snd.continuousAt.comp hu).mul continuousAt_const)
  filter_upwards [hσ.continuousAt.eventually (hQ1.and hev.eventuallyEq_nhds),
    (continuous_abs.continuousAt.comp (continuous_snd.continuousAt.comp hQc)).eventually_lt
      continuousAt_const (show |(Q σ).2| < 1 by simp [hQσ]),
    (continuous_abs.continuousAt.comp (continuous_snd.continuousAt.comp
      hgr.continuousAt)).eventually_lt (continuousAt_const (y := (1 : ℝ))) (by simp),
    (continuous_abs.continuousAt.comp ((continuous_fst.continuousAt.comp hQc).sub
      hθ.continuousAt)).eventually_lt continuousAt_const
      (show |(Q σ).1 - θ| < 2 * π by simp [hQσ, Real.pi_pos]),
    hexpr.eventually_ne (show _ ≠ (0 : ℝ) by simp [hne])] with p ⟨hp1, hp2⟩ hp3 hp4 hp5 hp6 hp
  refine hG.signedArea_curveVelocity_ne_zero hp1
    ((hasDerivAt_id p.2.2).prodMk
      (((hχ.differentiable (by simp)) p.2.2).hasDerivAt.const_mul p.1)) hp2
    EventuallyEq.rfl ?_ hp3 hp6
  exact hG.eq_of_abs_lt hp3 hp4 (hp2.self_of_nhds.symm.trans hp) hp5

/-- **General position relative to a closed set.**  Disjoint circles that cross finitely many
given ones transversally in a closed set are carried by an isotopy whose support is compact and
misses the set to circles that cross them transversally everywhere. -/
theorem exists_transversalIsotopy_off [SigmaCompactSpace S] {m n : ℕ} {A : Fin m → Circle → S}
    {B : Fin n → Circle → S}
    (hA : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (A i))
    (hB : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (B j))
    (hBd : Pairwise fun i j => Disjoint (range (B i)) (range (B j)))
    {K : Set S} (hK : IsClosed K)
    (hAK : ∀ i j s t, A i s = B j t → A i s ∈ K →
      (conj (HeegaardFloer.velocity (A i) s) * HeegaardFloer.velocity (B j) t).im ≠ 0) :
    ∃ L : Set S, IsCompact L ∧ Disjoint L K ∧ ∃ Φ : AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ, ∀ i j s t,
      A i s = (Φ.map 1 ∘ B j) t →
        (conj (HeegaardFloer.velocity (A i) s) *
          HeegaardFloer.velocity (Φ.map 1 ∘ B j) t).im ≠ 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  have hfam := Diag.isCurveFamily_of_isSmoothEmbedding hB hBd
  set α : Fin m → ℝ → S := fun i σ => A i (Circle.exp σ)
  have hα : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (α i) := fun i =>
    (hA i).contMDiff.comp contMDiff_circleExp
  set β : Fin n → ℝ → S := fun j θ => B j (Circle.exp θ)
  have hβ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (β j) := fun j =>
    (hB j).contMDiff.comp contMDiff_circleExp
  have hvel : ∀ {c : Circle → S}, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c → ∀ θ : ℝ,
      curveVelocity (fun u => c (Circle.exp u)) θ = HeegaardFloer.velocity c (Circle.exp θ) :=
    fun hc θ => RegionIndex.curveVelocity_comp_exp
      ((hc.comp contMDiff_circleExp).of_le (by simp)) θ
  have harea : ∀ u v : ℂ, signedArea u v = (conj u * v).im := fun u v => by
    simp [signedArea, Complex.mul_im]
    ring
  obtain ⟨G, hG, hG0, -, hsame⟩ := Isotopy.exists_isBand hβ
    (fun j θ => by simp only [β, Circle.periodic_exp θ])
    (fun j θ => by rw [hvel (hB j).contMDiff]; exact hfam.velocity_ne_zero j _)
    (fun j s t hst => by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hfam.injective j hst)
      exact ⟨k, by linarith⟩)
    (fun i j hij => by
      show Disjoint (range (B i ∘ Circle.exp)) (range (B j ∘ Circle.exp))
      rw [Circle.exp_surjective.range_comp, Circle.exp_surjective.range_comp]
      exact hBd hij)
    isClosed_empty fun j => disjoint_empty _
  have hvel0 : ∀ j θ, curveVelocity (fun u => G j (u, (0 : ℝ))) θ =
      HeegaardFloer.velocity (B j) (Circle.exp θ) := fun j θ => by
    rw [show (fun u => G j (u, (0 : ℝ))) = β j from funext (hG0 j)]
    exact hvel (hB j).contMDiff θ
  -- the crossings that are not transverse
  set Z : Fin m → Fin n → Set (ℝ × ℝ) := fun i j =>
    {p | α i p.1 = G j (p.2, 0) ∧
      signedArea (curveVelocity (α i) p.1) (curveVelocity (fun u => G j (u, (0 : ℝ))) p.2) = 0}
  set Q : Set (ℝ × ℝ) := Icc 0 (2 * π) ×ˢ Icc 0 (2 * π)
  have hZ : ∀ i j, IsClosed (Z i j) := fun i j => isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2
    fun p hp => by
      have h := (show Continuous fun x : ℝ × ℝ => ((0 : ℝ), x) from
        continuous_const.prodMk continuous_id).continuousAt.eventually
        (eventually_transverse_graph (hG j) (χ := fun _ => (0 : ℝ)) contDiff_const (hα i)
          (σ := p.1) (θ := p.2) fun he h0 => hp ⟨he, h0⟩)
      filter_upwards [h] with x hx hxZ
      exact hx (by simpa using hxZ.1) (by simpa using hxZ.2)
  set Bad : Set S := ⋃ i, ⋃ j, (fun p : ℝ × ℝ => G j (p.2, 0)) '' (Q ∩ Z i j)
  have hBad : IsCompact Bad := isCompact_iUnion fun i => isCompact_iUnion fun j =>
    ((isCompact_Icc.prod isCompact_Icc).inter_right (hZ i j)).image
      ((hG j).contMDiff.continuous.comp (continuous_snd.prodMk continuous_const))
  have hBadK : Bad ⊆ Kᶜ := fun x hx hxK => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨j, p, ⟨-, he, h0⟩, rfl⟩ := mem_iUnion.1 hi
    refine hAK i j (Circle.exp p.1) (Circle.exp p.2) (he.trans (hG0 j p.2))
      (he.symm ▸ hxK : α i p.1 ∈ K) ?_
    rwa [← harea, ← hvel (hA i).contMDiff, ← hvel0]
  obtain ⟨C, hC, hBadC, hCK⟩ := exists_compact_between hBad hK.isOpen_compl hBadK
  obtain ⟨φ, hφ1, hφ0, hφr⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℂ) hBad.isClosed hBadC
  set χ : Fin n → ℝ → ℝ := fun j θ => φ (G j (θ, 0))
  have hχ : ∀ j, ContDiff ℝ ∞ (χ j) := fun j => contMDiff_iff_contDiff.1
    (φ.contMDiff.comp ((hG j).contMDiff.comp (contDiff_id.prodMk contDiff_const).contMDiff))
  have hχp : ∀ j, Periodic (χ j) (2 * π) := fun j θ => by simp only [χ, (hG j).periodic]
  -- a thin neighbourhood of the support that misses `K`
  set Kθ : Fin n → Set ℝ := fun j => Icc 0 (2 * π) ∩ (fun θ => G j (θ, 0)) ⁻¹' C
  have hKθ : ∀ j, IsCompact (Kθ j) := fun j => isCompact_Icc.inter_right
    (hC.isClosed.preimage ((hG j).contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const)))
  have hthin : ∀ᶠ y : ℝ in 𝓝 0, ∀ j, ∀ θ ∈ Kθ j, G j (θ, y) ∉ K := eventually_all.2 fun j =>
    (hKθ j).eventually_forall_of_forall_eventually fun θ hθ =>
      ((hG j).contMDiff.continuous.comp
        (continuous_snd.prodMk continuous_fst)).continuousAt (x := ((0 : ℝ), θ))
        |>.preimage_mem_nhds (hK.isOpen_compl.mem_nhds (show G j (θ, 0) ∈ Kᶜ from hCK hθ.2))
  obtain ⟨e, he, hthin'⟩ := Metric.eventually_nhds_iff.1 hthin
  set δ := min (e / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos he) (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  set ρ : ℝ → ℝ := fun y => Real.smoothTransition ((δ ^ 2 - y ^ 2) / (3 * δ ^ 2 / 4))
  have hρ : ContDiff ℝ ∞ ρ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
  have hρ0 : ∀ y, δ ≤ |y| → ρ y = 0 := fun y hy => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs y]) (by positivity))
  have hρ1 : ∀ y, |y| ≤ δ / 2 → ρ y = 1 := fun y hy => Real.smoothTransition.one_of_one_le
    ((one_le_div (by positivity)).2 (by nlinarith [sq_abs y, abs_nonneg y]))
  -- a small generic multiple
  set W : Fin n → Set ℝ := fun j => interior {θ | χ j θ = 1}
  have hfar : ∀ᶠ c : ℝ in 𝓝 0, ∀ i j, ∀ p ∈ Icc 0 (2 * π) ×ˢ (Icc 0 (2 * π) \ W j),
      α i p.1 = G j (p.2, c * χ j p.2) →
        signedArea (curveVelocity (α i) p.1)
          (curveVelocity (fun u => G j (u, c * χ j u)) p.2) ≠ 0 :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      (isCompact_Icc.prod
        (isCompact_Icc.diff isOpen_interior)).eventually_forall_of_forall_eventually
        fun p hp => eventually_transverse_graph (hG j) (hχ j) (hα i) (σ := p.1) (θ := p.2)
          fun he h0 => hp.2.2 <| mem_interior_iff_mem_nhds.2 <|
            ((hG j).contMDiff.continuous.comp
              (continuous_id.prodMk continuous_const)).continuousAt.eventually
              (hφ1.filter_mono (nhds_le_nhdsSet (show G j (p.2, 0) ∈ Bad from mem_iUnion₂.2
                ⟨i, j, p, ⟨⟨hp.1, hp.2.1⟩, he, h0⟩, rfl⟩)))
  obtain ⟨e', he', hfar'⟩ := Metric.eventually_nhds_iff.1 hfar
  have hae := eventually_all.2 fun i => eventually_all.2 fun j =>
    (hG j).ae_transverse_graph_add (g := fun _ => (0 : ℝ)) contDiff_const (fun _ => rfl) (hα i)
  obtain ⟨c, hct, hc⟩ := (Ioo_infinite (show -(min e' (δ / 4)) < min e' (δ / 4) by
    linarith [lt_min he' (show (0 : ℝ) < δ / 4 by linarith)])).nonempty.elim fun x hx =>
      (MeasureTheory.Measure.dense_of_ae hae).exists_mem_open isOpen_Ioo ⟨x, hx⟩
  have hce : |c| < e' := (abs_lt.2 hc).trans_le (min_le_left _ _)
  have hcδ : |c| < δ / 4 := (abs_lt.2 hc).trans_le (min_le_right _ _)
  have hcχ : ∀ j θ, |c * χ j θ| ≤ |c| := fun j θ => by
    rw [abs_mul, abs_of_nonneg (hφr _).1]
    exact mul_le_of_le_one_right (abs_nonneg c) (hφr _).2
  -- the push
  obtain ⟨Φ, hΦ⟩ := exists_bandPush hG hsame (f := fun j q => c * χ j q.1 * ρ q.2)
    (fun j => (contDiff_const.mul ((hχ j).comp contDiff_fst)).mul (hρ.comp contDiff_snd))
    (fun j s t => by simp only [hχp j s]) hδ1 (fun j q hq => by simp [hρ0 _ hq])
  set L : Set S := ⋃ j, G j '' (Kθ j ×ˢ Icc (-δ) δ)
  have hL : IsCompact L := isCompact_iUnion fun j =>
    ((hKθ j).prod isCompact_Icc).image (hG j).contMDiff.continuous
  refine ⟨L, hL, disjoint_left.2 fun x hx hxK => ?_,
    Φ.restrict (compl_subset_compl.2 (iUnion_mono fun j => image_mono ?_)), ?_⟩
  · obtain ⟨j, ⟨θ, y⟩, ⟨hθ, hy⟩, rfl⟩ := mem_iUnion.1 hx
    exact hthin' (show dist y 0 < e by
      rw [Real.dist_0_eq_abs]
      linarith [abs_le.2 hy, min_le_left (e / 2) (1 / 2)]) j θ hθ hxK
  · rintro ⟨θ, y⟩ ⟨⟨hθ, hy⟩, hcl⟩
    have hsupp : closure {q : ℝ × ℝ | c * χ j q.1 * ρ q.2 ≠ 0} ⊆
        (fun q : ℝ × ℝ => G j (q.1, 0)) ⁻¹' C :=
      closure_minimal (fun q hq => by_contra fun hqC => hq (by simp [χ, hφ0 _ hqC]))
        (hC.isClosed.preimage ((hG j).contMDiff.continuous.comp
          (continuous_fst.prodMk continuous_const)))
    exact ⟨⟨hθ, hsupp hcl⟩, hy⟩
  intro i j s t hst
  have hmove : ∀ θ, Φ.map 1 (G j (θ, 0)) = G j (θ, c * χ j θ) := fun θ => by
    rw [hΦ j θ 0 (c * χ j θ) (fun u hu => ?_) 1 (right_mem_Icc.2 zero_le_one), one_mul, zero_add]
    have h1 : |u * (c * χ j θ)| ≤ δ / 2 := by
      rw [abs_mul]
      nlinarith [abs_le.2 (show -2 ≤ u ∧ u ≤ 2 from ⟨by linarith [hu.1], hu.2.le⟩), hcχ j θ,
        abs_nonneg (c * χ j θ), abs_nonneg u]
    rw [zero_add]
    exact ⟨by linarith, by simp only [hρ1 _ h1, mul_one]⟩
  have hper2 : ∀ (x : Circle), ∃ θ ∈ Icc 0 (2 * π), Circle.exp θ = x := fun x => by
    obtain ⟨u, rfl⟩ := Circle.exp_surjective x
    obtain ⟨θ, hθ, he⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos u
    exact ⟨θ, Ico_subset_Icc_self hθ, he.symm⟩
  obtain ⟨σ, hσ, rfl⟩ := hper2 s
  obtain ⟨θ, hθ, rfl⟩ := hper2 t
  have hcurve : (fun u => (Φ.map 1 ∘ B j) (Circle.exp u)) = fun u => G j (u, c * χ j u) :=
    funext fun u => by rw [← hmove u, hG0]; rfl
  show (conj (HeegaardFloer.velocity (A i) (Circle.exp σ)) *
    HeegaardFloer.velocity (Φ.map 1 ∘ B j) (Circle.exp θ)).im ≠ 0
  have hst' : α i σ = G j (θ, c * χ j θ) := hst.trans (congrFun hcurve θ)
  rw [← harea, ← hvel (hA i).contMDiff, ← hvel ((hB j).diffeomorph_comp (Φ.map 1)).contMDiff,
    hcurve]
  by_cases hW : θ ∈ W j
  · have hev : (fun u => G j (u, c * χ j u)) =ᶠ[𝓝 θ] fun u => G j (u, 0 + c) :=
      eventually_of_mem (isOpen_interior.mem_nhds hW) fun u hu => by
        simp [show χ j u = 1 from interior_subset (s := {θ | χ j θ = 1}) hu]
    rw [show curveVelocity (fun u => G j (u, c * χ j u)) θ =
      curveVelocity (fun u => G j (u, 0 + c)) θ by
        rw [curveVelocity, curveVelocity, hev.mfderiv_eq]; rfl]
    exact hct i j σ θ (by rw [zero_add]; linarith) (hst'.trans hev.self_of_nhds)
  · exact hfar' (show dist c 0 < e' by rwa [Real.dist_0_eq_abs]) i j (σ, θ) ⟨hσ, hθ, hW⟩ hst'

end Sutured
