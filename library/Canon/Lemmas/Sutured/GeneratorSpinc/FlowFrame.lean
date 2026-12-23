/-
Positive frames carried by a height flow.
-/
import Canon.Lemmas.Manifold.TangentExtension
import Canon.Lemmas.Sutured.DiagramOfField.BackwardImage
import Canon.Lemmas.Sutured.DiagramOfField.Frames
import Canon.Lemmas.Sutured.DiagramOfField.HeightFlow
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.UrysohnsLemma

/-!
# Frames along a height flow

The time maps of a height flow are diffeomorphisms of the interior which keep positive frames,
continuously in the time.  So a positive frame near a closed set which holds the boundary points
of a compact set carried into itself backwards, and near the points which never leave that set,
gives a positive frame on the whole set: the flow carries the set into the neighbourhood.

## Main results

* `Sutured.IsHeightFlow.continuousAt_mfderiv_time`: continuity of the differentials.
* `Sutured.IsHeightFlow.isPositiveFrame_mfderiv_time`: positivity.
* `Sutured.IsHeightFlow.exists_frame_of_core`: the frame.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

/-- Three-space, the model of the tangent spaces. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- Positivity does not depend on how the point is written. -/
theorem isPositiveFrame_congr {p q : M} (hpq : p = q) {u : Fin 3 → TangentSpace (𝓡∂ 3) p}
    {w : Fin 3 → TangentSpace (𝓡∂ 3) q} (hw : ∀ i, (show E3 from u i) = (show E3 from w i)) :
    IsPositiveFrame o p u ↔ IsPositiveFrame o q w := by
  subst hpq
  rw [show u = w from funext hw]

/-- A frame is not positive when the one with the last vector reversed is. -/
theorem not_isPositiveFrame_of_neg {p : M} {u x y : TangentSpace (𝓡∂ 3) p}
    (h : IsPositiveFrame o p ![u, x, -y]) : ¬ IsPositiveFrame o p ![u, x, y] := fun h' => by
  have h1 := (isPositiveFrame_combine_iff h' (a := 1) (b := 0) (c := 0) (d := -1)).1 (by
    simpa using h)
  norm_num at h1

variable [T2Space M] [CompactSpace M] {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ}
  {Θ : ℝ → M → M}

namespace IsHeightFlow

variable (h : IsHeightFlow v g Θ)
include h

/-- The differentials of the time maps are continuous in the time and the vector, over the
interior. -/
theorem continuousAt_mfderiv_time {S : Type*} [TopologicalSpace S] {τ : S → ℝ} {π : S → M}
    {u : ∀ s, TangentSpace (𝓡∂ 3) (π s)} {s₀ : S} (hτ : ContinuousAt τ s₀)
    (hu : ContinuousAt (fun s => (⟨π s, u s⟩ : TangentBundle (𝓡∂ 3) M)) s₀)
    (hi : π s₀ ∈ (𝓡∂ 3).interior M) :
    ContinuousAt (fun s => (⟨Θ (τ s) (π s), mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ (τ s)) (π s) (u s)⟩ :
      TangentBundle (𝓡∂ 3) M)) s₀ := by
  set J := 𝓘(ℝ, ℝ).prod (𝓡∂ 3)
  set W : Set (ℝ × M) := univ ×ˢ (𝓡∂ 3).interior M
  have hW : IsOpen W := isOpen_univ.prod (Brouwer.isOpen_manifoldInterior (𝓡∂ 3))
  have hπ : ContinuousAt π s₀ := ((FiberBundle.continuousAt_totalSpace _ _).1 hu).1
  set F : ℝ × M → M := fun p => Θ p.1 p.2
  have hF : ContMDiffOn J (𝓡∂ 3) ∞ F W := fun p hp =>
    (h.contMDiffAt_flow hp.2).contMDiffWithinAt
  set G : S → TangentBundle J (ℝ × M) := fun s => ⟨(τ s, π s), ((0 : ℝ), (show E3 from u s))⟩
  have hG : ContinuousAt G s₀ := by
    have h1 : ContinuousAt (fun s => (⟨τ s, (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) s₀ :=
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) (IB := 𝓘(ℝ, ℝ))
        (n := (∞ : ℕ∞ω))).continuous.continuousAt.comp hτ
    exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 3) (M := ℝ) (M' := M)
      (n := (∞ : ℕ∞ω))).continuous.continuousAt.comp (h1.prodMk hu)
  have hmem : (Bundle.TotalSpace.proj ⁻¹' W : Set (TangentBundle J (ℝ × M))) ∈ 𝓝 (G s₀) :=
    (hW.preimage (FiberBundle.continuous_proj (ℝ × E3) (TangentSpace J (M := ℝ × M)))).mem_nhds
      ⟨mem_univ _, hi⟩
  have hT := ((hF.contMDiffOn_tangentMapWithin (m := 0) (by simp)
    hW.uniqueMDiffOn).continuousOn.continuousAt hmem).comp hG
  refine hT.congr ?_
  filter_upwards [hπ.preimage_mem_nhds
    ((Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).mem_nhds hi)] with s hs
  have hsW : ((τ s, π s) : ℝ × M) ∈ W := ⟨mem_univ _, hs⟩
  simp only [comp_apply, tangentMapWithin, G]
  rw [mfderivWithin_of_isOpen hW hsW]
  refine congrArg (Bundle.TotalSpace.mk (Θ (τ s) (π s))) ?_
  have hd := (hF.contMDiffAt (hW.mem_nhds hsW)).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp_apply (π s) hd
    ((mdifferentiableAt_const (c := τ s)).prodMk (mdifferentiableAt_id (I := 𝓡∂ 3) (x := π s)))
    (u s)
  rw [mfderiv_prod_right] at h2
  exact h2.symm

omit [T2Space M] [CompactSpace M] in
/-- The time zero fixes every vector. -/
theorem mfderiv_time_zero (q : M) (u : TangentSpace (𝓡∂ 3) q) :
    (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ 0) q u) = (show E3 from u) := by
  rw [show Θ 0 = id from funext h.map_zero, mfderiv_id]
  rfl

/-- The differential of a time map keeps determinants different from zero. -/
theorem frameDet_mfderiv_time_ne_zero {q : M} (hq : q ∈ (𝓡∂ 3).interior M) (t : ℝ)
    {u : Fin 3 → TangentSpace (𝓡∂ 3) q} (hu : frameDet u ≠ 0) :
    frameDet (fun i => mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ t) q (u i)) ≠ 0 := by
  let A : E3 →L[ℝ] E3 := mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ t) q
  let A' : E3 →L[ℝ] E3 := mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ (-t)) (Θ t q)
  have h1 := mfderiv_comp q
    ((h.contMDiffAt_time (-t) ((h.mem_interior_iff t q).2 hq)).mdifferentiableAt (by simp))
    ((h.contMDiffAt_time t hq).mdifferentiableAt (by simp))
  rw [show Θ (-t) ∘ Θ t = id from funext (h.flow_neg_flow t), mfderiv_id] at h1
  have h2 : A'.comp A = ContinuousLinearMap.id ℝ E3 := h1.symm
  have h3 : A'.det * A.det = 1 := by
    have := congrArg (fun L : E3 →L[ℝ] E3 => L.det) h2
    simpa [ContinuousLinearMap.det, LinearMap.det_comp] using this
  change spaceDet (fun i => A (u i)) ≠ 0
  exact (spaceDet_comp A (fun i => (show E3 from u i))).trans_ne
    (mul_ne_zero (right_ne_zero_of_mul_eq_one h3) hu)

/-- **The flow keeps positive frames.** -/
theorem isPositiveFrame_mfderiv_time {q : M} (hq : q ∈ (𝓡∂ 3).interior M)
    {u : Fin 3 → TangentSpace (𝓡∂ 3) q} (hu : IsPositiveFrame o q u) (t : ℝ) :
    IsPositiveFrame o (Θ t q) fun i => mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ t) q (u i) := by
  set D : Fin 3 → ∀ t : ℝ, TangentSpace (𝓡∂ 3) (Θ t q) := fun i t =>
    mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ t) q (u i)
  set P : Set ℝ := {t | IsPositiveFrame o (Θ t q) fun i => D i t}
  have hc : ∀ (w : TangentSpace (𝓡∂ 3) q) (t : ℝ), ContinuousAt (fun t =>
      (⟨Θ t q, mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ t) q w⟩ : TangentBundle (𝓡∂ 3) M)) t := fun w t =>
    h.continuousAt_mfderiv_time (π := fun _ => q) (u := fun _ => w) continuousAt_id
      continuousAt_const hq
  have hnc : ∀ t, ¬ IsPositiveFrame o (Θ t q) (fun i => D i t) →
      IsPositiveFrame o (Θ t q) ![D 0 t, D 1 t, -D 2 t] := fun t ht => by
    have hne : frameDet (fun i => D i t) ≠ 0 := h.frameDet_mfderiv_time_ne_zero hq t
      (right_ne_zero_of_mul ((isPositiveFrame_iff_det q u).1 hu).ne')
    rw [show (fun i => D i t) = ![D 0 t, D 1 t, D 2 t] by
      funext i; fin_cases i <;> rfl] at ht hne
    exact (isPositiveFrame_or_neg hne).resolve_left ht
  have hopen : IsOpen P := isOpen_iff_mem_nhds.2 fun t ht =>
    eventually_isPositiveFrame (π := fun t => Θ t q) (v := fun t i => D i t)
      (fun i => hc (u i) t) ht
  have hopen' : IsOpen Pᶜ := isOpen_iff_mem_nhds.2 fun t ht => by
    have hev := eventually_isPositiveFrame (o := o) (π := fun t => Θ t q) (s₀ := t)
      (v := fun t => ![D 0 t, D 1 t, -D 2 t])
      (fun i => by
        fin_cases i
        · exact hc (u 0) t
        · exact hc (u 1) t
        · refine (hc (-u 2) t).congr (Eventually.of_forall fun s => ?_)
          exact congrArg (Bundle.TotalSpace.mk (Θ s q))
            ((mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ s) q).map_neg (u 2))) (hnc t ht)
    filter_upwards [hev] with s hs hsP
    refine not_isPositiveFrame_of_neg hs ?_
    rw [show ![D 0 s, D 1 s, D 2 s] = (fun i => D i s) by funext i; fin_cases i <;> rfl]
    exact hsP
  have h0 : (0 : ℝ) ∈ P :=
    (isPositiveFrame_congr (h.map_zero q) fun i => h.mfderiv_time_zero q (u i)).2 hu
  rcases isClopen_iff.1 ⟨⟨hopen'⟩, hopen⟩ with hP | hP
  · rw [hP] at h0; exact absurd h0 (notMem_empty _)
  · exact (Set.ext_iff.1 hP t).2 (mem_univ t)

/-- **A frame from the points which never leave.**  A compact set carried into itself backwards
has a positive frame, with given values on a closed set which holds its boundary points, as soon
as a positive frame is given near this closed set and the points which never leave forwards. -/
theorem exists_frame_of_core {K : Set M} (hK : IsCompact K)
    (hdown : ∀ q ∈ K, ∀ t ≤ (0 : ℝ), Θ t q ∈ K) {B : Set M} (hB : IsClosed B)
    (hBb : ∀ q ∈ K, q ∈ (𝓡∂ 3).boundary M → q ∈ B)
    (hdownB : ∀ q ∈ B, ∀ t ≤ (0 : ℝ), Θ t q ∈ B) {U : Set M} (hU : IsOpen U) (hBU : B ⊆ U)
    (hcore : ∀ q ∈ K, (∀ k : ℕ, Θ k q ∈ K) → q ∈ U)
    {e : ∀ q : M, Fin 3 → TangentSpace (𝓡∂ 3) q}
    (he : ∀ i, Continuous fun q => (⟨q, e q i⟩ : TangentBundle (𝓡∂ 3) M))
    (hpos : ∀ q ∈ U, IsPositiveFrame o q (e q)) :
    ∃ f : ∀ q : M, Fin 3 → TangentSpace (𝓡∂ 3) q,
      (∀ i, Continuous fun q => (⟨q, f q i⟩ : TangentBundle (𝓡∂ 3) M)) ∧
      (∀ q ∈ K, IsPositiveFrame o q (f q)) ∧ ∀ q ∈ K, q ∈ B → f q = e q := by
  -- a time which carries the set into the neighbourhood
  obtain ⟨j, hj⟩ := h.exists_image_neg_subset hK hdown fun q hq hstay =>
    hU.mem_nhds (hcore q hq hstay)
  -- the neighbourhood of the closed set which stays in it for that time
  set N : Set M := {q | ∀ t ∈ Icc (0 : ℝ) j, Θ (-t) q ∈ U}
  have hN : IsOpen N := isOpen_iff_mem_nhds.2 fun q hq =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      ((h.continuous_flow.comp (f := fun p : M × ℝ => (-p.2, p.1)) (by fun_prop)).continuousAt
        (x := (q, t))).eventually (hU.mem_nhds (hq t ht))
  have hBN : B ⊆ N := fun q hq t ht => hBU (hdownB q hq _ (neg_nonpos.2 ht.1))
  have hNU : N ⊆ U := fun q hq => by
    simpa [h.map_zero] using hq 0 ⟨le_rfl, j.cast_nonneg⟩
  obtain ⟨N₀, hN₀, hBN₀, hN₀N⟩ := normal_exists_closure_subset hB hN hBN
  obtain ⟨φ, hφ0, hφ1, hφI⟩ := exists_continuous_zero_one_of_isClosed (isClosed_closure (s := N₀))
    hN.isClosed_compl (disjoint_compl_right.mono_left hN₀N)
  set s : M → ℝ := fun q => j * φ q
  have hs : Continuous s := continuous_const.mul φ.continuous
  let f : ∀ q : M, Fin 3 → TangentSpace (𝓡∂ 3) q := fun q i =>
    (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ (s q)) (Θ (-s q) q) (e (Θ (-s q) q) i))
  have hfe : ∀ q, s q = 0 → f q = e q := fun q hq => funext fun i => by
    show (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ (s q)) (Θ (-s q) q) (e (Θ (-s q) q) i)) = _
    rw [hq, neg_zero, h.map_zero]
    exact h.mfderiv_time_zero q (e q i)
  have hs0 : ∀ q ∈ N₀, s q = 0 := fun q hq => by
    simp only [s, hφ0 (subset_closure hq), Pi.zero_apply, mul_zero]
  have hcont : ∀ i, ContinuousOn (fun q => (⟨q, f q i⟩ : TangentBundle (𝓡∂ 3) M)) K := by
    intro i q hq
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hqi : q ∈ (𝓡∂ 3).interior M
    · refine (h.continuousAt_mfderiv_time (τ := s) (π := fun q => Θ (-s q) q)
        (u := fun q => e (Θ (-s q) q) i) hs.continuousAt ?_
        ((h.mem_interior_iff _ q).2 hqi)).congr (Eventually.of_forall fun p => ?_)
      · exact ((he i).comp
          (h.continuous_flow.comp (f := fun q => (-s q, q)) (hs.neg.prodMk continuous_id))).continuousAt
      · exact Bundle.TotalSpace.ext (h.flow_flow_neg _ p) HEq.rfl
    · have hqN : q ∈ N₀ :=
        hBN₀ (hBb q hq (by rwa [← ModelWithCorners.compl_interior]))
      exact (he i).continuousAt.congr (by
        filter_upwards [hN₀.mem_nhds hqN] with p hp
        exact congrArg (Bundle.TotalSpace.mk p) (congrFun (hfe p (hs0 p hp)) i).symm)
  have hfpos : ∀ q ∈ K, IsPositiveFrame o q (f q) := fun q hq => by
    have hU' : Θ (-s q) q ∈ U := by
      by_cases hqN : q ∈ N
      · exact hqN (s q) ⟨mul_nonneg j.cast_nonneg (hφI q).1,
          mul_le_of_le_one_right j.cast_nonneg (hφI q).2⟩
      · simp only [s, hφ1 hqN, Pi.one_apply, mul_one]
        exact hj ⟨q, hq, rfl⟩
    by_cases hqi : q ∈ (𝓡∂ 3).interior M
    · exact (isPositiveFrame_congr (h.flow_flow_neg (s q) q) fun i => rfl).1
        (h.isPositiveFrame_mfderiv_time ((h.mem_interior_iff _ q).2 hqi) (hpos _ hU') (s q))
    · have hqB := hBb q hq (by rwa [← ModelWithCorners.compl_interior])
      rw [hfe q (hs0 q (hBN₀ hqB))]
      exact hpos q (hBU hqB)
  choose f' hf' hff' using fun i => Manifold.exists_continuous_tangent_extension (p := id)
    continuous_id hK.isClosed (hcont i)
  refine ⟨fun q i => f' i q, hf', fun q hq => ?_, fun q hq hqB => ?_⟩
  · show IsPositiveFrame o q fun i => f' i q
    rw [show (fun i => f' i q) = f q from funext fun i => hff' i q hq]
    exact hfpos q hq
  · exact (funext fun i => hff' i q hq : (fun i => f' i q) = f q).trans
      (hfe q (hs0 q (hBN₀ hqB)))

end IsHeightFlow

end Sutured
