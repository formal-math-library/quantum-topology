/-
Uniform coordinates for a flow with bounded derivatives of the curvature.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.FlowBound
import Canon.Lemmas.Riemannian.Surgery.Existence.FamilyFlow
import Canon.Lemmas.Riemannian.PositiveRicci.ChartInvariance
import Canon.Lemmas.Riemannian.Global.BallVolume
import Canon.Lemmas.Riemannian.Tensor.RicciDeriv
import Canon.Lemmas.RicciFlow.Continuation.ChartBound

/-!
# Uniform coordinates backwards in time

A flow in coordinates whose last metric is elliptic with bounded derivatives and whose curvature
has bounded derivatives on a time interval is elliptic with bounded derivatives on all of the
interval, with constants that do not depend on the flow.

* `Riemannian.Coord.exists_bound_backwards`: the bounds.
* `Riemannian.Surgery.History.IsBubblingOff.family_comp`: the family of a change of
  parametrisation.
* `Riemannian.Surgery.History.derivSq_le_of_family`: curvature bounds in all parametrisations of a
  ball are bounds for the metric.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Riemannian

namespace Coord

/-- **Bounds backwards in time, uniform over all flows.** -/
theorem exists_bound_backwards (n : ℕ) {τ c₀ : ℝ} (hτ : 0 < τ) (hc₀ : 0 < c₀)
    {U K : Set (Space n)} (hKU : K ⊆ U) (C₀ B : ℕ → ℝ) :
    ∃ c > 0, ∃ C : ℕ → ℝ, ∀ (G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (T : ℝ),
      IsFlowOn G (Icc (T - τ) T) U → (∀ y ∈ K, ∀ v, c₀ * ‖v‖ ^ 2 ≤ G T y v v) →
      (∀ l, ∀ y ∈ K, ‖iteratedFDeriv ℝ l (G T) y‖ ≤ C₀ l) →
      (∀ m, ∀ t ∈ Icc (T - τ) T, ∀ y ∈ K, derivSq (G t) m y ≤ B m) →
      ∀ t ∈ Icc (T - τ) T, ∀ y ∈ K, (∀ v, c * ‖v‖ ^ 2 ≤ G t y v v) ∧
        ∀ l, ‖iteratedFDeriv ℝ l (G t) y‖ ≤ C l := by
  -- the index set of all flows with these bounds
  let ι := {p : (ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) × ℝ //
    IsFlowOn p.1 (Icc (p.2 - τ) p.2) U ∧ (∀ y ∈ K, ∀ v, c₀ * ‖v‖ ^ 2 ≤ p.1 p.2 y v v) ∧
      (∀ l, ∀ y ∈ K, ‖iteratedFDeriv ℝ l (p.1 p.2) y‖ ≤ C₀ l) ∧
      ∀ m, ∀ t ∈ Icc (p.2 - τ) p.2, ∀ y ∈ K, derivSq (p.1 t) m y ≤ B m}
  have hmem : ∀ i : ι, ∀ r ∈ Icc (-τ) 0, r + i.1.2 ∈ Icc (i.1.2 - τ) i.1.2 := fun i r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hG : ∀ i : ι, IsFlowOn (fun r => i.1.1 (r + i.1.2)) (Icc (-τ) 0) U := fun i =>
    i.2.1.comp_add (hmem i)
  have h0 : (0 : ℝ) ∈ Icc (-τ) 0 := ⟨by linarith, le_rfl⟩
  obtain ⟨⟨c, hc, hlo⟩, hC⟩ := IsFlowOn.exists_bound_uniform hG
    (fun _ => ordConnected_Icc) (fun _ => neg_lt_zero.2 hτ) (fun _ => le_rfl) (fun _ => subset_rfl)
    hKU (fun _ => h0)
    ⟨c₀, hc₀, fun i y hy v => by simpa using i.2.2.1 y hy v⟩
    (fun l => ⟨C₀ l, fun i y hy => by simpa using i.2.2.2.1 l y hy⟩)
    fun m => by
      obtain ⟨k, hk, hkb⟩ := exists_compSq_covIter_ricComp_le n m
      refine ⟨k * B m, fun i t ht y hy => ?_⟩
      exact (hkb _ _ U (hG i) ordConnected_Icc
        (nontrivial_of_mem_mem_ne (left_mem_Icc.2 (neg_nonpos.2 hτ.le)) h0 (neg_ne_zero.2 hτ.ne'))
        t ht y (hKU hy)).trans (mul_le_mul_of_nonneg_left (i.2.2.2.2 m _ (hmem i t ht) y hy) hk)
  choose C hC using hC
  refine ⟨c, hc, C, fun G T h1 h2 h3 h4 t ht y hy => ?_⟩
  have ht' : t - T ∈ Icc (-τ) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨fun v => by simpa using hlo ⟨(G, T), h1, h2, h3, h4⟩ _ ht' y hy v,
    fun l => by simpa using (hC l ⟨(G, T), h1, h2, h3, h4⟩ y hy).1 _ ht'⟩

end Coord

namespace Surgery

open Coord (Space)

universe u

/-- The pullback by a composite with a change of coordinates. -/
theorem pullback_comp {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
    [IsManifold (𝓡 n) ∞ M] (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
      (fun x : M => TangentSpace (𝓡 n) x)) {φ : Space n → M} {f : Space n → Space n} {z : Space n}
    (hφ : MDifferentiableAt (𝓡 n) (𝓡 n) φ (f z)) (hf : DifferentiableAt ℝ f z) :
    pullback g (φ ∘ f) z =
      (pullback g φ (f z)).bilinearComp (fderiv ℝ f z) (fderiv ℝ f z) := by
  let A : Space n →L[ℝ] Space n := mfderiv (𝓡 n) (𝓡 n) φ (f z)
  let A' : Space n →L[ℝ] Space n := mfderiv (𝓡 n) (𝓡 n) (φ ∘ f) z
  let B : Space n →L[ℝ] Space n →L[ℝ] ℝ := g.inner (φ (f z))
  have hA : A' = A.comp (fderiv ℝ f z) :=
    (hφ.hasMFDerivAt.comp z (hasMFDerivAt_iff_hasFDerivAt.2 hf.hasFDerivAt)).mfderiv
  ext u v
  show B (A' u) (A' v) = B (A (fderiv ℝ f z u)) (A (fderiv ℝ f z v))
  rw [hA]
  rfl

variable {P : SurgeryParams} {S : Stage.{u}} {H : History S} {s t : ℝ}
  {U W : Set (Space 3)} {φ : Space 3 → S.space.carrier} {f : Space 3 → Space 3}

/-- The family of a changed parametrisation is the pullback of the family by the change. -/
theorem History.IsBubblingOff.family_comp (h : H.IsBubblingOff P) (hU : IsOpen U)
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U) (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    (hfU : MapsTo f W U) (hs : ∀ y ∈ U, H.IsUnscathed s (φ y)) (ht : s ≤ t) :
    ∀ z ∈ W, H.family (φ ∘ f) t z =
      (H.family φ t (f z)).bilinearComp (fderiv ℝ f z) (fderiv ℝ f z) := by
  induction H with
  | start S =>
    exact fun z hz => pullback_comp (S.metric t)
      ((hφ.contMDiffAt (hU.mem_nhds (hfU hz))).mdifferentiableAt (by simp))
      ((hf.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp))
  | @surgery A H B old ih =>
    obtain ⟨hH, hsurg, -⟩ := h
    intro z hz
    by_cases hB : B.start ≤ t
    · simp only [History.family, if_pos hB]
      exact pullback_comp (B.metric t)
        ((hφ.contMDiffAt (hU.mem_nhds (hfU hz))).mdifferentiableAt (by simp))
        ((hf.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp))
    · simp only [History.family, if_neg hB]
      have hm : ∀ y ∈ U, φ y ∈ old.source ∧ H.IsUnscathed s (old (φ y)) := fun y hy =>
        (hs y hy).resolve_left fun h => hB (h.trans ht)
      exact ih hH (hsurg.contMDiffOn_old.comp hφ fun y hy => (hm y hy).1)
        (fun y hy => (hm y hy).2) z hz

/-- Bounds of the squares of the derivatives of the curvature in all parametrisations of a ball
of a metric of the last stage are bounds for that metric. -/
theorem History.derivSq_le_of_family {t₀ r : ℝ} (ht₀ : S.start ≤ t₀) {y : S.space.carrier}
    {B : ℕ → ℝ}
    (hR : ∀ (φ : Space 3 → S.space.carrier) (W : Set (Space 3)), IsOpen W →
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ W →
      (∀ z ∈ W, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ z)) →
      MapsTo φ W (Riemannian.ball (S.metric t₀) y r) →
      ∀ m, ∀ z ∈ W, Coord.derivSq (H.family φ t₀) m z ≤ B m) (m : ℕ) (x : S.space.carrier)
    (hx : x ∈ Riemannian.ball (S.metric t₀) y r) :
    Global.derivSq (S.metric t₀) m x ≤ B m := by
  have he := chart_mem_atlas (Space 3) x
  have hs := mem_chart_source (Space 3) x
  have hd := mdifferentiable_of_mem_atlas (I := 𝓡 3) he
  have h1 := hR (chartAt (Space 3) x).symm
    ((chartAt (Space 3) x).target ∩
      (chartAt (Space 3) x).symm ⁻¹' Riemannian.ball (S.metric t₀) y r)
    ((chartAt (Space 3) x).isOpen_inter_preimage_symm (isOpen_ball (S.metric t₀) y r))
    ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).mono
      inter_subset_left)
    (fun z hz => hd.symm.mfderiv_injective hz.1) (fun z hz => hz.2) m
    ((chartAt (Space 3) x) x)
    ⟨(chartAt (Space 3) x).map_source hs, by
      rw [mem_preimage, (chartAt (Space 3) x).left_inv hs]
      exact hx⟩
  rw [H.family_eq_of_start_le ht₀] at h1
  rw [Global.derivSq_eq (S.metric t₀) he hs]
  exact h1

end Surgery

end Riemannian
