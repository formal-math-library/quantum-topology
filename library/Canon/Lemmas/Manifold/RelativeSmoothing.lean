/-
A continuous map becomes smooth by a small homotopy that is fixed near a closed set.
-/
import Canon.Lemmas.Manifold.RelativeTransversality
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Relative smoothing

A continuous map of a manifold with boundary to a manifold without boundary becomes smooth by a
small homotopy, which is fixed near a closed set where the map is smooth already.  It may also be
made transverse to a given map away from that set, if the set contains the boundary.  If the map is
proper, so is the homotopy, because it is small.

## Main results

* `Manifold.exists_isOpen_isProperMap`: homotopies near a proper map are proper.
* `Manifold.exists_homotopy_contMDiff`: **relative smoothing**.
* `Manifold.exists_properHomotopy_transverse`: a smooth transverse map that is properly homotopic to
  a continuous one.
-/

open Function Set Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
  [SigmaCompactSpace X]

include E in
/-- A homotopy that is close enough to a proper map is proper. -/
theorem exists_isOpen_isProperMap {A : Type*} [TopologicalSpace A] {F : C(A, X)}
    (hF : IsProperMap F) :
    ∃ O : Set (A × X), IsOpen O ∧ (∀ a, (a, F a) ∈ O) ∧
      ∀ G : C(I × A, X), (∀ p, (p.2, G p) ∈ O) → IsProperMap G := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨univ, isOpen_univ, fun _ => trivial, fun G _ => isProperMap_iff_isCompact_preimage.2
      ⟨G.continuous, fun K _ => by simp [eq_empty_of_isEmpty K]⟩⟩
  have : LocallyCompactSpace X := locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  obtain ⟨N, e, -, -, -, he, -⟩ := exists_retraction_of_sigmaCompact (E := E) X
  refine ⟨{p | dist (e p.2) (e (F p.1)) < 1}, isOpen_lt ((he.continuous.comp continuous_snd).dist
    (he.continuous.comp (F.continuous.comp continuous_fst))) continuous_const, fun a => by simp,
    fun G hG => isProperMap_iff_isCompact_preimage.2 ⟨G.continuous, fun K hK => ?_⟩⟩
  have h1 := hF.isCompact_preimage (he.isCompact_preimage
    ((hK.image he.continuous).cthickening (r := 1)))
  refine (isCompact_univ.prod h1).of_isClosed_subset (hK.isClosed.preimage G.continuous)
    fun p hp => ⟨trivial, Metric.mem_cthickening_of_dist_le _ (e (G p)) _ _ (mem_image_of_mem e hp)
      ?_⟩
  rw [dist_comm]
  exact (hG p).le

variable {EA HA A : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} [TopologicalSpace A] [ChartedSpace HA A]
  [IsManifold IA ∞ A] [T2Space A] [SigmaCompactSpace A]

/-- **Relative smoothing**: a small homotopy that is fixed near a closed set `C` makes a continuous
map smooth, if it is smooth near `C`. -/
theorem exists_homotopy_contMDiff (F : C(A, X)) {C : Set A} (hC : IsClosed C)
    (hFC : ∀ᶠ a in 𝓝ˢ C, ContMDiffAt IA 𝓘(ℝ, E) ∞ F a) {O : Set (A × X)} (hO : IsOpen O)
    (hFO : ∀ a, (a, F a) ∈ O) :
    ∃ G : C(I × A, X), (∀ a, G (0, a) = F a) ∧ ContMDiff IA 𝓘(ℝ, E) ∞ (fun a => G (1, a)) ∧
      (∀ p, (p.2, G p) ∈ O) ∧ ∀ᶠ a in 𝓝ˢ C, ∀ t, G (t, a) = F a := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact ⟨F.comp .snd, isEmptyElim, isEmptyElim, fun p => isEmptyElim p.2,
      .of_forall isEmptyElim⟩
  have : Nonempty X := ⟨F a₀⟩
  have : LocallyCompactSpace A := locallyCompact_of_finiteDimensional IA
  obtain ⟨N, e, O', ρ, he, -, -, hO', hρ, heO, hρe⟩ := exists_retraction_of_sigmaCompact (E := E) X
  let V := EuclideanSpace ℝ (Fin N)
  let S : Set (A × V) := (fun p : A × V => e (F p.1) + p.2) ⁻¹' O' ∩
    (fun p : A × V => (p.1, ρ (e (F p.1) + p.2))) ⁻¹' O
  have heF : Continuous (e ∘ F) := he.continuous.comp F.continuous
  have hS : IsOpen S := by
    have h1 : Continuous fun p : A × V => e (F p.1) + p.2 :=
      (heF.comp continuous_fst).add continuous_snd
    exact (continuousOn_fst.prodMk (hρ.continuousOn.comp h1.continuousOn fun p hp =>
      hp)).isOpen_inter_preimage (hO'.preimage h1) hO
  obtain ⟨m, hm, hm', hm0, -⟩ := exists_contMDiff_small_eq_zero_iff (IA := IA) isClosed_empty
    (P := fun a r => ∀ v : V, ‖v‖ ≤ r → (a, v) ∈ S)
    (fun a r s hs h v hv => h v (hv.trans hs)) fun a => by
      have h1 : (a, (0 : V)) ∈ S := ⟨by simpa using heO (F a), by simpa [hρe] using hFO a⟩
      obtain ⟨W, hW, W', hW', h2⟩ := mem_nhds_prod_iff.1 (hS.mem_nhds h1)
      obtain ⟨r, hr, h3⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hW'
      exact ⟨r, hr, Filter.mem_of_superset hW fun b hb v hv => h2 ⟨hb, h3 (by simpa using hv)⟩⟩
  obtain ⟨B, hB, hCB, hBU⟩ := normal_exists_closure_subset hC isOpen_interior
    (subset_interior_iff_mem_nhdsSet.2 hFC)
  obtain ⟨g, hg, hgB, -⟩ := heF.exists_contMDiff_approx_and_eqOn IA (⊤ : ℕ∞) hm.continuous
    (fun a => (hm' a).1.lt_of_ne' ((hm0 a).not.2 (notMem_empty a))) isClosed_closure
    (isOpen_interior.mem_nhdsSet.2 hBU) fun a ha =>
      (he.contMDiffAt.comp a (interior_subset ha)).contMDiffWithinAt
  have hp (p : I × A) : (p.2, (p.1 : ℝ) • (g p.2 - e (F p.2))) ∈ S := by
    refine (hm' p.2).2 _ ((norm_smul _ _).trans_le ?_)
    rw [Real.norm_of_nonneg p.1.2.1, ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg p.1.2.2).trans (hg p.2).le
  refine ⟨⟨fun p => ρ (e (F p.2) + (p.1 : ℝ) • (g p.2 - e (F p.2))),
    hρ.continuousOn.comp_continuous ?_ fun p => (hp p).1⟩, fun a => by simp [hρe], fun a => ?_,
    fun p => (hp p).2, Filter.mem_of_superset (hB.mem_nhdsSet.2 hCB) fun a ha t => ?_⟩
  · have h := heF.comp (continuous_snd (X := I))
    exact h.add ((continuous_subtype_val.comp continuous_fst).smul
      ((g.contMDiff.continuous.comp continuous_snd).sub h))
  · have h : (a, g a - e (F a)) ∈ S := by simpa using hp (1, a)
    have h1 := hρ.contMDiffAt (hO'.mem_nhds h.1)
    simp only [add_sub_cancel] at h1
    simpa [comp_def] using h1.comp a g.contMDiff.contMDiffAt
  · simp [hgB (subset_closure ha), hρe]

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B] [SecondCountableTopology B] [BoundarylessManifold IB B]

/-- A proper map that is smooth near a closed set `C`, which contains the boundary, is properly
homotopic to a smooth map that is transverse to a given map `g` away from `C`.  The homotopy is
small and fixed on `C`, and the derivative there does not change. -/
theorem exists_properHomotopy_transverse {F : C(A, X)} (hF : IsProperMap F) {C : Set A}
    (hC : IsClosed C) (hAC : IA.boundary A ⊆ C)
    (hFC : ∀ᶠ a in 𝓝ˢ C, ContMDiffAt IA 𝓘(ℝ, E) ∞ F a) {O : Set (A × X)} (hO : IsOpen O)
    (hFO : ∀ a, (a, F a) ∈ O) {g : B → X} (hg : ContMDiff IB 𝓘(ℝ, E) ∞ g) :
    ∃ G : C(I × A, X), IsProperMap G ∧ (∀ a, G (0, a) = F a) ∧ (∀ p, (p.2, G p) ∈ O) ∧
      (∀ t, ∀ a ∈ C, G (t, a) = F a) ∧ ContMDiff IA 𝓘(ℝ, E) ∞ (fun a => G (1, a)) ∧
      (∀ a ∈ C, mfderiv IA 𝓘(ℝ, E) (fun a => G (1, a)) a = mfderiv IA 𝓘(ℝ, E) F a) ∧
      ∀ a ∉ C, ∀ b, G (1, a) = g b →
        Surjective (sumDeriv IA IB 𝓘(ℝ, E) (fun a => G (1, a)) g a b) := by
  obtain ⟨O', hO', hFO', hp⟩ := exists_isOpen_isProperMap (E := E) hF
  obtain ⟨G₁, h0, hs, hO₁, hC₁⟩ := exists_homotopy_contMDiff F hC hFC (hO.inter hO')
    fun a => ⟨hFO a, hFO' a⟩
  obtain ⟨G₂, hs₂, h0₂, hO₂, hC₂, ht⟩ := exists_homotopy_transverse hs hg hC hAC (hO.inter hO')
    fun a => hO₁ (1, a)
  let F₁ : C(A, X) := ⟨fun a => G₁ (1, a), hs.continuous⟩
  let F₂ : C(A, X) := ⟨fun a => G₂ (1, a), by have := hs₂.continuous; fun_prop⟩
  let H₁ : F.Homotopy F₁ := ⟨G₁, h0, fun _ => rfl⟩
  let H₂ : F₁.Homotopy F₂ := ⟨⟨fun p => G₂ (p.1, p.2), by have := hs₂.continuous; fun_prop⟩, h0₂,
    fun _ => rfl⟩
  have hH (p : I × A) : (∃ t, H₁.trans H₂ p = G₁ (t, p.2)) ∨ ∃ t, H₁.trans H₂ p = G₂ (t, p.2) := by
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs with h
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
  have hO₃ (p : I × A) : (p.2, H₁.trans H₂ p) ∈ O ∩ O' := by
    obtain ⟨t, h⟩ | ⟨t, h⟩ := hH p
    · exact h ▸ hO₁ (t, p.2)
    · exact h ▸ hO₂ t p.2
  have h1 : (fun a => (H₁.trans H₂).toContinuousMap (1, a)) = fun a => G₂ (1, a) :=
    funext (H₁.trans H₂).apply_one
  refine ⟨(H₁.trans H₂).toContinuousMap, hp _ fun p => (hO₃ p).2, (H₁.trans H₂).apply_zero,
    fun p => (hO₃ p).1, fun t a ha => ?_, ?_, fun a ha => ?_, ?_⟩
  · obtain ⟨s, h⟩ | ⟨s, h⟩ := hH (t, a)
    · exact h.trans (hC₁.self_of_nhdsSet a ha s)
    · exact h.trans ((hC₂ s a ha).1.trans (hC₁.self_of_nhdsSet a ha 1))
  · rw [h1]
    exact hs₂.comp (contMDiff_const.prodMk contMDiff_id)
  · rw [h1, (hC₂ 1 a ha).2]
    exact Filter.EventuallyEq.mfderiv_eq ((hC₁.filter_mono (nhds_le_nhdsSet ha)).mono fun b hb =>
      hb 1)
  · rw [h1]
    exact fun a ha b hb => ht a ha b (((H₁.trans H₂).apply_one a).symm.trans hb)

end Manifold
