import Canon.Other.Proofs.Lemmas.Manifold.PL.Glue
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Approximation
import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap

/-!
# Making a smooth complex affine in a chart

In a chart the map of a smooth complex is blended by a cut-off function with its secant map on a
fine lattice. The blend differs from the identity of the chart by a map with small Lipschitz
constant, so it is a homeomorphism of the manifold, and it carries the complex to a smooth one
which is affine in the chart where the cut-off is one.
-/

open Set Filter Geometry
open scoped Manifold ContDiff Topology NNReal

namespace Canon

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Type*} [TopologicalSpace M]

omit [NormedSpace ℝ F] in
/-- A homeomorphism of the model space which fixes the points off a compact set in the target of a
chart acts on the manifold, fixing the points off the preimage of that set. -/
theorem exists_homeomorph_extend_chart [T2Space M] (φ : OpenPartialHomeomorph M F) {A : Set F}
    (hA : IsCompact A) (hAt : A ⊆ φ.target) (Θ : F ≃ₜ F) (hΘ : ∀ x ∉ A, Θ x = x) :
    ∃ Ψ : M ≃ₜ M, (∀ p ∈ φ.source, Ψ p ∈ φ.source ∧ φ (Ψ p) = Θ (φ p)) ∧
      ∀ p ∉ φ.symm '' A, Ψ p = p := by
  classical
  have hΘ' : ∀ x ∉ A, Θ.symm x = x := fun x hx ↦ by
    conv_lhs => rw [← hΘ x hx]
    exact Θ.symm_apply_apply x
  let ext : (F → F) → M → M := fun f p ↦ if p ∈ φ.source then φ.symm (f (φ p)) else p
  have htarget : ∀ f : F ≃ₜ F, (∀ x ∉ A, f x = x) → ∀ p ∈ φ.source, f (φ p) ∈ φ.target := by
    intro f hf p hp
    by_contra hfp
    have h := f.injective (hf _ fun h ↦ hfp (hAt h))
    exact hfp (h.symm ▸ φ.map_source hp)
  have hcont : ∀ f : F ≃ₜ F, (∀ x ∉ A, f x = x) → Continuous (ext f) := by
    intro f hf
    have hclosed : IsClosed (φ.symm '' A) :=
      (hA.image_of_continuousOn (φ.continuousOn_symm.mono hAt)).isClosed
    refine continuous_iff_continuousAt.2 fun p ↦ ?_
    by_cases hp : p ∈ φ.source
    · have h : ContinuousOn (fun p ↦ φ.symm (f (φ p))) φ.source :=
        φ.continuousOn_symm.comp (f.continuous.comp_continuousOn φ.continuousOn) (htarget f hf)
      exact (h.continuousAt (φ.open_source.mem_nhds hp)).congr
        (eventually_of_mem (φ.open_source.mem_nhds hp) fun q hq ↦ by simp [ext, hq])
    · have hpA : p ∉ φ.symm '' A := fun ⟨a, ha, hap⟩ ↦ hp (hap ▸ φ.map_target (hAt ha))
      refine continuousAt_id.congr (eventually_of_mem (hclosed.isOpen_compl.mem_nhds hpA)
        fun q hq ↦ ?_)
      by_cases hqs : q ∈ φ.source
      · have hqA : φ q ∉ A := fun h ↦ hq ⟨φ q, h, φ.left_inv hqs⟩
        simp [ext, hqs, hf _ hqA, φ.left_inv hqs]
      · simp [ext, hqs]
  have hinv : ∀ f : F ≃ₜ F, (∀ x ∉ A, f x = x) → ∀ p, ext f.symm (ext f p) = p := by
    intro f hf p
    by_cases hp : p ∈ φ.source
    · simp [ext, hp, φ.map_target (htarget f hf p hp), φ.right_inv (htarget f hf p hp),
        φ.left_inv hp]
    · simp [ext, hp]
  refine ⟨⟨⟨ext Θ, ext Θ.symm, hinv Θ hΘ, ?_⟩, hcont Θ hΘ, hcont Θ.symm hΘ'⟩,
    fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · exact fun p ↦ by simpa using hinv Θ.symm hΘ' p
  · change ext Θ p ∈ φ.source ∧ φ (ext Θ p) = Θ (φ p)
    simp [ext, hp, φ.map_target (htarget Θ hΘ p hp), φ.right_inv (htarget Θ hΘ p hp)]
  · change ext Θ p = p
    by_cases hps : p ∈ φ.source
    · have hpA : φ p ∉ A := fun h ↦ hp ⟨φ p, h, φ.left_inv hps⟩
      simp [ext, hps, hΘ _ hpA, φ.left_inv hps]
    · simp [ext, hps]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {h : E → M}

namespace IsSmoothComplex

variable [CompleteSpace F] {φ : OpenPartialHomeomorph M F}

/-- Over a compact part of the domain of a chart, for fine lattices the secant map of the map read
in the chart differs from it by a map with small values, whose increments on a face are small
against those of the map. -/
theorem eventually_secantMap_sub_le_chart (hh : IsSmoothComplex K h)
    (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, F) ∞ φ φ.source)
    (hφ' : ContMDiffOn 𝓘(ℝ, F) (𝓡 3) ∞ φ.symm φ.target) {N : ℕ} {e : Fin N → E}
    (he : IsVertexNumbering K e) {Z : Set E} (hZ : IsCompact Z) (hZsub : MapsTo h Z φ.source)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E) ∩ Z,
      ‖secantMap K e n (φ ∘ h) x - φ (h x)‖ ≤ ε ∧
      ∀ᶠ y in 𝓝[convexHull ℝ (s : Set E)] x,
        ‖(secantMap K e n (φ ∘ h) y - φ (h y)) - (secantMap K e n (φ ∘ h) x - φ (h x))‖ ≤
          ε * ‖φ (h y) - φ (h x)‖ := by
  rw [eventually_all_finite hh.finite]
  intro s hs
  obtain ⟨G, O, hO, hsub, hG, heq, -⟩ := hh.exists_contDiffOn_chart hφ hφ' hs
  have hloc : ∀ x₀ : (convexHull ℝ (s : Set E) ∩ Z : Set E), ∃ r > 0, ∀ᶠ n : ℕ in atTop,
      ∀ x ∈ convexHull ℝ (s : Set E) ∩ Metric.ball (x₀ : E) r,
        ‖secantMap K e n (φ ∘ h) x - φ (h x)‖ ≤ ε ∧
        ∀ y ∈ convexHull ℝ (s : Set E) ∩ Metric.ball (x₀ : E) r,
          ‖(secantMap K e n (φ ∘ h) y - φ (h y)) - (secantMap K e n (φ ∘ h) x - φ (h x))‖ ≤
            ε * ‖φ (h y) - φ (h x)‖ := by
    rintro ⟨x₀, hx₀, hx₀Z⟩
    obtain ⟨c, hc, r₁, hr₁, hanti⟩ := hh.exists_antilipschitz_chart hφ hφ' hs hx₀ (hZsub hx₀Z)
    obtain ⟨r₂, hr₂, hev⟩ := eventually_secantMap_sub_le he hh.finite hs hO (hG.of_le (by simp))
      (hsub ⟨hx₀, hZsub hx₀Z⟩) (lt_min hε (mul_pos hε hc))
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, hev.mono fun n hn x hx ↦ ?_⟩
    have hball : ∀ {z}, z ∈ convexHull ℝ (s : Set E) ∩ Metric.ball x₀ (min r₁ r₂) →
        z ∈ convexHull ℝ (s : Set E) ∩ Metric.ball x₀ r₁ ∧
          z ∈ convexHull ℝ (s : Set E) ∩ Metric.ball x₀ r₂ := fun hz ↦
      ⟨⟨hz.1, Metric.ball_subset_ball (min_le_left _ _) hz.2⟩,
        hz.1, Metric.ball_subset_ball (min_le_right _ _) hz.2⟩
    have hn' := hn (φ ∘ h) (heq.mono inter_subset_left) x (hball hx).2
    refine ⟨hn'.1.trans (min_le_left _ _), fun y hy ↦ ?_⟩
    rw [norm_sub_rev]
    refine (hn'.2 y (hball hy).2).trans ?_
    calc min ε (ε * c) * ‖x - y‖ ≤ ε * c * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ ≤ ε * ‖φ (h y) - φ (h x)‖ := by
          rw [mul_assoc, norm_sub_rev (φ (h y))]
          exact mul_le_mul_of_nonneg_left (hanti x (hball hx).1 y (hball hy).1) hε.le
  choose r hr hev using hloc
  obtain ⟨T, hT⟩ := (hZ.inter_left (s.finite_toSet.isClosed_convexHull ℝ)).elim_finite_subcover
    (fun x₀ : (convexHull ℝ (s : Set E) ∩ Z : Set E) ↦ Metric.ball (x₀ : E) (r x₀))
    (fun _ ↦ Metric.isOpen_ball) fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hr _)⟩
  filter_upwards [(eventually_all_finset T).2 fun x₀ _ ↦ hev x₀] with n hn x hx
  obtain ⟨x₀, hx₀, hxb⟩ := mem_iUnion₂.1 (hT hx)
  refine ⟨(hn x₀ hx₀ x ⟨hx.1, hxb⟩).1, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hxb)] with y hy hyb
  exact (hn x₀ hx₀ x ⟨hx.1, hxb⟩).2 y ⟨hy, hyb⟩

/-- The blend, by a cut-off function, of the identity of the chart with the secant map differs
from the identity by a map with small values and small Lipschitz constant. -/
theorem eventually_lipschitzWith_displacement [T2Space M] [FiniteDimensional ℝ F]
    (hh : IsSmoothComplex K h) (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, F) ∞ φ φ.source)
    (hφ' : ContMDiffOn 𝓘(ℝ, F) (𝓡 3) ∞ φ.symm φ.target) {N : ℕ} {e : Fin N → E}
    (he : IsVertexNumbering K e) {β : F → ℝ} (hβ : ContDiff ℝ ∞ β) (hβc : HasCompactSupport β)
    (hβQ : tsupport β ⊆ φ '' (φ.source ∩ interior (h '' K.space))) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      LipschitzWith δ (fun q ↦ β q • (secantMap K e n (φ ∘ h)
        (Function.invFunOn h K.space (φ.symm q)) - q)) ∧
      ∀ q, ‖β q • (secantMap K e n (φ ∘ h)
        (Function.invFunOn h K.space (φ.symm q)) - q)‖ ≤ δ := by
  classical
  set Q := φ '' (φ.source ∩ interior (h '' K.space))
  set v : F → E := fun q ↦ Function.invFunOn h K.space (φ.symm q)
  have hQ : IsOpen Q :=
    φ.isOpen_image_of_subset_source (φ.open_source.inter isOpen_interior) inter_subset_left
  have hQt : Q ⊆ φ.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact φ.map_source hp.1
  have hvmem : ∀ q ∈ Q, v q ∈ K.space ∧ h (v q) = φ.symm q := by
    rintro _ ⟨p, ⟨hp, hpi⟩, rfl⟩
    have hp' : φ.symm (φ p) ∈ h '' K.space := by rw [φ.left_inv hp]; exact interior_subset hpi
    exact ⟨Function.invFunOn_mem hp', Function.invFunOn_eq hp'⟩
  have hvu : ∀ q ∈ Q, φ (h (v q)) = q := fun q hq ↦ by rw [(hvmem q hq).2, φ.right_inv (hQt hq)]
  have hvcont : ContinuousOn v Q :=
    (continuousOn_invFunOn hh.isCompact_space hh.continuousOn hh.injOn).comp
      (φ.continuousOn_symm.mono hQt) fun q hq ↦ ⟨v q, hvmem q hq⟩
  have hZ : IsCompact (v '' tsupport β) := hβc.image_of_continuousOn (hvcont.mono hβQ)
  have hZsub : MapsTo h (v '' tsupport β) φ.source := by
    rintro _ ⟨q, hq, rfl⟩
    rw [(hvmem q (hβQ hq)).2]
    exact φ.map_target (hQt (hβQ hq))
  obtain ⟨Lβ, hLβ⟩ := (hβ.of_le (by simp) : ContDiff ℝ 1 β).lipschitzWith_of_hasCompactSupport
    hβc one_ne_zero
  obtain ⟨Mβ, hMβ⟩ := hβc.exists_bound_of_continuous hβ.continuous
  have hMβ0 : 0 ≤ Mβ := (norm_nonneg _).trans (hMβ 0)
  obtain ⟨η, hη, hηδ⟩ : ∃ η > (0 : ℝ), (2 * Lβ + Mβ + 1) * η = δ :=
    ⟨δ / (2 * Lβ + Mβ + 1), by positivity, by field_simp⟩
  filter_upwards [hh.eventually_secantMap_sub_le_chart hφ hφ' he hZ hZsub hη] with n hn
  set e' : F → F := fun q ↦ secantMap K e n (φ ∘ h) (v q) - q
  have hbd : ∀ q ∈ tsupport β, ‖e' q‖ ≤ η := fun q hq ↦ by
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 (hvmem q (hβQ hq)).1
    have := (hn s hs _ ⟨hxs, mem_image_of_mem v hq⟩).1
    rwa [hvu q (hβQ hq)] at this
  have hLip : ∀ q, ∀ᶠ y in 𝓝 q, ‖β y • e' y - β q • e' q‖ ≤ δ * ‖y - q‖ := by
    intro q
    by_cases hq : q ∈ tsupport β
    swap
    · filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 hq)] with y hy
      rw [hy, image_eq_zero_of_notMem_tsupport hq]
      simpa using by positivity
    have := hh.finite.to_subtype
    have hfaces := eventually_mem_iff_of_finite
      (s := fun t : K.faces ↦ convexHull ℝ ((t : Finset E) : Set E))
      (fun t ↦ t.1.finite_toSet.isClosed_convexHull ℝ) (v q)
    have hinc : ∀ᶠ z in 𝓝[K.space] (v q), ∀ s ∈ K.faces, z ∈ convexHull ℝ (s : Set E) →
        v q ∈ convexHull ℝ (s : Set E) ∧
          ‖(secantMap K e n (φ ∘ h) z - φ (h z)) - (secantMap K e n (φ ∘ h) (v q) - φ (h (v q)))‖ ≤
            η * ‖φ (h z) - φ (h (v q))‖ := by
      rw [eventually_all_finite hh.finite]
      intro s hs
      by_cases hqs : v q ∈ convexHull ℝ (s : Set E)
      · filter_upwards [nhdsWithin_le_nhds (eventually_nhdsWithin_iff.1
          (hn s hs _ ⟨hqs, mem_image_of_mem v hq⟩).2)] with z hz hzs
        exact ⟨hqs, hz hzs⟩
      · filter_upwards [nhdsWithin_le_nhds hfaces] with z hz hzs
        exact absurd (hz ⟨s, hs⟩ hzs) hqs
    have hv : Tendsto v (𝓝 q) (𝓝[K.space] (v q)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hvcont.continuousAt (hQ.mem_nhds (hβQ hq))),
        eventually_of_mem (hQ.mem_nhds (hβQ hq)) fun y hy ↦ (hvmem y hy).1⟩
    filter_upwards [hv.eventually hinc, hQ.mem_nhds (hβQ hq), Metric.ball_mem_nhds q zero_lt_one]
      with y hy hyQ hy1
    obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 (hvmem y hyQ).1
    have h1 : ‖e' y - e' q‖ ≤ η * ‖y - q‖ := by
      have := (hy s hs hys).2
      rwa [hvu y hyQ, hvu q (hβQ hq)] at this
    have h2 : ‖e' y‖ ≤ 2 * η := by
      have hd : ‖y - q‖ ≤ 1 := by
        rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hy1).le
      nlinarith [norm_le_norm_add_norm_sub' (e' y) (e' q), hbd q hq, norm_nonneg (y - q)]
    calc ‖β y • e' y - β q • e' q‖ = ‖(β y - β q) • e' y + β q • (e' y - e' q)‖ := by
          congr 1; module
      _ ≤ ‖β y - β q‖ * ‖e' y‖ + ‖β q‖ * ‖e' y - e' q‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, norm_smul]
      _ ≤ Lβ * ‖y - q‖ * (2 * η) + Mβ * (η * ‖y - q‖) := by
          gcongr
          · exact hLβ.norm_sub_le y q
          · exact hMβ q
      _ ≤ δ * ‖y - q‖ := by
          rw [← hηδ]
          nlinarith [norm_nonneg (y - q), mul_nonneg hη.le (norm_nonneg (y - q))]
  refine ⟨LipschitzWith.of_dist_le_mul fun a b ↦ ?_, fun q ↦ ?_⟩
  · rw [dist_eq_norm, dist_eq_norm]
    exact norm_sub_le_of_eventually_le (f := fun q ↦ β q • e' q) convex_univ
      (fun q _ ↦ by rw [nhdsWithin_univ]; exact hLip q) (mem_univ b) (mem_univ a)
  · by_cases hq : q ∈ tsupport β
    · rw [norm_smul, ← hηδ]
      calc ‖β q‖ * ‖e' q‖ ≤ Mβ * η := mul_le_mul (hMβ q) (hbd q hq) (norm_nonneg _) hMβ0
        _ ≤ (2 * Lβ + Mβ + 1) * η := by nlinarith [mul_nonneg Lβ.coe_nonneg hη.le]
    · simp [image_eq_zero_of_notMem_tsupport hq]

/-- For fine lattices the blend with the secant map is a homeomorphism of the manifold, close to
the identity in the chart, and carries the complex, subdivided so that the secant map is affine on
its faces, to a smooth complex. -/
theorem eventually_exists_perturbation [T2Space M] [FiniteDimensional ℝ F]
    (hh : IsSmoothComplex K h) (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, F) ∞ φ φ.source)
    (hφ' : ContMDiffOn 𝓘(ℝ, F) (𝓡 3) ∞ φ.symm φ.target) {N : ℕ} {e : Fin N → E}
    (he : IsVertexNumbering K e) {β : F → ℝ} (hβ : ContDiff ℝ ∞ β) (hβc : HasCompactSupport β)
    (hβQ : tsupport β ⊆ φ '' (φ.source ∩ interior (h '' K.space))) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ Ψ : M ≃ₜ M, (∀ p ∉ φ.symm '' tsupport β, Ψ p = p) ∧
      (∀ p ∈ φ.source, Ψ p ∈ φ.source ∧ φ (Ψ p) = φ p + β (φ p) •
          (secantMap K e n (φ ∘ h) (Function.invFunOn h K.space p) - φ p) ∧
        ‖φ (Ψ p) - φ p‖ ≤ δ) ∧
      ∀ K' : SimplicialComplex ℝ E, K'.faces.Finite → IsSubdivision K' K →
        EqOn (vertexMap K' (secantMap K e n (φ ∘ h))) (secantMap K e n (φ ∘ h)) K.space →
        IsSmoothComplex K' (Ψ ∘ h) := by
  classical
  set A := tsupport β
  have hAt : A ⊆ φ.target := fun q hq ↦ by
    obtain ⟨p, hp, rfl⟩ := hβQ hq
    exact φ.map_source hp.1
  obtain ⟨δ', hδ'0, hδ'1, hδ'⟩ : ∃ δ' : ℝ≥0, 0 < δ' ∧ δ' ≤ 1 / 2 ∧ (δ' : ℝ) ≤ δ :=
    ⟨min (1 / 2) ⟨δ, hδ.le⟩, lt_min (by norm_num) hδ, min_le_left _ _,
      NNReal.coe_le_coe.2 (min_le_right (1 / 2) (⟨δ, hδ.le⟩ : ℝ≥0))⟩
  filter_upwards [hh.eventually_lipschitzWith_displacement hφ hφ' he hβ hβc hβQ hδ'0]
    with n ⟨hLip, hG⟩
  set su := secantMap K e n (φ ∘ h)
  set D : F → F := fun q ↦ β q • (su (Function.invFunOn h K.space (φ.symm q)) - q)
  obtain ⟨Θ, hΘ⟩ := exists_homeomorph_add_of_lipschitzWith hLip
    (hδ'1.trans_lt (by norm_num))
  have hΘA : ∀ q ∉ A, Θ q = q := fun q hq ↦ by
    simp [hΘ, D, image_eq_zero_of_notMem_tsupport hq]
  obtain ⟨Ψ, hΨ, hΨid⟩ := exists_homeomorph_extend_chart φ hβc hAt Θ hΘA
  have hΨ' : ∀ p ∈ φ.source, φ (Ψ p) = φ p + β (φ p) •
      (su (Function.invFunOn h K.space p) - φ p) := fun p hp ↦ by
    rw [(hΨ p hp).2, hΘ]
    simp only [D, φ.left_inv hp]
  refine ⟨Ψ, hΨid, fun p hp ↦ ⟨(hΨ p hp).1, hΨ' p hp, ?_⟩, fun K' hK' hsub haff ↦ ⟨hK', ?_, ?_⟩⟩
  · rw [(hΨ p hp).2, hΘ, add_sub_cancel_left]
    exact (hG _).trans hδ'
  · rw [hsub.space_eq]
    exact Ψ.injective.comp_injOn hh.injOn
  intro s hs
  obtain ⟨t, ht, hst⟩ := hsub.exists_face s hs
  obtain ⟨g, O, hO, htO, hg, heq, hinj⟩ := hh.smooth t ht
  obtain ⟨a, ha⟩ := exists_affine_interpolation (K'.indep hs) su
  have hst' : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) :=
    convexHull_min hst (convex_convexHull ℝ _)
  have hspace : ∀ {x}, x ∈ convexHull ℝ (s : Set E) → x ∈ K.space := fun hx ↦
    K.convexHull_subset_space ht (hst' hx)
  have hsa : EqOn su a (convexHull ℝ (s : Set E)) := fun x hx ↦ by
    rw [← haff (hspace hx), vertexMap_eq_affine hs hx ha]
  let V : E → F := fun y ↦ φ (g y) + β (φ (g y)) • (a y - φ (g y))
  let g' : E → M := fun y ↦ if g y ∈ φ.source then φ.symm (V y) else g y
  set O₀ := O ∩ g ⁻¹' φ.source
  have hO₀ : IsOpen O₀ := hg.continuousOn.isOpen_inter_preimage hO φ.open_source
  set O₁ := O ∩ g ⁻¹' (φ.symm '' A)ᶜ
  have hO₁ : IsOpen O₁ := hg.continuousOn.isOpen_inter_preimage hO
    (hβc.image_of_continuousOn (φ.continuousOn_symm.mono hAt)).isClosed.isOpen_compl
  have hU : ContDiffOn ℝ ∞ (φ ∘ g) O₀ := contMDiffOn_iff_contDiffOn.1
    (hφ.comp (hg.mono inter_subset_left) fun x hx ↦ hx.2)
  have hV : ContDiffOn ℝ ∞ V O₀ :=
    hU.add ((hβ.comp_contDiffOn hU).smul (a.contDiff.contDiffOn.sub hU))
  set O₂ := O₀ ∩ V ⁻¹' φ.target
  have hO₂ : IsOpen O₂ := hV.continuousOn.isOpen_inter_preimage hO₀ φ.open_target
  have hg₁ : EqOn g' g O₁ := fun y hy ↦ by
    by_cases hys : g y ∈ φ.source
    · have : β (φ (g y)) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
        hy.2 ⟨φ (g y), h, φ.left_inv hys⟩
      simp [g', V, hys, this, φ.left_inv hys]
    · simp [g', hys]
  have hg₂ : EqOn g' (φ.symm ∘ V) O₂ := fun y hy ↦ if_pos hy.1.2
  have hsmooth : ContMDiffOn 𝓘(ℝ, E) (𝓡 3) ∞ g' (O₁ ∪ O₂) := by
    refine ContMDiffOn.union_of_isOpen ((hg.mono inter_subset_left).congr hg₁) ?_ hO₁ hO₂
    exact (hφ'.comp ((contMDiffOn_iff_contDiffOn.2 hV).mono inter_subset_left)
      fun y hy ↦ hy.2).congr hg₂
  -- on the face the blend is the perturbed map
  have hface : ∀ x ∈ convexHull ℝ (s : Set E), h x ∈ φ.source →
      φ (Ψ (h x)) = V x ∧ x ∈ O₂ := fun x hx hxs ↦ by
    have hgx : g x ∈ φ.source := heq (hst' hx) ▸ hxs
    have hval : φ (Ψ (h x)) = V x := by
      rw [hΨ' _ hxs, hh.injOn.leftInvOn_invFunOn (hspace hx), hsa hx, heq (hst' hx)]
    refine ⟨hval, ⟨⟨htO (hst' hx), hgx⟩, ?_⟩⟩
    rw [mem_preimage, ← hval]
    exact φ.map_source (hΨ _ hxs).1
  have hout : ∀ x ∈ convexHull ℝ (s : Set E), x ∉ O₁ → h x ∈ φ.source := by
    intro x hx hxO
    obtain ⟨q, hq, hqx⟩ : h x ∈ φ.symm '' A := by
      by_contra hxA
      exact hxO ⟨htO (hst' hx), by rwa [mem_preimage, ← heq (hst' hx)]⟩
    exact hqx ▸ φ.map_target (hAt hq)
  refine ⟨g', O₁ ∪ O₂, hO₁.union hO₂, fun x hx ↦ ?_, hsmooth, fun x hx ↦ ?_, fun x hx w hw h0 ↦ ?_⟩
  · by_cases hxO : x ∈ O₁
    · exact Or.inl hxO
    · exact Or.inr (hface x hx (hout x hx hxO)).2
  · by_cases hxs : h x ∈ φ.source
    · obtain ⟨hval, hx₂⟩ := hface x hx hxs
      rw [hg₂ hx₂, Function.comp_apply, Function.comp_apply, ← hval, φ.left_inv (hΨ _ hxs).1]
    · have hxA : h x ∉ φ.symm '' A := fun ⟨q, hq, hqx⟩ ↦ hxs (hqx ▸ φ.map_target (hAt hq))
      rw [Function.comp_apply, hΨid _ hxA]
      simp [g', ← heq (hst' hx), hxs]
  have hwt : w ∈ vectorSpan ℝ (t : Set E) :=
    vectorSpan_convexHull (t : Set E) ▸ vectorSpan_mono ℝ hst hw
  by_cases hxO : x ∈ O₁
  · have hev : g' =ᶠ[𝓝 x] g := eventually_of_mem (hO₁.mem_nhds hxO) hg₁
    rw [hev.mfderiv_eq] at h0
    exact hinj x (hst' hx) w hwt h0
  -- over the support the blend is bi-Lipschitz on the face
  have hxs := hout x hx hxO
  have hx₂ := (hface x hx hxs).2
  obtain ⟨c, hc, r, hr, hanti⟩ := hh.exists_antilipschitz_chart hφ hφ' ht (hst' hx) hxs
  have hVx : HasStrictFDerivAt V (fderiv ℝ V x) x :=
    (hV.contDiffAt (hO₀.mem_nhds hx₂.1)).hasStrictFDerivAt (by simp)
  refine eq_zero_of_antilipschitz hVx hx (half_pos hc) ?_ hw ?_
  · have hO₀' : ∀ᶠ y in 𝓝 x, y ∈ O₀ ∩ Metric.ball x r :=
      inter_mem (hO₀.mem_nhds hx₂.1) (Metric.ball_mem_nhds x hr)
    filter_upwards [hO₀'.prod_nhds hO₀'] with p ⟨hp₁, hp₂⟩ hp₁s hp₂s
    have hs₁ : h p.1 ∈ φ.source := by rw [heq (hst' hp₁s)]; exact hp₁.1.2
    have hs₂ : h p.2 ∈ φ.source := by rw [heq (hst' hp₂s)]; exact hp₂.1.2
    rw [← (hface _ hp₁s hs₁).1, ← (hface _ hp₂s hs₂).1, (hΨ _ hs₁).2, (hΨ _ hs₂).2, hΘ, hΘ]
    have h1 := hanti p.1 ⟨hst' hp₁s, hp₁.2⟩ p.2 ⟨hst' hp₂s, hp₂.2⟩
    have h2 := hLip.norm_sub_le (φ (h p.1)) (φ (h p.2))
    have h3 : ‖φ (h p.1) - φ (h p.2)‖ ≤
        ‖(φ (h p.1) + D (φ (h p.1))) - (φ (h p.2) + D (φ (h p.2)))‖ +
          ‖D (φ (h p.1)) - D (φ (h p.2))‖ := by
      refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
      congr 1; abel
    have h4 : (δ' : ℝ) ≤ 1 / 2 := by exact_mod_cast hδ'1
    nlinarith [norm_nonneg (φ (h p.1) - φ (h p.2))]
  · have hg'd : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) g' x :=
      (hsmooth.contMDiffAt ((hO₁.union hO₂).mem_nhds (Or.inr hx₂))).mdifferentiableAt (by simp)
    have hg's : g' x ∈ φ.source := by
      rw [hg₂ hx₂]; exact φ.map_target hx₂.2
    have hev : (φ ∘ g') =ᶠ[𝓝 x] V := eventually_of_mem (hO₂.mem_nhds hx₂) fun y hy ↦ by
      rw [Function.comp_apply, hg₂ hy, Function.comp_apply, φ.right_inv hy.2]
    have hφd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, F) φ (g' x) :=
      (hφ.mdifferentiableOn (by simp) _ hg's).mdifferentiableAt (φ.open_source.mem_nhds hg's)
    rw [← hev.fderiv_eq, ← mfderiv_eq_fderiv, mfderiv_comp x hφd hg'd]
    exact (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, F) φ (g' x)) h0).trans (map_zero _)

end IsSmoothComplex

end Canon
