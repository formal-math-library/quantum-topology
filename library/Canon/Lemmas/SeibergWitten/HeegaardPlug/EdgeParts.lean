/-
Fields along the surface of a disc that live near the edges of the pages.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.BadPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageMotion

/-!
# The surface of a disc at the edges of the pages

Fields along the surface of a holomorphic disc have a part in the pages and parts at the edges. Near
an edge, and behind it, there is only one of them.

## Main definitions

* `SeibergWitten.HeegaardPlug.collarPoint`: the points of the surface in the pages at an edge.
* `SeibergWitten.HeegaardPlug.AlignedField.IsEdgePart`: fields that live near an edge.

## Main results

* `SeibergWitten.HeegaardPlug.sum_edges`: cut-offs at the edges.
* `SeibergWitten.HeegaardPlug.curveIntegral_edges_le`: the norm of a field is bounded by its values
  in the pages and its parts near the edges.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer
open Manifold MeasureTheory Metric FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface
open SeibergWitten.LargeField SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open HeegaardFloer.CurveFamily (IsCurveFamily)
open scoped ComplexConjugate ContDiff ENNReal Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}

/-- The narrow strip at an edge. -/
theorem mem_Ioo_edge {j : Fin g ⊕ Fin g} {ε μ t : ℝ} (h1 : μ < (1 - 2 * ε + 2 * μ) * t)
    (h2 : μ < (1 - 2 * ε + 2 * μ) * (1 - t)) :
    ε - μ + (1 - 2 * ε + 2 * μ) * (1 / 2 + zeroSign j * (1 / 2 - t)) ∈ Ioo ε (1 - ε) := by
  cases j <;> simp only [zeroSign, Sum.elim_inl, Sum.elim_inr] <;> constructor <;> nlinarith

/-- A cut-off near an edge. -/
theorem exists_edgeCutoff {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t ≤ ℓ / 8, θ t = 1) ∧ ∀ t ≥ ℓ / 4, θ t = 0 := by
  refine ⟨fun t => Real.smoothTransition (2 - 8 * t / ℓ),
    Real.smoothTransition.contDiff.comp (by fun_prop), fun t ht => ?_, fun t ht => ?_⟩
  · refine Real.smoothTransition.one_of_one_le ?_
    rw [le_sub_comm, div_le_iff₀ hℓ]
    linarith
  · refine Real.smoothTransition.zero_of_nonpos ?_
    rw [sub_nonpos, le_div_iff₀ hℓ]
    linarith

/-- The part of a function on the strip away from the edges. -/
theorem cutoff_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ : ℝ → ℝ} {ℓ : ℝ}
    (hℓ : ℓ ≤ 1) (hθ : ContDiff ℝ ∞ θ) (hθ1 : ∀ t ≤ ℓ / 8, θ t = 1) (hθ0 : ∀ t ≥ ℓ / 4, θ t = 0)
    {X : ℝ × ℝ → E} (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X) :
    let X₁ (q : ℝ × ℝ) : E := (1 - θ q.1 - θ (1 - q.1)) • X q
    ContDiff ℝ ∞ X₁ ∧ HasCompactSupport X₁ ∧
      ∀ q ∈ tsupport X₁, q ∈ tsupport X ∧ q.1 ∈ Icc (ℓ / 8) (1 - ℓ / 8) := by
  intro X₁
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 - θ q.1 - θ (1 - q.1) := by fun_prop
  have h2 : HasCompactSupport X₁ :=
    HasCompactSupport.smul_left (f := fun q : ℝ × ℝ => 1 - θ q.1 - θ (1 - q.1)) hXc
  refine ⟨h1.smul hX, h2, fun q hq => ⟨?_, ?_⟩⟩
  · exact tsupport_smul_subset_right (fun q : ℝ × ℝ => 1 - θ q.1 - θ (1 - q.1)) X hq
  · refine closure_minimal (t := {q : ℝ × ℝ | q.1 ∈ Icc (ℓ / 8) (1 - ℓ / 8)}) (fun q hq => ?_)
      (isClosed_Icc.preimage continuous_fst) hq
    by_contra h
    refine hq ?_
    rw [mem_ofPred_eq, mem_Icc, not_and_or, not_le, not_le] at h
    obtain h | h := h
    · simp [X₁, hθ1 q.1 h.le, hθ0 (1 - q.1) (by linarith)]
    · simp [X₁, hθ1 (1 - q.1) (by linarith), hθ0 q.1 (by linarith)]

/-- A cut-off at an edge. -/
theorem exists_norm_cutoff_le {ℓ ℓ' : ℝ} (hℓ' : 0 < ℓ') {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθ0 : ∀ t ≥ ℓ' / 4, θ t = 0) {m : ℂ → ℂ} {K : ℝ}
    (hm : ContDiffOn ℝ ∞ m {z | z.re ∈ Ioo 0 ℓ'}) {L : ℂ →L[ℝ] ℝ}
    (hmK : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ' → ‖m z‖ ≤ K ∧ ‖fderiv ℝ m z‖ ≤ K ∧ |L (m z)| ≤ K * z.re) :
    let m' (z : ℂ) : ℂ := θ z.re • m z
    ∃ K₁, ContDiffOn ℝ ∞ m' {z | z.re ∈ Ioo 0 ℓ} ∧ ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      ‖m' z‖ ≤ K₁ ∧ ‖fderiv ℝ m' z‖ ≤ K₁ ∧ |L (m' z)| ≤ K₁ * z.re := by
  intro m'
  have hθ' : Continuous (fderiv ℝ θ) := hθ.continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 ℓ') hθ.continuous.continuousOn
  obtain ⟨B', hB'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 ℓ') hθ'.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hℓ'.le⟩)
  have hB0' : 0 ≤ B' := (norm_nonneg _).trans (hB' 0 ⟨le_rfl, hℓ'.le⟩)
  have hK : 0 ≤ K := (norm_nonneg _).trans
    (hmK ((ℓ' / 2 : ℝ) : ℂ) ⟨by simpa using hℓ', by simpa using hℓ'⟩).1
  have hU : IsOpen {z : ℂ | z.re ∈ Ioo 0 ℓ'} := isOpen_Ioo.preimage continuous_re
  have h1 (z : ℂ) (hz : ℓ' / 4 < z.re) : m' =ᶠ[𝓝 z] 0 := by
    filter_upwards [(isOpen_Ioi.preimage continuous_re).mem_nhds hz] with x hx
    simp [m', hθ0 x.re (le_of_lt hx)]
  have h2 (z : ℂ) (hz : z.re ∈ Ioo 0 ℓ') : HasFDerivAt m'
      (θ z.re • fderiv ℝ m z + ((fderiv ℝ θ z.re).comp reCLM).smulRight (m z)) z :=
    (((hθ.differentiable (by simp)) z.re).hasFDerivAt.comp z reCLM.hasFDerivAt).smul
      ((hm.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨B * K + B' * K, fun z hz => ContDiffAt.contDiffWithinAt ?_, fun z hz => ?_⟩
  · obtain hz' | hz' := lt_or_ge (ℓ' / 4) z.re
    · exact contDiffAt_const.congr_of_eventuallyEq (h1 z hz')
    · exact (hθ.contDiffAt.comp z reCLM.contDiff.contDiffAt).smul
        (hm.contDiffAt (hU.mem_nhds ⟨hz.1, by linarith⟩))
  · obtain hz' | hz' := lt_or_ge (ℓ' / 4) z.re
    · rw [(h1 z hz').eq_of_nhds, (h1 z hz').fderiv_eq]
      have := hz.1
      refine ⟨?_, ?_, ?_⟩ <;> simp <;> positivity
    · have hz₂ : z.re ∈ Ioo 0 ℓ' := ⟨hz.1, by linarith⟩
      have hz₃ := Ioo_subset_Icc_self hz₂
      obtain ⟨k1, k2, k3⟩ := hmK z hz₂
      have hz0 := hz.1
      rw [(h2 z hz₂).fderiv]
      refine ⟨?_, ?_, ?_⟩
      · rw [norm_smul]
        nlinarith [mul_le_mul (hB _ hz₃) k1 (norm_nonneg _) hB0, mul_nonneg hB0' hK]
      · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul]
          exact mul_le_mul (hB _ hz₃) k2 (norm_nonneg _) hB0
        · rw [ContinuousLinearMap.norm_smulRight_apply]
          refine mul_le_mul (((fderiv ℝ θ z.re).opNorm_comp_le reCLM).trans ?_) k1
            (norm_nonneg _) hB0'
          rw [reCLM_norm, mul_one]
          exact hB' _ hz₃
      · rw [show L (m' z) = θ z.re * L (m z) from map_smul _ _ _, abs_mul]
        have := mul_le_mul (hB _ hz₃) k3 (abs_nonneg _) hB0
        rw [Real.norm_eq_abs] at this
        nlinarith [mul_nonneg (mul_nonneg hB0' hK) hz0.le]

/-- The complex time at the points of tuples over a compact set is bounded below. -/
private theorem exists_le_norm_winding [T2Space S] [CompactSpace S]
    (F : PlugField o ι a b c thin T L) {q : ℂ → SymmetricProductSpace S g} {E : Set ℂ}
    (hE : IsCompact E) (hq : ContinuousOn q E)
    (h0 : ∀ ζ ∈ E, c.symm 0 ∉ points (q ζ)) :
    ∃ r > 0, ∀ ζ ∈ E, ∀ s ∈ points (q ζ), ∀ t, (s, t) ∈ F.page.source →
      r ≤ ‖F.winding (F.page (s, t))‖ := by
  set K : Set S := ⋃ k, (fun p : Fin g → S => p k) '' (mk ⁻¹' (q '' E)) with hK
  have hKc : IsCompact K := isCompact_iUnion fun k =>
    ((hE.image_of_continuousOn hq).isClosed.preimage mk.continuous).isCompact.image
      (continuous_apply k)
  have h1 (ζ : ℂ) (hζ : ζ ∈ E) (s : S) (hs : s ∈ points (q ζ)) : s ∈ K := by
    obtain ⟨x, hx⟩ := mk_surjective (q ζ)
    rw [← hx, mem_points_mk] at hs
    obtain ⟨k, rfl⟩ := hs
    exact mem_iUnion.2 ⟨k, x, ⟨ζ, hζ, hx.symm⟩, rfl⟩
  have h2 (s : S) (hs : s ∈ K) : (s, (3 / 2 : ℝ)) ∈ F.page.source := by
    obtain ⟨k, x, ⟨ζ, hζ, hx⟩, rfl⟩ := mem_iUnion.1 hs
    rw [F.page_source]
    refine ⟨fun h => h0 ζ hζ (hx ▸ mem_points_mk.2 ⟨k, h⟩), ⟨by norm_num, by norm_num⟩,
      fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩
  obtain ⟨r, hr, h3⟩ := hKc.exists_forall_le' (f := fun s => ‖F.winding (F.page (s, 3 / 2))‖)
    (a := 0) ((F.contMDiff_winding.continuous.comp_continuousOn
      (F.page.continuousOn.comp (by fun_prop) h2)).norm) fun s hs => by
        rw [F.winding_page _ (h2 s hs)]
        exact norm_pos_iff.2 (exp_ne_zero _)
  refine ⟨r, hr, fun ζ hζ s hs t ht => (h3 s (h1 ζ hζ s hs)).trans_eq ?_⟩
  have h4 (t : ℝ) : (2 * Real.pi / T * (F.height s + t * I) : ℂ).re =
      2 * Real.pi / T * F.height s := by
    rw [show (2 * Real.pi / T : ℂ) = ((2 * Real.pi / T : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
    simp
  rw [F.winding_page _ ht, F.winding_page _ (h2 s (h1 ζ hζ s hs)), norm_exp, norm_exp, h4, h4]

omit [ChartedSpace ℂ S] in
/-- At an edge the points of a tuple are on different circles. -/
theorem eq_of_edge_eq {q : SymmetricProductSpace S g} (hq : (points q).Nodup)
    {e : Fin g ⊕ Fin g → S} {i j : Fin g ⊕ Fin g}
    (he : ∀ p, p ∈ points q ↔ ∃ i, zeroSign i = zeroSign j ∧ p = e i)
    (hi : zeroSign i = zeroSign j) (h : e i = e j) : i = j := by
  classical
  have h1 (k : Fin g → Fin g ⊕ Fin g) (hk : ∀ i, zeroSign i = zeroSign j ↔ i ∈ range k) :
      Function.Injective (e ∘ k) := by
    have h2 : (points q).toFinset = Finset.univ.image (e ∘ k) := by
      ext p
      simp only [Multiset.mem_toFinset, he, hk, Finset.mem_image, Finset.mem_univ, true_and,
        exists_range_iff, Function.comp_apply, eq_comm]
    have h3 := congrArg Finset.card h2
    rw [Multiset.toFinset_card_of_nodup hq, card_points] at h3
    have h4 := Finset.card_image_iff.1 (h3.symm.trans (by simp) :
      (Finset.univ.image (e ∘ k)).card = Finset.univ.card)
    simpa using h4
  have h5 : ∃ k : Fin g → Fin g ⊕ Fin g, ∀ i, zeroSign i = zeroSign j ↔ i ∈ range k := by
    cases j with
    | inl j => exact ⟨Sum.inl, fun i => by cases i <;> simp [zeroSign]; norm_num⟩
    | inr j => exact ⟨Sum.inr, fun i => by cases i <;> simp [zeroSign]; norm_num⟩
  obtain ⟨k, hk⟩ := h5
  obtain ⟨m, rfl⟩ := (hk i).1 hi
  obtain ⟨n, rfl⟩ := (hk j).1 rfl
  exact congrArg k (h1 k hk h)

omit [ChartedSpace ℂ S] in
/-- Near an edge each point of a tuple is on one of the circles. -/
theorem sum_edges {q : SymmetricProductSpace S g} (hq : (points q).Nodup) {s : S}
    (hs : s ∈ points q) {e : Fin g ⊕ Fin g → S} {θ : ℝ → ℝ} {t ℓ : ℝ} (hθ : ∀ t ≥ ℓ, θ t = 0)
    (he : ∀ j : Fin g ⊕ Fin g, 1 / 2 - zeroSign j * (t - 1 / 2) < ℓ →
      ∀ p, p ∈ points q ↔ ∃ i, zeroSign i = zeroSign j ∧ p = e i) [DecidableEq S] :
    ∑ j, (if s = e j then θ (1 / 2 - zeroSign j * (t - 1 / 2)) else 0) = θ t + θ (1 - t) := by
  have h0 : Nonempty (Fin g) := by
    by_contra h
    rw [← Fin.pos_iff_nonempty, ← card_points q] at h
    exact h (Multiset.card_pos_iff_exists_mem.2 ⟨s, hs⟩)
  have h1 (k : Fin g → Fin g ⊕ Fin g) (hk : Function.Injective k)
      (hk' : ∀ i j, zeroSign i = zeroSign (k j) ↔ i ∈ range k) (r : ℝ)
      (hr : ∀ j, 1 / 2 - zeroSign (k j) * (t - 1 / 2) = r) :
      ∑ j, (if s = e (k j) then θ (1 / 2 - zeroSign (k j) * (t - 1 / 2)) else 0) = θ r := by
    simp only [hr]
    obtain hrℓ | hrℓ := lt_or_ge r ℓ
    · have h2 (j : Fin g) := he (k j) ((hr j).trans_lt hrℓ)
      obtain ⟨i, hi, hsi⟩ := (h2 h0.some s).1 hs
      obtain ⟨j, rfl⟩ := (hk' i _).1 hi
      rw [Finset.sum_eq_single j, if_pos hsi]
      · exact fun i _ hij => if_neg fun h => hij (hk (eq_of_edge_eq hq (h2 j)
          ((hk' _ _).2 (mem_range_self i)) (h.symm.trans hsi)))
      · simp
    · simp [hθ r hrℓ]
  have h2 := h1 Sum.inl Sum.inl_injective (fun i j => by cases i <;> simp [zeroSign]; norm_num)
    (1 - t) fun j => by simp only [zeroSign, Sum.elim_inl]; ring
  have h3 := h1 Sum.inr Sum.inr_injective (fun i j => by cases i <;> simp [zeroSign]; norm_num)
    t fun j => by simp only [zeroSign, Sum.elim_inr]; ring
  rw [Fintype.sum_sum_type, h2, h3, add_comm]

/-- **The bad points of a disc**: off finitely many points of the strip the tuples have different
points, none of them the puncture. This holds near each compact set without bad points, with a bound
for the complex time. -/
theorem exists_pages [RiemannSurface S] [Nonempty S] [CompactSpace S]
    (F : PlugField o ι a b c thin T L) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    {x y : SymmetricProductSpace S g}
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hca : ∀ i, c.symm 0 ∉ range (a i) ∪ range (b i)) :
    let good (q : ℝ × ℝ) : Prop :=
      (points (stripForm u q)).Nodup ∧ c.symm 0 ∉ points (stripForm u q)
    ∃ Z : Set (ℝ × ℝ), Z.Finite ∧ (∀ q ∈ Z, ¬good q) ∧ ∀ S₀ : Set ℂ, IsCompact S₀ →
      (∀ ζ ∈ S₀, (ζ.re, ζ.im) ∉ Z) → ∃ E : Set ℂ, S₀ ⊆ interior E ∧
        (∀ ζ ∈ E, ζ ∈ verticalStrip 0 1 → good (ζ.re, ζ.im)) ∧ ∃ r > 0, ∀ ζ ∈ E,
          ζ ∈ verticalStrip 0 1 → ∀ s ∈ points (stripForm u (ζ.re, ζ.im)), ∀ t,
            (s, t) ∈ F.page.source → r ≤ ‖F.winding (F.page (s, t))‖ := by
  intro good
  obtain ⟨Z, hZ, -, hZq⟩ := exists_finite_forall_nodup ha hb hu hhol hca
  have h1 (ζ : ℂ) (hζ : ζ.re ∈ Icc (0 : ℝ) 1) (hζZ : (ζ.re, ζ.im) ∉ {q ∈ Z | ¬good q}) :
      c.symm 0 ∉ points (stripForm u (ζ.re, ζ.im)) := by
    have h2 {γ : Fin g → Circle → S} (hγ : stripForm u (ζ.re, ζ.im) ∈ torus (range ∘ γ))
        (h3 : c.symm 0 ∈ points (stripForm u (ζ.re, ζ.im))) : ∃ i, c.symm 0 ∈ range (γ i) := by
      obtain ⟨t, ht, h4⟩ := hγ
      rw [← h4] at h3
      obtain ⟨k, hk⟩ := mem_points_mk.1 h3
      exact ⟨k, hk ▸ ht k⟩
    intro h3
    obtain h4 | h4 := hζ.1.eq_or_lt
    · obtain ⟨i, hi⟩ := h2 (h4 ▸ StripDisc.stripForm_mem_of_zero hu _) h3
      exact hca i (.inr hi)
    obtain h5 | h5 := hζ.2.eq_or_lt
    · obtain ⟨i, hi⟩ := h2 (h5 ▸ StripDisc.stripForm_mem_of_one hu _) h3
      exact hca i (.inl hi)
    · exact (by_contra fun h6 => hζZ ⟨by_contra fun h7 => h6 (hZq ζ ⟨h4, h5⟩ h7), h6⟩ :
        good (ζ.re, ζ.im)).2 h3
  refine ⟨{q ∈ Z | ¬good q}, hZ.subset (sep_subset _ _), fun q hq => hq.2, fun S₀ hS₀ hSZ => ?_⟩
  obtain ⟨E, hEc, hSE, hEZ⟩ := exists_compact_between hS₀
    (U := {ζ : ℂ | (ζ.re, ζ.im) ∉ {q ∈ Z | ¬good q}})
    ((hZ.subset (sep_subset _ _)).isClosed.isOpen_compl.preimage (by fun_prop)) hSZ
  obtain ⟨r, hr, h2⟩ := exists_le_norm_winding F (q := fun ζ => stripForm u (ζ.re, ζ.im))
    (hEc.inter_right (isClosed_Icc.preimage continuous_re))
    (((StripDisc.continuousOn_stripForm u).comp (by fun_prop) fun ζ hζ => ⟨hζ, mem_univ _⟩).mono
      inter_subset_right) fun ζ hζ => h1 ζ hζ.2 (hEZ hζ.1)
  exact ⟨E, hSE, fun ζ hζ hζ' => by_contra fun h3 =>
    hEZ hζ ⟨by_contra fun h4 => h3 (hZq ζ hζ' h4), h3⟩, r, hr,
      fun ζ hζ hζ' => h2 ζ ⟨hζ, hζ'.1.le, hζ'.2.le⟩⟩

/-- The point of the page at the edge `j` with the coordinate `f j z` in the collar. -/
def collarPoint (F : PlugField o ι a b c thin T L) (ε μ : ℝ) (P : Fin g ⊕ Fin g → ℂ → S)
    (f : Fin g ⊕ Fin g → ℂ → ℂ) (j : Fin g ⊕ Fin g) (z : ℂ) : ℝ × M :=
  F.pageMap (narrowPoint ε μ (⟨1 / 2 + zeroSign j * (1 / 2 - z.re), z.im⟩, P j (f j z)))

/-- The field `w` along the surface of a disc lives near the edge `j`: behind it, and in the pages
over the set `D` of the strip. Up to the distance `√(2 μ)` from the edge it is small in mean
square. -/
def AlignedField.IsEdgePart {F : PlugField o ι a b c thin T L} {A : Set M} {w₀ d₀ : ℝ}
    {H : Handle w₀ d₀} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
    (N : AlignedField F A H P ν ε δ μ B) (Ω : Set (ℝ × M)) (σ : ℝ → M → ℍ[ℝ]) (ℓ C : ℝ)
    (f : Fin g ⊕ Fin g → ℂ → ℂ) (D : Set (ℝ × ℝ)) (j : Fin g ⊕ Fin g) (w : ℝ → M → ℍ[ℝ]) : Prop :=
  ∃ (U K : Set ℂ) (F' : ℂ → ℝ × M) (h h' : ℂ → ℍ[ℝ]), IsOpen U ∧ IsCompact K ∧ K ⊆ U ∧
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F' U ∧ InjOn F' U ∧
    (∀ z ∈ U, F' z ∈ interior Ω ∧ σ (F' z).1 (F' z).2 = 0 ∧
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F' z (1 : ℂ) = tangentVector N.frame (F' z) (h z) ∧
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F' z I = tangentVector N.frame (F' z) (h' z) ∧
      LinearIndependent ℝ ![h z, h' z] ∧
      ((F' z).2 ∈ (N.handle j).target ∪
          N.line j '' {x ∈ lineDomain δ μ (-δ) (N.delay j) | 0 ≤ x.2} ∨
        z.re ∈ Ioo 0 (ℓ / 2) ∧ F' z = collarPoint F ε μ P f j (z + μ / (1 - 2 * ε + 2 * μ : ℝ)))) ∧
    (∀ z ∈ K, z.re ≤ √(2 * μ)) ∧
    (∀ t y, σ t y = 0 → w t y ≠ 0 → (t, y) ∈ F' '' K ∨ ∃ z : ℂ, z.re ∈ Ioo (√(2 * μ)) (ℓ / 2) ∧
      let z' := z + μ / (1 - 2 * ε + 2 * μ : ℝ)
      (1 / 2 + zeroSign j * (1 / 2 - z'.re), z'.im) ∈ D ∧
        (t, y) = collarPoint F ε μ P f j z') ∧
    ∫ z in K, ‖w (F' z).1 (F' z).2‖ ^ 2 * √(‖h z‖ ^ 2 * ‖h' z‖ ^ 2 - ⟪h z, h' z⟫ ^ 2) ≤ C * √μ

/-- An integral up to a line. -/
private theorem setIntegral_le_of_re_le {U K : Set ℂ} (hKU : K ⊆ U) (hK : MeasurableSet K)
    {s : ℝ} (hKs : ∀ z ∈ K, z.re ≤ s) {F G : ℂ → ℝ} (hF : IntegrableOn F {z ∈ U | z.re < s})
    (hF0 : ∀ z, 0 ≤ F z) (hG : ∀ z ∈ K, 0 ≤ G z ∧ G z ≤ F z) :
    ∫ z in K, G z ≤ ∫ z in {z ∈ U | z.re < s}, F z := by
  have h1 : K ≤ᵐ[volume] {z ∈ U | z.re < s} := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_setOf_re_eq s)] with z hz hzK
    exact ⟨hKU hzK, (hKs z hzK).lt_of_ne hz⟩
  exact (integral_mono_of_nonneg (ae_restrict_of_forall_mem hK fun z hz => (hG z hz).1)
    (hF.mono_set_ae h1) (ae_restrict_of_forall_mem hK fun z hz => (hG z hz).2)).trans
      (setIntegral_mono_set hF (.of_forall hF0) h1)

/-- **Fields near an edge**, in coordinates of the surface behind the edge. -/
theorem AlignedField.isEdgePart {F : PlugField o ι a b c thin T L} {A : Set M} {w₀ d₀ : ℝ}
    {H : Handle w₀ d₀} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
    {N : AlignedField F A H P ν ε δ μ B} {Ω : Set (ℝ × M)} {σ w : ℝ → M → ℍ[ℝ]}
    {ℓ C C' C₀ y₀ : ℝ}
    {f : Fin g ⊕ Fin g → ℂ → ℂ} {D : Set (ℝ × ℝ)} {j : Fin g ⊕ Fin g} {F₁ : ℂ → ℝ × M} {Q : Set ℂ}
    (hw : Continuous fun p : ℝ × M => w p.1 p.2) :
    let U := {z : ℂ | z.re ∈ Ioo y₀ (ℓ / 2)}
    InjOn F₁ U → ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F₁ U → IsCompact Q → Q ⊆ U →
    (∀ z ∈ U, F₁ z ∈ interior Ω ∧ σ (F₁ z).1 (F₁ z).2 = 0 ∧
      (∃ h h' : ℍ[ℝ], ‖h‖ ≤ C ∧ ‖h'‖ ≤ C ∧ LinearIndependent ℝ ![h, h'] ∧
        mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z (1 : ℂ) = tangentVector N.frame (F₁ z) h ∧
        mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z I = tangentVector N.frame (F₁ z) h') ∧
      (z.re ≤ 0 → (F₁ z).2 ∈ (N.handle j).target ∪
        N.line j '' {x ∈ lineDomain δ μ (-δ) (N.delay j) | 0 ≤ x.2}) ∧
      (0 < z.re → F₁ z = collarPoint F ε μ P f j (z + μ / (1 - 2 * ε + 2 * μ : ℝ)))) →
    (∀ z ∈ Q, √(2 * μ) < z.re → let z' := z + μ / (1 - 2 * ε + 2 * μ : ℝ)
      (1 / 2 + zeroSign j * (1 / 2 - z'.re), z'.im) ∈ D) →
    (∀ t y, σ t y = 0 → (t, y) ∉ F₁ '' Q → w t y = 0) →
    ∫ z in {z ∈ U | z.re < √(2 * μ)}, ‖w (F₁ z).1 (F₁ z).2‖ ^ 2 ≤ C' * √μ →
    C ^ 2 * C' ≤ C₀ → N.IsEdgePart Ω σ ℓ C₀ f D j w := by
  intro U hinj hsm hQ hQU hpt hQD hwQ hle hC
  have hUo : IsOpen U := isOpen_Ioo.preimage continuous_re
  have hc : ContinuousOn (fun z => ‖w (F₁ z).1 (F₁ z).2‖ ^ 2) U :=
    ((hw.comp_continuousOn hsm.continuousOn).norm).pow 2
  choose! h1 h2 h3 h4 using hpt
  choose! h h' k1 k2 k3 k4 k5 using h3
  refine ⟨U, Q ∩ {z | z.re ≤ √(2 * μ)}, F₁, h, h', hUo,
    hQ.inter_right (isClosed_Iic.preimage continuous_re), inter_subset_left.trans hQU, hsm, hinj,
    fun z hz => ⟨h1 z hz, h2 z hz, k4 z hz, k5 z hz, k3 z hz, ?_⟩, fun z hz => hz.2,
    fun t y h0 hy => ?_, ?_⟩
  · obtain h0 | h0 := le_or_gt z.re 0
    · exact .inl ((h4 z hz).1 h0)
    · exact .inr ⟨⟨h0, hz.2⟩, (h4 z hz).2 h0⟩
  · obtain ⟨z, hz, hzt⟩ := not_imp_comm.1 (hwQ t y h0) hy
    obtain hzμ | hzμ := le_or_gt z.re √(2 * μ)
    · exact .inl ⟨z, ⟨hz, hzμ⟩, hzt⟩
    · exact .inr ⟨z, ⟨hzμ, (hQU hz).2⟩, hQD z hz hzμ,
        hzt.symm.trans ((h4 z (hQU hz)).2 ((Real.sqrt_nonneg _).trans_lt hzμ))⟩
  · have h5 : IntegrableOn (fun z => ‖w (F₁ z).1 (F₁ z).2‖ ^ 2) U :=
      ((hc.mono hQU).integrableOn_compact hQ).of_forall_sdiff_eq_zero hUo.measurableSet
        fun z hz => by
          rw [hwQ _ _ (h2 z hz.1), norm_zero, zero_pow two_ne_zero]
          rintro ⟨z', hz', h⟩
          exact hz.2 (hinj (hQU hz') hz.1 h ▸ hz')
    refine (setIntegral_le_of_re_le (inter_subset_left.trans hQU) (hQ.isClosed.inter
      (isClosed_Iic.preimage continuous_re)).measurableSet (fun z hz => hz.2)
      ((h5.mono_set fun z hz => hz.1).const_mul (C ^ 2)) (fun z => by positivity) fun z hz =>
        ⟨by positivity, ?_⟩).trans ?_
    · rw [mul_comm]
      have hzU := hQU hz.1
      gcongr
      refine Real.sqrt_le_iff.2 ⟨sq_nonneg C, (sub_le_self _ (sq_nonneg _)).trans ?_⟩
      rw [sq (C ^ 2)]
      gcongr
      exacts [k1 z hzU, k2 z hzU]
    · rw [integral_const_mul]
      calc _ ≤ C ^ 2 * (C' * √μ) := by gcongr
        _ = C ^ 2 * C' * √μ := by ring
        _ ≤ _ := by gcongr

/-- The point `p` of the surface is behind the edge `j`, or at most at the distance `r` from it. -/
private def AlignedField.IsAtEdge {F : PlugField o ι a b c thin T L} {A : Set M} {w₀ d₀ : ℝ}
    {H : Handle w₀ d₀} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
    (N : AlignedField F A H P ν ε δ μ B) (f : Fin g ⊕ Fin g → ℂ → ℂ) (j : Fin g ⊕ Fin g) (r : ℝ)
    (p : ℝ × M) : Prop :=
  p.2 ∈ (N.handle j).target ∪ N.line j '' {x ∈ lineDomain δ μ (-δ) (N.delay j) | 0 ≤ x.2} ∨
    ∃ z : ℂ, z.re ∈ Ioc 0 r ∧ p = collarPoint F ε μ P f j (z + μ / (1 - 2 * ε + 2 * μ : ℝ))

/-- The points of a page, in coordinates `F₁` of the surface behind the edge `j`. -/
theorem exists_or_of_collarPoint {F : PlugField o ι a b c thin T L} {A : Set M} {w₀ d₀ : ℝ}
    {H : Handle w₀ d₀} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B ℓ : ℝ}
    {N : AlignedField F A H P ν ε δ μ B} {f : Fin g ⊕ Fin g → ℂ → ℂ} (hε : ε ∈ Ioc 0 (1 / 4))
    (hμ : 0 < μ) (hA : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    {j : Fin g ⊕ Fin g} (hPc : ∀ z : ℂ, |z.im| < δ → P j z ≠ c.symm 0)
    (hf : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ → |(f j z).im| < δ) (hℓ1 : ℓ ≤ 1) {y₀ : ℝ} (hy₀ : y₀ < 0)
    {F₁ : ℂ → ℝ × M} {ζ : ℂ} (hζ : ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε)) {s : S}
    (hs : s ≠ c.symm 0) :
    let μ₁ := μ / (1 - 2 * ε + 2 * μ)
    let r := 1 / 2 - zeroSign j * (ζ.re - 1 / 2)
    let p := F.pageMap (narrowPoint ε μ (ζ, s))
    μ₁ < ℓ / 4 → μ₁ < r → (∀ z : ℂ, z.re ∈ Ioo y₀ (ℓ / 2) → (z.re ≤ 0 →
      (F₁ z).2 ∈ (N.handle j).target ∪
        N.line j '' {x ∈ lineDomain δ μ (-δ) (N.delay j) | 0 ≤ x.2}) ∧
      (0 < z.re → F₁ z = collarPoint F ε μ P f j (z + μ / (1 - 2 * ε + 2 * μ : ℝ)))) →
    (∃ z : ℂ, z.re ∈ Ioo y₀ (ℓ / 2) ∧ z.re = r - μ₁ ∧
      (z + μ / (1 - 2 * ε + 2 * μ : ℝ) : ℂ) = ⟨r, ζ.im⟩ ∧ F₁ z = p ∧ s = P j (f j ⟨r, ζ.im⟩)) ∨
    p ∉ F₁ '' {z | z.re ∈ Ioo y₀ (ℓ / 2)} ∧ (s = P j (f j ⟨r, ζ.im⟩) → ℓ / 4 ≤ r) := by
  intro μ₁ r p hμℓ hμr hF₁
  have hc₁ : 0 < 1 - 2 * ε + 2 * μ := by linarith [hε.2]
  have hμ0 : 0 < μ₁ := div_pos hμ hc₁
  have hμc : (1 - 2 * ε + 2 * μ) * μ₁ = μ := mul_div_cancel₀ _ hc₁.ne'
  have hsign : zeroSign j * zeroSign j = 1 := by cases j <;> norm_num [zeroSign]
  have hζr : ζ.re = 1 / 2 + zeroSign j * (1 / 2 - r) := by
    linear_combination -(ζ.re - 1 / 2) * hsign
  have hre (z : ℂ) : (z + μ / (1 - 2 * ε + 2 * μ : ℝ) : ℂ) = ⟨z.re + μ₁, z.im⟩ := by
    rw [← ofReal_div]
    exact Complex.ext (by rw [add_re, ofReal_re]) (by rw [add_im, ofReal_im, add_zero])
  by_cases hU : p ∈ F₁ '' {z | z.re ∈ Ioo y₀ (ℓ / 2)}
  · obtain ⟨z, hz, hzp⟩ := hU
    obtain ⟨h1, h2⟩ := F.mem_source_narrowPoint hε (x := (ζ, s)) ⟨hζ, hs⟩
    have hz0 : 0 < z.re := by
      by_contra h
      have h3 := (hF₁ z hz).1 (not_lt.1 h)
      rw [hzp] at h3
      exact N.page_notMem hμ hA h1 h2 j h3
    have h3 := (hF₁ z hz).2 hz0
    rw [hre, collarPoint] at h3
    have h5 : z.re + μ₁ ∈ Ioo 0 ℓ := ⟨by positivity, by linarith [hz.2]⟩
    have h6 := F.pageMap_narrowPoint_inj hε (x := (ζ, s)) ⟨hζ, hs⟩ hμ
      (y := (⟨1 / 2 + zeroSign j * (1 / 2 - (z.re + μ₁)), z.im⟩, P j (f j ⟨z.re + μ₁, z.im⟩)))
      ⟨mem_Ioo_edge (by nlinarith) (by nlinarith [hz.2]), hPc _ (hf ⟨z.re + μ₁, z.im⟩ h5)⟩
        (hzp.symm.trans h3)
    have h7 : ζ = ⟨1 / 2 + zeroSign j * (1 / 2 - (z.re + μ₁)), z.im⟩ := congrArg Prod.fst h6
    have h8 : z.re + μ₁ = r := by
      simp only [r, h7]
      linear_combination (1 / 2 - (z.re + μ₁)) * hsign
    have h9 : ζ.im = z.im := by rw [h7]
    refine .inl ⟨z, hz, by linarith, by rw [hre, h8, h9], hzp, ?_⟩
    rw [← h8, h9]
    exact congrArg Prod.snd h6
  · refine .inr ⟨hU, fun h => ?_⟩
    by_contra! h2
    have hz : (⟨r - μ₁, ζ.im⟩ : ℂ).re ∈ Ioo y₀ (ℓ / 2) :=
      ⟨by linarith [show y₀ < r - μ₁ by linarith], by linarith [show r - μ₁ < ℓ / 2 by linarith]⟩
    refine hU ⟨_, hz, ?_⟩
    rw [(hF₁ _ hz).2 (by linarith [show 0 < r - μ₁ by linarith]), hre, collarPoint]
    simp only [sub_add_cancel, ← hζr, p, h]

section Places

variable {F : PlugField o ι a b c thin T L} {A : Set M} {w₀ d₀ : ℝ}
  {H : Handle w₀ d₀} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B ℓ : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {f : Fin g ⊕ Fin g → ℂ → ℂ} (hε : ε ∈ Ioc 0 (1 / 4))
  (hμ : 0 < μ) (hA : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
  (hPc : ∀ (j : Fin g ⊕ Fin g) (z : ℂ), |z.im| < δ → P j z ≠ c.symm 0)
  (hf : ∀ (j : Fin g ⊕ Fin g) (z : ℂ), z.re ∈ Ioo 0 ℓ → |(f j z).im| < δ)
include hε hμ hA hPc hf

/-- The points of a page near an edge. -/
private theorem exists_of_isAtEdge {j : Fin g ⊕ Fin g} {r : ℝ}
    (hr : r + μ / (1 - 2 * ε + 2 * μ) < ℓ) (hr1 : r + 2 * (μ / (1 - 2 * ε + 2 * μ)) < 1) {ζ : ℂ}
    (hζ : ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε)) {s : S} (hs : s ≠ c.symm 0)
    (h : N.IsAtEdge f j r (F.pageMap (narrowPoint ε μ (ζ, s)))) :
    ∃ z : ℂ, z.re ∈ Ioc 0 r ∧ let z' := z + μ / (1 - 2 * ε + 2 * μ : ℝ)
      z'.re = z.re + μ / (1 - 2 * ε + 2 * μ) ∧
        ζ = ⟨1 / 2 + zeroSign j * (1 / 2 - z'.re), z'.im⟩ ∧ s = P j (f j z') := by
  have hc₁ : 0 < 1 - 2 * ε + 2 * μ := by linarith [hε.2]
  have hμc : (1 - 2 * ε + 2 * μ) * (μ / (1 - 2 * ε + 2 * μ)) = μ := mul_div_cancel₀ _ hc₁.ne'
  have hμ0 : 0 < μ / (1 - 2 * ε + 2 * μ) := by positivity
  obtain ⟨h1, h2⟩ := F.mem_source_narrowPoint hε (x := (ζ, s)) ⟨hζ, hs⟩
  obtain h | ⟨z, hz, hp⟩ := h
  · exact (N.page_notMem hμ hA h1 h2 j h).elim
  have hz1 : (z + μ / (1 - 2 * ε + 2 * μ : ℝ) : ℂ).re = z.re + μ / (1 - 2 * ε + 2 * μ) := by
    rw [← ofReal_div, add_re, ofReal_re]
  refine ⟨z, hz, hz1, ?_⟩
  have h3 := F.pageMap_narrowPoint_inj hε (x := (ζ, s)) ⟨hζ, hs⟩ hμ
    (y := (⟨1 / 2 + zeroSign j * (1 / 2 - (z + μ / (1 - 2 * ε + 2 * μ : ℝ) : ℂ).re),
      (z + μ / (1 - 2 * ε + 2 * μ : ℝ) : ℂ).im⟩, P j (f j (z + μ / (1 - 2 * ε + 2 * μ : ℝ)))))
    ⟨mem_Ioo_edge (by rw [hz1]; nlinarith [hz.1]) (by rw [hz1]; nlinarith [hz.2]),
      hPc j _ (hf j _ (by rw [hz1]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩))⟩ hp
  exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩

/-- The parts of the surface at two edges do not meet. -/
private theorem disjoint_isAtEdge {ℓ₀ : ℝ} (hℓ₀ : ℓ₀ ≤ ℓ)
    (hfq : ∀ (j : Fin g ⊕ Fin g) (z : ℂ), z.re ∈ Ioo 0 ℓ → ∀ p,
      p ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - z.re), z.im)) ↔
        ∃ i, zeroSign i = zeroSign j ∧ p = P i (f i z))
    (hn : ∀ (j : Fin g ⊕ Fin g) (z : ℂ), z.re ∈ Ioo 0 ℓ₀ →
      (points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - z.re), z.im))).Nodup)
    {i j : Fin g ⊕ Fin g} (hij : i ≠ j) {r r' : ℝ} (hr : r + μ / (1 - 2 * ε + 2 * μ) < ℓ)
    (hr' : r' + μ / (1 - 2 * ε + 2 * μ) < ℓ₀) (hrr : r + r' + 2 * (μ / (1 - 2 * ε + 2 * μ)) < 1)
    (hr0 : 0 ≤ r) (hr0' : 0 ≤ r') {p : ℝ × M} (hi : N.IsAtEdge f i r p)
    (hj : N.IsAtEdge f j r' p) : False := by
  set μ₁ := μ / (1 - 2 * ε + 2 * μ) with hμ₁
  have hc₁ : 0 < 1 - 2 * ε + 2 * μ := by linarith [hε.2]
  have hμ₀ : 0 < μ₁ := by positivity
  have hμc : (1 - 2 * ε + 2 * μ) * μ₁ = μ := mul_div_cancel₀ _ hc₁.ne'
  have hre (z : ℂ) : (z + μ / (1 - 2 * ε + 2 * μ : ℝ) : ℂ).re = z.re + μ₁ := by
    rw [← ofReal_div, add_re, ofReal_re]
  -- the points of the pages
  have h1 (z z' : ℂ) (hz : z.re ∈ Ioc μ₁ (r + μ₁)) (hz' : z'.re ∈ Ioc μ₁ (r' + μ₁))
      (h1 : (⟨1 / 2 + zeroSign i * (1 / 2 - z.re), z.im⟩ : ℂ) =
        ⟨1 / 2 + zeroSign j * (1 / 2 - z'.re), z'.im⟩)
      (h2 : P i (f i z) = P j (f j z')) : False := by
    have h3 : 1 / 2 + zeroSign i * (1 / 2 - z.re) = 1 / 2 + zeroSign j * (1 / 2 - z'.re) :=
      congrArg Complex.re h1
    have h5 : z.im = z'.im := by
      have := congrArg Complex.im h1
      exact this
    have hz₂ : z'.re ∈ Ioo 0 ℓ₀ := ⟨hμ₀.trans hz'.1, by linarith [hz'.2]⟩
    have h4 (hs : zeroSign i = zeroSign j) (h6 : z.re = z'.re) : False := by
      obtain rfl : z = z' := Complex.ext h6 h5
      exact hij (eq_of_edge_eq (hn j z hz₂) (e := fun i => P i (f i z))
        (hfq j z ⟨hz₂.1, hz₂.2.trans_le hℓ₀⟩) hs h2)
    cases i <;> cases j <;> simp only [zeroSign, Sum.elim_inl, Sum.elim_inr] at h3 h4
    · exact h4 trivial (by linarith)
    · linarith [hz.2, hz'.2]
    · linarith [hz.2, hz'.2]
    · exact h4 trivial (by linarith)
  have h2 (j : Fin g ⊕ Fin g) (z : ℂ) (r : ℝ) (hz : z.re ∈ Ioc 0 r) (hr : r + μ₁ < ℓ)
      (hr1 : r + 2 * μ₁ < 1) : let z' := z + μ / (1 - 2 * ε + 2 * μ : ℝ)
        ε - μ + (1 - 2 * ε + 2 * μ) * (1 / 2 + zeroSign j * (1 / 2 - z'.re)) ∈ Ioo ε (1 - ε) ∧
          P j (f j z') ≠ c.symm 0 ∧ z'.re ∈ Ioc μ₁ (r + μ₁) := by
    intro z'
    rw [hre]
    exact ⟨mem_Ioo_edge (by nlinarith [hz.1]) (by nlinarith [hz.2]), hPc j _ (hf j _ (by
      rw [hre]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)), by linarith [hz.1], by linarith [hz.2]⟩
  obtain hi' | ⟨z, hz, rfl⟩ := id hi
  · obtain hj' | ⟨z, hz, rfl⟩ := id hj
    · have h3 (i : Fin g ⊕ Fin g) : (N.handle i).target ∪
          N.line i '' {x ∈ lineDomain δ μ (-δ) (N.delay i) | 0 ≤ x.2} ⊆
          (N.handle i).target ∪ N.line i '' lineDomain δ μ (-δ) (N.delay i) :=
        union_subset_union_right _ (image_mono fun x hx => hx.1)
      exact disjoint_left.1 (N.disjoint hij) (h3 i hi') (h3 j hj')
    · obtain ⟨h3, h4, h5⟩ := h2 j z r' hz (hr'.trans_le hℓ₀) (by linarith)
      obtain ⟨z', hz', h6, h7, h8⟩ := exists_of_isAtEdge hε hμ hA hPc hf hr (by linarith)
        (ζ := ⟨1 / 2 + zeroSign j * (1 / 2 - (z + μ / (1 - 2 * ε + 2 * μ : ℝ) : ℂ).re),
          (z + μ / (1 - 2 * ε + 2 * μ : ℝ) : ℂ).im⟩) h3 h4 hi
      exact h1 _ _ (by rw [h6]; exact ⟨by linarith [hz'.1], by linarith [hz'.2]⟩) h5 h7.symm
        h8.symm
  · obtain ⟨h3, h4, h5⟩ := h2 i z r hz hr (by linarith)
    obtain ⟨z', hz', h6, h7, h8⟩ := exists_of_isAtEdge hε hμ hA hPc hf (hr'.trans_le hℓ₀)
      (by linarith)
      (ζ := ⟨1 / 2 + zeroSign i * (1 / 2 - (z + μ / (1 - 2 * ε + 2 * μ : ℝ) : ℂ).re),
        (z + μ / (1 - 2 * ε + 2 * μ : ℝ) : ℂ).im⟩) h3 h4 hj
    exact h1 _ _ h5 (by rw [h6]; exact ⟨by linarith [hz'.1], by linarith [hz'.2]⟩) h7 h8

variable {Ω : Set (ℝ × M)} {σ : ℝ → M → ℍ[ℝ]} {C : Fin g ⊕ Fin g → ℝ} {D : Set (ℝ × ℝ)}
  {w : Fin g ⊕ Fin g → ℝ → M → ℍ[ℝ]}

omit hε hμ hA hPc hf in
/-- The support of a field at an edge. -/
private theorem AlignedField.IsEdgePart.isAtEdge {j : Fin g ⊕ Fin g} {C : ℝ} {w : ℝ → M → ℍ[ℝ]}
    (hw : N.IsEdgePart Ω σ ℓ C f D j w) {t : ℝ} {y : M} (h0 : σ t y = 0) (hy : w t y ≠ 0) :
    N.IsAtEdge f j (ℓ / 2) (t, y) := by
  obtain ⟨U, K, F', h, h', -, -, hKU, -, -, h1, -, h2, -⟩ := hw
  obtain ⟨z, hz, hzt⟩ | ⟨z, hz, -, h3⟩ := h2 t y h0 hy
  · rw [← hzt]
    exact (h1 z (hKU hz)).2.2.2.2.2.imp_right fun h3 => ⟨z, Ioo_subset_Ioc_self h3.1, h3.2⟩
  · exact .inr ⟨z, ⟨(Real.sqrt_nonneg _).trans_lt hz.1, hz.2.le⟩, h3⟩

/-- Near an edge only the field of this edge is not zero. -/
private theorem add_sum_eq_of_isAtEdge {ℓ₀ : ℝ} (hℓ1 : ℓ ≤ 1) (hℓ₀ : ℓ₀ ≤ ℓ)
    (hμℓ : √(2 * μ) + 2 * (μ / (1 - 2 * ε + 2 * μ)) < ℓ₀ / 2)
    (hfq : ∀ (j : Fin g ⊕ Fin g) (z : ℂ), z.re ∈ Ioo 0 ℓ → ∀ p,
      p ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - z.re), z.im)) ↔
        ∃ i, zeroSign i = zeroSign j ∧ p = P i (f i z))
    (hn : ∀ (j : Fin g ⊕ Fin g) (z : ℂ), z.re ∈ Ioo 0 ℓ₀ →
      (points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - z.re), z.im))).Nodup)
    (hw : ∀ j, N.IsEdgePart Ω σ ℓ (C j) f D j (w j))
    {w₁ : ℝ → M → ℍ[ℝ]} {ρ₁ : ℝ} (hρ₁ : √(2 * μ) + 2 * (μ / (1 - 2 * ε + 2 * μ)) < ρ₁)
    (hw₁ : ∀ t y, σ t y = 0 → w₁ t y ≠ 0 → ∃ ζ : ℂ, ζ.re ∈ Icc ρ₁ (1 - ρ₁) ∧ ∃ s ≠ c.symm 0,
      F.pageMap (narrowPoint ε μ (ζ, s)) = (t, y)) {j : Fin g ⊕ Fin g} {p : ℝ × M}
    (h0 : σ p.1 p.2 = 0) (hp : N.IsAtEdge f j √(2 * μ) p) :
    w₁ p.1 p.2 + ∑ i, w i p.1 p.2 = w j p.1 p.2 := by
  have hc₁ : 0 < 1 - 2 * ε + 2 * μ := by linarith [hε.2]
  have hμ₁ : 0 < μ / (1 - 2 * ε + 2 * μ) := by positivity
  have hμ₂ : 0 ≤ √(2 * μ) := Real.sqrt_nonneg _
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hij => ?_, add_eq_right]
  · by_contra h
    obtain ⟨ζ, hζ, s, hs, h1⟩ := hw₁ _ _ h0 h
    have hζ1 : ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) := by
      have hμc : (1 - 2 * ε + 2 * μ) * (μ / (1 - 2 * ε + 2 * μ)) = μ := mul_div_cancel₀ _ hc₁.ne'
      constructor <;> nlinarith [hζ.1, hζ.2]
    obtain ⟨z, hz, h2, h3, -⟩ := exists_of_isAtEdge hε hμ hA hPc hf (r := √(2 * μ)) (by linarith)
      (by linarith) hζ1 hs (by rw [h1]; exact hp)
    have h4 : ζ.re = _ := congrArg Complex.re h3
    dsimp only at h4
    rw [h4, h2] at hζ
    cases j <;> simp only [zeroSign, Sum.elim_inl, Sum.elim_inr] at hζ <;>
      linarith [hζ.1, hζ.2, hz.1, hz.2]
  · by_contra h
    exact disjoint_isAtEdge hε hμ hA hPc hf hℓ₀ hfq hn hij (r := ℓ / 2) (r' := √(2 * μ))
      (by linarith) (by linarith) (by linarith) (by linarith) hμ₂ ((hw i).isAtEdge h0 h) hp

end Places

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S]
  [CompactSpace S] [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y : SymmetricProductSpace S g}
  {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ} {ξ : StripSections g p}

/-- **The norm of a field** along the surface of a disc is bounded by its values in the pages and
its parts near the edges. -/
theorem curveIntegral_edges_le (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hca : ∀ i, c.symm 0 ∉ range (a i) ∪ range (b i))
    (hz : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm u (ζ.re, ζ.im)) ζ)
    {A : Set M} {w₀ d₀ : ℝ} {H : Handle w₀ d₀} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {δ μ B ℓ ℓ₀ : ℝ} {N : AlignedField F A H P ν ε δ μ B}
    (hμ : μ ∈ Ioc 0 (ε / 2)) {v : ℝ → M → Fin 3 → ℝ} {τ : (y : M) → TangentSpace (𝓡 3) y}
    {Ω : Set (ℝ × M)} {σ P' B' : ℝ → M → ℍ[ℝ]} {d : ℝ} {foot : ℝ × M → ℝ × M}
    {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hS : IsCurveSetting N.isFrame τ v Ω σ P' B' d foot R')
    (hσ : IsPageSection F ε μ u N.frame v Ω σ)
    -- the edges
    (hA : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hPc : ∀ (j : Fin g ⊕ Fin g) (z : ℂ), |z.im| < δ → P j z ≠ c.symm 0)
    {f : Fin g ⊕ Fin g → ℂ → ℂ}
    (hf : ∀ (j : Fin g ⊕ Fin g) (z : ℂ), z.re ∈ Ioo 0 ℓ → |(f j z).im| < δ) (hℓ1 : ℓ ≤ 1)
    (hℓ₀ : ℓ₀ ∈ Ioc 0 ℓ) (hμℓ : √(2 * μ) + 2 * (μ / (1 - 2 * ε + 2 * μ)) < ℓ₀ / 8)
    (hfq : ∀ (j : Fin g ⊕ Fin g) (z : ℂ), z.re ∈ Ioo 0 ℓ → ∀ p,
      p ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - z.re), z.im)) ↔
        ∃ i, zeroSign i = zeroSign j ∧ p = P i (f i z))
    (hn : ∀ (j : Fin g ⊕ Fin g) (z : ℂ), z.re ∈ Ioo 0 ℓ₀ →
      (points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - z.re), z.im))).Nodup)
    -- the pages
    {E S₀ : Set ℂ} (hS₀ : IsCompact S₀) (hSE : S₀ ⊆ interior E)
    (hE : ∀ ζ ∈ E, ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) →
      (points (stripForm u (ζ.re, ζ.im))).Nodup ∧ ∀ s ∈ points (stripForm u (ζ.re, ζ.im)),
        s ≠ c.symm 0 ∧ F.pageMap (narrowPoint ε μ (ζ, s)) ∈ interior Ω)
    -- the parts of the field
    {D : Set (ℝ × ℝ)} (hDS : ∀ ζ : ℂ, (ζ.re, ζ.im) ∈ D → ζ ∈ S₀) {C : Fin g ⊕ Fin g → ℝ}
    {w : Fin g ⊕ Fin g → ℝ → M → ℍ[ℝ]} (hw : ∀ j, N.IsEdgePart Ω σ ℓ (C j) f D j (w j))
    {w₁ w₂ : ℝ → M → ℍ[ℝ]} (hw₁ : ∀ t y, σ t y = 0 → w₁ t y ≠ 0 →
      ∃ ζ ∈ S₀, ζ.re ∈ Icc (ℓ₀ / 8) (1 - ℓ₀ / 8) ∧
        ∃ s ∈ points (stripForm u (ζ.re, ζ.im)), F.pageMap (narrowPoint ε μ (ζ, s)) = (t, y))
    (hw₂ : IsTestField univ w₂) (h12 : ∀ t y, w₂ t y = w₁ t y + ∑ j, w j t y)
    -- the bound in the pages
    {f₀ : ℂ → ℝ} (hf₀ : IntegrableOn (fun ζ => f₀ ζ ^ 2) (verticalStrip 0 1))
    (hle : let x₁ := μ / (1 - 2 * ε + 2 * μ) + √(2 * μ)
      ∀ ζ ∈ interior E, ζ.re ∈ Ioo x₁ (1 - x₁) → ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ∀ (c' : ℂ) (r : ℝ), closedBall c' r ⊆ φ.target →
      stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g →
      let p (ζ : ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ
        (ζ, φ.symm (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))))
      ∀ h : ℍ[ℝ],
        mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ (1 : ℂ) = tangentVector N.frame (p ζ) h →
          ‖w₂ (p ζ).1 (p ζ).2‖ * ‖h‖ ≤ f₀ ζ) :
    curveIntegral N.frame σ foot (fun t y => ‖w₂ t y‖ ^ 2) ≤
      g * (∫ ζ in verticalStrip 0 1, f₀ ζ ^ 2) + ∑ j, C j * √μ := by
  have hc₁ : 0 < 1 - 2 * ε + 2 * μ := by linarith [hε.2, hμ.1]
  have hμ₁ : 0 < μ / (1 - 2 * ε + 2 * μ) := div_pos hμ.1 hc₁
  have hμ₂ : 0 < √(2 * μ) := Real.sqrt_pos.2 (by linarith [hμ.1])
  have hμc : (1 - 2 * ε + 2 * μ) * (μ / (1 - 2 * ε + 2 * μ)) = μ := mul_div_cancel₀ _ hc₁.ne'
  have hℓ₀1 : ℓ₀ ≤ 1 := hℓ₀.2.trans hℓ1
  have hnarrow (ζ : ℂ) (hζ : ζ.re ∈ Icc (μ / (1 - 2 * ε + 2 * μ) + √(2 * μ))
      (1 - (μ / (1 - 2 * ε + 2 * μ) + √(2 * μ)))) :
      ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) := by
    constructor <;> nlinarith [hζ.1, hζ.2]
  choose U K F' k k' hU hK hKU hsm hinj hpt hKμ hcov hKle using hw
  refine (curveIntegral_norm_sq_le F hε hF ha hb hu h hhol hξ hca hz hμ hS hσ hS₀ hSE hE
    (x₁ := μ / (1 - 2 * ε + 2 * μ) + √(2 * μ)) (by linarith) hw₂ hf₀ hle
    (U := U) (K := K) (F' := F') (h' := k) (h'' := k') (fun j => ⟨hU j, hK j, hKU j, hsm j, hinj j,
      fun z hz => ⟨(hpt j z hz).1, (hpt j z hz).2.1, (hpt j z hz).2.2.1, (hpt j z hz).2.2.2.1,
        (hpt j z hz).2.2.2.2.1⟩⟩) fun t y h0 hy => ?_).trans (add_le_add_right
          (Finset.sum_le_sum fun j _ => ?_) _)
  · by_cases hs' : w₁ t y = 0
    · obtain ⟨j, hj⟩ : ∃ j, w j t y ≠ 0 := by
        by_contra! h
        exact hy (by rw [h12, hs', Finset.sum_eq_zero fun j _ => h j, add_zero])
      obtain h | ⟨z, hz, hzD, h⟩ := hcov j t y h0 hj
      · exact .inl ⟨j, h⟩
      have hz1 : (z + μ / (1 - 2 * ε + 2 * μ : ℝ) : ℂ).re = z.re + μ / (1 - 2 * ε + 2 * μ) := by
        rw [← ofReal_div, add_re, ofReal_re]
      refine .inr ⟨⟨_, _⟩, hDS ⟨_, _⟩ hzD, ?_, _, (hfq j _ ?_ _).2 ⟨j, rfl, rfl⟩, h.symm⟩
      · rw [hz1]
        cases j <;> simp only [zeroSign, Sum.elim_inl, Sum.elim_inr] <;> constructor <;>
          linarith [hz.1, hz.2, hℓ₀.2]
      · rw [hz1]
        exact ⟨by linarith [hz.1], by linarith [hz.2, hℓ₀.2]⟩
    · obtain ⟨ζ, k1, k2, k3⟩ := hw₁ t y h0 hs'
      exact .inr ⟨ζ, k1, ⟨by linarith [k2.1], by linarith [k2.2]⟩, k3⟩
  · refine (setIntegral_congr_fun (hK j).measurableSet fun z hz => ?_).trans_le (hKle j)
    obtain ⟨-, k1, -, -, -, k2⟩ := hpt j z (hKU j hz)
    have k3 := add_sum_eq_of_isAtEdge hε hμ.1 hA hPc hf hℓ1 hℓ₀.2 (by linarith) hfq hn
      (fun j => ⟨U j, K j, F' j, k j, k' j, hU j, hK j, hKU j, hsm j, hinj j, hpt j, hKμ j, hcov j,
        hKle j⟩) hμℓ (fun t y h0 hy => by
          obtain ⟨ζ, k3, k4, s', k5, k6⟩ := hw₁ t y h0 hy
          exact ⟨ζ, k4, s', ((hE ζ (interior_subset (hSE k3)) (hnarrow ζ ⟨by linarith [k4.1],
            by linarith [k4.2]⟩)).2 s' k5).1, k6⟩) (j := j) k1
              (k2.imp_right fun k3 => ⟨z, ⟨k3.1.1, hKμ j z hz⟩, k3.2⟩)
    rw [h12, k3]

end SeibergWitten.HeegaardPlug
