/-
A homogeneous Hamiltonian isotopy over a compact set is a composition of chart fragments.
-/
import Canon.Lemmas.MicrolocalSheaf.Geometry.ConormalRelation
import Canon.Lemmas.MicrolocalSheaf.Geometry.Fragmentation
import Canon.Lemmas.MicrolocalSheaf.Geometry.IsotopyInverse

/-!
# Fragmentation of homogeneous Hamiltonian isotopies

Time is subdivided: with `σ i t = i t / m` the isotopy at time `t` is the composition of the maps
`Φ (σ (i + 1) t) ∘ (Φ (σ i t))⁻¹`, each near the identity for large `m`, hence a composition of
chart fragments over a compact set.

## Main statements

* `MicrolocalSheaf.IsHomogeneousHamiltonianIsotopy.exists_composeFragments`: over a neighbourhood
  of a compact set of the manifold and of a compact interval of times the isotopy is a composition
  of chart fragments that are the identity at time zero; so the covariables agree.
-/

open Filter Topology Set Function Bundle
open scoped Manifold ContDiff RealInnerProductSpace NNReal

noncomputable section

namespace MicrolocalSheaf

variable {P P' E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A linear change of the parameter does not affect the gradients of a profile. -/
theorem grad_reparam {χ : P × E × E → ℝ} (hχ : Differentiable ℝ χ) (L : P' →L[ℝ] P)
    (q : P' × E × E) :
    gradBase (fun z : P' × E × E => χ (L z.1, z.2)) q = gradBase χ (L q.1, q.2) ∧
      gradFib (fun z : P' × E × E => χ (L z.1, z.2)) q = gradFib χ (L q.1, q.2) := by
  set G : P' × E × E →L[ℝ] P × E × E :=
    (L.comp (.fst ℝ P' (E × E))).prod (.snd ℝ P' (E × E))
  have hd : HasFDerivAt (fun z : P' × E × E => χ (L z.1, z.2))
      ((fderiv ℝ χ (L q.1, q.2)).comp G) q := (hχ _).hasFDerivAt.comp q G.hasFDerivAt
  constructor <;> refine ext_inner_right ℝ fun b => ?_
  · rw [inner_gradBase, inner_gradBase, hd.fderiv]; simp [G]
  · rw [inner_gradFib, inner_gradFib, hd.fderiv]; simp [G]

/-- A small profile along a linear change of the parameter is small. -/
theorem IsSmallProfile.reparam {χ : P × E × E → ℝ} (h : IsSmallProfile χ) (L : P' →L[ℝ] P) :
    IsSmallProfile (fun z : P' × E × E => χ (L z.1, z.2)) where
  smooth := h.smooth.comp ((L.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  abs_le q := h.abs_le _
  lipschitz p := h.lipschitz (L p)
  lipschitz_gradBase p := by
    simpa only [(grad_reparam h.differentiable L _).1] using h.lipschitz_gradBase (L p)
  lipschitz_gradFib p := by
    simpa only [(grad_reparam h.differentiable L _).2] using h.lipschitz_gradFib (L p)

/-- The fragment of a profile along a linear change of the parameter. -/
theorem IsSmallProfile.fragment_reparam {χ : P × E × E → ℝ} (h : IsSmallProfile χ)
    (L : P' →L[ℝ] P) {p : P'} {x ξ : E} (hξ : ξ ≠ 0) :
    fragment (fun z : P' × E × E => χ (L z.1, z.2)) (p, x, ξ) = fragment χ (L p, x, ξ) := by
  have hT := h.transforms_forward (p := L p) (x := x) hξ
  have hf : forward χ (L p, x, ξ) =
      forward (fun z : P' × E × E => χ (L z.1, z.2)) (p, x, ξ) := by
    refine ((h.reparam L).transforms_iff_forward hξ).1 ?_
    obtain ⟨c, hc, h1, h2, h3⟩ := hT
    refine ⟨c, hc, h1, ?_, ?_⟩
    · rw [(grad_reparam h.differentiable L _).1, (grad_reparam h.differentiable L _).2]
      exact h2
    · rw [(grad_reparam h.differentiable L _).2]
      exact h3
  simp only [fragment, hf]

/-- The covariable of a profile along a linear change of the parameter. -/
theorem IsSmallProfile.covariable_reparam {χ : P × E × E → ℝ} (h : IsSmallProfile χ)
    (L : P' →L[ℝ] P) {p : P'} {x ξ : E} (hξ : ξ ≠ 0) :
    covariable (fun z : P' × E × E => χ (L z.1, z.2)) (p, x, ξ) =
      (covariable χ (L p, x, ξ)).comp L := by
  set w := (forward χ (L p, x, ξ)).1 - x
  obtain ⟨c, hc, h1, h2, h3⟩ := h.transforms_forward (p := L p) (x := x) hξ
  have hA := (h.transforms_of_conormal hc h1 h2 h3).2
  have hB := ((h.reparam L).transforms_of_conormal (p := p) (x := x) (w := w)
    (ξ := ξ) (ζ := (forward χ (L p, x, ξ)).2) hc h1
    (by rw [(grad_reparam h.differentiable L _).1, (grad_reparam h.differentiable L _).2]; exact h2)
    (by rw [(grad_reparam h.differentiable L _).2]; exact h3)).2
  rw [hA, hB]
  ext dp
  have hd : HasFDerivAt (fun z : P' × E × E => χ (L z.1, z.2))
      ((fderiv ℝ χ (L p, x, w)).comp
        ((L.comp (.fst ℝ P' (E × E))).prod (.snd ℝ P' (E × E)))) (p, x, w) :=
    (h.differentiable (L p, x, w)).hasFDerivAt.comp (p, x, w)
      ((L.comp (.fst ℝ P' (E × E))).prod (.snd ℝ P' (E × E))).hasFDerivAt
  simp [timeDeriv, hd.fderiv, w]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- A fragment along a linear change of the parameter. -/
def ChartFragment.reparam (a : ChartFragment P E M) (L : P' →L[ℝ] P) : ChartFragment P' E M where
  chart := a.chart
  profile z := a.profile (L z.1, z.2)
  support := a.support
  isChartOntoModel := a.isChartOntoModel
  isSmallProfile := a.isSmallProfile.reparam L
  isCompact_support := a.isCompact_support
  profile_eq_zero p := a.profile_eq_zero (L p)

/-- The transformation of a fragment along a linear change of the parameter. -/
theorem ChartFragment.toMap_reparam (a : ChartFragment P E M) (L : P' →L[ℝ] P) {p : P'}
    {q : Manifold.CotangentBundle 𝓘(ℝ, E) M} (hq : q ∈ puncturedCotangent 𝓘(ℝ, E)) :
    (a.reparam L).toMap (p, q) = a.toMap (L p, q) := by
  change chartMap a.chart _ (p, q) = chartMap a.chart _ (L p, q)
  by_cases h : q.proj ∈ a.chart.source
  · rw [chartMap_of_mem (z := (p, q)) h, chartMap_of_mem (z := (L p, q)) h]
    exact congrArg _ (a.isSmallProfile.fragment_reparam L
      (a.isChartOntoModel.cotangentCoord_snd_ne_zero h hq))
  · rw [chartMap_of_notMem (z := (p, q)) h, chartMap_of_notMem (z := (L p, q)) h]

variable [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- A composition of fragments along a linear change of the parameter. -/
theorem composeFragments_map_reparam [CompleteSpace P] (l : List (ChartFragment P E M))
    (L : P' →L[ℝ] P) {p : P'} {q : Manifold.CotangentBundle 𝓘(ℝ, E) M}
    (hq : q ∈ puncturedCotangent 𝓘(ℝ, E)) :
    composeFragments (l.map fun a => a.reparam L) (p, q) = composeFragments l (L p, q) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, composeFragments_cons, ih]
    exact a.toMap_reparam L
      ((isCotangentFamily_composeFragments l).mapsTo _ (mem_univ _) q hq)

omit [T2Space M] in
/-- A compact set of non-zero covectors that meets every ray over a compact set. -/
theorem exists_compact_covectors {C : Set M} (hC : IsCompact C) :
    ∃ Q : Set (Manifold.CotangentBundle 𝓘(ℝ, E) M), IsCompact Q ∧
      Q ⊆ puncturedCotangent 𝓘(ℝ, E) ∧
      ∀ q ∈ puncturedCotangent 𝓘(ℝ, E), q.proj ∈ C →
        ∃ c : ℝ, 0 < c ∧ ∃ r ∈ Q, q = ⟨r.proj, c • r.2⟩ := by
  choose e he hxe using fun x : M => exists_isChartOntoModel (E := E) x
  set O : M → Set M := fun x => (e x).source ∩ e x ⁻¹' Metric.ball (e x x) 1
  have hOo : ∀ x, IsOpen (O x) := fun x =>
    (e x).continuousOn.isOpen_inter_preimage (e x).open_source Metric.isOpen_ball
  obtain ⟨s, -, hs⟩ := hC.elim_nhds_subcover O fun x _ => (hOo x).mem_nhds
    ⟨hxe x, Metric.mem_ball_self one_pos⟩
  refine ⟨⋃ x ∈ s, cotangentCoordInv (e x) ''
      (Metric.closedBall (e x x) 1 ×ˢ Metric.sphere (0 : E) 1),
    s.finite_toSet.isCompact_biUnion fun x _ => ((isCompact_closedBall (e x x) 1).prod
      (isCompact_sphere (0 : E) 1)).image (continuous_iff_continuousAt.2 fun v =>
        ((he x).contMDiffAt_cotangentCoordInv v).continuousAt), ?_, fun q hq hqC => ?_⟩
  · refine iUnion₂_subset fun x _ => ?_
    rintro _ ⟨v, ⟨-, hv⟩, rfl⟩
    exact (he x).cotangentCoordInv_snd_ne_zero (ne_zero_of_mem_unit_sphere ⟨v.2, hv⟩)
  · obtain ⟨x, hxs, hqx⟩ := mem_iUnion₂.1 (hs hqC)
    set v := cotangentCoord (e x) q
    have hv : v.2 ≠ 0 := (he x).cotangentCoord_snd_ne_zero hqx.1 hq
    refine ⟨‖v.2‖, norm_pos_iff.2 hv, cotangentCoordInv (e x) (v.1, direction v.2),
      mem_iUnion₂.2 ⟨x, hxs, mem_image_of_mem _ ⟨Metric.ball_subset_closedBall hqx.2,
        by simp [norm_direction hv]⟩⟩, ?_⟩
    rw [← cotangentCoordInv_smul (e x) ‖v.2‖ (v.1, direction v.2), norm_smul_direction,
      (he x).cotangentCoordInv_cotangentCoord hqx.1]

namespace IsHomogeneousHamiltonianIsotopy

variable {J : Set ℝ}
  {Φ : ℝ → Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M}
  (hΦ : IsHomogeneousHamiltonianIsotopy 𝓘(ℝ, E) J Φ) (hJ : IsOpen J)
include hΦ hJ

/-- Over a compact set of the manifold and a compact interval of times containing zero an isotopy
is a composition of fragments that are the identity at time zero. -/
theorem exists_composeFragments_eqOn {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hab : Icc a b ⊆ J)
    {C : Set M} (hC : IsCompact C) :
    ∃ l : List (ChartFragment ℝ E M), (∀ f ∈ l, ∀ x w, f.profile (0, x, w) = 0) ∧
      ∀ t ∈ Icc a b, ∀ q ∈ puncturedCotangent 𝓘(ℝ, E), q.proj ∈ C →
        composeFragments l (t, q) = Φ t q := by
  obtain ⟨Q, hQ, hQne, hQray⟩ := exists_compact_covectors (E := E) hC
  -- the compact set swept out over the times
  set C' : Set M := (fun z : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M => (Φ z.1 z.2).proj) ''
    (Icc a b ×ˢ Q)
  have hC' : IsCompact C' := (isCompact_Icc.prod hQ).image_of_continuousOn
    ((FiberBundle.continuous_proj _ _).comp_continuousOn
      (hΦ.contMDiffOn.continuousOn.mono (prod_mono hab hQne)))
  have hsweep : ∀ t ∈ Icc a b, ∀ q ∈ puncturedCotangent 𝓘(ℝ, E), q.proj ∈ C →
      (Φ t q).proj ∈ C' := by
    intro t ht q hq hqC
    obtain ⟨c, hc, r, hr, rfl⟩ := hQray q hq hqC
    rw [hΦ.homogeneous t (hab ht) c hc r (hQne hr)]
    exact ⟨(t, r), ⟨ht, hr⟩, rfl⟩
  -- fragmentation of the two-parameter family near the diagonal
  set Z : Set (ℝ × ℝ) := (fun t => (t, t)) '' Icc a b with hZdef
  have hZ : IsCompact Z := isCompact_Icc.image (by fun_prop)
  have hZJ : Z ⊆ J ×ˢ J := by rintro _ ⟨t, ht, rfl⟩; exact ⟨hab ht, hab ht⟩
  obtain ⟨W, l₂, hW, hZW, -, hl₂, hfrag⟩ :=
    (hΦ.isCotangentFamily_transition hJ).exists_composeFragments hZ hZJ
      (fun p hp q hq => by obtain ⟨t, ht, rfl⟩ := hp; exact hΦ.transition_self (hab ht) hq) hC'
  obtain ⟨δ, hδ, hδW⟩ := hZ.exists_thickening_subset_open hW hZW
  obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / δ)
  have hm0 : 0 < m := Nat.cast_pos.1 ((div_nonneg (by linarith) hδ.le).trans_lt hm)
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  set σ : ℕ → ℝ →L[ℝ] ℝ := fun i => ((i : ℝ) / m) • ContinuousLinearMap.id ℝ ℝ with hσ
  have hσK : ∀ i ≤ m, ∀ t ∈ Icc a b, σ i t ∈ Icc a b := by
    intro i hi t ht
    have h1 : (i : ℝ) / m ≤ 1 := (div_le_one hmpos).2 (Nat.cast_le.2 hi)
    have h2 : (0 : ℝ) ≤ (i : ℝ) / m := by positivity
    simp only [hσ, FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply, id_eq,
      smul_eq_mul, mem_Icc]
    constructor <;> nlinarith [ht.1, ht.2]
  have hσW : ∀ i < m, ∀ t ∈ Icc a b, (σ (i + 1) t, σ i t) ∈ W := by
    intro i hi t ht
    refine hδW (Metric.mem_thickening_iff.2
      ⟨(σ i t, σ i t), ⟨σ i t, hσK i hi.le t ht, rfl⟩, ?_⟩)
    have h1 : (σ (i + 1) t : ℝ) - σ i t = t / m := by
      simp [hσ]; ring
    have h2 : |t| ≤ b - a := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, h1, abs_div,
      abs_of_pos hmpos, div_lt_iff₀ hmpos]
    rw [div_lt_iff₀ hδ] at hm
    linarith
  suffices h : ∀ k ≤ m, ∃ l : List (ChartFragment ℝ E M),
      (∀ f ∈ l, ∀ x w, f.profile (0, x, w) = 0) ∧
        ∀ t ∈ Icc a b, ∀ q ∈ puncturedCotangent 𝓘(ℝ, E), q.proj ∈ C →
          composeFragments l (t, q) = Φ (σ k t) q by
    obtain ⟨l, hl0, hl⟩ := h m le_rfl
    refine ⟨l, hl0, fun t ht q hq hqC => ?_⟩
    rw [hl t ht q hq hqC]
    simp [hσ, hmpos.ne']
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨[], by simp, fun t _ q hq _ => ?_⟩
    simp [hσ, hΦ.apply_zero q hq]
  | succ k ih =>
    intro hk
    obtain ⟨l, hl0, hl⟩ := ih (k.le_succ.trans hk)
    refine ⟨(l₂.map fun f => f.reparam ((σ (k + 1)).prod (σ k))) ++ l,
      fun f hf x w => ?_, fun t ht q hq hqC => ?_⟩
    · rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
        change g.profile (((σ (k + 1)).prod (σ k)) 0, x, w) = 0
        rw [map_zero]
        exact hl₂ g hg _ ⟨0, ⟨ha, hb⟩, rfl⟩ x w
      · exact hl0 f hf x w
    · have hsk : σ k t ∈ J := hab (hσK k (k.le_succ.trans hk) t ht)
      rw [composeFragments_append, hl t ht q hq hqC,
        composeFragments_map_reparam _ _ (hΦ.mapsTo _ hsk hq)]
      change composeFragments l₂ ((σ (k + 1) t, σ k t), Φ (σ k t) q) = _
      rw [← hfrag _ (hσW k (Nat.lt_of_succ_le hk) t ht) _ (hΦ.mapsTo _ hsk hq)
        (hsweep _ (hσK k (k.le_succ.trans hk) t ht) q hq hqC)]
      simp only [transition, hΦ.isotopyInverse_apply hsk hq]

/-- Over a neighbourhood of a compact set of the manifold and of a compact interval of times
containing zero an isotopy is a composition of fragments that are the identity at time zero, and
its covariable is minus the generating function of the isotopy. -/
theorem exists_composeFragments {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hab : Icc a b ⊆ J)
    {C : Set M} (hC : IsCompact C) :
    ∃ (l : List (ChartFragment ℝ E M)) (T : Set ℝ) (O : Set M), IsOpen T ∧ IsOpen O ∧
      Icc a b ⊆ T ∧ T ⊆ J ∧ C ⊆ O ∧ (∀ f ∈ l, ∀ x w, f.profile (0, x, w) = 0) ∧
      ∀ t ∈ T, ∀ q ∈ puncturedCotangent 𝓘(ℝ, E), q.proj ∈ O →
        composeFragments l (t, q) = Φ t q ∧
          timeCovariable (composeFragments l) (t, q) =
            -generatingHamiltonian 𝓘(ℝ, E) Φ t (Φ t q) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨C₂, hC₂, hCC₂⟩ := exists_compact_superset hC
  obtain ⟨ε, hε, hεJ⟩ := (isCompact_Icc (a := a) (b := b)).exists_cthickening_subset_open hJ hab
  have hab' : Icc (a - ε) (b + ε) ⊆ J := by
    intro t ht
    refine hεJ (Metric.mem_cthickening_of_dist_le t (max a (min b t)) ε _
      ⟨le_max_left _ _, max_le (ha.trans hb) (min_le_left _ _)⟩ ?_)
    rw [Real.dist_eq, abs_le]
    rcases le_total a t with h1 | h1 <;> rcases le_total t b with h2 | h2 <;>
      constructor <;> simp [h1, h2, ha.trans hb] <;> linarith [ht.1, ht.2]
  obtain ⟨l, hl0, hl⟩ := hΦ.exists_composeFragments_eqOn hJ (a := a - ε) (b := b + ε)
    (by linarith) (by linarith) hab' hC₂
  refine ⟨l, Ioo (a - ε) (b + ε), interior C₂, isOpen_Ioo, isOpen_interior,
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, Ioo_subset_Icc_self.trans hab',
    hCC₂, hl0, fun t ht q hq hqO => ?_⟩
  have heq : ∀ᶠ s in 𝓝 t, composeFragments l (s, q) = Φ s q := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hl s (Ioo_subset_Icc_self hs) q hq (interior_subset hqO)
  refine ⟨heq.self_of_nhds, ?_⟩
  rw [timeCovariable_congr (B := fun z => Φ z.1 z.2) heq,
    hΦ.timeCovariable_eq_neg_generatingHamiltonian (hab' (Ioo_subset_Icc_self ht)) hq]

end IsHomogeneousHamiltonianIsotopy

end MicrolocalSheaf
