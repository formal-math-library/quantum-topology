/-
Generators of a diagram and of its small isotopies have the same Spin^c structure.
-/
import Canon.Lemmas.Sutured.DiagramOfField.HalfOrbits
import Canon.Lemmas.Sutured.GeneratorSpinc.PushedTrack

/-!
# Generators under a small isotopy

About the crossings of a tuple there are neighbourhoods with the following property: if an
isotopy of the surface, applied to the upper circles, moves crossings of the old surface inside
these neighbourhoods to the crossings of a new generator, the new generator has the `Spin^c`
structure of the old one.  The moved diagram is that of a field pushed in a slab of a height fixed
in advance, so the new trajectories stay in balls about the old ones.

## Main results

* `Sutured.BalancedDiagram.SlabFlow.exists_nhds_isGeneratorSpinc`: the neighbourhoods.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)
  {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {Θ : ℝ → M → M} {s ε : ℝ}

/-- A trajectory between two heights where the flow follows the field is an orbit. -/
private theorem orbit_eq (h : IsHeightFlow v D.height Θ)
    (hvw : ∀ q, |D.height q| ≤ s → v q = D.field q) {c : ℝ → M}
    (hc : IsMIntegralCurve c D.field) {a b : M} (ha : Tendsto c atBot (𝓝 a))
    (hb : Tendsto c atTop (𝓝 b)) (has : |D.height a| ≤ s) (hbs : |D.height b| ≤ s) (t : ℝ) :
    c t = Θ t (c 0) := by
  have hmono := D.monotone_height_comp hc
  have hf := D.isGradientLike.2.1.continuous
  have hv : IsMIntegralCurve c v := fun r => by
    have h1 : D.height a ≤ D.height (c r) := hmono.le_of_tendsto ((hf.tendsto a).comp ha) r
    have h2 : D.height (c r) ≤ D.height b := hmono.ge_of_tendsto ((hf.tendsto b).comp hb) r
    rw [hvw _ (abs_le.2 ⟨by linarith [(abs_le.1 has).1], by linarith [(abs_le.1 hbs).2]⟩)]
    exact hc r
  simpa using h.eq_flow (hv.isMIntegralCurveOn _) (a := -(|t| + 1)) (b := |t| + 1)
    (s := 0) (t := t) ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

/-- Near a zero the flow has no other zero. -/
private theorem eventually_eq_zero (hvw : ∀ q, |D.height q| ≤ s → v q = D.field q) {p : M}
    (hps : |D.height p| < s) : ∀ᶠ y in 𝓝 p, v y = 0 → y = p := by
  have hfin : ({q | D.field q = 0} \ {p}).Finite :=
    (((finite_range D.lowerZero).union (finite_range D.upperZero)).subset
      fun q hq => (D.isGradientLike.2.2.2.1 q).1 hq).sdiff
  filter_upwards [hfin.isClosed.isOpen_compl.mem_nhds (show p ∉ _ from fun h => h.2 rfl),
    (D.isGradientLike.2.1.continuous.abs.tendsto p).eventually (eventually_lt_nhds hps)]
    with y hy hys h0
  by_contra hne
  exact hy ⟨(hvw y hys.le).symm.trans h0, hne⟩

/-- **Small isotopies keep the `Spin^c` structures of generators.**  A tuple of points has
neighbourhoods with this property: a generator of a pushed diagram made of the images of points
that stay, during the isotopy, in the neighbourhoods of the crossings of a generator of the given
diagram has the structure of the latter. -/
theorem SlabFlow.exists_nhds_isGeneratorSpinc (F : D.SlabFlow) (p : Fin D.size → D.Surface) :
    ∃ W : Fin D.size → Set D.Surface, (∀ k, W k ∈ 𝓝 (p k)) ∧
      ∀ (x : D.Generator), SymmetricProductSpace.mk p = (x : D.SymProduct) →
      ∀ ⦃E : BalancedDiagram γ⦄ ⦃φ : ℝ → D.Surface → D.Surface⦄ (hE : F.IsPushed φ E),
      Injective (φ 1) → (∀ z, φ 0 z = z) →
      ∀ (x' : E.Generator) (p' : Fin E.size → E.Surface),
        SymmetricProductSpace.mk p' = (x' : E.SymProduct) →
        (∀ k, ∃ z, E.inclusion (p' k) = D.inclusion (φ 1 z) ∧
          ∀ σ ∈ Icc (0 : ℝ) 1, φ σ z ∈ W (Fin.cast hE.size_eq k)) →
        ∀ sp, D.IsGeneratorSpinc x sp → E.IsGeneratorSpinc x' sp := by
  obtain ⟨v, Θ, s, ε, hε, hεs, -, h, hvw, hεz, hsz⟩ := F
  by_cases hex : ∃ x : D.Generator, SymmetricProductSpace.mk p = (x : D.SymProduct)
  swap
  · exact ⟨fun _ => univ, fun _ => univ_mem, fun x hx => (hex ⟨x, hx⟩).elim⟩
  obtain ⟨x₀, hp₀⟩ := hex
  obtain ⟨σ, τ, hσ, hτ, -⟩ := D.exists_perm_mem_circles hp₀
  choose c hc hc0 hca hcb _ _ _ using fun k => D.exists_trajectory (hσ k) (hτ k)
  obtain ⟨B, hB, hBc, hBd, -⟩ := D.exists_balls_of_generator hp₀ hc hc0
    (N := fun _ => univ) (fun _ => isOpen_univ) fun _ => subset_univ _
  obtain ⟨-, -, -, hzero, hlz, huz, -, -, -⟩ := id D.isGradientLike
  have hza : ∀ i, D.field (D.lowerZero i) = 0 := fun i => (hzero _).2 (Or.inl ⟨i, rfl⟩)
  have hzb : ∀ j, D.field (D.upperZero j) = 0 := fun j => (hzero _).2 (Or.inr ⟨j, rfl⟩)
  have hcorb : ∀ k t, c k t = Θ t (D.inclusion (p k)) := fun k t => by
    rw [← hc0 k]
    exact D.orbit_eq h hvw (hc k) (hca k) (hcb k) (hsz _ (hza _)).le (hsz _ (hzb _)).le t
  have hcl : ∀ k, ∀ t, Θ t (D.inclusion (p k)) ∈ interior (B k) := fun k t =>
    hcorb k t ▸ (hBc k).2 (subset_closure (mem_range_self t))
  have ha' : ∀ k, Tendsto (fun t => Θ t (D.inclusion (p k))) atBot (𝓝 (D.lowerZero (σ k))) :=
    fun k => (hca k).congr (hcorb k)
  have hb' : ∀ k, Tendsto (fun t => Θ t (D.inclusion (p k))) atTop (𝓝 (D.upperZero (τ k))) :=
    fun k => (hcb k).congr (hcorb k)
  have hmem : ∀ k {l : Filter ℝ} [l.NeBot] {q : M}, Tendsto (c k) l (𝓝 q) → q ∈ interior (B k) :=
    fun k _ _ _ hl => (hBc k).2
      (mem_closure_of_tendsto hl (Eventually.of_forall fun t => mem_range_self t))
  -- the neighbourhoods
  have hmain : ∀ k, ∀ᶠ q in 𝓝 (D.inclusion (p k)),
      ((∀ t, D.height (D.lowerZero (σ k)) ≤ D.height (Θ t q)) →
        ∀ t ≤ 0, Θ t q ∈ interior (B k)) ∧
      ((∀ t, D.height (Θ t q) ≤ D.height (D.upperZero (τ k))) →
        ∀ t, 0 ≤ t → Θ t q ∈ interior (B k)) ∧
      ∀ t, 0 ≤ t → D.height (Θ t q) ≤ ε → Θ t q ∈ interior (B k) := fun k => by
    refine (h.eventually_backward_mem (ha' k) (D.eventually_eq_zero hvw (hsz _ (hza _)))
      isOpen_interior (hmem k (hca k)) fun t _ => hcl k t).and
      ((h.eventually_forward_mem (hb' k) (D.eventually_eq_zero hvw (hsz _ (hzb _)))
      isOpen_interior (hmem k (hcb k)) fun t _ => hcl k t).and ?_)
    have hb0 : ε < D.height (D.upperZero (τ k)) := by
      simpa [abs_of_pos (huz (τ k)).2] using hεz _ (hzb (τ k))
    obtain ⟨T, hT⟩ := (((D.isGradientLike.2.1.continuous.tendsto _).comp (hb' k)).eventually
      (eventually_gt_nhds hb0)).exists
    exact h.eventually_segment_mem hT isOpen_interior fun t _ => hcl k t
  have hcirc : ∀ (k : Fin D.size) (circ : Fin D.size → Circle → D.Surface),
      (∀ i, IsCompact (range (circ i))) →
      (Pairwise fun i j => Disjoint (range (circ i)) (range (circ j))) → ∀ {i},
      p k ∈ range (circ i) → ∀ᶠ z in 𝓝 (p k), ∀ j, z ∈ range (circ j) → j = i := by
    intro k circ hcomp hdis i hi
    have := D.isEmbedding.t2Space
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hji : j = i
    · exact Eventually.of_forall fun _ _ => hji
    · exact ((hcomp j).isClosed.isOpen_compl.eventually_mem
        (fun hj => disjoint_left.1 (hdis hji) hj hi)).mono fun z hz hz' => absurd hz' hz
  let W : Fin D.size → Set D.Surface := fun k => {z |
    (((∀ t, D.height (D.lowerZero (σ k)) ≤ D.height (Θ t (D.inclusion z))) →
        ∀ t ≤ 0, Θ t (D.inclusion z) ∈ interior (B k)) ∧
      ((∀ t, D.height (Θ t (D.inclusion z)) ≤ D.height (D.upperZero (τ k))) →
        ∀ t, 0 ≤ t → Θ t (D.inclusion z) ∈ interior (B k)) ∧
      ∀ t, 0 ≤ t → D.height (Θ t (D.inclusion z)) ≤ ε → Θ t (D.inclusion z) ∈ interior (B k)) ∧
    (∀ i, z ∈ range (D.lower i) → i = σ k) ∧ ∀ j, z ∈ range (D.upper j) → j = τ k}
  refine ⟨W, fun k => ((D.isEmbedding.continuous.tendsto (p k)).eventually (hmain k)).and
    ((hcirc k D.lower
      (fun i => isCompact_range (D.lower_isSmoothEmbedding i).isEmbedding.continuous)
      D.lower_pairwise_disjoint (hσ k)).and
    (hcirc k D.upper
      (fun j => isCompact_range (D.upper_isSmoothEmbedding j).isEmbedding.continuous)
      D.upper_pairwise_disjoint (hτ k))), ?_⟩
  intro x hp E φ ⟨hsize, hheight, hEzero, hlow, htrack⟩ hφ1 hφ0 x' p' hp' hnear sp hsp
  have hf := D.isGradientLike.2.1.continuous
  obtain ⟨σ', τ', hσ', hτ', -⟩ := E.exists_perm_mem_circles hp'
  choose c' hc' hc'0 hc'a hc'b _ _ _ using fun k => E.exists_trajectory (hσ' k) (hτ' k)
  refine isGeneratorSpinc_of_same_height hsize hheight hEzero hp hB hBd
    (fun k => ⟨hc k, hc0 k, (hBc k).2⟩) hp' (c' := c') (fun k => ⟨hc' k, hc'0 k, ?_⟩) hsp
  set k₀ := Fin.cast hsize k
  obtain ⟨z, hz, hzW⟩ := hnear k
  have hy : c' k 0 = D.inclusion (φ 1 z) := (hc'0 k).trans hz
  -- the ends
  obtain ⟨i, hi⟩ : ∃ i, D.lowerZero i = E.lowerZero (σ' k) := by
    rcases (hzero _).1 ((hEzero _).1 ((E.isGradientLike.2.2.2.1 _).2 (Or.inl ⟨σ' k, rfl⟩))) with
      hl | ⟨j, hj⟩
    · exact hl
    · have h1 := (E.isGradientLike.2.2.2.2.1 (σ' k)).2
      rw [hheight, ← hj] at h1
      linarith [(huz j).2]
  obtain ⟨j, hj⟩ : ∃ j, D.upperZero j = E.upperZero (τ' k) := by
    rcases (hzero _).1 ((hEzero _).1 ((E.isGradientLike.2.2.2.1 _).2 (Or.inr ⟨τ' k, rfl⟩))) with
      ⟨i', hi'⟩ | hu
    · have h1 := (E.isGradientLike.2.2.2.2.2.1 (τ' k)).2
      rw [hheight, ← hi'] at h1
      linarith [(hlz i').2]
    · exact hu
  have ha := hi ▸ hc'a k
  have hb := hj ▸ hc'b k
  have hmono : Monotone fun t => D.height (c' k t) := by
    simpa [comp_def, hheight] using E.monotone_height_comp (hc' k)
  have hy0 : D.height (c' k 0) = 0 := by
    rw [hy]; exact (D.range_inclusion.subset (mem_range_self _)).2
  have hle : ∀ t ≤ 0, D.height (D.lowerZero i) ≤ D.height (c' k t) ∧ D.height (c' k t) ≤ 0 :=
    fun t ht => ⟨hmono.le_of_tendsto ((hf.tendsto _).comp ha) t, (hmono ht).trans_eq hy0⟩
  have hback : ∀ t ≤ 0, c' k t = Θ t (D.inclusion (φ 1 z)) := fun t ht => by
    have hcurve : IsMIntegralCurveOn (c' k) v (Icc t 0) := fun r hr => by
      obtain ⟨h1, h2⟩ := hle r hr.2
      rw [hvw _ (abs_le.2 ⟨by linarith [(abs_le.1 (hsz _ (hza i)).le).1],
        h2.trans ((abs_nonneg _).trans (hsz _ (hza i)).le)⟩), ← hlow _ h2]
      exact (hc' k r).hasMFDerivWithinAt
    have h1 := h.eq_flow_of_Icc hcurve (right_mem_Icc.2 ht)
    rw [← hy, h1, zero_sub, h.flow_flow_neg]
  have hzero1 : φ 1 z ∈ range (D.lower i) := by
    obtain ⟨z', hz', e⟩ := (D.range_lower i).symm.subset ⟨mem_range_self (φ 1 z), c' k,
      fun t (ht : t ≤ 0) => by
        rw [← hlow _ (hle t ht).2]
        exact (hc' k t).hasMFDerivWithinAt, hy, ha⟩
    exact D.isEmbedding.injective e ▸ hz'
  obtain ⟨z', hz', hlim, htr⟩ := htrack j (c' k) (hc' k) ⟨_, hy.symm⟩ hb
  obtain rfl : z' = z := hφ1 (D.isEmbedding.injective (hz'.symm.trans hy))
  have hhigh : ∀ t, D.height (Θ t (D.inclusion z')) ≤ D.height (D.upperZero j) := fun t =>
    (h.monotone_height _).ge_of_tendsto ((hf.tendsto _).comp hlim) t
  have hz0 : z' ∈ range (D.upper j) := by
    obtain ⟨z'', hz'', e⟩ := (D.range_upper j).symm.subset
      ⟨mem_range_self z', fun t => Θ t (D.inclusion z'), fun t (ht : 0 ≤ t) => by
        have h1 : 0 ≤ D.height (Θ t (D.inclusion z')) := by
          simpa [h.map_zero, (D.range_inclusion.subset (mem_range_self z')).2] using
            h.monotone_height (D.inclusion z') ht
        rw [← hvw _ (abs_le.2 ⟨by linarith [(abs_nonneg _).trans (hsz _ (hzb j)).le],
          (hhigh t).trans ((le_abs_self _).trans (hsz _ (hzb j)).le)⟩)]
        exact (h.isMIntegralCurve _ t).hasMFDerivWithinAt, h.map_zero _, hlim⟩
    exact D.isEmbedding.injective e ▸ hz''
  have hW1 := hzW 1 (right_mem_Icc.2 zero_le_one)
  have hW0 := hzW 0 (left_mem_Icc.2 zero_le_one)
  rw [hφ0] at hW0
  obtain rfl : i = σ k₀ := hW1.2.1 i hzero1
  obtain rfl : j = τ k₀ := hW0.2.2 j hz0
  have hrange : range (c' k) ⊆ interior (B k₀) := by
    rintro _ ⟨t, rfl⟩
    rcases le_total t 0 with ht | ht
    · rw [hback t ht]
      refine hW1.1.1 (fun r => ?_) t ht
      have hlimb : Tendsto (fun r => Θ r (D.inclusion (φ 1 z'))) atBot
          (𝓝 (D.lowerZero (σ k₀))) :=
        ha.congr' ((eventually_le_atBot 0).mono hback)
      exact (h.monotone_height _).le_of_tendsto ((hf.tendsto _).comp hlimb) r
    · -- the height of the point on the track
      set b := D.height (c' k t) with hb_def
      set r' := 1 - SmoothReparam.step (ε / 4) (ε / 2) b
      have hr' : r' ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 (SmoothReparam.step_le_one _ _ _),
        sub_le_self _ (SmoothReparam.step_nonneg _ _ _)⟩
      set u := levelTime D.height Θ b (D.inclusion (φ r' z'))
      have he : c' k t = Θ u (D.inclusion (φ r' z')) := htr t ht
      have hb0 : 0 ≤ b := hy0.ge.trans (hmono ht)
      have hy1 := (D.range_inclusion.subset (mem_range_self (φ r' z'))).2
      have hne : v (D.inclusion (φ r' z')) ≠ 0 := fun h0 => by
        rw [hvw _ (by rw [hy1, abs_zero]; linarith)] at h0
        have := hεz _ h0
        rw [hy1, abs_zero] at this
        linarith
      have hu : 0 ≤ u := (h.strictMono_height hne).le_iff_le.1 (by
        simp only [h.map_zero, hy1]
        rw [← he]
        exact hb0)
      show c' k t ∈ _
      rw [he]
      rcases le_or_gt b ε with hle' | hlt
      · exact (hzW r' hr').1.2.2 u hu (by rw [← he]; exact hle')
      · have hr0 : r' = 0 := by
          simp only [r', SmoothReparam.step_of_ge (by linarith : ε / 4 < ε / 2)
            (by linarith : ε / 2 ≤ b), sub_self]
        simp only [u, hr0, hφ0] at hu ⊢
        exact hW0.1.2.1 hhigh _ hu
  refine (Manifold.closure_range_subset_insert (hc' k).continuous ha hb).trans
    (insert_subset (hmem k₀ (hca k₀)) (insert_subset (hmem k₀ (hcb k₀)) hrange))

end Sutured.BalancedDiagram
