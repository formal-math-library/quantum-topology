/-
Tests of stabilisation of Heegaard splittings.
-/
import Canon.Manifold3.Stabilisation
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold3.SmoothHeegaard
import Canon.Lemmas.Manifold3.StabilisationImage
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tests of `Manifold3.stabilisationModel`, `Manifold3.IsStabilisation` and
`Manifold3.IsSurfaceStabilisation`

The model is the half-space with the tube, changed only at the corners, where it is rounded; the
circle linking the arc stays outside.  A stabilisation enlarges the first piece inside a compact
part of the second, is carried along by diffeomorphisms, is never trivial, and exists for the
hemispheres of the three-sphere.  Along the added handle the new common boundary is a regular zero set, so a smooth
surface, and it carries the new pair of curves of a stabilised diagram.  Only Heegaard surfaces are stabilised: the plane in three-space is not.
-/

noncomputable section

namespace Manifold3.StabilisationSanity

open scoped Manifold ContDiff
open Set Metric

variable {χ : ℝ → ℝ}

/-- The model contains the lower half-space and the tube. -/
theorem union_subset_model (χ : ℝ → ℝ) :
    {q : EuclideanSpace ℝ (Fin 3) | q 2 ≤ 0} ∪ {q | stabilisationTube q ≤ 0} ⊆
      stabilisationModel χ := by
  rintro q (h | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- Where the height or the tube function is at least `1/16` the model is the union of the
half-space and the tube. -/
theorem mem_model_iff (hχ : ∀ s, 1 / 16 ≤ s → χ s = 0) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : 1 / 16 ≤ q 2 ∨ 1 / 16 ≤ stabilisationTube q) :
    q ∈ stabilisationModel χ ↔ q 2 ≤ 0 ∨ stabilisationTube q ≤ 0 := by
  refine ⟨?_, fun h => h.elim Or.inl fun h => Or.inr (Or.inl h)⟩
  rintro (h | h | h)
  · exact Or.inl h
  · exact Or.inr h
  · by_contra hc
    obtain ⟨hu, hv⟩ := not_or.1 hc
    have hu' := not_le.1 hu
    have hv' := not_le.1 hv
    have h0 := mul_pos hu' hv'
    rw [hχ _ (by rcases hq with e | e <;> linarith)] at h
    linarith

/-- The corner circles lie in the interior of the model: the corners are rounded. -/
theorem corner_mem_interior (hc : Continuous χ) (h0 : 0 < χ 0) {q : EuclideanSpace ℝ (Fin 3)}
    (hu : q 2 = 0) (hv : stabilisationTube q = 0) : q ∈ interior (stabilisationModel χ) := by
  have ht : Continuous stabilisationTube := by unfold stabilisationTube; fun_prop
  refine interior_maximal
    (fun p (hp : p 2 * stabilisationTube p < χ (p 2 + stabilisationTube p)) =>
      Or.inr (Or.inr hp.le))
    (isOpen_lt ((show Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 2 by fun_prop).mul ht)
      (hc.comp ((show Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 2 by fun_prop).add ht))) ?_
  show q 2 * stabilisationTube q < χ (q 2 + stabilisationTube q)
  simpa [hu, hv] using h0

/-- The arc is inside the model and its top is an interior point. -/
theorem arc_mem_model (χ : ℝ → ℝ) :
    {q : EuclideanSpace ℝ (Fin 3) | q 1 = 0 ∧ q 0 ^ 2 + q 2 ^ 2 = 1} ⊆ stabilisationModel χ ∧
      (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ interior (stabilisationModel χ) := by
  constructor
  · rintro q ⟨h1, h2⟩
    refine Or.inr (Or.inl ?_)
    simp [stabilisationTube, h1, h2]
  · have ht : Continuous stabilisationTube := by unfold stabilisationTube; fun_prop
    refine interior_maximal (fun p (hp : stabilisationTube p < 0) => Or.inr (Or.inl hp.le))
      (isOpen_lt ht continuous_const) ?_
    show stabilisationTube !₂[0, 0, 1] < 0
    simp [stabilisationTube]

/-- The circle of radius `1/2` about the top of the arc in the plane `x = 0`, which links the
arc, stays outside the model. -/
theorem linkingCircle_notMem_model (hχ : ∀ s, 1 / 16 ≤ s → χ s = 0)
    {q : EuclideanSpace ℝ (Fin 3)} (h0 : q 0 = 0) (h : q 1 ^ 2 + (q 2 - 1) ^ 2 = 1 / 4) :
    q ∉ stabilisationModel χ := by
  have hz : 1 / 2 ≤ q 2 := by nlinarith [sq_nonneg (q 1)]
  have ht : 1 / 16 < stabilisationTube q := by
    simp only [stabilisationTube, h0]
    nlinarith [mul_nonneg (sq_nonneg (q 2 - 1)) (show (0 : ℝ) ≤ (q 2 + 1) ^ 2 - 1 by nlinarith)]
  rw [mem_model_iff hχ (Or.inl (by linarith))]
  rintro (e | e) <;> linarith

/-- Above the plane the model lies in the ball of radius `2`. -/
theorem norm_le_two_of_mem_model (hχ : ∀ s, 1 / 16 ≤ s → χ s = 0)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ stabilisationModel χ) (hz : 0 < q 2) : ‖q‖ ≤ 2 := by
  have hv : stabilisationTube q ≤ 1 / 16 := by
    by_contra hc
    rcases (mem_model_iff hχ (Or.inr (not_le.1 hc).le)).1 hq with h | h <;> linarith [not_le.1 hc]
  simp only [stabilisationTube] at hv
  have hn := Knot.norm_sq_eq_sum_three q
  nlinarith [norm_nonneg q, sq_nonneg (q 0 ^ 2 + q 2 ^ 2 - 2), sq_nonneg (q 1)]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {H₁ H₂ K₁ K₂ : Set M}

/-- A stabilisation enlarges the first piece, and only inside the second. -/
theorem subset_fst_and_added_subset_snd (h : IsStabilisation H₁ H₂ K₁ K₂) :
    H₁ ⊆ K₁ ∧ K₁ \ H₁ ⊆ H₂ := by
  obtain ⟨φ, χ, -, -, -, -, -, -, hl, hu, rfl, -⟩ := h
  refine ⟨subset_union_left, ?_⟩
  rintro x ⟨hx | ⟨q, hq, rfl⟩, hn⟩
  · exact absurd hx hn
  · have h1 : q ∉ φ ⁻¹' H₁ := hn
    rw [hl] at h1
    have h2 : q ∈ φ ⁻¹' H₂ := by
      rw [hu]
      simp only [mem_ofPred_eq, not_le] at h1 ⊢
      linarith
    exact h2

/-- The new second piece is closed and the two new pieces cover the manifold. -/
theorem isClosed_snd_and_union (h : IsStabilisation H₁ H₂ K₁ K₂) :
    IsClosed K₂ ∧ K₁ ∪ K₂ = univ := by
  obtain ⟨φ, χ, -, -, -, -, -, -, -, -, -, rfl⟩ := h
  refine ⟨isClosed_closure, eq_univ_of_forall fun x => ?_⟩
  by_cases hx : x ∈ K₁
  · exact Or.inl hx
  · exact Or.inr (subset_closure hx)

/-- The change is supported in a compact part of the manifold. -/
theorem isCompact_closure_added (h : IsStabilisation H₁ H₂ K₁ K₂) :
    IsCompact (closure (K₁ \ H₁)) := by
  obtain ⟨φ, χ, -, -, -, hχ, hφ, -, hl, -, rfl, -⟩ := h
  refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2).image
    hφ.contMDiff.continuous).closure_of_subset ?_
  rintro x ⟨hx | ⟨q, hq, rfl⟩, hn⟩
  · exact absurd hx hn
  · have h1 : q ∉ φ ⁻¹' H₁ := hn
    rw [hl] at h1
    exact ⟨q, by simpa using norm_le_two_of_mem_model hχ hq (not_le.1 h1), rfl⟩

/-- The disc that the arc cuts off, shrunk by the tube, stays in the new second piece and meets
the old first piece in a segment: the arc is parallel to the boundary. -/
theorem disc_subset_snd (h : IsStabilisation H₁ H₂ K₁ K₂) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, Continuous φ ∧ Function.Injective φ ∧
      φ '' {q | q 1 = 0 ∧ 0 ≤ q 2 ∧ q 0 ^ 2 + q 2 ^ 2 ≤ 1 / 2} ⊆ K₂ ∧
      φ '' {q | q 1 = 0 ∧ 0 ≤ q 2 ∧ q 0 ^ 2 + q 2 ^ 2 ≤ 1 / 2} ∩ H₁ =
        φ '' {q | q 1 = 0 ∧ q 2 = 0 ∧ q 0 ^ 2 ≤ 1 / 2} := by
  obtain ⟨φ, χ, -, -, -, hχ, hφ, hinj, hl, -, rfl, rfl⟩ := h
  have hc : Continuous φ := hφ.contMDiff.continuous
  have hmem : ∀ q, φ q ∈ H₁ ↔ q 2 ≤ 0 := fun q => by
    rw [← mem_preimage, hl]
    rfl
  refine ⟨φ, hc, hinj, ?_, ?_⟩
  · rintro x ⟨q, ⟨h1, h2, h3⟩, rfl⟩
    refine mem_closure_of_tendsto (b := Filter.atTop) (f := fun n : ℕ =>
      φ (q + (1 / ((n : ℝ) + 1) / 100) • EuclideanSpace.single 2 1)) ?_ ?_
    · have hg : Continuous fun z : ℝ => φ (q + (z / 100) • EuclideanSpace.single 2 1) := by
        fun_prop
      have := (hg.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [Function.comp_def] using this
    · refine Filter.Eventually.of_forall fun n => ?_
      have hz1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hz0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      generalize 1 / ((n : ℝ) + 1) = z at hz0 hz1 ⊢
      rintro (hH | ⟨r, hr, he⟩)
      · rw [hmem] at hH
        simp at hH
        linarith
      · rw [hinj he] at hr
        have hq2 : q 2 ≤ 1 := by nlinarith [sq_nonneg (q 0)]
        have hT : 1 / 16 ≤ stabilisationTube (q + (z / 100) • EuclideanSpace.single 2 1) := by
          simp [stabilisationTube, h1]
          have hw : q 0 ^ 2 + (q 2 + z / 100) ^ 2 - 1 ≤ -2 / 5 := by nlinarith
          nlinarith [hw]
        rcases (mem_model_iff hχ (Or.inr hT)).1 hr with e | e
        · simp at e
          linarith
        · linarith
  · ext x
    constructor
    · rintro ⟨⟨q, ⟨h1, h2, h3⟩, rfl⟩, hH⟩
      rw [hmem] at hH
      have h0 : q 2 = 0 := le_antisymm hH h2
      exact ⟨q, ⟨h1, h0, by simpa [h0] using h3⟩, rfl⟩
    · rintro ⟨q, ⟨h1, h0, h3⟩, rfl⟩
      exact ⟨⟨q, ⟨h1, h0.ge, by simpa [h0] using h3⟩, rfl⟩, (hmem q).2 h0.le⟩

/-- Agreement with the stabilisation of Heegaard diagrams: the new handle has a meridian disc, a
disc of the new first piece away from the old one with its edge in the new surface, and the half
disc below the arc, cut down to the new second piece, reaches the old surface; the two are cut
out by perpendicular planes of the chart and have one common point, so the pair of new curves on
the surface meets once and transversally. -/
theorem exists_meridian_and_dual_disc (h : IsStabilisation H₁ H₂ K₁ K₂) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, Continuous φ ∧ Function.Injective φ ∧
      (φ '' {q | q 0 = 0 ∧ 0 < q 2 ∧ (q 2 ^ 2 - 1) ^ 2 + q 1 ^ 2 ≤ 1 / 16} ⊆ K₁ \ H₁) ∧
      φ '' {q | q 0 = 0 ∧ 0 < q 2 ∧ (q 2 ^ 2 - 1) ^ 2 + q 1 ^ 2 ≤ 1 / 16} ∩ K₂ =
        φ '' {q | q 0 = 0 ∧ 0 < q 2 ∧ (q 2 ^ 2 - 1) ^ 2 + q 1 ^ 2 = 1 / 16} ∧
      φ '' {q | q 0 = 0 ∧ 0 < q 2 ∧ (q 2 ^ 2 - 1) ^ 2 + q 1 ^ 2 ≤ 1 / 16} ∩
        (φ '' {q | q 1 = 0 ∧ 0 ≤ q 2 ∧ q 0 ^ 2 + q 2 ^ 2 ≤ 1} ∩ K₂) =
          {φ !₂[0, 0, √(3 / 4)]} ∧
      φ 0 ∈ φ '' {q | q 1 = 0 ∧ 0 ≤ q 2 ∧ q 0 ^ 2 + q 2 ^ 2 ≤ 1} ∩ K₂ ∩ H₁ := by
  obtain ⟨φ, χ, -, -, -, hχ, hφ, hinj, hl, -, rfl, rfl⟩ := h
  have hc : Continuous φ := hφ.contMDiff.continuous
  have hmem : ∀ q, φ q ∈ H₁ ↔ q 2 ≤ 0 := fun q => by
    rw [← mem_preimage, hl]
    rfl
  have hK₁ : ∀ q, φ q ∈ H₁ ∪ φ '' stabilisationModel χ ↔ q ∈ stabilisationModel χ := fun q =>
    ⟨fun h => h.elim (fun h => Or.inl ((hmem q).1 h)) fun ⟨_, hr, he⟩ => hinj he ▸ hr,
      fun h => Or.inr ⟨q, h, rfl⟩⟩
  have hK₂ : ∀ q, φ q ∈ closure (H₁ ∪ φ '' stabilisationModel χ)ᶜ ↔
      q ∈ closure (stabilisationModel χ)ᶜ := fun q => by
    rw [← mem_preimage, hφ.isOpenMap.preimage_closure_eq_closure_preimage hc,
      show φ ⁻¹' (H₁ ∪ φ '' stabilisationModel χ)ᶜ = (stabilisationModel χ)ᶜ from
        Set.ext fun r => not_congr (hK₁ r)]
  -- moving a point of the meridian disc sideways
  have hline : ∀ q : EuclideanSpace ℝ (Fin 3), q 0 = 0 → 1 / 16 ≤ q 2 →
      stabilisationTube q = 0 → q ∈ closure (stabilisationModel χ)ᶜ := by
    intro q h0 h2 ht
    set s : ℝ := if 0 ≤ q 1 then 1 else -1 with hs
    refine mem_closure_of_tendsto (b := Filter.atTop) (f := fun n : ℕ =>
      q + (s * (1 / ((n : ℝ) + 1))) • EuclideanSpace.single 1 1) ?_ ?_
    · have hg : Continuous fun z : ℝ => q + (s * z) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
        fun_prop
      have := (hg.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [Function.comp_def] using this
    · refine Filter.Eventually.of_forall fun n => ?_
      have hz0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      generalize 1 / ((n : ℝ) + 1) = z at hz0 ⊢
      have hpos : 0 < stabilisationTube (q + (s * z) • EuclideanSpace.single 1 1) := by
        simp only [stabilisationTube] at ht ⊢
        simp [h0] at ht ⊢
        rw [hs]
        split_ifs with hy <;> nlinarith
      rw [mem_compl_iff, mem_model_iff hχ (Or.inl (by simpa using h2))]
      simp
      constructor <;> linarith
  have hhigh : ∀ q : EuclideanSpace ℝ (Fin 3),
      0 < q 2 → (q 2 ^ 2 - 1) ^ 2 + q 1 ^ 2 ≤ 1 / 16 → 1 / 16 ≤ q 2 := by
    intro q h2 h
    nlinarith [sq_nonneg (q 1), sq_nonneg (q 2 - 1 / 16)]
  have htube : ∀ q : EuclideanSpace ℝ (Fin 3), q 0 = 0 →
      stabilisationTube q = (q 2 ^ 2 - 1) ^ 2 + q 1 ^ 2 - 1 / 16 := fun q h0 => by
    simp [stabilisationTube, h0]
  have hedge : ∀ q : EuclideanSpace ℝ (Fin 3), q 0 = 0 → 0 < q 2 →
      (q 2 ^ 2 - 1) ^ 2 + q 1 ^ 2 ≤ 1 / 16 →
      (φ q ∈ closure (H₁ ∪ φ '' stabilisationModel χ)ᶜ ↔
        (q 2 ^ 2 - 1) ^ 2 + q 1 ^ 2 = 1 / 16) := by
    intro q h0 h2 h
    rw [hK₂]
    refine ⟨fun hcl => ?_, fun he => hline q h0 (hhigh q h2 h) (by rw [htube q h0, he]; ring)⟩
    by_contra hne
    have ht : stabilisationTube q < 0 := by
      rw [htube q h0]
      linarith [lt_of_le_of_ne h hne]
    rw [closure_compl] at hcl
    have hcv : Continuous stabilisationTube := by unfold stabilisationTube; fun_prop
    exact hcl (interior_maximal (fun p (hp : stabilisationTube p < 0) => Or.inr (Or.inl hp.le))
      (isOpen_lt hcv continuous_const) ht)
  refine ⟨φ, hc, hinj, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨q, ⟨h0, h2, h⟩, rfl⟩
    exact ⟨(hK₁ q).2 (Or.inr (Or.inl (by rw [htube q h0]; linarith))),
      fun hH => absurd ((hmem q).1 hH) (not_le.2 h2)⟩
  · ext x
    constructor
    · rintro ⟨⟨q, ⟨h0, h2, h⟩, rfl⟩, hx⟩
      exact ⟨q, ⟨h0, h2, (hedge q h0 h2 h).1 hx⟩, rfl⟩
    · rintro ⟨q, ⟨h0, h2, h⟩, rfl⟩
      exact ⟨⟨q, ⟨h0, h2, h.le⟩, rfl⟩, (hedge q h0 h2 h.le).2 h⟩
  · have hsq : √(3 / 4 : ℝ) ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
    have hp : (0 : ℝ) < √(3 / 4) := Real.sqrt_pos.2 (by norm_num)
    ext x
    constructor
    · rintro ⟨⟨q, ⟨h0, h2, h⟩, rfl⟩, ⟨r, ⟨r1, -, r3⟩, he⟩, hx⟩
      obtain rfl := hinj he
      have h' := (hedge r h0 h2 h).1 hx
      rw [h0] at r3
      rw [r1] at h'
      have hz : r 2 ^ 2 = 3 / 4 := by
        have : (r 2 ^ 2 - 3 / 4) * (r 2 ^ 2 - 5 / 4) = 0 := by nlinarith
        rcases mul_eq_zero.1 this with e | e <;> nlinarith
      have : r = !₂[0, 0, √(3 / 4)] := by
        ext k
        fin_cases k
        · simp [h0]
        · simp [r1]
        · simp [← hz, Real.sqrt_sq h2.le]
      rw [mem_singleton_iff, this]
    · rintro rfl
      generalize √(3 / 4 : ℝ) = c at hsq hp ⊢
      refine ⟨⟨_, ⟨by simp, by simpa using hp, by simp [hsq]; norm_num⟩, rfl⟩,
        ⟨_, ⟨by simp, by simpa using hp.le, by simp [hsq]; norm_num⟩, rfl⟩, ?_⟩
      exact (hedge _ (by simp) (by simpa using hp) (by simp [hsq]; norm_num)).2
        (by simp [hsq]; norm_num)
  · refine ⟨⟨⟨0, by simp, rfl⟩, ?_⟩, (hmem 0).2 (by simp)⟩
    rw [hK₂]
    refine mem_closure_of_tendsto (b := Filter.atTop) (f := fun n : ℕ =>
      ((1 / ((n : ℝ) + 1) / 100) • EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))) ?_ ?_
    · have hg : Continuous fun z : ℝ =>
          ((z / 100) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by fun_prop
      have := (hg.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [Function.comp_def] using this
    · refine Filter.Eventually.of_forall fun n => ?_
      have hz1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hz0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      generalize 1 / ((n : ℝ) + 1) = z at hz0 hz1 ⊢
      have hT : 1 / 16 ≤ stabilisationTube ((z / 100) • EuclideanSpace.single 2 1) := by
        simp [stabilisationTube]
        nlinarith [mul_le_mul (show z / 100 ≤ 1 / 10 by linarith) (show z / 100 ≤ 1 / 10 by linarith)
          (by positivity : (0 : ℝ) ≤ z / 100) (by norm_num)]
      rw [mem_compl_iff, mem_model_iff hχ (Or.inr hT)]
      simp
      constructor <;> linarith

/-- The arc of a stabilisation is unknotted and the handle is thin about it: in some embedded
copy of three-space the arc is the upper unit semicircle of the plane `y = 0`, the whole half
disc below it lies in the old second piece and meets the old first piece in the diameter alone,
the arc lies in the new first piece, and every added point is near the arc. -/
theorem halfDisc_and_thin_handle (h : IsStabilisation H₁ H₂ K₁ K₂) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, Continuous φ ∧ Function.Injective φ ∧
      φ '' {q | q 1 = 0 ∧ 0 ≤ q 2 ∧ q 0 ^ 2 + q 2 ^ 2 ≤ 1} ⊆ H₂ ∧
      φ '' {q | q 1 = 0 ∧ 0 ≤ q 2 ∧ q 0 ^ 2 + q 2 ^ 2 ≤ 1} ∩ H₁ =
        φ '' {q | q 1 = 0 ∧ q 2 = 0 ∧ q 0 ^ 2 ≤ 1} ∧
      φ '' {q | q 1 = 0 ∧ 0 ≤ q 2 ∧ q 0 ^ 2 + q 2 ^ 2 = 1} ⊆ K₁ ∧
      K₁ \ H₁ ⊆ φ '' {q | 0 < q 2 ∧ (q 0 ^ 2 + q 2 ^ 2 - 1) ^ 2 + q 1 ^ 2 ≤ 1 / 8} := by
  obtain ⟨φ, χ, -, -, -, hχ, hφ, hinj, hl, hu, rfl, -⟩ := h
  have hmem : ∀ q, φ q ∈ H₁ ↔ q 2 ≤ 0 := fun q => by
    rw [← mem_preimage, hl]
    rfl
  refine ⟨φ, hφ.contMDiff.continuous, hinj, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨q, ⟨-, h2, -⟩, rfl⟩
    show q ∈ φ ⁻¹' H₂
    rw [hu]
    exact h2
  · ext x
    constructor
    · rintro ⟨⟨q, ⟨h1, h2, h3⟩, rfl⟩, hH⟩
      have h0 : q 2 = 0 := le_antisymm ((hmem q).1 hH) h2
      exact ⟨q, ⟨h1, h0, by simpa [h0] using h3⟩, rfl⟩
    · rintro ⟨q, ⟨h1, h0, h3⟩, rfl⟩
      exact ⟨⟨q, ⟨h1, h0.ge, by simpa [h0] using h3⟩, rfl⟩, (hmem q).2 h0.le⟩
  · rintro x ⟨q, ⟨h1, -, h3⟩, rfl⟩
    refine Or.inr ⟨q, Or.inr (Or.inl ?_), rfl⟩
    rw [stabilisationTube, h3, h1]
    norm_num
  · rintro x ⟨hx | ⟨q, hq, rfl⟩, hn⟩
    · exact absurd hx hn
    · have hz : 0 < q 2 := not_le.1 fun h => hn ((hmem q).2 h)
      refine ⟨q, ⟨hz, ?_⟩, rfl⟩
      have hv : stabilisationTube q ≤ 1 / 16 := by
        by_contra hc
        rcases (mem_model_iff hχ (Or.inr (not_le.1 hc).le)).1 hq with h | h <;>
          linarith [not_le.1 hc]
      simp only [stabilisationTube] at hv
      linarith

/-- A stabilisation is never trivial: the first piece grows, and does not fill the manifold. -/
theorem ne_fst_and_ne_univ (h : IsStabilisation H₁ H₂ K₁ K₂) : K₁ ≠ H₁ ∧ K₁ ≠ univ := by
  obtain ⟨φ, χ, -, -, -, hχ, -, hinj, hl, -, rfl, -⟩ := h
  constructor
  · intro he
    have hm : φ !₂[0, 0, 1] ∈ H₁ := by
      rw [← he]
      exact Or.inr ⟨_, interior_subset (arc_mem_model χ).2, rfl⟩
    have h2 : (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ φ ⁻¹' H₁ := hm
    rw [hl] at h2
    simp at h2
    linarith
  · intro he
    rcases eq_univ_iff_forall.1 he (φ !₂[0, 0, 5]) with h2 | ⟨q, hq, hqe⟩
    · have h3 : (!₂[0, 0, 5] : EuclideanSpace ℝ (Fin 3)) ∈ φ ⁻¹' H₁ := h2
      rw [hl] at h3
      simp at h3
      linarith
    · obtain rfl := hinj hqe
      have h3 := norm_le_two_of_mem_model hχ hq (by simp)
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_three] at h3
      linarith

/-- A pair is not a stabilisation of itself. -/
theorem not_isStabilisation_self (H₁ H₂ : Set M) : ¬ IsStabilisation H₁ H₂ H₁ H₂ :=
  fun h => (ne_fst_and_ne_univ h).1 rfl

/-- Lowering the height and the tube function keeps a point in the model. -/
theorem mem_model_of_le {χ : ℝ → ℝ} (ha : Antitone χ) {p q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ stabilisationModel χ) (hq2 : 0 < q 2) (h1 : p 2 ≤ q 2)
    (h2 : stabilisationTube p ≤ stabilisationTube q) : p ∈ stabilisationModel χ := by
  by_cases hv : stabilisationTube p ≤ 0
  · exact Or.inr (Or.inl hv)
  have hv' := not_le.1 hv
  rcases hq with h | h | h
  · linarith
  · linarith
  · refine Or.inr (Or.inr ?_)
    calc p 2 * stabilisationTube p ≤ q 2 * stabilisationTube q :=
          mul_le_mul h1 h2 hv'.le hq2.le
      _ ≤ χ (q 2 + stabilisationTube q) := h
      _ ≤ χ (p 2 + stabilisationTube p) := ha (by linarith)

/-- Above the plane the model is connected. -/
theorem isPreconnected_model_pos {χ : ℝ → ℝ} (ha : Antitone χ) :
    IsPreconnected (stabilisationModel χ ∩ {q | 0 < q 2}) := by
  set S := stabilisationModel χ ∩ {q : EuclideanSpace ℝ (Fin 3) | 0 < q 2}
  set arc : Set (EuclideanSpace ℝ (Fin 3)) := {q | q 1 = 0 ∧ q 0 ^ 2 + q 2 ^ 2 = 1 ∧ 0 < q 2}
  have harc : arc ⊆ S := fun q ⟨h1, h2, h3⟩ =>
    ⟨Or.inr (Or.inl (by simp [stabilisationTube, h1, h2])), h3⟩
  have hcon : IsPreconnected arc := by
    have he : arc = (fun u : ℝ => (!₂[u, 0, √(1 - u ^ 2)] : EuclideanSpace ℝ (Fin 3))) ''
        Ioo (-1) 1 := by
      ext q
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hlt : q 0 ^ 2 < 1 := by nlinarith
        refine ⟨q 0, ⟨by nlinarith, by nlinarith⟩, ?_⟩
        ext k
        fin_cases k
        · simp
        · simp [h1]
        · simp [show 1 - q 0 ^ 2 = q 2 ^ 2 by linarith, Real.sqrt_sq h3.le]
      · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
        have hpos : 0 < 1 - u ^ 2 := by nlinarith
        refine ⟨by simp, ?_, by simp [Real.sqrt_pos, hpos]⟩
        simp [Real.sq_sqrt hpos.le]
    rw [he]
    exact isPreconnected_Ioo.image _ (by fun_prop : Continuous _).continuousOn
  refine isPreconnected_of_forall (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) fun q hq => ?_
  obtain ⟨hm, hz : 0 < q 2⟩ := hq
  obtain ⟨c, hc, hcx⟩ : ∃ c : ℝ, c ^ 2 = 1 ∧ c * |q 0| = q 0 := by
    rcases le_total 0 (q 0) with h | h
    · exact ⟨1, one_pow 2, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h]; ring⟩
  set m := min (q 2) 1
  have hm0 : 0 < m := lt_min hz one_pos
  let z : ℝ → ℝ := fun s => (1 - s) * q 2 + s * m
  let r : ℝ → ℝ := fun s => (1 - s) * (q 0 ^ 2 + q 2 ^ 2) + s - z s ^ 2
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => !₂[c * √(r s), (1 - s) * q 1, z s]
  have hmq : m ≤ q 2 := min_le_left _ _
  have hm1 : m ≤ 1 := min_le_right _ _
  have hr : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ r s := by
    rintro s ⟨hs0, hs1⟩
    have h1 : 0 ≤ (1 - s) * q 0 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ s * (1 - s) * (q 2 - m) ^ 2 := by
      have : (0 : ℝ) ≤ 1 - s := by linarith
      positivity
    have h3 : 0 ≤ s * (1 - m ^ 2) := mul_nonneg hs0 (by nlinarith)
    simp only [r, z]
    nlinarith
  have hγ : γ '' Icc 0 1 ⊆ S := by
    rintro - ⟨s, ⟨hs0, hs1⟩, rfl⟩
    have hzs : 0 < z s := by
      rcases eq_or_lt_of_le hs0 with rfl | h
      · simpa [z] using hz
      · simp only [z]
        have := mul_nonneg (sub_nonneg.2 hs1) hz.le
        nlinarith
    have hzle : z s ≤ q 2 := by
      simp only [z]
      nlinarith
    have hsq : (1 - s) ^ 2 ≤ 1 := by nlinarith
    refine ⟨mem_model_of_le ha hm hz (by simpa [γ] using hzle) ?_,
      by simpa [γ] using hzs⟩
    have e : (c * √(r s)) ^ 2 + z s ^ 2 - 1 = (1 - s) * (q 0 ^ 2 + q 2 ^ 2 - 1) := by
      rw [mul_pow, hc, Real.sq_sqrt (hr s ⟨hs0, hs1⟩)]
      simp only [r]
      ring
    simp only [stabilisationTube, γ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg (q 0 ^ 2 + q 2 ^ 2 - 1)),
      mul_le_mul_of_nonneg_right hsq (sq_nonneg (q 1))]
  have hstart : γ 0 = q := by
    have hr0 : r 0 = q 0 ^ 2 := by simp [r, z]
    ext k
    fin_cases k <;> simp [γ, z, hr0, Real.sqrt_sq_eq_abs, hcx]
  have hend : γ 1 ∈ arc := by
    have h0 := hr 1 ⟨zero_le_one, le_rfl⟩
    refine ⟨by simp [γ], ?_, by simpa [γ, z] using hm0⟩
    simp [γ, mul_pow, hc, Real.sq_sqrt h0]
    simp [r, z]
  refine ⟨γ '' Icc 0 1 ∪ arc, union_subset hγ harc, Or.inr ⟨by simp, by simp, by simp⟩,
    Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, hstart⟩, ?_⟩
  exact IsPreconnected.union _ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ hend
    (isPreconnected_Icc.image _ (by fun_prop : Continuous γ).continuousOn) hcon

/-- What a stabilisation adds to the first piece is connected, and its closure meets the first
piece in two parts that are apart: a handle attached along two discs, not along one. -/
theorem added_isHandle (h : IsStabilisation H₁ H₂ K₁ K₂) :
    IsPreconnected (K₁ \ H₁) ∧ ¬ IsPreconnected (closure (K₁ \ H₁) ∩ H₁) := by
  obtain ⟨φ, χ, -, ha, -, hχ, hφ, hinj, hl, -, rfl, -⟩ := h
  have hc : Continuous φ := hφ.contMDiff.continuous
  set A := stabilisationModel χ ∩ {q : EuclideanSpace ℝ (Fin 3) | 0 < q 2}
  have hA : (H₁ ∪ φ '' stabilisationModel χ) \ H₁ = φ '' A := by
    ext x
    constructor
    · rintro ⟨hx | ⟨q, hq, rfl⟩, hn⟩
      · exact absurd hx hn
      · have h1 : q ∉ φ ⁻¹' H₁ := hn
        rw [hl] at h1
        simp only [mem_ofPred_eq, not_le] at h1
        exact ⟨q, ⟨hq, h1⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hz⟩, rfl⟩
      refine ⟨Or.inr ⟨q, hq, rfl⟩, fun hH => ?_⟩
      have h1 : q ∈ φ ⁻¹' H₁ := hH
      rw [hl] at h1
      exact absurd h1 (not_le.2 hz : ¬ q 2 ≤ 0)
  rw [hA]
  refine ⟨(isPreconnected_model_pos ha).image φ hc.continuousOn, ?_⟩
  have hb : A ⊆ closedBall 0 2 := fun q hq => by
    simpa using norm_le_two_of_mem_model hχ hq.1 hq.2
  have hK : IsCompact (closure A) := (isCompact_closedBall _ _).closure_of_subset hb
  have hcl : closure (φ '' A) = φ '' closure A :=
    (closure_minimal (image_mono subset_closure) (hK.image hc).isClosed).antisymm
      (image_closure_subset_closure_image hc)
  have ht : Continuous stabilisationTube := by unfold stabilisationTube; fun_prop
  have hv : closure A ⊆ {q | stabilisationTube q ≤ 1 / 16} := by
    refine closure_minimal (fun q hq => ?_) (isClosed_le ht continuous_const)
    by_contra hn
    rcases (mem_model_iff hχ (Or.inr (not_le.1 hn).le)).1 hq.1 with e | e
    · exact absurd e (not_le.2 hq.2)
    · exact hn (le_trans e (by norm_num))
  have hfoot : ∀ u : ℝ, u ^ 2 = 1 →
      φ !₂[u, 0, 0] ∈ closure (φ '' A) ∩ H₁ := by
    intro u hu
    refine ⟨?_, ?_⟩
    · rw [hcl]
      refine ⟨_, mem_closure_of_tendsto (b := Filter.atTop) (f := fun n : ℕ =>
        (!₂[u, 0, 1 / (4 * ((n : ℝ) + 1))] : EuclideanSpace ℝ (Fin 3))) ?_ ?_, rfl⟩
      · have hg : Continuous fun z : ℝ => (!₂[u, 0, z / 4] : EuclideanSpace ℝ (Fin 3)) := by
          fun_prop
        have := (hg.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        convert this using 1
        · funext n
          show _ = (!₂[u, 0, 1 / ((n : ℝ) + 1) / 4] : EuclideanSpace ℝ (Fin 3))
          rw [div_div, mul_comm ((n : ℝ) + 1)]
        · simp
      · refine Filter.Eventually.of_forall fun n => ⟨Or.inr (Or.inl ?_), ?_⟩
        · have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by simp
          have hz : 0 ≤ 1 / (4 * ((n : ℝ) + 1)) := by positivity
          have hz' : 1 / (4 * ((n : ℝ) + 1)) ≤ 1 / 4 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          have hz2 := mul_self_le_mul_self hz hz'
          generalize 1 / (4 * ((n : ℝ) + 1)) = z at hz hz' hz2 ⊢
          simp [stabilisationTube, hu]
          nlinarith [pow_le_pow_left₀ (sq_nonneg z) (show z ^ 2 ≤ 1 / 16 by nlinarith) 2]
        · show (0 : ℝ) < _
          simp
          positivity
    · show (!₂[u, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ φ ⁻¹' H₁
      rw [hl]
      simp
  intro hpc
  have ho : ∀ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U → IsOpen (φ '' U) := fun U hU =>
    hφ.isOpenMap U hU
  have hcov : closure (φ '' A) ∩ H₁ ⊆ φ '' {q | q 0 < 0} ∪ φ '' {q | 0 < q 0} := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := hcl ▸ hx.1
    have hp : q ∈ φ ⁻¹' H₁ := hx.2
    rw [hl] at hp
    have h0 : q 0 ≠ 0 := by
      intro h0
      have h2 : 0 ≤ q 2 :=
        closure_minimal (t := {p : EuclideanSpace ℝ (Fin 3) | 0 ≤ p 2})
          (fun p hp' => le_of_lt (α := ℝ) hp'.2)
          (isClosed_le continuous_const (by fun_prop)) hq
      have e := hv hq
      simp only [mem_ofPred_eq, stabilisationTube, h0, le_antisymm (hp : q 2 ≤ 0) h2] at e
      nlinarith [sq_nonneg (q 1)]
    rcases lt_or_gt_of_ne h0 with h | h
    · exact Or.inl ⟨q, h, rfl⟩
    · exact Or.inr ⟨q, h, rfl⟩
  obtain ⟨x, -, ⟨a, ha', rfl⟩, b, hb', hab⟩ := hpc _ _
    (ho {q | q 0 < 0} (isOpen_lt (by fun_prop) continuous_const))
    (ho {q | 0 < q 0} (isOpen_lt continuous_const (by fun_prop))) hcov
    ⟨_, hfoot (-1) (by norm_num), _, by simp, rfl⟩ ⟨_, hfoot 1 (by norm_num), _, by simp, rfl⟩
  rw [hinj hab] at hb'
  simp only [mem_ofPred_eq] at ha' hb'
  linarith

/-- The surface of a stabilisation has no interior point. -/
theorem interior_eq_empty_of_isSurfaceStabilisation :
    ∀ {S T : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)},
      IsSurfaceStabilisation S T → interior T = ∅ := by
  intro S T h
  obtain ⟨g, A₁, A₂, B₁, B₂, -, -, ⟨φ, χ, -, -, -, -, -, -, -, -, -, rfl⟩, rfl⟩ := h
  refine eq_empty_of_subset_empty fun x hx => ?_
  rw [interior_inter, closure_compl] at hx
  exact interior_subset hx.2 hx.1

/-- Diffeomorphisms carry stabilisations to stabilisations. -/
theorem isStabilisation_image {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
    (e : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)
    (h : IsStabilisation H₁ H₂ K₁ K₂) :
    IsStabilisation (e '' H₁) (e '' H₂) (e '' K₁) (e '' K₂) :=
  h.image e

/-- A surface is not a stabilisation of itself. -/
theorem not_isSurfaceStabilisation_self (S : Set M) :
    ¬ IsSurfaceStabilisation S S := by
  rintro ⟨g, A₁, A₂, B₁, B₂, -, rfl, hst, he⟩
  obtain ⟨φ, χ, hχs, -, h0, -, hφ, -, hl, hu, rfl, rfl⟩ := hst
  have hy : φ !₂[Real.sqrt (3 / 4), 0, 0] ∈ A₁ ∩ A₂ := by
    constructor
    · show (!₂[Real.sqrt (3 / 4), 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ φ ⁻¹' A₁
      rw [hl]
      simp
    · show (!₂[Real.sqrt (3 / 4), 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ φ ⁻¹' A₂
      rw [hu]
      simp
  rw [← he] at hy
  have hint : φ !₂[Real.sqrt (3 / 4), 0, 0] ∈
      interior (A₁ ∪ φ '' stabilisationModel χ) := by
    refine interior_mono subset_union_right ?_
    have hmap : IsOpenMap φ := hφ.isOpenMap
    exact hmap.image_interior_subset _ ⟨_, corner_mem_interior hχs.continuous h0 (by simp)
      (by simp [stabilisationTube]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num), rfl⟩
  rw [closure_compl] at hy
  exact hy.2 hint

/-- The turn of the last two coordinates of the sphere by a quarter, composed with inverse
stereographic projection: a chart around the equator, for the sign `θ = ± i`. -/
def chart (θ : Circle) (x : EuclideanSpace ℝ (Fin 3)) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Manifold.sphereEquiv (Manifold.rotLastTwo θ) (Knot.stereoInv x)

/-- The chart is a local diffeomorphism. -/
theorem isLocalDiffeomorph_chart (θ : Circle) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (chart θ) := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  intro x
  have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Knot.stereoInv x :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 3))
      (Filter.Eventually.of_forall fun y => Knot.contMDiff_stereoInv y)
      (Knot.mfderiv_stereoInv_bijective x)
  let d : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ⟮𝓡 3, 𝓡 3⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    { toEquiv := Manifold.sphereEquiv (Manifold.rotLastTwo θ)
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top }
  exact IsLocalDiffeomorphAt.comp (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) h1 (d.isLocalDiffeomorph _)

/-- The chart is injective. -/
theorem chart_injective (θ : Circle) : Function.Injective (chart θ) :=
  (Manifold.sphereEquiv (Manifold.rotLastTwo θ)).injective.comp Knot.stereoInv_injective

/-- The last coordinate of the chart. -/
theorem chart_three (θ : Circle) (x : EuclideanSpace ℝ (Fin 3)) :
    (chart θ x : EuclideanSpace ℝ (Fin 4)) 3 =
      ((θ : ℂ).im * (2 * x 2) + (θ : ℂ).re * (‖x‖ ^ 2 - 1)) / (‖x‖ ^ 2 + 1) := by
  simp only [chart, Manifold.coe_sphereEquiv, Manifold.rotLastTwo_apply_three,
    Knot.stereoInv_apply]
  simp
  ring

/-- The quarter turn `i`, a point of the circle. -/
def quarter : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩

/-- The quarter turn `-i`, a point of the circle. -/
def quarterBack : Circle := ⟨-Complex.I, by simp [Submonoid.unitSphere]⟩

/-- A rounding profile. -/
def profile (s : ℝ) : ℝ := 1 / 4096 * (1 - Real.smoothTransition (16 * s))

/-- The rounding profile is admissible. -/
theorem profile_spec :
    ContDiff ℝ ∞ profile ∧ Antitone profile ∧ 0 < profile 0 ∧
      ∀ s, 1 / 16 ≤ s → profile s = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact contDiff_const.mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)))
  · intro a b hab
    have := Real.smoothTransition.monotone (show 16 * a ≤ 16 * b by linarith)
    simp only [profile]
    linarith
  · simp [profile]
  · intro s hs
    simp [profile, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 16 * s by linarith)]

/-- Through the chart of the quarter turn the lower hemisphere is the lower half-space. -/
theorem preimage_chart_quarter :
    chart quarter ⁻¹' {x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) | (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0} = {q | q 2 ≤ 0} ∧
      chart quarter ⁻¹' {x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3} = {q | 0 ≤ q 2} := by
  constructor <;> ext q <;>
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, chart_three] <;>
    (have hp : (0 : ℝ) < ‖q‖ ^ 2 + 1 := by positivity) <;>
    simp [quarter, le_div_iff₀ hp, div_le_iff₀ hp] <;> constructor <;> (intro _; linarith)

/-- Through the chart of the opposite quarter turn the upper hemisphere is the lower half-space. -/
theorem preimage_chart_quarter_inv :
    chart quarterBack ⁻¹' {x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3} = {q | q 2 ≤ 0} ∧
      chart quarterBack ⁻¹' {x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) | (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0} = {q | 0 ≤ q 2} := by
  constructor <;> ext q <;>
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, chart_three] <;>
    (have hp : (0 : ℝ) < ‖q‖ ^ 2 + 1 := by positivity) <;>
    simp [quarterBack, le_div_iff₀ hp, div_le_iff₀ hp] <;> constructor <;> (intro _; linarith)

/-- The hemispheres of the three-sphere can be stabilised, and the equator has a stabilisation as
a Heegaard surface. -/
theorem exists_isStabilisation_hemispheres :
    (∃ K₁ K₂, IsStabilisation {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3}
      {x | (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0} K₁ K₂) ∧
    ∃ T, IsSurfaceStabilisation
      ({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3} ∩
        {x | (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0}) T := by
  let K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    {x | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3} ∪
      chart quarterBack '' stabilisationModel profile
  have hst : IsStabilisation {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3}
      {x | (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0} K (closure Kᶜ) :=
    ⟨chart quarterBack, profile, profile_spec.1, profile_spec.2.1, profile_spec.2.2.1,
      profile_spec.2.2.2, isLocalDiffeomorph_chart _, chart_injective _,
      preimage_chart_quarter_inv.1, preimage_chart_quarter_inv.2, rfl, rfl⟩
  refine ⟨⟨_, _, hst⟩, _, 0, _, _, _, _, ?_, rfl, hst, rfl⟩
  simpa [EuclideanSpace.inner_single_right] using
    isSmoothHeegaardSplitting_hemispheres (⟨EuclideanSpace.single 3 1, by simp⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- A continuous function with values multiples of `π` at the ends of an interval, of opposite
cosines, and with `ε sin` positive inside, changes by `ε cos (h a) π`. -/
theorem half_turn {h : ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b) (hc : ContinuousOn h (Icc a b))
    (ha : Real.sin (h a) = 0) (hb : Real.sin (h b) = 0)
    (hne : Real.cos (h a) * Real.cos (h b) < 0)
    (hmid : ∀ t ∈ Ioo a b, 0 < ε * Real.sin (h t)) :
    (0 < ε * Real.cos (h a) → h b = h a + Real.pi) ∧
      (ε * Real.cos (h a) < 0 → h b = h a - Real.pi) := by
  have hpi := Real.pi_pos
  have hit : ∀ y ∈ uIcc (h a) (h b), y ≠ h a → y ≠ h b → 0 < ε * Real.sin y := by
    intro y hy h1 h2
    rw [← uIcc_of_le hab] at hc
    obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc hc hy
    rw [uIcc_of_le hab] at ht
    refine hmid t ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩ <;> rintro rfl
    · exact h1 rfl
    · exact h2 rfl
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 ha
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hb
  have hmn : m ≠ n := by
    rintro rfl
    rw [← hm, ← hn] at hne
    nlinarith [mul_self_nonneg (Real.cos (↑m * Real.pi))]
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
    have hle : h a + Real.pi ≤ h b := by rw [← hm, ← hn]; nlinarith
    have heq : h b = h a + Real.pi := by
      by_contra hc'
      have hlt' : h a + Real.pi < h b := lt_of_le_of_ne hle fun e => hc' e.symm
      have := hit (h a + Real.pi) (mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩))
        (by linarith) (ne_of_lt hlt')
      simp [Real.sin_add_pi, ha] at this
    have := hit (h a + Real.pi / 2) (mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩))
      (by linarith) (by linarith)
    rw [Real.sin_add_pi_div_two] at this
    exact ⟨fun _ => heq, fun hh => absurd hh (not_lt.2 this.le)⟩
  · have h1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast hgt
    have hle : h b ≤ h a - Real.pi := by rw [← hm, ← hn]; nlinarith
    have heq : h b = h a - Real.pi := by
      by_contra hc'
      have hlt' : h b < h a - Real.pi := lt_of_le_of_ne hle hc'
      have := hit (h a - Real.pi) (mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩))
        (by linarith) (ne_of_gt hlt')
      simp [Real.sin_sub_pi, ha] at this
    have := hit (h a - Real.pi / 2) (mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩))
      (by linarith) (by linarith)
    rw [Real.sin_sub_pi_div_two, mul_neg] at this
    exact ⟨fun hh => absurd hh (not_lt.2 (by linarith)), fun _ => heq⟩

/-- Stabilising the hemispheres changes the topology: a continuous function on the sphere, without
zero on the new second piece, winds around on the new surface, so that it has no continuous
logarithm there. The surface is thus no sphere. -/
theorem exists_isStabilisation_no_log :
    ∃ K₁ K₂, IsStabilisation {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3}
      {x | (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0} K₁ K₂ ∧
      ∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ, Continuous f ∧
        (∀ x ∈ K₂, f x ≠ 0) ∧
        ¬ ∃ g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ,
          ContinuousOn g (K₁ ∩ K₂) ∧ ∀ x ∈ K₁ ∩ K₂, Complex.exp (g x) = f x := by
  set U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    {x | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3}
  set K := U ∪ chart quarterBack '' stabilisationModel profile with hK
  refine ⟨K, closure Kᶜ, ⟨chart quarterBack, profile, profile_spec.1, profile_spec.2.1,
    profile_spec.2.2.1, profile_spec.2.2.2, isLocalDiffeomorph_chart _, chart_injective _,
    preimage_chart_quarter_inv.1, preimage_chart_quarter_inv.2, rfl, rfl⟩,
    fun x => ⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 1⟩, ?_, ?_, ?_⟩
  · refine Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        ((x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 1)) ?_
    fun_prop
  · intro x hx h0
    have h2 : (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 := congrArg Complex.re h0
    have h1 : (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 := congrArg Complex.im h0
    rw [closure_compl] at hx
    refine hx ?_
    rcases lt_or_ge 0 ((x : EuclideanSpace ℝ (Fin 4)) 3) with h3 | h3
    · exact interior_maximal
        (t := {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          0 < (y : EuclideanSpace ℝ (Fin 4)) 3})
        (fun y hy => Or.inl (show 0 ≤ (y : EuclideanSpace ℝ (Fin 4)) 3 from le_of_lt hy))
        (isOpen_lt continuous_const (by fun_prop)) h3
    · set q : EuclideanSpace ℝ (Fin 3) :=
        !₂[(x : EuclideanSpace ℝ (Fin 4)) 0, 0, -(x : EuclideanSpace ℝ (Fin 4)) 3] with hq
      have hn : (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
          (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 = 1 := by
        have h4 := Knot.norm_sq_eq_sum_four (x : EuclideanSpace ℝ (Fin 4))
        rw [norm_eq_of_mem_sphere x, h1, h2] at h4
        linarith
      have hqn : ‖q‖ ^ 2 = 1 := by
        rw [Knot.norm_sq_eq_sum_three]
        simp [hq]
        linarith
      have hqx : chart quarterBack q = x := by
        apply Subtype.ext
        ext k
        simp only [chart, Manifold.coe_sphereEquiv]
        fin_cases k
        · show Manifold.rotLastTwo quarterBack _ 0 = _
          rw [Manifold.rotLastTwo_apply_zero, Knot.stereoInv_apply]
          simp [hqn]
          simp [hq]
          ring
        · show Manifold.rotLastTwo quarterBack _ 1 = _
          simp [Knot.stereoInv_apply, hq, h1]
        · show Manifold.rotLastTwo quarterBack _ 2 = _
          rw [Manifold.rotLastTwo_apply_two]
          simp [Knot.stereoInv_apply, hqn, quarterBack, h2]
        · show Manifold.rotLastTwo quarterBack _ 3 = _
          rw [Manifold.rotLastTwo_apply_three]
          rw [Knot.stereoInv_apply]
          simp [hqn, quarterBack]
          simp [hq]
          ring
      refine interior_mono subset_union_right
        ((isLocalDiffeomorph_chart quarterBack).isOpenMap.image_interior_subset _
          ⟨q, interior_maximal (fun p (hp : stabilisationTube p < 0) => Or.inr (Or.inl hp.le))
            (isOpen_lt (show Continuous stabilisationTube by
              unfold stabilisationTube; fun_prop) continuous_const) ?_, hqx⟩)
      show stabilisationTube q < 0
      simp [stabilisationTube, hq, hn]
  · rintro ⟨g, hg, hexp⟩
    set p : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun e t =>
      !₂[0, (1 + e) * Real.sin t / 4, √(1 + (1 + e) * Real.cos t / 4)] with hp
    have hb : ∀ e ∈ Icc (0 : ℝ) 1, ∀ t, 1 / 2 ≤ 1 + (1 + e) * Real.cos t / 4 := by
      rintro e ⟨h0, h1⟩ t
      nlinarith [Real.neg_one_le_cos t, Real.cos_le_one t]
    have hz : ∀ e ∈ Icc (0 : ℝ) 1, ∀ t, 1 / 16 ≤ p e t 2 := by
      intro e he t
      simp [hp]
      rw [Real.le_sqrt (by norm_num) (by linarith [hb e he t])]
      linarith [hb e he t]
    have hT : ∀ e ∈ Icc (0 : ℝ) 1, ∀ t,
        stabilisationTube (p e t) = ((1 + e) ^ 2 - 1) / 16 := by
      intro e he t
      simp [hp, stabilisationTube]
      rw [Real.sq_sqrt (by linarith [hb e he t])]
      linear_combination ((1 + e) ^ 2 / 16) * Real.sin_sq_add_cos_sq t
    have hmem : ∀ t, chart quarterBack (p 0 t) ∈ K ∩ closure Kᶜ := by
      intro t
      have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      refine ⟨Or.inr ⟨_, Or.inr (Or.inl (by rw [hT 0 h01]; norm_num)), rfl⟩, ?_⟩
      refine mem_closure_of_tendsto (b := Filter.atTop)
        (f := fun n : ℕ => chart quarterBack (p (1 / ((n : ℝ) + 1)) t)) ?_ ?_
      · have hgc : Continuous fun e : ℝ => chart quarterBack (p e t) :=
          (isLocalDiffeomorph_chart quarterBack).contMDiff.continuous.comp
            (by simp only [hp]; fun_prop)
        exact (hgc.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      · refine Filter.Eventually.of_forall fun n => ?_
        have he0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
        have he1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        generalize 1 / ((n : ℝ) + 1) = e at he0 he1 ⊢
        have hz' := hz e ⟨he0.le, he1⟩ t
        rintro (hU | ⟨r, hr, he⟩)
        · have : p e t ∈ chart quarterBack ⁻¹' U := hU
          rw [preimage_chart_quarter_inv.1] at this
          simp only [mem_ofPred_eq] at this
          linarith
        · rw [chart_injective _ he] at hr
          rcases (mem_model_iff profile_spec.2.2.2 (Or.inl hz')).1 hr with e' | e'
          · linarith
          · rw [hT e ⟨he0.le, he1⟩] at e'
            nlinarith
    have hcg : ContinuousOn (fun t => (g (chart quarterBack (p 0 t))).im)
        (Icc 0 (2 * Real.pi)) :=
      Complex.continuous_im.comp_continuousOn (hg.comp
        ((isLocalDiffeomorph_chart quarterBack).contMDiff.continuous.comp
          (by simp only [hp]; fun_prop)).continuousOn fun t _ => hmem t)
    set h := fun t => (g (chart quarterBack (p 0 t))).im with hh
    have hval : ∀ t, ∃ c > 0, Real.sin (h t) * c = Real.sin t ∧
        Real.cos (h t) * c = Real.cos t / 2 + Real.sin t ^ 2 / 8 := by
      intro t
      have he := hexp _ (hmem t)
      have hn : 0 < ‖p 0 t‖ ^ 2 + 1 := by positivity
      refine ⟨Real.exp (g (chart quarterBack (p 0 t))).re * (2 * (‖p 0 t‖ ^ 2 + 1)),
        by positivity, ?_, ?_⟩
      · have e1 := congrArg Complex.im he
        rw [Complex.exp_im] at e1
        simp only [hh]
        linear_combination (2 * (‖p 0 t‖ ^ 2 + 1)) * e1.trans (show _ =
          Real.sin t / (2 * (‖p 0 t‖ ^ 2 + 1)) by
          simp only [chart, Manifold.coe_sphereEquiv]
          show Manifold.rotLastTwo quarterBack _ 1 = _
          simp [Knot.stereoInv_apply, hp]
          field_simp
          ring) + Real.sin t * (mul_inv_cancel₀ (by positivity :
            (2 * (‖p 0 t‖ ^ 2 + 1)) ≠ 0))
      · have e1 := congrArg Complex.re he
        rw [Complex.exp_re] at e1
        have hv : ‖p 0 t‖ ^ 2 - 1 = Real.cos t / 4 + Real.sin t ^ 2 / 16 := by
          rw [Knot.norm_sq_eq_sum_three]
          simp [hp]
          rw [Real.sq_sqrt (by linarith [hb 0 ⟨le_rfl, zero_le_one⟩ t])]
          ring
        simp only [hh]
        linear_combination (2 * (‖p 0 t‖ ^ 2 + 1)) * e1.trans (show _ =
          (Real.cos t / 2 + Real.sin t ^ 2 / 8) / (2 * (‖p 0 t‖ ^ 2 + 1)) by
          simp only [chart, Manifold.coe_sphereEquiv]
          show Manifold.rotLastTwo quarterBack _ 2 = _
          rw [Manifold.rotLastTwo_apply_two]
          simp [Knot.stereoInv_apply, quarterBack]
          field_simp
          linear_combination 32 * hv) +
          (Real.cos t / 2 + Real.sin t ^ 2 / 8) * (mul_inv_cancel₀ (by positivity :
            (2 * (‖p 0 t‖ ^ 2 + 1)) ≠ 0))
    have hpi := Real.pi_pos
    have hsign : ∀ t, (0 < Real.sin t → 0 < Real.sin (h t)) ∧
        (Real.sin t < 0 → Real.sin (h t) < 0) ∧ (Real.sin t = 0 → Real.sin (h t) = 0) ∧
        (Real.sin t = 0 → 0 < Real.cos t * Real.cos (h t) ∨ Real.cos t = 0) := by
      intro t
      obtain ⟨c, hc, e1, e2⟩ := hval t
      refine ⟨fun ht => pos_of_mul_pos_left (e1 ▸ ht) hc.le, fun ht => ?_, fun ht => ?_,
        fun ht => ?_⟩
      · by_contra hcon
        nlinarith [mul_nonneg (not_lt.1 hcon) hc.le]
      · rw [ht] at e1
        exact (mul_eq_zero.1 e1).resolve_right hc.ne'
      · rcases eq_or_ne (Real.cos t) 0 with h0 | h0
        · exact Or.inr h0
        · left
          rw [ht] at e2
          have : 0 < Real.cos t * (Real.cos (h t) * c) := by
            rw [e2]
            nlinarith [mul_self_pos.2 h0]
          exact pos_of_mul_pos_left (by rwa [← mul_assoc] at this) hc.le
    have c0 : 0 < Real.cos (h 0) := by simpa using (hsign 0).2.2.2 Real.sin_zero
    have cpi : Real.cos (h Real.pi) < 0 := by
      simpa using (hsign Real.pi).2.2.2 Real.sin_pi
    have c2 : 0 < Real.cos (h (2 * Real.pi)) := by
      simpa using (hsign (2 * Real.pi)).2.2.2 Real.sin_two_pi
    have w1 := (half_turn (ε := 1) hpi.le (hcg.mono (Icc_subset_Icc le_rfl (by linarith)))
      ((hsign 0).2.2.1 Real.sin_zero) ((hsign _).2.2.1 Real.sin_pi) (mul_neg_of_pos_of_neg c0 cpi)
      (fun t ht => by
        rw [one_mul]
        exact (hsign t).1 (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2))).1 (by simpa using c0)
    have w2 := (half_turn (ε := -1) (by linarith : Real.pi ≤ 2 * Real.pi)
      (hcg.mono (Icc_subset_Icc hpi.le le_rfl)) ((hsign _).2.2.1 Real.sin_pi)
      ((hsign _).2.2.1 Real.sin_two_pi) (mul_neg_of_neg_of_pos cpi c2)
      (fun t ht => by
        have hs : Real.sin t < 0 := by
          rw [← Real.sin_sub_two_pi]
          exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.2]) (by linarith [ht.1])
        linarith [(hsign t).2.1 hs])).1 (by linarith)
    have heq : h (2 * Real.pi) = h 0 := by
      simp [hh, hp, Real.sin_two_pi, Real.cos_two_pi]
    linarith

/-- The tube function minus the profile, on the part where one of height and tube function is
positive, is a regular equation of the rounded boundary. -/
theorem exists_regular_equation {χ : ℝ → ℝ} (hs : ContDiff ℝ ∞ χ) (ha : Antitone χ) (h0 : 0 < χ 0)
    (hχ : ∀ s, 1 / 16 ≤ s → χ s = 0) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ stabilisationModel χ) (hq' : q ∈ closure (stabilisationModel χ)ᶜ) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 3))) (G : EuclideanSpace ℝ (Fin 3) → ℝ), IsOpen U ∧ q ∈ U ∧
      ContDiff ℝ ∞ G ∧ G q = 0 ∧
      ∀ p ∈ U, (p ∈ stabilisationModel χ ↔ G p ≤ 0) ∧ (G p = 0 → fderiv ℝ G p ≠ 0) := by
  set u : EuclideanSpace ℝ (Fin 3) → ℝ := fun p => p 2 with hu
  set v : EuclideanSpace ℝ (Fin 3) → ℝ := stabilisationTube with hv
  have cu : ContDiff ℝ ∞ u := by rw [hu]; fun_prop
  have cv : ContDiff ℝ ∞ v := by rw [hv]; unfold stabilisationTube; fun_prop
  set G := fun p => u p * v p - χ (u p + v p) with hG
  have cG : ContDiff ℝ ∞ G := (cu.mul cv).sub (hs.comp (cu.add cv))
  have hnn : ∀ s, 0 ≤ χ s := fun s =>
    (hχ (max s (1 / 16)) (le_max_right _ _)).symm.trans_le (ha (le_max_left _ _))
  have hint : ∀ O : Set (EuclideanSpace ℝ (Fin 3)), IsOpen O → O ⊆ stabilisationModel χ →
      q ∉ O := fun O hO hsub hqO => by
    rw [closure_compl] at hq'
    exact hq' (interior_maximal hsub hO hqO)
  have hu0 : 0 ≤ u q := le_of_not_gt fun h =>
    hint {p | u p < 0} (isOpen_lt cu.continuous continuous_const) (fun _ hp => Or.inl hp.le) h
  have hv0 : 0 ≤ v q := le_of_not_gt fun h =>
    hint {p | v p < 0} (isOpen_lt cv.continuous continuous_const)
      (fun _ hp => Or.inr (Or.inl hp.le)) h
  have hpos : 0 < u q ∨ 0 < v q := by
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    rw [closure_compl] at hq'
    exact hq' (corner_mem_interior hs.continuous h0 (le_antisymm (not_lt.1 h1) hu0)
      (le_antisymm (not_lt.1 h2) hv0))
  have hiff : ∀ p, (0 < u p ∨ 0 < v p) → (p ∈ stabilisationModel χ ↔ G p ≤ 0) := by
    intro p hp
    refine ⟨?_, fun h => Or.inr (Or.inr (sub_nonpos.1 h))⟩
    rintro (h | h | h) <;> simp only [hG, sub_nonpos]
    · rcases hp with hp | hp
      · exact absurd hp (not_lt.2 h)
      · exact (mul_nonpos_of_nonpos_of_nonneg h hp.le).trans (hnn _)
    · rcases hp with hp | hp
      · exact (mul_nonpos_of_nonneg_of_nonpos hp.le h).trans (hnn _)
      · exact absurd hp (not_lt.2 h)
    · exact h
  refine ⟨{p | 0 < u p ∨ 0 < v p}, G,
    (isOpen_lt continuous_const cu.continuous).union (isOpen_lt continuous_const cv.continuous),
    hpos, cG, le_antisymm ((hiff q hpos).1 hq) (le_of_not_gt fun h => hint {p | G p < 0}
      (isOpen_lt cG.continuous continuous_const)
      (fun p hp => Or.inr (Or.inr (sub_nonpos.1 (le_of_lt hp)))) h),
    fun p hp => ⟨hiff p hp, fun hz hd => ?_⟩⟩
  set s := u p + v p with hs'
  set c := deriv χ s
  have hc : c ≤ 0 := ha.deriv_nonpos
  have huv : u p * v p = χ s := sub_eq_zero.1 hz
  have hup : 0 ≤ u p := by
    rcases hp with hp | hp
    · exact hp.le
    · exact nonneg_of_mul_nonneg_left (huv ▸ hnn s) hp
  have hvp : 0 ≤ v p := by
    rcases hp with hp | hp
    · exact nonneg_of_mul_nonneg_right (huv ▸ hnn s) hp
    · exact hp.le
  have hflat : u p * v p = 0 → c = 0 := fun h => by
    refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun t => ?_)
    rw [← huv, h]
    exact hnn t
  have hline : ∀ d, (v p - c) * deriv (fun t : ℝ => u (p + t • d)) 0 +
      (u p - c) * deriv (fun t : ℝ => v (p + t • d)) 0 = 0 := by
    intro d
    have hl : Differentiable ℝ fun t : ℝ => p + t • d := by fun_prop
    have e1 : HasDerivAt (fun t : ℝ => u (p + t • d)) (deriv (fun t : ℝ => u (p + t • d)) 0) 0 :=
      ((cu.differentiable (by simp)).comp hl).differentiableAt.hasDerivAt
    have e2 : HasDerivAt (fun t : ℝ => v (p + t • d)) (deriv (fun t : ℝ => v (p + t • d)) 0) 0 :=
      ((cv.differentiable (by simp)).comp hl).differentiableAt.hasDerivAt
    have e3 : HasDerivAt χ c ((fun t : ℝ => u (p + t • d)) 0 + (fun t : ℝ => v (p + t • d)) 0) := by
      simp only [zero_smul, add_zero]
      exact ((hs.differentiable (by simp)) s).hasDerivAt
    have e4 : HasDerivAt (fun t : ℝ => p + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p
    have e5 : HasFDerivAt G (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (p + (0 : ℝ) • d) := by
      simpa [hd] using ((cG.differentiable (by simp)) p).hasFDerivAt
    have e6 : HasDerivAt (fun t : ℝ => u (p + t • d) * v (p + t • d) -
        χ (u (p + t • d) + v (p + t • d))) _ 0 := (e1.mul e2).sub (e3.comp 0 (e1.add e2))
    have e7 : HasDerivAt (fun t : ℝ => u (p + t • d) * v (p + t • d) -
        χ (u (p + t • d) + v (p + t • d))) ((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) d) 0 :=
      e5.comp_hasDerivAt (f := fun t : ℝ => p + t • d) 0 e4
    have := e6.unique e7
    simp at this
    linarith
  have dsq : ∀ a b : ℝ, HasDerivAt (fun t => (a + t * b) ^ 2) (2 * a * b) 0 := fun a b => by
    simpa [mul_assoc] using ((((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a).fun_pow 2)
  have dv : ∀ d : EuclideanSpace ℝ (Fin 3), HasDerivAt (fun t : ℝ => v (p + t • d))
      (4 * (p 0 ^ 2 + p 2 ^ 2 - 1) * (p 0 * d 0 + p 2 * d 2) + 2 * p 1 * d 1) 0 := fun d => by
    have := ((((dsq (p 0) (d 0)).add (dsq (p 2) (d 2))).sub_const 1).fun_pow 2 |>.add
      (dsq (p 1) (d 1))).sub_const (1 / 16)
    refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp [hv, stabilisationTube]
    · simp; ring
  have du : ∀ d : EuclideanSpace ℝ (Fin 3), HasDerivAt (fun t : ℝ => u (p + t • d)) (d 2) 0 :=
    fun d => by
      simpa [hu] using ((hasDerivAt_id (0 : ℝ)).mul_const (d 2)).const_add (p 2)
  have hall : ∀ d : EuclideanSpace ℝ (Fin 3), (v p - c) * d 2 + (u p - c) *
      (4 * (p 0 ^ 2 + p 2 ^ 2 - 1) * (p 0 * d 0 + p 2 * d 2) + 2 * p 1 * d 1) = 0 := fun d => by
    have := hline d
    rwa [(du d).deriv, (dv d).deriv] at this
  have ex := hall (EuclideanSpace.single 0 1)
  have ey := hall (EuclideanSpace.single 1 1)
  have ez := hall (EuclideanSpace.single 2 1)
  simp at ex ey ez
  have hb : u p - c ≠ 0 := fun hb => by
    rw [hb] at ez
    have : u p = 0 := by linarith
    have : c = 0 := hflat (by simp [this])
    rcases hp with hp | hp <;> simp_all
  have hy : p 1 = 0 := by
    rcases ey with e | e
    · exact absurd e hb
    · exact e
  have hw : p 0 ^ 2 + p 2 ^ 2 - 1 ≠ 0 := fun hw => by
    have : v p = -1 / 16 := by simp [hv, stabilisationTube, hy, hw]; norm_num
    linarith
  have hx : p 0 = 0 := by
    rcases ex with e | e | e
    · exact absurd e hb
    · exact absurd e hw
    · exact e
  rcases (mul_nonneg hup hvp).eq_or_lt with h | h
  · rcases mul_eq_zero.1 h.symm with hu' | hv'
    · exact hb (by rw [hu', hflat h.symm, sub_zero])
    · rcases hp with hp | hp
      · rw [hflat h.symm, hv'] at ez
        simp only [sub_zero, zero_add, mul_eq_zero] at ez
        rcases ez with e | e | e
        · exact hp.ne' e
        · simp at e; exact hw e
        · exact hp.ne' e
      · exact hp.ne' hv'
  · have hs16 : s < 1 / 16 := lt_of_not_ge fun hge => by linarith [hχ s hge]
    have hz2 : p 2 < 1 / 16 := by
      have : u p = p 2 := rfl
      linarith
    have hv16 : (p 0 ^ 2 + p 2 ^ 2 - 1) ^ 2 - 1 / 16 < 1 / 16 := by
      have : v p = (p 0 ^ 2 + p 2 ^ 2 - 1) ^ 2 - 1 / 16 := by simp [hv, stabilisationTube, hy]
      linarith
    have hz0 : 0 ≤ p 2 := hup
    rw [hx] at hv16
    nlinarith [mul_le_mul hz2.le hz2.le hz0 (by norm_num : (0 : ℝ) ≤ 1 / 16)]

/-- The corners are rounded: near every point of the new common boundary where something was
added, the first piece is a regular sublevel set of a smooth function and the common boundary is
its zero set, a smooth surface. -/
theorem smooth_boundary (h : IsStabilisation H₁ H₂ K₁ K₂) {x : M}
    (hx : x ∈ closure (K₁ \ H₁) ∩ K₂) :
    ∃ (U : Set M) (f : M → ℝ), IsOpen U ∧ x ∈ U ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ f U ∧
      mfderiv (𝓡 3) 𝓘(ℝ) f x ≠ 0 ∧
      ∀ y ∈ U, (y ∈ K₁ ↔ f y ≤ 0) ∧ (y ∈ K₁ ∩ K₂ ↔ f y = 0) := by
  obtain ⟨φ, χ, hs, ha, h0, hχ, hφ, hinj, hl, -, rfl, rfl⟩ := h
  have hc : Continuous φ := hφ.contMDiff.continuous
  have hmap : IsOpenMap φ := hφ.isOpenMap
  set N := stabilisationModel χ with hN
  have hpre : φ ⁻¹' (H₁ ∪ φ '' N) = N := by
    rw [preimage_union, hl, preimage_image_eq _ hinj, union_eq_right]
    exact fun q hq => Or.inl hq
  have hNc : IsClosed N := by
    have ht : Continuous stabilisationTube := by unfold stabilisationTube; fun_prop
    have h2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 2 := by fun_prop
    exact (isClosed_le h2 continuous_const).union ((isClosed_le ht continuous_const).union
      (isClosed_le (h2.mul ht) (hs.continuous.comp (h2.add ht))))
  have hball : closure ((H₁ ∪ φ '' N) \ H₁) ⊆ φ '' (N ∩ closedBall 0 2) := by
    refine closure_minimal ?_
      (((isCompact_closedBall 0 2).inter_left hNc).image hc).isClosed
    rintro y ⟨hy | ⟨q, hq, rfl⟩, hn⟩
    · exact absurd hy hn
    · have h1 : q ∉ φ ⁻¹' H₁ := hn
      rw [hl] at h1
      exact ⟨q, ⟨hq, by simpa using norm_le_two_of_mem_model hχ hq (not_le.1 h1)⟩, rfl⟩
  obtain ⟨q, ⟨hqN, -⟩, rfl⟩ := hball hx.1
  have hq' : q ∈ closure Nᶜ := by
    have hm := hx.2
    have : φ ⁻¹' closure (H₁ ∪ φ '' N)ᶜ ⊆ closure Nᶜ := by
      calc φ ⁻¹' closure (H₁ ∪ φ '' N)ᶜ ⊆ closure (φ ⁻¹' (H₁ ∪ φ '' N)ᶜ) :=
            hmap.preimage_closure_subset_closure_preimage
        _ = closure Nᶜ := by rw [preimage_compl, hpre]
    exact this hm
  obtain ⟨U, G, hU, hqU, cG, hGq, hUG⟩ := exists_regular_equation hs ha h0 hχ hqN hq'
  have hG : ∀ p, Function.invFun φ (φ p) = p := Function.leftInverse_invFun hinj
  refine ⟨φ '' U, fun y => G (Function.invFun φ y), hmap U hU, ⟨q, hqU, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨p, -, rfl⟩
    have hinv : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (Function.invFun φ) (φ p) := by
      refine (hφ p).localInverse_contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(hφ p).localInverse_eventuallyEq_right] with y hy
      conv_lhs => rw [← show φ ((hφ p).localInverse y) = y from hy]
      exact hG _
    exact (cG.contMDiff.contMDiffAt.comp _ hinv).contMDiffWithinAt
  · intro hzero
    have hfd : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => G (Function.invFun φ y)) (φ q) := by
      have hinv : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (Function.invFun φ) (φ q) := by
        refine (hφ q).localInverse_contMDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [(hφ q).localInverse_eventuallyEq_right] with y hy
        conv_lhs => rw [← show φ ((hφ q).localInverse y) = y from hy]
        exact hG _
      exact (cG.contMDiff.contMDiffAt.comp _ hinv).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp q hfd ((hφ.contMDiff q).mdifferentiableAt (by simp))
    have heq : (fun y => G (Function.invFun φ y)) ∘ φ = G := funext fun p => by simp [hG]
    rw [heq, hzero, mfderiv_eq_fderiv] at hcomp
    refine (hUG q hqU).2 hGq (ContinuousLinearMap.ext fun d => ?_)
    exact (DFunLike.congr_fun hcomp d).trans rfl
  · rintro _ ⟨p, hp, rfl⟩
    have hK : φ p ∈ H₁ ∪ φ '' N ↔ G p ≤ 0 := by
      rw [← mem_preimage, hpre]
      exact (hUG p hp).1
    simp only [hG]
    refine ⟨hK, ⟨fun hy => le_antisymm (hK.1 hy.1) (le_of_not_gt fun hlt => ?_), fun hy =>
      ⟨hK.2 hy.le, ?_⟩⟩⟩
    · have hy2 := hy.2
      rw [closure_compl] at hy2
      refine hy2 (interior_maximal ?_ (hmap _ (hU.inter (isOpen_lt cG.continuous continuous_const)))
        ⟨p, ⟨hp, hlt⟩, rfl⟩)
      rintro _ ⟨r, ⟨hr, hr'⟩, rfl⟩
      have hr'' : r ∈ φ ⁻¹' (H₁ ∪ φ '' N) := by
        rw [hpre]
        exact (hUG r hr).1.2 (le_of_lt hr')
      exact hr''
    · rw [closure_compl]
      intro hin
      have hpin : p ∈ interior N := by
        rw [← hpre]
        exact preimage_interior_subset_interior_preimage hc hin
      refine (hUG p hp).2 hy (IsLocalMax.fderiv_eq_zero ?_)
      filter_upwards [isOpen_interior.mem_nhds hpin, hU.mem_nhds hp] with r hr hr'
      rw [hy]
      exact (hUG r hr').1.1 (interior_subset hr)

/-- A stabilised surface is smooth where it differs from the old one, the edges of the tube
included. -/
theorem smooth_surface {S T : Set M} (h : IsSurfaceStabilisation S T) {x : M}
    (hx : x ∈ closure (T \ S)) :
    ∃ (U : Set M) (f : M → ℝ), IsOpen U ∧ x ∈ U ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ f U ∧
      mfderiv (𝓡 3) 𝓘(ℝ) f x ≠ 0 ∧ ∀ y ∈ U, (y ∈ T ↔ f y = 0) := by
  obtain ⟨g, A₁, A₂, B₁, B₂, hsp, rfl, hst, rfl⟩ := h
  have hcl : IsClosed A₂ := hsp.isSmoothHandlebody_snd.isCompact.isClosed
  have hK : B₂ = closure B₁ᶜ := by
    obtain ⟨φ, χ, -, -, -, -, -, -, -, -, -, rfl⟩ := hst
    rfl
  have hsub := (subset_fst_and_added_subset_snd hst).1
  have hmem : (B₁ ∩ B₂) \ (A₁ ∩ A₂) ⊆ (B₁ \ A₁) ∩ B₂ := by
    rintro y ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, fun hA => ?_⟩, h2⟩
    have hy2 : y ∉ A₂ := fun h' => h3 ⟨hA, h'⟩
    rw [hK, closure_compl] at h2
    refine h2 (interior_maximal (fun z hz => hsub ?_) hcl.isOpen_compl hy2)
    exact (hsp.union_eq_univ.ge (mem_univ z)).resolve_right hz
  obtain ⟨U, f, hU, hxU, hf, hd, hzero⟩ := smooth_boundary hst (x := x)
    ⟨closure_mono (fun y hy => (hmem hy).1) hx, by
      have := closure_mono (fun y hy => (hmem hy).2) hx
      rwa [(isClosed_snd_and_union hst).1.closure_eq] at this⟩
  exact ⟨U, f, hU, hxU, hf, hd, fun y hy => (hzero y hy).2⟩

/-- The handle may be drilled from either handlebody: of a splitting both the stabilisation into
the second piece and that into the first give stabilisations of the same surface. -/
theorem isSurfaceStabilisation_either_side {g : ℕ}
    {A₁ A₂ B₁ B₂ : Set M} (hsp : IsSmoothHeegaardSplitting g A₁ A₂)
    (h : IsStabilisation A₁ A₂ B₁ B₂ ∨ IsStabilisation A₂ A₁ B₁ B₂) :
    IsSurfaceStabilisation (A₁ ∩ A₂) (B₁ ∩ B₂) :=
  h.elim (fun h => ⟨g, _, _, _, _, hsp, rfl, h, rfl⟩)
    fun h => ⟨g, _, _, _, _, hsp.symm, inter_comm A₂ A₁, h, rfl⟩

/-- Only Heegaard surfaces are stabilised. -/
theorem exists_isHeegaardSurface_of_isSurfaceStabilisation
    {S T : Set M}
    (h : IsSurfaceStabilisation S T) : ∃ g, IsHeegaardSurface g S := by
  obtain ⟨g, A₁, A₂, B₁, B₂, hsp, hS, -⟩ := h
  exact ⟨g, A₁, A₂, hsp, hS⟩

/-- Non-example: a plane in three-space, in a chart the common face of two half-spaces, has no
stabilisation as a surface, though the pair of half-spaces has one as a pair. -/
theorem halfSpaces_isStabilisation_and_plane_not_isSurfaceStabilisation :
    (∃ K₁ K₂, IsStabilisation ({q | q 2 ≤ 0} : Set (EuclideanSpace ℝ (Fin 3))) {q | 0 ≤ q 2}
      K₁ K₂) ∧
    ∀ T, ¬ IsSurfaceStabilisation ({q | q 2 = 0} : Set (EuclideanSpace ℝ (Fin 3))) T := by
  refine ⟨⟨_, _, id, profile, profile_spec.1, profile_spec.2.1, profile_spec.2.2.1,
    profile_spec.2.2.2, (Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞).isLocalDiffeomorph,
    Function.injective_id, rfl, rfl, rfl, rfl⟩, fun T hT => ?_⟩
  obtain ⟨g, A₁, A₂, B₁, B₂, hsp, -, -⟩ := hT
  have hc : IsCompact (univ : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [← hsp.union_eq_univ]
    exact hsp.isSmoothHandlebody_fst.isCompact.union hsp.isSmoothHandlebody_snd.isCompact
  exact noncompact_univ _ hc

end Manifold3.StabilisationSanity

end
