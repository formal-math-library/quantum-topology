/-
Normal sections of surfaces that are explicit near the rays of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GivenRaySection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleStillSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayBoxes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripScales
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceRoom
import Canon.Lemmas.SeibergWitten.VortexEnd.JoinedSections
import Canon.Lemmas.SeibergWitten.VortexEnd.NarrowSections

/-!
# Normal sections near the rays of the handles

The surfaces of all discs and pages run along the rays of the handles, where an explicit normal
section is known. We may choose the normal sections of the surfaces such that all of them are equal
to this one there.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasRoom.exists_isGivenSection`
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasRoom.exists_hasSections`
-/

open Filter Manifold Metric SeibergWitten.LargeField SeibergWitten.VortexEnd
open SeibergWitten.VortexLine Set Topology
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten

/-- Normal sections with a weaker property. -/
theorem VortexEnd.StillSet.HasSections.mono {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {N : StillSet he u J}
    {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
    {V : Set Y} {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
    {σ₀ : ℝ → Y → ℍ[ℝ]} {Q Q' : (σ P B : ℝ → Y → ℍ[ℝ]) → (d : ℝ) → (foot : ℝ × Y → ℝ × Y) →
      (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) → Prop} (h : N.HasSections v μ T k m m' ν V a a' σ₀ Q)
    (hQ : ∀ σ P B d foot R, Q σ P B d foot R → Q' σ P B d foot R) :
    N.HasSections v μ T k m m' ν V a a' σ₀ Q' := by
  intro l
  obtain ⟨V', h1, h2, S₀, h3⟩ := h l
  refine ⟨V', h1, h2, S₀, fun S hS => ?_⟩
  obtain ⟨r₀, hr₀, h4⟩ := h3 S hS
  refine ⟨r₀, hr₀, fun r hr hr' ε hε => ?_⟩
  obtain ⟨h5, σ, P, B, d, foot, R, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h4 r hr hr' ε hε
  exact ⟨h5, σ, P, B, d, foot, R, h6, h7, h8, h9, h10, h11, h12,
    fun d' hd' => hQ _ _ _ _ _ _ (h13 d' hd')⟩

/-- The given section matters only near the set `K`, and smaller sets will do. -/
theorem VortexEnd.AgreesNear.congr {Y : Type*} [TopologicalSpace Y] {K K' S X : Set Y}
    {σ₁ P₁ B₁ σ₂ B₂ σ P B : ℝ → Y → ℍ[ℝ]} {f₁ : Y → Y} {R₁ : Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {d : ℝ}
    {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (h : AgreesNear K S σ₁ P₁ B₁ f₁ R₁ σ P B d foot R) (hK : K' ⊆ K)
    (h₁ : ∀ᶠ y in 𝓝ˢ K, ∀ t, σ₁ t y = σ₂ t y ∧ B₁ t y = B₂ t y)
    (h₂ : ∀ t y, ‖σ t y‖ < d → (foot (t, y)).2 ∈ S → y ∈ interior K')
    (hX : X ∈ ({K, K'} : Set (Set Y))) : AgreesNear X S σ₂ P₁ B₂ f₁ R₁ σ P B d foot R := by
  have hXK : X ⊆ K := by
    rcases hX with rfl | rfl
    exacts [subset_rfl, hK]
  refine ⟨?_, h.2.filter_mono (nhdsSet_mono hXK), fun t y hy hy' => ?_⟩
  · filter_upwards [h.1.filter_mono (nhdsSet_mono hXK), h₁.filter_mono (nhdsSet_mono hXK)]
      with y hy hy' t
    rw [(hy t).1, (hy t).2.1, (hy t).2.2, (hy' t).1, (hy' t).2]
    exact ⟨rfl, rfl, rfl⟩
  · have h8 := interior_subset (h₂ t y hy hy')
    rcases hX with rfl | rfl
    exacts [hK h8, h8]

namespace HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- Tubes about the rays are closed. -/
theorem AlignedField.isClosed_rayTube [T2Space M] {l₁ l₂ r : ℝ} (hl : 0 ≤ l₁) (hr : 0 ≤ r)
    (hB : l₂ + r < B) : IsClosed (N.rayTube l₁ l₂ r) := by
  refine isClosed_iUnion_of_finite fun j => ?_
  have h1 : {p : EuclideanSpace ℝ (Fin 3) | p 0 ∈ Icc l₁ l₂ ∧ p 1 ^ 2 + p 2 ^ 2 ≤ r ^ 2} ⊆
      closedBall 0 (l₂ + r) := fun p ⟨h1, h2⟩ => by
    rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg p) (by linarith [h1.1, h1.2]),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith [h1.1, h1.2]
  have h2 : IsCompact {p : EuclideanSpace ℝ (Fin 3) | p 0 ∈ Icc l₁ l₂ ∧
      p 1 ^ 2 + p 2 ^ 2 ≤ r ^ 2} := (isCompact_closedBall 0 (l₂ + r)).of_isClosed_subset
    ((isClosed_Icc.preimage (f := fun p : EuclideanSpace ℝ (Fin 3) => p 0) (by fun_prop)).inter
      (isClosed_le (f := fun p : EuclideanSpace ℝ (Fin 3) => p 1 ^ 2 + p 2 ^ 2) (by fun_prop)
        continuous_const)) h1
  exact (h2.image_of_continuousOn ((N.handle j).continuousOn.mono fun p hp =>
    (N.isScaled j).source_eq ▸ (closedBall_subset_ball hB) (h1 hp))).isClosed

/-- Thinner and shorter tubes about the rays. -/
theorem AlignedField.rayTube_subset_interior {l₁ l₂ l₁' l₂' r r' : ℝ} (hl : 0 ≤ l₁) (hr : 0 ≤ r)
    (hr' : r < r') (hB : l₂ + r < B) (hl₁ : l₁' < l₁) (hl₂ : l₂ < l₂') :
    N.rayTube l₁ l₂ r ⊆ interior (N.rayTube l₁' l₂' r') := by
  refine iUnion_subset fun j => ?_
  rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
  have h3 : p ∈ (N.handle j).source := (N.isScaled j).source_eq ▸ mem_ball_zero_iff.2 (by
    rw [← sq_lt_sq₀ (norm_nonneg p) (by linarith [h1.1, h1.2]),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith [h1.1, h1.2])
  have h4 : ∀ᶠ p : EuclideanSpace ℝ (Fin 3) in 𝓝 p, p 0 ∈ Icc l₁' l₂' ∧
      p 1 ^ 2 + p 2 ^ 2 ≤ r' ^ 2 := by
    have h5 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 3) => p 0) p := by fun_prop
    have h6 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 3) => p 1 ^ 2 + p 2 ^ 2) p := by fun_prop
    exact (h5.eventually_mem (Icc_mem_nhds (hl₁.trans_le h1.1) (h1.2.trans_lt hl₂))).and
      ((h6.eventually_lt continuousAt_const (h2.trans_lt (by gcongr))).mono fun _ h => h.le)
  refine mem_interior_iff_mem_nhds.2 (mem_of_superset ((N.handle j).image_mem_nhds h3 h4) ?_)
  exact subset_iUnion_of_subset j subset_rfl

/-- On the rays the field has the direction of the ray. -/
private theorem field_ray (hB : H.radius 0 < B) {r : ℝ} (hr : r ∈ Ioo 0 H.tubeLength)
    (hs : H.speed r = 1) (j : Fin g ⊕ Fin g) :
    N.field (N.handle j (spacePoint (r, 0))) = ![zeroSign j, 0, 0] := by
  have h1 : spacePoint ((r : ℂ), 0) ∈ ball 0 B := by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) ((H.radius_pos le_rfl).trans hB).le,
      norm_spacePoint_sq]
    have h2 := H.tubeLength_le_core.trans (H.le_radius 0 le_rfl)
    rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    nlinarith [hr.1, hr.2]
  rw [(N.isScaled j).field_apply _ h1, H.isFlatRay.field_apply ((r : ℂ), 0)
    (.inr ⟨hr, by simpa using H.tubeWidth_pos, by simpa using H.tubeWidth_pos⟩)]
  ext i
  fin_cases i <;> simp [hs]

variable {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y}

/-- On the rays the explicit section is zero. -/
private theorem axisSection_ray (hB : H.radius 0 < B) (hn : N.IsFitting (direction he u)) {r : ℝ}
    (hr : r ∈ Ioo 0 H.tubeLength) (hs : H.speed r = 1) (j : Fin g ⊕ Fin g) :
    N.axisSection (direction he u) j (N.handle j (spacePoint (r, 0))) = 0 := by
  have hσ : (zeroSign j * zeroSign j : ℝ) = 1 := by cases j <;> simp [zeroSign]
  obtain ⟨n₀, hn₀⟩ := hn.exists_eq j
  have h0 := N.axisSpinor_spec (hn.dotProduct_self (N.handle j 0))
  have hB' : 0 < B := (H.radius_pos le_rfl).trans hB
  have h1 : spacePoint ((r : ℂ), 0) ∈ ball 0 B := by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) hB'.le, norm_spacePoint_sq]
    have h2 := H.tubeLength_le_core.trans (H.le_radius 0 le_rfl)
    rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    nlinarith [hr.1, hr.2]
  have h2 {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) :
      direction he u (N.handle j p) = n₀ :=
    hn₀ _ ((N.handle j).map_source ((N.isScaled j).source_eq ▸ hp))
  have h3 := hn.dotProduct_self (N.handle j 0)
  rw [h2 (mem_ball_self hB')] at h0 h3
  rw [AlignedField.axisSection, field_ray hB hr hs j, h2 h1, alphaPart]
  have h4 : (![zeroSign j, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![zeroSign j, 0, 0] = 1 := by simp [hσ]
  rw [h4, Real.sqrt_one, inv_one, one_smul, h0.2, neg_mul, mul_assoc,
    imQ_mul_self_of_dotProduct_self h3]
  simp

variable [MeasurableSpace M] [BorelSpace M] {G₁ G₂ : ExactField o} {k m n : ℕ}
  {δ₁ η₁ : ℝ} {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁} {s : FineScale w d}

variable (h : R.HasRoom s) (hH : s.handle.IsRaised H s.left s.right) (hs : 156 ≤ s.room)
  (hμ : 0 < μ) (hB : H.radius 0 < B) (hn : N.IsFitting (direction he u))

include h hH hs hμ hB hn

/-- The set where nothing moves ends before these parts of the rays. -/
private theorem notMem_carrier {r : ℝ}
    (hr : r ∈ Icc (s.strip - 6) (s.right + 3 / 4 * s.room + 1 / 4)) (j : Fin g ⊕ Fin g) :
    N.handle j (spacePoint (r, 0)) ∉ R.still.carrier := by
  have h0 := s.hasLongRay
  have hl := h0.one_le
  have hl' := hH.tubeLength_eq ▸ h0.add_le_tubeLength
  have hst : s.strip = s.start + 5 * s.room / 8 := rfl
  have h1 : r ∈ Ioo 0 H.tubeLength := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have h2 : H.speed r = 1 := hH.speed_eq ▸ h0.speed_eq r (by linarith [hr.1])
  intro hy
  obtain h3 | h3 := h.hasBoxes.carrier_subset hy
  · obtain ⟨-, -, h4, -⟩ := R.still.eventually_vacuum.self_of_nhdsSet _ (interior_subset h3)
    refine h4 ?_
    have h5 := (h.eventually_eq j ((r : ℂ), 0) ⟨by simp; linarith [hr.1], by simp; linarith [hr.2]⟩
      (by simp)).self_of_nhds.2.2
    rw [h5, axisSection_ray hB hn h1 h2, smul_zero]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h3
    rw [(h.isRayChart i).image_closure_rayBox (zeroSign_eq i) hμ (by linarith) (by norm_num)] at hi
    obtain ⟨p, ⟨hp, hp'⟩, hpr⟩ := hi
    have hR := H.tubeLength_le_core.trans (H.le_radius 0 le_rfl)
    have h4 : p ∈ (N.handle i).source := (N.isScaled i).source_eq ▸ mem_ball_zero_iff.2 (by
      have h4 : s.start + s.room / 2 + 17 / 8 ≤ B := by linarith [h0.add_le, h0.lt]
      rw [← sq_lt_sq₀ (norm_nonneg p) ((H.radius_pos le_rfl).trans hB).le,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      nlinarith [hp.1, hp.2])
    have h5 : spacePoint ((r : ℂ), 0) ∈ (N.handle j).source := (N.isScaled j).source_eq ▸ (by
      rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) ((H.radius_pos le_rfl).trans hB).le,
        norm_spacePoint_sq, Complex.norm_real, Real.norm_of_nonneg h1.1.le]
      nlinarith [h1.1, h1.2])
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (N.disjoint hij) (.inl ((N.handle i).map_source h4))
        (.inl (hpr ▸ (N.handle j).map_source h5))
    have h6 := congrFun (congrArg (·.ofLp) ((N.handle i).injOn h4 h5 hpr)) 0
    have h7 : p 0 = r := by simpa [spacePoint] using h6
    linarith [hp.2, hr.1]

variable (hA : Disjoint A (F.short.image F.short.radius))
  (hfr : ∀ j, ∀ y ∈ (N.core (s.right + s.room) j).target, ∀ i, e i y = N.frame i y)

include hA hfr

/-- What is known near these parts of the rays. -/
private theorem eventually_ray {r : ℝ}
    (hr : r ∈ Icc (s.strip - 6) (s.right + 3 / 4 * s.room + 1 / 4)) (j : Fin g ⊕ Fin g) :
    ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), y ∉ R.still.carrier ∧
      (∀ _ : Unit, y ∉ R.tube.image R.tube.radius) ∧ (∀ k, e k y = N.frame k y) ∧
      imQ ![zeroSign j, 0, 0] * N.axisSpinor (direction he u) j =
        -(N.axisSpinor (direction he u) j * imQ (direction he u y)) ∧
      ∀ t, R.unit t y = (√(N.field y ⬝ᵥ N.field y))⁻¹ • N.field y ∧
        R.σ t y = alphaPart (R.unit t y) (direction he u y)
          ((2 * μ) • N.axisSpinor (direction he u) j) := by
  have h0 := s.hasLongRay
  have hl := h0.one_le
  have hl' := hH.tubeLength_eq ▸ h0.add_le_tubeLength
  have hst : s.strip = s.start + 5 * s.room / 8 := rfl
  have hR := H.tubeLength_le_core.trans (H.le_radius 0 le_rfl)
  obtain ⟨n₀, hn₀⟩ := hn.exists_eq j
  have hB' : 0 < B := (H.radius_pos le_rfl).trans hB
  have h1 : spacePoint ((r : ℂ), 0) ∈ (N.core (s.right + s.room) j).source := by
    rw [N.source_core (by linarith), mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _)
      (by linarith [hr.1, hr.2]), norm_spacePoint_sq, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hr.1])]
    nlinarith [hr.1, hr.2]
  have h2 : N.handle j (spacePoint ((r : ℂ), 0)) ∈ (N.core (s.right + s.room) j).target :=
    (N.core (s.right + s.room) j).map_source h1
  have h3 := (N.axisSpinor_spec (hn.dotProduct_self (N.handle j 0))).2
  rw [hn₀ _ ((N.handle j).map_source ((N.isScaled j).source_eq ▸ mem_ball_self hB'))] at h3
  filter_upwards [R.still.isClosed_carrier.isOpen_compl.mem_nhds
    (notMem_carrier h hH hs hμ hB hn hr j), (N.core (s.right + s.room) j).open_target.mem_nhds h2,
    h.eventually_eq j ((r : ℂ), 0) ⟨by simp; linarith [hr.1], by simp; linarith [hr.2]⟩ (by simp)]
    with y h4 h5 ⟨h6, h7, _⟩
  have h8 : y ∈ (N.handle j).target := by
    obtain ⟨p, hp, rfl⟩ := (N.core (s.right + s.room) j).image_source_eq_target ▸ h5
    exact (N.handle j).map_source hp.1
  have h9 : y ∉ R.ends := fun h => h4 (interior_subset (R.hasSurface.subset_interior h))
  have h10 (t : ℝ) : R.unit t y = (√(N.field y ⬝ᵥ N.field y))⁻¹ • N.field y := by
    rw [← ((R.isFilled t).unit_eq h9).2, h6]
  refine ⟨h4, fun _ ⟨p, hp, hpy⟩ => disjoint_left.1 hA (N.handle_subset j h8) ⟨p,
    lt_of_lt_of_le hp R.radius_le, hpy⟩, hfr j y h5, by rw [hn₀ y h8, h3], fun t =>
      ⟨h10 t, ?_⟩⟩
  rw [h7 h9 t, AlignedField.axisSection, h10, alphaPart, alphaPart, mul_smul_comm, smul_mul_assoc,
    ← smul_sub, smul_comm]

/-- **The explicit section near the rays of the handles** is a given section for each surface with
room, in all thin tubes about the rays. -/
theorem AlignedField.SolvableSurface.HasRoom.exists_isGivenSection [T2Space M] [CompactSpace M]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))) (hu0 : ∀ y, u y ≠ 0) :
    ∃ r₁ > 0, ∀ r ∈ Ioc 0 r₁,
      let K := N.rayTube (s.strip - 5) (s.right + 3 / 4 * s.room + 1 / 4) r
      let K' := N.rayTube (s.strip - 4 - r) (s.right + 3 / 4 * s.room + r) r
      let S := N.rayTube (s.strip - 4) (s.right + 3 / 4 * s.room) 0
      K' ⊆ K ∧ IsClosed S ∧ S ⊆ interior K' ∧ ∃ K₀ σ₁ β,
        R.still.IsGivenSection R.unit (fun _ : Unit => R.tube) R.σ K K₀ σ₁ (fun _ _ => 0) β
          N.axisFoot (fun _ => AlignedField.axisProjection) ∧ ∀ᶠ y in 𝓝ˢ K₀, ∀ t,
          σ₁ t y = N.raySection (N.axisSpinor (direction he u)) (direction he u) R.unit t y ∧
            β t y = N.raySpinor (N.axisSpinor (direction he u)) (direction he u) R.unit t y := by
  have h0 := s.hasLongRay
  have hl := h0.one_le
  have hl' := hH.tubeLength_eq ▸ h0.add_le_tubeLength
  have hst : s.strip = s.start + 5 * s.room / 8 := rfl
  have hR := H.tubeLength_le_core.trans (H.le_radius 0 le_rfl)
  have hsr := h0.add_le
  have hsl := h0.lt
  set b := s.right + 3 / 4 * s.room + 1 / 4 with hb₀
  have hray (r : ℝ) (hr : r ∈ Ioo 0 B) (j : Fin g ⊕ Fin g) :
      spacePoint ((r : ℂ), 0) ∈ (N.handle j).source := (N.isScaled j).source_eq ▸ (by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (hr.1.trans hr.2).le,
      norm_spacePoint_sq, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    nlinarith [hr.1, hr.2])
  -- what is known near the rays is known a bit longer, too
  obtain ⟨b', hb', hb⟩ : ∃ b' > b, ∀ r ∈ Icc (s.strip - 6) b', ∀ j,
      ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), y ∉ R.still.carrier ∧
        (∀ _ : Unit, y ∉ R.tube.image R.tube.radius) ∧ (∀ k, e k y = N.frame k y) ∧
        imQ ![zeroSign j, 0, 0] * N.axisSpinor (direction he u) j =
          -(N.axisSpinor (direction he u) j * imQ (direction he u y)) ∧
        ∀ t, R.unit t y = (√(N.field y ⬝ᵥ N.field y))⁻¹ • N.field y ∧
          R.σ t y = alphaPart (R.unit t y) (direction he u y)
            ((2 * μ) • N.axisSpinor (direction he u) j) := by
    have h1 := eventually_ray h hH hs hμ hB hn hA hfr (r := b) ⟨by linarith, le_rfl⟩
    have h2 (j : Fin g ⊕ Fin g) :
        ContinuousAt (fun r : ℝ => N.handle j (spacePoint ((r : ℂ), 0))) b :=
      ContinuousAt.comp (g := N.handle j) (f := fun r : ℝ => spacePoint ((r : ℂ), 0))
        ((N.handle j).continuousAt (hray _ ⟨by linarith, by linarith⟩ j))
        (isBoundedLinearMap_spacePoint.continuous.comp (by fun_prop)).continuousAt
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 fun j =>
      (h2 j).eventually (h1 j).eventually_nhds)
    refine ⟨_, lt_add_of_pos_right _ (half_pos hε), fun r hr j => ?_⟩
    obtain h4 | h4 := le_total r b
    · exact eventually_ray h hH hs hμ hB hn hA hfr ⟨hr.1, h4⟩ j
    · exact h3 (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h4)]; linarith [hr.2]) j
  set l₂ := min b' (b + 1 / 2) with hl₂
  have hl₂b : b < l₂ := lt_min hb' (by linarith)
  have hl₂t : l₂ ≤ b + 1 / 2 := min_le_right _ _
  have hrate (r : ℝ) (hr : r ≤ s.right + s.room) : 1 ≤ H.rate r :=
    (h0.rate_eq_of_le r hr).symm.trans_le (hH.rate_le r)
  obtain ⟨K₀, σ₁, β, hK₀, h1⟩ := AlignedField.exists_isGivenSection N R.still
    (σ₀ := R.σ) (x := N.axisSpinor (direction he u)) (l := s.start + s.room + 3 / 2)
    (l₀ := s.start) (l₁ := s.strip - 6) (l₂ := l₂) (δ₁ := 1 / 8) hμ hB
    (contMDiff_direction he u hu hu0) (fun y => dotProduct_direction_self he u (hu0 y))
    R.hasSurface.isSteady_field R.hasSurface.dotProduct_self (by linarith) (by linarith)
    (by linarith) (by linarith) (fun r hr => hH.speed_eq ▸ h0.speed_eq r hr.le)
    (fun r hr => one_pos.trans_le (hrate r (by linarith [hr.2])))
    (by
      filter_upwards [isOpen_Iio.mem_nhdsSet.2 (Iic_subset_Iio.2 (show s.start + s.room + 3 / 2 <
        s.left by linarith))] with r hr
      rw [hH.rate_eq r fun h => (not_lt.2 h.1) hr,
        h0.rate_eq_of_le r (by linarith [show r < s.left from hr])])
    h.isRayChart (by linarith) (by norm_num) (by linarith)
    (fun j => ⟨(N.axisSpinor_spec (hn.dotProduct_self _)).1, h.spinor_eq j⟩)
    fun j r hr => hb r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩ j
  obtain ⟨r₂, hr₂, h1⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h1
  refine ⟨min r₂ (1 / 4), lt_min hr₂ (by norm_num), fun r hr => ?_⟩
  have hr1 : r ≤ 1 / 4 := hr.2.trans (min_le_right _ _)
  have h2 := h1 ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
  intro K K' S
  have hK : K ⊆ N.rayTube (s.strip - 6) l₂ r := iUnion_mono fun j => image_mono fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  have hK' : K' ⊆ K := iUnion_mono fun j => image_mono fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  have h3 : R.still.IsGivenSection R.unit (fun _ : Unit => R.tube) R.σ K K₀ σ₁ (fun _ _ => 0) β
      N.axisFoot fun _ => AlignedField.axisProjection :=
    { h2 with
      isClosed := AlignedField.isClosed_rayTube (by linarith) hr.1.le (by linarith)
      subset_interior := hK.trans h2.subset_interior }
  have hS : IsClosed (N.rayTube (s.strip - 4) (s.right + 3 / 4 * s.room) 0) :=
    AlignedField.isClosed_rayTube (by linarith) le_rfl (by linarith)
  have hSK : N.rayTube (s.strip - 4) (s.right + 3 / 4 * s.room) 0 ⊆ interior K' :=
    AlignedField.rayTube_subset_interior (by linarith) le_rfl hr.1 (by linarith)
      (by linarith [hr.1]) (by linarith [hr.1])
  exact ⟨hK', hS, hSK, K₀, σ₁, β, h3, hK₀⟩

/-- **The normal section of a surface may be explicit near the rays of the handles**, in all thin
tubes about them. -/
theorem AlignedField.SolvableSurface.HasRoom.exists_hasSections [T2Space M] [CompactSpace M]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))) (hu0 : ∀ y, u y ≠ 0) (hδ₁ : δ₁ ≤ 1) :
    ∃ r₁ > 0, ∀ r ∈ Ioc 0 r₁,
      let K := N.rayTube (s.strip - 5) (s.right + 3 / 4 * s.room + 1 / 4) r
      let K' := N.rayTube (s.strip - 4 - r) (s.right + 3 / 4 * s.room + r) r
      K' ⊆ K ∧ Disjoint K R.still.carrier ∧ ∀ d₀ > 0, R.still.HasSections R.unit R.length
        (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k) (fun _ => m)
        (fun _ => F.short.rotation 0) R.ends (fun _ _ _ => 0) (fun _ => R.sheet) R.σ
        fun σ P B d foot R' => d ≤ d₀ ∧ ∀ X ∈ ({K, K'} : Set (Set M)),
          AgreesNear X (N.rayTube (s.strip - 4) (s.right + 3 / 4 * s.room) 0)
            (N.raySection (N.axisSpinor (direction he u)) (direction he u) R.unit) (fun _ _ => 0)
            (N.raySpinor (N.axisSpinor (direction he u)) (direction he u) R.unit) N.axisFoot
            (fun _ => axisProjection) σ P B d foot R' := by
  obtain ⟨r₁, hr₁, H⟩ := h.exists_isGivenSection hH hs hμ hB hn hA hfr hu hu0
  refine ⟨r₁, hr₁, fun r hr => ?_⟩
  obtain ⟨hK', hS, hSK, K₀, σ₁, β, h3, hK₀⟩ := H r hr
  intro K K'
  have hKK₀ := h3.subset_interior.trans interior_subset
  exact ⟨hK', h3.disjoint_carrier.mono_left hKK₀, fun d₀ hd₀ =>
    (R.hasSurface.hasSections_and hu hu0 (R.hasSurface.hasSections_of_isGivenSection hu hu0
      (R.isSlow.mono hδ₁) h3 hS (hSK.trans (interior_mono hK')) hd₀) hS isOpen_interior hSK).mono
      fun σ P B d foot R' ⟨⟨h5, h6⟩, h7⟩ => ⟨h5, fun X hX =>
        h6.congr hK' (hK₀.filter_mono (nhdsSet_mono hKK₀)) h7 hX⟩⟩

end HeegaardPlug

end SeibergWitten
