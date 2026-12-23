/-
Approximate solutions along two surfaces are close to each other near the rays of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangePair
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FilledLength
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleExchange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleStillSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayBoxes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayTube
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceRoom
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceStarts
import Canon.Lemmas.SeibergWitten.VortexEnd.CommonVortices

/-!
# Approximate solutions near the rays of the handles

All surfaces of an aligned field have the same vortices near the rays of the handles: the normal
sections are explicit there, and nothing moves. So approximate solutions along two surfaces are
close to each other there, at any two times and in any two handles of the same kind. We leave out
the places where the solutions are those on the planes.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.IsRaySection.isMultipleOn`: the vacuum
  near the rays.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.exists_eventually_norm_sub_le`:
  **approximate solutions are close to each other.**
-/

open Complex Filter Manifold Metric FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexLine
open SeibergWitten.VortexSurface
open scoped ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w d : ℝ}

private theorem FineScale.isCompact_roomBox (s : FineScale w d) : IsCompact s.roomBox := by
  refine isCompact_of_isClosed_isBounded ?_ (isBounded_ball.subset s.roomBox_subset)
  exact (isClosed_Icc.preimage (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) =>
    p 0)).inter (isClosed_Iic.preimage (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) =>
      p 1 ^ 2 + p 2 ^ 2))

/-- The coordinates of a point of a handle. -/
private theorem spacePoint_eq (p : EuclideanSpace ℝ (Fin 3)) :
    spacePoint (⟨p 0, p 1⟩, p 2) = p := by
  ext k
  fin_cases k <;> rfl

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ}

/-- Points that lie in the same sets in all handles. -/
private theorem AlignedField.mem_of_handle_mem (N : AlignedField F A H P ν ε δ μ B)
    {X : Set (EuclideanSpace ℝ (Fin 3))} (hX : X ⊆ ball 0 B) {i : Fin g ⊕ Fin g}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) (h : N.handle i p ∈ ⋃ j, N.handle j '' X) :
    p ∈ X := by
  obtain ⟨j, x, hx, hxp⟩ := mem_iUnion.1 h
  have h0 (j) : (N.handle j).source = ball 0 B := (N.isScaled j).source_eq
  obtain rfl : j = i := by
    by_contra hij
    exact disjoint_left.1 (N.disjoint hij) (.inl ((N.handle j).map_source (h0 j ▸ hX hx)))
      (.inl (hxp ▸ (N.handle i).map_source (h0 i ▸ hp)))
  exact (N.handle j).injOn (h0 j ▸ hX hx) (h0 j ▸ hp) hxp ▸ hx

namespace AlignedField.SolvableSurface

variable [MeasurableSpace M] [BorelSpace M] {N : AlignedField F A H P ν ε δ μ B}
  {s : FineScale w d} {j : Fin g ⊕ Fin g} {p : EuclideanSpace ℝ (Fin 3)}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}

variable {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁}

/-- The part of the set where nothing moves that is not in its core is in boxes about the zeros. -/
theorem HasRoom.interior_sdiff_core (hR : R.HasRoom s) (hμ : 0 < μ) :
    interior R.still.carrier \ R.still.core = ⋃ j, N.handle j ''
      {p | p 0 ∈ Ioo (-1 / 8) (s.start + s.room / 2 + 9 / 8) ∧
        p 1 ^ 2 + p 2 ^ 2 < (1 / 10) ^ 2} := by
  rw [hR.hasBoxes.interior_sdiff_core]
  refine iUnion_congr fun j => (hR.isRayChart j).image_rayBox ?_ hμ (by norm_num)
  cases j <;> simp [zeroSign]

variable (hR : R.HasRoom s) (hμ : 0 < μ) (hB : s.right + s.room ≤ B) (hp : p ∈ s.roomBox)
include hR hp

/-- Near the rays the vacuum is that of the field. -/
private theorem HasRoom.eventually_vacuum_eq : ∀ᶠ z in 𝓝 (N.handle j p),
    R.still.vacuum z = (√√(N.field z ⬝ᵥ N.field z) / ‖N.axisSection (direction he u) j z‖) •
      N.axisSection (direction he u) j z := by
  have h1 := hR.eventually_eq j (⟨p 0, p 1⟩, p 2) ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    (hp.2.trans (by norm_num))
  rw [spacePoint_eq] at h1
  exact h1.mono fun z hz => hz.2.2

include hμ hB in
/-- Off the flat coordinates nothing moves in the core only. -/
private theorem HasRoom.mem_core
    (h₁ : ¬(p 0 ∈ Icc (-1 / 4) (s.start + s.room + 3 / 2) ∧ p 1 ^ 2 + p 2 ^ 2 ≤ 1 / 64))
    (hy : N.handle j p ∈ R.still.carrier) : N.handle j p ∈ R.still.core := by
  have h1 := s.hasLongRay
  have h2 := s.nine_le_room
  obtain hy | hy := hR.hasBoxes.carrier_subset hy
  · exact interior_subset hy
  rw [iUnion_congr fun i => (hR.isRayChart i).image_closure_rayBox (by cases i <;> simp [zeroSign])
    hμ (by linarith [h1.one_le]) (by norm_num)] at hy
  have h3 := N.mem_of_handle_mem (fun x hx => ball_subset_ball hB (s.roomBox_subset
    ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2, h1.add_le, h1.lt]⟩, hx.2.trans (by norm_num)⟩))
    (ball_subset_ball hB (s.roomBox_subset hp)) hy
  exact (h₁ ⟨⟨by linarith [h3.1.1], by linarith [h3.1.2]⟩, h3.2.trans (by norm_num)⟩).elim

variable (hy : N.handle j p ∉ interior R.still.carrier)
include hy

/-- Near the rays the unit field is that of `N`, and the section of the surface is explicit. -/
private theorem HasRoom.eventually_unit_eq : ∀ᶠ z in 𝓝 (N.handle j p), ∀ t,
    R.unit t z = (√(N.field z ⬝ᵥ N.field z))⁻¹ • N.field z ∧
      R.length t z = √(N.field z ⬝ᵥ N.field z) ∧
        R.σ t z = (2 * μ) • N.axisSection (direction he u) j z := by
  have h1 := hR.eventually_eq j (⟨p 0, p 1⟩, p 2) ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    (hp.2.trans (by norm_num))
  rw [spacePoint_eq] at h1
  have h2 : N.handle j p ∉ R.ends := fun h => hy (R.hasSurface.subset_interior h)
  filter_upwards [h1, R.hasSurface.isClosed.isOpen_compl.mem_nhds h2] with z hz hz' t
  have h3 := (R.isFilled t).unit_eq hz'
  have h4 := (R.isFilled t).sqrt_field hz'
  rw [hz.1 t] at h3 h4
  exact ⟨h3.2.symm, h4.symm, hz.2.1 hz' t⟩

variable {l ε' S' r d' b' : ℝ} {σ P' B' : ℝ → M → ℍ[ℝ]} {foot : ℝ × M → ℝ × M}
  {D : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hσ : R.IsSection l ε' S' r σ P' B' d' foot D) (h : R.IsRaySection s ε' b' σ P' B')
  (hε : 0 < ε') (hH : s.handle.IsRaised H s.left s.right)

include hσ hμ hB hH in
/-- The section is explicit in the flat coordinates, too. -/
private theorem IsSection.eventually_eq_raySection
    (h₁ : p 0 ∈ Icc (-1 / 4) (s.start + s.room + 3 / 2) ∧ p 1 ^ 2 + p 2 ^ 2 ≤ 1 / 64) :
    ∀ᶠ z in 𝓝 (N.handle j p), ∀ t,
      σ t z = N.raySection (N.axisSpinor (direction he u)) (direction he u) R.unit t z ∧
        P' t z = 0 ∧
          B' t z = N.raySpinor (N.axisSpinor (direction he u)) (direction he u) R.unit t z := by
  have h0 := s.nine_le_room
  have h1 := s.hasLongRay
  have hj : zeroSign j = 1 ∨ zeroSign j = -1 := by cases j <;> simp [zeroSign]
  have hj2 : |(zeroSign j : ℝ)| = 1 := by rcases hj with h | h <;> simp [h]
  obtain ⟨q, hq, hqp⟩ : N.handle j p ∈
      (R.still.chart j).toFun '' closure (R.still.chart j).region := by
    rw [(hR.isRayChart j).region_eq, (hR.isRayChart j).image_closure_rayBox hj hμ
      (by linarith [h1.one_le]) (by norm_num)]
    exact ⟨p, ⟨h₁.1, h₁.2.trans (by norm_num)⟩, rfl⟩
  have h2 := hσ.isJoined.eventually_eq j q hq (hqp ▸ hy)
  have h3 := hσ.isJoined.eventually_spinor_eq j q hq (hqp ▸ hy)
  have hr : ‖(R.still.chart j).rate‖ = (2 * μ)⁻¹ := by
    rw [(hR.isRayChart j).rate_eq, norm_mul, norm_I, mul_one, Complex.norm_real, norm_neg,
      Real.norm_eq_abs, abs_div, hj2, abs_of_pos (by positivity), one_div]
  have hpB := ball_subset_ball hB (s.roomBox_subset hp)
  rw [hqp, ← (N.handle j).map_nhds_eq ((N.isScaled j).source_eq ▸ hpB), eventually_map] at h2 h3
  rw [← (N.handle j).map_nhds_eq ((N.isScaled j).source_eq ▸ hpB), eventually_map]
  have h4 : ∀ᶠ q : EuclideanSpace ℝ (Fin 3) in 𝓝 p, q 0 < s.left :=
    (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0).continuousAt.eventually
      (gt_mem_nhds (by linarith [h1.add_le, h₁.1.2]))
  filter_upwards [h2, h3, h4, isOpen_ball.mem_nhds hpB] with q h2 h3 h4 h5 t
  have h6 : H.rate (q 0) = 1 := by
    rw [hH.rate_eq _ fun h => h4.not_ge h.1, h1.rate_eq_of_le _ (by linarith [h1.lt])]
  refine ⟨(h2 t).2.trans ?_, (h3 t).1, (h3 t).2.trans ?_⟩
  · rw [N.raySection_handle j h5, hr, inv_inv, h6, div_one, hR.spinor_eq]
  · rw [N.raySpinor_handle j h5, hr, h6, hR.spinor_eq]
    congr 1
    field_simp

include hσ h hε hμ hB hH in
/-- Near its zeros the section is explicit. -/
private theorem IsRaySection.eventually_eq_of_eq_zero
    (h0 : N.axisSection (direction he u) j (N.handle j p) = 0) :
    ∀ᶠ z in 𝓝 (N.handle j p), ∀ t,
      σ t z = N.raySection (N.axisSpinor (direction he u)) (direction he u) R.unit t z ∧
        P' t z = 0 ∧
          B' t z = N.raySpinor (N.axisSpinor (direction he u)) (direction he u) R.unit t z := by
  by_cases h₁ : p 0 ∈ Icc (-1 / 4) (s.start + s.room + 3 / 2) ∧ p 1 ^ 2 + p 2 ^ 2 ≤ 1 / 64
  · exact hσ.eventually_eq_raySection hR hμ hB hp hy hH h₁
  by_cases h₂ : s.start + s.room + 3 / 2 ≤ p 0 ∧ p 1 ^ 2 + p 2 ^ 2 ≤ b' ^ 2
  · exact h.eventually_eq j hp h₂.1 h₂.2
  by_cases h1 : N.handle j p ∈ R.still.carrier
  · have h2 := (hR.eventually_vacuum_eq (j := j) hp).self_of_nhds
    rw [h0, smul_zero] at h2
    exact ((R.still.eventually_vacuum.self_of_nhdsSet _
      (hR.mem_core hμ hB hp h₁ h1)).2.2.1 h2).elim
  · have h2 := h.lt_norm j hp h₁ (fun h3 => not_le.1 fun h4 => h₂ ⟨h3, h4⟩) h1 0
    rw [((hR.eventually_unit_eq hp hy).self_of_nhds 0).2.2, h0, smul_zero, norm_zero] at h2
    exact (h2.not_ge hε.le).elim

omit hR hp hy

/-- The handles are far from the short orbit. -/
private theorem mem_simpleRegion (hA : Disjoint A (F.short.image F.short.radius)) {S r : ℝ}
    (hr : r ≤ R.radius) {y : M} (hy : y ∈ (N.handle j).target) (t : ℝ) :
    (t, y) ∈ simpleRegion (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k) (fun _ => m) S r
      (1 / 2) := by
  have h1 {r : ℝ} (hr : r ≤ R.radius) : y ∉ R.tube.image r := by
    rintro ⟨p, hp, hpy⟩
    exact disjoint_left.1 hA (N.handle_subset j hy)
      ⟨p, lt_of_lt_of_le hp (hr.trans R.radius_le), hpy⟩
  have h2 : 1 / 2 * R.radius ≤ R.radius := by linarith [R.radius_pos]
  exact fun _ => ⟨fun _ => h1 hr, fun _ _ => h1 h2, fun _ _ => h1 h2⟩

variable (hA : Disjoint A (F.short.image F.short.radius)) (hr : r ≤ R.radius)
include hR hμ hB hσ h hH hA hr

/-- **Near the rays the vacuum** along a surface is that of the field of `N`. -/
theorem IsRaySection.isMultipleOn (j : Fin g ⊕ Fin g) : R.still.IsMultipleOn R.length σ
    (N.handle j '' s.roomBox) (fun y => √(N.field y ⬝ᵥ N.field y))
      (N.axisSection (direction he u) j) := by
  have h1 := s.hasLongRay
  have h2 := s.nine_le_room
  obtain ⟨R₀, hR₀⟩ := (isCompact_Icc (a := -1) (b := s.right + s.room)).exists_bound_of_continuousOn
    H.isRayProfile.contDiff_rate.continuous.continuousOn
  obtain ⟨C, d₀, hd₀, h3⟩ := hσ.isPositiveMultiple
  have hrate {r : ℝ} (hr : r ∈ Icc (-1) (s.right + s.room)) : 0 < H.rate r ∧ H.rate r ≤ R₀ := by
    refine ⟨?_, (le_abs_self _).trans (hR₀ r hr)⟩
    have h4 := hH.rate_le r
    rw [h1.rate_eq_of_le _ hr.2] at h4
    linarith
  have hR0 : 0 < R₀ := by
    have h4 := hrate (r := 0) ⟨by norm_num, by linarith [s.right_pos]⟩
    linarith
  refine ⟨?_, min (2 * μ / R₀) (d₀ * (2 * μ)), by positivity, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ -
    exact hR.eventually_vacuum_eq hp
  rintro _ ⟨p, hp, rfl⟩ hy hyc
  have hpB := ball_subset_ball hB (s.roomBox_subset hp)
  have hps : p ∈ (N.handle j).source := (N.isScaled j).source_eq ▸ hpB
  have h4 := hR.eventually_unit_eq hp hy
  -- where the section is explicit
  have h5 (h5 : ∀ᶠ z in 𝓝 (N.handle j p), ∀ t,
      σ t z = N.raySection (N.axisSpinor (direction he u)) (direction he u) R.unit t z ∧
        P' t z = 0 ∧
          B' t z = N.raySpinor (N.axisSpinor (direction he u)) (direction he u) R.unit t z) :
      ∀ᶠ z in 𝓝 (N.handle j p), ∀ t, R.length t z = √(N.field z ⬝ᵥ N.field z) ∧
        ∃ r ≥ min (2 * μ / R₀) (d₀ * (2 * μ)),
          σ t z = r • N.axisSection (direction he u) j z := by
    have h6 : ∀ᶠ q : EuclideanSpace ℝ (Fin 3) in 𝓝 p, q 0 ∈ Ioo (-1) (s.right + s.room) :=
      (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0).continuousAt.eventually
        (isOpen_Ioo.mem_nhds ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
    rw [← (N.handle j).map_nhds_eq hps, eventually_map] at h4 h5 ⊢
    filter_upwards [h4, h5, h6, isOpen_ball.mem_nhds hpB] with q h4 h5 h6 h7 t
    obtain ⟨h8, h9⟩ := hrate (Ioo_subset_Icc_self h6)
    refine ⟨(h4 t).2.1, 2 * μ / H.rate (q 0), min_le_of_left_le (by gcongr), ?_⟩
    rw [(h5 t).1, N.raySection_handle j h7, (h4 t).1, axisSection]
  by_cases h₁ : p 0 ∈ Icc (-1 / 4) (s.start + s.room + 3 / 2) ∧ p 1 ^ 2 + p 2 ^ 2 ≤ 1 / 64
  · exact h5 (hσ.eventually_eq_raySection hR hμ hB hp hy hH h₁)
  by_cases h₂ : s.start + s.room + 3 / 2 ≤ p 0 ∧ p 1 ^ 2 + p 2 ^ 2 ≤ b' ^ 2
  · exact h5 (h.eventually_eq j hp h₂.1 h₂.2)
  have h6 : N.handle j p ∉ R.still.carrier := fun h => hyc (hR.mem_core hμ hB hp h₁ h)
  have h7 : Continuous (R.σ 0) := R.hasSurface.isSteady.contMDiff.continuous.comp
    (by fun_prop : Continuous fun y => ((0 : ℝ), y))
  have h8 := h.lt_norm j hp h₁ (fun h3 => not_le.1 fun h4 => h₂ ⟨h3, h4⟩) h6 0
  filter_upwards [h4, h7.norm.continuousAt.eventually (lt_mem_nhds h8),
    R.still.isClosed_carrier.isOpen_compl.mem_nhds h6,
    (N.handle j).open_target.mem_nhds ((N.handle j).map_source hps)] with z h4 h7 h8 h9 t
  obtain ⟨r, hr, -, -, -, h10⟩ := h3 (t, z) ⟨mem_simpleRegion hA hr h9 t,
    fun h => h8 (interior_subset h)⟩
  have h11 : R.σ t z = R.σ 0 z := (h4 t).2.2.trans (h4 0).2.2.symm
  refine ⟨(h4 t).2.1, r * (2 * μ), min_le_of_right_le (by gcongr), ?_⟩
  rw [h10 (by rw [h11]; exact h7.le), (h4 t).2.2, smul_smul]

omit hR hσ h hr

section Pairs

variable [T2Space M] [CompactSpace M] {e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u' : (y : M) → TangentSpace (𝓡 3) y} {G₁' G₂' : ExactField o} {k' m' n' : ℕ} {δ₁' η₁' : ℝ}
  {R' : N.SolvableSurface he' u' G₁' G₂' k' m' n' δ₁' η₁'}

/-- **Approximate solutions along two surfaces** are close to each other near the rays of two
handles with the same direction, at any two times, off the places of the solutions on the planes. -/
theorem exists_eventually_norm_sub_le {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) (hR : R.HasRoom s)
    (hR' : R'.HasRoom s) {l₁ l₂ ε₁ ε₂ S₁ S₂ r₁ r₂ b₁ b₂ d₁ d₂ K₁ K₂ τ₁ τ₂ C₁ C₂ ε₃ ε₄ : ℝ}
    {σ P₁ B₁ σ' P₂ B₂ : ℝ → M → ℍ[ℝ]} {foot foot' : ℝ × M → ℝ × M}
    {D D' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hσ : R.IsSection l₁ ε₁ S₁ r₁ σ P₁ B₁ d₁ foot D)
    (hσ' : R'.IsSection l₂ ε₂ S₂ r₂ σ' P₂ B₂ d₂ foot' D') (h : R.IsRaySection s ε₁ b₁ σ P₁ B₁)
    (h' : R'.IsRaySection s ε₂ b₂ σ' P₂ B₂) (hε : 0 < ε₁) (hε' : 0 < ε₂) (hr : r₁ ≤ R.radius)
    (hr' : r₂ ≤ R'.radius) {A φ A' φ' : ℝ → ℝ → M → ℍ[ℝ]}
    (hAφ : R.AreStarts f ε₃ l₁ ε₁ S₁ r₁ K₁ τ₁ C₁ σ P₁ B₁ A φ)
    (hAφ' : R'.AreStarts f ε₄ l₂ ε₂ S₂ r₂ K₂ τ₂ C₂ σ' P₂ B₂ A' φ') {i j : Fin g ⊕ Fin g}
    (hij : (zeroSign i : ℝ) = zeroSign j)
    (hJ : IsFrameIdentification e' e (N.exchange j i (s.right + s.room)))
    (hu : ∀ p ∈ ball 0 (s.right + s.room),
      direction he' u' (N.handle j p) = direction he u (N.handle i p)) :
    ∃ C : ℝ, ∀ᶠ ρ in atTop, ∀ t t', ∀ p ∈ s.roomBox,
      ¬(p 0 ∈ Ioo (-1 / 8) (s.start + s.room / 2 + 9 / 8) ∧ p 1 ^ 2 + p 2 ^ 2 < (1 / 10) ^ 2) →
        ‖A' ρ t' (N.handle j p) - A ρ t (N.handle i p)‖ ≤ C / ρ ∧
          ‖φ' ρ t' (N.handle j p) - φ ρ t (N.handle i p)‖ ≤ C / ρ := by
  let J := N.exchange j i (s.right + s.room)
  let E := interior R.still.carrier \ R.still.core
  have hE : IsOpen E := isOpen_interior.sdiff R.still.isCompact_core.isClosed
  let X := N.handle i '' s.roomBox \ E
  have h0 (j) : (N.handle j).source = ball 0 B := (N.isScaled j).source_eq
  have hbox {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ s.roomBox) :
      p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B := ball_subset_ball hB (s.roomBox_subset hp)
  have hJ0 {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 (s.right + s.room)) :
      N.handle j p ∈ J.source := N.mem_source_exchange.2 ⟨p, ball_subset_ball hB hp, hp, rfl⟩
  have hJe {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B) :
      J (N.handle j p) = N.handle i p := N.exchange_handle _ hp
  have hX : IsCompact X := (s.isCompact_roomBox.image_of_continuousOn
    ((N.handle i).continuousOn.mono fun p hp => h0 i ▸ hbox hp)).diff hE
  have hJs {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ s.roomBox) :
      J.symm (N.handle i p) = N.handle j p := by
    rw [← hJe (hbox hp), J.left_inv (hJ0 (s.roomBox_subset hp))]
  have hXJ : X ⊆ J.target := by
    rintro _ ⟨⟨p, hp, rfl⟩, -⟩
    rw [← hJe (hbox hp)]
    exact J.map_source (hJ0 (s.roomBox_subset hp))
  have hdir (y : M) (hy : y ∈ J.source) : direction he' u' y = direction he u (J y) := by
    obtain ⟨p, hp, hp', rfl⟩ := N.mem_source_exchange.1 hy
    rw [hJe hp]
    exact hu p hp'
  -- the data of `N` are the same
  have hspin : N.axisSpinor (direction he' u') j = N.axisSpinor (direction he u) i := by
    rw [axisSpinor, axisSpinor, hij, hu 0 (mem_ball_self (by linarith [s.right_pos, s.room_pos]))]
  have hfield {z : M} (hz : z ∈ J.source) : N.field z = N.field (J z) := by
    obtain ⟨p, hp, -, rfl⟩ := N.mem_source_exchange.1 hz
    rw [hJe hp, (N.isScaled i).field_apply p hp, (N.isScaled j).field_apply p hp, hij]
  have hsec {z : M} (hz : z ∈ J.source) :
      N.axisSection (direction he' u') j z = N.axisSection (direction he u) i (J z) := by
    rw [axisSection, axisSection, hspin, hfield hz, hdir z hz]
  have h1 := h.isMultipleOn hR hμ hB hσ hH hA hr i
  -- the vacuum of the second surface
  have h2 : R'.still.IsMultipleOn R'.length σ' (J.symm '' X)
      (fun z => √(N.field (J z) ⬝ᵥ N.field (J z)))
      fun z => N.axisSection (direction he u) i (J z) := by
    have h2 := h'.isMultipleOn hR' hμ hB hσ' hH hA hr' j
    have h3 {y : M} (hy : y ∈ J.symm '' X) : y ∈ N.handle j '' s.roomBox ∧
        ∀ᶠ z in 𝓝 y, z ∈ J.source := by
      obtain ⟨_, ⟨⟨p, hp, rfl⟩, -⟩, rfl⟩ := hy
      rw [hJs hp]
      exact ⟨⟨p, hp, rfl⟩, J.open_source.mem_nhds (hJ0 (s.roomBox_subset hp))⟩
    refine ⟨fun y hy hyc => ?_, h2.exists_smul_eq.imp fun c hc => ⟨hc.1, fun y hy hyC hyc => ?_⟩⟩
    · filter_upwards [h2.vacuum_eq y (h3 hy).1 hyc, (h3 hy).2] with z hz hz'
      rw [hz, hsec hz', hfield hz']
    · filter_upwards [hc.2 y (h3 hy).1 hyC hyc, (h3 hy).2] with z hz hz' t
      rw [← hsec hz', ← hfield hz']
      exact hz t
  have h3 : ContinuousOn (N.axisSection (direction he u) i) X := by
    rintro _ ⟨⟨p, hp, rfl⟩, hpE⟩
    have h3 : √(N.field (N.handle i p) ⬝ᵥ N.field (N.handle i p)) ≠ 0 := fun h3 => by
      by_cases hpc : N.handle i p ∈ R.still.core
      · have h4 := (h1.vacuum_eq _ ⟨p, hp, rfl⟩ hpc).self_of_nhds
        rw [h3, Real.sqrt_zero, zero_div, zero_smul] at h4
        exact (R.still.eventually_vacuum.self_of_nhdsSet _ hpc).2.2.1 h4
      · have h4 := (hR.eventually_unit_eq hp fun h => hpE ⟨h, hpc⟩).self_of_nhds 0
        exact ((R.isFilled 0).pos _).ne' (h4.2.1.trans h3)
    have h4 : Continuous N.field := N.contMDiff.continuous
    have h5 : Continuous (direction he u) := (contMDiff_direction he u
      hσ.isCurveSetting.contMDiff_field hσ.isCurveSetting.field_ne_zero).continuous
    have h6 : ContinuousAt (fun y => (√(N.field y ⬝ᵥ N.field y))⁻¹ • N.field y) (N.handle i p) :=
      ((h4.dotProduct h4).sqrt.continuousAt.inv₀ h3).smul h4.continuousAt
    have h7 : Continuous fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
        alphaPart z.1 z.2 (N.axisSpinor (direction he u) i) :=
      (continuous_const.sub (((continuous_imQ.comp continuous_fst).mul continuous_const).mul
        (continuous_imQ.comp continuous_snd))).const_smul (1 / 2 : ℝ)
    exact (h7.continuousAt.comp (h6.prodMk h5.continuousAt)).continuousWithinAt
  -- the vortices are the same
  have h4 : ∀ y ∈ J.symm '' X, N.axisSection (direction he u) i (J y) = 0 →
      J y ∉ interior R.still.carrier → y ∉ interior R'.still.carrier → ∀ᶠ z in 𝓝 y, ∀ t t',
        R'.unit t' z = R.unit t (J z) ∧ R'.length t' z = R.length t (J z) ∧
          σ' t' z = σ t (J z) ∧ P₂ t' z = P₁ t (J z) ∧ B₂ t' z = B₁ t (J z) := by
    rintro _ ⟨_, ⟨⟨p, hp, rfl⟩, -⟩, rfl⟩ h4 h5 h6
    rw [hJs hp] at h4 h5 h6 ⊢
    rw [hJe (hbox hp)] at h4 h5
    have h7 : N.axisSection (direction he' u') j (N.handle j p) = 0 := by
      rw [hsec (hJ0 (s.roomBox_subset hp)), hJe (hbox hp), h4]
    have h8 := h.eventually_eq_of_eq_zero hR hμ hB hp h5 hσ hε hH h4
    have h9 := h'.eventually_eq_of_eq_zero hR' hμ hB hp h6 hσ' hε' hH h7
    have h10 := hR.eventually_unit_eq hp h5
    have h11 := hR'.eventually_unit_eq hp h6
    rw [← (N.handle i).map_nhds_eq (h0 i ▸ hbox hp), eventually_map] at h8 h10
    rw [← (N.handle j).map_nhds_eq (h0 j ▸ hbox hp), eventually_map] at h9 h11 ⊢
    filter_upwards [h8, h9, h10, h11, isOpen_ball.mem_nhds (s.roomBox_subset hp)]
      with q h8 h9 h10 h11 hq t t'
    have hqB := ball_subset_ball hB hq
    rw [hJe hqB, (h8 t).1, (h8 t).2.1, (h8 t).2.2, (h9 t').1, (h9 t').2.1, (h9 t').2.2,
      N.raySection_handle j hqB, N.raySection_handle i hqB, N.raySpinor_handle j hqB,
      N.raySpinor_handle i hqB, (h10 t).1, (h10 t).2.1, (h11 t').1, (h11 t').2.1, hspin, hu q hq,
      hfield (hJ0 hq), hJe hqB]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨C, hC⟩ := StillSet.IsMultipleOn.exists_eventually_norm_sub_le hJ hdir
    hσ.isCurveSetting.contMDiff_field hσ.isCurveSetting.field_ne_zero
    hσ'.isCurveSetting.contMDiff_field hσ'.isCurveSetting.field_ne_zero (by norm_num) hf
    R.hasSurface R'.hasSurface hσ.isCurveSetting.isNormalSection hσ'.isCurveSetting.isNormalSection
    (hAφ.mono fun ρ h => h.2.1) (hAφ'.mono fun ρ h => h.2.1) hX hXJ h3
    ⟨fun y hy => h1.vacuum_eq y hy.1,
      h1.exists_smul_eq.imp fun c hc => ⟨hc.1, fun y hy => hc.2 y hy.1⟩⟩ h2 h4
    (by
      rintro t _ ⟨⟨p, hp, rfl⟩, -⟩
      exact mem_simpleRegion hA hr ((N.handle i).map_source (h0 i ▸ hbox hp)) t)
    (by
      rintro t _ ⟨_, ⟨⟨p, hp, rfl⟩, -⟩, rfl⟩
      rw [hJs hp]
      exact mem_simpleRegion hA hr' ((N.handle j).map_source (h0 j ▸ hbox hp)) t)
  have h5 (i : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ s.roomBox)
      (h : N.handle i p ∈ ⋃ j, N.handle j '' {p | p 0 ∈ Ioo (-1 / 8)
        (s.start + s.room / 2 + 9 / 8) ∧ p 1 ^ 2 + p 2 ^ 2 < (1 / 10) ^ 2}) :=
    N.mem_of_handle_mem (fun x hx => hbox ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2,
      s.hasLongRay.add_le, s.hasLongRay.lt, s.nine_le_room]⟩, hx.2.le.trans (by norm_num)⟩)
      (hbox hp) h
  refine ⟨C, hC.mono fun ρ hρ t t' p hp hp1 => ?_⟩
  have hp2 : N.handle i p ∉ E := fun h => hp1 (h5 i hp ((hR.interior_sdiff_core hμ).subset h))
  have h6 := hρ t t' (N.handle j p) ⟨N.handle i p, ⟨⟨p, hp, rfl⟩, hp2⟩, hJs hp⟩
  rw [hJe (hbox hp)] at h6
  exact h6 hp2 fun h => hp1 (h5 j hp ((hR'.interior_sdiff_core hμ).subset h))

end Pairs

end AlignedField.SolvableSurface

end SeibergWitten.HeegaardPlug
