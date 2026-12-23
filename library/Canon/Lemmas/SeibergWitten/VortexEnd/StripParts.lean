/-
Surfaces with a wide strip, far from the set where nothing moves.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceStart
import Canon.Lemmas.SeibergWitten.VortexSurface.EdgeSheets
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionCutoff
import Canon.Lemmas.SeibergWitten.VortexSurface.WideCurve

/-!
# Wide strips of surfaces

A surface ends in a set where nothing moves. We consider pages and sheets of it that are far from
this set and from the multiple orbits.

## Main definitions

* `SeibergWitten.VortexEnd.StillSet.goodPart`: the part far from the set.
* `SeibergWitten.VortexEnd.StillSet.HasStripParts`: pages and sheets in this part.

## Main results

* `SeibergWitten.VortexEnd.StillSet.HasStripParts.mem_of_ne_zero`: functions between the edges are
  fields on this part.
* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_isWide`: pages and sheets are a wide curve.
-/

open Filter FloerAnalysis Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set Topology
open scoped BoundedContinuousFunction ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {g : ℕ}

/-- The part of the product where the explicit pairs are known to be good: far from the multiple
orbits and from the still set `N`, where the functions `χ j` vanish. -/
def StillSet.goodPart (N : StillSet he u J) (χ : J → Y → ℝ) (T : ι → LinearTube e) (k m m' : ι → ℕ)
    (S r : ℝ) : Set (ℝ × Y) :=
  {p | p ∈ simpleRegion T k m m' S (2 * r) (2 / 3) ∧ p.2 ∉ N.carrier ∧ ∀ j, χ j p.2 = 0}

/-- The sheets `X`, and the pages that lie over the strip by `π₀`, are far from the multiple orbits
and off the neighbourhood `W` of the still set, and they do not meet `O`. Between the numbers `q`
they are in the good part. Nothing is said over `Z`. -/
structure StillSet.HasStripParts (N : StillSet he u J) (χ : J → Y → ℝ) (T : ι → LinearTube e)
    (k m m' : ι → ℕ) (O W : Set Y) (S r' : ℝ) (σ : ℝ → Y → ℍ[ℝ]) (r ℓ : ℝ) (Z : Set ℂ)
    (q q' : Fin g → Bool → ℝ) (π₀ : ℝ × Y → ℂ) (X : EdgeSheets Y g) : Prop where
  isOpen : IsOpen W
  carrier_subset : N.carrier ⊆ W
  mem_simpleRegion (t : ℝ) (y : Y) (h0 : σ t y = 0)
    (h : (π₀ (t, y)).re ∈ Ioo 0 1 ∧ π₀ (t, y) ∉ Z ∨
      ∃ i s, ∃ z ∈ sheetPart r ℓ q' i s, X.point i s z = (t, y)) :
    (t, y) ∈ simpleRegion T k m m' S (2 * r') (2 / 3) ∧ y ∉ W ∧ y ∉ O
  eq_zero (t : ℝ) (y : Y) (h0 : σ t y = 0)
    (h : (π₀ (t, y)).re ∈ Ioo 0 1 ∧ π₀ (t, y) ∉ Z ∨ ∃ i s, ∃ z ∈ sheetPart r ℓ q' i s,
      z.re ∈ Ioo (q i false) (q i true) ∧ X.point i s z = (t, y)) (j : J) : χ j y = 0

variable {N : StillSet he u J} {χ : J → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {O W : Set Y}
  {S r' r ℓ : ℝ} {σ : ℝ → Y → ℍ[ℝ]} {Z : Set ℂ} {q q' : Fin g → Bool → ℝ} {π₀ π : ℝ × Y → ℂ}
  {L₀ L₀' L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]} {X : EdgeSheets Y g}

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The places of the strip. -/
private theorem _root_.SeibergWitten.VortexSurface.EdgeSheets.IsJoined.mem_of_stripPart
    (hj : X.IsJoined r ℓ q' π₀ L₀ L₀' π L L') (hℓ : 0 < ℓ) {t : ℝ} {y : Y} {i : Fin g}
    (hi : π (t, y) ∈ stripPart r Z q' i) :
    (π₀ (t, y)).re ∈ Ioo 0 1 ∧ π₀ (t, y) ∉ Z ∨
      ∃ i s, ∃ z ∈ sheetPart r ℓ q' i s, X.point i s z = (t, y) := by
  obtain h1 | ⟨j, s, z, hz, -, h1⟩ | ⟨h1, h2, -⟩ := hj.cases (t, y)
  · exact .inl ⟨h1, (hj.page _ h1).1 ▸ hi.1⟩
  · exact .inr ⟨j, s, z, hz, h1⟩
  · exfalso
    rcases not_and_or.1 h1 with h3 | h3
    · exact h2 i false ⟨hi.2.1, by linarith⟩
    · exact h2 i true ⟨by linarith, hi.2.2⟩

/-- Functions on the strip that vanish on `Z` and behind the numbers `q` are fields on the good
part. -/
theorem StillSet.HasStripParts.mem_of_ne_zero
    (h : N.HasStripParts χ T k m m' O W S r' σ r ℓ Z q q' π₀ X)
    (hj : X.IsJoined r ℓ q' π₀ L₀ L₀' π L L') {t : ℝ} {y : Y} (h0 : σ t y = 0)
    {b : EuclideanSpace ℂ (Fin g)}
    (hb : ∀ i, π (t, y) ∈ Z ∨ (π (t, y)).re ∉ Ioo (q i false) (q i true) → b i = 0)
    (hL : L (t, y) b ≠ 0) : (t, y) ∈ N.goodPart χ T k m m' S r' := by
  have h1 := h.mem_simpleRegion t y h0
  obtain h2 | ⟨i, s, z, hz, -, h2⟩ | ⟨-, -, h2, -⟩ := hj.cases (t, y)
  · have h3 : π₀ (t, y) ∉ Z := fun h3 => hL (by
      rw [show b = 0 from PiLp.ext fun i => hb i (.inl ((hj.page _ h2).1 ▸ h3)), map_zero])
    obtain ⟨h4, h5, -⟩ := h1 (.inl ⟨h2, h3⟩)
    exact ⟨h4, fun h6 => h5 (h.carrier_subset h6), h.eq_zero t y h0 (.inl ⟨h2, h3⟩)⟩
  · obtain ⟨h4, h5, -⟩ := h1 (.inr ⟨i, s, z, hz, h2⟩)
    refine ⟨h4, fun h6 => h5 (h.carrier_subset h6), h.eq_zero t y h0 (.inr ⟨i, s, z, hz, ?_, h2⟩)⟩
    obtain ⟨h6, h7⟩ := hj.sheet i s z hz
    rw [h2] at h6 h7
    by_contra h8
    exact hL (by rw [(h7 b).1, hb i (.inr (h6 ▸ h8)), map_zero])
  · exact absurd (by rw [h2]; rfl) hL

/-- The strip does not meet `O`. -/
theorem StillSet.HasStripParts.notMem (h : N.HasStripParts χ T k m m' O W S r' σ r ℓ Z q q' π₀ X)
    (hj : X.IsJoined r ℓ q' π₀ L₀ L₀' π L L') (hℓ : 0 < ℓ) {t : ℝ} {y : Y} (h0 : σ t y = 0)
    {i : Fin g} (hi : π (t, y) ∈ stripPart r Z q' i) : y ∉ O :=
  (h.mem_simpleRegion t y h0 (hj.mem_of_stripPart hℓ hi)).2.2

variable [MeasurableSpace Y] [BorelSpace Y]

/-- **Pages and sheets of a surface are a wide curve.** -/
theorem StillSet.HasSurface.exists_isWide [T2Space Y] [CompactSpace Y] [Finite ι]
    {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {ν : ι → ℝ} {V : Set Y} {Z' : Set (ℝ × Y)}
    {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}
    (h : N.HasSurface v μ T k m m' ν V Z' a a' σ₀) {l a₀ d : ℝ} {P B : ℝ → Y → ℍ[ℝ]}
    {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {Ω : Set (ℝ × Y)}
    (hΩ : Ω = simpleRegion T k m m' (S + l) r' (1 / 2) \ {p | p.2 ∈ interior N.carrier})
    (hl : 0 < l) (hr : 0 < r') (hrT : ∀ i, 2 * r' < (T i).radius)
    (hS : IsCurveSetting he u v Ω σ P B d foot R) (hσ : IsTransverseSection he u v σ)
    (h0 : IsPositiveMultiple Ω a₀ σ₀ σ) {K κ A α β h₀ : ℝ} {p : Fin g → Bool → ℝ}
    {S₁ : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    {w c : Fin g → ℝ × ℝ →ᵇ ℝ} (hK : 0 ≤ K) (hr₀ : 0 < r) (hℓ : ℓ ∈ Ioc 0 (1 / 8)) (hZ : IsClosed Z)
    (hX : X.IsAtlas he u v Ω σ P B d foot K r (4 * ℓ) Z p q' π₀ L₀ L₀' S₁ w c)
    (hp : N.HasStripParts χ T k m m' O W S r' σ r (4 * ℓ) Z q q' π₀ X)
    (hw : ∃ (D : Fin g → Set ℝ) (w' c' : Fin g → ℝ × ℝ →ᵇ ℝ), ∀ j,
      IsSlowWall K κ r α β (D j) (w j) (w' j) (c j) (c' j) ∧
        IsHighWall r α β (D j) (w j) (q j) (q' j))
    (hb : HasBarriers r α β h₀ w c p q q') (hA : ‖S₁‖ ≤ A) :
    ∃ (w' : ℝ → Y → ℝ) (π : ℝ × Y → ℂ) (L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ])
      (A' C' : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)),
      (∀ t y, (t, y) ∈ simpleRegion T k m m' S (2 * r') (2 / 3) → y ∉ W → 5 ≤ w' t y) ∧
      X.IsJoined r (4 * ℓ) q' π₀ L₀ L₀' π L L' ∧
      WideCurve.IsWide he u K κ A r ℓ α β h₀ p q q'
        { v, Ω, σ, P, B, d, foot, R, μ, Z, π, L, L', c, w := w', S := S₁, m := w, A := A',
          C := C' } := by
  have hq (i : Fin g) : q' i false ≤ 0 ∧ 1 ≤ q' i true := by
    obtain ⟨-, h1, h2, h3⟩ := hb.left i
    obtain ⟨h4, h5, h6, -⟩ := hb.right i
    exact ⟨by linarith, by linarith⟩
  obtain ⟨π, L, L', hj⟩ := hX.exists_isJoined
  obtain ⟨A', C', hL⟩ := hX.exists_isWideLift hS hj hK ⟨by linarith [hℓ.1], by linarith [hℓ.2]⟩ hr₀
    hq hZ
  rw [mul_div_cancel_left₀ ℓ (by norm_num : (4 : ℝ) ≠ 0)] at hL
  -- the weight
  obtain ⟨χ', h1, h2, h3, h4⟩ := exists_simpleRegion_cutoff he k m m' (T := T)
    (by linarith : S < S + l) (by linarith : r' < 2 * r') hrT (by norm_num : (1 / 2 : ℝ) < 2 / 3)
    (by norm_num)
  obtain ⟨ξ, hξ, hξ1, hξ2⟩ : ∃ ξ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ ∧
      (∀ y ∈ N.carrier, ξ y = 0) ∧ ∀ y ∉ W, ξ y = 5 := by
    obtain ⟨f, h5, h6, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤)
      N.isClosed_carrier hp.isOpen.isClosed_compl
      (disjoint_compl_right_iff_subset.2 hp.carrier_subset)
    exact ⟨fun y => 5 * f y, contMDiff_const.mul f.contMDiff, fun y hy => by simp [h5 hy],
      fun y hy => by simp [h6 hy]⟩
  have h5 (t : ℝ) (y : Y) (h6 : (t, y) ∈ simpleRegion T k m m' S (2 * r') (2 / 3)) (h7 : y ∉ W) :
      5 ≤ χ' t y * ξ y := by simp [h3 (t, y) h6, hξ2 y h7]
  refine ⟨fun t y => χ' t y * ξ y, π, L, L', A', C', h5, hj,
  { isCurveSetting := hS
    isTransverseSection := hσ
    isWideLift := hL
    exists_isSlowWall := hw
    hasBarriers := hb
    norm_le := hA
    strength := h.isSteady_length.toHasBoundedDerivs
    exists_le_strength := h.exists_pos
    exists_strength_sub_le := ?_
    weight := (h1.prodMk he (hasBoundedDerivs_const he hξ)).comp he contDiff_mul
    mem_of_weight_pos := fun t y h5 => ?_
    le_weight := fun t y h7 j h6 => ?_ }⟩
  · obtain ⟨M, hM⟩ := h.exists_abs_sub_le
    obtain ⟨C, b, hb0, h5⟩ := h0
    refine ⟨|M| * (2 / b) ^ 2, fun p hp => ?_⟩
    obtain ⟨f, hf, -, h6, -⟩ := h5 p hp
    have h7 : p.2 ∉ V := fun h7 => (hΩ ▸ hp).2 (h.subset_interior h7)
    have h8 := norm_le_norm_add_norm_sub' (f • σ₀ p.1 p.2) (σ p.1 p.2)
    rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg (hb0.le.trans hf)] at h8
    have h9 : ‖σ₀ p.1 p.2‖ ≤ 2 / b * ‖σ p.1 p.2‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hb0]
      nlinarith [norm_nonneg (σ₀ p.1 p.2)]
    calc |μ p.1 p.2 - 1| ≤ M * ‖σ₀ p.1 p.2‖ ^ 2 := hM _ _ h7
      _ ≤ |M| * (2 / b * ‖σ p.1 p.2‖) ^ 2 := by gcongr; exact le_abs_self M
      _ = _ := by rw [mul_pow, mul_assoc]
  · have h6 : 0 < χ' t y := (h2 t y).1.lt_of_ne fun h6 => by simp [← h6] at h5
    rw [hΩ]
    exact ⟨h4 (t, y) h6, fun h7 => by simp [hξ1 y (interior_subset h7)] at h5⟩
  · obtain ⟨h8, h9, -⟩ := hp.mem_simpleRegion t y h7 (hj.mem_of_stripPart (by linarith [hℓ.1]) h6)
    exact h5 t y h8 h9

end SeibergWitten.VortexEnd
