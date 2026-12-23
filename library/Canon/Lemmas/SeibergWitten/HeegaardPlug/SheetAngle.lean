/-
The complex structure on pairs of functions on the wide strips of two holomorphic discs.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripTurn
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnAngle
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideSheets
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideWalls

/-!
# The complex structure on pairs of functions on wide strips

On the rays of the handles the surfaces of all holomorphic discs are the same. There a complex
structure on pairs of functions exchanges the functions of two discs. Elsewhere it multiplies them
by `i` and `-i`.

## Main definitions

* `SeibergWitten.HeegaardPlug.sheetAngle`: the angles of the complex structure.

## Main results

* `SeibergWitten.HeegaardPlug.DiscSetting.EdgeSheet.radius_eq`: the distance from the zeros.
* `SeibergWitten.HeegaardPlug.sheetAngle_eq`: the angles as functions of the distance.
* `SeibergWitten.HeegaardPlug.norm_wideOperator_sheetAngle_sub_le`: **the linearised equations of
  two discs** commute with the complex structure up to terms of order zero.
-/

open Complex FloerAnalysis FloerAnalysis.TR HeegaardFloer Manifold MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ} {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t}
  {K₁ h r₀ : ℝ}

omit [T2Space M] [CompactSpace M] in
/-- On the ray the distance from the zero grows with the place behind the edge, if in the tube of
the handle it grows like the time on the ray. -/
theorem DiscSetting.EdgeSheet.radius_eq {R : RaySheet w d} {j : Fin g ⊕ Fin g}
    (Z : D.EdgeSheet R K₁ h r₀ j) (hc : Continuous R.radius) (h0 : R.radius 0 = H.radius 0)
    (hR : ∀ τ τ' : ℝ, R.radius τ ≤ H.tubeLength - 1 / 2 → τ' ≤ τ →
      R.radius τ - R.radius τ' = τ - τ')
    (hH : H.HasLongRay l a₀ a₁ b₁) (hε : ε ∈ Ioc 0 (1 / 4)) {x : ℝ}
    (hx : b₁ + (1 - 2 * ε) / D.μ * (x - Z.front) ≤ H.tubeLength - 1 / 2) :
    x < -D.field.delay j / (1 - 2 * ε) ∧
      R.radius ((D.field.delay j + (1 - 2 * ε) * x) / D.μ) =
        b₁ + (1 - 2 * ε) / D.μ * (x - Z.front) := by
  have hμ := D.pos
  have hc₁ : 0 < 1 - 2 * ε := by linarith [hε.2]
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ → ℝ, ∀ x, (D.field.delay j + (1 - 2 * ε) * x) / D.μ = τ x :=
    ⟨_, fun _ => rfl⟩
  have h1 : (1 - 2 * ε) / D.μ * (x - Z.front) = τ x - τ Z.front := by
    rw [← hτ, ← hτ]
    ring
  have h2 : R.radius (τ Z.front) = b₁ := hτ _ ▸ Z.radius_front
  have h3 : H.tubeLength - 1 / 2 < R.radius 0 := by
    linarith [H.tubeLength_le_core, H.le_radius 0 le_rfl]
  have h4 : b₁ ≤ H.tubeLength - 1 / 2 := by linarith [hH.add_le_tubeLength, hH.nine_le]
  rw [h1] at hx ⊢
  rw [hτ]
  have h5 : R.radius (τ x) = b₁ + (τ x - τ Z.front) := by
    rcases le_total (τ x) (τ Z.front) with h5 | h5
    · have h6 := hR _ _ (h2.trans_le h4) h5
      linarith
    · obtain ⟨y, hy, h6⟩ := intermediate_value_Icc (R.strictMono_radius.le_iff_le.1
        (h2.trans_le (h4.trans h3.le))) hc.continuousOn
          (show b₁ + (τ x - τ Z.front) ∈ Icc (R.radius (τ Z.front)) (R.radius 0) from
            ⟨by linarith, by linarith⟩)
      have h7 := hR _ _ (h6.trans_le hx) hy.1
      rw [← h6, show τ x = y by linarith]
  refine ⟨?_, h5⟩
  have h6 : τ x < 0 := R.strictMono_radius.lt_iff_lt.1 (by linarith)
  rw [lt_div_iff₀ hc₁]
  have h7 := neg_of_div_neg_left (hτ x ▸ h6) hμ.le
  linarith

variable {R : Fin g ⊕ Fin g → RaySheet w d} (Z : ∀ j, D.EdgeSheet (R j) K₁ h r₀ j)

/-- The angles of the complex structure on pairs of functions on the wide strip of a disc. -/
def sheetAngle (l : ℝ) : Fin g → ℂ → ℝ :=
  stripAngle b₁ l b₁ ((1 - 2 * ε) / D.μ) fun j => (Z j).front

variable (hc : ∀ j, Continuous (R j).radius) (h0 : ∀ j, (R j).radius 0 = H.radius 0)
  (hR : ∀ (j : Fin g ⊕ Fin g) (τ τ' : ℝ), (R j).radius τ ≤ H.tubeLength - 1 / 2 → τ' ≤ τ →
    (R j).radius τ - (R j).radius τ' = τ - τ')
  (hH : H.HasLongRay l a₀ a₁ b₁) (hε : ε ∈ Ioc 0 (1 / 4))
include hc h0 hR hH hε

omit [T2Space M] [CompactSpace M] in
/-- The place where the structure is no longer turning. -/
private theorem exists_radius_eq (j : Fin g ⊕ Fin g) : ∃ x,
    (1 - 2 * ε) / D.μ * (x - (Z j).front) = l ∧ x < -D.field.delay j / (1 - 2 * ε) ∧
      (R j).radius ((D.field.delay j + (1 - 2 * ε) * x) / D.μ) = b₁ + l := by
  have hμ := D.pos
  have hc₁ : 0 < 1 - 2 * ε := by linarith [hε.2]
  have h1 : (1 - 2 * ε) / D.μ * ((Z j).front + D.μ / (1 - 2 * ε) * l - (Z j).front) = l := by
    field_simp
    ring
  obtain ⟨h2, h3⟩ := (Z j).radius_eq (hc j) (h0 j) (hR j) hH hε
    (x := (Z j).front + D.μ / (1 - 2 * ε) * l) (by linarith [hH.add_le_tubeLength])
  exact ⟨_, h1, h2, h3.trans (by rw [h1])⟩

variable (hd : 0 ≤ d)
include hd

omit [T2Space M] [CompactSpace M] in
private theorem add_le_sub_front (j : Fin g ⊕ Fin g) :
    b₁ + l ≤ b₁ - (1 - 2 * ε) / D.μ * (Z j).front := by
  have hμ := D.pos
  have hc₁ : 0 < 1 - 2 * ε := by linarith [hε.2]
  obtain ⟨x, h1, h2, -⟩ := exists_radius_eq Z hc h0 hR hH hε j
  have h3 := h2.trans (div_neg_of_neg_of_pos (neg_lt_zero.2 (D.field.delay_pos hμ hd j)) hc₁)
  have h4 := mul_neg_of_pos_of_neg (div_pos hc₁ hμ) h3
  rw [mul_sub] at h1
  linarith

omit [T2Space M] [CompactSpace M] in
/-- On the sheets these angles are functions of the distance from the zeros. -/
theorem sheetAngle_eq {ψ : M → ℝ}
    (hψ : ∀ j, ∀ p ∈ ball 0 D.size, ψ (D.field.handle j p) = turnAngle b₁ l ‖p‖)
    (hψ' : ∀ y, (∀ j, y ∉ D.field.handle j '' closedBall 0 (b₁ + l)) → ψ y = π / 2)
    (hr₀ : r₀ ∈ Icc 8 b₁) (hℓ : ℓ ≤ 1) {j : Fin g ⊕ Fin g} {z : ℂ}
    (hmem : -D.field.delay j / (1 - 2 * ε) < (edgeCoord (zeroSign j) z).re →
      ((Z j).map z).2 ∉ D.field.handle j '' closedBall 0 (H.radius 0))
    (hz : (edgeCoord (zeroSign j) z).re ∈ Ioo ((Z j).back - 8 * D.μ) (ℓ / 4)) :
    sheetAngle Z l (j.elim id id) z = ψ ((Z j).map z).2 := by
  have hμ := D.pos
  have hl : 0 < l := by linarith [hH.nine_le]
  have hc₁ : 0 < 1 - 2 * ε := by linarith [hε.2]
  have h1 := add_le_sub_front Z hc h0 hR hH hε hd
  have hmm := (Z j).mem_domain z hz
  rw [sheetAngle, stripAngle_eq hl (by positivity) h1 (by linarith [hz.2])]
  obtain ⟨x, hx⟩ : ∃ x, x = (edgeCoord (zeroSign j) z).re := ⟨_, rfl⟩
  rw [← hx] at hz hmem ⊢
  have hsize : H.radius 0 < D.size := by
    linarith [D.radius_le, H.strictMono_radius.monotone (by linarith : 0 ≤ d + 1)]
  have hrad := H.tubeLength_le_core.trans (H.le_radius 0 le_rfl)
  have hb := hH.add_le_tubeLength
  have key := (Z j).radius_eq (hc j) (h0 j) (hR j) hH hε (x := x)
  have hmono {x y : ℝ} (h : x ≤ y) : (D.field.delay j + (1 - 2 * ε) * x) / D.μ ≤
      (D.field.delay j + (1 - 2 * ε) * y) / D.μ := by
    gcongr
  rcases le_or_gt x (-D.field.delay j / (1 - 2 * ε)) with hx' | hx'
  · -- on the ray
    rw [((Z j).ray_eq z ⟨hx ▸ hz.1, hx ▸ hx'⟩).1, ← hx]
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = (D.field.delay j + (1 - 2 * ε) * x) / D.μ := ⟨_, rfl⟩
    have h2 : (R j).radius τ ∈ Icc 0 (H.radius 0) := by
      constructor
      · have h2 : (R j).radius ((D.field.delay j + (1 - 2 * ε) * (Z j).back) / D.μ) = r₀ :=
          (Z j).radius_back
        have h3 := hR j _ (_ - 8)
          (h2.trans_le (by linarith [hr₀.2])) (sub_le_self _ (by norm_num))
        have h4 : (D.field.delay j + (1 - 2 * ε) * (Z j).back) / D.μ - 8 ≤ τ := by
          rw [hτ, sub_le_iff_le_add, div_add' _ _ _ hμ.ne', div_le_div_iff_of_pos_right hμ]
          nlinarith [hz.1, hε.1]
        linarith [(R j).strictMono_radius.monotone h4, hr₀.1]
      · rw [← h0 j, hτ]
        refine (R j).strictMono_radius.monotone (div_nonpos_of_nonpos_of_nonneg ?_ hμ.le)
        have h2 := (le_div_iff₀ hc₁).1 hx'
        linarith
    have h3 : ‖spacePoint ((R j).radius τ, 0)‖ = (R j).radius τ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) h2.1, norm_spacePoint_sq]
      simp
    have h4 := hψ j (spacePoint ((R j).radius τ, 0))
      (mem_ball_zero_iff.2 (h3.trans_lt (h2.2.trans_lt hsize)))
    rw [h3] at h4
    refine Eq.trans ?_ (hτ ▸ h4.symm)
    rcases le_or_gt (b₁ + (1 - 2 * ε) / D.μ * (x - (Z j).front)) (H.tubeLength - 1 / 2) with h5 | h5
    · rw [(key h5).2]
    · obtain ⟨y, h6, -, h7⟩ := exists_radius_eq Z hc h0 hR hH hε j
      have h8 : y ≤ x := by
        have h8 : (1 - 2 * ε) / D.μ * (y - (Z j).front) <
            (1 - 2 * ε) / D.μ * (x - (Z j).front) := by linarith
        linarith [lt_of_mul_lt_mul_left h8 (by positivity)]
      rw [turnAngle_eq hl (by linarith), turnAngle_eq hl]
      exact h7.symm.trans_le ((R j).strictMono_radius.monotone (hmono h8))
  · -- on the lines
    rw [turnAngle_eq hl, hψ']
    · rintro i ⟨p, hp, hp'⟩
      have h2 : p ∈ closedBall 0 (H.radius 0) := closedBall_subset_closedBall (by linarith) hp
      by_cases hij : i = j
      · subst hij
        exact hmem hx' ⟨p, h2, hp'⟩
      · refine disjoint_left.1 (D.field.disjoint hij) (.inl ?_) hmm.2.2.2.2
        rw [← hp']
        refine (D.field.handle i).map_source ?_
        rw [(D.field.isScaled i).source_eq]
        exact closedBall_subset_ball hsize h2
    · have h2 := fun h => hx'.not_gt (key h).1
      linarith [not_le.1 h2]

section Pairs

variable {K' κ' ℓ' a₀' a₁' t' K₁' h' : ℝ} {q' : ℂ → SymmetricProductSpace S g}
  {X' : Fin g ⊕ Fin g → ℂ → ℂ} {D' : DiscSetting F H P ν ε δ K' κ' ℓ' a₀' a₁' b₁ q' X' t'}
  (Z' : ∀ j, D'.EdgeSheet (R j) K₁' h' r₀ j) (hμ : D'.μ = D.μ) (hD : D'.handle = D.handle)
  (hdel : ∀ j, D'.field.delay j = D.field.delay j)

omit [T2Space M] [CompactSpace M] hc h0 hR hH hd in
include hμ hdel in
private theorem front_eq (j : Fin g ⊕ Fin g) :
    (Z' j).front = (Z j).front ∧ (Z' j).back = (Z j).back := by
  have hμ0 := D.pos
  have hc₁ : 0 < 1 - 2 * ε := by linarith [hε.2]
  have key {x y : ℝ} (h : (R j).radius ((D'.field.delay j + (1 - 2 * ε) * x) / D'.μ) =
      (R j).radius ((D.field.delay j + (1 - 2 * ε) * y) / D.μ)) : x = y := by
    have h1 := (R j).strictMono_radius.injective h
    rw [hdel, hμ, div_left_inj' hμ0.ne', add_right_inj] at h1
    exact mul_left_cancel₀ hc₁.ne' h1
  exact ⟨key ((Z' j).radius_front.trans (Z j).radius_front.symm),
    key ((Z' j).radius_back.trans (Z j).radius_back.symm)⟩

omit [T2Space M] [CompactSpace M] hc h0 hR hH hd in
include hμ hdel in
/-- The complex structure is the same for all discs. -/
theorem sheetAngle_eq_sheetAngle : sheetAngle Z' l = sheetAngle Z l := by
  have h1 := front_eq Z hε Z' hμ hdel
  simp only [sheetAngle, h1, hμ]

include hμ hD hdel in
omit [T2Space M] [CompactSpace M] in
/-- Where the structure is not the one of the pages, the walls are the same for all discs. -/
private theorem wall_eq {i : Fin g} {z : ℂ} (hi : sheetAngle Z l i z ≠ π / 2) :
    ∃ j : Fin g ⊕ Fin g, j.elim id id = i ∧ (edgeCoord (zeroSign j) z).re < 0 ∧
      ((Z j).back - 8 * D.μ < (edgeCoord (zeroSign j) z).re →
        (Z' j).mass z = (Z j).mass z ∧ (Z' j).shear z = (Z j).shear z) := by
  have hl : 0 < l := by linarith [hH.nine_le]
  have hμ0 := D.pos
  have hc₁ : 0 < 1 - 2 * ε := by linarith [hε.2]
  obtain ⟨j, rfl, hz, -⟩ := exists_edgeCoord_re_le i z
  rw [sheetAngle, stripAngle_eq hl (by positivity) (add_le_sub_front Z hc h0 hR hH hε hd)
    (by linarith)] at hi
  have h1 := not_le.1 fun h => hi (turnAngle_eq hl h)
  obtain ⟨h2, -⟩ := (Z j).radius_eq (hc j) (h0 j) (hR j) hH hε
    (x := (edgeCoord (zeroSign j) z).re) (by linarith [hH.add_le_tubeLength])
  refine ⟨j, rfl, h2.trans (div_neg_of_neg_of_pos (neg_lt_zero.2 (D.field.delay_pos hμ0 hd j)) hc₁),
    fun h3 => ?_⟩
  obtain ⟨-, h4, h5, -⟩ := (Z j).ray_eq z ⟨h3, h2.le⟩
  obtain ⟨-, h6, h7, -⟩ := (Z' j).ray_eq z (by
    rw [(front_eq Z hε Z' hμ hdel j).2, hdel, hμ]
    exact ⟨h3, h2.le⟩)
  rw [h4, h5, h6, h7, hdel, hμ, hD]
  exact ⟨rfl, rfl⟩

include hμ hD hdel in
omit [T2Space M] [CompactSpace M] in
/-- **The linearised equations of two discs and the complex structure on pairs** of functions on a
wide strip: they commute up to terms of order zero. Behind the edges of the pages these are bounded
by a multiple of `μ⁻¹`, and they vanish behind the barrier. -/
theorem norm_wideOperator_sheetAngle_sub_le {K₀ N α β : ℝ} (hK₀ : 1 ≤ K₀)
    (hαβ : ∀ j (z : ℂ), z.re ∈ Icc α β → (Z j).back - 8 * D.μ < (edgeCoord (zeroSign j) z).re)
    {U U' : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)} (hU : ‖U‖ ≤ N)
    (hU' : ‖U'‖ ≤ N) {m s m' s' : Fin g → ℝ × ℝ →ᵇ ℝ}
    (hm0 : ∀ i (z : ℂ), z.re ∈ Icc 0 1 → (m i (z.re, z.im) = 0 ∧ s i (z.re, z.im) = 0) ∧
      m' i (z.re, z.im) = 0 ∧ s' i (z.re, z.im) = 0)
    (hm : ∀ j (z : ℂ), z.re ∈ Icc α β → (edgeCoord (zeroSign j) z).re < 0 →
      m (j.elim id id) (z.re, z.im) = -zeroSign j * (Z j).mass z ∧
        s (j.elim id id) (z.re, z.im) = (Z j).shear z)
    (hm' : ∀ j (z : ℂ), z.re ∈ Icc α β → (edgeCoord (zeroSign j) z).re < 0 →
      m' (j.elim id id) (z.re, z.im) = -zeroSign j * (Z' j).mass z ∧
        s' (j.elim id id) (z.re, z.im) = (Z' j).shear z)
    (hW : ∀ j (z : ℂ), (edgeCoord (zeroSign j) z).re ∈ Ico (Z j).front 0 →
      |(Z j).mass z| ≤ K₀ / D.μ ∧ |(Z j).shear z| ≤ K₀ / D.μ)
    (hW' : ∀ j (z : ℂ), (edgeCoord (zeroSign j) z).re ∈ Ico (Z' j).front 0 →
      |(Z' j).mass z| ≤ K₀ / D'.μ ∧ |(Z' j).shear z| ≤ K₀ / D'.μ)
    {a : (ℂ → EuclideanSpace ℂ (Fin g)) × (ℂ → EuclideanSpace ℂ (Fin g))} {z : ℂ}
    (ha : DifferentiableAt ℝ a.1 z) (ha' : DifferentiableAt ℝ a.2 z) (hz : z.re ∈ Icc α β) :
    let ψ := sheetAngle Z l
    let J := FloerAnalysis.stripTurn ψ a
    let x := turnVectors (fun i => ψ i z) (wideOperator U m s a.1 z, wideOperator U' m' s' a.2 z)
    let C := 8 * K₀ / D.μ * (‖turnedPart ψ a.1 z‖ + ‖turnedPart ψ a.2 z‖) +
      2 * N * (‖a.1 z‖ + ‖a.2 z‖)
    ‖wideOperator U m s J.1 z - x.1‖ ≤ C ∧ ‖wideOperator U' m' s' J.2 z - x.2‖ ≤ C := by
  have hl : 0 < l := by linarith [hH.nine_le]
  have hμ0 := D.pos
  have hc₁ : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hk : 0 ≤ (1 - 2 * ε) / D.μ := by positivity
  have hf := add_le_sub_front Z hc h0 hR hH hε hd
  intro ψ J x C
  have hC : C = 2 * (K₀ / D.μ + 3 * (K₀ / D.μ)) *
      (‖turnedPart ψ a.1 z‖ + ‖turnedPart ψ a.2 z‖) + 2 * N * (‖a.1 z‖ + ‖a.2 z‖) := by
    change 8 * K₀ / D.μ * _ + _ = _
    ring
  rw [hC]
  refine norm_wideOperator_stripTurn_sub_le ha ha'
    (fun i => (contDiff_stripAngle i).differentiable (by simp) z) (stripAngle_mem hl hk hf)
    (fun i => (norm_fderiv_stripAngle_le hl hk i z).trans ?_)
    (fun h1 i => ⟨stripAngle_eq_pi_div_two hl hk hf i h1, hm0 i z h1⟩) (fun h1 i hi => ?_)
    (fun i hi => ?_) (by positivity) (by positivity) hU hU'
  · rw [mul_div_assoc', div_le_div_iff_of_pos_right hμ0]
    refine le_trans (mul_le_one₀ ?_ hc₁.le (by linarith [hε.1])) hK₀
    rw [div_le_one hl]
    linarith [Real.pi_lt_four, hH.nine_le]
  · obtain ⟨j, rfl, hz1, hz2⟩ := exists_edgeCoord_re_le i z
    have h2 := fun h => hi ((stripAngle_eq hl hk hf (by linarith)).trans
      (turnAngle_eq_zero hl.le h))
    have h3 : (Z j).front ≤ (edgeCoord (zeroSign j) z).re := by
      by_contra! h3
      refine h2 ?_
      linarith [mul_nonneg hk (sub_nonneg.2 h3.le), mul_sub ((1 - 2 * ε) / D.μ) (Z j).front
        (edgeCoord (zeroSign j) z).re, mul_sub ((1 - 2 * ε) / D.μ) (edgeCoord (zeroSign j) z).re
        (Z j).front]
    have h4 := hW j z ⟨h3, hz2 h1⟩
    have h5 := hW' j z ⟨(front_eq Z hε Z' hμ hdel j).1.trans_le h3, hz2 h1⟩
    have h6 (x : ℝ) : |-zeroSign j * x| = |x| := by
      rw [abs_mul, abs_neg]
      rcases zeroSign_eq j with h | h <;> simp [h]
    rw [hμ] at h5
    rw [(hm j z hz (hz2 h1)).1, (hm j z hz (hz2 h1)).2, (hm' j z hz (hz2 h1)).1,
      (hm' j z hz (hz2 h1)).2, h6, h6]
    constructor <;> linarith
  · obtain ⟨j, rfl, h1, h2⟩ := wall_eq Z hc h0 hR hH hε hd Z' hμ hD hdel hi
    obtain ⟨h3, h4⟩ := h2 (hαβ j z hz)
    rw [(hm j z hz h1).1, (hm j z hz h1).2, (hm' j z hz h1).1, (hm' j z hz h1).2, h3, h4]
    exact ⟨rfl, rfl⟩

end Pairs

end SeibergWitten.HeegaardPlug
