/-
Turning one band of a pair of bands about the axis: the one-strand lemma in the pair.
-/
import Canon.Lemmas.Skein.TwoStrand.BraidModel
import Canon.Lemmas.Skein.StripTurn

/-!
# Turning one band of a pair about the axis

The band `k` of a pair `Skein.TwoStrand.rigidPair φ` of bands about the axis is a strip with
straight cross-sections, and the tube about it in which the one-strand lemma
`Skein.SkeinModule.mk_eq_zpow_smul_of_tube_turn_opens` turns it, whose cross-sections are the
squares of half-side `3/4` about the centres of the band (`Skein.TwoStrand.turnTube`), does not
meet the other band.  So, in the Kauffman bracket skein module, turning the flat band `k` by the
angles `Skein.TwoStrand.halfTurns`, one full turn, multiplies the class of the link by `-A³`
(`Skein.TwoStrand.mk_rigidPair_turn`).
-/

open Set Function Real
open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- If a set `S` meets the image of `B` in the image of `P`, it meets the image of a subset `T`
of `B` in the image of `P ∩ T`. -/
theorem inter_image_of_inter_image_eq {α β : Type*} {χ : α → β} {B T P : Set α} {S : Set β}
    (hχ : InjOn χ B) (hT : T ⊆ B) (hP : P ⊆ B) (h : S ∩ χ '' B = χ '' P) :
    S ∩ χ '' T = χ '' (P ∩ T) := by
  ext y
  constructor
  · rintro ⟨hy, p, hp, rfl⟩
    have h1 : χ p ∈ S ∩ χ '' B := ⟨hy, p, hT hp, rfl⟩
    rw [h] at h1
    obtain ⟨p', hp', hpp'⟩ := h1
    have h2 : p' = p := hχ (hP hp') (hT hp) hpp'
    subst h2
    exact ⟨p', ⟨hp', hp⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hpT⟩, rfl⟩
    have h1 : χ p ∈ S ∩ χ '' B := by
      rw [h]
      exact ⟨p, hp, rfl⟩
    exact ⟨h1.1, p, hpT, rfl⟩

/-- If a set `S` meets the image of `B` in the image of `P`, the part of `S` outside the image
of a subset `T` of `B` is the part outside the image of `B` and the image of `P \ T`. -/
theorem diff_image_of_inter_image_eq {α β : Type*} {χ : α → β} {B T P : Set α} {S : Set β}
    (hχ : InjOn χ B) (hT : T ⊆ B) (hP : P ⊆ B) (h : S ∩ χ '' B = χ '' P) :
    S \ χ '' T = (S \ χ '' B) ∪ χ '' (P \ T) := by
  ext y
  constructor
  · rintro ⟨hy, hyT⟩
    by_cases hyB : y ∈ χ '' B
    · have h1 : y ∈ S ∩ χ '' B := ⟨hy, hyB⟩
      rw [h] at h1
      obtain ⟨p, hp, rfl⟩ := h1
      exact Or.inr ⟨p, ⟨hp, fun hpT => hyT ⟨p, hpT, rfl⟩⟩, rfl⟩
    · exact Or.inl ⟨hy, hyB⟩
  · rintro (⟨hy, hyB⟩ | ⟨p, ⟨hp, hpT⟩, rfl⟩)
    · exact ⟨hy, fun ⟨p, hp, hpy⟩ => hyB ⟨p, hT hp, hpy⟩⟩
    · have h1 : χ p ∈ S ∩ χ '' B := by
        rw [h]
        exact ⟨p, hp, rfl⟩
      refine ⟨h1.1, ?_⟩
      rintro ⟨p', hp', hpp'⟩
      have h2 : p' = p := hχ (hT hp') (hP hp) hpp'
      exact hpT (h2 ▸ hp')

namespace TwoStrand

open StripTurn

/-- The centre of the cross-section of the band `k` of the pairs about the axis. -/
def centrePt (k : Fin 2) (t : ℝ) : ℝ × ℝ :=
  (sgn k * cos (halfTurns t), sgn k * sin (halfTurns t))

/-- The half-width vector of the flat bands. -/
def flatWidth (_ : ℝ) : ℝ × ℝ := (1 / 16, 0)

/-- The centres of the cross-sections of a band of the pairs about the axis depend smoothly on the
height. -/
theorem contDiff_centrePt (k : Fin 2) : ContDiff ℝ ∞ (centrePt k) :=
  (contDiff_const.mul (contDiff_cos.comp contDiff_halfTurns)).prodMk
    (contDiff_const.mul (contDiff_sin.comp contDiff_halfTurns))

/-- The band `k` of a pair about the axis as a strip with straight cross-sections. -/
theorem graphStrip_planeRot (φ : Fin 2 → ℝ → ℝ) (k : Fin 2) (q : ℝ × ℝ) :
    graphStrip id (centrePt k) (fun t => planeRot (φ k t) (flatWidth t)) q = rigidPair φ k q := by
  ext i
  fin_cases i
  · rfl
  · simp [graphStrip, centrePt, planeRot, flatWidth, rigidPair]
    ring
  · simp [graphStrip, centrePt, planeRot, flatWidth, rigidPair]
    ring

/-- A flat band of a pair about the axis as a strip with straight cross-sections. -/
theorem graphStrip_flatWidth {φ : Fin 2 → ℝ → ℝ} {k : Fin 2} (hφ : ∀ t, φ k t = 0)
    (q : ℝ × ℝ) : graphStrip id (centrePt k) flatWidth q = rigidPair φ k q := by
  ext i
  fin_cases i
  · rfl
  · simp [graphStrip, centrePt, flatWidth, rigidPair, hφ]
    ring
  · simp [graphStrip, centrePt, flatWidth, rigidPair, hφ]

/-- The tube about the band `k` of the pairs about the axis: its cross-sections are the squares
of half-side `3/4` about the centres of the band. -/
def turnTube (k : Fin 2) : Set (EuclideanSpace ℝ (Fin 3)) :=
  tubeChart id (centrePt k) flatWidth '' standardBall

/-- A point lies in the tube about the band `k` when its height is at most `3` in absolute value and
its cross-section coordinates are within `3 / 4` of the centre of the band. -/
theorem mem_turnTube {k : Fin 2} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ turnTube k ↔ |x 0| ≤ 3 ∧ |x 1 - sgn k * cos (halfTurns (x 0))| ≤ 3 / 4 ∧
      |x 2 - sgn k * sin (halfTurns (x 0))| ≤ 3 / 4 := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    have e0 : tubeChart id (centrePt k) flatWidth p 0 = p 0 := rfl
    have e1 : tubeChart id (centrePt k) flatWidth p 1 =
        sgn k * cos (halfTurns (p 0)) + p 1 / 4 := by
      simp [tubeChart, centrePt, flatWidth]
      ring
    have e2 : tubeChart id (centrePt k) flatWidth p 2 =
        sgn k * sin (halfTurns (p 0)) + p 2 / 4 := by
      simp [tubeChart, centrePt, flatWidth]
      ring
    rw [e0, e1, e2]
    have h1 := abs_le.1 (hp 1)
    have h2 := abs_le.1 (hp 2)
    refine ⟨hp 0, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith
  · rintro ⟨h0, h1, h2⟩
    have h1' := abs_le.1 h1
    have h2' := abs_le.1 h2
    refine ⟨!₂[x 0, 4 * (x 1 - sgn k * cos (halfTurns (x 0))),
      4 * (x 2 - sgn k * sin (halfTurns (x 0)))], fun i => ?_, ?_⟩
    · fin_cases i
      · exact h0
      · show |4 * (x 1 - sgn k * cos (halfTurns (x 0)))| ≤ 3
        rw [abs_le]
        constructor <;> linarith
      · show |4 * (x 2 - sgn k * sin (halfTurns (x 0)))| ≤ 3
        rw [abs_le]
        constructor <;> linarith
    · ext i
      fin_cases i
      · rfl
      · simp [tubeChart, centrePt, flatWidth]
        ring
      · simp [tubeChart, centrePt, flatWidth]
        ring

/-- The tube lies in the standard ball. -/
theorem turnTube_subset (k : Fin 2) : turnTube k ⊆ standardBall := by
  intro x hx
  obtain ⟨h0, h1, h2⟩ := mem_turnTube.1 hx
  have hc : |sgn k * cos (halfTurns (x 0))| ≤ 1 := by
    rw [abs_mul, abs_sgn, one_mul]
    exact abs_cos_le_one _
  have hs : |sgn k * sin (halfTurns (x 0))| ≤ 1 := by
    rw [abs_mul, abs_sgn, one_mul]
    exact abs_sin_le_one _
  have h1' := abs_le.1 h1
  have h2' := abs_le.1 h2
  have hc' := abs_le.1 hc
  have hs' := abs_le.1 hs
  intro i
  fin_cases i
  · exact h0
  · show |x 1| ≤ 3
    rw [abs_le]
    constructor <;> linarith
  · show |x 2| ≤ 3
    rw [abs_le]
    constructor <;> linarith

/-- A transverse parameter `s` and a cosine or sine `c`, both at most `1` in absolute value, give
`|s / 16 * c| ≤ 1 / 16`. -/
theorem abs_div_mul_le {s c : ℝ} (hs : |s| ≤ 1) (hc : |c| ≤ 1) : |s / 16 * c| ≤ 1 / 16 := by
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  calc |s| / 16 * |c| ≤ 1 / 16 * 1 :=
        mul_le_mul (by linarith) hc (abs_nonneg _) (by norm_num)
    _ = 1 / 16 := by ring

/-- Every band lies in its tube. -/
theorem rigidPair_mem_turnTube (φ : Fin 2 → ℝ → ℝ) (k : Fin 2) {q : ℝ × ℝ} (hq : q ∈ rect) :
    rigidPair φ k q ∈ turnTube k := by
  rw [mem_rect] at hq
  rw [mem_turnTube]
  have a1 := abs_div_mul_le hq.2 (abs_cos_le_one (φ k q.1))
  have a2 := abs_div_mul_le hq.2 (abs_sin_le_one (φ k q.1))
  refine ⟨hq.1, ?_, ?_⟩
  · show |sgn k * cos (halfTurns q.1) + q.2 / 16 * cos (φ k q.1) -
      sgn k * cos (halfTurns q.1)| ≤ 3 / 4
    rw [add_sub_cancel_left]
    linarith
  · show |sgn k * sin (halfTurns q.1) + q.2 / 16 * sin (φ k q.1) -
      sgn k * sin (halfTurns q.1)| ≤ 3 / 4
    rw [add_sub_cancel_left]
    linarith

/-- The tube about a band does not meet the other band. -/
theorem rigidPair_notMem_turnTube (φ : Fin 2 → ℝ → ℝ) {k k' : Fin 2} (hk : k' ≠ k) {q : ℝ × ℝ}
    (hq : q ∈ rect) : rigidPair φ k' q ∉ turnTube k := by
  rw [mem_rect] at hq
  rw [mem_turnTube]
  rintro ⟨-, h1, h2⟩
  have e : sgn k' = -sgn k := sgn_of_ne hk
  change |sgn k' * cos (halfTurns q.1) + q.2 / 16 * cos (φ k' q.1) -
    sgn k * cos (halfTurns q.1)| ≤ 3 / 4 at h1
  change |sgn k' * sin (halfTurns q.1) + q.2 / 16 * sin (φ k' q.1) -
    sgn k * sin (halfTurns q.1)| ≤ 3 / 4 at h2
  rw [e] at h1 h2
  have a1 := abs_le.1 (abs_div_mul_le hq.2 (abs_cos_le_one (φ k' q.1)))
  have a2 := abs_le.1 (abs_div_mul_le hq.2 (abs_sin_le_one (φ k' q.1)))
  have h1' := abs_le.1 h1
  have h2' := abs_le.1 h2
  have b1 : |sgn k * cos (halfTurns q.1)| ≤ 13 / 32 := by
    rw [abs_le]
    constructor <;> linarith
  have b2 : |sgn k * sin (halfTurns q.1)| ≤ 13 / 32 := by
    rw [abs_le]
    constructor <;> linarith
  rw [abs_mul, abs_sgn, one_mul] at b1 b2
  have c1 : cos (halfTurns q.1) ^ 2 ≤ (13 / 32) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) b1 2
  have c2 : sin (halfTurns q.1) ^ 2 ≤ (13 / 32) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) b2 2
  have c3 := cos_sq_add_sin_sq (halfTurns q.1)
  norm_num at c1 c2
  linarith

/-- A pair of bands about the axis meets the tube about a band in this band. -/
theorem pic_rigidPair_inter_turnTube (φ : Fin 2 → ℝ → ℝ) (k : Fin 2) :
    pic (rigidPair φ) ∩ turnTube k = rigidPair φ k '' rect := by
  ext x
  constructor
  · rintro ⟨hx, hxt⟩
    obtain ⟨k', q, hq, rfl⟩ := mem_pic.1 hx
    by_cases hk : k' = k
    · subst hk
      exact ⟨q, hq, rfl⟩
    · exact absurd hxt (rigidPair_notMem_turnTube φ hk hq)
  · rintro ⟨q, hq, rfl⟩
    exact ⟨mem_pic.2 ⟨k, q, hq, rfl⟩, rigidPair_mem_turnTube φ k hq⟩

/-- Outside the tube about a band, a pair of bands about the axis does not depend on the angles
of this band. -/
theorem pic_rigidPair_diff_turnTube {φ φ' : Fin 2 → ℝ → ℝ} {k : Fin 2}
    (h : ∀ k', k' ≠ k → φ' k' = φ k') :
    pic (rigidPair φ) \ turnTube k = pic (rigidPair φ') \ turnTube k := by
  have key : ∀ ψ ψ' : Fin 2 → ℝ → ℝ, (∀ k', k' ≠ k → ψ' k' = ψ k') →
      pic (rigidPair ψ) \ turnTube k ⊆ pic (rigidPair ψ') \ turnTube k := by
    rintro ψ ψ' hψ x ⟨hx, hxt⟩
    obtain ⟨k', q, hq, rfl⟩ := mem_pic.1 hx
    have hk : k' ≠ k := fun hk => hxt (hk ▸ rigidPair_mem_turnTube ψ k' hq)
    have e : rigidPair ψ' k' q = rigidPair ψ k' q := by
      simp only [rigidPair, hψ k' hk]
    exact ⟨mem_pic.2 ⟨k', q, hq, e⟩, hxt⟩
  exact Subset.antisymm (key φ φ' h) (key φ' φ fun k' hk => (h k' hk).symm)

/-- **Turning one band of a pair about the axis.**  Let `χ` be a chart of the open subset `U` of
`ℝ³` on an open set containing the standard ball.  Let the framed link `K` of `U` be, in the
chart of the standard ball, the pair of bands about the axis with cross-sections turned by the
angles `φ`, where the band `k` is flat and is a lengthwise window of a band of `K`; and let the
framed link `K'` coincide with `K` outside the chart and be, in the chart, the pair in which the
band `k` is turned by the angles `Skein.TwoStrand.halfTurns`, one full turn by the right-hand
rule, the other band being that of `K`.  Then `[K'] = -A³ [K]` in the Kauffman bracket skein
module. -/
theorem mk_rigidPair_turn (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (R : Type*)
    [CommRing R] (A : Rˣ) {Z : Set (EuclideanSpace ℝ (Fin 3))} (hZ : IsOpen Z)
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hχ : ContDiffOn ℝ ∞ χ Z)
    (hχU : MapsTo χ Z (U : Set (EuclideanSpace ℝ (Fin 3))))
    (hχdet : ∀ p ∈ Z, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ χ p (EuclideanSpace.single j (1 : ℝ)))
    (hχi : InjOn χ Z) (hball : standardBall ⊆ Z)
    {K K' : FramedLink (𝓡 3) U} {n : ℕ} {b : Fin n → ℝ × ℝ → U} (hb : IsBandFamily (𝓡 3) b)
    (hK : (K : Set U) = bandSet b) {φ φ' : Fin 2 → ℝ → ℝ} {k : Fin 2}
    (hφk : ∀ t, φ k t = 0) (hφ'k : ∀ t, φ' k t = halfTurns t)
    (hφ' : ∀ k', k' ≠ k → φ' k' = φ k')
    {i₀ : Fin n} {t₀ c₀ e₀ : ℝ} (hc₀ : c₀ ≠ 0) (he₀ : |e₀| = 1)
    (hwin : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      (b i₀ (t₀ + c₀ * t, e₀ * s) : EuclideanSpace ℝ (Fin 3)) = χ (rigidPair φ k (t, s)))
    (hin : Subtype.val '' (K : Set U) ∩ χ '' standardBall = χ '' pic (rigidPair φ))
    (hin' : Subtype.val '' (K' : Set U) ∩ χ '' standardBall = χ '' pic (rigidPair φ'))
    (hout : Subtype.val '' (K : Set U) \ χ '' standardBall =
      Subtype.val '' (K' : Set U) \ χ '' standardBall) :
    SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A K' =
      ((-(A ^ 3) : Rˣ) : R) •
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A K := by
  have hχB : InjOn χ standardBall := hχi.mono hball
  have hT := turnTube_subset k
  have e1 : graphStrip id (centrePt k) flatWidth '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) =
      rigidPair φ k '' rect :=
    image_congr fun q _ => graphStrip_flatWidth hφk q
  have e2 : graphStrip id (centrePt k) (fun t => planeRot (halfTurns t) (flatWidth t)) ''
      (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) = rigidPair φ' k '' rect := by
    refine image_congr fun q _ => ?_
    rw [← graphStrip_planeRot φ' k q]
    simp only [hφ'k]
  have key := SkeinModule.mk_eq_zpow_smul_of_tube_turn_opens U R A hZ hχ hχU hχdet hχi
    (J := univ) isOpen_univ (subset_univ _) (Y := id) (P := centrePt k) (n := flatWidth)
    contDiff_id.contDiffOn (contDiff_centrePt k).contDiffOn contDiff_const.contDiffOn
    (fun t _ => by simp) (fun t _ => by simp [flatWidth]) (hT.trans hball) hb hK hc₀ he₀
    (fun t ht s hs => by rw [hwin t ht s hs, graphStrip_flatWidth hφk])
    (by
      rw [e1, ← pic_rigidPair_inter_turnTube]
      exact inter_image_of_inter_image_eq hχB hT (pic_rigidPair_subset φ) hin)
    contDiff_halfTurns.contDiffOn (k := 1)
    (fun t ht => halfTurns_of_le (by linarith [ht.2]))
    (fun t ht => by
      rw [halfTurns_of_ge (by linarith [ht.1])]
      simp)
    (by
      rw [e2, ← pic_rigidPair_inter_turnTube]
      exact inter_image_of_inter_image_eq hχB hT (pic_rigidPair_subset φ') hin')
    (by
      have h1 := diff_image_of_inter_image_eq hχB hT (pic_rigidPair_subset φ) hin
      have h2 := diff_image_of_inter_image_eq hχB hT (pic_rigidPair_subset φ') hin'
      rw [pic_rigidPair_diff_turnTube hφ', hout] at h1
      exact h1.trans h2.symm)
  rw [zpow_one] at key
  exact key

end TwoStrand

end Skein
