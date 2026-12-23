/-
Undoing a crossing by three one-strand moves.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.SkeinTripleAt
import Canon.Lemmas.Skein.ChebyshevFrobenius.StrandMove
import Canon.Lemmas.Skein.Pictures

/-!
# Three one-strand moves from the standard crossing

Let `L₊` be the framed link of a skein triple at the oriented coordinate ball `φ`: in the ball
it is the standard crossing, the union of the upper band `O` and of the lower band `U`, both
lengthwise pieces of bands of a family of bands of `L₊`.  A picture `T` of the standard ball
which is the union of two strands `σ₁` and `σ₂` is the picture of a framed link isotopic to `L₊`
as soon as there are three one-strand moves in the cube (`Skein.KCF.IsStrandMove`):

* from the upper band `O` to an arch `σA`, in a cell which misses the lower band `U`;
* from the lower band `U` to the strand `σ₂`, in a cell which misses the arch;
* from the arch to the strand `σ₁`, in a cell which misses the strand `σ₂`.

This is `Skein.KCF.IsSkeinTripleAt.isotopicB_of_isStrandMove`.  The two bands of the crossing
are read with a clock `κ` of `[-3, 3]` which is affine near the two ends, so that the cells may
have short ends.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

open Skein.StripSurgery

variable {Γ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {σ₀ σ₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {Z : Set (EuclideanSpace ℝ (Fin 3))}

/-- The new strand of a one-strand move lies in the cell. -/
theorem IsStrandMove.image_subset_cell (hm : IsStrandMove Γ σ₀ σ₁ Z) :
    σ₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ⊆ Γ '' standardBall := by
  obtain ⟨S₀, S₁, ℓ, -, hS₁, -, -, hΓ₁⟩ := hm.exists_strips
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨S₁ q, hS₁.mem q.1 hq.1 q.2 (abs_le.2 hq.2), hΓ₁ q.1 hq.1 q.2 hq.2⟩

/-- The new strand of a one-strand move is compact. -/
theorem IsStrandMove.isCompact_image (hm : IsStrandMove Γ σ₀ σ₁ Z) :
    IsCompact (σ₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
  obtain ⟨S₀, S₁, ℓ, -, hS₁, -, -, hΓ₁⟩ := hm.exists_strips
  have h : σ₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) =
      (fun q => Γ (S₁ q)) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) :=
    image_congr fun q hq => (hΓ₁ q.1 hq.1 q.2 hq.2).symm
  rw [h]
  exact (isCompact_Icc.prod isCompact_Icc).image
    (hm.isOrientedBall.1.continuous.comp hS₁.contDiff.continuous)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ}
  {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} {Lp L0 Li : FramedLink I M}

/-- The image of the rectangle under a strip read with a clock of `[-3, 3]` which takes every
value of `[-3, 3]`, and with a sign across. -/
private theorem image_clock {P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {κ : ℝ → ℝ} {ε : ℝ}
    (hε : |ε| = 1) (hκ3 : ∀ t ∈ Icc (-3 : ℝ) 3, |κ t| ≤ 3)
    (hsurj : ∀ y ∈ Icc (-3 : ℝ) 3, ∃ t ∈ Icc (-3 : ℝ) 3, κ t = y) :
    (fun q : ℝ × ℝ => P (κ q.1, ε * q.2)) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) =
      P '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  have hεε : ε * ε = 1 := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 hε with h | h <;> rw [h] <;> norm_num
  have hmem : ∀ s ∈ Icc (-1 : ℝ) 1, ε * s ∈ Icc (-1 : ℝ) 1 := by
    intro s hs
    have : |ε * s| ≤ 1 := by
      rw [abs_mul, hε, one_mul]
      exact abs_le.2 hs
    exact abs_le.1 this
  apply Subset.antisymm
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨(κ q.1, ε * q.2), ⟨abs_le.1 (hκ3 q.1 hq.1), hmem q.2 hq.2⟩, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨t, ht, hκt⟩ := hsurj q.1 hq.1
    refine ⟨(t, ε * q.2), ⟨ht, hmem q.2 hq.2⟩, ?_⟩
    show P (κ t, ε * (ε * q.2)) = P q
    rw [hκt, ← mul_assoc, hεε, one_mul]

/-- **Three one-strand moves from the standard crossing.**  Let `L₊` be the framed link of a
skein triple at the ball `φ`, and let `κ` be a clock of `[-3, 3]` which is affine with a speed
`lam < 3` near the two ends.  If there are one-strand moves in the cube from the upper band of
the standard crossing to an arch `σA` off the lower band, from the lower band to a strand `σ₂`
off the arch, and from the arch to a strand `σ₁` off `σ₂`, then every framed link which is `L₊`
outside the ball and the image of a picture `T` with `T = σ₁ ∪ σ₂` inside is isotopic to
`L₊`. -/
theorem IsSkeinTripleAt.isotopicB_of_isStrandMove [T2Space M]
    (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li)
    {κ : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam) (hlam3 : lam < 3)
    (hκ : ContinuousOn κ (Icc (-3 : ℝ) 3))
    (hκ₀ : ∀ t ∈ Icc (-3 : ℝ) (-2), κ t = -3 + lam * (t + 3))
    (hκ₁ : ∀ t ∈ Icc (2 : ℝ) 3, κ t = 3 + lam * (t - 3))
    (hκ3 : ∀ t ∈ Icc (-3 : ℝ) 3, |κ t| ≤ 3)
    {Γ₁ Γ₂ Γ₃ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {σA σ₁ σ₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h1 : IsStrandMove Γ₁ (fun q => overStrip (κ q.1, q.2)) σA
      (underStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
    (h2 : IsStrandMove Γ₂ (fun q => underStrip (κ q.1, -q.2)) σ₂
      (σA '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
    (h3 : IsStrandMove Γ₃ σA σ₁ (σ₂ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
    {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : T ∩ standardBall = σ₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
      σ₂ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))
    {X : FramedLink I M}
    (hX : (X : Set M) = (Lp : Set M) \ φ '' standardBall ∪ φ '' (T ∩ standardBall)) :
    X.IsotopicB Lp := by
  have hsurj : ∀ y ∈ Icc (-3 : ℝ) 3, ∃ t ∈ Icc (-3 : ℝ) 3, κ t = y := by
    intro y hy
    have h0 : κ (-3) = -3 := by
      rw [hκ₀ (-3) ⟨le_rfl, by norm_num⟩]
      ring
    have h1 : κ 3 = 3 := by
      rw [hκ₁ 3 ⟨by norm_num, le_rfl⟩]
      ring
    have := intermediate_value_Icc (by norm_num : (-3 : ℝ) ≤ 3) hκ
    rw [h0, h1] at this
    exact this hy
  have hO : (fun q : ℝ × ℝ => overStrip (κ q.1, q.2)) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) =
      overStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
    have := image_clock (P := overStrip) (ε := 1) (by norm_num) hκ3 hsurj
    simpa using this
  have hU : (fun q : ℝ × ℝ => underStrip (κ q.1, -q.2)) ''
      (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) =
      underStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
    have := image_clock (P := underStrip) (ε := -1) (by norm_num) hκ3 hsurj
    simpa using this
  have hUball : underStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ⊆ standardBall := by
    intro p hp
    have : p ∈ crossingTangle ∩ standardBall := by
      rw [crossingTangle_inter_standardBall]
      exact Or.inr hp
    exact this.2
  have hUc : IsCompact (underStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image continuous_underStrip
  -- the first move: the upper band to the arch
  have hbT : bandSet b ∩ φ '' standardBall =
      φ '' ((fun q : ℝ × ℝ => overStrip (κ q.1, q.2)) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        underStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
    rw [hO, ← crossingTangle_inter_standardBall, ← h.coe_eq]
    exact h.inter_crossing
  obtain ⟨b₁, hb₁, tA, cA, eA, hcA, heA, hint₁, hdiff₁, hiso₁, hpieceA, hpers₁⟩ :=
    h1.exists_move h.ball h.bands hUball hUc hbT hlam hlam3 hκ hκ₀ hκ₁ hκ3 h.speed_over
      h.side_over fun t ht s hs => h.over (κ t) (abs_le.1 (hκ3 t ht)) s hs
  -- the second move: the lower band to the second strand
  have hAball : σA '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ⊆ standardBall :=
    h1.image_subset_cell.trans h1.image_subset
  have hbT₁ : bandSet b₁ ∩ φ '' standardBall =
      φ '' ((fun q : ℝ × ℝ => underStrip (κ q.1, -q.2)) ''
        (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪ σA '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
    rw [hU, hint₁, union_comm]
  have hwin₂ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b₁ i₂ (t₂ + c₂ * κ t, -e₂ * s) = φ (underStrip (κ t, -s)) := by
    intro t ht s hs
    have hs' : -s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hu := h.under (κ t) (abs_le.1 (hκ3 t ht)) (-s) hs'
    have he : -e₂ * s = e₂ * -s := by ring
    rw [he, ← hu]
    refine hpers₁ i₂ _ _ ?_ ?_
    · rw [abs_mul, h.side_under, one_mul, abs_neg]
      exact abs_le.2 hs
    · rw [hu]
      exact ⟨_, ⟨(κ t, -s), ⟨abs_le.1 (hκ3 t ht), hs'⟩, rfl⟩, rfl⟩
  obtain ⟨b₂, hb₂, tS, cS, eS, -, -, hint₂, hdiff₂, hiso₂, -, hpers₂⟩ :=
    h2.exists_move h.ball hb₁ hAball h1.isCompact_image hbT₁ hlam hlam3 hκ hκ₀ hκ₁ hκ3
      h.speed_under (by rw [abs_neg]; exact h.side_under) hwin₂
  -- the third move: the arch to the first strand
  have hSball : σ₂ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ⊆ standardBall :=
    h2.image_subset_cell.trans h2.image_subset
  have hbT₂ : bandSet b₂ ∩ φ '' standardBall =
      φ '' (σA '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        σ₂ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
    rw [hint₂, union_comm]
  have hwin₃ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b₂ i₁ (tA + cA * id t, eA * s) = φ (σA (t, s)) := by
    intro t ht s hs
    rw [← hpieceA t ht s hs]
    refine hpers₂ i₁ _ _ ?_ ?_
    · rw [abs_mul, heA, one_mul]
      exact abs_le.2 hs
    · rw [id, hpieceA t ht s hs]
      exact ⟨_, ⟨(t, s), ⟨ht, hs⟩, rfl⟩, rfl⟩
  obtain ⟨b₃, hb₃, -, -, -, -, -, hint₃, hdiff₃, hiso₃, -, -⟩ :=
    h3.exists_move h.ball hb₂ hSball h2.isCompact_image hbT₂ one_pos (by norm_num)
      continuousOn_id (fun t _ => by rw [id]; ring) (fun t _ => by rw [id]; ring)
      (fun t ht => abs_le.2 ht) hcA heA hwin₃
  -- the last link is the given one
  have hX' : X = ⟨bandSet b₃, n, b₃, hb₃, rfl⟩ := by
    refine FramedLink.ext ?_
    show (X : Set M) = bandSet b₃
    rw [hX, hT, h.coe_eq, ← hdiff₁, ← hdiff₂, ← hdiff₃, ← hint₃, union_comm,
      inter_union_sdiff]
  have hLp : Lp = ⟨bandSet b, n, b, h.bands, rfl⟩ := FramedLink.ext h.coe_eq
  rw [hX', hLp]
  exact Relation.EqvGen.symm _ _
    (Relation.EqvGen.trans _ _ _ hiso₁ (Relation.EqvGen.trans _ _ _ hiso₂ hiso₃))

end Skein.KCF
