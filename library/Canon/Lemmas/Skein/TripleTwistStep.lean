/-
The twist of two of three strips in a cylinder of a chart.
-/
import Canon.Lemmas.Skein.TripleTwistPicture
import Canon.Lemmas.Skein.StripPictureTwist

/-!
# The twist of two of three strips

The third move of the computation of the full twist of three strands, for the pictures of
three strips in a cylinder of a chart (`Skein.TripleTwist.triPic`): the two-strand twist lemma
applied to two of the strips, which are alone in a round tube.

* `Skein.TripleTwist.IsTripleSetting.exists_twist_of_picture`: the picture may differ from the
  picture of three strips in a set `S` away from the tube, where it is a given set `E`;
* `Skein.TripleTwist.IsTripleSetting.exists_twist`: the picture is that of three strips.
-/

open Set Function
open Complex (I exp)
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TripleTwist

open StripTube

variable {w δ : ℝ} {q q' : Fin 3 → ℝ → ℂ} {φ φ' : Fin 3 → ℝ → ℝ}
  {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {c : EuclideanSpace ℝ (Fin 3) → U} {c' : U → EuclideanSpace ℝ (Fin 3)}
  {Z : Set (EuclideanSpace ℝ (Fin 3))} {O : Set U} {n : ℕ} {b : Fin n → ℝ × ℝ → U} {s : ℝ}

/-- The points of the strips of strip data of three strands lie in the cylinder of radius
`16 s`. -/
theorem IsTripleData.pt_mem_cyl (hD : IsTripleData s δ q φ) (hw : 0 ≤ w) (hws : w ≤ s)
    (k : Fin 3) {y t : ℝ} (hy : y ∈ Icc (-δ) δ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    pt y (q k y + t * (exp (φ k y * I) * w)) ∈ cyl (Icc (-δ) δ) (16 * s) := by
  refine ⟨hy, ?_⟩
  have h3 := norm_add_le (q k y) ((t : ℂ) * (exp (φ k y * I) * w))
  have h4 := norm_ofReal_mul_exp_mul_le hw ht (φ k y)
  have h5 := hD.norm_le k y
  rw [cx_pt]
  linarith

/-- A point of a strip of half-width `w` is outside a round tube if its height is not a height
of the tube or if the centre of the strip is farther from the line of the tube than the radius
plus `w`. -/
theorem pt_notMem_ctube (hw : 0 ≤ w) {J : Set ℝ} {z₀ z : ℂ} {ρ y t θ : ℝ}
    (h : y ∉ J ∨ ρ + w < ‖z - z₀‖) (ht : t ∈ Icc (-1 : ℝ) 1) :
    pt y (z + t * (exp (θ * I) * w)) ∉ ctube J z₀ ρ := by
  rintro ⟨hyJ, hn⟩
  rcases h with h3 | h3
  · exact h3 hyJ
  · rw [cx_pt] at hn
    have h4 := norm_ofReal_mul_exp_mul_le hw ht θ
    have h5 : ‖z - z₀‖ ≤ ‖z + (t : ℂ) * (exp (θ * I) * w) - z₀‖ +
        ‖(t : ℂ) * (exp (θ * I) * w)‖ := by
      have := norm_sub_le (z + (t : ℂ) * (exp (θ * I) * w) - z₀) ((t : ℂ) * (exp (θ * I) * w))
      rwa [show z + (t : ℂ) * (exp (θ * I) * w) - z₀ - (t : ℂ) * (exp (θ * I) * w) = z - z₀ by
        ring] at this
    linarith

namespace IsTripleSetting

/-- **The twist of two of the three strips of a picture.**  Let two sets of strip data of three
strands be given, and a round tube of radius `ρ` about the line through `z₀` over the heights
within `δ'` of `y₀`.  Let, over these heights, the strips `i` and `j` of the first data be
straight, with the centres `z₀ + ε h` and `z₀ - ε h` and the band vector `ε w`, let the strips
`i` and `j` of the second data be these strips turned about the line through `z₀` by the angle
of a full twist, and let the strip `l` be the same in both data and outside the tube; let the
data agree over the other heights.  Let bands show the picture of the first data with its part
in a set `S` away from the tube replaced by a set `E`, the strips `i` and `j` being windows of
the bands over the heights of the tube.  Then there are bands which show this picture with the
strips `i` and `j` replaced in the tube by the turn-backs, every window of the given bands away
from the middle part of the tube being a window of the new bands and the cores of the new bands
being the cores of the given bands outside the tube and the centre lines of the turn-backs, and
`[LT] = A⁸ [L] + (A⁶ - A²) [Le]` for the framed links `L`, `LT` of the two data, changed in `S`
in the same way, and the framed link `Le` of the picture with the turn-backs. -/
theorem exists_twist_of_picture (hS : IsTripleSetting c c' Z O b s w δ) (R : Type*)
    [CommRing R] (A : Rˣ) (hA₁ : IsUnit ((A : R) ^ 4 - 1)) (hA₂ : IsUnit ((A : R) ^ 4 + 1))
    (hD' : IsTripleData s δ q' φ') {S E : Set (EuclideanSpace ℝ (Fin 3))} {i j l : Fin 3}
    (hijl : ∀ k : Fin 3, k = i ∨ k = j ∨ k = l) {y₀ : ℝ} {z₀ ε : ℂ} (hε : ‖ε‖ = 1)
    {h a' μ δ' ρ : ℝ} (hES : E ⊆ S)
    (hST : Disjoint S (ctube (Icc (y₀ - δ') (y₀ + δ')) z₀ ρ))
    (hEC : E ⊆ cyl (Icc (-δ) δ) (16 * s)) {n₁ : ℕ} {b₁ : Fin n₁ → ℝ × ℝ → U}
    (hpic : IsPicture (𝓡 3) c (cyl (Icc (-δ) δ) (16 * s)) O b₁ ((triPic w δ q φ \ S) ∪ E))
    (hwi : HasWindow c b₁ (y₀ - δ') (y₀ + δ') (q i) fun y => exp (φ i y * I) * w)
    (hwj : HasWindow c b₁ (y₀ - δ') (y₀ + δ') (q j) fun y => exp (φ j y * I) * w)
    {L LT : FramedLink (𝓡 3) U} (hL : (L : Set U) = O ∪ c '' ((triPic w δ q φ \ S) ∪ E))
    (hLT : (LT : Set U) = O ∪ c '' ((triPic w δ q' φ' \ S) ∪ E))
    (hwh : w < h) (hρ : h + w < ρ) (ha' : 0 < a') (haδ' : a' < δ')
    (hμ : 0 < μ) (hμw : μ ≤ 2 * w) (hμh : 40 * μ ≤ h) (hμδ : 35 * μ ≤ δ')
    (hJ' : Icc (y₀ - δ') (y₀ + δ') ⊆ Icc (-δ) δ) (hz : ‖z₀‖ + ρ ≤ 16 * s)
    (hi : ∀ y ∈ Icc (y₀ - δ') (y₀ + δ'), q i y = z₀ + ε * h ∧ exp (φ i y * I) = ε)
    (hj : ∀ y ∈ Icc (y₀ - δ') (y₀ + δ'), q j y = z₀ - ε * h ∧ exp (φ j y * I) = ε)
    (hl : ∀ y ∈ Icc (y₀ - δ') (y₀ + δ'), ρ + w < ‖q l y - z₀‖)
    (hi' : ∀ y ∈ Icc (y₀ - δ') (y₀ + δ'),
      q' i y = z₀ + ε * (exp (Surface.twistAngle a' (y - y₀) * I) * h) ∧
        exp (φ' i y * I) = ε * exp (Surface.twistAngle a' (y - y₀) * I))
    (hj' : ∀ y ∈ Icc (y₀ - δ') (y₀ + δ'),
      q' j y = z₀ - ε * (exp (Surface.twistAngle a' (y - y₀) * I) * h) ∧
        exp (φ' j y * I) = ε * exp (Surface.twistAngle a' (y - y₀) * I))
    (hl' : ∀ y ∈ Icc (y₀ - δ') (y₀ + δ'), q l y = q' l y ∧ exp (φ l y * I) = exp (φ' l y * I))
    (hout : ∀ k y, y ∉ Icc (y₀ - δ') (y₀ + δ') →
      q k y = q' k y ∧ exp (φ k y * I) = exp (φ' k y * I)) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → U),
      IsPicture (𝓡 3) c (cyl (Icc (-δ) δ) (16 * s)) O b'
        ((((triPic w δ q φ \ S) ∪ E) \ ctube (Icc (y₀ - δ') (y₀ + δ')) z₀ ρ) ∪
          aff y₀ z₀ ε '' TwoStrand.turnBacks h w μ δ') ∧
      (∀ (y₁ y₂ : ℝ) (q₀ d₀ : ℝ → ℂ), y₁ ≤ y₂ → HasWindow c b₁ y₁ y₂ q₀ d₀ →
        (∀ y ∈ Icc y₁ y₂, ∀ t ∈ Icc (-1 : ℝ) 1,
          pt y (q₀ y + t * d₀ y) ∈ cyl (Icc (-δ) δ) (16 * s) ∧
          pt y (q₀ y + t * d₀ y) ∉ ctube (Icc (y₀ - 34 * μ) (y₀ + 34 * μ)) z₀ ρ) →
        HasWindow c b' y₁ y₂ q₀ d₀) ∧
      (∀ x : U, (∃ i t, b' i (t, 0) = x) ↔
        ((∃ i t, b₁ i (t, 0) = x) ∧ x ∉ c '' ctube (Icc (y₀ - δ') (y₀ + δ')) z₀ ρ) ∨
          x ∈ c '' (aff y₀ z₀ ε '' TwoStrand.turnBackCores h μ δ')) ∧
      ∀ Le : FramedLink (𝓡 3) U,
        (Le : Set U) = O ∪ c '' ((((triPic w δ q φ \ S) ∪ E) \
            ctube (Icc (y₀ - δ') (y₀ + δ')) z₀ ρ) ∪
          aff y₀ z₀ ε '' TwoStrand.turnBacks h w μ δ') →
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A LT =
          ((A ^ 8 : Rˣ) : R) •
              SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L +
            (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) •
              SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A Le := by
  have hw := hS.w_pos
  have hws := hS.w_le
  have hs := hS.s_pos
  have hh : 0 < h := by linarith
  have hδ' : 0 < δ' := by linarith
  have hPTC : (triPic w δ q' φ' \ S) ∪ E ⊆ cyl (Icc (-δ) δ) (16 * s) :=
    union_subset (sdiff_subset.trans (triPic_subset_cyl hw.le (by linarith) hD'.norm_le)) hEC
  have hT : ctube (Icc (y₀ - δ') (y₀ + δ')) z₀ ρ ⊆ cyl (Icc (-δ) δ) (16 * s) :=
    ctube_subset_cyl hJ' hz
  have hTs := ctube_subset_slab (Icc (y₀ - δ') (y₀ + δ')) z₀ ρ
  have hnh : ∀ x : ℂ, ‖x‖ = 1 → ‖ε * (x * h)‖ = h := fun x hx => by
    rw [norm_mul, norm_mul, hε, hx, one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hh]
  have hnh1 : ‖ε * h‖ = h := by
    have := hnh 1 norm_one
    rwa [one_mul] at this
  have hin_i : ∀ y ∈ Icc (y₀ - δ') (y₀ + δ'), ‖q i y - z₀‖ + w ≤ ρ := fun y hy => by
    rw [(hi y hy).1, add_sub_cancel_left, hnh1]
    linarith
  have hin_j : ∀ y ∈ Icc (y₀ - δ') (y₀ + δ'), ‖q j y - z₀‖ + w ≤ ρ := fun y hy => by
    rw [(hj y hy).1, sub_sub_cancel_left, norm_neg, hnh1]
    linarith
  have hin_i' : ∀ y ∈ Icc (y₀ - δ') (y₀ + δ'), ‖q' i y - z₀‖ + w ≤ ρ := fun y hy => by
    rw [(hi' y hy).1, add_sub_cancel_left, hnh _ (norm_exp_mul_I _)]
    linarith
  have hin_j' : ∀ y ∈ Icc (y₀ - δ') (y₀ + δ'), ‖q' j y - z₀‖ + w ≤ ρ := fun y hy => by
    rw [(hj' y hy).1, sub_sub_cancel_left, norm_neg, hnh _ (norm_exp_mul_I _)]
    linarith
  have hwin₁ : HasWindow c b₁ (y₀ - δ') (y₀ + δ') (fun _ => z₀ + ε * h) fun _ => ε * w :=
    hwi.congr (by linarith) (fun y hy => (hi y hy).1) fun y hy => by rw [(hi y hy).2]
  have hwin₂ : HasWindow c b₁ (y₀ - δ') (y₀ + δ') (fun _ => z₀ - ε * h) fun _ => ε * w :=
    hwj.congr (by linarith) (fun y hy => (hj y hy).1) fun y hy => by rw [(hj y hy).2]
  -- the part of the changed pictures in the tube and outside the tube
  have hcap : ∀ Q : Set (EuclideanSpace ℝ (Fin 3)),
      ((Q \ S) ∪ E) ∩ ctube (Icc (y₀ - δ') (y₀ + δ')) z₀ ρ =
        Q ∩ ctube (Icc (y₀ - δ') (y₀ + δ')) z₀ ρ := by
    intro Q
    ext p
    constructor
    · rintro ⟨⟨hp, -⟩ | hp, hpT⟩
      · exact ⟨hp, hpT⟩
      · exact absurd hpT (Set.disjoint_left.1 hST (hES hp))
    · rintro ⟨hp, hpT⟩
      exact ⟨Or.inl ⟨hp, fun hpS => Set.disjoint_left.1 hST hpS hpT⟩, hpT⟩
  have hdiff : ∀ Q : Set (EuclideanSpace ℝ (Fin 3)),
      ((Q \ S) ∪ E) \ ctube (Icc (y₀ - δ') (y₀ + δ')) z₀ ρ =
        ((Q \ ctube (Icc (y₀ - δ') (y₀ + δ')) z₀ ρ) \ S) ∪ E := by
    intro Q
    ext p
    constructor
    · rintro ⟨⟨hp, hpS⟩ | hp, hpT⟩
      · exact Or.inl ⟨⟨hp, hpT⟩, hpS⟩
      · exact Or.inr hp
    · rintro (⟨⟨hp, hpT⟩, hpS⟩ | hp)
      · exact ⟨Or.inl ⟨hp, hpS⟩, hpT⟩
      · exact ⟨Or.inr hp, fun hpT => Set.disjoint_left.1 hST (hES hp) hpT⟩
  have hP := triPic_inter_eq (φ := φ) hJ' hTs hijl (Q₁ := fun _ => z₀ + ε * h)
    (D₁ := fun _ => ε * w) (Q₂ := fun _ => z₀ - ε * h) (D₂ := fun _ => ε * w)
    (fun y hy => ⟨(hi y hy).1, by rw [(hi y hy).2]⟩)
    (fun y hy => ⟨(hj y hy).1, by rw [(hj y hy).2]⟩)
    (strip_inter_slab_subset_ctube hw.le hin_i) (strip_inter_slab_subset_ctube hw.le hin_j)
    (disjoint_strip_ctube hw.le hl)
  have hPT := triPic_inter_eq (φ := φ') hJ' hTs hijl
    (Q₁ := fun y => z₀ + ε * (exp (Surface.twistAngle a' (y - y₀) * I) * h))
    (D₁ := fun y => ε * (exp (Surface.twistAngle a' (y - y₀) * I) * w))
    (Q₂ := fun y => z₀ - ε * (exp (Surface.twistAngle a' (y - y₀) * I) * h))
    (D₂ := fun y => ε * (exp (Surface.twistAngle a' (y - y₀) * I) * w))
    (fun y hy => ⟨(hi' y hy).1, by rw [(hi' y hy).2, mul_assoc]⟩)
    (fun y hy => ⟨(hj' y hy).1, by rw [(hj' y hy).2, mul_assoc]⟩)
    (strip_inter_slab_subset_ctube hw.le hin_i') (strip_inter_slab_subset_ctube hw.le hin_j')
    (disjoint_strip_ctube hw.le fun y hy => by rw [← (hl' y hy).1]; exact hl y hy)
  have hout' : triPic w δ q φ \ ctube (Icc (y₀ - δ') (y₀ + δ')) z₀ ρ =
      triPic w δ q' φ' \ ctube (Icc (y₀ - δ') (y₀ + δ')) z₀ ρ := by
    refine triPic_sdiff_congr (J' := Icc (y₀ - δ') (y₀ + δ')) (fun k => ?_) hout
    rcases hijl k with rfl | rfl | rfl
    · exact Or.inl ⟨strip_inter_slab_subset_ctube hw.le hin_i,
        strip_inter_slab_subset_ctube hw.le hin_i'⟩
    · exact Or.inl ⟨strip_inter_slab_subset_ctube hw.le hin_j,
        strip_inter_slab_subset_ctube hw.le hin_j'⟩
    · exact Or.inr hl'
  exact IsPicture.exists_twistedPair R A hA₁ hA₂ hS.chart hS.det_pos hS.subset hS.disjoint hpic
    hL hLT hPTC hε hw hwh hρ ha' haδ' hμ hμw hμh hμδ hT hwin₁ hwin₂ ((hcap _).trans hP)
    ((hcap _).trans hPT) (by rw [hdiff, hdiff, hout'])

/-- **The twist of two of the three strips.**  Let two sets of strip data of three strands be
given, and a round tube of radius `ρ` about the line through `z₀` over the heights within `δ'`
of `y₀`.  Let, over these heights, the strips `i` and `j` of the first data be straight, with
the centres `z₀ + ε h` and `z₀ - ε h` and the band vector `ε w`, let the strips `i` and `j` of
the second data be these strips turned about the line through `z₀` by the angle of a full twist,
and let the strip `l` be the same in both data and outside the tube; let the data agree over
the other heights.  Then there are bands which show the picture of the first data with the
strips `i` and `j` replaced in the tube by the turn-backs, every strip of the first data away
from the middle part of the tube being a window of the new bands and the cores of the new bands
being the cores of the moved bands of the setting outside the tube and the centre lines of the
turn-backs, and
`[LT] = A⁸ [L] + (A⁶ - A²) [Le]` for the framed links `L`, `LT` of the two data and the framed
link `Le` of this picture. -/
theorem exists_twist (hS : IsTripleSetting c c' Z O b s w δ) (R : Type*) [CommRing R] (A : Rˣ)
    (hA₁ : IsUnit ((A : R) ^ 4 - 1)) (hA₂ : IsUnit ((A : R) ^ 4 + 1))
    (hD : IsTripleData s δ q φ) (hD' : IsTripleData s δ q' φ') {L LT : FramedLink (𝓡 3) U}
    (hL : (L : Set U) = O ∪ c '' triPic w δ q φ)
    (hLT : (LT : Set U) = O ∪ c '' triPic w δ q' φ') {i j l : Fin 3}
    (hijl : ∀ k : Fin 3, k = i ∨ k = j ∨ k = l) {y₀ : ℝ} {z₀ ε : ℂ} (hε : ‖ε‖ = 1)
    {h a' μ δ' ρ : ℝ} (hwh : w < h) (hρ : h + w < ρ) (ha' : 0 < a') (haδ' : a' < δ')
    (hμ : 0 < μ) (hμw : μ ≤ 2 * w) (hμh : 40 * μ ≤ h) (hμδ : 35 * μ ≤ δ')
    (hJ' : Icc (y₀ - δ') (y₀ + δ') ⊆ Icc (-δ) δ) (hz : ‖z₀‖ + ρ ≤ 16 * s)
    (hi : ∀ y ∈ Icc (y₀ - δ') (y₀ + δ'), q i y = z₀ + ε * h ∧ exp (φ i y * I) = ε)
    (hj : ∀ y ∈ Icc (y₀ - δ') (y₀ + δ'), q j y = z₀ - ε * h ∧ exp (φ j y * I) = ε)
    (hl : ∀ y ∈ Icc (y₀ - δ') (y₀ + δ'), ρ + w < ‖q l y - z₀‖)
    (hi' : ∀ y ∈ Icc (y₀ - δ') (y₀ + δ'),
      q' i y = z₀ + ε * (exp (Surface.twistAngle a' (y - y₀) * I) * h) ∧
        exp (φ' i y * I) = ε * exp (Surface.twistAngle a' (y - y₀) * I))
    (hj' : ∀ y ∈ Icc (y₀ - δ') (y₀ + δ'),
      q' j y = z₀ - ε * (exp (Surface.twistAngle a' (y - y₀) * I) * h) ∧
        exp (φ' j y * I) = ε * exp (Surface.twistAngle a' (y - y₀) * I))
    (hl' : ∀ y ∈ Icc (y₀ - δ') (y₀ + δ'), q l y = q' l y ∧ exp (φ l y * I) = exp (φ' l y * I))
    (hout : ∀ k y, y ∉ Icc (y₀ - δ') (y₀ + δ') →
      q k y = q' k y ∧ exp (φ k y * I) = exp (φ' k y * I)) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → U),
      IsPicture (𝓡 3) c (cyl (Icc (-δ) δ) (16 * s)) O b'
        ((triPic w δ q φ \ ctube (Icc (y₀ - δ') (y₀ + δ')) z₀ ρ) ∪
          aff y₀ z₀ ε '' TwoStrand.turnBacks h w μ δ') ∧
      (∀ (k : Fin 3) (y₁ y₂ : ℝ), -δ ≤ y₁ → y₁ < y₂ → y₂ ≤ δ →
        (∀ y ∈ Icc y₁ y₂, y ∉ Icc (y₀ - 34 * μ) (y₀ + 34 * μ) ∨
          ρ + w < ‖q k y - z₀‖) →
        HasWindow c b' y₁ y₂ (q k) fun y => exp (φ k y * I) * w) ∧
      (∀ x : U, (∃ i t, b' i (t, 0) = x) ↔
        ((∃ i t, chartMap c c' Z (stripMap (s / 6) (s / 3) (fun k _ => pos s k) q φ)
            (b i (t, 0)) = x) ∧ x ∉ c '' ctube (Icc (y₀ - δ') (y₀ + δ')) z₀ ρ) ∨
          x ∈ c '' (aff y₀ z₀ ε '' TwoStrand.turnBackCores h μ δ')) ∧
      ∀ Le : FramedLink (𝓡 3) U,
        (Le : Set U) = O ∪ c '' ((triPic w δ q φ \ ctube (Icc (y₀ - δ') (y₀ + δ')) z₀ ρ) ∪
          aff y₀ z₀ ε '' TwoStrand.turnBacks h w μ δ') →
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A LT =
          ((A ^ 8 : Rˣ) : R) •
              SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L +
            (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) •
              SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A Le := by
  obtain ⟨hpic, hwin⟩ := hS.isPicture_move hD
  have hw := hS.w_pos
  have hws := hS.w_le
  have hδ' : 0 < δ' := by linarith
  have hlo : -δ ≤ y₀ - δ' := (hJ' (left_mem_Icc.2 (by linarith))).1
  have hhi : y₀ + δ' ≤ δ := (hJ' (right_mem_Icc.2 (by linarith))).2
  have he : ∀ Q : Set (EuclideanSpace ℝ (Fin 3)), (Q \ ∅) ∪ ∅ = Q := fun Q => by
    rw [sdiff_empty, union_empty]
  obtain ⟨n', b', hpic', hpers, hcores, hrel⟩ := hS.exists_twist_of_picture R A hA₁ hA₂ hD'
    (S := ∅) (E := ∅) hijl hε subset_rfl (empty_disjoint _) (empty_subset _)
    (hpic.congr (he _).symm) ((hwin i).mono hlo (by linarith) hhi)
    ((hwin j).mono hlo (by linarith) hhi) (hL.trans (by rw [he])) (hLT.trans (by rw [he]))
    hwh hρ ha' haδ' hμ hμw hμh hμδ hJ' hz hi hj hl hi' hj' hl' hout
  rw [he] at hpic' hrel
  refine ⟨n', b', hpic', fun k y₁ y₂ h1 h12 h2 hfar => ?_, hcores, hrel⟩
  exact hpers y₁ y₂ _ _ h12.le ((hwin k).mono h1 h12 h2) fun y hy t ht =>
    ⟨hD.pt_mem_cyl hw.le (by linarith) k ⟨h1.trans hy.1, hy.2.trans h2⟩ ht,
      pt_notMem_ctube hw.le (hfar y hy) ht⟩

end IsTripleSetting

end Skein.TripleTwist
