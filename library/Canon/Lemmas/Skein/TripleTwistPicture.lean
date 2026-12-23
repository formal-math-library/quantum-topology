/-
Pictures of three strips in a cylinder of a chart.
-/
import Canon.Lemmas.Skein.StripRoundTube
import Canon.Lemmas.Skein.TripleTwistData
import Canon.Lemmas.Skein.ModuleLift

/-!
# Pictures of three strips

The framed links of the computation of the full twist of three strands are shown, in a
cylinder of a chart, by three strips of half-width `w` with centre lines `q k` and band angles
`φ k` (`Skein.TripleTwist.triPic`).  This file computes the parts of these pictures inside and
outside round tubes and square tubes, and it gives two of the moves of the computation for
such pictures: the isotopy of a family of strip data
(`Skein.TripleTwist.IsTripleSetting.mk_eq_of_family`) and a full turn of one band
(`Skein.TripleTwist.IsTripleSetting.mk_turn`); the framed links of strip data exist by
`Skein.TripleTwist.IsTripleSetting.exists_framedLink`.
-/

open Set Function
open Complex (I exp)
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TripleTwist

open StripTube

/-- The picture of three strips of half-width `w` with the centre lines `q k` and the band
angles `φ k`, over the heights `[-δ, δ]`. -/
def triPic (w δ : ℝ) (q : Fin 3 → ℝ → ℂ) (φ : Fin 3 → ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  (⋃ k, StripTube.strip (q k) fun y => exp (φ k y * I) * w) ∩ slab (Icc (-δ) δ)

variable {w δ : ℝ} {q q' : Fin 3 → ℝ → ℂ} {φ φ' : Fin 3 → ℝ → ℝ}
  {p : EuclideanSpace ℝ (Fin 3)}

/-- A point lies in the picture of three strips exactly when its height lies in `[-δ, δ]` and it
lies in one of the three strips. -/
theorem mem_triPic : p ∈ triPic w δ q φ ↔
    p 0 ∈ Icc (-δ) δ ∧ ∃ k, p ∈ StripTube.strip (q k) fun y => exp (φ k y * I) * w := by
  simp only [triPic, mem_inter_iff, mem_iUnion, mem_slab]
  exact and_comm

/-- A point of a strip of half-width `w` lies within `w` of the centre line. -/
theorem norm_cx_sub_le_of_mem (hw : 0 ≤ w) {q₀ : ℝ → ℂ} {φ₀ : ℝ → ℝ}
    (hp : p ∈ StripTube.strip q₀ fun y => exp (φ₀ y * I) * w) : ‖cx p - q₀ (p 0)‖ ≤ w := by
  obtain ⟨t, ht, htp⟩ := hp
  rw [htp, add_sub_cancel_left, norm_mul, norm_mul, norm_exp_mul_I, one_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw]
  exact mul_le_of_le_one_left hw ht

/-- Membership in a strip depends only on the centre and on the band vector at the height of
the point. -/
theorem mem_strip_of_eq {q₀ q₁ : ℝ → ℂ} {φ₀ φ₁ : ℝ → ℝ} (hq : q₀ (p 0) = q₁ (p 0))
    (hφ : exp (φ₀ (p 0) * I) = exp (φ₁ (p 0) * I))
    (hp : p ∈ StripTube.strip q₀ fun y => exp (φ₀ y * I) * w) :
    p ∈ StripTube.strip q₁ fun y => exp (φ₁ y * I) * w := by
  obtain ⟨t, ht, htp⟩ := hp
  beta_reduce at htp
  exact ⟨t, ht, by beta_reduce; rw [htp, hq, hφ]⟩

/-- The pictures of three strips lie in the cylinder of radius `16 s`. -/
theorem triPic_subset_cyl {s : ℝ} (hw : 0 ≤ w) (hws : w ≤ s) (hq : ∀ k y, ‖q k y‖ ≤ 15 * s) :
    triPic w δ q φ ⊆ cyl (Icc (-δ) δ) (16 * s) := by
  intro p hp
  obtain ⟨hJ, k, hk⟩ := mem_triPic.1 hp
  refine ⟨hJ, ?_⟩
  have h1 := norm_cx_sub_le_of_mem hw hk
  have h2 : ‖cx p‖ ≤ ‖cx p - q k (p 0)‖ + ‖q k (p 0)‖ := by
    have := norm_add_le (cx p - q k (p 0)) (q k (p 0))
    rwa [sub_add_cancel] at this
  linarith [hq k (p 0)]

/-- The part of a picture of three strips in a set `T` over the heights `J'` in which two of
the strips lie and which the third strip misses. -/
theorem triPic_inter_eq {J' : Set ℝ} (hJ : J' ⊆ Icc (-δ) δ)
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : T ⊆ slab J') {i j l : Fin 3}
    (hijl : ∀ k : Fin 3, k = i ∨ k = j ∨ k = l) {Q₁ D₁ Q₂ D₂ : ℝ → ℂ}
    (hi : ∀ y ∈ J', q i y = Q₁ y ∧ exp (φ i y * I) * w = D₁ y)
    (hj : ∀ y ∈ J', q j y = Q₂ y ∧ exp (φ j y * I) * w = D₂ y)
    (hi' : (StripTube.strip (q i) fun y => exp (φ i y * I) * w) ∩ slab J' ⊆ T)
    (hj' : (StripTube.strip (q j) fun y => exp (φ j y * I) * w) ∩ slab J' ⊆ T)
    (hl : Disjoint (StripTube.strip (q l) fun y => exp (φ l y * I) * w) T) :
    triPic w δ q φ ∩ T = (StripTube.strip Q₁ D₁ ∪ StripTube.strip Q₂ D₂) ∩ slab J' := by
  have key : ∀ (k : Fin 3) (Q D : ℝ → ℂ),
      (∀ y ∈ J', q k y = Q y ∧ exp (φ k y * I) * w = D y) → ∀ p, p 0 ∈ J' →
      (p ∈ (StripTube.strip (q k) fun y => exp (φ k y * I) * w) ↔ p ∈ StripTube.strip Q D) := by
    intro k Q D h p hp
    constructor
    · rintro ⟨t, ht, htp⟩
      beta_reduce at htp
      exact ⟨t, ht, by rw [htp, (h _ hp).1, (h _ hp).2]⟩
    · rintro ⟨t, ht, htp⟩
      exact ⟨t, ht, by beta_reduce; rw [htp, (h _ hp).1, (h _ hp).2]⟩
  ext p
  constructor
  · rintro ⟨hp, hpT⟩
    obtain ⟨-, k, hk⟩ := mem_triPic.1 hp
    have hJp : p 0 ∈ J' := hT hpT
    rcases hijl k with rfl | rfl | rfl
    · exact ⟨Or.inl ((key _ Q₁ D₁ hi p hJp).1 hk), hJp⟩
    · exact ⟨Or.inr ((key _ Q₂ D₂ hj p hJp).1 hk), hJp⟩
    · exact absurd hpT (Set.disjoint_left.1 hl hk)
  · rintro ⟨hp | hp, hJp⟩
    · have h1 := (key i Q₁ D₁ hi p hJp).2 hp
      exact ⟨mem_triPic.2 ⟨hJ hJp, i, h1⟩, hi' ⟨h1, hJp⟩⟩
    · have h1 := (key j Q₂ D₂ hj p hJp).2 hp
      exact ⟨mem_triPic.2 ⟨hJ hJp, j, h1⟩, hj' ⟨h1, hJp⟩⟩

/-- The part of a picture of three strips outside a set `T` lies in another picture of three
strips, if over the heights `J'` every strip either lies in `T` or is a strip of the other
picture, and the two pictures have the same strips over the other heights. -/
theorem triPic_sdiff_subset {J' : Set ℝ} {T : Set (EuclideanSpace ℝ (Fin 3))}
    (h : ∀ k, ((StripTube.strip (q k) fun y => exp (φ k y * I) * w) ∩ slab J' ⊆ T) ∨
      ∀ y ∈ J', q k y = q' k y ∧ exp (φ k y * I) = exp (φ' k y * I))
    (hout : ∀ k y, y ∉ J' → q k y = q' k y ∧ exp (φ k y * I) = exp (φ' k y * I)) :
    triPic w δ q φ \ T ⊆ triPic w δ q' φ' := by
  rintro p ⟨hp, hpT⟩
  obtain ⟨hJ, k, hk⟩ := mem_triPic.1 hp
  refine mem_triPic.2 ⟨hJ, k, ?_⟩
  by_cases hJ' : p 0 ∈ J'
  · rcases h k with hin | hsame
    · exact absurd (hin ⟨hk, hJ'⟩) hpT
    · exact mem_strip_of_eq (hsame _ hJ').1 (hsame _ hJ').2 hk
  · exact mem_strip_of_eq (hout k _ hJ').1 (hout k _ hJ').2 hk

/-- Two pictures of three strips agree outside a set `T` if over the heights `J'` every strip
either lies in `T` in both pictures or is the same in both pictures, and the two pictures have
the same strips over the other heights. -/
theorem triPic_sdiff_congr {J' : Set ℝ} {T : Set (EuclideanSpace ℝ (Fin 3))}
    (h : ∀ k, (((StripTube.strip (q k) fun y => exp (φ k y * I) * w) ∩ slab J' ⊆ T) ∧
        ((StripTube.strip (q' k) fun y => exp (φ' k y * I) * w) ∩ slab J' ⊆ T)) ∨
      ∀ y ∈ J', q k y = q' k y ∧ exp (φ k y * I) = exp (φ' k y * I))
    (hout : ∀ k y, y ∉ J' → q k y = q' k y ∧ exp (φ k y * I) = exp (φ' k y * I)) :
    triPic w δ q φ \ T = triPic w δ q' φ' \ T := by
  refine Subset.antisymm (fun p hp => ⟨triPic_sdiff_subset (J' := J') (fun k => ?_) hout hp, hp.2⟩)
    fun p hp => ⟨triPic_sdiff_subset (J' := J') (fun k => ?_) (fun k y hy => ?_) hp, hp.2⟩
  · exact (h k).imp (fun h1 => h1.1) id
  · exact (h k).imp (fun h1 => h1.2) fun h1 y hy => ⟨(h1 y hy).1.symm, (h1 y hy).2.symm⟩
  · exact ⟨(hout k y hy).1.symm, (hout k y hy).2.symm⟩

/-- A strip within a round tube over the heights of the tube. -/
theorem strip_inter_slab_subset_ctube (hw : 0 ≤ w) {q₀ : ℝ → ℂ} {φ₀ : ℝ → ℝ} {J' : Set ℝ}
    {m : ℂ} {ρ : ℝ} (h : ∀ y ∈ J', ‖q₀ y - m‖ + w ≤ ρ) :
    (StripTube.strip q₀ fun y => exp (φ₀ y * I) * w) ∩ slab J' ⊆ ctube J' m ρ := by
  rintro p ⟨hp, hJ⟩
  refine ⟨hJ, ?_⟩
  have h1 := norm_cx_sub_le_of_mem hw hp
  have h2 : ‖cx p - m‖ ≤ ‖cx p - q₀ (p 0)‖ + ‖q₀ (p 0) - m‖ := by
    have := norm_add_le (cx p - q₀ (p 0)) (q₀ (p 0) - m)
    rwa [sub_add_sub_cancel] at this
  linarith [h _ hJ]

/-- A strip away from a round tube over the heights of the tube. -/
theorem disjoint_strip_ctube (hw : 0 ≤ w) {q₀ : ℝ → ℂ} {φ₀ : ℝ → ℝ} {J' : Set ℝ} {m : ℂ}
    {ρ : ℝ} (h : ∀ y ∈ J', ρ + w < ‖q₀ y - m‖) :
    Disjoint (StripTube.strip q₀ fun y => exp (φ₀ y * I) * w) (ctube J' m ρ) := by
  rw [Set.disjoint_left]
  rintro p hp ⟨hJ, hpm⟩
  have h1 := norm_cx_sub_le_of_mem hw hp
  have h2 : ‖q₀ (p 0) - m‖ ≤ ‖cx p - m‖ + ‖cx p - q₀ (p 0)‖ := by
    have := norm_sub_le (cx p - m) (cx p - q₀ (p 0))
    rwa [sub_sub_sub_cancel_left] at this
  linarith [h _ hJ]

/-- A strip about the line through `z` whose half-width vectors are not longer than `d₀` lies
in the square tube about the line with the half-width vector `d₀`. -/
theorem strip_inter_slab_subset_sqTube {q₀ d : ℝ → ℂ} {y₀ y₁ : ℝ} {z d₀ : ℂ} (hd₀ : d₀ ≠ 0)
    (h : ∀ y ∈ Icc y₀ y₁, q₀ y = z) (hd : ∀ y ∈ Icc y₀ y₁, ‖d y‖ ≤ ‖d₀‖) :
    StripTube.strip q₀ d ∩ slab (Icc y₀ y₁) ⊆ sqTube y₀ y₁ z d₀ := by
  rintro p ⟨⟨t, ht, htp⟩, hJ⟩
  have h1 : ‖(t : ℂ) * (d (p 0) / d₀)‖ ≤ 1 := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖d (p 0)‖ / ‖d₀‖ ≤ 1 := (div_le_one (norm_pos_iff.2 hd₀)).2 (hd _ hJ)
    calc |t| * (‖d (p 0)‖ / ‖d₀‖) ≤ 1 * 1 :=
          mul_le_mul ht h2 (div_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = 1 := one_mul 1
  refine ⟨hJ, t * (d (p 0) / d₀), ?_, ?_, ?_⟩
  · exact ((Complex.abs_re_le_norm _).trans h1).trans (by norm_num)
  · exact ((Complex.abs_im_le_norm _).trans h1).trans (by norm_num)
  · rw [htp, h _ hJ]
    field_simp

/-- A strip whose centre line is farther than `18 w` from the line through `z` misses the
square tube about the line. -/
theorem disjoint_strip_sqTube (hw : 0 ≤ w) {q₀ : ℝ → ℂ} {φ₀ : ℝ → ℝ} {y₀ y₁ : ℝ} {z : ℂ}
    (h : ∀ y ∈ Icc y₀ y₁, 18 * w < ‖q₀ y - z‖) :
    Disjoint (StripTube.strip q₀ fun y => exp (φ₀ y * I) * w) (sqTube y₀ y₁ z w) := by
  rw [Set.disjoint_left]
  intro p hp hpT
  obtain ⟨hJ, hpz⟩ := sqTube_subset y₀ y₁ z w hpT
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw] at hpz
  have h1 := norm_cx_sub_le_of_mem hw hp
  have h2 : ‖q₀ (p 0) - z‖ ≤ ‖cx p - z‖ + ‖cx p - q₀ (p 0)‖ := by
    have := norm_sub_le (cx p - z) (cx p - q₀ (p 0))
    rwa [sub_sub_sub_cancel_left] at this
  linarith [h _ hJ]

/-- The part of a picture of three strips in a set `T` over the heights `J'` in which one of
the strips lies and which the other strips miss. -/
theorem triPic_inter_eq_single {J' : Set ℝ} (hJ : J' ⊆ Icc (-δ) δ)
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : T ⊆ slab J') {k : Fin 3} {Q D : ℝ → ℂ}
    (hk : ∀ y ∈ J', q k y = Q y ∧ exp (φ k y * I) * w = D y)
    (hk' : (StripTube.strip (q k) fun y => exp (φ k y * I) * w) ∩ slab J' ⊆ T)
    (hother : ∀ j, j ≠ k → Disjoint (StripTube.strip (q j) fun y => exp (φ j y * I) * w) T) :
    triPic w δ q φ ∩ T = StripTube.strip Q D ∩ slab J' := by
  ext p
  constructor
  · rintro ⟨hp, hpT⟩
    obtain ⟨-, j, hj⟩ := mem_triPic.1 hp
    have hJp : p 0 ∈ J' := hT hpT
    by_cases hjk : j = k
    · subst hjk
      obtain ⟨t, ht, htp⟩ := hj
      beta_reduce at htp
      exact ⟨⟨t, ht, by rw [htp, (hk _ hJp).1, (hk _ hJp).2]⟩, hJp⟩
    · exact absurd hpT (Set.disjoint_left.1 (hother j hjk) hj)
  · rintro ⟨⟨t, ht, htp⟩, hJp⟩
    have h1 : p ∈ StripTube.strip (q k) fun y => exp (φ k y * I) * w :=
      ⟨t, ht, by beta_reduce; rw [htp, (hk _ hJp).1, (hk _ hJp).2]⟩
    exact ⟨mem_triPic.2 ⟨hJ hJp, k, h1⟩, hk' ⟨h1, hJp⟩⟩

/-- The part of a picture of three strips outside a set in which two of the strips lie and
which the third strip misses. -/
theorem triPic_sdiff_eq {T : Set (EuclideanSpace ℝ (Fin 3))} {i j l : Fin 3}
    (hijl : ∀ k : Fin 3, k = i ∨ k = j ∨ k = l)
    (hi : (StripTube.strip (q i) fun y => exp (φ i y * I) * w) ∩ slab (Icc (-δ) δ) ⊆ T)
    (hj : (StripTube.strip (q j) fun y => exp (φ j y * I) * w) ∩ slab (Icc (-δ) δ) ⊆ T)
    (hl : Disjoint (StripTube.strip (q l) fun y => exp (φ l y * I) * w) T) :
    triPic w δ q φ \ T =
      (StripTube.strip (q l) fun y => exp (φ l y * I) * w) ∩ slab (Icc (-δ) δ) := by
  ext p
  constructor
  · rintro ⟨hp, hpT⟩
    obtain ⟨hJ, k, hk⟩ := mem_triPic.1 hp
    rcases hijl k with rfl | rfl | rfl
    · exact absurd (hi ⟨hk, hJ⟩) hpT
    · exact absurd (hj ⟨hk, hJ⟩) hpT
    · exact ⟨hk, hJ⟩
  · rintro ⟨hp, hJ⟩
    exact ⟨mem_triPic.2 ⟨hJ, l, hp⟩, Set.disjoint_left.1 hl hp⟩

/-- The part in a set `T` over the heights `J'` of a picture which consists of one strip lying
in `T` and of a set disjoint from `T`. -/
theorem union_strip_inter_eq {E T : Set (EuclideanSpace ℝ (Fin 3))} {J J' : Set ℝ}
    (hJ : J' ⊆ J) (hT : T ⊆ slab J') (hET : Disjoint E T) {q₀ d Q D : ℝ → ℂ}
    (hk : ∀ y ∈ J', q₀ y = Q y ∧ d y = D y) (hin : StripTube.strip q₀ d ∩ slab J' ⊆ T) :
    (E ∪ StripTube.strip q₀ d ∩ slab J) ∩ T = StripTube.strip Q D ∩ slab J' := by
  have hcongr : StripTube.strip q₀ d ∩ slab J' = StripTube.strip Q D ∩ slab J' :=
    strip_inter_slab_congr (fun y hy => (hk y hy).1) fun y hy => Or.inl (hk y hy).2
  rw [← hcongr]
  ext p
  constructor
  · rintro ⟨hp | ⟨hp, -⟩, hpT⟩
    · exact absurd hpT (Set.disjoint_left.1 hET hp)
    · exact ⟨hp, hT hpT⟩
  · rintro ⟨hp, hJp⟩
    exact ⟨Or.inr ⟨hp, hJ hJp⟩, hin ⟨hp, hJp⟩⟩

/-- Two pictures which consist of one strip and of the same set disjoint from `T` agree outside
`T` if over the heights `J'` the strips lie in `T` and over the other heights they agree. -/
theorem union_strip_sdiff_congr {E T : Set (EuclideanSpace ℝ (Fin 3))} {J J' : Set ℝ}
    {q₀ d q₁ d₁ : ℝ → ℂ} (hin : StripTube.strip q₀ d ∩ slab J' ⊆ T)
    (hin' : StripTube.strip q₁ d₁ ∩ slab J' ⊆ T)
    (hout : ∀ y, y ∉ J' → q₀ y = q₁ y ∧ d y = d₁ y) :
    (E ∪ StripTube.strip q₀ d ∩ slab J) \ T = (E ∪ StripTube.strip q₁ d₁ ∩ slab J) \ T := by
  have key : ∀ (q₂ d₂ q₃ d₃ : ℝ → ℂ), StripTube.strip q₂ d₂ ∩ slab J' ⊆ T →
      (∀ y, y ∉ J' → q₂ y = q₃ y ∧ d₂ y = d₃ y) →
      (E ∪ StripTube.strip q₂ d₂ ∩ slab J) \ T ⊆ (E ∪ StripTube.strip q₃ d₃ ∩ slab J) \ T := by
    rintro q₂ d₂ q₃ d₃ h2 h23 p ⟨hp | ⟨⟨t, ht, htp⟩, hJp⟩, hpT⟩
    · exact ⟨Or.inl hp, hpT⟩
    · have hJ' : p 0 ∉ J' := fun hJ' => hpT (h2 ⟨⟨t, ht, htp⟩, hJ'⟩)
      exact ⟨Or.inr ⟨⟨t, ht, by rw [htp, (h23 _ hJ').1, (h23 _ hJ').2]⟩, hJp⟩, hpT⟩
  exact Subset.antisymm (key _ _ _ _ hin hout)
    (key _ _ _ _ hin' fun y hy => ⟨(hout y hy).1.symm, (hout y hy).2.symm⟩)

/-- A point of the segment of half-width `w` in the direction `exp (θ i)` lies within `w` of its
midpoint. -/
theorem norm_ofReal_mul_exp_mul_le (hw : 0 ≤ w) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (θ : ℝ) :
    ‖(t : ℂ) * (exp (θ * I) * w)‖ ≤ w := by
  rw [norm_mul, norm_mul, norm_exp_mul_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw]
  exact mul_le_of_le_one_left hw (abs_le.2 ht)

/-- The static triple has pairwise distances at least `5 s`. -/
theorem le_norm_pos_sub_pos {s : ℝ} (hs : 0 ≤ s) {i j : Fin 3} (hij : i ≠ j) :
    5 * s ≤ ‖pos s i - pos s j‖ := by
  have h01 := norm_outPos_sub_farPos hs
  have h02 := norm_outPos_sub_innPos hs
  have h12 := norm_farPos_sub_innPos hs
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · rw [show pos s ⟨0, by norm_num⟩ - pos s ⟨1, by norm_num⟩ = outPos s - farPos s from rfl]
    linarith
  · rw [show pos s ⟨0, by norm_num⟩ - pos s ⟨2, by norm_num⟩ = outPos s - innPos s from rfl]
    linarith
  · rw [show pos s ⟨1, by norm_num⟩ - pos s ⟨0, by norm_num⟩ = farPos s - outPos s from rfl,
      norm_sub_rev]
    linarith
  · exact absurd rfl hij
  · rw [show pos s ⟨1, by norm_num⟩ - pos s ⟨2, by norm_num⟩ = farPos s - innPos s from rfl]
    linarith
  · rw [show pos s ⟨2, by norm_num⟩ - pos s ⟨0, by norm_num⟩ = innPos s - outPos s from rfl,
      norm_sub_rev]
    linarith
  · rw [show pos s ⟨2, by norm_num⟩ - pos s ⟨1, by norm_num⟩ = innPos s - farPos s from rfl,
      norm_sub_rev]
    linarith
  · exact absurd rfl hij

/-- Strip data of three strands are the data of a strip move of the static triple. -/
theorem IsTripleData.isStripMove {s : ℝ} (hD : IsTripleData s δ q φ) (hs : 0 < s) (hw : 0 < w)
    (hws : 8 * w ≤ s) :
    IsStripMove (Icc (-δ) δ) (16 * s) (s / 6) (s / 3) (fun k _ => pos s k)
      (fun _ _ => (w : ℂ)) q φ where
  pos := by positivity
  lt := by linarith
  width := fun i y _ => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
    linarith
  sep₀ := fun i j hij y _ => by
    have := le_norm_pos_sub_pos hs.le hij
    linarith
  inside₀ := fun i y _ => by
    have := norm_pos_le hs.le i
    linarith
  ends := fun i y hy => hD.ends i y hy
  inside := fun i y _ => by
    have := hD.norm_le i y
    linarith
  sep := fun i j hij y _ => by
    have := hD.sep i j hij y
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
    linarith

/-! ### The setting -/

variable {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {c : EuclideanSpace ℝ (Fin 3) → U} {c' : U → EuclideanSpace ℝ (Fin 3)}
  {Z : Set (EuclideanSpace ℝ (Fin 3))} {O : Set U} {n : ℕ} {b : Fin n → ℝ × ℝ → U} {s : ℝ}

/-- The setting of the computation of the full twist of three strands: a chart `c` of the open
subset `U` of `ℝ³`, of positive Jacobian determinant, whose domain contains the cylinder of
radius `16 s` over the heights `[-δ, δ]`, and bands `b` which show in this cylinder the static
triple of strips of half-width `w ≤ s / 8`, each strip being a window of a band. -/
structure IsTripleSetting (c : EuclideanSpace ℝ (Fin 3) → U) (c' : U → EuclideanSpace ℝ (Fin 3))
    (Z : Set (EuclideanSpace ℝ (Fin 3))) (O : Set U) (b : Fin n → ℝ × ℝ → U) (s w δ : ℝ) :
    Prop where
  /-- The chart. -/
  chart : IsChartOn (𝓡 3) c c' Z
  /-- The chart has positive Jacobian determinant. -/
  det_pos : ∀ p ∈ Z, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun j =>
    fderiv ℝ (fun q => (c q : EuclideanSpace ℝ (Fin 3))) p (EuclideanSpace.single j (1 : ℝ))
  /-- The cylinder lies in the domain of the chart. -/
  subset : cyl (Icc (-δ) δ) (16 * s) ⊆ Z
  /-- The outside part of the links is outside the image of the cylinder. -/
  disjoint : Disjoint O (c '' cyl (Icc (-δ) δ) (16 * s))
  /-- The scale is positive. -/
  s_pos : 0 < s
  /-- The half-width of the strips is positive. -/
  w_pos : 0 < w
  /-- The strips are thin. -/
  w_le : 8 * w ≤ s
  /-- The cylinder has positive length. -/
  δ_pos : 0 < δ
  /-- The bands show the static triple. -/
  isPicture : IsPicture (𝓡 3) c (cyl (Icc (-δ) δ) (16 * s)) O b
    (triPic w δ (fun k _ => pos s k) fun _ _ => 0)
  /-- The strips of the static triple are windows of the bands. -/
  window : ∀ k, HasWindow c b (-δ) δ (fun _ => pos s k) fun _ => (w : ℂ)

namespace IsTripleSetting

/-- The chart of the setting preserves the orientation. -/
theorem preservesAt (hS : IsTripleSetting c c' Z O b s w δ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ Z) : (Manifold.Orientation.euclidean 3).PreservesAt
      ((Manifold.Orientation.euclidean 3).restrictOpens U) c p := by
  refine preservesAt_restrictOpens_of_comp
    ((hS.chart.contMDiffOn.contMDiffAt (hS.chart.isOpen.mem_nhds hp)).mdifferentiableAt
      (by simp)) ?_
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  exact hS.det_pos p hp

/-- **The framed links of strip data.**  The bands of the setting, moved by the strip move of
strip data of three strands, show the picture of the data, and the strips are windows of the
moved bands. -/
theorem isPicture_move (hS : IsTripleSetting c c' Z O b s w δ) (hD : IsTripleData s δ q φ) :
    IsPicture (𝓡 3) c (cyl (Icc (-δ) δ) (16 * s)) O
        (fun i p => chartMap c c' Z
          (stripMap (s / 6) (s / 3) (fun k _ => pos s k) q φ) (b i p)) (triPic w δ q φ) ∧
      ∀ k, HasWindow c (fun i p => chartMap c c' Z
          (stripMap (s / 6) (s / 3) (fun k _ => pos s k) q φ) (b i p)) (-δ) δ (q k)
        fun y => exp (φ k y * I) * w := by
  have hm := hD.isStripMove hS.s_pos hS.w_pos hS.w_le
  have hstat : triPic w δ (fun k _ => pos s k) (fun _ _ => 0) =
      (⋃ i, StripTube.strip ((fun (k : Fin 3) (_ : ℝ) => pos s k) i)
        ((fun (_ : Fin 3) (_ : ℝ) => (w : ℂ)) i)) ∩ slab (Icc (-δ) δ) := by
    simp [triPic]
  have hsub := hS.isPicture.subset
  have h1 := hS.isPicture.move hS.chart hS.subset hS.disjoint hm subset_rfl
    (fun _ => contDiff_const) hD.contDiff_pos hD.contDiff_angle (Y := ∅)
    (by rw [empty_union, inter_eq_left.2 hsub, hstat]) (fun p hp => absurd hp (notMem_empty p))
    (fun p hp => absurd hp (notMem_empty p))
  refine ⟨h1.congr ?_, fun k => ?_⟩
  · rw [Set.sdiff_eq_empty.2 hsub, empty_union, empty_union]
    rfl
  · exact HasWindow.move hS.chart hm hS.subset (by linarith [hS.δ_pos]) subset_rfl (hS.window k)

end IsTripleSetting

namespace IsTripleSetting

/-- The framed link of strip data of three strands. -/
theorem exists_framedLink (hS : IsTripleSetting c c' Z O b s w δ) (hD : IsTripleData s δ q φ) :
    ∃ L : FramedLink (𝓡 3) U, (L : Set U) = O ∪ c '' triPic w δ q φ :=
  (hS.isPicture_move hD).1.exists_framedLink

/-- **The isotopy of a family of strip data.**  The framed links of the two ends of a smooth
family of strip data of three strands have the same class in the skein module. -/
theorem mk_eq_of_family (hS : IsTripleSetting c c' Z O b s w δ) (R : Type*) [CommRing R]
    (A : Rˣ) {q : ℝ → Fin 3 → ℝ → ℂ} {φ : ℝ → Fin 3 → ℝ → ℝ}
    (hq : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => q p.1 k p.2)
    (hφ : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => φ p.1 k p.2)
    (hD : ∀ u ∈ Icc (0 : ℝ) 1, IsTripleData s δ (q u) (φ u)) {L₀ L₁ : FramedLink (𝓡 3) U}
    (h0 : (L₀ : Set U) = O ∪ c '' triPic w δ (q 0) (φ 0))
    (h1 : (L₁ : Set U) = O ∪ c '' triPic w δ (q 1) (φ 1)) :
    SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L₀ =
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L₁ := by
  have hstat : triPic w δ (fun k _ => pos s k) (fun _ _ => 0) =
      (⋃ i, StripTube.strip ((fun (k : Fin 3) (_ : ℝ) => pos s k) i)
        ((fun (_ : Fin 3) (_ : ℝ) => (w : ℂ)) i)) ∩ slab (Icc (-δ) δ) := by
    simp [triPic]
  have hsub := hS.isPicture.subset
  have hset : ∀ u : ℝ, triPic w δ (q u) (φ u) =
      (triPic w δ (fun k _ => pos s k) (fun _ _ => 0) \ cyl (Icc (-δ) δ) (16 * s)) ∪
        (∅ ∪ (⋃ i, IsStripMove.moved (fun _ _ => (w : ℂ)) (q u) (φ u) i) ∩
          slab (Icc (-δ) δ)) := by
    intro u
    rw [Set.sdiff_eq_empty.2 hsub, empty_union, empty_union]
    rfl
  refine SkeinModule.mk_eq_of_isotopic _ R A (IsPicture.bandIsotopic_move hS.isPicture hS.chart
    hS.subset hS.disjoint subset_rfl (fun _ => contDiff_const) hq hφ
    (fun u hu => (hD u hu).isStripMove hS.s_pos hS.w_pos hS.w_le) (Y := ∅)
    (by rw [empty_union, inter_eq_left.2 hsub, hstat]) (fun p hp => absurd hp (notMem_empty p))
    (fun u _ p hp => absurd hp (notMem_empty p)) ?_ ?_).isotopic
  · rw [h0, hset 0]
  · rw [h1, hset 1]

/-- **A full turn of one band.**  Let strip data of three strands be those of the static triple
over the heights `[-δ, -a]`, the `k`-th band being flat there.  If the `k`-th band makes one
more full turn over these heights, the class of the framed link is multiplied by `-A³`. -/
theorem mk_turn (hS : IsTripleSetting c c' Z O b s w δ) (R : Type*) [CommRing R] (A : Rˣ)
    {a : ℝ} (ha : 0 < a) (haδ : a < δ) (hD : IsTripleData s δ q φ) (k : Fin 3)
    (hq : ∀ j, ∀ y ∈ Icc (-δ) (-a), q j y = pos s j)
    (hφk : ∀ y ∈ Icc (-δ) (-a), exp (φ k y * I) = 1)
    (hφ' : ∀ y, φ' k y = φ k y + angBot a δ y) (hφ'j : ∀ j, j ≠ k → φ' j = φ j)
    {L L' : FramedLink (𝓡 3) U} (hL : (L : Set U) = O ∪ c '' triPic w δ q φ)
    (hL' : (L' : Set U) = O ∪ c '' triPic w δ q φ') :
    SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L' =
      (((-(A ^ 3)) ^ (1 : ℤ) : Rˣ) : R) •
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L := by
  obtain ⟨hpic, hwin⟩ := hS.isPicture_move hD
  have hw := hS.w_pos
  have hws := hS.w_le
  have hs := hS.s_pos
  have hJ : Icc (-δ) (-a) ⊆ Icc (-δ) δ := Icc_subset_Icc le_rfl (by linarith)
  have hbot : ∀ y, y ∉ Icc (-δ) (-a) → exp (angBot a δ y * I) = 1 := by
    intro y hy
    rcases lt_or_ge y (-δ) with h | h
    · rw [angBot_of_le haδ (by linarith)]
      simp
    · have h' : -a < y := not_le.1 fun h2 => hy ⟨h, h2⟩
      rw [angBot_of_ge haδ (by linarith)]
      push_cast
      exact Complex.exp_two_pi_mul_I
  have hother : ∀ (ψ : Fin 3 → ℝ → ℝ) (j : Fin 3), j ≠ k →
      Disjoint (StripTube.strip (q j) fun y => exp (ψ j y * I) * w)
        (sqTube (-δ) (-a) (pos s k) w) := by
    intro ψ j hjk
    refine disjoint_strip_sqTube hw.le fun y hy => ?_
    rw [hq j y hy]
    have := le_norm_pos_sub_pos hs.le hjk
    linarith
  have hin : ∀ ψ : Fin 3 → ℝ → ℝ,
      (StripTube.strip (q k) fun y => exp (ψ k y * I) * w) ∩ slab (Icc (-δ) (-a)) ⊆
        sqTube (-δ) (-a) (pos s k) w :=
    fun ψ => strip_inter_slab_subset_sqTube (Complex.ofReal_ne_zero.2 hw.ne')
      (fun y hy => hq k y hy) fun y _ => by rw [norm_mul, norm_exp_mul_I, one_mul]
  have hT : sqTube (-δ) (-a) (pos s k) w ⊆ cyl (Icc (-δ) δ) (16 * s) := by
    intro p hp
    obtain ⟨hpJ, hpz⟩ := sqTube_subset _ _ _ _ hp
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw] at hpz
    refine ⟨hJ hpJ, ?_⟩
    have h1 : ‖cx p‖ ≤ ‖cx p - pos s k‖ + ‖pos s k‖ := by
      have := norm_add_le (cx p - pos s k) (pos s k)
      rwa [sub_add_cancel] at this
    linarith [norm_pos_le hs.le k]
  have hTs : sqTube (-δ) (-a) (pos s k) w ⊆ slab (Icc (-δ) (-a)) := fun p hp => hp.1
  have hexp' : ∀ y ∈ Icc (-δ) (-a), exp (φ' k y * I) = exp (angBot a δ y * I) := by
    intro y hy
    rw [hφ' y, exp_add_mul_I, hφk y hy, one_mul]
  refine mk_eq_zpow_smul_of_picture_turn _ R A hS.chart (fun p hp => hS.preservesAt hp)
    hS.subset hS.disjoint hpic hL hL'
    (triPic_subset_cyl hw.le (by linarith) hD.norm_le) (by linarith)
    (Complex.ofReal_ne_zero.2 hw.ne') hT
    (((hwin k).mono le_rfl (by linarith) (by linarith)).congr (by linarith)
      (fun y hy => hq k y hy) fun y hy => by rw [hφk y hy, one_mul])
    (triPic_inter_eq_single hJ hTs (fun y hy => ⟨hq k y hy, by rw [hφk y hy, one_mul]⟩)
      (hin φ) (hother φ))
    (contDiff_angBot a δ) (k := 1) (fun y hy => angBot_of_le haδ (by linarith))
    (fun y hy => by rw [angBot_of_ge haδ (by linarith)]; simp)
    (triPic_inter_eq_single hJ hTs (fun y hy => ⟨hq k y hy, by rw [hexp' y hy]⟩)
      (hin φ') (hother φ'))
    (triPic_sdiff_congr (J' := Icc (-δ) (-a)) (fun j => ?_) fun j y hy => ⟨rfl, ?_⟩)
  · by_cases hjk : j = k
    · subst hjk
      exact Or.inl ⟨hin φ, hin φ'⟩
    · exact Or.inr fun y _ => ⟨rfl, by rw [hφ'j j hjk]⟩
  · by_cases hjk : j = k
    · subst hjk
      rw [hφ' y, exp_add_mul_I, hbot y hy, mul_one]
    · rw [hφ'j j hjk]

end IsTripleSetting

end Skein.TripleTwist
