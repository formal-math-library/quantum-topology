/-
Pictures of framed links in a solid cylinder of a chart, and their strips.
-/
import Canon.Lemmas.Skein.StripMoveChart

/-!
# Pictures of framed links in a cylinder of a chart

Fix a chart `c` of a manifold `M` on an open set `Z` of `ℝ³`, a closed subset `C` of `Z`, in
practice a solid cylinder, and a subset `O` of `M` outside `c '' C`.  A family of bands of `M`
*shows the picture* `P ⊆ C` when it sweeps out `O ∪ c '' P` (`Skein.StripTube.IsPicture`).
All the framed links of a local computation are of this kind, with one outside part `O`, so
that they are compared through their pictures, which are subsets of `ℝ³`.

A band *has a window* in a strip over an interval of heights when a lengthwise piece of the
band is the image of the strip, the parameter along the band being an affine function of the
height and the parameter across the band being the parameter across the strip
(`Skein.StripTube.HasWindow`).

Moving the strips of a picture inside a smaller cylinder (`Skein.StripTube.IsPicture.move`)
gives bands which show the moved picture, windows going to windows
(`Skein.StripTube.HasWindow.move`); a smooth family of strip data gives an isotopy of bands
(`Skein.StripTube.IsPicture.bandIsotopic_move`).
-/

open Set Function
open Complex (I exp)
open scoped Manifold ContDiff

noncomputable section

namespace Skein.StripTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {c : EuclideanSpace ℝ (Fin 3) → M} {c' : M → EuclideanSpace ℝ (Fin 3)}
  {Z C P T : Set (EuclideanSpace ℝ (Fin 3))} {O : Set M} {n m : ℕ} {b : Fin n → ℝ × ℝ → M}

/-! ### Sets with a picture -/

omit [TopologicalSpace M] in
/-- The part in the image of `T ⊆ C` of a set with the picture `P`. -/
theorem union_image_inter_image (hinj : InjOn c C) (hO : Disjoint O (c '' C)) (hP : P ⊆ C)
    (hT : T ⊆ C) : (O ∪ c '' P) ∩ c '' T = c '' (P ∩ T) := by
  ext x
  constructor
  · rintro ⟨hx | ⟨p, hp, rfl⟩, ⟨p', hp', hpp⟩⟩
    · exact absurd (hpp ▸ mem_image_of_mem c (hT hp')) (Set.disjoint_left.1 hO hx)
    · rw [hinj (hT hp') (hP hp) hpp] at hp'
      exact ⟨p, ⟨hp, hp'⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hp'⟩, rfl⟩
    exact ⟨Or.inr (mem_image_of_mem c hp), mem_image_of_mem c hp'⟩

omit [TopologicalSpace M] in
/-- The part outside the image of `T ⊆ C` of a set with the picture `P`. -/
theorem union_image_sdiff_image (hinj : InjOn c C) (hO : Disjoint O (c '' C)) (hP : P ⊆ C)
    (hT : T ⊆ C) : (O ∪ c '' P) \ c '' T = O ∪ c '' (P \ T) := by
  ext x
  constructor
  · rintro ⟨hx | ⟨p, hp, rfl⟩, hxT⟩
    · exact Or.inl hx
    · exact Or.inr ⟨p, ⟨hp, fun hpT => hxT (mem_image_of_mem c hpT)⟩, rfl⟩
  · rintro (hx | ⟨p, ⟨hp, hpT⟩, rfl⟩)
    · refine ⟨Or.inl hx, ?_⟩
      rintro ⟨p', hp', rfl⟩
      exact Set.disjoint_left.1 hO hx (mem_image_of_mem c (hT hp'))
    · refine ⟨Or.inr (mem_image_of_mem c hp), ?_⟩
      rintro ⟨p', hp', hpp⟩
      exact hpT (hinj (hT hp') (hP hp) hpp ▸ hp')

variable (IM) in
/-- The bands `b` of `M` show the picture `P ⊆ C` in the chart `c`, with the outside part `O`:
they form a family of bands which sweeps out `O ∪ c '' P`. -/
structure IsPicture (c : EuclideanSpace ℝ (Fin 3) → M) (C : Set (EuclideanSpace ℝ (Fin 3)))
    (O : Set M) (b : Fin n → ℝ × ℝ → M) (P : Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  /-- The bands form a family of bands. -/
  isBandFamily : IsBandFamily IM b
  /-- The bands sweep out the outside part and the image of the picture. -/
  bandSet_eq : bandSet b = O ∪ c '' P
  /-- The picture lies in `C`. -/
  subset : P ⊆ C

/-- The framed link of a picture. -/
theorem IsPicture.exists_framedLink [T2Space M] [IsManifold IM ∞ M] (h : IsPicture IM c C O b P) :
    ∃ L : FramedLink IM M, (L : Set M) = O ∪ c '' P :=
  ⟨⟨bandSet b, n, b, h.isBandFamily, rfl⟩, h.bandSet_eq⟩

/-- The picture of a family of bands is determined by the set it sweeps out. -/
theorem IsPicture.congr {P' : Set (EuclideanSpace ℝ (Fin 3))} (h : IsPicture IM c C O b P)
    (hP : P = P') : IsPicture IM c C O b P' :=
  hP ▸ h

/-! ### Windows -/

/-- The band family `b` has a window in the strip with centre line `q` and half-width vector
`d` over the heights `[y₀, y₁]`: a lengthwise piece of one of the bands is the image of the
strip under `c`, the height being an affine function of the parameter along the band and the
parameter across the band being, up to sign, the parameter across the strip; moreover the
parameters of the band and the parameters (height, position across) of the strip give the same
orientation of the strip (`0 < κ * e`), so that the windows of a band family in strips with
parallel half-width vectors show the same side of their bands. -/
def HasWindow (c : EuclideanSpace ℝ (Fin 3) → M) (b : Fin n → ℝ × ℝ → M) (y₀ y₁ : ℝ)
    (q d : ℝ → ℂ) : Prop :=
  ∃ (ι : Fin n) (α κ e : ℝ), |e| = 1 ∧ 0 < κ * e ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
    b ι (α + κ * x, e * t) =
      c (pt (y₀ + (y₁ - y₀) * x) (q (y₀ + (y₁ - y₀) * x) + t * d (y₀ + (y₁ - y₀) * x)))

omit [TopologicalSpace M] in
/-- A window over an interval of heights restricts to the subintervals. -/
theorem HasWindow.mono {y₀ y₁ y₀' y₁' : ℝ} {q d : ℝ → ℂ} (h : HasWindow c b y₀ y₁ q d)
    (h0 : y₀ ≤ y₀') (h01 : y₀' < y₁') (h1 : y₁' ≤ y₁) : HasWindow c b y₀' y₁' q d := by
  obtain ⟨ι, α, κ, e, he, hκ, hwin⟩ := h
  have hpos : 0 < y₁ - y₀ := by linarith
  refine ⟨ι, α + κ * ((y₀' - y₀) / (y₁ - y₀)), κ * ((y₁' - y₀') / (y₁ - y₀)), e, he, ?_,
    fun x hx t ht => ?_⟩
  · have h2 : 0 < (y₁' - y₀') / (y₁ - y₀) := div_pos (by linarith) hpos
    rw [mul_right_comm]
    exact mul_pos hκ h2
  have hx' : (y₀' - y₀) / (y₁ - y₀) + (y₁' - y₀') / (y₁ - y₀) * x ∈ Icc (0 : ℝ) 1 := by
    constructor
    · have h2 : 0 ≤ (y₀' - y₀) / (y₁ - y₀) := div_nonneg (by linarith) hpos.le
      have h3 : 0 ≤ (y₁' - y₀') / (y₁ - y₀) * x :=
        mul_nonneg (div_nonneg (by linarith) hpos.le) hx.1
      linarith
    · have h2 : (y₀' - y₀) / (y₁ - y₀) + (y₁' - y₀') / (y₁ - y₀) * x =
          (y₀' - y₀ + (y₁' - y₀') * x) / (y₁ - y₀) := by
        field_simp
      rw [h2, div_le_one hpos]
      nlinarith [hx.1, hx.2]
  have h4 := hwin _ hx' t ht
  have h5 : y₀ + (y₁ - y₀) * ((y₀' - y₀) / (y₁ - y₀) + (y₁' - y₀') / (y₁ - y₀) * x) =
      y₀' + (y₁' - y₀') * x := by
    field_simp
    ring
  rw [h5] at h4
  rw [← h4]
  congr 2
  ring

omit [TopologicalSpace M] in
/-- A window depends only on the strip over its heights. -/
theorem HasWindow.congr {y₀ y₁ : ℝ} {q d q' d' : ℝ → ℂ} (h : HasWindow c b y₀ y₁ q d)
    (h01 : y₀ ≤ y₁) (hq : ∀ y ∈ Icc y₀ y₁, q y = q' y) (hd : ∀ y ∈ Icc y₀ y₁, d y = d' y) :
    HasWindow c b y₀ y₁ q' d' := by
  obtain ⟨ι, α, κ, e, he, hκ, hwin⟩ := h
  refine ⟨ι, α, κ, e, he, hκ, fun x hx t ht => ?_⟩
  have hy : y₀ + (y₁ - y₀) * x ∈ Icc y₀ y₁ := by
    constructor
    · nlinarith [hx.1]
    · nlinarith [hx.2]
  rw [hwin x hx t ht, hq _ hy, hd _ hy]

/-! ### Moving the strips of a picture -/

variable {y₀ y₁ R w₁ w₂ : ℝ} {q₀ d₀ q : Fin m → ℝ → ℂ} {φ : Fin m → ℝ → ℝ}
  {Y : Set (EuclideanSpace ℝ (Fin 3))}

/-- The moved strips over `J` lie in the cylinder. -/
theorem IsStripMove.iUnion_moved_inter_slab_subset {J : Set ℝ}
    (h : IsStripMove J R w₁ w₂ q₀ d₀ q φ) :
    (⋃ i, IsStripMove.moved d₀ q φ i) ∩ slab J ⊆ cyl J R := by
  rintro p ⟨hp, hJ⟩
  obtain ⟨i, t, ht, htp⟩ := mem_iUnion.1 hp
  refine ⟨hJ, ?_⟩
  have h1 : ‖(t : ℂ) * (exp (φ i (p 0) * I) * d₀ i (p 0))‖ ≤ w₁ := by
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (h.width i _ hJ).le
  have h2 := norm_add_le (q i (p 0)) ((t : ℂ) * (exp (φ i (p 0) * I) * d₀ i (p 0)))
  rw [htp]
  linarith [h.inside i _ hJ, h.lt]

/-- A point of a moved strip over `J` lies in the cylinder. -/
theorem IsStripMove.not_mem_moved {J : Set ℝ} (h : IsStripMove J R w₁ w₂ q₀ d₀ q φ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ cyl J R) (hJ : p 0 ∈ J) (i : Fin m) :
    p ∉ IsStripMove.moved d₀ q φ i := fun hpi =>
  hp (h.iUnion_moved_inter_slab_subset ⟨mem_iUnion.2 ⟨i, hpi⟩, hJ⟩)

/-- A point over `J` outside the cylinder is far from the centre lines. -/
theorem IsStripMove.lt_norm_sub {J : Set ℝ} (h : IsStripMove J R w₁ w₂ q₀ d₀ q φ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ cyl J R) (hJ : p 0 ∈ J) (i : Fin m) :
    w₂ < ‖cx p - q₀ i (p 0)‖ := by
  have h1 : R < ‖cx p‖ := not_le.1 fun hle => hp ⟨hJ, hle⟩
  have h2 := h.inside₀ i _ hJ
  have h3 : ‖cx p‖ ≤ ‖cx p - q₀ i (p 0)‖ + ‖q₀ i (p 0)‖ := by
    have := norm_add_le (cx p - q₀ i (p 0)) (q₀ i (p 0))
    rwa [sub_add_cancel] at this
  linarith

/-- The sets of the points of the chart outside `C` which the bands meet. -/
theorem IsPicture.inter_image_eq (h : IsPicture IM c C O b P) (hCZ : C ⊆ Z)
    (hO : Disjoint O (c '' C)) :
    bandSet b ∩ c '' Z = c '' ({p | p ∈ Z ∧ p ∉ C ∧ c p ∈ O} ∪ P) := by
  rw [h.bandSet_eq]
  ext x
  constructor
  · rintro ⟨hx | ⟨p, hp, rfl⟩, hxZ⟩
    · obtain ⟨p', hp', rfl⟩ := hxZ
      refine ⟨p', Or.inl ⟨hp', fun hpC => ?_, hx⟩, rfl⟩
      exact Set.disjoint_left.1 hO hx (mem_image_of_mem c hpC)
    · exact ⟨p, Or.inr hp, rfl⟩
  · rintro ⟨p, ⟨hpZ, -, hpO⟩ | hp, rfl⟩
    · exact ⟨Or.inl hpO, mem_image_of_mem c hpZ⟩
    · exact ⟨Or.inr (mem_image_of_mem c hp), mem_image_of_mem c (hCZ (h.subset hp))⟩

/-- **Moving the strips of a picture.**  Let the bands `b` show the picture `P`, which in the
cylinder of radius `R` over the heights `[y₀, y₁]`, inside `C`, consists of the strips
`(q₀ i, d₀ i)` and of a set `Y` away from the tubes about the strips and disjoint from the
moved strips.  Then the bands composed with the chart map of `stripMap` show the picture in
which the strips are replaced by the moved strips. -/
theorem IsPicture.move [T2Space M] (h : IsPicture IM c C O b P) (hc : IsChartOn IM c c' Z)
    (hCZ : C ⊆ Z) (hO : Disjoint O (c '' C))
    (hm : IsStripMove (Icc y₀ y₁) R w₁ w₂ q₀ d₀ q φ) (hcyl : cyl (Icc y₀ y₁) R ⊆ C)
    (hq₀ : ∀ i, ContDiff ℝ ∞ (q₀ i)) (hq : ∀ i, ContDiff ℝ ∞ (q i))
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hP : P ∩ cyl (Icc y₀ y₁) R = Y ∪ (⋃ i, strip (q₀ i) (d₀ i)) ∩ slab (Icc y₀ y₁))
    (hY : ∀ p ∈ Y, ∀ i, w₂ < ‖cx p - q₀ i (p 0)‖)
    (hYq : ∀ p ∈ Y, ∀ i, p ∉ IsStripMove.moved d₀ q φ i) :
    IsPicture IM c C O (fun i p => chartMap c c' Z (stripMap w₁ w₂ q₀ q φ) (b i p))
      ((P \ cyl (Icc y₀ y₁) R) ∪
        (Y ∪ (⋃ i, IsStripMove.moved d₀ q φ i) ∩ slab (Icc y₀ y₁))) := by
  have hYC : Y ⊆ cyl (Icc y₀ y₁) R := fun p hp =>
    (hP ▸ (Or.inl hp : p ∈ Y ∪ (⋃ i, strip (q₀ i) (d₀ i)) ∩ slab (Icc y₀ y₁)) :
      p ∈ P ∩ cyl (Icc y₀ y₁) R).2
  have hPeq : P = (P \ cyl (Icc y₀ y₁) R) ∪
      (Y ∪ (⋃ i, strip (q₀ i) (d₀ i)) ∩ slab (Icc y₀ y₁)) := by
    rw [← hP, sdiff_union_inter]
  -- the picture in the whole chart
  have hX : bandSet b ∩ c '' Z = c '' ((({p | p ∈ Z ∧ p ∉ C ∧ c p ∈ O} ∪
      (P \ cyl (Icc y₀ y₁) R)) ∪ Y) ∪ (⋃ i, strip (q₀ i) (d₀ i)) ∩ slab (Icc y₀ y₁)) := by
    rw [h.inter_image_eq hCZ hO]
    conv_lhs => rw [hPeq]
    simp only [union_assoc]
  have hout : ∀ p ∈ {p | p ∈ Z ∧ p ∉ C ∧ c p ∈ O} ∪ (P \ cyl (Icc y₀ y₁) R),
      p ∉ cyl (Icc y₀ y₁) R := by
    rintro p (⟨-, hpC, -⟩ | ⟨-, hp⟩)
    · exact fun hpc => hpC (hcyl hpc)
    · exact hp
  have key := hm.isBandFamily_chartMap hc (hcyl.trans hCZ) hq₀ hq hφ h.isBandFamily hX
    (by
      rintro p ((⟨hpZ, -, -⟩ | ⟨hp, -⟩) | hp)
      · exact hpZ
      · exact hCZ (h.subset hp)
      · exact hCZ (hcyl (hYC hp)))
    (by
      rintro p (hp | hp) hJ i
      · exact hm.lt_norm_sub (hout p hp) hJ i
      · exact hY p hp i)
    (by
      rintro p (hp | hp) hJ i
      · exact hm.not_mem_moved (hout p hp) hJ i
      · exact hYq p hp i)
  refine ⟨key.1, ?_, ?_⟩
  · rw [key.2, h.bandSet_eq]
    ext x
    simp only [mem_union, mem_sdiff, mem_image, mem_ofPred_eq]
    constructor
    · rintro (⟨hx | ⟨p, hp, rfl⟩, hxZ⟩ | ⟨p, hp, rfl⟩)
      · exact Or.inl hx
      · exact absurd ⟨p, hCZ (h.subset hp), rfl⟩ hxZ
      · rcases hp with ((⟨-, -, hpO⟩ | hp) | hp) | hp
        · exact Or.inl hpO
        · exact Or.inr ⟨p, Or.inl hp, rfl⟩
        · exact Or.inr ⟨p, Or.inr (Or.inl hp), rfl⟩
        · exact Or.inr ⟨p, Or.inr (Or.inr hp), rfl⟩
    · rintro (hx | ⟨p, hp, rfl⟩)
      · by_cases hxZ : ∃ p, p ∈ Z ∧ c p = x
        · obtain ⟨p, hpZ, rfl⟩ := hxZ
          refine Or.inr ⟨p, Or.inl (Or.inl (Or.inl ⟨hpZ, fun hpC => ?_, hx⟩)), rfl⟩
          exact Set.disjoint_left.1 hO hx (mem_image_of_mem c hpC)
        · exact Or.inl ⟨Or.inl hx, hxZ⟩
      · rcases hp with hp | hp | hp
        · exact Or.inr ⟨p, Or.inl (Or.inl (Or.inr hp)), rfl⟩
        · exact Or.inr ⟨p, Or.inl (Or.inr hp), rfl⟩
        · exact Or.inr ⟨p, Or.inr hp, rfl⟩
  · rintro p (⟨hp, -⟩ | hp | hp)
    · exact h.subset hp
    · exact hcyl (hYC hp)
    · exact hcyl (hm.iUnion_moved_inter_slab_subset hp)

/-- **Windows of the moved bands.**  A window of the bands in the `i`-th strip, over heights
within those of the move, becomes a window of the moved bands in the moved strip. -/
theorem HasWindow.move (hc : IsChartOn IM c c' Z) {J : Set ℝ}
    (hm : IsStripMove J R w₁ w₂ q₀ d₀ q φ) (hcyl : cyl J R ⊆ Z) {i : Fin m} {y₀' y₁' : ℝ}
    (h01 : y₀' ≤ y₁') (hJ : Icc y₀' y₁' ⊆ J) (h : HasWindow c b y₀' y₁' (q₀ i) (d₀ i)) :
    HasWindow c (fun i p => chartMap c c' Z (stripMap w₁ w₂ q₀ q φ) (b i p)) y₀' y₁' (q i)
      fun y => exp (φ i y * I) * d₀ i y := by
  obtain ⟨ι, α, κ, e, he, hκ, hwin⟩ := h
  refine ⟨ι, α, κ, e, he, hκ, fun x hx t ht => ?_⟩
  have hy : y₀' + (y₁' - y₀') * x ∈ J := by
    apply hJ
    constructor
    · nlinarith [hx.1]
    · nlinarith [hx.2]
  show chartMap c c' Z (stripMap w₁ w₂ q₀ q φ) (b ι (α + κ * x, e * t)) = _
  rw [hwin x hx t ht, hm.chartMap_strip hc hcyl i hy (abs_le.2 ht)]

/-- **An isotopy from a family of strip data.**  Let the bands `b` show the picture `P`, which
in the cylinder of radius `R` over the heights `[y₀, y₁]` consists of the strips `(q₀ i, d₀ i)`
and of a set `Y` away from the tubes about the strips.  Let strip data `(q u, φ u)` depend
smoothly on `u` and satisfy the conditions of a strip move for every `u` in `[0, 1]`, the moved
strips being disjoint from `Y`.  Then the framed links which show the pictures with the strips
moved by the data at `u = 0` and at `u = 1` are joined by an isotopy of bands. -/
theorem IsPicture.bandIsotopic_move [IsManifold IM ∞ M] [T2Space M] (h : IsPicture IM c C O b P)
    (hc : IsChartOn IM c c' Z) (hCZ : C ⊆ Z) (hO : Disjoint O (c '' C))
    (hcyl : cyl (Icc y₀ y₁) R ⊆ C) (hq₀ : ∀ i, ContDiff ℝ ∞ (q₀ i))
    {q : ℝ → Fin m → ℝ → ℂ} {φ : ℝ → Fin m → ℝ → ℝ}
    (hq : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => q p.1 i p.2)
    (hφ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => φ p.1 i p.2)
    (hm : ∀ u ∈ Icc (0 : ℝ) 1, IsStripMove (Icc y₀ y₁) R w₁ w₂ q₀ d₀ (q u) (φ u))
    (hP : P ∩ cyl (Icc y₀ y₁) R = Y ∪ (⋃ i, strip (q₀ i) (d₀ i)) ∩ slab (Icc y₀ y₁))
    (hY : ∀ p ∈ Y, ∀ i, w₂ < ‖cx p - q₀ i (p 0)‖)
    (hYq : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Y, ∀ i, p ∉ IsStripMove.moved d₀ (q u) (φ u) i)
    {L₀ L₁ : FramedLink IM M}
    (h0 : (L₀ : Set M) = O ∪ c '' ((P \ cyl (Icc y₀ y₁) R) ∪
      (Y ∪ (⋃ i, IsStripMove.moved d₀ (q 0) (φ 0) i) ∩ slab (Icc y₀ y₁))))
    (h1 : (L₁ : Set M) = O ∪ c '' ((P \ cyl (Icc y₀ y₁) R) ∪
      (Y ∪ (⋃ i, IsStripMove.moved d₀ (q 1) (φ 1) i) ∩ slab (Icc y₀ y₁)))) :
    L₀.BandIsotopic L₁ := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hqu : ∀ u i, ContDiff ℝ ∞ (q u i) := fun u i =>
    (hq i).comp (contDiff_const.prodMk contDiff_id)
  have hφu : ∀ u i, ContDiff ℝ ∞ (φ u i) := fun u i =>
    (hφ i).comp (contDiff_const.prodMk contDiff_id)
  have hYC : Y ⊆ cyl (Icc y₀ y₁) R := fun p hp =>
    (hP ▸ (Or.inl hp : p ∈ Y ∪ (⋃ i, strip (q₀ i) (d₀ i)) ∩ slab (Icc y₀ y₁)) :
      p ∈ P ∩ cyl (Icc y₀ y₁) R).2
  have hPeq : P = (P \ cyl (Icc y₀ y₁) R) ∪
      (Y ∪ (⋃ i, strip (q₀ i) (d₀ i)) ∩ slab (Icc y₀ y₁)) := by
    rw [← hP, sdiff_union_inter]
  set L : FramedLink IM M := ⟨bandSet b, n, b, h.isBandFamily, rfl⟩ with hLdef
  have hL : (L : Set M) = bandSet b := rfl
  have hX : (L : Set M) ∩ c '' Z = c '' ((({p | p ∈ Z ∧ p ∉ C ∧ c p ∈ O} ∪
      (P \ cyl (Icc y₀ y₁) R)) ∪ Y) ∪ (⋃ i, strip (q₀ i) (d₀ i)) ∩ slab (Icc y₀ y₁)) := by
    rw [hL, h.inter_image_eq hCZ hO]
    conv_lhs => rw [hPeq]
    simp only [union_assoc]
  have hout : ∀ p ∈ {p | p ∈ Z ∧ p ∉ C ∧ c p ∈ O} ∪ (P \ cyl (Icc y₀ y₁) R),
      p ∉ cyl (Icc y₀ y₁) R := by
    rintro p (⟨-, hpC, -⟩ | ⟨-, hp⟩)
    · exact fun hpc => hpC (hcyl hpc)
    · exact hp
  -- the set swept out by the link with the strips moved by the data at the time `u`
  have hset : ∀ u : ℝ, O ∪ c '' ((P \ cyl (Icc y₀ y₁) R) ∪
      (Y ∪ (⋃ i, IsStripMove.moved d₀ (q u) (φ u) i) ∩ slab (Icc y₀ y₁))) =
      ((L : Set M) \ c '' Z) ∪ c '' ((({p | p ∈ Z ∧ p ∉ C ∧ c p ∈ O} ∪
        (P \ cyl (Icc y₀ y₁) R)) ∪ Y) ∪
          (⋃ i, IsStripMove.moved d₀ (q u) (φ u) i) ∩ slab (Icc y₀ y₁)) := by
    intro u
    rw [hL, h.bandSet_eq]
    ext x
    simp only [mem_union, mem_sdiff, mem_image, mem_ofPred_eq]
    constructor
    · rintro (hx | ⟨p, hp, rfl⟩)
      · by_cases hxZ : ∃ p, p ∈ Z ∧ c p = x
        · obtain ⟨p, hpZ, rfl⟩ := hxZ
          refine Or.inr ⟨p, Or.inl (Or.inl (Or.inl ⟨hpZ, fun hpC => ?_, hx⟩)), rfl⟩
          exact Set.disjoint_left.1 hO hx (mem_image_of_mem c hpC)
        · exact Or.inl ⟨Or.inl hx, hxZ⟩
      · rcases hp with hp | hp | hp
        · exact Or.inr ⟨p, Or.inl (Or.inl (Or.inr hp)), rfl⟩
        · exact Or.inr ⟨p, Or.inl (Or.inr hp), rfl⟩
        · exact Or.inr ⟨p, Or.inr hp, rfl⟩
    · rintro (⟨hx | ⟨p, hp, rfl⟩, hxZ⟩ | ⟨p, hp, rfl⟩)
      · exact Or.inl hx
      · exact absurd ⟨p, hCZ (h.subset hp), rfl⟩ hxZ
      · rcases hp with ((⟨-, -, hpO⟩ | hp) | hp) | hp
        · exact Or.inl hpO
        · exact Or.inr ⟨p, Or.inl hp, rfl⟩
        · exact Or.inr ⟨p, Or.inr (Or.inl hp), rfl⟩
        · exact Or.inr ⟨p, Or.inr (Or.inr hp), rfl⟩
  refine bandIsotopic_of_isStripMove hc (hcyl.trans hCZ) hq₀ hq hφ hm hX
    (by
      rintro p ((⟨hpZ, -, -⟩ | ⟨hp, -⟩) | hp)
      · exact hpZ
      · exact hCZ (h.subset hp)
      · exact hCZ (hcyl (hYC hp)))
    (by
      rintro p (hp | hp) hJ i
      · exact (hm 0 h01).lt_norm_sub (hout p hp) hJ i
      · exact hY p hp i)
    (by
      rintro u hu p (hp | hp) hJ i
      · exact (hm u hu).not_mem_moved (hout p hp) hJ i
      · exact hYq u hu p hp i)
    (h0.trans (hset 0)) (h1.trans (hset 1))

end Skein.StripTube
