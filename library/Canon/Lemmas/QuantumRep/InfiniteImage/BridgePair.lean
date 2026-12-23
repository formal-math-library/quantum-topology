/-
Helper lemmas for the infinite image of the quantum representations: subfamilies of the three
bands across the bridge, taken alone.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeFar

/-!
# Subfamilies of the three bands across the bridge

`Surface.StandardModel.exists_bridge_triple` carries the three round annuli `v₁`, `v₁'`, `v₂`
of the standard surface to three bands across the bridge, as one link.  An isotopy of a link
with three components says nothing about some of the components taken alone, so the same chain
of moves is run here for any subfamily of the three annuli.

## Main results

* `Surface.StandardModel.tripleBand`: the bands of the bridge triple as subsets of `ℝ³`.
* `Surface.StandardModel.isotopicB_bridge_sub`: for an injective `ι : Fin m → Fin 3`, the framed
  link which is the lift of the round annuli with the indices `ι j` is isotopic to the framed
  link which is the union of the bands `ι j` of the bridge triple.
* `Surface.StandardModel.isotopicB_bridge_pair`: the lift of the annuli `v₁` and `v₂` is
  isotopic to the first and the third band of the bridge triple.
* `Surface.StandardModel.exists_tripleBand_bands`: bands which sweep out the three bands of the
  bridge triple, with their windows in the chart of the bridge arm.
* `Surface.StandardModel.disjoint_tripleBand_and_mem_iff`: the three bands are pairwise disjoint,
  and each of them meets the chart of the bridge arm in its straight strip.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand

variable {g : ℕ}

/-- The band with the index `i` of the bridge triple, as a subset of `ℝ³`: the image of the
star-shaped annulus about the centre of its hole between the two curves with a straight side of
half-width `η`, under the map which rescales the columns of the plane by the column factor of
the bridge, lifts the plane to the level of the band and bends the central box. -/
def tripleBand (g : ℕ) (η : ℝ) (i : Fin 3) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (fun z : ℂ => sheetChart g (boxBend g (1 / 2) 1
    (colScale (bridgeFactor g) 1 (z, tripleLevel g i)))) ''
    starAnnulus (tripleCentre g i)
      (bulge (tripleSide i) (tripleInner g i) (tripleNear g η i))
      (bulge (tripleSide i) (tripleOuter g i) (tripleFar g η i))

/-- The depths of the three strips in the chart of the bridge arm: the middle one lies at the
depth `1/(5g)`. -/
def tripleDepth (g : ℕ) : Fin 3 → ℝ :=
  ![0, -(1 / (5 * g)), 0]

/-- The places of the centre lines of the three strips in the chart of the bridge arm. -/
def triplePlace (g : ℕ) : Fin 3 → ℝ :=
  ![-(3 / (20 * g)), 0, 3 / (20 * g)]

/-- **Some of the bands of the bridge, alone.**  Let `g ≥ 2`, let `U` be an open subset of `ℝ³`
containing the closed handlebody, let `0 < η ≤ 1/(100g)` and let `ι` be an injective map into
the three indices of the annuli `v₁`, `v₁'`, `v₂`.  The framed link of `U` which is the lift to
the upper sheet of the round annuli with the indices `ι j` is isotopic to the framed link which
is the union of the bands `ι j` of `Surface.StandardModel.exists_bridge_triple`: the images of
the star-shaped annuli about the centres of the holes between the curves with a straight side,
under the maps which rescale the columns of the plane by the column factor of the bridge, lift
the plane to the levels of the bands and bend the central box. -/
theorem isotopicB_bridge_sub (hg : 2 ≤ g) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / (100 * g))
    {m : ℕ} {ι : Fin m → Fin 3} (hι : Injective ι)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : {q | defect g q ≤ 0} ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
    {N S : FramedLink (𝓡 3) U}
    (hN : Subtype.val '' (N : Set U) = sheet g 1 '' ⋃ j,
      starAnnulus (tripleCentre g (ι j)) (fun _ => tripleInner g (ι j))
        fun _ => tripleOuter g (ι j))
    (hS : Subtype.val '' (S : Set U) = ⋃ j, tripleBand g η (ι j)) :
    N.IsotopicB S := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have c3 : 1 / (100 * (g : ℝ)) = 3 / 100 * holeRadius g := by unfold holeRadius; field_simp
  rw [c3] at hη'
  -- the two families of regions
  have hM₁a : ∀ s : ℝ, 3 / 2 * holeRadius g ≤ (fun _ : ℝ => 3 / 2 * holeRadius g) s :=
    fun _ => le_rfl
  have hB : ∀ s, 19 / 10 * holeRadius g ≤
      bulge 1 (19 / 10 * holeRadius g) (31 / 10 * holeRadius g) s := fun s =>
    le_bulge abs_one (by positivity) (by linarith) s
  have hM₁b : ∀ s : ℝ, (fun _ : ℝ => 3 / 2 * holeRadius g) s <
      bulge 1 (19 / 10 * holeRadius g) (31 / 10 * holeRadius g) s := fun s => by
    have := hB s
    show 3 / 2 * holeRadius g < _
    linarith
  have hM₂a : ∀ s : ℝ, 3 / 2 * holeRadius g ≤
      bulge 1 (3 / 2 * holeRadius g) (27 / 10 * holeRadius g) s := fun s =>
    le_bulge abs_one (by positivity) (by linarith) s
  have hM₂b : ∀ s : ℝ, bulge 1 (3 / 2 * holeRadius g) (27 / 10 * holeRadius g) s <
      bulge 1 (19 / 10 * holeRadius g) (31 / 10 * holeRadius g) s := fun s =>
    bulge_lt_bulge (by linarith) (by linarith) s
  have hreg₁ := (isStarRegion_triple hg (M := fun _ : ℝ => 3 / 2 * holeRadius g) contDiff_const
    (fun _ => rfl) hM₁a hM₁b).comp_injective hι
  have hreg₂ := (isStarRegion_triple hg (contDiff_bulge 1 (3 / 2 * holeRadius g)
    (27 / 10 * holeRadius g)) (bulge_add_one _ _ _) hM₂a hM₂b).comp_injective hι
  have hΩ₁ : ∀ (j : Fin m) (s ρ' : ℝ), _ → _ → _ := fun j s ρ' h1 h2 =>
    (tripleRegion_mem hg hM₁a hM₁b (ι j) s ρ' h1 h2).1
  have hΩ₂ : ∀ (j : Fin m) (s ρ' : ℝ), _ → _ → _ := fun j s ρ' h1 h2 =>
    (tripleRegion_mem hg hM₂a hM₂b (ι j) s ρ' h1 h2).1
  have hcol₂ : ∀ (j : Fin m) (s ρ' : ℝ), _ → _ → _ := fun j s ρ' h1 h2 =>
    (tripleRegion_mem hg hM₂a hM₂b (ι j) s ρ' h1 h2).2
  have hUs : ∀ w : ℂ, w ∈ sheetRegion g → sheet g 1 w ∈ U := fun w hw =>
    sheetChart_mem_of_abs_le_one hU (p := (w, 1)) hw (by rw [abs_one])
  -- the radii
  have hr₀ := (isStarRadii_triple_round hg0 (M := fun _ : ℝ => 3 / 2 * holeRadius g)
    (fun _ => by show 7 / 5 * holeRadius g < 3 / 2 * holeRadius g; linarith)
    (fun _ => by show 3 / 2 * holeRadius g < 8 / 5 * holeRadius g; linarith)).comp ι
  have hr₁ := (isStarRadii_triple_mid hg0 hη hη' (M := fun _ : ℝ => 3 / 2 * holeRadius g)
    (fun _ => by show 7 / 5 * holeRadius g < 3 / 2 * holeRadius g; linarith)
    (fun s => by
      have := le_bulge (e := 1) abs_one (by positivity : (0 : ℝ) ≤ 8 / 5 * holeRadius g)
        (by linarith : 8 / 5 * holeRadius g ≤ 3 * holeRadius g - η) s
      show 3 / 2 * holeRadius g < _
      linarith)).comp ι
  have hr₁' := (isStarRadii_triple_mid hg0 hη hη'
    (M := bulge 1 (3 / 2 * holeRadius g) (27 / 10 * holeRadius g))
    (fun s => by have := hM₂a s; linarith)
    (fun s => bulge_lt_bulge (by linarith) (by linarith) s)).comp ι
  obtain ⟨hr₂, hfat⟩ := isStarRadii_triple_straight hg0 hη hη'
  have hr₂' := hr₂.comp ι
  -- the chain of links
  obtain ⟨N₁, hN₁⟩ := exists_framedLink_opens_sheet_star hreg₁ hr₁ hΩ₁ (U := U)
    fun j s ρ' h1 h2 => hUs _ (hΩ₁ j s ρ' h1 h2)
  have iso₁ : N.BandIsotopic N₁ := bandIsotopic_sheet_star hreg₁ hr₀ hr₁ hΩ₁
    (fun j s ρ' h1 h2 => hUs _ (hΩ₁ j s ρ' h1 h2)) hN hN₁
  obtain ⟨N₂, hN₂⟩ := exists_framedLink_opens_sheet_star hreg₂ hr₂' hΩ₂ (U := U)
    fun j s ρ' h1 h2 => hUs _ (hΩ₂ j s ρ' h1 h2)
  have iso₂ : N₁.BandIsotopic N₂ := bandIsotopic_sheet_star hreg₂ hr₁' hr₂' hΩ₂
    (fun j s ρ' h1 h2 => hUs _ (hΩ₂ j s ρ' h1 h2)) hN₁ hN₂
  have hℓ : ∀ i, |tripleLevel g i| ≤ 1 := fun i => by
    fin_cases i
    · show |(1 : ℝ)| ≤ 1
      rw [abs_one]
    · show |1 - 6 / 5 * holeRadius g| ≤ 1
      have hρ3 : holeRadius g ≤ 1 / 6 := by
        have h2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
        unfold holeRadius
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      rw [abs_le]
      constructor <;> linarith
    · show |(1 : ℝ)| ≤ 1
      rw [abs_one]
  obtain ⟨K, β, -, hK, iso₃, hform⟩ := exists_bent_ring_link hg (κ := 1 / 2) (by norm_num) le_rfl
    (isColFactor_bridgeFactor hg0) hreg₂ hr₂' (fun j s => hfat (ι j) s) hΩ₂ hcol₂
    (ℓ := tripleLevel g ∘ ι) (fun j => hℓ (ι j)) hU hN₂
  -- the link `K` is the link `S`
  have hKS : K = S := by
    refine FramedLink.ext (Subtype.val_injective.image_injective ?_)
    rw [hS, hK, bandSet_eq_iUnion, image_iUnion]
    refine iUnion_congr fun j => ?_
    unfold tripleBand
    have hb2 : Skein.band (fun i => ringBand ((tripleCentre g ∘ ι) i)
        (bulge (tripleSide (ι i)) (tripleInner g (ι i)) (tripleNear g η (ι i)))
        (bulge (tripleSide (ι i)) (tripleOuter g (ι i)) (tripleFar g η (ι i)))) j =
        starAnnulus (tripleCentre g (ι j))
          (bulge (tripleSide (ι j)) (tripleInner g (ι j)) (tripleNear g η (ι j)))
          (bulge (tripleSide (ι j)) (tripleOuter g (ι j)) (tripleFar g η (ι j))) :=
      band_ringBand (c := tripleCentre g ∘ ι) hr₂'.lt j
    rw [← hb2]
    unfold Skein.band
    rw [image_image, image_image]
    exact image_congr fun p _ => hform j p
  rw [← hKS]
  exact Relation.EqvGen.trans _ _ _ iso₁.isotopic
    (Relation.EqvGen.trans _ _ _ iso₂.isotopic iso₃.isotopic)

/-- A union over two indices is the union of the two sets. -/
theorem iUnion_fin_two_eq {α : Type*} (f : Fin 2 → Set α) : (⋃ j, f j) = f 0 ∪ f 1 := by
  ext x
  simp only [mem_iUnion, mem_union, Fin.exists_fin_two]

/-- **The two outer bands of the bridge, alone.**  The framed link which is the lift to the
upper sheet of the round annuli `v₁` about the hole `0` and `v₂` about the hole `1` is isotopic
to the framed link which is the union of the first and the third band of the bridge triple. -/
theorem isotopicB_bridge_pair (hg : 2 ≤ g) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / (100 * g))
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : {q | defect g q ≤ 0} ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
    {N S : FramedLink (𝓡 3) U}
    (hN : Subtype.val '' (N : Set U) = sheet g 1 '' holeAnnuli g)
    (hS : Subtype.val '' (S : Set U) = tripleBand g η 0 ∪ tripleBand g η 2) :
    N.IsotopicB S := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have hι : Injective (![0, 2] : Fin 2 → Fin 3) := by decide
  refine isotopicB_bridge_sub hg hη hη' hι hU ?_ ?_
  · rw [hN, iUnion_fin_two_eq, holeAnnuli_eq_union]
    congr 2
    · show holeAnnulus g 0 (6 / 5) (7 / 5) = starAnnulus (sideCentre g 1 : ℂ)
        (fun _ => 6 / 5 * holeRadius g) fun _ => 7 / 5 * holeRadius g
      rw [starAnnulus_const _ (by positivity), sideCentre_one hg0]
      rfl
    · show holeAnnulus g 1 (6 / 5) (7 / 5) = starAnnulus (sideCentre g (-1) : ℂ)
        (fun _ => 6 / 5 * holeRadius g) fun _ => 7 / 5 * holeRadius g
      rw [starAnnulus_const _ (by positivity), sideCentre_neg_one hg0]
      rfl
  · rw [hS, iUnion_fin_two_eq]
    rfl

/-- **The three bands of the bridge triple.**  Every open subset `U` of `ℝ³` containing the
closed handlebody carries a family of three bands `β` which sweep out the three bands of the
bridge triple and run through the chart of the bridge arm at constant speed: for the lengthwise
parameter `x` with `|x| ≤ 1/4` the point of the band `i` with the parameters `(x, t)` has the
chart coordinates `(2x/(5g), tripleDepth g i, triplePlace g i + ηt)`.  The part `|Y| ≤ 1/(10g)`
of the chart meets the union of the three bands exactly in the three straight strips. -/
theorem exists_tripleBand_bands (hg : 2 ≤ g) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / (100 * g))
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : {q | defect g q ≤ 0} ⊆ (U : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ β : Fin 3 → ℝ × ℝ → U, IsBandFamily (𝓡 3) β ∧
      (∀ (i : Fin 3) (x t : ℝ), |x| ≤ 1 / 4 → |t| ≤ 1 →
        (β i (x, t) : EuclideanSpace ℝ (Fin 3)) =
          bridgeChartSymm g !₂[2 / (5 * g) * x, tripleDepth g i, triplePlace g i + η * t]) ∧
      (∀ i, Subtype.val '' Skein.band β i = tripleBand g η i) ∧
      ∀ p ∈ twistBall (1 / (9 * g)) (4 + ε), |p 0| ≤ 1 / (10 * g) →
        (bridgeChartSymm g p ∈ ⋃ i, tripleBand g η i ↔
          ∃ i, p 1 = tripleDepth g i ∧ |p 2 - triplePlace g i| ≤ η) := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  -- the link of the three round annuli
  have hM₁a : ∀ s : ℝ, 3 / 2 * holeRadius g ≤ (fun _ : ℝ => 3 / 2 * holeRadius g) s :=
    fun _ => le_rfl
  have hM₁b : ∀ s : ℝ, (fun _ : ℝ => 3 / 2 * holeRadius g) s <
      bulge 1 (19 / 10 * holeRadius g) (31 / 10 * holeRadius g) s := fun s => by
    have := le_bulge (e := 1) abs_one (by positivity : (0 : ℝ) ≤ 19 / 10 * holeRadius g)
      (by linarith : 19 / 10 * holeRadius g ≤ 31 / 10 * holeRadius g) s
    show 3 / 2 * holeRadius g < _
    linarith
  have hreg₁ := isStarRegion_triple hg (M := fun _ : ℝ => 3 / 2 * holeRadius g) contDiff_const
    (fun _ => rfl) hM₁a hM₁b
  have hΩ₁ := fun i s ρ' h1 h2 => (tripleRegion_mem hg hM₁a hM₁b i s ρ' h1 h2).1
  have hr₀ := isStarRadii_triple_round hg0 (M := fun _ : ℝ => 3 / 2 * holeRadius g)
    (fun _ => by show 7 / 5 * holeRadius g < 3 / 2 * holeRadius g; linarith)
    (fun _ => by show 3 / 2 * holeRadius g < 8 / 5 * holeRadius g; linarith)
  obtain ⟨N, hN⟩ := exists_framedLink_opens_sheet_star hreg₁ hr₀ hΩ₁ (U := U)
    fun i s ρ' h1 h2 => sheetChart_mem_of_abs_le_one hU (p := (_, 1)) (hΩ₁ i s ρ' h1 h2)
      (by rw [abs_one])
  rw [iUnion_starAnnulus_triple hg0] at hN
  obtain ⟨K, β, hβ, hK, -, win0, win1, win2, hdict, hplane⟩ :=
    exists_bridge_triple hg hε hε' hη hη' (U := U) hU hN
  have hplane' : ∀ i, Subtype.val '' Skein.band β i = tripleBand g η i := hplane
  refine ⟨β, hβ, fun i x t hx ht => ?_, hplane', fun p hp h0 => ?_⟩
  · fin_cases i
    · exact win0 x t hx ht
    · show (β 1 (x, t) : EuclideanSpace ℝ (Fin 3)) =
        bridgeChartSymm g !₂[2 / (5 * g) * x, -(1 / (5 * g)), 0 + η * t]
      rw [zero_add]
      exact win1 x t hx ht
    · exact win2 x t hx ht
  · have hKval : Subtype.val '' (K : Set U) = ⋃ i, tripleBand g η i := by
      rw [hK, bandSet_eq_iUnion, image_iUnion]
      exact iUnion_congr hplane'
    rw [← hKval, hdict p hp h0]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨0, h1, by
          show |p 2 - -(3 / (20 * g))| ≤ η
          rwa [sub_neg_eq_add]⟩
      · exact ⟨1, h1, by
          show |p 2 - 0| ≤ η
          rwa [sub_zero]⟩
      · exact ⟨2, h1, h2⟩
    · rintro ⟨i, h1, h2⟩
      fin_cases i
      · refine Or.inl ⟨h1, ?_⟩
        have h2' : |p 2 - -(3 / (20 * g))| ≤ η := h2
        rwa [sub_neg_eq_add] at h2'
      · refine Or.inr (Or.inl ⟨h1, ?_⟩)
        have h2' : |p 2 - 0| ≤ η := h2
        rwa [sub_zero] at h2'
      · exact Or.inr (Or.inr ⟨h1, h2⟩)

/-- **The three bands in the chart of the bridge arm.**  The three bands of the bridge triple
are pairwise disjoint, and the part `|Y| ≤ 1/(10g)` of the chart of the bridge arm meets the
band with the index `i` exactly in its straight strip: the points at the depth
`Surface.StandardModel.tripleDepth g i` within `η` of the line at the place
`Surface.StandardModel.triplePlace g i`. -/
theorem disjoint_tripleBand_and_mem_iff (hg : 2 ≤ g) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / (100 * g)) :
    (∀ i j, i ≠ j → Disjoint (tripleBand g η i) (tripleBand g η j)) ∧
      ∀ i, ∀ p ∈ twistBall (1 / (9 * g)) (4 + ε), |p 0| ≤ 1 / (10 * g) →
        (bridgeChartSymm g p ∈ tripleBand g η i ↔
          p 1 = tripleDepth g i ∧ |p 2 - triplePlace g i| ≤ η) := by
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg0
  obtain ⟨β, hβ, hwin, hplane, hdict⟩ := exists_tripleBand_bands hg hε hε' hη hη'
    (U := handleNbhd hg ε) (defect_nonpos_subset_handleSet hg hε)
  -- disjointness
  have hdisj : ∀ i j, i ≠ j → Disjoint (tripleBand g η i) (tripleBand g η j) := by
    intro i j hij
    rw [← hplane i, ← hplane j, Set.disjoint_left]
    rintro _ ⟨_, ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩, rfl⟩ ⟨_, ⟨⟨s', t'⟩, ⟨-, ht'⟩, rfl⟩, h⟩
    exact hij (hβ.2.2.2.1 i j s t s' t' (abs_le.2 ht) (abs_le.2 ht') (Subtype.ext h.symm)).1
  -- the points of the strips are points of the bands
  have hstrip : ∀ (i : Fin 3) (p : EuclideanSpace ℝ (Fin 3)), |p 0| ≤ 1 / (10 * g) →
      p 1 = tripleDepth g i → |p 2 - triplePlace g i| ≤ η →
      bridgeChartSymm g p ∈ tripleBand g η i := by
    intro i p h0 h1 h2
    rw [← hplane i]
    have hx : |5 * g / 2 * p 0| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 5 * g / 2)]
      have := mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ 5 * g / 2)
      have e : 5 * (g : ℝ) / 2 * (1 / (10 * g)) = 1 / 4 := by field_simp; norm_num
      linarith
    have ht : |(p 2 - triplePlace g i) / η| ≤ 1 := by
      rw [abs_div, abs_of_pos hη, div_le_one hη]
      exact h2
    refine ⟨β i (5 * g / 2 * p 0, (p 2 - triplePlace g i) / η),
      ⟨(5 * g / 2 * p 0, (p 2 - triplePlace g i) / η), ⟨mem_univ _, abs_le.1 ht⟩, rfl⟩, ?_⟩
    rw [hwin i _ _ hx ht]
    congr 1
    ext j
    fin_cases j
    · show 2 / (5 * (g : ℝ)) * (5 * g / 2 * p 0) = p 0
      field_simp
    · exact h1.symm
    · show triplePlace g i + η * ((p 2 - triplePlace g i) / η) = p 2
      field_simp
      ring
  refine ⟨hdisj, fun i p hp h0 => ⟨fun h => ?_, fun h => hstrip i p h0 h.1 h.2⟩⟩
  -- a point of the band `i` in the chart lies on some strip, which is the strip `i`
  obtain ⟨j, hj1, hj2⟩ := (hdict p hp h0).1 (mem_iUnion.2 ⟨i, h⟩)
  have hmem := hstrip j p h0 hj1 hj2
  by_cases hij : i = j
  · rw [hij]
    exact ⟨hj1, hj2⟩
  · exact absurd hmem (Set.disjoint_left.1 (hdisj i j hij) h)

end Surface.StandardModel
