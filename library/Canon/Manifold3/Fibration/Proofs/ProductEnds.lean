import Canon.Manifold3.Fibration.Proofs.SmoothStrips
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.Basic
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Collar

/-!
# A 3-manifold bounded by two surfaces and a product side

The data of a 3-manifold whose boundary is made of two surfaces, each carrying the fundamental
group, and a product side over the boundary of the first, arriving at that of the second.  Near
the lower end and the side the boundary retracts onto the surface, and bands across the surface
are continued by strips over the side into the upper end.  After a homeomorphism of the manifold these strips are
smooth.

## Main definitions

* `Manifold3.ProductEnds`: the data.
* `Manifold3.ProductStrips`: the retraction and the strips over given bands.
* `Manifold3.SmoothProductStrips`: strips with smooth coordinates.

## Main results

* `Manifold3.ProductEnds.exists_endMap`
* `Manifold3.ProductEnds.nonempty_productStrips`
* `Manifold3.ProductEnds.exists_smoothProductStrips`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Manifold3

/-- The open strip domain of half-width `a` and half-height `b`. -/
def stripDomain (a b : ℝ) : Set ℂ := {z | |z.re| < a ∧ |z.im| < b}

theorem isOpen_stripDomain (a b : ℝ) : IsOpen (stripDomain a b) :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

theorem stripDomain_mono {a b a' b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') :
    stripDomain a b ⊆ stripDomain a' b' :=
  fun _ h => ⟨h.1.trans_le ha, h.2.trans_le hb⟩

theorem isCompact_closure_stripDomain (a b : ℝ) :
    IsCompact {z : ℂ | |z.re| ≤ a ∧ |z.im| ≤ b} := by
  refine (isCompact_Icc.reProdIm isCompact_Icc).of_isClosed_subset
    ((isClosed_le Complex.continuous_re.abs continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const))
    (fun z (hz : |z.re| ≤ a ∧ |z.im| ≤ b) =>
      Complex.mem_reProdIm.2 ⟨abs_le.1 hz.1, abs_le.1 hz.2⟩)

/-- The point of a band with given real coordinates, both cut off to `[-1, 1]`. -/
def bandPoint {P : Type*} {k : ℕ} (β : (Fin k × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1 → P) (j : Fin k)
    (z : ℂ) : P :=
  β ((j, projIcc (-1) 1 (by norm_num) z.re), projIcc (-1) 1 (by norm_num) z.im)

theorem continuous_bandPoint {P : Type*} [TopologicalSpace P] {k : ℕ}
    {β : (Fin k × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1 → P} (hβ : Continuous β) (j : Fin k) :
    Continuous (bandPoint β j) := by
  unfold bandPoint
  fun_prop

/-- A map is continuous on the image of a compact set if its composite is continuous on the
set. -/
private theorem continuousOn_image_of_comp {A Y Z : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    [T2Space Y] [TopologicalSpace Z] [T2Space A] {s : Set A} (hs : IsCompact s) {Φ : A → Y}
    (hΦ : ContinuousOn Φ s) {g : Y → Z} (h : ContinuousOn (g ∘ Φ) s) :
    ContinuousOn g (Φ '' s) := by
  refine continuousOn_iff_isClosed.2 fun C hC => ⟨Φ '' (s ∩ (g ∘ Φ) ⁻¹' C), ?_, ?_⟩
  · exact ((hs.of_isClosed_subset (h.preimage_isClosed_of_isClosed hs.isClosed hC)
      inter_subset_left).image_of_continuousOn (hΦ.mono inter_subset_left)).isClosed
  · ext x
    exact ⟨fun ⟨hx, a, ha, e⟩ => ⟨⟨a, ⟨ha, by simpa [e] using hx⟩, e⟩, a, ha, e⟩,
      fun ⟨⟨a, ⟨ha, hC'⟩, e⟩, hx⟩ => ⟨by simpa [e] using hC', hx⟩⟩

/-- A 3-manifold with boundary made of two surfaces with the fundamental group and a product side
over the boundary of the first, arriving at the boundary of the second. -/
structure ProductEnds (X P Q : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] [TopologicalSpace Q]
    [ChartedSpace (EuclideanHalfSpace 2) Q] where
  /-- The lower end. -/
  bottom : C(P, X)
  /-- The upper end. -/
  top : C(Q, X)
  /-- The side. -/
  side : C(↥((𝓡∂ 2).boundary P) × unitInterval, X)
  bottom_isEmbedding : IsEmbedding bottom
  top_isEmbedding : IsEmbedding top
  disjoint_ends : Disjoint (range bottom) (range top)
  side_injective : Injective side
  side_zero : ∀ p, side (p, 0) = bottom p
  range_side_one : range (fun p => side (p, 1)) = top '' (𝓡∂ 2).boundary Q
  side_mem_bottom : ∀ q, side q ∈ range bottom → q.2 = 0
  side_mem_top : ∀ q, side q ∈ range top → q.2 = 1
  boundary_eq : (𝓡∂ 3).boundary X = range bottom ∪ range side ∪ range top
  bottom_bijective : ∀ x y, Bijective fun γ : Path.Homotopic.Quotient x y => γ.map bottom
  top_bijective : ∀ x y, Bijective fun γ : Path.Homotopic.Quotient x y => γ.map top

namespace ProductEnds

variable {X P Q : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] [TopologicalSpace Q]
  [ChartedSpace (EuclideanHalfSpace 2) Q] (E : ProductEnds X P Q)

theorem bottom_mem_boundary (p : P) : E.bottom p ∈ (𝓡∂ 3).boundary X := by
  rw [E.boundary_eq]; exact .inl (.inl (mem_range_self p))

theorem side_mem_boundary (q) : E.side q ∈ (𝓡∂ 3).boundary X := by
  rw [E.boundary_eq]; exact .inl (.inr (mem_range_self q))

theorem top_mem_boundary (p : Q) : E.top p ∈ (𝓡∂ 3).boundary X := by
  rw [E.boundary_eq]; exact .inr (mem_range_self p)

/-- A homeomorphism is bijective on classes of paths. -/
private theorem bijective_map_homeomorph {Y : Type*} [TopologicalSpace Y] (G : Y ≃ₜ Y) (x y : Y) :
    Bijective fun γ : Path.Homotopic.Quotient x y => γ.map (G : C(Y, Y)) :=
  have h : (fun γ : Path.Homotopic.Quotient x y => γ.map (G : C(Y, Y))) =
      Canon.quotientHomeomorphEquiv G rfl rfl := funext fun γ => by
    induction γ using Path.Homotopic.Quotient.ind with | mk a => rfl
  h ▸ (Canon.quotientHomeomorphEquiv G rfl rfl).bijective

/-- The data moved by a homeomorphism which keeps the boundary. -/
def map (G : X ≃ₜ X) (hG : ∀ x, G x ∈ (𝓡∂ 3).boundary X ↔ x ∈ (𝓡∂ 3).boundary X) :
    ProductEnds X P Q where
  bottom := (G : C(X, X)).comp E.bottom
  top := (G : C(X, X)).comp E.top
  side := (G : C(X, X)).comp E.side
  bottom_isEmbedding := G.isEmbedding.comp E.bottom_isEmbedding
  top_isEmbedding := G.isEmbedding.comp E.top_isEmbedding
  disjoint_ends := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact Set.disjoint_left.1 E.disjoint_ends ⟨a, rfl⟩ ⟨b, G.injective hb⟩
  side_injective := G.injective.comp E.side_injective
  side_zero p := congrArg G (E.side_zero p)
  range_side_one := by
    have h := congrArg (Set.image G) E.range_side_one
    rw [← range_comp, ← image_comp] at h
    exact h
  side_mem_bottom q := fun ⟨p, hp⟩ => E.side_mem_bottom q ⟨p, G.injective hp⟩
  side_mem_top q := fun ⟨p, hp⟩ => E.side_mem_top q ⟨p, G.injective hp⟩
  boundary_eq := by
    have h : (𝓡∂ 3).boundary X = G '' (𝓡∂ 3).boundary X := by
      ext x
      exact ⟨fun hx => ⟨G.symm x, (hG _).1 (by rwa [G.apply_symm_apply]), G.apply_symm_apply x⟩,
        fun ⟨y, hy, e⟩ => e ▸ (hG y).2 hy⟩
    rw [h, E.boundary_eq, image_union, image_union, ← range_comp, ← range_comp, ← range_comp]
    rfl
  bottom_bijective x y := by
    have h := ((bijective_map_homeomorph G _ _).comp
      (E.bottom_bijective x y))
    simpa [Function.comp_def, Path.Homotopic.Quotient.map_comp] using h
  top_bijective x y := by
    have h := ((bijective_map_homeomorph G _ _).comp
      (E.top_bijective x y))
    simpa [Function.comp_def, Path.Homotopic.Quotient.map_comp] using h

variable [CompactSpace P] [T2Space P] [IsManifold (𝓡∂ 2) ∞ P] [T2Space X]

omit [T2Space P] in
/-- Where the side arrives in the upper end. -/
theorem exists_endMap : ∃ μ : ↥((𝓡∂ 2).boundary P) ≃ₜ ↥((𝓡∂ 2).boundary Q),
    ∀ p, E.side (p, 1) = E.top (μ p) := by
  have : CompactSpace ((𝓡∂ 2).boundary P) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := P) (n := ∞) (by simp)).isCompact
  have h : ∀ p, ∃ q : ↥((𝓡∂ 2).boundary Q), E.top q = E.side (p, 1) := fun p => by
    obtain ⟨q, hq, e⟩ := E.range_side_one.le (mem_range_self p)
    exact ⟨⟨q, hq⟩, e⟩
  choose μ hμ using h
  have hc : Continuous μ :=
    (E.top_isEmbedding.comp IsEmbedding.subtypeVal).continuous_iff.2 (by
      simp only [Function.comp_def, hμ]; fun_prop)
  have hb : Bijective μ := ⟨fun a b hab => congrArg Prod.fst (E.side_injective
    (a₁ := (a, 1)) (a₂ := (b, 1)) (by rw [← hμ, ← hμ, hab])), fun q => by
      obtain ⟨p, hp⟩ := E.range_side_one.ge (mem_image_of_mem E.top q.2)
      exact ⟨p, Subtype.ext (E.top_isEmbedding.injective ((hμ p).trans hp))⟩⟩
  have : T2Space Q := E.top_isEmbedding.t2Space
  exact ⟨hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective μ hb), fun p => (hμ p).symm⟩

end ProductEnds

variable {X P Q : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] [TopologicalSpace Q]
  [ChartedSpace (EuclideanHalfSpace 2) Q] {k : ℕ}

/-- The retraction of a part of the boundary onto the lower end, and the strips which continue
bands of the lower end over the side into a collar of the upper one. -/
structure ProductStrips (E : ProductEnds X P Q)
    (β : (Fin k × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1 → P) where
  /-- The strips. -/
  strip : Fin k → ℂ → X
  /-- The part that retracts. -/
  carrier : Set X
  /-- An open part of the boundary in it. -/
  outer : Set X
  /-- A closed part in that. -/
  core : Set X
  /-- The retraction. -/
  ret : X → P
  /-- The tracks of the retraction. -/
  track : X × unitInterval → X
  isClosed_carrier : IsClosed carrier
  isClosed_core : IsClosed core
  isClosed_rest : IsClosed ((𝓡∂ 3).boundary X \ outer)
  carrier_subset : carrier ⊆ (𝓡∂ 3).boundary X
  outer_subset : outer ⊆ carrier
  core_subset : core ⊆ outer
  bottom_subset : range E.bottom ⊆ core
  side_subset : range E.side ⊆ core
  continuousOn_ret : ContinuousOn ret carrier
  ret_bottom : ∀ p, ret (E.bottom p) = p
  continuousOn_track : ContinuousOn track (carrier ×ˢ univ)
  track_zero : ∀ x ∈ carrier, track (x, 0) = E.bottom (ret x)
  track_one : ∀ x ∈ carrier, track (x, 1) = x
  track_bottom : ∀ p t, track (E.bottom p, t) = E.bottom p
  continuousOn_strip : ∀ j, ContinuousOn (strip j) (stripDomain 3 1)
  injOn_strip : ∀ j, InjOn (strip j) (stripDomain 3 1)
  disjoint_strip : ∀ i j, i ≠ j →
    Disjoint (strip i '' stripDomain 3 1) (strip j '' stripDomain 3 1)
  mapsTo_strip : ∀ j, MapsTo (strip j) (stripDomain 3 1) carrier
  ret_strip : ∀ j, ∀ z ∈ stripDomain 3 1, ret (strip j z) = bandPoint β j z
  strip_bottom : ∀ j, ∀ z ∈ stripDomain 3 1, |z.re| ≤ 1 → strip j z = E.bottom (bandPoint β j z)
  strip_side : ∀ j, ∀ z ∈ stripDomain 3 1, ∀ (h : bandPoint β j z ∈ (𝓡∂ 2).boundary P)
    (u : unitInterval), |z.re| = 1 + u → strip j z = E.side (⟨bandPoint β j z, h⟩, u)
  strip_mem_bottom_iff : ∀ j, ∀ z ∈ stripDomain 3 1,
    (strip j z ∈ range E.bottom ↔ |z.re| ≤ 1)
  abs_re_le_of_strip_mem_side : ∀ j, ∀ z ∈ stripDomain 3 1,
    strip j z ∈ range E.side → |z.re| ≤ 2
  strip_mem_top_iff : ∀ j, ∀ z ∈ stripDomain 3 1, (strip j z ∈ range E.top ↔ 2 ≤ |z.re|)
  strip_mem_core_iff : ∀ j, ∀ z ∈ stripDomain 3 1, (strip j z ∈ core ↔ |z.re| ≤ 5 / 2)
  strip_mem_outer_iff : ∀ j, ∀ z ∈ stripDomain 3 1, (strip j z ∈ outer ↔ |z.re| < 11 / 4)
  exists_strip_eq : ∀ x ∈ outer, ∀ j (a t : Icc (-1 : ℝ) 1), |(t : ℝ)| < 1 →
    ret x = β ((j, a), t) → ∃ z ∈ stripDomain 3 1, strip j z = x

/-- Strips with smooth coordinates on disjoint open sets of the manifold. -/
structure SmoothProductStrips (E : ProductEnds X P Q)
    (β : (Fin k × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1 → P) extends ProductStrips E β where
  /-- The open sets. -/
  nbhd : Fin k → Set X
  /-- The coordinates. -/
  coord : Fin k → X → ℂ
  /-- The tracks from the strip out to the points of the open sets. -/
  push : Fin k → X × unitInterval → X
  isOpen_nbhd : ∀ j, IsOpen (nbhd j)
  disjoint_nbhd : ∀ i j, i ≠ j → Disjoint (nbhd i) (nbhd j)
  contMDiffOn_coord : ∀ j, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ (coord j) (nbhd j)
  mapsTo_coord : ∀ j, MapsTo (coord j) (nbhd j) (stripDomain (11 / 4) (1 / 2))
  contMDiffOn_strip : ∀ j,
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ (strip j) (stripDomain (11 / 4) (1 / 2))
  strip_mem_nbhd : ∀ j, ∀ z ∈ stripDomain (11 / 4) (1 / 2), strip j z ∈ nbhd j
  coord_strip : ∀ j, ∀ z ∈ stripDomain (11 / 4) (1 / 2), coord j (strip j z) = z
  strip_coord : ∀ j, ∀ x ∈ nbhd j, x ∈ (𝓡∂ 3).boundary X → strip j (coord j x) = x
  continuousOn_push : ∀ j, ContinuousOn (push j) (nbhd j ×ˢ univ)
  push_zero : ∀ j, ∀ x ∈ nbhd j, push j (x, 0) = strip j (coord j x)
  push_one : ∀ j, ∀ x ∈ nbhd j, push j (x, 1) = x
  push_boundary : ∀ j, ∀ x ∈ nbhd j, x ∈ (𝓡∂ 3).boundary X → ∀ t, push j (x, t) = x

namespace ProductEnds

variable [CompactSpace P] [T2Space P] [IsManifold (𝓡∂ 2) ∞ P] [T2Space X] (E : ProductEnds X P Q)

/-- The lifted boundary: the lower end with a collar-extended side, as a subset of `P × ℝ`. -/
private def lifted (P : Type) [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] :
    Set (P × ℝ) :=
  univ ×ˢ {0} ∪ (𝓡∂ 2).boundary P ×ˢ Icc 0 2

/-- Bands across the lower end are continued by strips. -/
theorem nonempty_productStrips [Nonempty P] [CompactSpace Q] [T2Space Q]
    [IsManifold (𝓡∂ 2) ∞ Q] (β : (Fin k × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1 → P)
    (hβ : IsEmbedding β)
    (hmem : ∀ q, β q ∈ (𝓡∂ 2).boundary P ↔ |(q.1.2 : ℝ)| = 1) :
    Nonempty (ProductStrips E β) := by
  classical
  set B := (𝓡∂ 2).boundary P with hBdef
  have hBc : IsClosed B :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := P) (n := ∞) (by simp)
  obtain ⟨μ, hμ⟩ := E.exists_endMap
  obtain ⟨c, -, hce, hc0, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 1) (M := Q)
  let Φ : P × ℝ → X := fun y =>
    if y.2 ≤ 0 then E.bottom y.1 else if h : y.1 ∈ B then
      if y.2 ≤ 1 then E.side (⟨y.1, h⟩, projIcc 0 1 zero_le_one y.2)
      else E.top (c (Manifold.halfLineMk ((y.2 - 1) / 2), μ ⟨y.1, h⟩))
    else E.bottom y.1
  set Y : Set (P × ℝ) := lifted P with hY
  have hΦ0 : ∀ p, Φ (p, 0) = E.bottom p := fun p => if_pos le_rfl
  have hΦs : ∀ p (h : p ∈ B) (u : unitInterval), Φ (p, (u : ℝ)) = E.side (⟨p, h⟩, u) := by
    intro p h u
    rcases u.2.1.eq_or_lt with h0 | h0
    · rw [show u = 0 from Subtype.ext h0.symm, E.side_zero,
        show ((0 : unitInterval) : ℝ) = 0 from rfl, hΦ0]
    · simp only [Φ, not_le.2 h0, if_false, dif_pos h, u.2.2, if_true, projIcc_val]
  have hc00 : ∀ b : (𝓡∂ 2).boundary Q, c (Manifold.halfLineMk 0, b) = b := hc0
  have hΦt : ∀ p (h : p ∈ B) (r : ℝ), 1 ≤ r →
      Φ (p, r) = E.top (c (Manifold.halfLineMk ((r - 1) / 2), μ ⟨p, h⟩)) := by
    intro p h r hr
    rcases hr.eq_or_lt with rfl | hr'
    · rw [show (1 : ℝ) = ((1 : unitInterval) : ℝ) from rfl, hΦs p h, hμ]
      norm_num [hc00]
    · simp only [Φ, not_le.2 (zero_lt_one.trans hr'), if_false, dif_pos h, not_le.2 hr']
  have hYc : IsCompact Y := (isCompact_univ.prod isCompact_singleton).union
    (hBc.isCompact.prod isCompact_Icc)
  have hYmem : ∀ y : P × ℝ, y ∈ Y ↔ y.2 = 0 ∨ (y.1 ∈ B ∧ y.2 ∈ Icc (0 : ℝ) 2) := fun y => by
    simp [hY, lifted, hBdef]
  have hY3 : Y = univ ×ˢ {0} ∪ (B ×ˢ Icc 0 1 ∪ B ×ˢ Icc 1 2) := by
    rw [hY, lifted, ← prod_union, Icc_union_Icc_eq_Icc zero_le_one one_le_two]
  have hΦc : ContinuousOn Φ Y := by
    have h1 : ContinuousOn Φ (univ ×ˢ ({0} : Set ℝ)) :=
      (E.bottom.continuous.comp continuous_fst).continuousOn.congr fun y hy => by
        obtain ⟨p, r⟩ := y
        obtain rfl : r = 0 := hy.2
        exact hΦ0 p
    have h2 : ContinuousOn Φ (B ×ˢ Icc 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (E.side.continuous.comp ((continuous_subtype_val.fst.subtype_mk fun y => y.2.1).prodMk
        (continuous_projIcc.comp continuous_subtype_val.snd) : Continuous fun y : ↥(B ×ˢ Icc 0 1) =>
          ((⟨y.1.1, y.2.1⟩ : B), projIcc (0 : ℝ) 1 zero_le_one y.1.2))).congr fun y => ?_
      obtain ⟨⟨p, r⟩, hp, hr⟩ := y
      show E.side (⟨p, hp⟩, projIcc (0 : ℝ) 1 zero_le_one r) = Φ (p, r)
      rw [← hΦs p hp, projIcc_of_mem _ hr]
    have h3 : ContinuousOn Φ (B ×ˢ Icc 1 2) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (E.top.continuous.comp (hce.continuous.comp
        ((Manifold.continuous_halfLineMk.comp (by fun_prop)).prodMk
          (μ.continuous.comp (continuous_subtype_val.fst.subtype_mk fun y => y.2.1)) :
            Continuous fun y : ↥(B ×ˢ Icc 1 2) =>
          (Manifold.halfLineMk ((y.1.2 - 1) / 2), μ (⟨y.1.1, y.2.1⟩ : B))))).congr fun y => ?_
      exact (hΦt y.1.1 y.2.1 y.1.2 y.2.2.1).symm
    rw [hY3]
    exact h1.union_of_isClosed (h2.union_of_isClosed h3 (hBc.prod isClosed_Icc)
      (hBc.prod isClosed_Icc)) (isClosed_univ.prod isClosed_singleton)
        ((hBc.prod isClosed_Icc).union (hBc.prod isClosed_Icc))
  have hbot : ∀ y ∈ Y, Φ y ∈ range E.bottom → y.2 = 0 := by
    rintro ⟨p, r⟩ hy hm
    rcases (hYmem _).1 hy with h | ⟨hp, hr⟩
    · exact h
    rcases le_total r 1 with h1 | h1
    · rw [show r = ((⟨r, hr.1, h1⟩ : unitInterval) : ℝ) from rfl, hΦs p hp] at hm
      exact congrArg Subtype.val (E.side_mem_bottom _ hm)
    · rw [hΦt p hp r h1] at hm
      exact absurd hm (Set.disjoint_right.1 E.disjoint_ends (mem_range_self _))
  have htop : ∀ y ∈ Y, (Φ y ∈ range E.top ↔ 1 ≤ y.2) := by
    rintro ⟨p, r⟩ hy
    rcases (hYmem _).1 hy with h | ⟨hp, hr⟩
    · obtain rfl : r = 0 := h
      rw [hΦ0]
      exact iff_of_false (Set.disjoint_left.1 E.disjoint_ends (mem_range_self p))
        (by norm_num)
    rcases lt_or_ge r 1 with h1 | h1
    · rw [show r = ((⟨r, hr.1, h1.le⟩ : unitInterval) : ℝ) from rfl, hΦs p hp]
      exact iff_of_false (fun hm => h1.ne (congrArg Subtype.val (E.side_mem_top _ hm)))
        (not_le.2 h1)
    · exact iff_of_true (hΦt p hp r h1 ▸ mem_range_self _) h1
  have hinj : InjOn Φ Y := by
    rintro ⟨p, r⟩ hy ⟨p', r'⟩ hy' e
    rcases (hYmem _).1 hy with h | ⟨hp, hr⟩
    · obtain rfl : r = 0 := h
      obtain rfl : r' = 0 := hbot _ hy' (by rw [← e, hΦ0]; exact mem_range_self p)
      rw [hΦ0, hΦ0] at e
      rw [E.bottom_isEmbedding.injective e]
    rcases (hYmem _).1 hy' with h | ⟨hp', hr'⟩
    · obtain rfl : r' = 0 := h
      obtain rfl : r = 0 := hbot _ hy (by rw [e, hΦ0]; exact mem_range_self p')
      rw [hΦ0, hΦ0] at e
      rw [E.bottom_isEmbedding.injective e]
    rcases lt_or_ge r 1 with h1 | h1
    · have h1' : r' < 1 := lt_of_not_ge fun h =>
        (not_le.2 h1) ((htop _ hy).1 (e ▸ (htop _ hy').2 h))
      rw [show r = ((⟨r, hr.1, h1.le⟩ : unitInterval) : ℝ) from rfl, hΦs p hp,
        show r' = ((⟨r', hr'.1, h1'.le⟩ : unitInterval) : ℝ) from rfl, hΦs p' hp'] at e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (E.side_injective e)
      exact Prod.ext (congrArg Subtype.val e1) (congrArg Subtype.val e2)
    · have h1' : 1 ≤ r' := (htop _ hy').1 (e ▸ (htop _ hy).2 h1)
      rw [hΦt p hp r h1, hΦt p' hp' r' h1'] at e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hce.injective (E.top_isEmbedding.injective e))
      have := congrArg Manifold.halfLineCoord e1
      rw [Manifold.halfLineCoord_mk_of_nonneg (by linarith),
        Manifold.halfLineCoord_mk_of_nonneg (by linarith)] at this
      exact Prod.ext (congrArg Subtype.val (μ.injective e2)) (show r = r' by linarith)
  let Ψ : X → P × ℝ := invFunOn Φ Y
  have hΨΦ : ∀ y ∈ Y, Ψ (Φ y) = y := fun y hy => hinj.leftInvOn_invFunOn hy
  have hY0 : ∀ p : P, (p, (0 : ℝ)) ∈ Y := fun p => (hYmem _).2 (.inl rfl)
  have hYB : ∀ {y : P × ℝ} {r : ℝ}, y.1 ∈ B → 0 ≤ r → r ≤ 2 → (y.1, r) ∈ Y := fun h h0 h2 =>
    (hYmem _).2 (.inr ⟨h, h0, h2⟩)
  let shrink : (P × ℝ) × unitInterval → P × ℝ := fun y => (y.1.1, y.2 * y.1.2)
  have hshrink : MapsTo shrink (Y ×ˢ univ) Y := by
    rintro ⟨⟨p, r⟩, t⟩ ⟨hy, -⟩
    rcases (hYmem _).1 hy with h | ⟨hp, hr⟩
    · exact (hYmem _).2 (.inl (by simp [shrink, show r = 0 from h]))
    · exact hYB (y := (p, r)) hp (mul_nonneg t.2.1 hr.1)
        ((mul_le_of_le_one_left hr.1 t.2.2).trans hr.2)
  let lift : Fin k → ℂ → P × ℝ := fun j z => (bandPoint β j z, max (|z.re| - 1) 0)
  have hre : ∀ x : ℝ, 1 ≤ |x| → |((projIcc (-1) 1 (by norm_num) x : Icc (-1 : ℝ) 1) : ℝ)| = 1 := by
    intro x hx
    rcases le_abs.1 hx with h | h
    · rw [projIcc_of_right_le _ h]; simp
    · rw [projIcc_of_le_left _ (by linarith)]; simp
  have hend : ∀ j (z : ℂ), 1 ≤ |z.re| → bandPoint β j z ∈ B := fun j z hz =>
    (hmem _).2 (hre _ hz)
  have hliftY : ∀ j, MapsTo (lift j) (stripDomain 3 1) Y := fun j z hz => by
    rcases le_or_gt |z.re| 1 with h | h
    · exact (hYmem _).2 (.inl (max_eq_right (by linarith)))
    · exact hYB (y := (bandPoint β j z, (0 : ℝ))) (hend j z h.le) (le_max_right _ _)
        (max_le (by linarith [hz.1]) zero_le_two)
  have hliftc : ∀ j, Continuous (lift j) := fun j =>
    (continuous_bandPoint hβ.continuous j).prodMk
      ((Complex.continuous_re.abs.sub continuous_const).max continuous_const)
  have hlift : ∀ i j, ∀ z ∈ stripDomain 3 1, ∀ w ∈ stripDomain 3 1, lift i z = lift j w →
      i = j ∧ z = w := by
    intro i j z hz w hw e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    obtain ⟨e3, e4⟩ := Prod.ext_iff.1 (hβ.injective e1)
    obtain ⟨rfl, e5⟩ := Prod.ext_iff.1 e3
    have him : z.im = w.im := by
      have := congrArg Subtype.val e4
      rwa [projIcc_of_mem _ (abs_le.1 hz.2.le), projIcc_of_mem _ (abs_le.1 hw.2.le)] at this
    refine ⟨rfl, Complex.ext ?_ him⟩
    rcases le_or_gt |z.re| 1 with h | h <;> rcases le_or_gt |w.re| 1 with h' | h'
    · have := congrArg Subtype.val e5
      rwa [projIcc_of_mem _ (abs_le.1 h), projIcc_of_mem _ (abs_le.1 h')] at this
    · simp only [lift, max_eq_right (show |z.re| - 1 ≤ 0 by linarith),
        max_eq_left (show 0 ≤ |w.re| - 1 by linarith)] at e2
      linarith
    · simp only [lift, max_eq_left (show 0 ≤ |z.re| - 1 by linarith),
        max_eq_right (show |w.re| - 1 ≤ 0 by linarith)] at e2
      linarith
    · simp only [lift, max_eq_left (show 0 ≤ |z.re| - 1 by linarith),
        max_eq_left (show 0 ≤ |w.re| - 1 by linarith)] at e2
      have hv := congrArg Subtype.val e5
      rcases lt_abs.1 h with hp | hp <;> rcases lt_abs.1 h' with hp' | hp'
      · rw [abs_of_pos (zero_lt_one.trans hp), abs_of_pos (zero_lt_one.trans hp')] at e2
        linarith
      · rw [projIcc_of_right_le _ hp.le, projIcc_of_le_left _ (show w.re ≤ -1 by linarith)] at hv
        norm_num at hv
      · rw [projIcc_of_le_left _ (show z.re ≤ -1 by linarith), projIcc_of_right_le _ hp'.le] at hv
        norm_num at hv
      · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at e2
        linarith
  let outerY : Set (P × ℝ) := {y | y.2 < 7 / 4}
  let coreY : Set (P × ℝ) := {y | y.2 ≤ 3 / 2}
  have hcoverB : ∀ x ∈ (𝓡∂ 3).boundary X, x ∈ Φ '' (Y ∩ outerY) ∨ x ∈ range E.top := by
    intro x hx
    rw [E.boundary_eq] at hx
    rcases hx with (⟨p, rfl⟩ | ⟨⟨q, u⟩, rfl⟩) | hx
    · exact .inl ⟨(p, 0), ⟨hY0 p, by norm_num [outerY]⟩, hΦ0 p⟩
    · exact .inl ⟨(q.1, (u : ℝ)), ⟨hYB (y := (q.1, (0 : ℝ))) q.2 u.2.1 (u.2.2.trans one_le_two),
        u.2.2.trans_lt (by norm_num)⟩, hΦs q.1 q.2 u⟩
    · exact .inr hx
  have hrest : IsClosed ((𝓡∂ 3).boundary X \ Φ '' (Y ∩ outerY)) := by
    set V : Set Q := c '' ({r | Manifold.halfLineCoord r < 3 / 8} ×ˢ univ)
    have hV : IsOpen V := hce.isOpenMap _
      ((isOpen_lt Manifold.continuous_halfLineCoord continuous_const).prod isOpen_univ)
    have h : (𝓡∂ 3).boundary X \ Φ '' (Y ∩ outerY) = E.top '' Vᶜ := by
      ext x
      constructor
      · rintro ⟨hx, hxo⟩
        obtain ⟨p, rfl⟩ := (hcoverB x hx).resolve_left hxo
        refine ⟨p, ?_, rfl⟩
        rintro ⟨⟨r, b⟩, ⟨hr, -⟩, rfl⟩
        have hr : Manifold.halfLineCoord r < 3 / 8 := hr
        have hr0 := Manifold.halfLineCoord_nonneg r
        refine hxo ⟨((μ.symm b : P), 1 + 2 * Manifold.halfLineCoord r),
          ⟨hYB (y := ((μ.symm b : P), (0 : ℝ))) (μ.symm b).2 (by linarith) (by linarith),
            show 1 + 2 * Manifold.halfLineCoord r < 7 / 4 by linarith⟩, ?_⟩
        rw [hΦt _ (μ.symm b).2 _ (by linarith)]
        congr
        · rw [show (1 + 2 * Manifold.halfLineCoord r - 1) / 2 = Manifold.halfLineCoord r by ring,
            Manifold.halfLineMk_coord]
        · exact μ.apply_symm_apply b
      · rintro ⟨p, hp, rfl⟩
        refine ⟨E.top_mem_boundary p, ?_⟩
        rintro ⟨⟨p', r⟩, ⟨hy, hr⟩, e⟩
        have hr : r < 7 / 4 := hr
        have h1 : 1 ≤ r := (htop _ hy).1 (e ▸ mem_range_self p)
        rcases (hYmem _).1 hy with h | ⟨hp', -⟩
        · linarith [show r = 0 from h]
        rw [hΦt p' hp' r h1] at e
        refine hp ⟨(Manifold.halfLineMk ((r - 1) / 2), μ ⟨p', hp'⟩), ⟨?_, trivial⟩,
          E.top_isEmbedding.injective e⟩
        show Manifold.halfLineCoord (Manifold.halfLineMk ((r - 1) / 2)) < 3 / 8
        rw [Manifold.halfLineCoord_mk_of_nonneg (by linarith)]
        linarith
    rw [h]
    exact (hV.isClosed_compl.isCompact.image E.top.continuous).isClosed
  have hmaxle : ∀ (T a : ℝ), 0 ≤ a → (max (|T| - 1) 0 ≤ a ↔ |T| ≤ 1 + a) := fun T a ha => by
    rw [max_le_iff, sub_le_iff_le_add']
    exact and_iff_left ha
  refine ⟨{
    strip := fun j z => Φ (lift j z)
    carrier := Φ '' Y
    outer := Φ '' (Y ∩ outerY)
    core := Φ '' (Y ∩ coreY)
    ret := fun x => (Ψ x).1
    track := fun x => Φ (shrink (Ψ x.1, x.2))
    isClosed_carrier := (hYc.image_of_continuousOn hΦc).isClosed
    isClosed_core := ((hYc.inter_right
      (isClosed_le continuous_snd continuous_const)).image_of_continuousOn
        (hΦc.mono inter_subset_left)).isClosed
    isClosed_rest := hrest
    carrier_subset := ?_
    outer_subset := image_mono inter_subset_left
    core_subset := image_mono (inter_subset_inter_right _ fun y (hy : y.2 ≤ 3 / 2) =>
      show y.2 < 7 / 4 by linarith)
    bottom_subset := ?_
    side_subset := ?_
    continuousOn_ret := continuousOn_image_of_comp hYc hΦc
      (continuousOn_fst.congr fun y hy => congrArg Prod.fst (hΨΦ y hy))
    ret_bottom := fun p => by rw [← hΦ0, hΨΦ _ (hY0 p)]
    continuousOn_track := ?_
    track_zero := ?_
    track_one := ?_
    track_bottom := fun p t => by
      simp only [← hΦ0, hΨΦ _ (hY0 p), shrink, mul_zero]
    continuousOn_strip := fun j => hΦc.comp (hliftc j).continuousOn (hliftY j)
    injOn_strip := fun j z hz w hw e => (hlift j j z hz w hw (hinj (hliftY j hz) (hliftY j hw) e)).2
    disjoint_strip := fun i j hij => ?_
    mapsTo_strip := fun j z hz => mem_image_of_mem _ (hliftY j hz)
    ret_strip := fun j z hz => by rw [hΨΦ _ (hliftY j hz)]
    strip_bottom := fun j z hz h => by
      simp only [lift, max_eq_right (show |z.re| - 1 ≤ 0 by linarith), hΦ0]
    strip_side := fun j z hz h u hu => by
      simp only [lift, hu, add_sub_cancel_left, max_eq_left u.2.1]
      exact hΦs _ h u
    strip_mem_bottom_iff := fun j z hz => ?_
    abs_re_le_of_strip_mem_side := fun j z hz hs => ?_
    strip_mem_top_iff := fun j z hz => ?_
    strip_mem_core_iff := fun j z hz => ?_
    strip_mem_outer_iff := fun j z hz => ?_
    exists_strip_eq := ?_ }⟩
  · rintro _ ⟨⟨p, r⟩, hy, rfl⟩
    rcases (hYmem _).1 hy with h | ⟨hp, hr⟩
    · rw [show r = 0 from h, hΦ0]
      exact E.bottom_mem_boundary p
    rcases le_total r 1 with h1 | h1
    · rw [show r = ((⟨r, hr.1, h1⟩ : unitInterval) : ℝ) from rfl, hΦs p hp]
      exact E.side_mem_boundary _
    · rw [hΦt p hp r h1]
      exact E.top_mem_boundary _
  · rintro _ ⟨p, rfl⟩
    exact ⟨(p, 0), ⟨hY0 p, show (0 : ℝ) ≤ 3 / 2 by norm_num⟩, hΦ0 p⟩
  · rintro _ ⟨⟨q, u⟩, rfl⟩
    exact ⟨(q.1, (u : ℝ)), ⟨hYB (y := (q.1, (0 : ℝ))) q.2 u.2.1 (u.2.2.trans one_le_two),
      show (u : ℝ) ≤ 3 / 2 by linarith [u.2.2]⟩, hΦs q.1 q.2 u⟩
  · have h := continuousOn_image_of_comp (hYc.prod (isCompact_univ (X := unitInterval)))
      (Φ := Prod.map Φ (id : unitInterval → unitInterval))
      (hΦc.prodMap continuousOn_id) (g := fun x => Φ (shrink (Ψ x.1, x.2)))
      ((hΦc.comp (Continuous.continuousOn (by fun_prop : Continuous shrink)) hshrink).congr
        fun y hy => congrArg (fun q => Φ (shrink (q, y.2))) (hΨΦ _ hy.1))
    rwa [prodMap_image_prod, image_id] at h
  · rintro _ ⟨y, hy, rfl⟩
    simp only [hΨΦ y hy, shrink, Icc.coe_zero, zero_mul, hΦ0]
  · rintro _ ⟨y, hy, rfl⟩
    simp only [hΨΦ y hy, shrink, Icc.coe_one, one_mul]
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    exact hij (hlift j i w hw z hz (hinj (hliftY j hw) (hliftY i hz) e)).1.symm
  · constructor
    · intro h
      have := hbot _ (hliftY j hz) h
      have := (hmaxle z.re 0 le_rfl).1 this.le
      linarith
    · intro h
      rw [show lift j z = (bandPoint β j z, 0) from Prod.ext rfl (max_eq_right (by linarith)), hΦ0]
      exact mem_range_self _
  · obtain ⟨⟨q, u⟩, hq⟩ := hs
    rw [← hΦs q.1 q.2 u] at hq
    have := congrArg Prod.snd (hinj (hYB (y := (q.1, (0 : ℝ))) q.2 u.2.1
      (u.2.2.trans one_le_two)) (hliftY j hz) hq)
    have := (hmaxle z.re u u.2.1).1 this.symm.le
    linarith [u.2.2]
  · rw [htop _ (hliftY j hz)]
    show 1 ≤ max (|z.re| - 1) 0 ↔ _
    rw [le_max_iff, le_sub_iff_add_le]
    norm_num
  · rw [hinj.mem_image_iff inter_subset_left (hliftY j hz)]
    refine (and_iff_right (hliftY j hz)).trans ?_
    show max (|z.re| - 1) 0 ≤ 3 / 2 ↔ _
    rw [hmaxle _ _ (by norm_num)]
    norm_num
  · rw [hinj.mem_image_iff inter_subset_left (hliftY j hz)]
    refine (and_iff_right (hliftY j hz)).trans ?_
    show max (|z.re| - 1) 0 < 7 / 4 ↔ _
    rw [max_lt_iff, sub_lt_iff_lt_add]
    norm_num
  · rintro _ ⟨⟨p, r⟩, ⟨hy, hr⟩, rfl⟩ j a t ht e
    rw [hΨΦ _ hy] at e
    have hr : r < 7 / 4 := hr
    have e : p = β ((j, a), t) := e
    have hproj : ∀ s : Icc (-1 : ℝ) 1, projIcc (-1) 1 (by norm_num) (s : ℝ) = s := fun s =>
      projIcc_val _ s
    rcases (hYmem _).1 hy with h | ⟨hp, hr0, -⟩
    · refine ⟨⟨a, t⟩, ⟨(abs_le.2 a.2).trans_lt (by norm_num), ht⟩, congrArg Φ (Prod.ext ?_ ?_)⟩
      · show bandPoint β j ⟨a, t⟩ = p
        simp only [bandPoint, hproj, e]
      · show max (|(a : ℝ)| - 1) 0 = r
        rw [max_eq_right (by linarith [abs_le.2 a.2]), show r = 0 from h]
    · have ha : |(a : ℝ)| = 1 := (hmem _).1 (e ▸ hp)
      refine ⟨⟨a * (1 + r), t⟩, ⟨?_, ht⟩, congrArg Φ (Prod.ext ?_ ?_)⟩
      · show |(a : ℝ) * (1 + r)| < 3
        rw [abs_mul, ha, one_mul, abs_of_nonneg (by linarith)]
        linarith
      · show bandPoint β j ⟨a * (1 + r), t⟩ = p
        have hproj' : projIcc (-1) 1 (by norm_num) ((a : ℝ) * (1 + r)) = a := by
          rcases (abs_eq zero_le_one).1 ha with h | h
          · rw [h, one_mul, projIcc_of_right_le _ (by linarith)]
            exact Subtype.ext h.symm
          · rw [h, neg_one_mul, projIcc_of_le_left _ (by linarith)]
            exact Subtype.ext h.symm
        simp only [bandPoint, hproj', hproj, e]
      · show max (|(a : ℝ) * (1 + r)| - 1) 0 = r
        rw [abs_mul, ha, one_mul, abs_of_nonneg (by linarith), add_sub_cancel_left, max_eq_left hr0]

/-- Strips moved by a homeomorphism which keeps the boundary. -/
def _root_.Manifold3.ProductStrips.map {E : ProductEnds X P Q}
    {β : (Fin k × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1 → P} (S : ProductStrips E β) (G : X ≃ₜ X)
    (hG : ∀ x, G x ∈ (𝓡∂ 3).boundary X ↔ x ∈ (𝓡∂ 3).boundary X) :
    ProductStrips (E.map G hG) β where
  strip j z := G (S.strip j z)
  carrier := G '' S.carrier
  outer := G '' S.outer
  core := G '' S.core
  ret x := S.ret (G.symm x)
  track x := G (S.track (G.symm x.1, x.2))
  isClosed_carrier := G.isClosedMap _ S.isClosed_carrier
  isClosed_core := G.isClosedMap _ S.isClosed_core
  isClosed_rest := by
    have h : (𝓡∂ 3).boundary X \ G '' S.outer = G '' ((𝓡∂ 3).boundary X \ S.outer) := by
      ext x
      rw [G.image_eq_preimage_symm, G.image_eq_preimage_symm, Set.mem_sdiff, mem_preimage,
        mem_preimage, Set.mem_sdiff, ← hG (G.symm x), G.apply_symm_apply]
    rw [h]
    exact G.isClosedMap _ S.isClosed_rest
  carrier_subset := image_subset_iff.2 fun x hx => (hG x).2 (S.carrier_subset hx)
  outer_subset := image_mono S.outer_subset
  core_subset := image_mono S.core_subset
  bottom_subset := range_subset_iff.2 fun p => mem_image_of_mem G (S.bottom_subset ⟨p, rfl⟩)
  side_subset := range_subset_iff.2 fun q => mem_image_of_mem G (S.side_subset ⟨q, rfl⟩)
  continuousOn_ret := S.continuousOn_ret.comp G.symm.continuous.continuousOn fun x ⟨y, hy, e⟩ => by
    rwa [← e, G.symm_apply_apply]
  ret_bottom p := (congrArg S.ret (G.symm_apply_apply _)).trans (S.ret_bottom p)
  continuousOn_track := G.continuous.comp_continuousOn (S.continuousOn_track.comp
    (G.symm.continuous.prodMap continuous_id).continuousOn fun x ⟨⟨y, hy, e⟩, hx⟩ => ⟨by
      show G.symm x.1 ∈ _
      rwa [← e, G.symm_apply_apply], hx⟩)
  track_zero := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [G.symm_apply_apply, S.track_zero x hx]
    rfl
  track_one := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [G.symm_apply_apply, S.track_one x hx]
  track_bottom p t := by
    simp only [show (E.map G hG).bottom p = G (E.bottom p) from rfl, G.symm_apply_apply,
      S.track_bottom]
  continuousOn_strip j := G.continuous.comp_continuousOn (S.continuousOn_strip j)
  injOn_strip j := G.injective.comp_injOn (S.injOn_strip j)
  disjoint_strip i j h := by
    rw [show (fun z => G (S.strip i z)) = G ∘ S.strip i from rfl,
      show (fun z => G (S.strip j z)) = G ∘ S.strip j from rfl, image_comp, image_comp,
      disjoint_image_iff G.injective]
    exact S.disjoint_strip i j h
  mapsTo_strip j z hz := mem_image_of_mem G (S.mapsTo_strip j hz)
  ret_strip j z hz := (congrArg S.ret (G.symm_apply_apply _)).trans (S.ret_strip j z hz)
  strip_bottom j z hz h := congrArg G (S.strip_bottom j z hz h)
  strip_side j z hz h u hu := congrArg G (S.strip_side j z hz h u hu)
  strip_mem_bottom_iff j z hz := by
    rw [show range (E.map G hG).bottom = G '' range E.bottom from range_comp G E.bottom,
      G.injective.mem_set_image, S.strip_mem_bottom_iff j z hz]
  abs_re_le_of_strip_mem_side j z hz := fun ⟨q, hq⟩ =>
    S.abs_re_le_of_strip_mem_side j z hz ⟨q, G.injective hq⟩
  strip_mem_top_iff j z hz := by
    rw [show range (E.map G hG).top = G '' range E.top from range_comp G E.top,
      G.injective.mem_set_image, S.strip_mem_top_iff j z hz]
  strip_mem_core_iff j z hz := by rw [G.injective.mem_set_image, S.strip_mem_core_iff j z hz]
  strip_mem_outer_iff j z hz := by rw [G.injective.mem_set_image, S.strip_mem_outer_iff j z hz]
  exists_strip_eq := by
    rintro _ ⟨x, hx, rfl⟩ j a t ht e
    obtain ⟨z, hz, h⟩ := S.exists_strip_eq x hx j a t ht (by simpa using e)
    exact ⟨z, hz, congrArg G h⟩

/-- After a homeomorphism of the manifold the strips over given bands are smooth. -/
theorem exists_smoothProductStrips [CompactSpace X] [IsManifold (𝓡∂ 3) ∞ X] [Nonempty P]
    [CompactSpace Q] [T2Space Q] [IsManifold (𝓡∂ 2) ∞ Q]
    (β : (Fin k × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1 → P) (hβ : IsEmbedding β)
    (hmem : ∀ q, β q ∈ (𝓡∂ 2).boundary P ↔ |(q.1.2 : ℝ)| = 1) :
    ∃ (G : X ≃ₜ X) (hG : ∀ x, G x ∈ (𝓡∂ 3).boundary X ↔ x ∈ (𝓡∂ 3).boundary X),
      Nonempty (SmoothProductStrips (E.map G hG) β) := by
  classical
  obtain ⟨S⟩ := E.nonempty_productStrips β hβ hmem
  have hsub : {z : ℂ | |z.re| ≤ 11 / 4 ∧ |z.im| ≤ 1 / 2} ⊆ stripDomain 3 1 := fun z hz =>
    ⟨hz.1.trans_lt (by norm_num), hz.2.trans_lt (by norm_num)⟩
  obtain ⟨G, O, W, q, hG, h⟩ := exists_homeomorph_smooth_strips (isOpen_stripDomain 3 1)
    (isCompact_closure_stripDomain (11 / 4) (1 / 2)) hsub S.strip S.continuousOn_strip
    S.injOn_strip (fun j z hz => S.carrier_subset (S.mapsTo_strip j hz)) S.disjoint_strip
  choose hOD hOo hKO hWo hWd hκ hq hqO hinv hinvB P hP0 hP1 hPb using h
  set U : Fin k → Set X := fun j => W j ∩ q j ⁻¹' stripDomain (11 / 4) (1 / 2) with hU
  have hEO : ∀ j, stripDomain (11 / 4) (1 / 2) ⊆ O j := fun j z hz =>
    hKO j ⟨hz.1.le, hz.2.le⟩
  let push : Fin k → X × unitInterval → X := fun j x =>
    if h : x.1 ∈ W j then P j (⟨x.1, h⟩, x.2) else x.1
  have hpush : ∀ j (x : X) (hx : x ∈ W j) t, push j (x, t) = P j (⟨x, hx⟩, t) := fun j x hx t =>
    dif_pos hx
  refine ⟨G, hG, ⟨{ S.map G hG with
    nbhd := U
    coord := q
    push := push
    isOpen_nbhd := fun j => (hq j).continuousOn.isOpen_inter_preimage (hWo j)
      (isOpen_stripDomain _ _)
    disjoint_nbhd := fun i j hij => (hWd j i hij).mono inter_subset_left inter_subset_left
    contMDiffOn_coord := fun j => (hq j).mono inter_subset_left
    mapsTo_coord := fun j x hx => hx.2
    contMDiffOn_strip := fun j => (hκ j).mono (hEO j)
    strip_mem_nbhd := fun j z hz => ⟨(hinv j z (hEO j hz)).1, by
      show q j (G (S.strip j z)) ∈ stripDomain (11 / 4) (1 / 2)
      rwa [show q j (G (S.strip j z)) = z from (hinv j z (hEO j hz)).2]⟩
    coord_strip := fun j z hz => (hinv j z (hEO j hz)).2
    strip_coord := fun j x hx hxB => hinvB j x hx.1 hxB
    continuousOn_push := fun j => ?_
    push_zero := fun j x hx => by rw [hpush j x hx.1]; exact hP0 j _
    push_one := fun j x hx => by rw [hpush j x hx.1]; exact hP1 j _
    push_boundary := fun j x hx hxB t => by rw [hpush j x hx.1]; exact hPb j _ t hxB }⟩⟩
  rw [continuousOn_iff_continuous_domRestrict]
  exact ((P j).continuous.comp ((continuous_subtype_val.fst.subtype_mk fun y => y.2.1.1).prodMk
    continuous_subtype_val.snd) : Continuous fun y : ↥(U j ×ˢ univ) =>
      P j (⟨y.1.1, y.2.1.1⟩, y.1.2)).congr fun y => (hpush j y.1.1 y.2.1.1 y.1.2).symm

end ProductEnds

end Manifold3

end
