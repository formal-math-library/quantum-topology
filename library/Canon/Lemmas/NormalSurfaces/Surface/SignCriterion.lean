/-
Orientations of a surface from signs of its polygons.
-/
import Canon.Lemmas.NormalSurfaces.Surface.ChartSigns
import Canon.Lemmas.FactorizationHomology.PuncturedConnected

/-!
# Signs of polygons and orientations

A surface without boundary is covered, up to finitely many points, by charts of open polygons and
charts across glued sides.  Locally consistent generators of its local homology are the same as
signs of the polygons that change across a side exactly when the side is kept.

## Main result

* `NormalSurfaces.exists_isLocallyConsistent_iff_signs`.
-/

open Set Metric Module AlgebraicTopology Filter Surface Complex
open scoped Real Topology

noncomputable section

namespace NormalSurfaces

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]

omit [T2Space Y] in
/-- The charts into `ℝ²` of a space with charts from the plane. -/
theorem exists_euclideanChart (h : ∀ y : Y, ∃ e : OpenPartialHomeomorph ℂ Y, y ∈ e.target)
    (y : Y) : ∃ e : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 2)), y ∈ e.source := by
  obtain ⟨e, he⟩ := h y
  exact ⟨e.symm.transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph, he⟩

/-- **A class along a small neighbourhood.** -/
theorem exists_classNhd (f : OpenPartialHomeomorph ℂ Y) {p : ℂ} (hp : p ∈ f.source) (b : Bool) :
    ∃ U : Set Y, IsOpen U ∧ f p ∈ U ∧ U ⊆ f.target ∧ ∃ z : homologyAlong ℤ U 2,
      ∀ w (hw : w ∈ U),
        Submodule.span ℤ {(homologyAlong.restrict ℤ (singleton_subset_iff.2 hw) 2).hom z} = ⊤ ∧
        HasSimplexClass f.continuousOn w (planeOrientation b)
          ((homologyAlong.restrict ℤ (singleton_subset_iff.2 hw) 2).hom z) := by
  obtain ⟨κ, -, hκ⟩ := exists_hasSimplexClass (hg := f.continuousOn) finrank_real_complex
    two_ne_zero f.open_source f.injOn (isOpen_image_planeChart f) hp (planeOrientation b)
  obtain ⟨U, hU, hpU, z, hz⟩ := hκ.exists_nhds f.injOn (isOpen_image_planeChart f)
  refine ⟨U ∩ f.target, hU.inter f.open_target, ⟨hpU, f.map_source hp⟩, inter_subset_right,
    (homologyAlong.restrict ℤ inter_subset_left 2).hom z, fun w hw => ?_⟩
  rw [homologyAlong.restrict_restrict]
  refine ⟨?_, hz w hw.1⟩
  obtain ⟨κ', hκ', h'⟩ := exists_hasSimplexClass (hg := f.continuousOn) finrank_real_complex
    two_ne_zero f.open_source f.injOn (isOpen_image_planeChart f) (f.map_target hw.2)
    (planeOrientation b)
  revert hκ' h'
  revert κ'
  rw [f.right_inv hw.2]
  intro κ' hκ' h'
  rwa [(hz w hw.1).unique h' f.open_source f.injOn]

variable (hY : ∀ y : Y, ∃ e : OpenPartialHomeomorph ℂ Y, y ∈ e.target)

include hY in
/-- A generator is the class of one orientation only. -/
theorem eq_of_hasSimplexClass (f : OpenPartialHomeomorph ℂ Y) {w : Y}
    {κ : homologyAlong ℤ ({w} : Set Y) 2} (hgen : Submodule.span ℤ {κ} = ⊤) {a b : Bool}
    (ha : HasSimplexClass f.continuousOn w (planeOrientation a) κ)
    (hb : HasSimplexClass f.continuousOn w (planeOrientation b) κ) : a = b := by
  by_contra hne
  have h := ha.neg finrank_real_complex two_ne_zero f.open_source f.injOn
  rw [← planeOrientation_not, show (!a) = b by cases a <;> cases b <;> simp_all] at h
  exact ne_neg_of_span_eq_top (exists_euclideanChart hY) hgen
    (hb.unique h f.open_source f.injOn)

include hY in
/-- A generator is the class of one of the two orientations. -/
theorem exists_hasSimplexClass_of_gen (f : OpenPartialHomeomorph ℂ Y) {q : ℂ} (hq : q ∈ f.source)
    {κ : homologyAlong ℤ ({f q} : Set Y) 2} (hgen : Submodule.span ℤ {κ} = ⊤) :
    ∃ b, HasSimplexClass f.continuousOn (f q) (planeOrientation b) κ := by
  obtain ⟨κ₀, h₀, hcl⟩ := exists_hasSimplexClass (hg := f.continuousOn) finrank_real_complex
    two_ne_zero f.open_source f.injOn (isOpen_image_planeChart f) hq (planeOrientation false)
  obtain ⟨e, he⟩ := exists_euclideanChart hY (f q)
  obtain ⟨μ₀, hμ⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ e he
    finrank_euclideanSpace_fin
  obtain ⟨a, ha⟩ := (span_singleton_eq_top_iff_exists_units_smul hμ κ).1 hgen
  obtain ⟨c, hc⟩ := (span_singleton_eq_top_iff_exists_units_smul hμ κ₀).1 h₀
  have key : κ = κ₀ ∨ κ = -κ₀ := by
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or c with rfl | rfl <;> simp [ha, hc]
  rcases key with h | h
  · exact ⟨false, h ▸ hcl⟩
  · refine ⟨true, ?_⟩
    have h2 := hcl.neg finrank_real_complex two_ne_zero f.open_source f.injOn
    rw [← planeOrientation_not] at h2
    exact h ▸ h2

variable {X : Type} [TopologicalSpace X] {ι : Type} {P : PolygonPresentation X ι} {κ : Set ι}
  (e : κ → OpenPartialHomeomorph ℂ Y)
  (f : ∀ s : P.Side, s.1 ∈ κ → (P.partner s).1 ∈ κ → OpenPartialHomeomorph ℂ Y)

variable (P) in
/-- The charts `e` of polygons and `f` across sides fit together as in a union of polygons. -/
structure IsPolygonAtlas (e : κ → OpenPartialHomeomorph ℂ Y)
    (f : ∀ s : P.Side, s.1 ∈ κ → (P.partner s).1 ∈ κ → OpenPartialHomeomorph ℂ Y) : Prop where
  /-- Polygon charts start from the open disc. -/
  source_disc : ∀ i, (e i).source = ball 0 1
  /-- Side charts start from the strip. -/
  source_side : ∀ s hs hp, (f s hs hp).source = strip
  /-- Polygon charts have disjoint targets. -/
  eq_of_eq : ∀ i j, ∀ u ∈ ball (0 : ℂ) 1, ∀ v ∈ ball (0 : ℂ) 1, e i u = e j v → i = j
  /-- The upper half of a side chart lies in its polygon. -/
  upper : ∀ s hs hp, ∀ z ∈ strip, 0 < z.im →
    f s hs hp z = e ⟨s.1, hs⟩ (sideExp (P.sides s.1) s.2 z)
  /-- The lower half lies in the partner's polygon. -/
  lower : ∀ s hs hp, ∀ z ∈ strip, z.im < 0 → f s hs hp z = e ⟨(P.partner s).1, hp⟩
    (sideExp (P.sides (P.partner s).1) (P.partner s).2 (turnPlane (P.flipped s) z))
  /-- The side itself is in no polygon chart. -/
  middle : ∀ s hs hp, ∀ z ∈ strip, ∀ i, ∀ u ∈ ball (0 : ℂ) 1, e i u = f s hs hp z → z.im ≠ 0
  /-- The polygon charts cover a dense set. -/
  dense : Dense (⋃ i, (e i).target)
  /-- All but finitely many points are in a chart. -/
  cover : ∃ V : Set Y, V.Finite ∧
    ∀ y ∉ V, (∃ i, y ∈ (e i).target) ∨ ∃ s hs hp, y ∈ (f s hs hp).target

variable {e f}

/-- The upper half strip. -/
theorem isOpen_upperStrip : IsOpen (strip ∩ {z : ℂ | 0 < z.im}) :=
  isOpen_strip.inter (isOpen_lt continuous_const continuous_im)

/-- The lower half strip. -/
theorem isOpen_lowerStrip : IsOpen (strip ∩ {z : ℂ | z.im < 0}) :=
  isOpen_strip.inter (isOpen_lt continuous_im continuous_const)

/-- The sign of a side chart in the two polygons at it. -/
theorem IsPolygonAtlas.hasSimplexClass (hA : IsPolygonAtlas P e f) (s : P.Side) (hs : s.1 ∈ κ)
    (hp : (P.partner s).1 ∈ κ) {z : ℂ} (hz : z ∈ strip) {b : Bool}
    {μ : homologyAlong ℤ ({f s hs hp z} : Set Y) 2}
    (h : HasSimplexClass (f s hs hp).continuousOn (f s hs hp z) (planeOrientation b) μ) :
    (0 < z.im → HasSimplexClass (e ⟨s.1, hs⟩).continuousOn (f s hs hp z) (planeOrientation b) μ) ∧
      (z.im < 0 → HasSimplexClass (e ⟨(P.partner s).1, hp⟩).continuousOn (f s hs hp z)
        (planeOrientation (b ^^ !P.flipped s)) μ) := by
  have hsub : strip ⊆ (f s hs hp).source := (hA.source_side s hs hp).superset
  constructor <;> intro him
  · obtain ⟨L, hL, hdet⟩ := exists_fderiv_sideExp (sides_ne_zero P s.1) s.2 z
    have := hasSimplexClass_planeChart_change (e ⟨s.1, hs⟩) (f s hs hp) isOpen_upperStrip
      (fun w hw => hsub hw.1) (continuous_sideExp _ _).continuousOn
      (fun w hw => by
        rw [hA.source_disc]
        exact (sideExp_mem_ball (sides_ne_zero P _)).2 hw.2)
      (fun w hw => hA.upper s hs hp w hw.1 hw.2) ⟨hz, him⟩ (r := false) hL
      (iff_of_true hdet rfl) h
    simpa using this
  · obtain ⟨L, hL, hdet⟩ := exists_fderiv_sideExp_turnPlane (sides_ne_zero P (P.partner s).1)
      (P.partner s).2 (P.flipped s) z
    exact hasSimplexClass_planeChart_change (e ⟨(P.partner s).1, hp⟩) (f s hs hp)
      isOpen_lowerStrip (fun w hw => hsub hw.1)
      ((continuous_sideExp _ _).comp (turnPlane _).continuous).continuousOn
      (fun w hw => by
        rw [hA.source_disc]
        exact (sideExp_mem_ball (sides_ne_zero P _)).2 (by
          rw [im_turnPlane]
          have := hw.2
          simp only [mem_ofPred_eq] at this
          linarith))
      (fun w hw => hA.lower s hs hp w hw.1 hw.2) ⟨hz, him⟩ hL hdet h

include hY in
/-- **Locally consistent generators give signs of the polygons.** -/
theorem exists_signs_of_isLocallyConsistent (hA : IsPolygonAtlas P e f)
    {μ : ∀ y : Y, homologyAlong ℤ ({y} : Set Y) 2} (hgen : ∀ y, Submodule.span ℤ {μ y} = ⊤)
    (hμ : IsLocallyConsistent ℤ 2 μ) :
    ∃ ε : κ → Bool, ∀ s hs hp,
      ε ⟨(P.partner s).1, hp⟩ = (ε ⟨s.1, hs⟩ ^^ !P.flipped s) := by
  classical
  have hchart := exists_euclideanChart hY
  have hsgn : ∀ g : OpenPartialHomeomorph ℂ Y, IsPreconnected g.source →
      ∃ b, ∀ u ∈ g.source,
        HasSimplexClass g.continuousOn (g u) (planeOrientation b) (μ (g u)) := by
    intro g hg
    rcases exists_sign_hasSimplexClass finrank_real_complex (hg := g.continuousOn) g.open_source
      hg g.injOn (isOpen_image_planeChart g) hchart hgen hμ (planeOrientation false) with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, fun u hu => by rw [← Bool.not_false, planeOrientation_not]; exact h u hu⟩
  choose ε hε using fun i => hsgn (e i)
    (by rw [hA.source_disc]; exact (convex_ball _ _).isPreconnected)
  refine ⟨ε, fun s hs hp => ?_⟩
  obtain ⟨b, hb⟩ := hsgn (f s hs hp) (by
    rw [hA.source_side]
    exact ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected)
  have hmem : ∀ t : ℝ, (⟨1 / 2, t⟩ : ℂ) ∈ strip := fun t =>
    ⟨by norm_num, by norm_num⟩
  have h₁ : b = ε ⟨s.1, hs⟩ := by
    have hz : (⟨1 / 2, 1⟩ : ℂ) ∈ strip := hmem 1
    have hb' := (hA.hasSimplexClass s hs hp hz
      (hb _ ((hA.source_side s hs hp).superset hz))).1 one_pos
    rw [hA.upper s hs hp _ hz one_pos] at hb'
    refine eq_of_hasSimplexClass hY _ (hgen _) hb' (hε _ _ ?_)
    rw [hA.source_disc]
    exact (sideExp_mem_ball (sides_ne_zero P _)).2 one_pos
  have hz : (⟨1 / 2, -1⟩ : ℂ) ∈ strip := hmem (-1)
  have hneg : (-1 : ℝ) < 0 := by norm_num
  have hb' := (hA.hasSimplexClass s hs hp hz
    (hb _ ((hA.source_side s hs hp).superset hz))).2 hneg
  rw [hA.lower s hs hp _ hz hneg] at hb'
  rw [← h₁]
  refine eq_of_hasSimplexClass hY _ (hgen _) (hε _ _ ?_) hb'
  rw [hA.source_disc]
  exact (sideExp_mem_ball (sides_ne_zero P _)).2 (by rw [im_turnPlane]; norm_num)

variable (e) in
/-- A class at a point has the signs of the polygons: it is the restriction of a class along an
open set around the point that, at each point of a polygon in the set, is that of the sign of the
polygon. -/
def HasSignClass (ε : κ → Bool) (y : Y) (μ : homologyAlong ℤ ({y} : Set Y) 2) : Prop :=
  ∃ (U : Set Y) (z : homologyAlong ℤ U 2), IsOpen U ∧
    (∀ w (hw : w ∈ U),
      Submodule.span ℤ {(homologyAlong.restrict ℤ (singleton_subset_iff.2 hw) 2).hom z} = ⊤) ∧
    (∃ hy : y ∈ U, (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) 2).hom z = μ) ∧
    ∀ i, ∀ u ∈ ball (0 : ℂ) 1, ∀ h : e i u ∈ U,
      HasSimplexClass (e i).continuousOn (e i u) (planeOrientation (ε i))
        ((homologyAlong.restrict ℤ (singleton_subset_iff.2 h) 2).hom z)

include hY in
/-- A point has one class with the signs of the polygons. -/
theorem HasSignClass.unique (hA : IsPolygonAtlas P e f) {ε : κ → Bool} {y : Y}
    {μ μ' : homologyAlong ℤ ({y} : Set Y) 2} (hμ : HasSignClass e ε y μ)
    (hμ' : HasSignClass e ε y μ') : μ = μ' := by
  have hchart := exists_euclideanChart hY
  obtain ⟨U, z, hU, -, ⟨hyU, rfl⟩, hz⟩ := hμ
  obtain ⟨U', z', hU', -, ⟨hyU', rfl⟩, hz'⟩ := hμ'
  obtain ⟨g, hg⟩ := hchart y
  have hev := (homologyAlong.eventually_restrict_eq_iff ℤ g hg (hU.mem_nhds hyU)
    (hU'.mem_nhds hyU') z z').and ((hU.eventually_mem hyU).and (hU'.eventually_mem hyU'))
  obtain ⟨w, hw, hwd⟩ := hA.dense.inter_nhds_nonempty hev
  obtain ⟨h, h1, h2⟩ := hwd
  obtain ⟨i, hi⟩ := mem_iUnion.1 hw
  obtain ⟨u, hu, rfl⟩ :=
    (⟨(e i).symm w, (e i).map_target hi, (e i).right_inv hi⟩ :
      ∃ u ∈ (e i).source, e i u = w)
  have hu' : u ∈ ball (0 : ℂ) 1 := (hA.source_disc i).subset hu
  exact (h h1 h2).1 ((hz i u hu' h1).unique (hz' i u hu' h2) (e i).open_source (e i).injOn)

/-- Points of polygons and of open sides have classes with the signs of the polygons. -/
theorem exists_hasSignClass_of_mem (hA : IsPolygonAtlas P e f) {ε : κ → Bool}
    (hε : ∀ s hs hp, ε ⟨(P.partner s).1, hp⟩ = (ε ⟨s.1, hs⟩ ^^ !P.flipped s)) {y : Y}
    (hy : (∃ i, y ∈ (e i).target) ∨ ∃ s hs hp, y ∈ (f s hs hp).target) :
    ∃ μ, HasSignClass e ε y μ := by
  rcases hy with ⟨i, hy⟩ | ⟨s, hs, hp, hy⟩
  · obtain ⟨U, hU, hyU, hUt, z, hz⟩ := exists_classNhd (e i) ((e i).map_target hy) (ε i)
    rw [(e i).right_inv hy] at hyU
    refine ⟨_, U, z, hU, fun w hw => (hz w hw).1, ⟨hyU, rfl⟩, fun j u hu h => ?_⟩
    obtain rfl : i = j := hA.eq_of_eq i j _ ((hA.source_disc i).subset
      ((e i).map_target (hUt h))) u hu ((e i).right_inv (hUt h))
    exact (hz _ h).2
  · obtain ⟨U, hU, hyU, hUt, z, hz⟩ :=
      exists_classNhd (f s hs hp) ((f s hs hp).map_target hy) (ε ⟨s.1, hs⟩)
    rw [(f s hs hp).right_inv hy] at hyU
    refine ⟨_, U, z, hU, fun w hw => (hz w hw).1, ⟨hyU, rfl⟩, fun j u hu h => ?_⟩
    set q := (f s hs hp).symm (e j u)
    have hq : q ∈ strip := (hA.source_side s hs hp).subset ((f s hs hp).map_target (hUt h))
    have hqe : f s hs hp q = e j u := (f s hs hp).right_inv (hUt h)
    have hne := hA.middle s hs hp q hq j u hu hqe.symm
    clear_value q
    change HasSimplexClass _ _ _
      ((homologyAlong.restrict ℤ (singleton_subset_iff.2 h) 2).hom z)
    revert h
    rw [← hqe]
    intro h
    have hclass := hA.hasSimplexClass s hs hp hq (hz _ h).2
    rcases hne.lt_or_gt with him | him
    · obtain rfl : ⟨(P.partner s).1, hp⟩ = j := hA.eq_of_eq _ j _
        ((sideExp_mem_ball (sides_ne_zero P _)).2 (by rw [im_turnPlane]; linarith)) u hu
        ((hA.lower s hs hp q hq him).symm.trans hqe)
      rw [hε s hs hp]
      exact hclass.2 him
    · obtain rfl : ⟨s.1, hs⟩ = j := hA.eq_of_eq _ j _
        ((sideExp_mem_ball (sides_ne_zero P _)).2 him) u hu
        ((hA.upper s hs hp q hq him).symm.trans hqe)
      exact hclass.1 him

include hY in
/-- A point off the polygons and open sides has a class with their signs: the classes about it
have one sign in a chart. -/
theorem exists_hasSignClass_of_not_mem (hA : IsPolygonAtlas P e f) {ε : κ → Bool}
    (hε : ∀ s hs hp, ε ⟨(P.partner s).1, hp⟩ = (ε ⟨s.1, hs⟩ ^^ !P.flipped s)) {y : Y}
    (hreg : ∀ i, y ∉ (e i).target) : ∃ μ, HasSignClass e ε y μ := by
  have hchart := exists_euclideanChart hY
  obtain ⟨V, hV, hcov⟩ := hA.cover
  obtain ⟨g, hy⟩ := hY y
  set q₀ := g.symm y
  have hq₀ : q₀ ∈ g.source := g.map_target hy
  have hgq₀ : g q₀ = y := g.right_inv hy
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ball q₀ r ⊆ g.source ∩ g ⁻¹' (V \ {y})ᶜ := by
    refine Metric.mem_nhds_iff.1 (inter_mem (g.open_source.mem_nhds hq₀) ?_)
    refine (g.continuousAt hq₀).preimage_mem_nhds (hV.sdiff.isClosed.isOpen_compl.mem_nhds ?_)
    simp [hgq₀]
  set W := ball q₀ r \ {q₀}
  have hW : IsPreconnected W :=
    Metric.isPreconnected_ball_diff_center (by rw [rank_real_complex]; norm_num) _ _
  have hgW : ∀ q ∈ W, q ∈ g.source ∧ g q ∉ V := fun q hq => ⟨(hball hq.1).1, fun hqV =>
    hq.2 (g.injOn (hball hq.1).1 hq₀ ((by_contra fun hne => (hball hq.1).2 ⟨hqV, hne⟩ :
      g q ∈ ({y} : Set Y)).trans hgq₀.symm))⟩
  let T : Bool → Set ℂ := fun b => {q | q ∈ W ∧ ∃ μ, HasSignClass e ε (g q) μ ∧
    HasSimplexClass g.continuousOn (g q) (planeOrientation b) μ}
  have hdisj : ∀ q ∈ T false, q ∉ T true := fun q ⟨hq, μ, hμ, hcl⟩ ⟨_, μ', hμ', hcl'⟩ => by
    rw [← hμ.unique hY hA hμ'] at hcl'
    obtain ⟨U, z, -, hgen, ⟨hqU, rfl⟩, -⟩ := hμ
    exact Bool.false_ne_true (eq_of_hasSimplexClass hY g (hgen _ hqU) hcl hcl')
  have hcover : W ⊆ T false ∪ T true := fun q hq => by
    obtain ⟨μ, hμ⟩ := exists_hasSignClass_of_mem hA hε (hcov _ (hgW q hq).2)
    have hμ' := hμ
    obtain ⟨U, z, -, hgen, ⟨hqU, rfl⟩, -⟩ := hμ
    obtain ⟨b, hb⟩ := exists_hasSimplexClass_of_gen hY g (hgW q hq).1 (hgen _ hqU)
    cases b
    · exact Or.inl ⟨hq, _, hμ', hb⟩
    · exact Or.inr ⟨hq, _, hμ', hb⟩
  have hopen : ∀ b, IsOpen (T b) := fun b => isOpen_iff_mem_nhds.2 fun q ⟨hq, μ, hμ, hcl⟩ => by
    obtain ⟨U, z, hU, hgen, ⟨hqU, rfl⟩, hz⟩ := hμ
    obtain ⟨U', hU', hqU', -, z', hz'⟩ := exists_classNhd g (hgW q hq).1 b
    obtain ⟨g', hg'⟩ := hchart (g q)
    have hev := homologyAlong.eventually_restrict_eq_iff ℤ g' hg' (hU.mem_nhds hqU)
      (hU'.mem_nhds hqU') z z'
    have heq := hcl.unique (hz' _ hqU').2 g.open_source g.injOn
    have ht : Tendsto g (𝓝 q) (𝓝 (g q)) := g.continuousAt (hgW q hq).1
    filter_upwards [ht.eventually hev, ht.eventually (hU.mem_nhds hqU),
      ht.eventually (hU'.mem_nhds hqU'),
      (isOpen_ball.sdiff isClosed_singleton).mem_nhds hq] with v hv hvU hvU' hvW
    refine ⟨hvW, _, ⟨U, z, hU, hgen, ⟨hvU, rfl⟩, hz⟩, ?_⟩
    rw [(hv hvU hvU').2 heq]
    exact (hz' _ hvU').2
  obtain ⟨b, hb⟩ : ∃ b, W ⊆ T b := by
    rcases hW.subset_or_subset (hopen false) (hopen true) (Set.disjoint_left.2 hdisj) hcover
      with h | h
    exacts [⟨_, h⟩, ⟨_, h⟩]
  obtain ⟨U, hU, hyU, hUt, z, hz⟩ := exists_classNhd g hq₀ b
  set U₁ := U ∩ g '' ball q₀ r
  have hU₁ : IsOpen U₁ :=
    hU.inter (g.isOpen_image_of_subset_source isOpen_ball fun q hq => (hball hq).1)
  have hyU₁ : y ∈ U₁ := ⟨hgq₀ ▸ hyU, q₀, mem_ball_self hr, hgq₀⟩
  refine ⟨_, U₁, (homologyAlong.restrict ℤ inter_subset_left 2).hom z, hU₁,
    fun w hw => by rw [homologyAlong.restrict_restrict]; exact (hz w hw.1).1, ⟨hyU₁, rfl⟩,
    fun j u hu h => ?_⟩
  rw [homologyAlong.restrict_restrict]
  obtain ⟨q, hq, hqe⟩ := h.2
  have hqW : q ∈ W := ⟨hq, fun hq' => hreg j (by
    rw [← hgq₀, ← (hq' : q = q₀), hqe]
    exact (e j).map_source ((hA.source_disc j).superset hu))⟩
  obtain ⟨-, hcl⟩ := hb hqW
  rw [hqe] at hcl
  obtain ⟨μ, ⟨U', z', -, -, ⟨huU, rfl⟩, hz'⟩, hcl⟩ := hcl
  rw [(hz _ h.1).2.unique hcl g.open_source g.injOn]
  exact hz' j u hu huU

include hY in
/-- **Locally consistent generators are signs of the polygons.** -/
theorem exists_isLocallyConsistent_iff_signs (hA : IsPolygonAtlas P e f) :
    (∃ μ : ∀ y : Y, homologyAlong ℤ ({y} : Set Y) 2,
        (∀ y, Submodule.span ℤ {μ y} = ⊤) ∧ IsLocallyConsistent ℤ 2 μ) ↔
      ∃ ε : κ → Bool, ∀ s hs hp,
        ε ⟨(P.partner s).1, hp⟩ = (ε ⟨s.1, hs⟩ ^^ !P.flipped s) := by
  classical
  constructor
  · exact fun ⟨_, hgen, hμ⟩ => exists_signs_of_isLocallyConsistent hY hA hgen hμ
  rintro ⟨ε, hε⟩
  have hexists : ∀ y, ∃ μ, HasSignClass e ε y μ := fun y => by
    by_cases hreg : ∃ i, y ∈ (e i).target
    · exact exists_hasSignClass_of_mem hA hε (Or.inl hreg)
    · exact exists_hasSignClass_of_not_mem hY hA hε (not_exists.1 hreg)
  choose μ hμ using hexists
  refine ⟨μ, fun y => ?_, fun y => ?_⟩
  · obtain ⟨U, z, -, hg, ⟨hy, hμy⟩, -⟩ := hμ y
    exact hμy ▸ hg y hy
  · obtain ⟨U, z, hU, hg, ⟨hy, -⟩, hz⟩ := hμ y
    exact ⟨U, hU, hy, z, fun w hw =>
      HasSignClass.unique hY hA ⟨U, z, hU, hg, ⟨hw, rfl⟩, hz⟩ (hμ w)⟩

end NormalSurfaces
