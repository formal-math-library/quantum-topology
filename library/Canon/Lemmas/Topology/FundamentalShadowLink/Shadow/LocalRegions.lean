/-
The regions near a point of a simple polyhedron.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Exclusion

/-!
# The regions near a point

In a chart at a point of a simple polyhedron each sheet of the model belongs to one region.  Two
charts at the same point show the same regions, up to a permutation of the sheets.

## Main results

* `SimplePolyhedron.isRegionNear_iff`, `exists_isRegionNear`: the region of a sheet.
* `SimplePolyhedron.exists_perm_edge`: two charts.
-/

noncomputable section

open Set Topology Filter

namespace SimplePolyhedron

variable {X : Type} [TopologicalSpace X] {x : X} {m : LocalModel}

/-- The points of a region. -/
def regionSet (R : Region X) : Set X :=
  {x | ∃ h : x ∈ pointsOf X .plane, ConnectedComponents.mk ⟨x, h⟩ = R}

/-- The centre of a model, as a point of it. -/
def centre (m : LocalModel) : m.carrier := ⟨0, zero_mem_carrier m⟩

variable {ι : Type*} {B : ι → Set m.carrier} {dir : ι → Fin 3 → ℝ}

/-- Sheets of surface points that meet at the centre, with their directions. -/
structure IsSheets (B : ι → Set m.carrier) (dir : ι → Fin 3 → ℝ) : Prop where
  isFan : IsFan (centre m) B
  mem_plane : ∀ i, ∀ y ∈ B i, y ∈ pointsOf m.carrier .plane
  smul_mem : ∀ i, ∀ s : ℝ, 0 < s → ∃ h : s • dir i ∈ m.carrier, ⟨_, h⟩ ∈ B i

variable {e e' : OpenPartialHomeomorph X m.carrier}

/-- **The region of a sheet**: each sheet lies in one region. -/
theorem exists_eventually_mem_regionSet (hB : IsSheets B dir) (he : IsChartAt e x) (i : ι) :
    ∃ R, ∀ᶠ y in 𝓝 (centre m), y ∈ B i → e.symm y ∈ regionSet R := by
  have hx : e x = centre m := Subtype.ext he.2
  have ht : e.target ∈ 𝓝 (centre m) := hx ▸ e.open_target.mem_nhds (e.map_source he.1)
  obtain ⟨S, hS, hSB, hev⟩ := hB.isFan.exists_isPreconnected i _ ht
  obtain ⟨y₀, hy₀, hy₀S⟩ :=
    ((mem_closure_iff_frequently.1 (hB.isFan.mem_closure i)).and_eventually hev).exists
  have hp : ∀ y ∈ S, e.symm y ∈ pointsOf X .plane := fun y hy =>
    mem_pointsOf_of_mem_source e (e.map_target (hSB hy).2) (by
      rw [e.right_inv (hSB hy).2]
      exact hB.mem_plane i y (hSB hy).1)
  have hpre : IsPreconnected (Subtype.val ⁻¹' (e.symm '' S) : Set (pointsOf X .plane)) := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2]
    · exact hS.image _ (e.continuousOn_symm.mono fun y hy => (hSB hy).2)
    · rintro _ ⟨y, hy, rfl⟩
      exact hp y hy
  refine ⟨ConnectedComponents.mk ⟨_, hp y₀ (hy₀S hy₀)⟩, hev.mono fun y hy hyB =>
    ⟨hp y (hy hyB), ConnectedComponents.coe_eq_coe'.2 ?_⟩⟩
  exact hpre.subset_connectedComponent ⟨y₀, hy₀S hy₀, rfl⟩ ⟨y, hy hyB, rfl⟩

/-- Going out from the centre one stays in the sheet. -/
theorem eventually_smul (hB : IsSheets B dir) (he : IsChartAt e x) (i : ι)
    {P : m.carrier → Prop} (hP : ∀ᶠ y in 𝓝 (centre m), y ∈ B i → P y) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ y ∈ e.target, (y : Fin 3 → ℝ) = s • dir i ∧ P y := by
  have hx : e x = centre m := Subtype.ext he.2
  have ht : e.target ∈ 𝓝 (centre m) := hx ▸ e.open_target.mem_nhds (e.map_source he.1)
  have hc : Tendsto (fun s : ℝ => s • dir i) (𝓝[>] 0) (𝓝 (centre m : Fin 3 → ℝ)) := by
    have : Continuous fun s : ℝ => s • dir i := continuous_id.smul continuous_const
    exact (this.tendsto' 0 _ (zero_smul _ _)).mono_left inf_le_left
  have h := hP.and ht
  rw [nhds_subtype_eq_comap, eventually_comap] at h
  filter_upwards [hc.eventually h, self_mem_nhdsWithin] with s hs hs0
  obtain ⟨hmem, hsB⟩ := hB.smul_mem i s hs0
  exact ⟨⟨_, hmem⟩, (hs _ rfl).2, rfl, (hs _ rfl).1 hsB⟩

/-- **The region near the centre in a direction** is the region of the sheet. -/
theorem isRegionNear_iff (hB : IsSheets B dir) (he : IsChartAt e x) (i : ι) (R : Region X) :
    IsRegionNear e (dir i) R ↔ ∀ᶠ y in 𝓝 (centre m), y ∈ B i → e.symm y ∈ regionSet R := by
  have key : ∀ R, (∀ᶠ y in 𝓝 (centre m), y ∈ B i → e.symm y ∈ regionSet R) →
      IsRegionNear e (dir i) R := fun R h => eventually_smul hB he i h
  refine ⟨fun h => ?_, key R⟩
  obtain ⟨R', hR'⟩ := exists_eventually_mem_regionSet hB he i
  obtain ⟨s, ⟨y, -, hy, h1, h2⟩, ⟨z, -, hz, h3, h4⟩⟩ := (h.and (key R' hR')).exists
  obtain rfl : y = z := Subtype.ext (hy.trans hz.symm)
  obtain rfl : R = R' := h2.symm.trans h4
  exact hR'

theorem exists_isRegionNear (hB : IsSheets B dir) (he : IsChartAt e x) (i : ι) :
    ∃ R, IsRegionNear e (dir i) R :=
  (exists_eventually_mem_regionSet hB he i).imp fun R h => (isRegionNear_iff hB he i R).2 h

theorem eq_of_isRegionNear {v : Fin 3 → ℝ} {R R' : Region X} (h : IsRegionNear e v R)
    (h' : IsRegionNear e v R') : R = R' := by
  obtain ⟨s, ⟨y, -, hy, h1, h2⟩, ⟨z, -, hz, h3, h4⟩⟩ := (h.and h').exists
  obtain rfl : y = z := Subtype.ext (hy.trans hz.symm)
  exact h2.symm.trans h4

/-- Corresponding sheets of two charts belong to the same region. -/
theorem isRegionNear_iff_of_eventually (hB : IsSheets B dir) (he : IsChartAt e x)
    (he' : IsChartAt e' x) {i j : ι}
    (hij : ∀ᶠ y in 𝓝 (centre m), y ∈ B i → (e.symm.trans e') y ∈ B j) (R : Region X) :
    IsRegionNear e (dir i) R ↔ IsRegionNear e' (dir j) R := by
  have hx : e x = centre m := Subtype.ext he.2
  have hx' : e' x = centre m := Subtype.ext he'.2
  have hs : e.symm (centre m) = x := by rw [← hx, e.left_inv he.1]
  have ht : e.target ∈ 𝓝 (centre m) := hx ▸ e.open_target.mem_nhds (e.map_source he.1)
  have hsymm : Tendsto e.symm (𝓝 (centre m)) (𝓝 x) := by
    rw [← hx]
    exact e.tendsto_symm he.1
  have hφ : Tendsto (e.symm.trans e') (𝓝 (centre m)) (𝓝 (centre m)) := by
    have h1 : Tendsto e' (𝓝 x) (𝓝 (centre m)) := hx' ▸ e'.continuousAt he'.1
    exact h1.comp hsymm
  have key : ∀ R, IsRegionNear e' (dir j) R → IsRegionNear e (dir i) R := fun R h => by
    rw [isRegionNear_iff hB he]
    filter_upwards [hφ.eventually ((isRegionNear_iff hB he' j R).1 h), hij,
      hsymm.eventually (e'.open_source.mem_nhds he'.1)] with y h1 h2 h3 hy
    have := h1 (h2 hy)
    rwa [OpenPartialHomeomorph.coe_trans, Function.comp_apply, e'.left_inv h3] at this
  refine ⟨fun h => ?_, key R⟩
  obtain ⟨R', hR'⟩ := exists_isRegionNear hB he' j
  rwa [eq_of_isRegionNear h (key R' hR')]

/-- The wings of a triple line. -/
theorem isSheets_edge : IsSheets (m := .edge) edgeSheet wing := by
  refine ⟨isFan_edge, fun k y hy => mem_plane_of_mem_edgeSheet hy, fun k s hs => ?_⟩
  have h : s • wing k = edgePoint 0 (Pi.single k s) := by
    funext i
    fin_cases k <;> fin_cases i <;> simp [edgePoint, wing]
  rw [h]
  refine ⟨edgePoint_mem (isWingVector_single k hs.le) _, ?_⟩
  show 0 < edgeCoord (edgePoint 0 (Pi.single k s)) k
  rw [edgeCoord_edgePoint (isWingVector_single k hs.le)]
  simpa using hs

/-- **Two charts at a point of a triple line** show the same regions, up to a permutation. -/
theorem exists_perm_edge {e e' : OpenPartialHomeomorph X LocalModel.edge.carrier}
    (he : IsChartAt e x) (he' : IsChartAt e' x) : ∃ σ : Equiv.Perm (Fin 3), ∀ k R,
      IsRegionNear e (wing k) R ↔ IsRegionNear e' (wing (σ k)) R := by
  have hx : e x = edgeZero := Subtype.ext he.2
  have hs : edgeZero ∈ (e.symm.trans e').source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hx ▸ e.map_source he.1, ?_⟩
    rw [mem_preimage, ← hx, e.left_inv he.1]
    exact he'.1
  have h0 : (e.symm.trans e') edgeZero = edgeZero := Subtype.ext (by
    show (e' (e.symm edgeZero) : Fin 3 → ℝ) = 0
    rw [← hx, e.left_inv he.1, he'.2])
  obtain ⟨σ, hσ⟩ := isFan_edge.exists_equiv isFan_edge _ hs h0 <| by
    filter_upwards [(e.symm.trans e').open_source.mem_nhds hs] with y hy
    rw [← mem_plane_iff_edge, ← mem_plane_iff_edge, mem_pointsOf_iff_of_mem_source _ hy]
  exact ⟨σ, fun k R => isRegionNear_iff_of_eventually isSheets_edge he he' (hσ k) R⟩

/-- The sectors of a vertex. -/
theorem isSheets_vertex : IsSheets (m := .vertex)
    (fun s : {s : Finset (Fin 4) // s.card = 2} => vertexSheet s.1)
    fun s => ∑ i ∈ s.1, tetVertex i := by
  refine ⟨isFan_vertex le_rfl, fun s y hy => (mem_plane_iff_vertex y).2 ⟨s, hy⟩, fun s r hr => ?_⟩
  set a : Fin 4 → ℝ := fun i => if i ∈ s.1 then r else 0
  have h : r • ∑ i ∈ s.1, tetVertex i = vertexPoint a := by
    rw [vertexPoint_eq, Finset.smul_sum]
    simp [a, ite_smul, Finset.sum_ite_mem]
  have ha : IsSectorVector a := isSectorVector_of_card s.2.le
    (fun i => by simp only [a]; split_ifs; exacts [hr.le, le_rfl]) fun i hi => if_neg hi
  rw [h]
  refine ⟨vertexPoint_mem ha, fun i => ?_⟩
  obtain ⟨k, l, -, hk, -⟩ := ha.2
  show 0 < vertexCoord (vertexPoint a) i ↔ _
  rw [vertexCoord_vertexPoint ha.1 hk]
  by_cases hi : i ∈ s.1 <;> simp [a, hi, hr]

/-- The points of triple lines in the model of a vertex are those of the rays. -/
theorem mem_edge_iff_vertex (y : LocalModel.vertex.carrier) :
    y ∈ pointsOf LocalModel.vertex.carrier .edge ↔
      ∃ s : {s : Finset (Fin 4) // s.card = 1}, y ∈ vertexSheet s.1 := by
  constructor
  · intro h
    obtain ⟨s, hs, hy⟩ := exists_mem_vertexSheet y
    interval_cases hc : s.card
    · rw [Finset.card_eq_zero] at hc
      subst hc
      have h0 : vertexCoord y = 0 := funext fun i =>
        le_antisymm (not_lt.1 fun h => by simpa using (hy i).1 h) (vertexCoord_nonneg _ _)
      have hv : y ∈ pointsOf LocalModel.vertex.carrier .vertex := by
        refine ⟨OpenPartialHomeomorph.refl _, mem_univ _, ?_⟩
        show (y : Fin 3 → ℝ) = 0
        rw [← vertexPoint_vertexCoord y, h0, vertexPoint_zero]
      exact absurd h (notMem_of_mem_vertex hv).2.2
    · exact ⟨⟨s, hc⟩, hy⟩
    · exact absurd ((mem_plane_iff_vertex y).2 ⟨⟨s, hc⟩, hy⟩) (notMem_of_mem_edge h).1
  · rintro ⟨⟨s, hs⟩, hy⟩
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hs
    exact mem_edge_of_mem_vertexSheet hy

/-- A ray lies in the closure of the sectors beside it. -/
theorem mem_closure_vertexSheet {i : Fin 4} {s : Finset (Fin 4)} (hs : s.card = 2) (hi : i ∈ s)
    {y : LocalModel.vertex.carrier} (hy : y ∈ vertexSheet {i}) : y ∈ closure (vertexSheet s) := by
  let a : ℝ → Fin 4 → ℝ := fun r k => if k ∈ s then vertexCoord y k + max r 0 else 0
  have hpos : ∀ r k, 0 ≤ a r k := fun r k => by
    simp only [a]
    split_ifs
    exacts [add_nonneg (vertexCoord_nonneg _ _) (le_max_right _ _), le_rfl]
  have ha : ∀ r, IsSectorVector (a r) := fun r =>
    isSectorVector_of_card hs.le (hpos r) fun k hk => if_neg hk
  have hc : Continuous fun r : ℝ =>
      (⟨vertexPoint (a r), vertexPoint_mem (ha r)⟩ : LocalModel.vertex.carrier) := by
    refine Continuous.subtype_mk (continuous_vertexPoint.comp (continuous_pi fun k => ?_)) _
    simp only [a]
    split_ifs
    exacts [continuous_const.add (continuous_id.max continuous_const), continuous_const]
  have h0 : (⟨vertexPoint (a 0), vertexPoint_mem (ha 0)⟩ : LocalModel.vertex.carrier) = y := by
    refine Subtype.ext ?_
    conv_rhs => rw [← vertexPoint_vertexCoord y]
    show vertexPoint _ = _
    congr 1
    funext k
    simp only [a, max_self, add_zero]
    split_ifs with hk
    · rfl
    · refine le_antisymm (vertexCoord_nonneg _ _) (not_lt.1 fun h => hk ?_)
      rwa [Finset.mem_singleton.1 ((hy k).1 h)]
  have ht := (hc.tendsto' 0 _ h0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with r hr k
  have hr' : (0 : ℝ) < r := hr
  obtain ⟨l, -, -, hl, -⟩ := (ha r).2
  show 0 < vertexCoord (vertexPoint (a r)) k ↔ _
  rw [vertexCoord_vertexPoint (hpos r) hl]
  simp only [a]
  split_ifs with hk
  · exact ⟨fun _ => hk, fun _ => add_pos_of_nonneg_of_pos (vertexCoord_nonneg _ _)
      (lt_max_of_lt_left hr')⟩
  · exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h hk⟩

/-- **Two charts at a vertex** show the same regions, up to a permutation of the corners. -/
theorem exists_perm_vertex {e e' : OpenPartialHomeomorph X LocalModel.vertex.carrier}
    (he : IsChartAt e x) (he' : IsChartAt e' x) : ∃ σ : Equiv.Perm (Fin 4), ∀ i j, i ≠ j → ∀ R,
      IsRegionNear e (tetVertex i + tetVertex j) R ↔
        IsRegionNear e' (tetVertex (σ i) + tetVertex (σ j)) R := by
  have hx : e x = vertexZero := Subtype.ext he.2
  set φ := e.symm.trans e' with hφ
  have hs : vertexZero ∈ φ.source := by
    rw [hφ, OpenPartialHomeomorph.trans_source]
    refine ⟨hx ▸ e.map_source he.1, ?_⟩
    rw [mem_preimage, ← hx, e.left_inv he.1]
    exact he'.1
  have h0 : φ vertexZero = vertexZero := Subtype.ext (by
    show (e' (e.symm vertexZero) : Fin 3 → ℝ) = 0
    rw [← hx, e.left_inv he.1, he'.2])
  obtain ⟨τ, hτ⟩ := (isFan_vertex (n := 2) le_rfl).exists_equiv (isFan_vertex le_rfl) φ hs h0 <| by
    filter_upwards [φ.open_source.mem_nhds hs] with y hy
    rw [← mem_plane_iff_vertex, ← mem_plane_iff_vertex, mem_pointsOf_iff_of_mem_source _ hy]
  obtain ⟨ρ, hρ⟩ := (isFan_vertex (n := 1) one_le_two).exists_equiv (isFan_vertex one_le_two) φ hs
    h0 <| by
      filter_upwards [φ.open_source.mem_nhds hs] with y hy
      rw [← mem_edge_iff_vertex, ← mem_edge_iff_vertex, mem_pointsOf_iff_of_mem_source _ hy]
  let f : Fin 4 ≃ {s : Finset (Fin 4) // s.card = 1} := Equiv.ofBijective
    (fun i => ⟨{i}, Finset.card_singleton i⟩) ⟨fun i j h => by simpa using h, fun ⟨s, hs⟩ => by
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hs
      exact ⟨i, rfl⟩⟩
  let σ : Equiv.Perm (Fin 4) := f.trans (ρ.trans f.symm)
  have hσ : ∀ i, ρ (f i) = f (σ i) := fun i => (f.apply_symm_apply _).symm
  -- a sector goes to the sector between the images of its rays
  have hmem : ∀ s : {s : Finset (Fin 4) // s.card = 2}, ∀ i ∈ s.1, σ i ∈ (τ s).1 := by
    intro s i hi
    obtain ⟨y, hy, hy1, hy2, hy3⟩ := ((mem_closure_iff_frequently.1
      (vertexZero_mem_closure (s := {i}) (by simp))).and_eventually
        ((hρ (f i)).and ((hτ s).eventually_nhds.and (φ.open_source.mem_nhds hs)))).exists
    have h1 : φ y ∈ vertexSheet {σ i} := by
      have := hy1 hy
      rwa [hσ] at this
    have h2 : ∀ᶠ z : LocalModel.vertex.carrier in 𝓝 (φ y), 0 < vertexCoord z (σ i) := by
      filter_upwards [(isOpen_vertexCoord_pos {σ i}).mem_nhds fun k hk => (h1 k).2 hk] with z hz
        using hz _ (Finset.mem_singleton_self _)
    obtain ⟨z, hz, hz1, hz2⟩ := ((mem_closure_iff_frequently.1
      (mem_closure_vertexSheet s.2 hi hy)).and_eventually
        (hy2.and ((φ.continuousAt hy3).eventually h2))).exists
    exact (hz1 hz _).1 hz2
  refine ⟨σ, fun i j hij R => ?_⟩
  have hτs : (τ ⟨{i, j}, Finset.card_pair hij⟩).1 = {σ i, σ j} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro k hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact hmem _ _ (Finset.mem_insert_self _ _)
      · rw [Finset.mem_singleton.1 hk]
        exact hmem _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · rw [(τ _).2, Finset.card_pair (σ.injective.ne hij)]
  have := isRegionNear_iff_of_eventually isSheets_vertex he he'
    (hτ ⟨{i, j}, Finset.card_pair hij⟩) R
  rwa [hτs, Finset.sum_pair hij, Finset.sum_pair (σ.injective.ne hij)] at this

/-- The one side of a boundary line. -/
theorem isSheets_boundaryPlane : IsSheets (m := .boundaryPlane)
    (fun _ : Unit => {y : LocalModel.boundaryPlane.carrier | 0 < (y : Fin 3 → ℝ) 1})
    fun _ => wing 0 := by
  have himage : Subtype.val '' {y : LocalModel.boundaryPlane.carrier | 0 < (y : Fin 3 → ℝ) 1} =
      {y : Fin 3 → ℝ | y 2 = 0 ∧ 0 < y 1} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(mem_boundaryPlane_carrier_iff.1 z.2).1, hz⟩
    · rintro ⟨h2, h1⟩
      exact ⟨⟨y, mem_boundaryPlane_carrier_iff.2 ⟨h2, h1.le⟩⟩, h1, rfl⟩
  have hdir : ∀ s : ℝ, 0 < s → ∃ h : s • wing 0 ∈ LocalModel.boundaryPlane.carrier,
      (⟨_, h⟩ : LocalModel.boundaryPlane.carrier) ∈
        {y : LocalModel.boundaryPlane.carrier | 0 < (y : Fin 3 → ℝ) 1} := fun s hs =>
    ⟨mem_boundaryPlane_carrier_iff.2 (by simp [wing, hs.le]), by simpa [wing] using hs⟩
  refine ⟨isFan_of_convex (fun _ => ?_) (fun _ => ?_) (fun _ _ _ _ _ => rfl) fun _ =>
    ⟨univ, isOpen_univ, subset_univ _, fun _ _ => rfl⟩, fun _ y hy => mem_plane_of_boundaryPlane hy,
    fun _ => hdir⟩
  · rw [himage]
    rintro x ⟨hx2, hx1⟩ y ⟨hy2, hy1⟩ a b ha hb hab
    refine ⟨by simp [hx2, hy2], ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      subst this
      linarith
    · nlinarith [mul_pos ha hx1, mul_nonneg hb hy1.le]
  · have hc : Continuous fun s : ℝ => (⟨max s 0 • wing 0, mem_boundaryPlane_carrier_iff.2
        (by simp [wing])⟩ : LocalModel.boundaryPlane.carrier) :=
      ((continuous_id.max continuous_const).smul continuous_const).subtype_mk _
    have h0 : (⟨max (0 : ℝ) 0 • wing 0, mem_boundaryPlane_carrier_iff.2 (by simp [wing])⟩ :
        LocalModel.boundaryPlane.carrier) = centre .boundaryPlane := Subtype.ext (by simp [centre])
    refine mem_closure_of_tendsto ((hc.tendsto' 0 _ h0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (0 : ℝ) < s := hs
    simp [wing, hs']

end SimplePolyhedron
