/-
Graphs inserted at boundary circles, piecewise linear and topological.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.Circles
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.InsertedNear
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.ShowsStack
import Canon.Lemmas.Published5.StringNet.InsertionNear

/-!
# Insertions at boundary circles

Graphs on the annulus are inserted at the boundary circles of a surface in two ways: piecewise
linear graphs whose legs run from one circle to the other, and topological graphs whose legs all run
out of the annulus. When the legs of the latter are turned, the results are the same up to a change
of the radius in the collars.

## Main results

* `Links5.StringNet.toSpace_insertedGraph`: the classes of the two results agree.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open FurtherNotions.StringNetUnion Published5.StringNet
open scoped Manifold

noncomputable section

namespace Links5.StringNet

open Canon.StringNet (BoundaryValue annulusValue annulus closedAnnulus innerRadius outerRadius
  radialMap annulusPoint innerRadius_mem outerRadius_mem isRadiusChange_innerRadius
  isRadiusChange_outerRadius norm_radialMap radialMap_radialMap collarShrink DiscFamily)

universe w s t v u

attribute [local instance] PivotalCategoryB.toOther

theorem planeMap_mem_closedAnnulus {y : Cylinder} (hy : y.2 ∈ Icc (-1 : ℝ) 2) :
    planeMap y ∈ closedAnnulus := by
  change 1 ≤ ‖_‖ ∧ ‖_‖ ≤ 2
  rw [norm_planeMap (hy.2.trans_lt (by norm_num))]
  constructor <;> linarith [hy.1, hy.2]

/-- The points of the plane are moved by a change of the radius. -/
theorem exists_radialMap_eq {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r) {z : ℂ} (h : f r = ‖z‖) (hz : z ≠ 0) :
    ∃ w, ‖w‖ = r ∧ radialMap f w = z := by
  have hz := norm_ne_zero_iff.2 hz
  have hw : ‖((r / ‖z‖ : ℝ) : ℂ) * z‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hz]
  refine ⟨_, hw, ?_⟩
  rw [radialMap, hw, h, ← mul_assoc, ← Complex.ofReal_mul, div_mul_div_cancel₀ hr.ne', div_self hz,
    Complex.ofReal_one, one_mul]

/-- Pushing inwards keeps the points off the collars. -/
theorem collarShrink_eq_self {T : Type*} {A : Type} {c : A → ℂ → T}
    (hc : InjOn (fun x : A × ℂ => c x.1 x.2) (univ ×ˢ closedAnnulus)) {x : T}
    (hx : collarRadius c x = 1) : collarShrink c x = x := by
  by_cases h : ∃ a z, z ∈ closedAnnulus ∧ c a z = x
  · obtain ⟨a, z, hz, rfl⟩ := h
    rw [collarRadius_apply hc a hz] at hx
    rw [collarShrink_apply hc a hz, Canon.StringNet.radialMap_congr (g := id)
      (by simp [hx, (innerRadius_mem (r := 1)).2.2.1]), Canon.StringNet.radialMap_id]
  · exact dif_neg h

variable {T : Type t} [TopologicalSpace T] {o : Canon.SurfaceOrientation T} {A : Type}

/-- The map `φ` changes the radius in the collars as it does in a stack on the plane annulus. -/
structure IsStackMove (d : DiscFamily o A) (φ : T → T) : Prop where
  /-- It is continuous. -/
  continuous : Continuous φ
  /-- It is injective. -/
  injective : Function.Injective φ
  /-- It changes the radius in the collars. -/
  collar : ∀ a, ∀ z ∈ closedAnnulus, φ (d.collar a z) = d.collar a (radialMap stackRadius z)
  /-- It fixes the other points. -/
  fixes : ∀ x, collarRadius d.collar x = 1 → φ x = x

variable [T2Space T] [Fintype A] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] {d : DiscFamily o A}
  {V W : A → BoundaryValue Circle C}

/-- A change of the radius in the collars keeps the class of a graph. -/
theorem exists_isStackMove (k : Type w) [Field k] [Linear k C]
    (G : Canon.StringNet.ColouredGraph o d.holed (d.circlesValue W)) :
    ∃ φ, IsStackMove d φ ∧ ∃ M : Canon.StringNet.ColouredGraph o d.holed (d.circlesValue W),
      closeData M.toGraphData = mapData φ (closeData G.toGraphData) ∧
        Canon.StringNet.toSpace k _ _ _ M = Canon.StringNet.toSpace k _ _ _ G := by
  have hr : ∀ r ≤ (5 / 4 : ℝ), stackRadius r = r := fun r hr => by
    have h₁ : 3 * r - 5 / 2 ≤ r := by linarith
    have h₂ : r ≤ 3 / 4 * r + 3 / 8 := by linarith
    have h₃ : r ≤ 1 / 6 * r + 4 / 3 := by linarith
    rw [stackRadius, max_eq_left h₁]
    exact min_eq_left (le_max_of_le_left (le_min (le_max_of_le_left h₂) (le_max_of_le_left h₃)))
  obtain ⟨H, hH, h1, h2, h3⟩ := exists_isMoveFamily_radialMap d isRadiusChange_stackRadius
    (b := 5 / 4) (by norm_num) hr
  have h3 := h3 stackRadius_two
  have hM : Canon.StringNet.IsMoveFamily o d.holed (range (d.circlesValue W).point) H :=
    { continuous := hH.continuous
      isMove := fun t =>
        { hH.isMove t with
          mapsTo := fun x hx => by
            by_contra h
            exact h (mem_of_eq_of_mem ((hH.isMove t).injective (h3 t _ h)) hx)
          fixes := by
            rintro _ ⟨b, rfl⟩
            exact h3 t _ (point_notMem_holed b) }
      zero := hH.zero }
  refine ⟨H 1, ⟨(hH.isMove 1).continuous, (hH.isMove 1).injective, h1, fun x hx => ?_⟩,
    G.mapMove (hM.isMove 1), closeData_mapMove _ _, ((G.isIsotopic_mapMove hM).toSpace_eq k).symm⟩
  by_cases hc : ∃ a, ∃ z ∈ closedAnnulus, d.collar a z = x
  · obtain ⟨a, z, hz, rfl⟩ := hc
    rw [collarRadius_apply (injOn_collar d) a hz] at hx
    rw [h1 a z hz, Canon.StringNet.radialMap_congr (g := id) (by simp [hx, stackRadius_one]),
      Canon.StringNet.radialMap_id]
  · by_cases hd : x ∈ d.holed
    · refine h2 1 x fun a z hz hzx => ?_
      rcases le_or_gt ‖z‖ 1 with h | h
      · exact hd (mem_iUnion.2 ⟨a, z, mem_closedBall_zero_iff.2 h, hzx⟩)
      · have hz0 := one_pos.trans h
        refine hc ⟨a, 2 / z, ?_, ?_⟩
        · change 1 ≤ ‖2 / z‖ ∧ ‖2 / z‖ ≤ 2
          rw [norm_div, Complex.norm_ofNat]
          exact ⟨(one_le_div hz0).2 (mem_closedBall_zero_iff.1 hz), div_le_self zero_le_two h.le⟩
        · rw [DiscFamily.collar, div_div_cancel₀ two_ne_zero, hzx]
    · exact h3 1 x hd

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  {σ : SurfaceOrientation S} {c : Collars σ A} {f : S → T}

omit [T2Space T] [Fintype A] in
theorem IsHoled.injOn (h : IsHoled c d f) : InjOn f (⋃ a, c.map a '' {x | x.2 < -1})ᶜ :=
  injOn_iff_injective.2 h.isEmbedding.injective

omit [T2Space T] [Fintype A] in
theorem IsHoled.continuousOn (h : IsHoled c d f) :
    ContinuousOn f (⋃ a, c.map a '' {x | x.2 < -1})ᶜ :=
  continuousOn_iff_continuous_domRestrict.2 h.isEmbedding.continuous

omit [Fintype A] in
/-- The points that are not too far down in the collars. -/
theorem mem_above {u : S} : u ∈ (⋃ a, c.map a '' {x | x.2 < -1})ᶜ ↔
    ∀ a y, c.map a y = u → -1 ≤ y.2 := by
  simp only [mem_compl_iff, mem_iUnion, not_exists, mem_image, not_and, mem_ofPred_eq]
  exact forall_congr' fun a => forall_congr' fun y =>
    ⟨fun h e => not_lt.1 fun hy => h hy e, fun h hy e => (h e).not_gt hy⟩

omit [Fintype A] in
theorem map_mem_above {a : A} {y : Cylinder} (hy : -1 ≤ y.2) :
    c.map a y ∈ (⋃ a, c.map a '' {x | x.2 < -1})ᶜ :=
  mem_above.2 fun _ _ e => (c.eq_of_map_eq e).2 ▸ hy

omit [T2Space T] [Fintype A] in
/-- Above the height `2` in the collars and off them the radius is `1`. -/
theorem IsHoled.collarRadius_eq_one (h : IsHoled c d f) {u : S}
    (hu : ∀ a y, c.map a y = u → 2 ≤ y.2) : collarRadius d.collar (f u) = 1 := by
  by_contra hn
  obtain ⟨a, z, hz, hza, hr⟩ := exists_of_collarRadius_ne hn
  obtain ⟨y, hy, rfl⟩ := exists_planeMap_eq (norm_pos_iff.1 (one_pos.trans_le hz.1))
  have hy' : y.2 ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hz.2], by linarith [hz.1]⟩
  rw [← h.collar a y hy'] at hza
  have := hu a y (h.injOn (map_mem_above hy'.1) (mem_above.2 fun a y e => by
    linarith [hu a y e]) hza)
  exact hn (hr.symm.trans (by linarith [hz.1]))

omit [Fintype A] [Preadditive C] [PivotalCategoryB C] in
/-- Parts of graphs on the surface with collars, on the surface less discs. -/
theorem IsHoled.near (h : IsHoled c d f) {D D' : GraphData C S} (hc : IsCompact D.support)
    (hc' : IsCompact D'.support) (hD : D.support ⊆ (⋃ a, c.map a '' {x | x.2 < -1})ᶜ)
    (hD' : D'.support ⊆ (⋃ a, c.map a '' {x | x.2 < -1})ᶜ) {u : S}
    (hu : u ∈ (⋃ a, c.map a '' {x | x.2 < -1})ᶜ) (hn : AgreeNear u D D') :
    AgreeNear (f u) (mapData f D) (mapData f D') :=
  agreeNear_image_of_isCompact h.continuousOn h.injOn hc hc' hD hD' hu hn

variable [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {φ : T → T}
  {Γ : GraphWithLegs σ c.interior (c.value fun a => listed (V a))}
  {G : Canon.StringNet.ColouredGraph o d.holed (d.circlesValue V)}
  {F : ∀ a, Canon.StringNet.ColouredGraph Canon.SurfaceOrientation.plane annulus
    (annulusValue (V a) (W a))} {M : Canon.StringNet.ColouredGraph o d.holed (d.circlesValue W)}

/-- A part of a graph with inserted annulus graphs after the change of the radius. -/
theorem IsStackMove.near (hφ : IsStackMove d φ)
    (hM : closeData M.toGraphData = mapData φ (closeData (insertedGraph G F).toGraphData))
    {D : GraphData C T} (hc : IsCompact D.support) {w : T}
    (h : AgreeNear w D (closeData (insertedGraph G F).toGraphData)) :
    AgreeNear (φ w) (mapData φ D) (closeData M.toGraphData) := by
  rw [hM]
  exact agreeNear_image_of_isCompact hφ.continuous.continuousOn hφ.injective.injOn hc
    (isCompact_support_close _) (subset_univ _) (subset_univ _) (mem_univ w) h

/-- Away from the lower halves of the collars the two results agree. -/
theorem agreeNear_pushed (h : IsHoled c d f) (hφ : IsStackMove d φ)
    (hM : closeData M.toGraphData = mapData φ (closeData (insertedGraph G F).toGraphData))
    (hG : (mapData f Γ.toGraphData).AgreeOutside (closeData G.toGraphData) ∅)
    (N : ∀ a, AnnulusGraph (listed (V a)) (listed (W a))) {u : S}
    (hu : ∀ a y, c.map a y = u → 1 / 2 < y.2) :
    AgreeNear (f u) (mapData f (collarInsertion Γ N).toGraphData) (closeData M.toGraphData) := by
  have h₁ : AgreeNear (f u) (mapData f (collarInsertion Γ N).toGraphData)
      (mapData f (c.pushedGraph Γ).toGraphData) :=
    h.near (isCompact_support (collarInsertion Γ N).toColouredGraph) (isCompact_support _)
      (fun u hu => mem_above.2 fun a y e => (c.height_of_map_mem _ (e ▸ hu)).1)
      (fun u hu => mem_above.2 fun a y e => by
        linarith [(c.height_of_mem_pushedGraph Γ (e ▸ hu)).1])
      (mem_above.2 fun a y e => by linarith [hu a y e]) (c.insertion_near_pushed Γ N hu)
  have h₂ : (mapData f (c.pushedGraph Γ).toGraphData).AgreeOutside
      (mapData (φ ∘ collarShrink d.collar ∘ f) Γ.toGraphData) ∅ :=
    agreeOutside_mapData_congr Γ.toGraphData (φ := f ∘ c.shift squeezeUp) (fun u hu => by
      change f (c.shift squeezeUp u) = φ (collarShrink d.collar (f u))
      by_cases h2 : ∃ a y, c.map a y = u ∧ y.2 ≤ 2
      · obtain ⟨a, y, rfl, h2⟩ := h2
        have h1 := (c.height_of_map_mem Γ hu).1
        have hs : (heightMap squeezeUp y).2 ∈ Icc (-1 : ℝ) 2 :=
          ⟨h1.trans (le_max_left _ _), max_le h2 (by linarith)⟩
        have hz := innerRadius_mem.1 (planeMap_mem_closedAnnulus ⟨h1, h2⟩)
        rw [← norm_radialMap isRadiusChange_innerRadius] at hz
        rw [c.shift_map, h.collar a y ⟨h1, h2⟩, h.collar a _ hs, collarShrink_apply
          (injOn_collar d) a (planeMap_mem_closedAnnulus ⟨h1, h2⟩), hφ.collar a _
            ⟨hz.1, hz.2.trans (by norm_num)⟩, radialMap_radialMap isRadiusChange_innerRadius]
        exact congrArg (d.collar a) (radialMap_planeMap (f := stackRadius ∘ innerRadius)
          (by linarith) (stackRadius_innerRadius ⟨h1, h2⟩)).symm
      · have h2 : ∀ a y, c.map a y = u → 2 ≤ y.2 := fun a y e =>
          (not_le.1 fun h => h2 ⟨a, y, e, h⟩).le
        have h1 := h.collarRadius_eq_one h2
        rw [collarShrink_eq_self (injOn_collar d) h1, hφ.fixes _ h1]
        rcases c.exists_or_forall u with ⟨a, y, rfl⟩ | hu
        · rw [c.shift_map]
          exact congrArg (fun y => f (c.map a y)) (Prod.ext rfl
            (max_eq_left (by linarith [h2 a y rfl])))
        · rw [c.shift_of_forall _ hu]) ∅
  have h₃ := mapData_agree (φ ∘ collarShrink d.collar) hG
  obtain ⟨w, hw, hwu⟩ : ∃ w, collarRadius d.collar w < 3 / 2 ∧ φ w = f u := by
    by_cases h2 : ∃ a y, c.map a y = u ∧ y.2 < 2
    · obtain ⟨a, y, rfl, h2⟩ := h2
      have h1 := hu a y rfl
      obtain ⟨w, hw, hwy⟩ := exists_radialMap_planeMap (x := y) one_pos (by norm_num)
        stackRadius_one stackRadius_three_halves ⟨by linarith, by linarith⟩
      have hw' : w ∈ closedAnnulus := ⟨hw.1.le, hw.2.le.trans (by norm_num)⟩
      exact ⟨d.collar a w, (collarRadius_apply (injOn_collar d) a hw').trans_lt hw.2,
        (hφ.collar a w hw').trans ((congrArg _ hwy).trans (h.collar a y
          ⟨by linarith, h2.le⟩).symm)⟩
    · have h1 := h.collarRadius_eq_one (u := u) fun a y e => not_lt.1 fun h => h2 ⟨a, y, e, h⟩
      exact ⟨f u, by norm_num [h1], hφ.fixes _ h1⟩
  have h₄ := hφ.near hM (D := mapData (collarShrink d.collar) (closeData G.toGraphData)) (by
      rw [support_mapData]
      refine (isCompact_support_close G).image_of_continuousOn (continuousOn_collarShrink.mono ?_)
      intro x hx
      rcases support_closeData G hx with hx | ⟨b, rfl⟩
      · exact holed_subset_offDiscs hx
      · obtain ⟨x | x, rfl⟩ := (d.circlesEnd V).symm.surjective b
        · exact x.elim
        · exact circlesValue_point (d := d) x ▸
            collar_mem_offDiscs x.1 (annulusPoint_mem _ (by simp))) (insertedGraph_near_inner hw)
  exact h₁.trans ((AgreeNear.of_agreeOutside isClosed_empty h₂ (notMem_empty _)).trans
    ((AgreeNear.of_agreeOutside isClosed_empty h₃ (notMem_empty _)).trans (hwu ▸ h₄)))

omit [PivotalCategoryB C] in
/-- On the lower halves of the collars there are the squeezed graphs. -/
theorem IsHoled.near_squeeze (h : IsHoled c d f)
    (Γ : GraphWithLegs σ c.interior (c.value fun a => listed (V a)))
    (N : ∀ a, AnnulusGraph (listed (V a)) (listed (W a))) (a : A) {D : GraphData C Cylinder}
    (hc : IsCompact D.support) (hD : ∀ u ∈ D.support, u.2 ∈ Icc (-1 : ℝ) 2) {y : Cylinder}
    (hy : y.2 ∈ Ico (-1 : ℝ) (1 / 2))
    (hn : AgreeNear ((heightMap squeezeDown).symm y) (N a).toGraphData D) :
    AgreeNear (f (c.map a y)) (mapData f (collarInsertion Γ N).toGraphData)
      (mapData (d.collar a ∘ planeMap ∘ heightMap squeezeDown) D) := by
  have hs : ∀ u ∈ D.support, (heightMap squeezeDown u).2 ∈ Icc (-1 : ℝ) 2 := fun u hu =>
    height_of_mem_squeeze hD (f := squeezeDown) (by norm_num [squeezeDown_apply])
      (by norm_num [squeezeDown_apply]) (by
        rw [support_mapData]
        exact mem_image_of_mem _ hu)
  have hn := hn.mapHeight squeezeDown
  rw [Homeomorph.apply_symm_apply] at hn
  have hm := (c.insertion_near_collar Γ N hy.2).trans
    (hn.image (c.isSurfaceEmbedding a).isOpenMap (c.isSurfaceEmbedding a).injective)
  refine (h.near (isCompact_support (collarInsertion Γ N).toColouredGraph) ?_
    (fun u hu => mem_above.2 fun a y e => (c.height_of_map_mem _ (e ▸ hu)).1) ?_
    (map_mem_above hy.1) hm).trans (.of_agreeOutside isClosed_empty (agreeOutside_mapData_congr D
      (φ := f ∘ c.map a ∘ heightMap squeezeDown) (fun u hu => h.collar a _ (hs u hu)) ∅)
        (notMem_empty _))
  · rw [support_mapData, support_mapData]
    exact (hc.image (heightMap squeezeDown).continuous).image (c.isSurfaceEmbedding a).continuous
  · rw [support_mapData, support_mapData]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact map_mem_above (hs u hu).1

/-- The nodes of the two results. -/
theorem agreeNear_insertion_nodes (h : IsHoled c d f) (hφ : IsStackMove d φ)
    (hM : closeData M.toGraphData = mapData φ (closeData (insertedGraph G F).toGraphData))
    (Φ : ∀ a, OutGraph (listed (V a)) (listed (W a))) (a : A) {y : Cylinder}
    (hy : y.2 ∈ Ioo (1 / 8 : ℝ) (1 / 2)) : AgreeNear (f (c.map a y))
      (mapData f (collarInsertion Γ fun a => turnedGraph (Φ a)).toGraphData)
        (closeData M.toGraphData) := by
  obtain ⟨h1, h2⟩ := hy
  obtain ⟨w, hw, hwy⟩ := exists_radialMap_planeMap (x := y) (by norm_num) (by norm_num)
    stackRadius_three_halves stackRadius_seven_quarters ⟨by linarith, by linarith⟩
  have hy : 1 / 2 < squeezeDown.symm y.2 := by
    rw [← squeezeDown.lt_iff_lt, OrderIso.apply_symm_apply, squeezeDown_apply]
    exact (min_le_right _ _).trans_lt (by linarith)
  have h₁ := h.near_squeeze Γ (fun a => turnedGraph (Φ a)) a (y := y)
    (isCompact_support (turnGraph (listed (V a)))) (fun u hu => by
      have := height_of_mem_nodeDrawing (d := false) (P := (listed (V a)).points) (l := 1 / 2)
        (m := 3 / 4) (u := 2) (by norm_num) (by norm_num) hu
      exact ⟨by linarith [this.1], this.2⟩) ⟨by linarith, h2⟩ (turnedGraph_near_upper (Φ a) hy)
  have h₂ := mapData_agree (d.collar a) (agreeOutside_nodes (listed (V a)).points)
  obtain ⟨N, hN⟩ := exists_nodeGraph false (listed (V a)) (l := -1 / 4) (m := 1 / 8) (u := 1 / 2)
    (by norm_num) (by norm_num)
  have hs : ∀ u ∈ N.support, planeMap u ∈ closedAnnulus := fun u hu => by
    rw [hN] at hu
    have := height_of_mem_nodeDrawing (by norm_num) (by norm_num) hu
    exact planeMap_mem_closedAnnulus ⟨by linarith [this.1], by linarith [this.2]⟩
  have hw' : w ∈ closedAnnulus := ⟨le_trans (by norm_num) hw.1.le, hw.2.le.trans (by norm_num)⟩
  have h₃ := agreeOutside_mapData_congr N.toGraphData
    (φ := d.collar a ∘ radialMap stackRadius ∘ planeMap) (ψ := φ ∘ d.collar a ∘ planeMap)
    (fun u hu => (hφ.collar a _ (hs u hu)).symm) ∅
  have h₄ := hφ.near hM (w := d.collar a w) (D := mapData (d.collar a ∘ planeMap) N.toGraphData) (by
    rw [support_mapData]
    exact (isCompact_support N).image_of_continuousOn
      ((continuousOn_collar d a).comp continuous_planeMap.continuousOn hs))
      (hN ▸ insertedGraph_near_node a hw (isListed_listed (V a)))
  rw [hφ.collar a w hw', hwy, ← h.collar a y ⟨by linarith, by linarith⟩] at h₄
  rw [hN] at h₃ h₄
  exact h₁.trans ((AgreeNear.of_agreeOutside isClosed_empty h₂ (notMem_empty _)).trans
    ((AgreeNear.of_agreeOutside isClosed_empty h₃ (notMem_empty _)).trans h₄))

/-- The lower parts of the two results. -/
theorem agreeNear_insertion_lower (h : IsHoled c d f) (hφ : IsStackMove d φ)
    (hM : closeData M.toGraphData = mapData φ (closeData (insertedGraph G F).toGraphData))
    {Φ : ∀ a, OutGraph (listed (V a)) (listed (W a))} (hF : ∀ a, Shows (Φ a) (F a)) (a : A)
    {y : Cylinder} (hy : y.2 ∈ Ioo (-1 : ℝ) (1 / 8)) : AgreeNear (f (c.map a y))
      (mapData f (collarInsertion Γ fun a => turnedGraph (Φ a)).toGraphData)
        (closeData M.toGraphData) := by
  obtain ⟨h1, h2⟩ := hy
  obtain ⟨w, hw, hwy⟩ := exists_radialMap_planeMap (x := y) (by norm_num) (by norm_num)
    stackRadius_seven_quarters stackRadius_two ⟨by linarith, by linarith⟩
  have hy : squeezeDown.symm y.2 < 1 / 2 := by
    rw [← squeezeDown.lt_iff_lt, OrderIso.apply_symm_apply, squeezeDown_apply]
    exact lt_min (by linarith) (by linarith)
  have hΦ : ∀ u ∈ (Φ a).support, u.2 ∈ Icc (-1 : ℝ) 2 := fun u hu => (height_of_mem_out _ hu).1
  have h₁ := h.near_squeeze Γ (fun a => turnedGraph (Φ a)) a (y := y)
    (isCompact_support (lowerOut (Φ a))) (fun u hu => height_of_mem_squeeze hΦ (f := squeezeDown)
      (by norm_num [squeezeDown_apply]) (by norm_num [squeezeDown_apply]) hu) ⟨h1.le, by linarith⟩
        (turnedGraph_near_lower (Φ a) hy)
  have hout : ∀ z ∈ closedAnnulus, radialMap outerRadius z ∈ closedAnnulus := fun z hz => by
    have := outerRadius_mem.1 hz
    rw [← norm_radialMap isRadiusChange_outerRadius] at this
    exact ⟨le_trans (by norm_num) this.1, this.2⟩
  have h₂ := agreeOutside_mapData_congr (Φ a).toGraphData
    (φ := d.collar a ∘ planeMap ∘ heightMap squeezeDown ∘ heightMap squeezeDown)
    (ψ := φ ∘ d.collar a ∘ radialMap outerRadius ∘ planeMap) (fun u hu => by
      refine Eq.trans (congrArg (d.collar a) ?_)
        (hφ.collar a _ (hout _ (planeMap_mem_closedAnnulus (hΦ u hu)))).symm
      exact ((radialMap_radialMap isRadiusChange_outerRadius stackRadius _).trans
        (radialMap_planeMap (f := stackRadius ∘ outerRadius) ((hΦ u hu).2.trans_lt (by norm_num))
          (stackRadius_outerRadius (hΦ u hu)))).symm) ∅
  have h₃ := mapData_agree (φ ∘ d.collar a ∘ radialMap outerRadius) (hF a)
  have hw' : w ∈ closedAnnulus := ⟨le_trans (by norm_num) hw.1.le, hw.2.le⟩
  have h₄ := hφ.near hM (w := d.collar a w)
    (D := mapData (d.collar a ∘ radialMap outerRadius) (closeData (F a).toGraphData)) (by
    rw [support_mapData]
    exact (isCompact_support_close (F a)).image_of_continuousOn ((continuousOn_collar d a).comp
      (Canon.StringNet.continuous_radialMap isRadiusChange_outerRadius).continuousOn
        fun z hz => hout z (support_close_closedAnnulus _ hz))) (insertedGraph_near_outer a hw)
  rw [hφ.collar a w hw', hwy, ← h.collar a y ⟨by linarith, by linarith⟩] at h₄
  exact h₁.trans ((AgreeNear.of_agreeOutside isClosed_empty h₂ (notMem_empty _)).trans
    ((AgreeNear.of_agreeOutside isClosed_empty h₃ (notMem_empty _)).trans h₄))

/-- The points of the official result where its parts meet. -/
theorem mem_meetingPoints_of_insertion {Φ : ∀ a, OutGraph (listed (V a)) (listed (W a))} {a : A}
    {y : Cylinder} (hy : c.map a y ∈ (collarInsertion Γ fun a => turnedGraph (Φ a)).support)
    (h : y.2 = 1 / 2 ∨ y.2 = 1 / 8) : planeMap y ∈ meetingPoints (V a) := by
  rcases h with h | h
  · obtain ⟨p, hp, rfl⟩ := c.exists_of_mem_insertion Γ _ hy h
    exact planeMap_mem_meetingPoints (isListed_listed (V a)) hp true
  · exact mem_meetingPoints_of_lowerGraph (isListed_listed (V a))
      (((c.meetAtLegs Γ fun a => turnedGraph (Φ a)).support_join_subset hy).elim
        (fun hy => absurd (c.height_of_mem_pushedGraph Γ hy).1 (by linarith))
        (c.map_mem_collarGraph _).1) h

/-- The official result has no vertex where its parts meet. -/
theorem map_notMem_range_vertex {Φ : ∀ a, OutGraph (listed (V a)) (listed (W a))} {a : A}
    {y : Cylinder} (h : y.2 = 1 / 2 ∨ y.2 = 1 / 8) :
    c.map a y ∉ range (collarInsertion Γ fun a => turnedGraph (Φ a)).vertex := by
  rcases h with h | h
  · exact c.insertion_vertex_ne Γ _ h
  · intro hm
    obtain ⟨w, hw⟩ : _ ∈ range (c.map a ∘ heightMap squeezeDown ∘ (turnedGraph (Φ a)).vertex) :=
      (c.insertion_near_collar Γ (fun a => turnedGraph (Φ a)) (by linarith)).mem_range hm
    exact turnedGraph_vertex_ne (Φ a) w
      (squeezeDown_eq ((congrArg Prod.snd (c.eq_of_map_eq hw).2).trans h))

omit [T2Space T] [Fintype A] in
/-- The change of the radius where the parts of the topological result meet. -/
theorem IsStackMove.exists_of_norm_eq (hφ : IsStackMove d φ) (a : A) {z : ℂ}
    (h : ‖z‖ = 3 / 2 ∨ ‖z‖ = 13 / 8) : ∃ w, (‖w‖ = 3 / 2 ∨ ‖w‖ = 7 / 4) ∧
      radialMap stackRadius w = z ∧ φ (d.collar a w) = d.collar a z := by
  obtain ⟨r, hr, hrz⟩ : ∃ r, (r = 3 / 2 ∨ r = 7 / 4) ∧ stackRadius r = ‖z‖ := by
    rcases h with h | h
    exacts [⟨_, .inl rfl, stackRadius_three_halves.trans h.symm⟩,
      ⟨_, .inr rfl, stackRadius_seven_quarters.trans h.symm⟩]
  obtain ⟨w, rfl, rfl⟩ := exists_radialMap_eq (hr.elim (fun h => by norm_num [h]) fun h => by
    norm_num [h]) hrz (norm_pos_iff.1 (h.elim (fun h => by norm_num [h]) fun h => by norm_num [h]))
  refine ⟨w, hr, rfl, hφ.collar a w ?_⟩
  constructor <;> rcases hr with h | h <;> rw [h] <;> norm_num

/-- The points of the topological result where its parts meet. -/
theorem IsStackMove.mem_meetingPoints (hφ : IsStackMove d φ)
    (hM : closeData M.toGraphData = mapData φ (closeData (insertedGraph G F).toGraphData)) {a : A}
    {z : ℂ} (h : ‖z‖ = 3 / 2 ∨ ‖z‖ = 13 / 8)
    (hz : d.collar a z ∈ (closeData M.toGraphData).support) : z ∈ meetingPoints (V a) := by
  obtain ⟨w, hw, rfl, e⟩ := hφ.exists_of_norm_eq a h
  rw [hM, support_mapData, ← e] at hz
  exact radialMap_mem_meetingPoints hw
    (exists_of_mem_insertedGraph hw (hφ.injective.mem_set_image.1 hz))

/-- The topological result has no vertex where its parts meet. -/
theorem IsStackMove.notMem_range_vertex (hφ : IsStackMove d φ)
    (hM : closeData M.toGraphData = mapData φ (closeData (insertedGraph G F).toGraphData)) {a : A}
    {z : ℂ} (h : ‖z‖ = 3 / 2 ∨ ‖z‖ = 13 / 8) : d.collar a z ∉ range M.vertex := fun hm => by
  obtain ⟨w, hw, -, e⟩ := hφ.exists_of_norm_eq a h
  have hm : d.collar a z ∈ range (closeData M.toGraphData).vertex :=
    range_vertex_closeData M.toGraphData ▸ .inl hm
  rw [hM, ← e] at hm
  obtain ⟨v, hv⟩ := hm
  have hv : d.collar a w ∈ range (closeData (insertedGraph G F).toGraphData).vertex :=
    ⟨v, hφ.injective hv⟩
  rw [range_vertex_closeData] at hv
  rcases hv with ⟨v, hv⟩ | ⟨b, hb⟩
  · exact insertion_vertex_ne (hpos := d.circlesValue_colour V) (injOn_collar d) (fun a z hz h =>
      ((collar_mem_holed_iff a ⟨by rw [hz]; norm_num, hz.le⟩).1 h).ne hz) v hw hv
  · exact point_notMem_collar b a (I := Ico 1 2) subset_rfl ⟨w, by
      rcases hw with h | h <;> rw [mem_ofPred, h] <;> norm_num, hb.symm⟩

/-- **The results of the two insertions** have the same class. -/
theorem toSpace_insertedGraph (k : Type w) [Field k] [Linear k C] (hC : IsUnitCentral C)
    (h : IsHoled c d f) (hG : (mapData f Γ.toGraphData).AgreeOutside (closeData G.toGraphData) ∅)
    {Φ : ∀ a, OutGraph (listed (V a)) (listed (W a))} (hF : ∀ a, Shows (Φ a) (F a)) :
    Canon.StringNet.toSpace k _ _ _ (insertedGraph G F) = circlesEquiv k hC h W
      (SpaceWithLegs.mk k (collarInsertion Γ fun a => turnedGraph (Φ a))) := by
  obtain ⟨φ, hφ, M, hM, e⟩ := exists_isStackMove k (insertedGraph G F)
  obtain ⟨H, hH⟩ := h.exists_graph k hC (fun a => isListed_listed (W a))
    (collarInsertion Γ fun a => turnedGraph (Φ a))
  have hinj : ∀ {u a y}, u ∈ (collarInsertion Γ fun a => turnedGraph (Φ a)).support →
      y.2 ∈ Icc (-1 : ℝ) 2 → f u = d.collar a (planeMap y) → u = c.map a y := fun hu hy e =>
    h.injOn (mem_above.2 fun a y e => (c.height_of_map_mem _ (e ▸ hu)).1) (map_mem_above hy.1)
      (e.trans (h.collar _ _ hy).symm)
  have hmeet : ∀ {a z}, z ∈ meetingPoints (V a) → ∃ y : Cylinder, (y.2 = 1 / 2 ∨ y.2 = 1 / 8) ∧
      planeMap y = z := fun {a z} hz => by
    have hz := norm_meetingPoints hz
    obtain ⟨y, hy, e⟩ := exists_planeMap_eq (z := z) (norm_pos_iff.1 (by
      rcases hz with h | h <;> rw [h] <;> norm_num))
    exact ⟨y, hz.imp (fun h => by rw [hy, h]; norm_num) fun h => by rw [hy, h]; norm_num, e⟩
  refine e.symm.trans (circlesEquiv_mk k hC h (AgreeOutside.trans hH (agreeOutside_close_of_near
    (F := ⋃ a, d.collar a '' meetingPoints (V a)) (finite_iUnion fun a => (finite_range _).image _)
    (fun x hx => ?_) (fun x hx => ?_) fun x hx hB => ?_))).symm
  · obtain ⟨a, z, hz, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨y, hy, rfl⟩ := hmeet hz
    rintro ⟨v, hv⟩
    obtain ⟨w, hw, -⟩ := hH.2.2 (Fin.castAdd _ v) (notMem_empty _)
    exact map_notMem_range_vertex (Γ := Γ) (Φ := Φ) hy ⟨w, hinj (.inl ⟨w, rfl⟩)
      (by constructor <;> rcases hy with h | h <;> rw [h] <;> norm_num)
        (hw.trans ((Fin.append_left _ _ v).trans hv))⟩
  · obtain ⟨a, z, hz, rfl⟩ := mem_iUnion.1 hx
    exact hφ.notMem_range_vertex hM (norm_meetingPoints hz)
  by_cases hd : x ∈ d.holed
  · obtain ⟨u, hu, rfl⟩ := h.image.symm ▸ hd
    have h₀ := (AgreeNear.of_agreeOutside isClosed_empty hH (notMem_empty (f u))).symm
    by_cases hc : ∃ a y, c.map a y = u ∧ y.2 ≤ 1 / 2
    · obtain ⟨a, y, rfl, h2⟩ := hc
      have h1 : -1 < y.2 := not_le.1 fun h => hu (mem_iUnion.2 ⟨a, y, h, rfl⟩)
      have he := h.collar a y ⟨h1.le, by linarith⟩
      have off : y.2 = 1 / 2 ∨ y.2 = 1 / 8 → AgreeNear (f (c.map a y)) (closeData H.toGraphData)
          (closeData M.toGraphData) := fun h' => by
        have hy : planeMap y ∉ meetingPoints (V a) := fun hy =>
          hx (mem_iUnion.2 ⟨a, _, hy, he.symm⟩)
        refine agreeNear_close_of_notMem (fun hm => hy ?_) fun hm => hy
          (hφ.mem_meetingPoints hM ?_ (he ▸ hm))
        · have hm := support_subset_of_occurs hH.2 hm
          rw [support_mapData] at hm
          obtain ⟨v, hv, hvu⟩ := hm
          exact mem_meetingPoints_of_insertion
            (hinj hv ⟨h1.le, by linarith⟩ (hvu.trans he) ▸ hv) h'
        · rw [norm_planeMap (by linarith)]
          exact h'.imp (fun h => by rw [h]; norm_num) fun h => by rw [h]; norm_num
      rcases h2.eq_or_lt with h2 | h2
      · exact off (.inl h2)
      rcases lt_trichotomy y.2 (1 / 8) with h3 | h3 | h3
      exacts [h₀.trans (agreeNear_insertion_lower h hφ hM hF a ⟨h1, h3⟩), off (.inr h3),
        h₀.trans (agreeNear_insertion_nodes h hφ hM Φ a ⟨h3, h2⟩)]
    · exact h₀.trans (agreeNear_pushed h hφ hM hG _ fun a y e =>
        not_le.1 fun h => hc ⟨a, y, e, h⟩)
  · exact agreeNear_close_of_notMem (fun h => (support_closeData _ h).elim hd hB)
      fun h => (support_closeData _ h).elim hd hB

end Links5.StringNet

end
