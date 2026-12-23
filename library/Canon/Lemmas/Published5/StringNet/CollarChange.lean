import Canon.Lemmas.Published5.StringNet.CollarMove
import Canon.Lemmas.Published5.StringNet.CollarStrands
import Canon.Lemmas.Published5.StringNet.CollarValue

/-!
# Changes of the height on collars that move the legs

Near the boundary circles a graph consists of vertical legs. So a change of the height on the
collars that fixes the ends of the legs keeps the class of the graph also if it moves points of the
legs.

## Main results

* `Published5.StringNet.SpaceWithLegs.mk_eq_of_agreeOutside`: graphs that agree everywhere.
* `Published5.StringNet.Collars.mapData_agreeOutside`: two changes of the height that differ only
  near the circles.
* `Published5.StringNet.Collars.exists_mk_eq_of_shift`: the class is kept.
-/

open CategoryTheory MonoidalCategory Set OrderDual
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

universe w s v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {k : Type w} [Field k] [Linear k C] [PivotalCategoryB C]

omit [Preadditive C] [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [PivotalCategoryB C] in
/-- There is only one graph without vertices. -/
theorem graphData_eq_of_numVertices_eq_zero {G G' : GraphData C S} (h : G.numVertices = 0)
    (h' : G'.numVertices = 0) : G = G' := by
  have h1 : ∀ G : GraphData C S, G.numVertices = 0 → G.numEdges = 0 := fun G h =>
    Nat.eq_zero_of_not_pos fun h1 => (h ▸ G.source ⟨0, h1⟩).elim0
  have e := h1 G h
  have e' := h1 G' h'
  obtain ⟨n, m, v, e, s, t, c, h, x⟩ := G
  obtain ⟨n', m', v', e', s', t', c', h', x'⟩ := G'
  subst h e h' e'
  obtain rfl := Subsingleton.elim v v'
  obtain rfl := Subsingleton.elim e e'
  obtain rfl := Subsingleton.elim s s'
  obtain rfl := Subsingleton.elim t t'
  obtain rfl := Subsingleton.elim c c'
  obtain rfl := Subsingleton.elim h h'
  obtain rfl := Subsingleton.elim x x'
  rfl

omit [Preadditive C] [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [PivotalCategoryB C] in
/-- On the empty surface there is only one graph. -/
theorem graphData_eq_of_isEmpty [IsEmpty S] (G G' : GraphData C S) : G = G' :=
  have h : ∀ G : GraphData C S, G.numVertices = 0 := fun G =>
    Nat.eq_zero_of_not_pos fun h => isEmptyElim (G.vertex ⟨0, h⟩)
  graphData_eq_of_numVertices_eq_zero (h G) (h G')

/-- **Two graphs that agree everywhere have the same class.** -/
theorem SpaceWithLegs.mk_eq_of_agreeOutside {U : Set S} {L : LegFamily C U}
    (hU : (interior U).Nonempty) {G G' : GraphWithLegs σ U L}
    (h : G.AgreeOutside G'.toGraphData ∅) : SpaceWithLegs.mk k G = SpaceWithLegs.mk k G' := by
  obtain ⟨x, hx⟩ := hU
  obtain ⟨g, -, -, -, hd⟩ := exists_chartDisc (σ := σ) (mem_interior_iff_mem_nhds.1 hx)
    isCompact_unitSquare squareCentre
  have hd := hd (AffineMap.id ℝ ℂ) (by simp) fun _ h => h
  obtain ⟨B, hB, hBU, -, M, y, hy⟩ := exists_inner_value hd G.toColouredGraph isCompact_empty
    (empty_subset _)
  exact SpaceWithLegs.mk_eq_of_hasValue (isEmbeddedDisc_comp_affineEquiv hd B hB hBU) hy
    (hasValue_of_agreeOutside isClosed_empty h hy isPiece_unitSquare (disjoint_empty _))
    (agreeOutside_mono (empty_subset _) h)

namespace Collars

variable {A : Type} [Fintype A] (c : Collars σ A) {V : A → CircleValue C}

omit [Field k] [Linear k C] [PivotalCategoryB C] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- A compact part of the interior stays away from the boundary circles. -/
theorem exists_gap {K : Set S} (hK : IsCompact K) (hKc : K ⊆ c.interior) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ∀ a y, c.map a y ∈ K → ε < y.2 := by
  have := σ.t2Space
  have hZ : IsCompact (⋃ a, {y : Cylinder | y.2 ∈ Icc (0 : ℝ) 1} ∩ c.map a ⁻¹' K) :=
    isCompact_iUnion fun a => (isCompact_annulus 0 1).inter_right
      (hK.isClosed.preimage (c.isSurfaceEmbedding a).continuous)
  obtain ⟨η, hη, h⟩ := hZ.exists_forall_le' (f := Prod.snd) continuous_snd.continuousOn (a := 0)
    fun y hy => by
      obtain ⟨a, -, hy⟩ := mem_iUnion.1 hy
      exact (c.map_mem_interior a y).1 (hKc hy)
  refine ⟨min (1 / 4) (η / 2), by positivity, min_le_left _ _, fun a y hy => ?_⟩
  by_contra! hlt
  have h0 := (c.map_mem_interior a y).1 (hKc hy)
  have h1 := h y (mem_iUnion.2 ⟨a, ⟨h0.le, hlt.trans ((min_le_left _ _).trans (by norm_num))⟩, hy⟩)
  linarith [hlt.trans (min_le_right _ _)]

variable (Γ : GraphWithLegs σ c.interior (c.value V)) {f g : ℝ ≃o ℝ}

omit [Field k] [Linear k C] [PivotalCategoryB C] in
/-- **Two changes of the height that differ only on the legs.** -/
theorem mapData_agreeOutside (hf : IsCollarChange f) (hg : IsCollarChange g) {K₀ : Set S}
    (hK₀ : IsCompact K₀) (ha : Γ.AgreeOutside (strands (c.legs V)) K₀) {m : ℝ}
    (hm : ∀ a y, c.map a y ∈ K₀ → m < y.2) (hm' : m ≤ 1 / 4) (hfm : 0 ≤ f m)
    (hfg : ∀ y, m ≤ y → f y = g y) {K : Set S} (hK : IsClosed K)
    (h : f (-1) = g (-1) ∨ ∀ a y, y.2 ∈ uIcc (f (-1)) (g (-1)) → c.map a y ∈ K) :
    (mapData (c.shift f) Γ.toGraphData).AgreeOutside (mapData (c.shift g) Γ.toGraphData) K := by
  have := σ.t2Space
  have hF := c.isSurfaceEmbedding_shift hf
  have hG := c.isSurfaceEmbedding_shift hg
  have himage : c.shift f '' K₀ = c.shift g '' K₀ := image_congr fun x hx => by
    rcases c.exists_or_forall x with ⟨a, y, rfl⟩ | hx'
    · rw [c.shift_map, c.shift_map]
      exact congrArg (c.map a) (Prod.ext rfl (hfg _ (hm a y hx).le))
    · rw [c.shift_of_forall _ hx', c.shift_of_forall _ hx']
  have h₁ : (mapData (c.shift f) Γ.toGraphData).AgreeOutside (mapData (c.shift g) Γ.toGraphData)
      (K ∪ c.shift f '' K₀) := by
    refine AgreeOutside.trans (agreeOutside_mono subset_union_right (agreeOutside_image ha))
      (AgreeOutside.trans (agreeOutside_mono subset_union_left ?_)
        (agreeOutside_mono (himage ▸ subset_union_right) (agreeOutside_image ⟨ha.2, ha.1⟩)))
    have e4 : f (1 / 4) = g (1 / 4) := hfg _ hm'
    rw [c.legs_eq, c.mapData_fallingStrands, c.mapData_fallingStrands]
    constructor <;> refine c.fallingStrands_occursOutside (.inl ?_) ?_ <;>
      simp only [OrderIso.trans_apply, straightFall_zero, straightFall_one, OrderIso.dual_apply,
        ofDual_toDual, e4]
    · exact h.imp_left (congrArg toDual)
    · exact h.imp (fun h => congrArg toDual h.symm) fun h => by rwa [uIcc_comm]
  have h₂ : (mapData (c.shift f) Γ.toGraphData).AgreeOutside (mapData (c.shift g) Γ.toGraphData)
      (⋃ a, c.map a '' {x | x.2 ≤ f m}) := by
    refine agreeOutside_mapData Γ.toColouredGraph hF.continuous hG.continuous (c.isClosed_below hfm)
      (fun x hx => ?_) fun x hx => ?_ <;> rcases c.exists_or_forall x with ⟨a, y, rfl⟩ | hx'
    · rw [c.shift_map, c.shift_map]
      refine congrArg (c.map a) (Prod.ext rfl (hfg _ (le_of_not_ge fun hy => hx ?_)))
      exact mem_iUnion.2 ⟨a, _, f.monotone hy, (c.shift_map f a y).symm⟩
    · rw [c.shift_of_forall _ hx', c.shift_of_forall _ hx']
    · rw [c.shift_map, c.shift_map]
      refine congrArg (c.map a) (Prod.ext rfl (hfg _ (le_of_not_ge fun hy => hx ?_)))
      exact mem_iUnion.2 ⟨a, _, (g.monotone hy).trans_eq (hfg m le_rfl).symm,
        (c.shift_map g a y).symm⟩
    · rw [c.shift_of_forall _ hx', c.shift_of_forall _ hx']
  refine agreeOutside_mono ?_ (agreeOutside_inter
    (imageGraph hF (mapsTo_univ _ _) Γ.toColouredGraph)
    (imageGraph hG (mapsTo_univ _ _) Γ.toColouredGraph)
      (hK.union (hK₀.image hF.continuous).isClosed)
    (c.isClosed_below hfm) h₁ h₂)
  rintro x ⟨hx | ⟨x, hx, rfl⟩, hx'⟩
  · exact hx
  · obtain ⟨a, y, hy, e⟩ := mem_iUnion.1 hx'
    rcases c.exists_or_forall x with ⟨b, z, rfl⟩ | h
    · rw [c.shift_map] at e
      obtain ⟨rfl, rfl⟩ := c.eq_of_map_eq e
      exact ((f.le_iff_le.1 hy).not_gt (hm _ z hx)).elim
    · rw [c.shift_of_forall _ h] at e
      exact (h a ⟨y, e⟩).elim

omit [Fintype A] in
variable (k) in
/-- Two graphs on a surface with collars that agree everywhere have the same class. -/
theorem mk_eq_of_agreeOutside {L : LegFamily C c.interior} {G G' : GraphWithLegs σ c.interior L}
    (h : G.AgreeOutside G'.toGraphData ∅) : SpaceWithLegs.mk k G = SpaceWithLegs.mk k G' := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x⟩⟩
  · exact congrArg _ (GraphWithLegs.ext_toGraphData (graphData_eq_of_isEmpty _ _))
  refine SpaceWithLegs.mk_eq_of_agreeOutside ?_ h
  rw [interior, c.isClosed.isOpen_compl.interior_eq]
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a⟩⟩
  · exact ⟨x, fun hx => (mem_iUnion.1 hx).elim fun a _ => isEmptyElim a⟩
  · exact ⟨c.map a (proj ⟨0, 1⟩), (c.map_mem_interior a _).2 one_pos⟩

/-- **A change of the height that moves points of the surface only upwards** and fixes the loose
ends of the legs keeps the class of a graph. -/
theorem exists_mk_eq_of_shift (hC : IsUnitCentral C) (hf : IsCollarChange f)
    (hle : ∀ y, y ≤ f y) (h1 : f (-1) = -1) : ∃ Γ' : GraphWithLegs σ c.interior (c.value V),
      Γ'.toGraphData = mapData (c.shift f) Γ.toGraphData ∧
        SpaceWithLegs.mk k Γ = SpaceWithLegs.mk k Γ' := by
  obtain ⟨K₀, hK₀c, hK₀, ha⟩ := Γ.agree
  obtain ⟨ε, hε, hε4, hgap⟩ := c.exists_gap hK₀ hK₀c
  have hε2 : 0 < 2 / ε := by positivity
  let g := affineIso hε2 (ε / 2 - 1)
  have hg : ∀ y, g y = 2 / ε * y + (ε / 2 - 1) := affineIso_apply hε2 _
  have hgy : ∀ y, y < ε / 2 → g y ≤ y := fun y hy => by
    have h2 : 1 ≤ 2 / ε := (one_le_div hε).2 (by linarith)
    have h3 : g y = y - (2 / ε - 1) * (ε / 2 - y) := by
      rw [hg]
      field_simp
      ring
    rw [h3]
    linarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hy.le)]
  have hgε : ∀ y, ε ≤ y → 1 ≤ g y := fun y hy => by
    have h3 : 2 / ε * ε = 2 := div_mul_cancel₀ 2 hε.ne'
    rw [hg]
    linarith [mul_le_mul_of_nonneg_left hy hε2.le]
  let f' := minIso f (maxIso (OrderIso.refl ℝ) g)
  have hf'y : ∀ y, f' y = min (f y) (max y (g y)) := fun y => rfl
  have h1' : ∀ y, 1 ≤ y → f' y = y := fun y hy => by
    rw [hf'y, hf.apply_of_le y hy, min_eq_left (le_max_left _ _)]
  have hid : ∀ y ∉ Icc (ε / 2) 1, f' y = y := fun y hy => by
    rcases lt_or_ge y (ε / 2) with h | h
    · rw [hf'y, max_eq_left (hgy y h), min_eq_right (hle y)]
    · exact h1' y (le_of_not_ge fun h' => hy ⟨h, h'⟩)
  have hf' : IsCollarChange f' :=
    ⟨.min hf.hasPieces (.max hasPieces_refl (hasPieces_affineIso hε2 _)), h1'⟩
  have hff' : ∀ y, ε ≤ y → f y = f' y := fun y hy => by
    refine (min_eq_left ?_).symm
    rcases le_total y 1 with h | h
    · exact ((f.monotone h).trans_eq (hf.apply_of_le 1 le_rfl)).trans
        ((hgε y hy).trans (le_max_right _ _))
    · exact (hf.apply_of_le y h).trans_le (le_max_left _ _)
  obtain ⟨Γ₁, e, h⟩ := c.exists_mk_eq_of_heightMap (k := k) hC hf'.hasPieces (half_pos hε)
    (show ε / 2 < 1 by linarith) hid (fun y => le_min (hle y) (le_max_left _ _)) Γ
  have key : (mapData (c.shift f) Γ.toGraphData).AgreeOutside Γ₁.toGraphData ∅ :=
    e ▸ c.mapData_agreeOutside Γ hf hf' hK₀ ha hgap hε4 (hε.le.trans (hle ε)) hff' isClosed_empty
      (.inl (h1.trans (hid (-1) fun h => by linarith [h.1]).symm))
  obtain ⟨K, hK, hKc, hL⟩ := Γ₁.agree
  let Γ' : GraphWithLegs σ c.interior (c.value V) :=
    { imageGraph (c.isSurfaceEmbedding_shift hf) (mapsTo_univ _ _) Γ.toColouredGraph with
      agree := ⟨K, hK, hKc, AgreeOutside.trans (agreeOutside_mono (empty_subset _) key) hL⟩ }
  exact ⟨Γ', rfl, h.trans (c.mk_eq_of_agreeOutside k ⟨key.2, key.1⟩)⟩

end Collars

end Published5.StringNet
