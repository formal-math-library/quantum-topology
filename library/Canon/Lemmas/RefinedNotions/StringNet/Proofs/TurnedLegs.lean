import Canon.Lemmas.BordismPresentation.StringNet.Planar.Evaluation
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.Node
import Canon.Lemmas.Published5.StringNet.InsertionClass

/-!
# Legs into a surface turned outwards

A coloured graph on a surface with parametrised boundary circles may have legs that run into the
surface across the circles. They are joined, at vertices coloured by coevaluations, to legs with the
dual objects that run out of it.

## Main definitions

* `RefinedNotions.StringNet.IsInward`: graphs whose legs run into the surface.
* `RefinedNotions.StringNet.IsInward.turned`: the graph with its legs turned.

## Main results

* `RefinedNotions.StringNet.IsInward.turned_near_upper`, `turned_near_lower`: its two parts.
* `RefinedNotions.StringNet.sum_turned`: null combinations.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Links5.StringNet FurtherNotions.StringNetUnion Published5.StringNet
open scoped Manifold

universe w s v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-! ### Vertical strands that turn legs -/

/-- Vertical strands that turn legs: from a vertex at each point of the boundary value `V` one edge
runs down with the object at this point and one edge runs up with the dual object. -/
noncomputable def turnStrands (V : CircleValue C) :
    ColouredGraph C orientation (univ : Set Cylinder) :=
  graphOf (nodeDrawing true V.points (-1) (1 / 4) (1 / 2)).toData
    (exists_nodeGraph true V (by norm_num) (by norm_num))

variable {V : CircleValue C}

/-- The points of these strands. -/
theorem exists_of_mem_turnStrands {x : Cylinder} (hx : x ∈ (turnStrands V).support) :
    ∃ p ∈ V.points, ∃ y ∈ Icc (-1 : ℝ) (1 / 2), x = proj ⟨p.1, y⟩ := by
  have h : ∀ b : Bool, cond b (1 / 2 : ℝ) (-1) ∈ Icc (-1 : ℝ) (1 / 2) := by
    rintro (_ | _) <;> norm_num
  obtain ⟨i, hi⟩ | hx := hx
  · change (nodeDrawing true V.points (-1) (1 / 4) (1 / 2)).vertex ((Fintype.equivFin _).symm i) = _
      at hi
    generalize (Fintype.equivFin _).symm i = j at hi
    obtain j | j := j
    · exact ⟨_, V.points.getElem_mem j.2, _, by norm_num, hi.symm⟩
    · exact ⟨_, V.points.getElem_mem j.1.2, _, h j.2, hi.symm⟩
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
    exact ⟨_, V.points.getElem_mem _, _, (convex_Icc (-1 : ℝ) (1 / 2)).lineMap_mem
      (by norm_num : (1 / 4 : ℝ) ∈ Icc (-1 : ℝ) (1 / 2)) (h _) ht, rfl⟩

/-- The heights of the vertices of these strands. -/
theorem height_vertex_turnStrands {x : Cylinder} (hx : x ∈ range (turnStrands V).vertex) :
    x.2 = -1 ∨ x.2 = 1 / 4 ∨ x.2 = 1 / 2 := by
  obtain ⟨i, rfl⟩ := hx
  have key : ∀ j, ((nodeDrawing true V.points (-1) (1 / 4) (1 / 2)).vertex j).2 = -1 ∨
      ((nodeDrawing true V.points (-1) (1 / 4) (1 / 2)).vertex j).2 = 1 / 4 ∨
        ((nodeDrawing true V.points (-1) (1 / 4) (1 / 2)).vertex j).2 = 1 / 2 := by
    rintro (_ | ⟨_, _ | _⟩)
    exacts [.inr (.inl rfl), .inl rfl, .inr (.inr rfl)]
  exact key _

/-- The loose ends above of these strands. -/
theorem exists_top_turnStrands {p : ℝ × C} (hp : p ∈ V.points) :
    ∃ e, (turnStrands V).colour e = (p.2ᘁ : C) ∧
      (turnStrands V).halfEdges ((turnStrands V).target e) = [(e, false)] ∧
        (turnStrands V).edge e 1 = proj ⟨p.1, 1 / 2⟩ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  refine ⟨Fintype.equivFin (Fin V.points.length × Bool) (⟨i, hi⟩, true), ?_, ?_, ?_⟩
  · change (nodeDrawing true V.points (-1) (1 / 4) (1 / 2)).colour ((Fintype.equivFin _).symm _) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · change ((nodeDrawing true V.points (-1) (1 / 4) (1 / 2)).halfEdges ((Fintype.equivFin _).symm
      (Fintype.equivFin _ ((nodeDrawing true V.points (-1) (1 / 4) (1 / 2)).target
        ((Fintype.equivFin _).symm _))))).map _ = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
  · change (nodeDrawing true V.points (-1) (1 / 4) (1 / 2)).edge ((Fintype.equivFin _).symm _) 1 = _
    rw [Equiv.symm_apply_apply]
    exact congrArg (fun y : ℝ => proj ⟨V.points[i].1, y⟩) (AffineMap.lineMap_apply_one _ _)

/-! ### The strands on the collars -/

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type} [Fintype A]
  (c : Collars σ A) (W : A → CircleValue C)

/-- The vertical strands that turn legs, on the collars. -/
noncomputable def turnPieces : ColouredGraph C σ (univ : Set S) :=
  (familyUnion (fun a => imageGraph (c.isSurfaceEmbedding a) (fun y _ => mem_range_self y)
    (turnStrands (W a))) c.disjoint).ofSubset (subset_univ _)

variable {c W}

/-- The points of the strands on the collars. -/
theorem exists_of_mem_turnPieces {x : S} (hx : x ∈ (turnPieces c W).support) :
    ∃ a, ∃ p ∈ (W a).points, ∃ y ∈ Icc (-1 : ℝ) (1 / 2), x = c.map a (proj ⟨p.1, y⟩) := by
  obtain ⟨a, ha⟩ := exists_of_mem_support_familyUnion _ c.disjoint hx
  rw [support_mapData] at ha
  obtain ⟨z, hz, rfl⟩ := ha
  obtain ⟨p, hp, y, hy, rfl⟩ := exists_of_mem_turnStrands hz
  exact ⟨a, p, hp, y, hy, rfl⟩

/-- On one collar the strands are the ones on this collar. -/
theorem turnPieces_near (a : A) (y : Cylinder) : AgreeNear (c.map a y)
    (turnPieces c W).toGraphData (mapData (c.map a) (turnStrands (W a)).toGraphData) :=
  .of_agreeOutside ((c.isSurfaceEmbedding a).isOpenMap.isOpen_range.isClosed_compl)
    (familyUnion_agreeOutside (fun a => imageGraph (c.isSurfaceEmbedding a)
      (fun y _ => mem_range_self y) (turnStrands (W a))) c.disjoint a) fun h => h ⟨y, rfl⟩

/-- The loose ends above of the strands on the collars. -/
theorem exists_top_turnPieces {a : A} {p : ℝ × C} (hp : p ∈ (W a).points) :
    ∃ e, (turnPieces c W).colour e = (p.2ᘁ : C) ∧
      (turnPieces c W).halfEdges ((turnPieces c W).target e) = [(e, false)] ∧
        (turnPieces c W).edge e 1 = c.map a (proj ⟨p.1, 1 / 2⟩) := by
  obtain ⟨e, h₁, h₂, h₃⟩ := exists_top_turnStrands hp
  have key : ∀ {V E : Type} [Fintype V] [Fintype E] (D : Drawing C S V E) (y : E),
      D.halfEdges (D.target y) = [(y, false)] →
      D.toData.halfEdges (D.toData.target (Fintype.equivFin E y)) =
        [(Fintype.equivFin E y, false)] := fun D y hy => by simp [hy]
  let G : ∀ a, ColouredGraph C σ (range (c.map a)) := fun a =>
    imageGraph (c.isSurfaceEmbedding a) (fun y _ => mem_range_self y) (turnStrands (W a))
  obtain ⟨h₄, h₅⟩ := numbered_edge (familyDrawing fun a => (G a).toGraphData) ⟨a, e⟩
  exact ⟨_, h₄.trans h₁, key (familyDrawing fun a => (G a).toGraphData) ⟨a, e⟩
    (by simpa [familyDrawing, G] using h₂), (congrFun h₅ 1).trans (congrArg (c.map a) h₃)⟩

/-- Near the boundary circles and below them the strands on the collars are legs. -/
theorem turnPieces_agree {K : Set S}
    (hK : ∀ a, c.map a '' {x | x.2 ∈ Icc (1 / 4 : ℝ) (1 / 2)} ⊆ K) :
    (turnPieces c W).AgreeOutside (strands (c.legs W)) K := by
  have hF : ∀ a, (mapData (c.map a) (turnStrands (W a)).toGraphData).AgreeOutside
      (strands ((W a).points.map fun x => (c.map a ∘ (vertical (1 / 4) (-1) x).1, x.2))) K := by
    intro a
    have e : (W a).points.map (fun x => (c.map a ∘ (vertical (1 / 4) (-1) x).1, x.2)) =
        ((W a).points.map (vertical (1 / 4) (-1))).map fun p => (c.map a ∘ p.1, p.2) := by
      rw [List.map_map]
      rfl
    have ha := nodeDrawing_agree_lower true (W a).points (l := -1) (m := 1 / 4) (u := 1 / 2)
      (by norm_num) (by norm_num)
    rw [e, ← mapData_strands]
    refine AgreeOutside.of_support (agreeOutside_image (φ := c.map a) ha) ?_ ?_
    · rw [support_mapData]
      rintro _ ⟨⟨x, hx, rfl⟩, y, hy, h⟩
      obtain ⟨-, rfl⟩ := c.eq_of_map_eq h
      obtain ⟨p, -, t, ht, rfl⟩ := exists_of_mem_turnStrands hx
      exact hK a ⟨_, ⟨hy, ht.2⟩, rfl⟩
    · rw [support_mapData]
      rintro _ ⟨⟨x, hx, rfl⟩, y, hy, h⟩
      obtain ⟨-, rfl⟩ := c.eq_of_map_eq h
      obtain ⟨q, hq, t, ht, rfl⟩ := exists_of_mem_support_strands hx
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hq
      refine hK a ⟨_, ⟨hy, (lineMap_im _ _ _).trans_le ?_⟩, rfl⟩
      norm_num
      linarith [ht.1]
  refine ⟨familyUnion_occursOutside _ c.disjoint fun a => OccursOutside.trans (hF a).1
    (strands_occursOutside_of_subset (fun p hp => ?_) K), strands_occursOutside_of_forall
      fun p hp => ?_⟩
  · exact List.mem_flatMap.2 ⟨a, by simp, hp⟩
  obtain ⟨a, -, hp⟩ := List.mem_flatMap.1 hp
  exact ⟨_, hp, OccursOutside.trans (hF a).2 (occursOutside_familyUnion (fun a => imageGraph
    (c.isSurfaceEmbedding a) (fun y _ => mem_range_self y) (turnStrands (W a))) c.disjoint a K)⟩

/-! ### Graphs whose legs run into the surface -/

variable (c W) in
/-- The legs of the graph run into the surface across the boundary circles: they start at the height
`-1` below the points of the boundary values and carry the dual objects. -/
structure IsInward (Δ : ColouredGraph C σ (univ : Set S)) : Prop where
  leg : ∀ a, ∀ p ∈ (W a).points, ∃ e, Δ.colour e = (p.2ᘁ : C) ∧
    Δ.halfEdges (Δ.source e) = [(e, true)] ∧ Δ.edge e 0 = c.map a (proj ⟨p.1, -1⟩)
  height : ∀ a y, c.map a y ∈ Δ.support → -1 ≤ y.2 ∧
    (y.2 = -1 → ∃ p ∈ (W a).points, y = proj ⟨p.1, -1⟩)

variable (c) in
/-- The graph pushed away from the boundary circles: along each collar it is squeezed upwards. -/
noncomputable def pushed (Δ : ColouredGraph C σ (univ : Set S)) :
    ColouredGraph C σ (univ : Set S) :=
  imageGraph (c.isSurfaceEmbedding_shift isCollarChange_squeezeUp) (mapsTo_univ _ _) Δ

namespace IsInward

variable {Δ : ColouredGraph C σ (univ : Set S)} (hΔ : IsInward c W Δ)

omit [Preadditive C] [PivotalCategoryB C] in
include hΔ in
/-- The points of the pushed graph on a collar. -/
theorem height_of_mem_pushed {a : A} {y : Cylinder} (hy : c.map a y ∈ (pushed c Δ).support) :
    1 / 2 ≤ y.2 ∧ (y.2 = 1 / 2 → ∃ p ∈ (W a).points, y = proj ⟨p.1, 1 / 2⟩) := by
  rw [pushed, support_mapData] at hy
  obtain ⟨x, hx, h⟩ := hy
  have e : squeezeUp (-1) = 1 / 2 := by
    rw [squeezeUp_apply]
    norm_num
  obtain rfl := c.shift_eq_map_iff.1 h
  obtain ⟨h0, h1⟩ := hΔ.height a _ hx
  have e' : squeezeUp (squeezeUp.symm y.2) = y.2 := squeezeUp.apply_symm_apply _
  rw [← e', ← e, squeezeUp.le_iff_le, squeezeUp.injective.eq_iff]
  refine ⟨h0, fun h => ?_⟩
  obtain ⟨p, hp, e₁⟩ := h1 h
  exact ⟨p, hp, Prod.ext (congrArg Prod.fst e₁ :) ((e'.symm.trans (congrArg squeezeUp h)))⟩

include hΔ in
/-- The pushed graph begins where the strands on the collars end. -/
theorem meetAtLegs : MeetAtLegs (turnPieces c W) (pushed c Δ) := by
  intro x h₁ h₂
  obtain ⟨a, p, hp, y, hy, rfl⟩ := exists_of_mem_turnPieces h₁
  obtain ⟨h0, h1⟩ := hΔ.height_of_mem_pushed h₂
  obtain ⟨q, hq, e⟩ := h1 (le_antisymm hy.2 h0)
  obtain ⟨e₁, c₁, a₁, b₁⟩ := exists_top_turnPieces (c := c) hq
  obtain ⟨e₂, c₂, a₂, b₂⟩ := hΔ.leg a q hq
  refine ⟨e₁, e₂, b₁.trans (congrArg (c.map a) e.symm), ?_, a₁, a₂, c₁.trans c₂.symm⟩
  refine (congrArg (c.shift squeezeUp) b₂).trans ((c.shift_map _ _ _).trans
    (congrArg (c.map a) (Eq.trans (b := proj ⟨q.1, 1 / 2⟩) (Prod.ext rfl ?_) e.symm)))
  change max (-1 : ℝ) ((-1 + 3) / 4) = 1 / 2
  norm_num

/-- **The graph with its legs turned**, so that they run out of the surface. -/
noncomputable def turned : GraphWithLegs σ c.interior (c.value W) where
  toColouredGraph := hΔ.meetAtLegs.join
  agree := by
    have := σ.t2Space
    refine ⟨_, union_subset ?_ (iUnion_subset fun a => ?_), (isCompact_support (pushed c Δ)).union
      (isCompact_iUnion fun a => (isCompact_annulus (1 / 4) (1 / 2)).image
        (c.isSurfaceEmbedding a).continuous), AgreeOutside.trans (agreeOutside_mono
          subset_union_left hΔ.meetAtLegs.join_agreeOutside_left) (turnPieces_agree fun a =>
            (subset_iUnion (fun a => c.map a '' _) a).trans subset_union_right)⟩
    · intro x hx
      rcases c.exists_or_forall x with ⟨a, y, rfl⟩ | h
      · exact (c.map_mem_interior a y).2 (by linarith [(hΔ.height_of_mem_pushed hx).1])
      · exact fun h' => by
          obtain ⟨a, y, -, e⟩ := mem_iUnion.1 h'
          exact h a ⟨y, e⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (c.map_mem_interior a x).2 (by linarith [hx.1])

/-- **Away from the lower halves of the collars** it is the graph on the surface. -/
theorem turned_near_upper {x : S} (hx : ∀ a y, c.map a y = x → 1 / 2 < y.2) :
    AgreeNear x hΔ.turned.toGraphData (pushed c Δ).toGraphData :=
  have := σ.t2Space
  .of_agreeOutside (isClosed_support (turnPieces c W)) hΔ.meetAtLegs.join_agreeOutside_right
    fun h => by
      obtain ⟨a, p, hp, y, hy, rfl⟩ := exists_of_mem_turnPieces h
      exact hy.2.not_gt (hx a _ rfl)

/-- **On the lower half of a collar** it consists of the strands that turn the legs. -/
theorem turned_near_lower {a : A} {y : Cylinder} (hy : y.2 < 1 / 2) : AgreeNear (c.map a y)
    hΔ.turned.toGraphData (mapData (c.map a) (turnStrands (W a)).toGraphData) :=
  have := σ.t2Space
  (AgreeNear.of_agreeOutside (isClosed_support (pushed c Δ)) hΔ.meetAtLegs.join_agreeOutside_left
    fun h => (hΔ.height_of_mem_pushed h).1.not_gt hy).trans (turnPieces_near a y)

/-- At the middle height of a collar it has only points of the legs that are joined. -/
theorem exists_of_mem_turned {a : A} {y : Cylinder} (hy : c.map a y ∈ hΔ.turned.support)
    (h : y.2 = 1 / 2) : ∃ p ∈ (W a).points, y = proj ⟨p.1, 1 / 2⟩ := by
  refine (hΔ.meetAtLegs.support_join_subset hy).elim (fun hy => ?_)
    fun hy => (hΔ.height_of_mem_pushed hy).2 h
  obtain ⟨b, p, hp, z, -, e⟩ := exists_of_mem_turnPieces hy
  obtain ⟨rfl, rfl⟩ := c.eq_of_map_eq e
  exact ⟨p, hp, Prod.ext rfl h⟩

/-- It has no vertex at the middle height of a collar. -/
theorem turned_vertex_ne {a : A} {y : Cylinder} (h : y.2 = 1 / 2) :
    c.map a y ∉ range hΔ.turned.vertex := by
  rintro ⟨v, hv⟩
  obtain ⟨p, hp, rfl⟩ := hΔ.exists_of_mem_turned (.inl ⟨v, hv⟩) h
  obtain ⟨e, -, -, he⟩ := exists_top_turnPieces (c := c) hp
  obtain ⟨e', -, -, he'⟩ := hΔ.leg a p hp
  replace hv : hΔ.meetAtLegs.join.vertex v = c.map a (proj ⟨p.1, 1 / 2⟩) := hv
  refine hΔ.meetAtLegs.vertex_join_notMem v
    (hv ▸ he ▸ edge_mem_support _ e ⟨zero_le_one, le_rfl⟩) (hv ▸ ?_)
  rw [pushed, support_mapData]
  refine ⟨_, edge_mem_support Δ.toGraphData e' ⟨le_rfl, zero_le_one⟩, ?_⟩
  rw [he', c.shift_map]
  exact congrArg (c.map a) (Prod.ext rfl (show max (-1 : ℝ) ((-1 + 3) / 4) = 1 / 2 by norm_num))

end IsInward

/-! ### Null combinations -/

variable (k : Type w) [Field k] [Linear k C]

/-- **The legs of a null combination turned.** -/
theorem sum_turned {n : ℕ} {x : Fin n → k} {M : List (Leg C)} {y : Fin n → (𝟙_ C ⟶ legsObj M)}
    {G : Fin n → ColouredGraph C σ (univ : Set S)} (hG : ∀ i, IsInward c W (G i)) {h : ℂ → S}
    (hd : IsEmbeddedDisc σ c.interior h)
    (hy : ∀ i, HasValue (G i).toGraphData h unitSquare M (y i))
    (ha : ∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare))
    (h0 : ∑ i, x i • y i = 0) : ∑ i, x i • SpaceWithLegs.mk k (hG i).turned = 0 := by
  have := σ.t2Space
  have hP := c.isSurfaceEmbedding_shift isCollarChange_squeezeUp
  have hd' := hP.disc hd
  have hdis : Disjoint ((c.shift squeezeUp ∘ h) '' unitSquare) (turnPieces c W).support :=
    disjoint_left.2 fun z hz hz' => by
      obtain ⟨a, p, hp, s, hs, rfl⟩ := exists_of_mem_turnPieces hz'
      obtain ⟨w, hw, e⟩ := hz
      have h0 := (c.map_mem_interior a _).1 (c.shift_eq_map_iff.1 e ▸ hd.mapsTo hw)
      refine hs.2.not_gt ((squeezeUp.lt_symm_apply.1 h0).trans' ?_)
      rw [squeezeUp_apply]
      norm_num
  refine SpaceWithLegs.sum_smul_mk k
    (hd'.mono (c.mapsTo_shift fun y => le_max_left _ _).image_subset)
    (fun i => (hG i).meetAtLegs.hasValue_right isPiece_unitSquare hdis
      (HasValue.mapData hP.injective (hy i))) (fun i j => ?_) h0
  have := (hG i).meetAtLegs.join_congr (hG j).meetAtLegs isClosed_empty
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hd')).isClosed
    (agreeOutside_self _ _) (by rw [image_comp]; exact AgreeOutside.mapData (ha i j))
    (empty_disjoint _) (by rwa [union_self])
  rwa [empty_union] at this

end RefinedNotions.StringNet
