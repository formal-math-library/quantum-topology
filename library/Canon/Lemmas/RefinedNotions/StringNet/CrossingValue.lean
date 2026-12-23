import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossGerm
import Canon.Lemmas.RefinedNotions.StringNet.CappedNear
import Canon.Lemmas.RefinedNotions.StringNet.CrossingBox
import Canon.Lemmas.RefinedNotions.StringNet.LegShift

/-!
# A loop that crosses a leg above or below the turn

A loop round a boundary circle crosses the leg of a graph. When the leg is continued to the marked
point, its direction turns below the loop. In a small loop round the marked point that is moved up,
the direction turns above the loop. The two graphs have the same value in a box at the leg.

## Main results

* `RefinedNotions.StringNet.IsFilling.hasValue_loopBox`: the loop on the collar.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory ExactPairing Set Function Filter Topology
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet
open scoped Manifold

universe s t v u

section Tube

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]

/-- The crossing on the annulus. -/
theorem hasNode_loopTubeData (Y A : C)
    (x : 𝟙_ C ⟶ lineObj [(Y, false), (A, true), (Y, true), (A, !true)]) :
    HasNode (loopTubeData Y A true x) (proj ⟨1 / 2, 1 / 2⟩) ([0, 1, 2, 3].map (crossArm (1 / 2)))
      [(Y, false), (A, true), (Y, true), (A, false)] x := by
  refine ⟨(2 : Fin 3), rfl, ⟨rfl, ?_⟩, fun i a K ha hK => ?_⟩
  · exact Category.comp_id _
  have h1 := Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)
  match i with
  | 0 =>
    obtain rfl := Option.some.inj ha
    obtain rfl := Option.some.inj hK
    filter_upwards [h1] with t ht
    exact ⟨⟨1 / 2, 2 - 3 / 2 * (1 - t)⟩, ⟨rfl, by linarith [ht.1]⟩, rfl⟩
  | 1 =>
    obtain rfl := Option.some.inj ha
    obtain rfl := Option.some.inj hK
    filter_upwards [h1] with t ht
    exact ⟨⟨1 / 2 + -t, 1 / 2⟩, ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩, rfl⟩
  | 2 =>
    obtain rfl := Option.some.inj ha
    obtain rfl := Option.some.inj hK
    filter_upwards [h1] with t ht
    exact ⟨⟨1 / 2, 1 / 2 - 3 / 2 * t⟩, ⟨rfl, by linarith [ht.1]⟩, rfl⟩
  | 3 =>
    obtain rfl := Option.some.inj ha
    obtain rfl := Option.some.inj hK
    filter_upwards [h1] with t ht
    refine ⟨⟨1 / 2 + t, 1 / 2⟩, ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩, proj_eq_iff.2
      ⟨⟨1, ?_⟩, rfl⟩⟩
    change 1 / 2 + t - (1 / 2 + -(1 - t)) = _
    push_cast
    ring
  | i + 4 => simp at hK

/-- The points of the graph with the loop. -/
theorem eq_of_mem_loopTubeData {Y A : C}
    {x : 𝟙_ C ⟶ lineObj [(Y, false), (A, true), (Y, true), (A, !true)]} {y : Cylinder}
    (hy : y ∈ (loopTubeData Y A true x).support) : y = proj ⟨1 / 2, y.2⟩ ∨ y.2 = 1 / 2 := by
  rcases hy with ⟨i, rfl⟩ | hy
  · change Fin 3 at i
    fin_cases i
    exacts [.inl rfl, .inl rfl, .inl rfl]
  · obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hy
    change Fin 3 at i
    fin_cases i
    exacts [.inl rfl, .inl rfl, .inr rfl]

end Tube

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T]
  [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {A : Type} [Fintype A] {c : Collars σ A} {τ : SurfaceOrientation T}
  {ι : S → T} {h : A → ℂ → T}
  {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

namespace IsFilling

variable (H : IsFilling c τ ι h) {Y : A → C}

/-- Below the boundary circle the only vertex is that where the direction turns. -/
theorem eq_of_vertex_capped {W : A → CircleValue C} (hW : ∀ a, (W a).points = [(1 / 2, Y a)])
    (Γ : GraphWithLegs σ c.interior (c.value W)) {a : A} {y : Cylinder} (hy : y.2 ≤ 0)
    {q : Fin (H.capped hW Γ).1.numVertices} (hq : (H.capped hW Γ).1.vertex q = ι (c.map a y)) :
    y = proj ⟨1 / 2, -2⟩ := by
  rw [H.collar a y hy] at hq
  rcases H.vertex_capped hW Γ (polar_mem hy) hq with e | e
  · exact (polar_ne y e).elim
  · refine injective_polar (e.trans ?_)
    have h2 : radius (-2) = 1 / 4 := by
      have := radius_intCast (-2)
      norm_num at this ⊢
      exact this
    rw [polar_half, h2, lineMap_rim]
    norm_num

variable (Γ : GraphWithLegs σ c.interior (c.value fun a => legValue (Y a))) {f : A}

/-- On a collar the graph with a straight leg has only one vertex. -/
theorem eq_of_vertex_straight {y : Cylinder} (hy : y.2 < 1 / 2)
    {q : Fin (H.straight Γ).1.numVertices} (hq : (H.straight Γ).1.vertex q = ι (c.map f y)) :
    y = proj ⟨1 / 2, -2⟩ := by
  by_cases hy0 : y.2 ≤ 0
  · exact H.eq_of_vertex_capped _ _ hy0 hq
  obtain ⟨w, hw⟩ := (H.capped_near (fun _ => rfl) Γ (fun a => identityGraph (legValue (Y a)))
    (show -1 < y.2 by linarith) hy).mem_range ⟨q, hq⟩
  obtain rfl := (c.isSurfaceEmbedding f).injective (H.isSurfaceEmbedding.injective hw)
  obtain ⟨i, b, rfl⟩ := exists_strandEnd ((legValue (Y f)).points.map (vertical 2 (-1))) w
  obtain rfl : i = ⟨0, one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
  have e : ∀ b, (lowerGraph (identityGraph (legValue (Y f)))).vertex (strandEnd
      ((legValue (Y f)).points.map (vertical 2 (-1))) ⟨0, one_pos⟩ b) =
        proj ⟨1 / 2, squeezeDown (cond b 2 (-1))⟩ := fun b => by
    refine (congrArg (heightMap squeezeDown) (vertex_strandEnd _ _ b)).trans ?_
    cases b
    · exact congrArg (fun z => heightMap squeezeDown (proj z)) (AffineMap.lineMap_apply_one _ _)
    · exact congrArg (fun z => heightMap squeezeDown (proj z)) (AffineMap.lineMap_apply_zero _ _)
  rw [e] at hy hy0
  cases b
  · exact (hy0 (show squeezeDown (-1) ≤ 0 by rw [squeezeDown_apply]; norm_num)).elim
  · exact absurd (show squeezeDown 2 < 1 / 2 from hy) (by rw [squeezeDown_apply]; norm_num)

variable [DecidableEq A] {B : C}
  (x : 𝟙_ C ⟶ lineObj [(Y f, false), (B, true), (Y f, true), (B, !true)])

/-- On the collar the graph with the loop is the leg and the loop. -/
theorem eq_of_mem_loop {y : Cylinder} (hy : y.2 < 1 / 2) (hx : ι (c.map f y) ∈
      (H.capped (fun _ => rfl) (collarInsertion Γ (update (fun a => identityGraph (legValue (Y a)))
        f (loopTube (Y f) B true x)))).1.support) :
    y = proj ⟨1 / 2, y.2⟩ ∨ y.2 = 1 / 8 := by
  rcases (H.meetAtLegs (fun _ => rfl) (collarInsertion Γ (update (fun a =>
    identityGraph (legValue (Y a))) f
      (loopTube (Y f) B true x)))).support_join_subset hx with hx | hx
  · rw [support_mapData] at hx
    obtain ⟨z, hx, e⟩ := hx
    obtain rfl := H.isSurfaceEmbedding.injective e
    rcases (c.meetAtLegs Γ (update (fun a => identityGraph (legValue (Y a))) f
      (loopTube (Y f) B true x))).support_join_subset hx with hx | hx
    · exact absurd (c.height_of_mem_pushedGraph Γ hx).1 (not_le.2 hy)
    · have hx := (c.map_mem_collarGraph _).1 hx
      rw [update_self, lowerGraph, support_mapData] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      refine (eq_of_mem_loopTubeData hz).imp (fun e => ?_) fun e => ?_
      · exact Prod.ext (congrArg Prod.fst e :) rfl
      · refine (congrArg squeezeDown e).trans ?_
        rw [squeezeDown_apply]
        norm_num
  · obtain ⟨b, e⟩ | ⟨b, z, -, e⟩ := H.exists_of_mem_caps hx
    · exact (H.apply_ne _ b e).elim
    · obtain ⟨-, rfl⟩ := c.eq_of_map_eq (H.isSurfaceEmbedding.injective e)
      exact .inl rfl

/-- On the collar this graph has two vertices. -/
theorem eq_of_vertex_loop {y : Cylinder} (hy : y.2 < 1 / 2) (hx : ι (c.map f y) ∈
      range (H.capped (fun _ => rfl) (collarInsertion Γ (update (fun a =>
        identityGraph (legValue (Y a))) f (loopTube (Y f) B true x)))).1.vertex) :
    y = proj ⟨1 / 2, -2⟩ ∨ y = proj ⟨1 / 2, 1 / 8⟩ := by
  by_cases hy0 : y.2 ≤ 0
  · exact .inl (H.eq_of_vertex_capped _ _ hy0 hx.choose_spec)
  obtain ⟨w, hw⟩ := (H.capped_near (fun _ => rfl) Γ _ (show -1 < y.2 by linarith) hy).mem_range hx
  obtain rfl := (c.isSurfaceEmbedding f).injective (H.isSurfaceEmbedding.injective hw)
  revert w
  rw [update_self]
  intro w hy hx hy0 hw
  have hy : squeezeDown ((loopTubeData (Y f) B true x).vertex w).2 < 1 / 2 := hy
  have hy0 : ¬ squeezeDown ((loopTubeData (Y f) B true x).vertex w).2 ≤ 0 := hy0
  rw [squeezeDown_apply] at hy hy0
  change Fin 3 at w
  fin_cases w
  · exact absurd (show min (2 : ℝ) (2 / 4) < 1 / 2 from hy) (by norm_num)
  · exact absurd (show min (-1 : ℝ) (-1 / 4) ≤ 0 by norm_num) hy0
  · refine .inr (Prod.ext rfl ?_)
    change squeezeDown (1 / 2) = 1 / 8
    rw [squeezeDown_apply]
    norm_num

/-- The crossing on the collar. -/
theorem hasNode_loop : HasNode (H.capped (fun _ => rfl) (collarInsertion Γ (update (fun a =>
      identityGraph (legValue (Y a))) f (loopTube (Y f) B true x)))).1.toGraphData
    ((ι ∘ c.map f) (proj ⟨1 / 2, 1 / 8⟩))
    ([0, 1, 2, 3].map fun i => (ι ∘ c.map f) '' crossArm (1 / 8) i)
    [(Y f, false), (B, true), (Y f, true), (B, false)] x := by
  have h8 : squeezeDown (1 / 2) = 1 / 8 := by
    rw [squeezeDown_apply]
    norm_num
  refine HasNode.congr ?_ (H.capped_near (fun _ => rfl) Γ _ (y := proj ⟨1 / 2, 1 / 8⟩)
    (show (-1 : ℝ) < 1 / 8 by norm_num) (show (1 / 8 : ℝ) < 1 / 2 by norm_num)).symm
  rw [update_self]
  have key := (hasNode_loopTubeData (Y f) B x).image ((ι ∘ c.map f) ∘ heightMap squeezeDown)
  rw [show ((ι ∘ c.map f) ∘ heightMap squeezeDown) (proj ⟨1 / 2, 1 / 2⟩) =
    (ι ∘ c.map f) (proj ⟨1 / 2, 1 / 8⟩) from congrArg (ι ∘ c.map f) (Prod.ext rfl h8)] at key
  refine key.mono ?_
  rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  rintro i - _ ⟨y, hy, rfl⟩
  exact ⟨_, h8 ▸ heightMap_mem_crossArm squeezeDown hy, rfl⟩

/-- **The value of the graph with the loop on the collar** in a box at the leg. -/
theorem hasValue_loopBox {β : HalfBraiding (Y f)} {β' : HalfBraiding ((Y f)ᘁ : C)}
    (hβ : ∀ U, (β'.β U).hom = rotate (Y f) ((Y f)ᘁ : C) (β.β U).inv) :
    HasValue (H.capped (fun _ => rfl) (collarInsertion Γ (update (fun a =>
        identityGraph (legValue (Y a))) f (loopTube (Y f) B true
          (letterCrossing (⟨Y f, β⟩ : Center C) (B, true)))))).1.toGraphData (loopBox c ι f)
      unitSquare [⟨⟨1 / 2, 0⟩, ((Y f)ᘁ, false)⟩, ⟨⟨1, 10 / 11⟩, (B, false)⟩,
        ⟨⟨1 / 2, 1⟩, (Y f, false)⟩, ⟨⟨0, 10 / 11⟩, (B, true)⟩]
      (letterCrossing (⟨_, β'⟩ : Center C) (B, false)) := by
  have h1 : (-3 + (7 / 16 - -3) * (16 / 55) : ℝ) = -2 := by norm_num
  have h2 : (-3 + (7 / 16 - -3) * (10 / 11) : ℝ) = 1 / 8 := by norm_num
  refine hasValue_turn_crossing (φ := ι ∘ c.map f) (a := -3) (b := 7 / 16) (p := 16 / 55)
    (q := 10 / 11) (H.isSurfaceEmbedding.comp (c.isSurfaceEmbedding f)) _ (by norm_num)
    (fun y hy hx => ?_) (fun w y hy hw => ?_) ?_ hβ (by norm_num) (by norm_num) (by norm_num) ?_
  · rw [h2]
    exact H.eq_of_mem_loop Γ _ (hy.2.trans_lt (by norm_num)) hx
  · rw [h1, h2]
    exact H.eq_of_vertex_loop Γ _ (hy.2.trans_lt (by norm_num)) ⟨w, hw⟩
  · rw [h1]
    exact H.hasNode_capped (fun _ => rfl) _ f
  · rw [h2]
    exact H.hasNode_loop Γ _

end IsFilling

end RefinedNotions.StringNet
