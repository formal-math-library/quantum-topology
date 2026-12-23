import Canon.Lemmas.Published5.StringNet.CollarValue
import Canon.Lemmas.Published5.StringNet.FamilyUnion
import Canon.Lemmas.Published5.StringNet.StackLegs

/-!
# The legs of a graph with annuli inserted into its collars

A coloured graph on a surface with parametrised boundary circles is pushed away from the circles,
with its loose ends, and graphs on the annulus are put into the room that becomes free. The legs of
the first graph end where the upper legs of the others start, and the graph with these legs joined
has the lower legs of the others.

## Main definitions

* `Published5.StringNet.Collars.pushedGraph`: the graph pushed away from the circles.
* `Published5.StringNet.Collars.collarGraph`: the graphs on the collars.

## Main results

* `Published5.StringNet.Collars.meetAtLegs`: the two meet in ends of legs.
* `Published5.StringNet.Collars.join_agree`: the legs of the joined graph.
-/

open CategoryTheory MonoidalCategory Set Filter
open BordismPresentation.StringNet BordismPresentation.StringNets
open FurtherTheorems.AnnularNets
open scoped Manifold

universe s v u

namespace Published5.StringNet

namespace Collars

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {A : Type} [Fintype A] (c : Collars σ A) {V W : A → CircleValue C}

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The points of the legs. -/
theorem exists_of_mem_legs {x : S} (hx : x ∈ (strands (c.legs V)).support) :
    ∃ a, ∃ p ∈ (V a).points, ∃ s ∈ Icc (-1 : ℝ) (1 / 4), x = c.map a (proj ⟨p.1, s⟩) := by
  obtain ⟨q, hq, t, ht, rfl⟩ := exists_of_mem_support_strands hx
  obtain ⟨a, -, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  refine ⟨a, p, hp, 1 / 4 + t * (-1 - 1 / 4), ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    congrArg (fun z => c.map a (proj z)) (Complex.ext ?_ (lineMap_im _ _ _))⟩
  rw [lineMap_re]
  simp

variable (Γ : GraphWithLegs σ c.interior (c.value V)) (F : ∀ a, AnnulusGraph (V a) (W a))

/-- The points of the graph on a collar: below the circle they are on the legs. -/
theorem height_of_map_mem {a : A} {y : Cylinder} (hy : c.map a y ∈ Γ.support) :
    -1 ≤ y.2 ∧ (y.2 ≤ 0 → ∃ p ∈ (V a).points, y = proj ⟨p.1, y.2⟩) := by
  have := σ.t2Space
  obtain ⟨K, hK, hKc, ha⟩ := Γ.agree
  by_cases h : c.map a y ∈ K
  · have := (c.map_mem_interior a y).1 (hK h)
    exact ⟨by linarith, fun h => by linarith⟩
  · obtain ⟨b, p, hp, s, hs, e⟩ := c.exists_of_mem_legs
      (mem_support_of_occurs Γ.toColouredGraph hKc.isClosed ha.1 hy h)
    obtain ⟨rfl, rfl⟩ := c.eq_of_map_eq e
    exact ⟨hs.1, fun _ => ⟨p, hp, rfl⟩⟩

/-- The loose ends of the graph. -/
theorem exists_looseEnd {a : A} {p : ℝ × C} (hp : p ∈ (V a).points) :
    ∃ e, Γ.colour e = p.2 ∧ Γ.halfEdges (Γ.target e) = [(e, false)] ∧
      Γ.edge e 1 = c.map a (proj ⟨p.1, -1⟩) := by
  obtain ⟨K, hK, -, ha⟩ := Γ.agree
  have e1 : c.map a ((vertical (1 / 4) (-1) p).1 1) = c.map a (proj ⟨p.1, -1⟩) :=
    congrArg (fun z => c.map a (proj z)) (AffineMap.lineMap_apply_one _ _)
  have hmem : (c.map a ∘ (vertical (1 / 4) (-1) p).1, p.2) ∈ c.legs V :=
    List.mem_flatMap.2 ⟨a, by simp, List.mem_map_of_mem hp⟩
  obtain ⟨e, hc, hh, he⟩ := exists_end_of_strands Γ.toColouredGraph ha.2 hmem false fun h => by
    have h : (0 : ℝ) < -1 := (c.map_mem_interior a (proj ⟨p.1, -1⟩)).1 (hK (e1 ▸ h))
    linarith
  exact ⟨e, hc, hh, he.trans e1⟩

/-- The graph pushed away from the boundary circles, with its loose ends: along each collar it is
squeezed upwards. -/
noncomputable def pushedGraph : ColouredGraph C σ (univ : Set S) :=
  imageGraph (c.isSurfaceEmbedding_shift isCollarChange_squeezeUp) (mapsTo_univ _ _)
    Γ.toColouredGraph

/-- The graphs on the annulus squeezed downwards, with their loose ends above, on the collars. -/
noncomputable def collarGraph : ColouredGraph C σ (univ : Set S) :=
  (familyUnion (fun a => imageGraph (c.isSurfaceEmbedding a) (fun y _ => mem_range_self y)
    (lowerGraph (F a))) c.disjoint).ofSubset (subset_univ _)

/-- The points of the pushed graph on a collar. -/
theorem height_of_mem_pushedGraph {a : A} {y : Cylinder}
    (hy : c.map a y ∈ (c.pushedGraph Γ).support) :
    1 / 2 ≤ y.2 ∧ (y.2 = 1 / 2 → ∃ p ∈ (V a).points, y = proj ⟨p.1, 1 / 2⟩) := by
  rw [pushedGraph, support_mapData] at hy
  obtain ⟨x, hx, h⟩ := hy
  have e : squeezeUp (-1) = 1 / 2 := by
    rw [squeezeUp_apply]
    norm_num
  rcases c.exists_or_forall x with ⟨b, z, rfl⟩ | hx'
  · rw [c.shift_map] at h
    obtain ⟨rfl, rfl⟩ := c.eq_of_map_eq h
    obtain ⟨h0, h1⟩ := c.height_of_map_mem Γ hx
    change 1 / 2 ≤ squeezeUp z.2 ∧ (squeezeUp z.2 = 1 / 2 → _)
    rw [← e, squeezeUp.le_iff_le, squeezeUp.injective.eq_iff]
    refine ⟨h0, fun h => ?_⟩
    obtain ⟨p, hp, e⟩ := h1 (by rw [h]; norm_num)
    exact ⟨p, hp, Prod.ext (congrArg Prod.fst e :) (congrArg squeezeUp h)⟩
  · rw [c.shift_of_forall _ hx'] at h
    exact (hx' a ⟨y, h.symm⟩).elim

/-- The points of the graphs on the collars. -/
theorem exists_of_mem_collarGraph {x : S} (hx : x ∈ (c.collarGraph F).support) :
    ∃ a, ∃ y ∈ (lowerGraph (F a)).support, x = c.map a y := by
  obtain ⟨a, ha⟩ := exists_of_mem_support_familyUnion _ c.disjoint hx
  rw [support_mapData] at ha
  obtain ⟨y, hy, rfl⟩ := ha
  exact ⟨a, y, hy, rfl⟩

/-- **The two graphs meet in ends of legs.** -/
theorem meetAtLegs : MeetAtLegs (c.pushedGraph Γ) (c.collarGraph F) := by
  intro x h₁ h₂
  obtain ⟨a, y, hy, rfl⟩ := c.exists_of_mem_collarGraph F h₂
  obtain ⟨h0, h1⟩ := c.height_of_mem_pushedGraph Γ h₁
  obtain ⟨p, hp, rfl⟩ := h1 (le_antisymm (height_of_mem_lowerGraph (F a) hy).1 h0)
  obtain ⟨e₁, c₁, a₁, b₁⟩ := c.exists_looseEnd Γ hp
  obtain ⟨e₂, c₂, a₂, b₂⟩ := exists_top (F a) hp
  obtain ⟨e₃, c₃, b₃, a₃⟩ := exists_source_familyUnion
    (fun a => imageGraph (c.isSurfaceEmbedding a) (fun y _ => mem_range_self y) (lowerGraph (F a)))
    c.disjoint (a := a) (e := e₂) a₂
  refine ⟨e₁, e₃, (congrArg (c.shift squeezeUp) b₁).trans ((c.shift_map _ _ _).trans
    (congrArg (c.map a) (Prod.ext rfl ?_))), (congrFun b₃ 0).trans (congrArg (c.map a)
      ((congrArg (heightMap squeezeDown) b₂).trans (Prod.ext rfl ?_))), a₁, a₃,
        c₁.trans (c₃.trans c₂).symm⟩
  · change max (-1 : ℝ) ((-1 + 3) / 4) = 1 / 2
    norm_num
  · change min (2 : ℝ) (2 / 4) = 1 / 2
    norm_num

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [Fintype A] in
/-- The legs below of the graphs on one collar. -/
theorem collarGraph_leg (a : A) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 16 ∧ ∀ K : Set S,
    c.map a '' {x | x.2 ∈ Icc ε (13 / 16)} ⊆ K →
      (mapData (c.map a) (lowerGraph (F a)).toGraphData).AgreeOutside
        (strands ((W a).points.map fun x => (c.map a ∘ (vertical (1 / 4) (-1) x).1, x.2))) K := by
  obtain ⟨ε, h0, h1, ha⟩ := lowerGraph_agreeOutside (V := ⟨[], by simp, by simp⟩) (F a)
  have e : (W a).points.map (fun x => (c.map a ∘ (vertical (1 / 4) (-1) x).1, x.2)) =
      (annulusLegs ⟨[], by simp, by simp⟩ (W a)).map fun p => (c.map a ∘ p.1, p.2) := by
    rw [annulusLegs, List.map_nil, List.nil_append, List.map_map]
    rfl
  refine ⟨ε, h0, h1, fun K hK => ?_⟩
  rw [e, ← mapData_strands]
  refine AgreeOutside.of_support (agreeOutside_image (φ := c.map a) ha) ?_ ?_
  · rw [support_mapData]
    rintro _ ⟨⟨x, hx, rfl⟩, y, hy, h⟩
    obtain ⟨-, rfl⟩ := c.eq_of_map_eq h
    exact hK ⟨y, ⟨hy, (height_of_mem_lowerGraph (F a) hx).1.trans (by norm_num)⟩, rfl⟩
  · rw [support_mapData]
    rintro _ ⟨⟨x, hx, rfl⟩, y, hy, h⟩
    obtain ⟨-, rfl⟩ := c.eq_of_map_eq h
    obtain ⟨q, hq, t, ht, rfl⟩ := exists_of_mem_support_strands hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 ((List.mem_append.1 hq).resolve_left (by simp))
    refine hK ⟨_, ⟨hy, (lineMap_im _ _ _).trans_le ?_⟩, rfl⟩
    norm_num
    linarith [ht.1]

/-- **The legs of the joined graph.** -/
theorem join_agree : ∃ K ⊆ c.interior, IsCompact K ∧
    (c.meetAtLegs Γ F).join.AgreeOutside (strands (c.legs W)) K := by
  have := σ.t2Space
  obtain ⟨K₀, hK₀, hc, ha⟩ := Γ.agree
  choose ε hε hε' hF using c.collarGraph_leg F
  have hP := c.isSurfaceEmbedding_shift isCollarChange_squeezeUp
  set K : Set S := c.shift squeezeUp '' K₀ ∪
    ⋃ a, c.map a '' {x | x.2 ∈ Icc (ε a) (13 / 16)} with hK
  have hsub : ∀ a, c.map a '' {x | x.2 ∈ Icc (ε a) (13 / 16)} ⊆ K := fun a =>
    (subset_iUnion (fun a => c.map a '' {x | x.2 ∈ Icc (ε a) (13 / 16)}) a).trans subset_union_right
  have hpush : (c.pushedGraph Γ).support ⊆ K := by
    rw [pushedGraph, support_mapData]
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxK : x ∈ K₀
    · exact .inl (mem_image_of_mem _ hxK)
    obtain ⟨a, p, -, s, hs, rfl⟩ := c.exists_of_mem_legs
      (mem_support_of_occurs Γ.toColouredGraph hc.isClosed ha.1 hx hxK)
    refine hsub a ⟨_, ⟨?_, ?_⟩, (c.shift_map _ a _).symm⟩
    · exact (le_max_right s ((s + 3) / 4)).trans' (by linarith [hε' a, hs.1])
    · exact max_le (hs.2.trans (by norm_num))
        (show (s + 3) / 4 ≤ 13 / 16 by linarith [hs.2])
  refine ⟨K, union_subset (((c.mapsTo_shift fun y => le_max_left _ _).mono_left hK₀).image_subset)
    (iUnion_subset fun a => ?_), (hc.image hP.continuous).union (isCompact_iUnion fun a =>
      (isCompact_annulus _ _).image (c.isSurfaceEmbedding a).continuous),
    AgreeOutside.trans (agreeOutside_mono hpush (c.meetAtLegs Γ F).join_agreeOutside_right)
      ⟨?_, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (c.map_mem_interior a x).2 ((hε a).trans_le hx.1)
  · refine familyUnion_occursOutside _ c.disjoint fun a => OccursOutside.trans (hF a K (hsub a)).1
      (strands_occursOutside_of_subset (fun p hp => ?_) K)
    exact List.mem_flatMap.2 ⟨a, by simp, hp⟩
  · refine strands_occursOutside_of_forall fun p hp => ?_
    obtain ⟨a, -, hp⟩ := List.mem_flatMap.1 hp
    exact ⟨_, hp, OccursOutside.trans (hF a K (hsub a)).2
      (occursOutside_familyUnion (fun a => imageGraph (c.isSurfaceEmbedding a)
        (fun y _ => mem_range_self y) (lowerGraph (F a))) c.disjoint a K)⟩

end Collars

end Published5.StringNet
