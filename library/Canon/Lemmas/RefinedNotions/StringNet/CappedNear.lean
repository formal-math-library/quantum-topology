import Canon.Lemmas.RefinedNotions.StringNet.CappedLeg
import Canon.Lemmas.RefinedNotions.StringNet.CrossArms
import Canon.Lemmas.Published5.StringNet.InsertionNear

/-!
# A continued graph on the collars

A graph whose legs are continued to the marked points is on a collar, when graphs on annuli have
been inserted there, the graph on the annulus. Further down it is the leg, which turns its
direction at one vertex.

## Main results

* `RefinedNotions.StringNet.IsFilling.capped_near`: the graph on the collar.
* `RefinedNotions.StringNet.IsFilling.hasNode_capped`: the vertex where the direction turns.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set Filter Topology
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet FurtherNotions.StringNetUnion
open scoped Manifold

universe s t v u

section Drawing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {T : Type t}
  {V E : Type} [Fintype V] [Fintype E]

/-- A vertex of a drawing after numbering. -/
theorem hasNode_toData (D : Drawing C T V E) (w : V) {N : List (Set T)}
    (hN : ∀ (i : ℕ) a K, (D.halfEdges w)[i]? = some a → N[i]? = some K →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), D.edge a.1 (cond a.2 t (1 - t)) ∈ K) :
    HasNode D.toData (D.vertex w) N ((D.halfEdges w).map fun a => (D.colour a.1, a.2))
      (D.vertexColour w) := by
  obtain ⟨i, rfl⟩ := (Fintype.equivFin V).symm.surjective w
  refine ⟨i, rfl, ⟨by simp [GraphData.ends, Function.comp_def], ?_⟩, fun j a K ha hK => ?_⟩
  · simp [Drawing.toData, castLine]
  · change ((D.halfEdges ((Fintype.equivFin V).symm i)).map _)[j]? = some a at ha
    rw [List.getElem?_map, Option.map_eq_some_iff] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    simpa [GraphData.germ] using hN j b K hb hK

end Drawing

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] {S : Type s} [TopologicalSpace S]
  [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {T : Type t} [TopologicalSpace T]
  [ChartedSpace ℂ T] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type}
  [Fintype A] {c : Collars σ A} {τ : SurfaceOrientation T} {ι : S → T} {h : A → ℂ → T}
  {Y : A → C} {V W : A → CircleValue C}

namespace IsFilling

variable (H : IsFilling c τ ι h) (hW : ∀ a, (W a).points = [(1 / 2, Y a)])

/-- **On the lower half of a collar** the continued graph is the graph that has been inserted. -/
theorem capped_near (Γ : GraphWithLegs σ c.interior (c.value V)) (F : ∀ a, AnnulusGraph (V a) (W a))
    {a : A} {y : Cylinder} (h₁ : -1 < y.2) (h₂ : y.2 < 1 / 2) :
    AgreeNear (ι (c.map a y)) (H.capped hW (collarInsertion Γ F)).1.toGraphData
      (mapData (ι ∘ c.map a) (lowerGraph (F a)).toGraphData) := by
  have := τ.t2Space
  refine (AgreeNear.of_agreeOutside (isClosed_support (H.caps Y))
    (H.meetAtLegs hW (collarInsertion Γ F)).join_agreeOutside_left fun hx => ?_).trans
      ((c.insertion_near_collar Γ F h₂).image H.isSurfaceEmbedding.isOpenMap
        H.isSurfaceEmbedding.injective)
  obtain ⟨b, e⟩ | ⟨b, s, hs, e⟩ := H.exists_of_mem_caps hx
  · exact H.apply_ne _ b e
  · obtain ⟨-, rfl⟩ := c.eq_of_map_eq (H.isSurfaceEmbedding.injective e)
    exact hs.not_gt h₁

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [Fintype A] in
/-- The points straight above the centre of a disc are on the collar. -/
theorem exists_half_eq (H : IsFilling c τ ι h) (a : A) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1 / 2)) :
    ∃ y, radius y = 2 * s ∧ ι (c.map a (proj ⟨1 / 2, y⟩)) = h a ⟨1 / 2, 1 / 2 + s⟩ := by
  obtain ⟨y, hy⟩ := exists_radius_eq (r := 2 * s) (by linarith [hs.1])
  have h0 : y ≤ 0 := strictMono_radius.le_iff_le.1
    (hy.trans_le ((by linarith [hs.2] : 2 * s ≤ 1).trans_eq
      (by simpa using (radius_intCast 0).symm)))
  refine ⟨y, hy, ?_⟩
  rw [H.collar a _ h0, polar_half, hy, lineMap_rim, mul_div_cancel_left₀ _ two_ne_zero]

/-- **The vertex where the direction of the leg turns.** -/
theorem hasNode_capped (Γ : GraphWithLegs σ c.interior (c.value W)) (a : A) :
    HasNode (H.capped hW Γ).1.toGraphData (ι (c.map a (proj ⟨1 / 2, -2⟩)))
      ([0, 2].map fun i => (ι ∘ c.map a) '' crossArm (-2) i)
      [(Y a, false), ((Y a)ᘁ, false)] (turnOn ((Y a)ᘁ, true)) := by
  have := τ.t2Space
  have h2 : radius (-2) = 1 / 4 := by
    have := radius_intCast (-2)
    norm_num at this ⊢
    exact this
  have key : ι (c.map a (proj ⟨1 / 2, -2⟩)) = h a ⟨1 / 2, 5 / 8⟩ := by
    rw [H.collar a _ (show (-2 : ℝ) ≤ 0 by norm_num), polar_half, h2, lineMap_rim]
    norm_num
  refine HasNode.congr (G := (H.caps Y).toGraphData) ?_ (AgreeNear.of_agreeOutside
    (isClosed_support (H.imageOf Γ)) (H.meetAtLegs hW Γ).join_agreeOutside_right fun hx => ?_).symm
  · rw [key]
    refine hasNode_toData (capDrawing h Y) (a, none) fun i x K hx hK => ?_
    match i with
    | 0 =>
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hK
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      obtain ⟨y, hy, e⟩ := H.exists_half_eq a (s := 1 / 8 + t / 8)
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine ⟨_, ⟨_, ⟨rfl, strictMono_radius.le_iff_le.1 (by linarith [ht.1])⟩, rfl⟩, e.trans ?_⟩
      simp only [capDrawing, capHeight, cond_true, cond_false]
      congr 2
      ring
    | 1 =>
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hK
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      obtain ⟨y, hy, e⟩ := H.exists_half_eq a (s := 1 / 8 - t / 8)
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine ⟨_, ⟨_, ⟨rfl, strictMono_radius.le_iff_le.1 (by linarith [ht.1])⟩, rfl⟩, e.trans ?_⟩
      simp only [capDrawing, capHeight, cond_false]
      congr 2
      ring
    | i + 2 => simp at hK
  · rw [support_mapData] at hx
    obtain ⟨x, hx, e⟩ := hx
    obtain rfl := H.isSurfaceEmbedding.injective e
    have := (c.height_of_map_mem Γ hx).1
    norm_num [proj] at this

end IsFilling

end RefinedNotions.StringNet
