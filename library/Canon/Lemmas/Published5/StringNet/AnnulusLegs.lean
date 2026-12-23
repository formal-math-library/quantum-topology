import Canon.Lemmas.Published5.StringNet.StrandPieces

/-!
# The legs of a graph on the annulus

A graph on the annulus from `V` to `W` has a loose end above the annulus at every point of `V` and
one below it at every point of `W`.

## Main results

* `Published5.StringNet.exists_agreeOutside`: a graph consists of the legs outside the part between
  two heights.
* `Published5.StringNet.height_of_mem_support`: the heights of the points of a graph.
* `Published5.StringNet.exists_top`, `exists_bottom`: the loose ends.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets
open FurtherTheorems.AnnularNets

universe v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {V W : CircleValue C}

/-- A compact part of the open annulus lies between two heights. -/
theorem exists_slab {K : Set Cylinder} (hK : IsCompact K) (hU : K ⊆ {x | x.2 ∈ Ioo (0 : ℝ) 1}) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 16 ∧ K ⊆ {x | x.2 ∈ Icc ε (1 - ε)} := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1 / 16, by norm_num, le_rfl, empty_subset _⟩
  obtain ⟨x, hx, hx'⟩ := hK.exists_isMinOn hne continuous_snd.continuousOn
  obtain ⟨y, hy, hy'⟩ := hK.exists_isMaxOn hne continuous_snd.continuousOn
  have h0 : 0 < x.2 := (hU hx).1
  have h1 : 0 < 1 - y.2 := sub_pos.2 (hU hy).2
  refine ⟨min (1 / 16) (min x.2 (1 - y.2)), by positivity, min_le_left _ _, fun z hz => ⟨?_, ?_⟩⟩
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (hx' hz))
  · have h2 : min (1 / 16) (min x.2 (1 - y.2)) ≤ 1 - y.2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h3 : z.2 ≤ y.2 := hy' hz
    linarith

/-- A graph on the annulus consists of the legs outside the part between two heights. -/
theorem exists_agreeOutside (G : AnnulusGraph V W) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 16 ∧
    G.AgreeOutside (strands (annulusLegs V W)) {x | x.2 ∈ Icc ε (1 - ε)} := by
  obtain ⟨K, hKU, hK, ha⟩ := G.agree
  obtain ⟨ε, h0, h1, hε⟩ := exists_slab hK hKU
  exact ⟨ε, h0, h1, agreeOutside_mono hε ha⟩

/-- A graph on the annulus with its loose ends lies between the heights `-1` and `2`, and meets
these heights in the loose ends. -/
theorem height_of_mem_support (G : AnnulusGraph V W) {x : Cylinder} (hx : x ∈ G.support) :
    x.2 ∈ Icc (-1 : ℝ) 2 ∧ (x.2 = -1 → ∃ p ∈ W.points, x = proj ⟨p.1, -1⟩) ∧
      (x.2 = 2 → ∃ p ∈ V.points, x = proj ⟨p.1, 2⟩) := by
  obtain ⟨ε, h0, -, ha⟩ := exists_agreeOutside G
  by_cases hK : x.2 ∈ Icc ε (1 - ε)
  · have h1 := hK.1
    have h2 := hK.2
    exact ⟨⟨by linarith, by linarith⟩, fun h => by linarith, fun h => by linarith⟩
  obtain ⟨q, hq, t, ht, rfl⟩ := exists_of_mem_support_strands (mem_support_of_occurs
    G.toColouredGraph (isClosed_Icc.preimage continuous_snd) ha.1 hx hK)
  have ht0 := ht.1
  have ht1 := ht.2
  rcases List.mem_append.1 hq with h | h <;> obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  · have e : (vertical 2 (3 / 4) p).1 t = proj ⟨p.1, 2 + t * (3 / 4 - 2)⟩ :=
      congrArg proj (Complex.ext (by rw [lineMap_re]; simp) (lineMap_im _ _ _))
    have e' : ((vertical 2 (3 / 4) p).1 t).2 = 2 + t * (3 / 4 - 2) := by rw [e]; rfl
    rw [e', e]
    exact ⟨⟨by linarith, by linarith⟩, fun h => by linarith, fun h => ⟨p, hp, by rw [h]⟩⟩
  · have e : (vertical (1 / 4) (-1) p).1 t = proj ⟨p.1, 1 / 4 + t * (-1 - 1 / 4)⟩ :=
      congrArg proj (Complex.ext (by rw [lineMap_re]; simp) (lineMap_im _ _ _))
    have e' : ((vertical (1 / 4) (-1) p).1 t).2 = 1 / 4 + t * (-1 - 1 / 4) := by rw [e]; rfl
    rw [e', e]
    exact ⟨⟨by linarith, by linarith⟩, fun h => ⟨p, hp, by rw [h]⟩, fun h => by linarith⟩

/-- The loose ends above. -/
theorem exists_top (G : AnnulusGraph V W) {p : ℝ × C} (hp : p ∈ V.points) :
    ∃ e, G.colour e = p.2 ∧ G.halfEdges (G.source e) = [(e, true)] ∧
      G.edge e 0 = proj ⟨p.1, 2⟩ := by
  obtain ⟨ε, h0, -, ha⟩ := exists_agreeOutside G
  have e0 : (vertical 2 (3 / 4) p).1 0 = proj ⟨p.1, 2⟩ :=
    congrArg proj (AffineMap.lineMap_apply_zero _ _)
  obtain ⟨e, hc, hh, he⟩ := exists_end_of_strands G.toColouredGraph ha.2
    (List.mem_append_left _ (List.mem_map_of_mem hp)) true fun h => by
      have h : (2 : ℝ) ≤ 1 - ε := (congrArg Prod.snd e0).symm.trans_le h.2
      linarith
  exact ⟨e, hc, hh, he.trans e0⟩

/-- The loose ends below. -/
theorem exists_bottom (G : AnnulusGraph V W) {p : ℝ × C} (hp : p ∈ W.points) :
    ∃ e, G.colour e = p.2 ∧ G.halfEdges (G.target e) = [(e, false)] ∧
      G.edge e 1 = proj ⟨p.1, -1⟩ := by
  obtain ⟨ε, h0, -, ha⟩ := exists_agreeOutside G
  have e1 : (vertical (1 / 4) (-1) p).1 1 = proj ⟨p.1, -1⟩ :=
    congrArg proj (AffineMap.lineMap_apply_one _ _)
  obtain ⟨e, hc, hh, he⟩ := exists_end_of_strands G.toColouredGraph ha.2
    (List.mem_append_right _ (List.mem_map_of_mem hp)) false fun h => by
      have h : ε ≤ (-1 : ℝ) := h.1.trans_eq (congrArg Prod.snd e1)
      linarith
  exact ⟨e, hc, hh, he.trans e1⟩

end Published5.StringNet
