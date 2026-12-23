/-
The legs of graphs on the annulus whose legs all run out of it.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.Out
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.Upright

/-!
# The legs of graphs on the annulus with outward legs

## Main results

* `Links5.StringNet.exists_agreeOutside_out`: a graph consists of the legs outside the part between
  two heights.
* `Links5.StringNet.height_of_mem_out`: the heights of the points of a graph.
* `Links5.StringNet.exists_top_out`, `Links5.StringNet.exists_bottom_out`: the loose ends.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet hiding strands

noncomputable section

namespace Links5.StringNet

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {V W : CircleValue C}

/-- The annulus squeezed downwards. -/
theorem image_squeezeDown : heightMap squeezeDown '' {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1} ⊆
    {x | x.2 ∈ Ioo (0 : ℝ) (1 / 4)} := by
  rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
  exact ⟨lt_min h1 (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩

/-- The points of a boundary value with the duals of their objects. -/
def dualPoints (V : CircleValue C) : List (ℝ × C) :=
  V.points.map fun x => (x.1, (x.2ᘁ : C))

omit [Preadditive C] in
/-- The legs as pillars. -/
theorem outLegs_eq (V W : CircleValue C) :
    outLegs V W = pillars (dualPoints V) W.points (3 / 4) 2 (1 / 4) (-1) := by
  rw [pillars, dualPoints, List.map_map]
  rfl

/-- A graph with outward legs consists of them outside the part between two heights. -/
theorem exists_agreeOutside_out (G : OutGraph V W) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 16 ∧
    G.AgreeOutside (Published5.StringNet.strands (outLegs V W)) {x | x.2 ∈ Icc ε (1 - ε)} := by
  obtain ⟨K, hKU, hK, ha⟩ := G.agree
  obtain ⟨ε, h0, h1, hε⟩ := exists_slab hK hKU
  exact ⟨ε, h0, h1, agreeOutside_mono hε ha⟩

/-- A graph with outward legs lies between the heights `-1` and `2`, and meets these heights in the
loose ends. -/
theorem height_of_mem_out (G : OutGraph V W) {x : Cylinder} (hx : x ∈ G.support) :
    x.2 ∈ Icc (-1 : ℝ) 2 ∧ (x.2 = -1 → ∃ p ∈ W.points, x = proj ⟨p.1, -1⟩) ∧
      (x.2 = 2 → ∃ p ∈ V.points, x = proj ⟨p.1, 2⟩) := by
  obtain ⟨ε, h0, -, ha⟩ := exists_agreeOutside_out G
  by_cases hK : x.2 ∈ Icc ε (1 - ε)
  · have h1 := hK.1
    have h2 := hK.2
    exact ⟨⟨by linarith, by linarith⟩, fun h => by linarith, fun h => by linarith⟩
  obtain ⟨q, hq, t, ht, rfl⟩ := exists_of_mem_support_strands (mem_support_of_occurs
    G.toColouredGraph (isClosed_Icc.preimage continuous_snd) ha.1 hx hK)
  have ht0 := ht.1
  have ht1 := ht.2
  rcases List.mem_append.1 hq with h | h <;> obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  · have e := upright_apply ((3 / 4, 2), (p.1, (p.2ᘁ : C))) t
    have e' : ((vertical (3 / 4) 2 (p.1, (p.2ᘁ : C))).1 t).2 = 3 / 4 + t * (2 - 3 / 4) :=
      congrArg Prod.snd e
    exact ⟨⟨by linarith, by linarith⟩, fun h => by linarith,
      fun h => ⟨p, hp, e.trans (by rw [← e', h])⟩⟩
  · have e := upright_apply ((1 / 4, -1), p) t
    have e' : ((vertical (1 / 4) (-1) p).1 t).2 = 1 / 4 + t * (-1 - 1 / 4) := congrArg Prod.snd e
    exact ⟨⟨by linarith, by linarith⟩, fun h => ⟨p, hp, e.trans (by rw [← e', h])⟩,
      fun h => by linarith⟩

/-- The loose ends above. -/
theorem exists_top_out (G : OutGraph V W) {p : ℝ × C} (hp : p ∈ V.points) :
    ∃ e, G.colour e = (p.2ᘁ : C) ∧ G.halfEdges (G.target e) = [(e, false)] ∧
      G.edge e 1 = proj ⟨p.1, 2⟩ := by
  obtain ⟨ε, h0, -, ha⟩ := exists_agreeOutside_out G
  have e1 : (vertical (3 / 4) 2 (p.1, (p.2ᘁ : C))).1 1 = proj ⟨p.1, 2⟩ :=
    congrArg proj (AffineMap.lineMap_apply_one _ _)
  obtain ⟨e, hc, hh, he⟩ := exists_end_of_strands G.toColouredGraph ha.2
    (List.mem_append_left _ (List.mem_map_of_mem hp)) false fun h => by
      have h : (2 : ℝ) ≤ 1 - ε := (congrArg Prod.snd e1).symm.trans_le h.2
      linarith
  exact ⟨e, hc, hh, he.trans e1⟩

/-- The loose ends below. -/
theorem exists_bottom_out (G : OutGraph V W) {p : ℝ × C} (hp : p ∈ W.points) :
    ∃ e, G.colour e = p.2 ∧ G.halfEdges (G.target e) = [(e, false)] ∧
      G.edge e 1 = proj ⟨p.1, -1⟩ := by
  obtain ⟨ε, h0, -, ha⟩ := exists_agreeOutside_out G
  have e1 : (vertical (1 / 4) (-1) p).1 1 = proj ⟨p.1, -1⟩ :=
    congrArg proj (AffineMap.lineMap_apply_one _ _)
  obtain ⟨e, hc, hh, he⟩ := exists_end_of_strands G.toColouredGraph ha.2
    (List.mem_append_right _ (List.mem_map_of_mem hp)) false fun h => by
      have h : ε ≤ (-1 : ℝ) := h.1.trans_eq (congrArg Prod.snd e1)
      linarith
  exact ⟨e, hc, hh, he.trans e1⟩

end Links5.StringNet

end
