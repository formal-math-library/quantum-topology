import Canon.Lemmas.RefinedNotions.StringNet.Column
import Canon.Lemmas.RefinedNotions.StringNet.DoubleTurn
import Canon.Lemmas.RefinedNotions.StringNet.Proofs.CappedPoints
import Canon.Lemmas.RefinedNotions.StringNet.Proofs.TurnVertex

/-!
# Legs that are turned twice

A graph that leaves marked points is made a graph with one leg at every boundary circle, and the
legs are continued to the marked points again. Below the circles the result is a vertical line on
which the direction turns twice, so it has the value of a strand there.

## Main results

* `RefinedNotions.StringNet.IsFilling.hasValue_capped_uncapped`: the value.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet
open scoped Manifold

universe s t v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T]
  [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type} [Fintype A]
  {c : Collars σ A} {τ : SurfaceOrientation T} {ι : S → T} {h : A → ℂ → T} {Y : A → C}
  {W : A → CircleValue C}

/-- The vertex of the caps where the direction turns. -/
theorem exists_turn_capGraph (hd : ∀ a, IsEmbeddedDisc τ univ (h a))
    (hdis : Pairwise fun a b => Disjoint (h a '' unitSquare) (h b '' unitSquare)) (Y : A → C)
    (a : A) : ∃ p e d, (capGraph hd hdis Y).vertex p = h a ⟨1 / 2, 5 / 8⟩ ∧
      (capGraph hd hdis Y).halfEdges p = [(e, false), (d, false)] ∧
        (capGraph hd hdis Y).colour e = Y a ∧ (capGraph hd hdis Y).colour d = (Y a)ᘁ ∧
          (capGraph hd hdis Y).edge e = (fun t => h a ⟨1 / 2, capHeight true t⟩) ∧
            HEq ((capGraph hd hdis Y).vertexColour p) (turnOn ((Y a)ᘁ, true)) := by
  obtain ⟨p, h₁, h₂, h₃⟩ := numbered_vertex (capDrawing h Y) (a, none)
  have k (b : Bool) := numbered_edge (capDrawing h Y) (a, b)
  exact ⟨p, _, _, h₁, h₂, (k true).1, (k false).1, (k true).2, h₃⟩

namespace IsFilling

variable (H : IsFilling c τ ι h) (hW : ∀ a, (W a).points = [(1 / 2, Y a)])
  (G : MarkedGraph τ (range fun a => h a squareCentre) (ray h) fun a => (Y a)ᘁ)
  (hG : IsClean h G.1.toGraphData)

/-- **Legs that are turned twice** have the value of a strand. -/
theorem hasValue_capped_uncapped (a : A) :
    HasValue (H.capped hW (H.uncapped hW G hG)).1.toGraphData (column c ι a) unitSquare
      [⟨⟨1 / 2, 1⟩, ((Y a)ᘁ, true)⟩, ⟨⟨1 / 2, 0⟩, ((Y a)ᘁ, false)⟩]
        (turnOn ((Y a)ᘁ, true)) := by
  have := τ.t2Space
  have hj := H.meetAtLegs hW (H.uncapped hW G hG)
  obtain ⟨e₀, _, -, rfl, hv₀, -⟩ := H.exists_looseEnd_trim hG G.2 a
  obtain ⟨q₀, d₁, hq₀, hh₁, hvc₁, hce₁, hcd₁, -, hd₁⟩ := (H.isInward_trim hW hG G.2).exists_turn
    (a := a) (p := (1 / 2, Y a)) (by simp [hW]) (((H.trim hG).edge_zero e₀).trans hv₀)
  set e₁ := joinEdge (H.isInward_trim hW hG G.2).meetAtLegs false e₀
  replace hq₀ : (H.uncapped hW G hG).vertex q₀ = c.map a (proj ⟨1 / 2, 1 / 4⟩) := hq₀
  replace hd₁ : (H.uncapped hW G hG).edge d₁ =
    fun t => c.map a (proj ⟨1 / 2, 1 / 4 + t * (-5 / 4)⟩) := hd₁
  obtain ⟨p₀, e₂, d₂, hp₀, hh₂, -, hcd₂, he₂, hvc₂⟩ :=
    exists_turn_capGraph H.disc H.disjoint_disc Y a
  have hι := H.isSurfaceEmbedding.injective
  -- the line in the disc that is glued to the circle
  have hhalf : ∀ y ≤ (0 : ℝ), ι (c.map a (proj ⟨1 / 2, y⟩)) = h a ⟨1 / 2, 1 / 2 + radius y / 2⟩ :=
    fun y hy => by rw [H.collar a _ hy, polar_half, lineMap_rim]
  have h1 : ι (c.map a (proj ⟨1 / 2, -1⟩)) = h a ⟨1 / 2, 3 / 4⟩ := by
    rw [H.collar a _ (show (-1 : ℝ) ≤ 0 by norm_num), polar_half_neg_one]
  have h0 : radius (-2) = 1 / 4 := by
    have := radius_intCast (-2)
    norm_num at this
    exact this
  have h2 : ι (c.map a (proj ⟨1 / 2, -2⟩)) = h a ⟨1 / 2, 5 / 8⟩ := by
    rw [hhalf _ (by norm_num), h0]
    norm_num
  obtain ⟨q, hq, hqh, hqc⟩ := exists_vertex_join hj true (v := q₀) fun hx => by
    replace hx : ι ((H.uncapped hW G hG).vertex q₀) ∈ (H.caps Y).support := hx
    rw [hq₀] at hx
    obtain ⟨b, e⟩ | ⟨b, y, hy, e⟩ := H.exists_of_mem_caps hx
    · exact H.apply_ne _ b e
    · obtain rfl : (1 / 4 : ℝ) = y := congrArg Prod.snd (c.eq_of_map_eq (hι e)).2
      norm_num at hy
  obtain ⟨p, hp, hph, hpc⟩ := exists_vertex_join hj false (v := p₀) fun hx => by
    replace hx : (capGraph H.disc H.disjoint_disc Y).vertex p₀ ∈
      (H.imageOf (H.uncapped hW G hG)).support := hx
    rw [hp₀, ← h2, support_mapData] at hx
    obtain ⟨z, hz, e⟩ := hx
    obtain rfl := hι e
    have := (c.height_of_map_mem _ hz).1
    norm_num [proj] at this
  have hend : ι ((H.uncapped hW G hG).edge d₁ 1) =
      (capGraph H.disc H.disjoint_disc Y).edge e₂ 0 := by
    refine (congrArg ι (congrFun hd₁ 1)).trans ?_
    rw [he₂]
    norm_num [capHeight, h1]
  have he : joinEdge hj true d₁ = joinEdge hj false e₂ := joinEdge_eq hj hend
  have hz : IsZigzag hj.join.toGraphData (column c ι a) (1 / 2) (4 / 15) (13 / 15) p q
      (joinEdge hj true d₁) := by
    have hsq : ∀ y ∈ Icc (-3 : ℝ) (3 / 4), (⟨1 / 2, (y + 3) * 4 / 15⟩ : ℂ) ∈ unitSquare :=
      fun y hy => mem_unitSquare_half (by constructor <;> linarith [hy.1, hy.2])
    have hmem : ∀ y ∈ Icc (-3 : ℝ) (3 / 4), ι (c.map a (proj ⟨1 / 2, y⟩)) ∈
        column c ι a '' unitSquare := fun y hy => ⟨_, hsq y hy, column_half⟩
    have hp' : hj.join.vertex p = ι (c.map a (proj ⟨1 / 2, -2⟩)) := hp.trans (hp₀.trans h2.symm)
    have hq' : hj.join.vertex q = ι (c.map a (proj ⟨1 / 2, 1 / 4⟩)) := hq.trans (congrArg ι hq₀)
    refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, fun w hw => ?_, fun t ht => ?_, ?_⟩
    · rw [hp', ← column_half (c := c) (ι := ι)]
      norm_num
    · rw [hq', ← column_half (c := c) (ι := ι)]
      norm_num
    · obtain ⟨s, hs, y, hy, e⟩ := exists_of_mem_column hw
      have h3 := H.exists_of_mem_capped_uncapped hW G hG (a := a) (x := proj ⟨s, y⟩) hy.2
        (e ▸ .inl ⟨w, rfl⟩)
      refine (H.vertex_capped_uncapped hW G hG (a := a) (x := proj ⟨s, y⟩) hy.2 (e ▸ ⟨w, rfl⟩)).imp
        (fun h4 => hj.join.vertex_injective ?_) fun h4 => hj.join.vertex_injective ?_
      · rw [hp', e, h3, h4]
      · rw [hq', e, h3, h4]
    · rw [edge_joinEdge hj hend, joinPath]
      split_ifs with h3
      · change ι ((H.uncapped hW G hG).edge d₁ (2 * t)) ∈ _
        rw [hd₁]
        exact hmem _ (by constructor <;> linarith [ht.1])
      · obtain ⟨y, hy⟩ := exists_radius_eq (r := 1 / 2 - (2 * t - 1) / 4) (by linarith [ht.2])
        have h4 : radius (-1) = 1 / 2 := by simpa using radius_intCast (-1)
        have h5 : y ≤ -1 := strictMono_radius.le_iff_le.1 (by linarith)
        have h6 : -2 ≤ y := strictMono_radius.le_iff_le.1 (by linarith [ht.2])
        convert hmem y ⟨by linarith, by linarith⟩ using 1
        rw [he₂, hhalf y (by linarith), hy]
        simp only [capHeight, cond_true]
        congr 2
        ring
    · rintro x ⟨hx, hx'⟩
      obtain ⟨s, hs, y, hy, rfl⟩ := exists_of_mem_column hx'
      rw [H.exists_of_mem_capped_uncapped hW G hG (a := a) (x := proj ⟨s, y⟩) hy.2 hx]
      exact ⟨_, ⟨hsq y hy, rfl⟩, column_half⟩
  refine hz.hasValue_up (H.isEmbeddedDisc_column a) (by norm_num) (X := Y a)
    (d := joinEdge hj false d₂) (d' := joinEdge hj true e₁)
    ((colour_joinEdge hj true d₁).trans hcd₁) ((colour_joinEdge hj false d₂).trans hcd₂)
    ((colour_joinEdge hj true e₁).trans hce₁) (hph.trans ?_) (hpc.trans hvc₂) (hqh.trans ?_)
    (hqc.trans hvc₁)
  · rw [he]
    exact congrArg (List.map _) hh₂
  · exact congrArg (List.map _) hh₁

end IsFilling

end RefinedNotions.StringNet
