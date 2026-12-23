import Canon.Lemmas.RefinedNotions.StringNet.Cap

/-!
# The legs of a graph continued to the marked points

In the discs that are glued to the boundary circles the continued graph is one strand, which runs
straight up from the centre and has there one more vertex, where its direction turns.

## Main results

* `RefinedNotions.StringNet.IsFilling.exists_of_mem_capped`: the points of the graph in a disc.
* `RefinedNotions.StringNet.IsFilling.vertex_capped`: its vertices in a disc.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet FurtherNotions.StringNetUnion
open scoped Manifold

universe s t v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] {S : Type s} [TopologicalSpace S]
  [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {T : Type t} [TopologicalSpace T]
  [ChartedSpace ℂ T] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type}
  [Fintype A] {c : Collars σ A} {τ : SurfaceOrientation T} {ι : S → T} {h : A → ℂ → T}
  {Y : A → C} {W : A → CircleValue C}

namespace IsFilling

variable (H : IsFilling c τ ι h) (hW : ∀ a, (W a).points = [(1 / 2, Y a)])
  (Γ : GraphWithLegs σ c.interior (c.value W))

/-- **The points of the continued graph in a disc** are on the vertical line. -/
theorem exists_of_mem_capped {a : A} {z : ℂ} (hz : z ∈ unitSquare)
    (hx : h a z ∈ (H.capped hW Γ).1.support) : ∃ s ∈ Icc (1 / 2 : ℝ) 1, z = ⟨1 / 2, s⟩ := by
  rcases (H.meetAtLegs hW Γ).support_join_subset hx with hx | hx
  · rw [support_mapData] at hx
    obtain ⟨x, hx, e⟩ := hx
    rcases H.eq_or_exists a hz with rfl | ⟨y, hy, e'⟩
    · exact (H.apply_ne x a e).elim
    obtain rfl := H.isSurfaceEmbedding.injective (e.trans e'.symm)
    obtain ⟨p, hp, hpy⟩ := (c.height_of_map_mem Γ hx).2 hy
    obtain rfl : p = (1 / 2, Y a) := by simpa [hW] using hp
    have h0 := radius_pos y.2
    have h1 : radius y.2 ≤ 1 := (strictMono_radius.monotone hy).trans_eq
      (by simpa using radius_intCast 0)
    rw [H.collar a y hy, hpy, polar_half, lineMap_rim] at e'
    exact ⟨_, by constructor <;> linarith, ((H.disc a).injOn
      (mem_unitSquare_half (by constructor <;> linarith)) hz e').symm⟩
  · obtain ⟨b, s, hs, e⟩ := exists_of_mem_support_capGraph _ _ hx
    obtain rfl : b = a := by
      by_contra hab
      exact disjoint_left.1 (H.disjoint_disc hab) ⟨_, mem_unitSquare_half (Icc_half_subset hs), e⟩
        ⟨z, hz, rfl⟩
    exact ⟨s, ⟨hs.1, hs.2.trans (by norm_num)⟩,
      ((H.disc b).injOn (mem_unitSquare_half (Icc_half_subset hs)) hz e).symm⟩

/-- **The vertices of the continued graph in a disc** are the centre and one above it. -/
theorem vertex_capped {a : A} {z : ℂ} (hz : z ∈ unitSquare) {q : Fin (H.capped hW Γ).1.numVertices}
    (hq : (H.capped hW Γ).1.vertex q = h a z) : z = squareCentre ∨ z = ⟨1 / 2, 5 / 8⟩ := by
  have hj := H.meetAtLegs hW Γ
  -- the end of the leg is on both parts
  obtain ⟨e₁, -, -, b₁⟩ := c.exists_looseEnd Γ (a := a) (p := (1 / 2, Y a)) (by simp [hW])
  obtain ⟨e₂, -, -, b₂, -⟩ := exists_edge_capGraph H.disc H.disjoint_disc Y a true
  have hend : ι (c.map a (proj ⟨1 / 2, -1⟩)) = h a ⟨1 / 2, 3 / 4⟩ := by
    rw [H.collar a _ (show (-1 : ℝ) ≤ 0 by norm_num), polar_half_neg_one]
  have h₁ : h a ⟨1 / 2, 3 / 4⟩ ∈ (H.imageOf Γ).support := by
    rw [← hend, ← b₁]
    exact .inr (mem_iUnion.2 ⟨e₁, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  have h₂ : h a ⟨1 / 2, 3 / 4⟩ ∈ (H.caps Y).support :=
    .inr (mem_iUnion.2 ⟨e₂, 0, ⟨le_rfl, zero_le_one⟩, by rw [b₂]; norm_num [capHeight]⟩)
  by_cases hx : h a z ∈ (H.caps Y).support
  · have hn : h a z ∉ (H.imageOf Γ).support := fun hn =>
      hj.vertex_join_notMem q (hq ▸ hn) (hq ▸ hx)
    obtain ⟨v', hv', -⟩ := hj.join_agreeOutside_right.1.2 q (hq ▸ hn)
    obtain ⟨⟨b, o⟩, ho⟩ : ∃ x, (Fintype.equivFin (A × Option Bool)).symm v' = x := ⟨_, rfl⟩
    have hv' : (H.caps Y).vertex v' = h a z := hv'.trans hq
    have e : h b ⟨1 / 2, o.elim (5 / 8) fun b => capHeight b 0⟩ = h a z :=
      (congrArg (capDrawing h Y).vertex ho.symm).trans hv'
    obtain rfl : b = a := by
      by_contra hab
      exact disjoint_left.1 (H.disjoint_disc hab)
        ⟨_, mem_unitSquare_half (Icc_half_subset (elim_capHeight_mem o)), e⟩ ⟨z, hz, rfl⟩
    obtain rfl := (H.disc b).injOn
      (mem_unitSquare_half (Icc_half_subset (elim_capHeight_mem o))) hz e
    obtain _ | _ | _ := o
    · exact .inr rfl
    · exact .inl (by simp [capHeight])
    · exact absurd h₁ (by simpa [capHeight] using hn)
  · obtain ⟨v', hv', -⟩ := hj.join_agreeOutside_left.1.2 q (hq ▸ hx)
    have hv' : ι (Γ.vertex v') = h a z := hv'.trans hq
    obtain rfl | ⟨y, hy, e⟩ := H.eq_or_exists a hz
    · exact (H.apply_ne _ a hv').elim
    have hvy := H.isSurfaceEmbedding.injective (hv'.trans e.symm)
    obtain ⟨K, hK, -, ha⟩ := Γ.agree
    obtain ⟨u, hu, -⟩ := ha.1.2 v' fun h' => by
      have := (c.map_mem_interior a y).1 (hvy ▸ hK h')
      linarith
    obtain ⟨i, b, rfl⟩ := exists_strandEnd _ u
    rw [vertex_strandEnd] at hu
    obtain ⟨a', -, hi⟩ := List.mem_flatMap.1 (List.getElem_mem i.2)
    obtain ⟨p, hp, hi⟩ := List.mem_map.1 hi
    rw [← show _ = (c.legs W)[i] from hi] at hu
    obtain ⟨rfl, rfl⟩ := c.eq_of_map_eq (hu.trans hvy)
    obtain rfl : p = (1 / 2, Y a') := by simpa [hW] using hp
    cases b
    · refine absurd h₂ ?_
      rw [← hend]
      convert hx using 2
      rw [← e]
      exact congrArg (fun z => ι (c.map a' (proj z))) (AffineMap.lineMap_apply_one _ _).symm
    · have : (1 / 4 : ℝ) ≤ 0 := hy.trans_eq' (by simp [vertical]; rfl)
      norm_num at this

end IsFilling

end RefinedNotions.StringNet
