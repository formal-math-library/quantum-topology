import Canon.Lemmas.RefinedNotions.StringNet.CappedLeg
import Canon.Lemmas.RefinedNotions.StringNet.Proofs.Uncapped

/-!
# Points and vertices of legs that are turned twice

A graph that leaves marked points is made a graph with one leg at every boundary circle, and the
legs are continued to the marked points again. On the lower parts of the collars the result is a
vertical line with two vertices, where the direction turns.

## Main results

* `RefinedNotions.StringNet.IsFilling.exists_of_mem_capped_uncapped`: the points.
* `RefinedNotions.StringNet.IsFilling.vertex_capped_uncapped`: the vertices.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Links5.StringNet Published5.StringNet
open scoped Manifold

universe s t v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T]
  [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type} [Fintype A]
  {c : Collars σ A} {τ : SurfaceOrientation T} {ι : S → T} {h : A → ℂ → T} {Y : A → C}
  {W : A → CircleValue C}

theorem squeezeUp_symm_le {y : ℝ} (hy : y ≤ 3 / 4) : squeezeUp.symm y ≤ 0 := by
  have h : squeezeUp 0 = 3 / 4 := by
    rw [squeezeUp_apply]
    norm_num
  rwa [squeezeUp.symm_apply_le, h]

namespace IsFilling

variable (H : IsFilling c τ ι h) (hW : ∀ a, (W a).points = [(1 / 2, Y a)])
  (G : MarkedGraph τ (range fun a => h a squareCentre) (ray h) fun a => (Y a)ᘁ)
  (hG : IsClean h G.1.toGraphData)

omit [Preadditive C] [PivotalCategoryB C] in
/-- The trimmed graph has no vertex below the boundary circles but the loose ends. -/
theorem vertex_trim {G : ColouredGraph C τ (univ : Set T)} (hG : IsClean h G.toGraphData) {a : A}
    {x : Cylinder} (hx : x.2 ≤ 0) (h' : c.map a x ∈ range (H.trim hG).vertex) : x.2 = -1 := by
  rw [H.toGraphData_trim] at h'
  obtain ⟨w, e⟩ := h'
  have e' : H.pull (G.vertex w) = h a (polar x) := by
    rw [← H.collar a x hx, ← e]
    exact (H.apply_back (pull_notMem hG (.inl ⟨w, rfl⟩))).symm
  rw [hG.vertex a w ((H.pull_mem_iff a _).1 (e' ▸ mem_image_of_mem _ (polar_mem hx)))] at e'
  have h1 := H.pull_ray a (s := 0) ⟨le_rfl, by norm_num⟩
  rw [add_zero, zero_div, add_zero, ← polar_half_neg_one] at h1
  exact congrArg Prod.snd (injective_polar ((H.disc a).injOn (polar_mem hx)
    (polar_mem (show (-1 : ℝ) ≤ 0 by norm_num)) (e'.symm.trans h1)) :)

/-- **The points of the graph below the height `3 / 4`** are on the vertical lines. -/
theorem exists_of_mem_capped_uncapped {a : A} {x : Cylinder} (hx : x.2 ≤ 3 / 4)
    (h' : ι (c.map a x) ∈ (H.capped hW (H.uncapped hW G hG)).1.support) :
    x = proj ⟨1 / 2, x.2⟩ := by
  rcases (H.meetAtLegs hW (H.uncapped hW G hG)).support_join_subset h' with h' | h'
  · rw [support_mapData] at h'
    obtain ⟨z, hz, e⟩ := h'
    obtain rfl := H.isSurfaceEmbedding.injective e
    rcases (H.isInward_trim hW hG G.2).meetAtLegs.support_join_subset hz with hz | hz
    · obtain ⟨b, p, hp, y, -, e⟩ := exists_of_mem_turnPieces hz
      obtain ⟨rfl, rfl⟩ := c.eq_of_map_eq e
      obtain rfl : p = (1 / 2, Y a) := by simpa [hW] using hp
      rfl
    · rw [pushed, support_mapData] at hz
      obtain ⟨z, hz, e⟩ := hz
      obtain rfl := c.shift_eq_map_iff.1 e
      obtain ⟨y, -, e'⟩ := exists_of_mem_support_trim hG (squeezeUp_symm_le hx) hz
      exact Prod.ext (congrArg Prod.fst e' :) rfl
  · obtain ⟨b, e⟩ | ⟨b, y, -, e⟩ := H.exists_of_mem_caps h'
    · exact (H.apply_ne _ b e).elim
    · obtain ⟨rfl, rfl⟩ := c.eq_of_map_eq (H.isSurfaceEmbedding.injective e)
      rfl

/-- **The vertices of the graph below the height `3 / 4`** are those where the direction turns. -/
theorem vertex_capped_uncapped {a : A} {x : Cylinder} (hx : x.2 ≤ 3 / 4)
    (h' : ι (c.map a x) ∈ range (H.capped hW (H.uncapped hW G hG)).1.vertex) :
    x.2 = -2 ∨ x.2 = 1 / 4 := by
  obtain ⟨q, hq⟩ := h'
  rcases le_or_gt x.2 0 with h0 | h0
  · have e := H.collar a x h0
    rcases H.vertex_capped hW _ (polar_mem h0) (hq.trans e) with e' | e'
    · exact (polar_ne x e').elim
    · have h2 : radius (-2) = 1 / 4 := by
        rw [show (-2 : ℝ) = (-2 : ℤ) by norm_num, radius_intCast]
        norm_num
      refine .inl (congrArg Prod.snd (a₂ := proj ⟨1 / 2, -2⟩) (injective_polar (e'.trans ?_)) :)
      rw [polar_half, h2, lineMap_rim]
      norm_num
  right
  -- above the boundary circle it is a vertex of the graph with legs
  have hU := H.isInward_trim hW hG G.2
  have hx' : c.map a x ∈ range (H.uncapped hW G hG).vertex := by
    obtain ⟨v, hv, -⟩ := (H.meetAtLegs hW (H.uncapped hW G hG)).join_agreeOutside_left.1.2 q
      fun hn => by
        obtain ⟨b, e⟩ | ⟨b, y, hy, e⟩ := H.exists_of_mem_caps (hq ▸ hn)
        · exact H.apply_ne _ b e
        · obtain ⟨rfl, rfl⟩ := c.eq_of_map_eq (H.isSurfaceEmbedding.injective e)
          exact absurd (h0.trans_le hy) (by norm_num)
    exact ⟨v, H.isSurfaceEmbedding.injective (hv.trans hq)⟩
  rcases lt_trichotomy x.2 (1 / 2) with h1 | h1 | h1
  · obtain ⟨v, hv⟩ := (hU.turned_near_lower h1).mem_range hx'
    rcases height_vertex_turnStrands ⟨v, (c.isSurfaceEmbedding a).injective hv⟩ with h2 | h2 | h2
    · linarith
    · exact h2
    · linarith
  · exact (hU.turned_vertex_ne h1 hx').elim
  · obtain ⟨v, hv⟩ := (hU.turned_near_upper fun b y e => by
      obtain ⟨rfl, rfl⟩ := c.eq_of_map_eq e
      exact h1).mem_range hx'
    have h2 := H.vertex_trim hG (squeezeUp_symm_le hx) ⟨v, c.shift_eq_map_iff.1 hv⟩
    have h3 : x.2 = squeezeUp (-1) := squeezeUp.symm_apply_eq.1 h2
    rw [squeezeUp_apply] at h3
    norm_num at h3
    linarith

end IsFilling

end RefinedNotions.StringNet
