import Canon.Lemmas.BordismPresentation.StringNet.Marked.Local
import Canon.Lemmas.RefinedNotions.StringNet.CapGraph
import Canon.Lemmas.RefinedNotions.StringNet.Filling
import Canon.Lemmas.Published5.StringNet.InsertionClass

/-!
# Graphs with one leg at every boundary circle as graphs that leave marked points

A disc is glued to every boundary circle of a surface. A coloured graph on the surface with one leg
at every circle is continued to the centres of the discs. The result leaves these marked points, and
its class depends only on the class of the graph.

## Main definitions

* `RefinedNotions.StringNet.IsFilling.capped`: the continued graph.
* `RefinedNotions.StringNet.IsFilling.forwardMap`: the map of string-net spaces.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet
open scoped Manifold

universe w s t v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] [Linear k C] [PivotalCategoryB C] {S : Type s} [TopologicalSpace S]
  [ChartedSpace ℂ S] {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T]
  [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type} {c : Collars σ A}
  {τ : SurfaceOrientation T} {ι : S → T} {h : A → ℂ → T}

namespace IsFilling

/-- A point of a disc is its centre or lies on the collar. -/
theorem eq_or_exists (H : IsFilling c τ ι h) (a : A) {z : ℂ} (hz : z ∈ unitSquare) :
    z = squareCentre ∨ ∃ x : Cylinder, x.2 ≤ 0 ∧ ι (c.map a x) = h a z := by
  refine or_iff_not_imp_left.2 fun h0 => ?_
  obtain ⟨x, hx, rfl⟩ := exists_polar_eq hz h0
  exact ⟨x, hx, H.collar a x hx⟩

/-- The discs at different circles are disjoint. -/
theorem disjoint_disc (H : IsFilling c τ ι h) :
    Pairwise fun a b => Disjoint (h a '' unitSquare) (h b '' unitSquare) := by
  refine fun a b hab => disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
  rcases H.eq_or_exists a hz with rfl | ⟨x, -, hx⟩ <;>
    rcases H.eq_or_exists b hz' with rfl | ⟨x', -, hx'⟩
  · exact hab (H.injective e.symm)
  · exact H.apply_ne _ a (hx'.trans e)
  · exact H.apply_ne _ b (hx.trans e.symm)
  · exact hab (c.eq_of_map_eq (H.isSurfaceEmbedding.injective (hx.trans (e.symm.trans hx'.symm)))).1

variable [Fintype A] (H : IsFilling c τ ι h) {Y : A → C}

/-- The continued legs below the height `-1`. -/
noncomputable abbrev caps (Y : A → C) : ColouredGraph C τ (univ : Set T) :=
  capGraph H.disc H.disjoint_disc Y

/-- The points of the caps are the marked points and points below the height `-1`. -/
theorem exists_of_mem_caps {x : T} (hx : x ∈ (H.caps Y).support) :
    (∃ a, x = h a squareCentre) ∨ ∃ a, ∃ y ≤ (-1 : ℝ), x = ι (c.map a (proj ⟨1 / 2, y⟩)) := by
  obtain ⟨a, s, hs, rfl⟩ := exists_of_mem_support_capGraph _ _ hx
  rcases hs.1.eq_or_lt with rfl | h0
  · exact .inl ⟨a, rfl⟩
  obtain ⟨y, hy, e⟩ := exists_polar_half (s := s - 1 / 2) ⟨by linarith, by linarith [hs.2]⟩
  refine .inr ⟨a, y, hy, ?_⟩
  rw [H.collar a _ (show y ≤ 0 by linarith), e, add_sub_cancel]

variable [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {W : A → CircleValue C}

/-- The graph on the surface with the discs. -/
noncomputable abbrev imageOf (Γ : GraphWithLegs σ c.interior (c.value W)) :
    ColouredGraph C τ (univ : Set T) :=
  imageGraph H.isSurfaceEmbedding (mapsTo_univ _ _) Γ.toColouredGraph

variable (hW : ∀ a, (W a).points = [(1 / 2, Y a)])

include hW in
/-- The caps begin where the legs of the graph end. -/
theorem meetAtLegs (Γ : GraphWithLegs σ c.interior (c.value W)) :
    MeetAtLegs (H.imageOf Γ) (H.caps Y) := by
  intro x h₁ h₂
  rw [support_mapData] at h₁
  obtain ⟨z, hz, rfl⟩ := h₁
  obtain ⟨a, e⟩ | ⟨a, y, hy, e⟩ := H.exists_of_mem_caps h₂
  · exact (H.apply_ne _ a e).elim
  obtain rfl := H.isSurfaceEmbedding.injective e
  obtain rfl : y = -1 := le_antisymm hy (c.height_of_map_mem Γ hz).1
  obtain ⟨e₁, c₁, a₁, b₁⟩ := c.exists_looseEnd Γ (a := a) (p := (1 / 2, Y a)) (by simp [hW])
  obtain ⟨e₂, p, c₂, b₂, rfl, -, a₂, -⟩ := exists_edge_capGraph H.disc H.disjoint_disc Y a true
  refine ⟨e₁, e₂, congrArg ι b₁, ?_, a₁, a₂, c₁.trans c₂.symm⟩
  rw [b₂, H.collar a _ (show (-1 : ℝ) ≤ 0 by norm_num), polar_half_neg_one]
  norm_num [capHeight]

/-- The graph with its legs continued to the marked points. -/
noncomputable def capped (Γ : GraphWithLegs σ c.interior (c.value W)) :
    MarkedGraph τ (range fun a => h a squareCentre) (ray h) fun a => (Y a)ᘁ :=
  ⟨(H.meetAtLegs hW Γ).join, by
    have := τ.t2Space
    refine (isMarkedGraph_capGraph H.disc H.disjoint_disc Y).of_agreeOutside
      (fun a => ⟨a, (ray_zero h a).symm⟩) (isClosed_support (H.imageOf Γ)) (disjoint_left.2 ?_)
      ⟨(H.meetAtLegs hW Γ).join_agreeOutside_right.2, (H.meetAtLegs hW Γ).join_agreeOutside_right.1⟩
    rintro _ hx ⟨a, rfl⟩
    rw [support_mapData] at hx
    obtain ⟨z, -, e⟩ := hx
    exact H.apply_ne z a e⟩

variable {k} in
/-- **The legs of a null combination continued to the marked points.** -/
theorem sum_smul_capped {n : ℕ} {x : Fin n → k} {G : Fin n → GraphWithLegs σ c.interior (c.value W)}
    {M : List (Leg C)} {g : ℂ → S} {y : Fin n → (𝟙_ C ⟶ legsObj M)}
    (hd : IsEmbeddedDisc σ c.interior g) (hy : ∀ i, HasValue (G i).toGraphData g unitSquare M (y i))
    (ha : ∀ i j, (G i).AgreeOutside (G j).toGraphData (g '' unitSquare))
    (h0 : ∑ i, x i • y i = 0) : ∑ i, Finsupp.single (H.capped hW (G i)) (x i) ∈
      markedNull k τ (range fun a => h a squareCentre) (ray h) fun a => (Y a)ᘁ := by
  have := τ.t2Space
  have hι := H.isSurfaceEmbedding
  have hdis : Disjoint ((ι ∘ g) '' unitSquare) (H.caps Y).support :=
    disjoint_left.2 fun z ⟨w, hw, hz⟩ hz' => by
      subst hz
      obtain ⟨a, e⟩ | ⟨a, y, hy, e⟩ := H.exists_of_mem_caps hz'
      · exact H.apply_ne _ a e
      · have := (c.map_mem_interior a _).1 (hι.injective e ▸ hd.mapsTo hw)
        exact absurd (this.trans_le hy) (by norm_num)
  refine Submodule.subset_span ⟨n, x, _, M, ι ∘ g, y, (hι.disc hd).mono ?_, fun i =>
    (H.meetAtLegs hW (G i)).hasValue_left isPiece_unitSquare hdis (HasValue.mapData_of_injOn
      hι.injective.injOn (subset_univ _) (hy i) (subset_univ _)), fun i j => ?_, h0, rfl⟩
  · rintro _ ⟨z, -, rfl⟩ ⟨a, e⟩
    exact H.apply_ne z a e.symm
  · have := (H.meetAtLegs hW (G i)).join_congr (H.meetAtLegs hW (G j))
      (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc (hι.disc hd))).isClosed
      isClosed_empty (by rw [image_comp]; exact agreeOutside_image (ha i j))
      (agreeOutside_self _ _) (by rwa [union_self]) (empty_disjoint _)
    rwa [union_empty] at this

/-- **The string nets with one leg at every boundary circle** as string nets with marked points. -/
noncomputable def forwardMap : SpaceWithLegs k σ c.interior (c.value W) →ₗ[k]
    MarkedSpace k τ (range fun a => h a squareCentre) (ray h) fun a => (Y a)ᘁ :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain k k (H.capped hW)) (Submodule.span_le.2 (by
    rintro _ ⟨n, x, G, M, g, y, hd, hy, ha, h0, rfl⟩
    simpa [Finsupp.mapDomain_finsetSum] using H.sum_smul_capped hW hd hy ha h0))

/-- The map on the class of a graph. -/
theorem forwardMap_mk (Γ : GraphWithLegs σ c.interior (c.value W)) :
    H.forwardMap k hW (SpaceWithLegs.mk k Γ) = markedMk k (H.capped hW Γ) := by
  refine (Submodule.mapQ_apply _ _ _ _).trans ?_
  simp [markedMk]

end IsFilling

end RefinedNotions.StringNet
