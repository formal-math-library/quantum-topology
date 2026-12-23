import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Restrict
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Recell
import Canon.Lemmas.Supplements.StringNet.OpenPart
import Canon.Lemmas.RefinedNotions.StringNet.Cap

/-!
# Graphs that leave marked points, pulled off these points

A disc is glued to every boundary circle of a surface, and a coloured graph leaves the centres of
the discs and runs straight up in them. An automorphism of the surface with the discs pulls the
centres up. So the graph becomes a graph on the surface with the boundary circles, with a loose end
below every circle.

## Main definitions

* `RefinedNotions.StringNet.IsClean`: the graph runs straight up in the discs.
* `RefinedNotions.StringNet.IsFilling.pull`: the automorphism.
* `RefinedNotions.StringNet.IsFilling.trim`: the graph on the surface with the boundary circles.

## Main results

* `RefinedNotions.StringNet.IsFilling.exists_looseEnd_trim`: the loose ends.
* `RefinedNotions.StringNet.IsFilling.agreeOutside_trim`: graphs that agree outside a set.
* `RefinedNotions.StringNet.IsFilling.hasValue_trim`: the values in a disc.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set Function
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Supplements.StringNet Published5.StringNet
open scoped Manifold

universe s t v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S] [ChartedSpace ℂ S] {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T]
  [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type} {c : Collars σ A}
  {τ : SurfaceOrientation T} {ι : S → T} {h : A → ℂ → T}

/-- In the discs the graph is only the straight path from the centre. -/
structure IsClean (h : A → ℂ → T) (G : GraphData C T) : Prop where
  /-- The graph runs straight up. -/
  straight : ∀ a, ∀ z ∈ unitSquare, h a z ∈ G.support → z.re = 1 / 2 ∧ 1 / 2 ≤ z.im
  /-- There is no vertex but the centre. -/
  vertex : ∀ a w, G.vertex w ∈ h a '' unitSquare → G.vertex w = h a squareCentre

namespace IsFilling

variable (H : IsFilling c τ ι h)

include H in
theorem nonempty (x : T) : Nonempty S := by
  by_cases hx : x ∈ range ι
  · exact ⟨hx.choose⟩
  · rw [H.range_eq, mem_compl_iff, not_not] at hx
    exact ⟨c.map hx.choose (proj 0)⟩

/-- The point of the surface with the boundary circles that becomes a given point of the surface
with the discs. -/
noncomputable def back (x : T) : S :=
  haveI := H.nonempty x
  invFun ι x

theorem back_apply (x : S) : H.back (ι x) = x :=
  haveI : Nonempty S := ⟨x⟩
  leftInverse_invFun H.isSurfaceEmbedding.injective x

theorem apply_back {x : T} (hx : x ∉ range fun a => h a squareCentre) : ι (H.back x) = x := by
  obtain ⟨y, rfl⟩ : x ∈ range ι := H.range_eq ▸ hx
  rw [H.back_apply]

variable [Fintype A]

include H in
/-- An automorphism of the surface with the discs that pulls their centres up. -/
theorem exists_pull : ∃ Φ : T ≃ₜ T, IsSurfaceAut τ Φ ∧
    (∀ a, ∀ s ∈ Icc (0 : ℝ) (1 / 2), Φ (h a ⟨1 / 2, 1 / 2 + s⟩) = h a ⟨1 / 2, 3 / 4 + s / 2⟩) ∧
      (∀ a x, Φ x ∈ h a '' unitSquare ↔ x ∈ h a '' unitSquare) ∧
        ∀ x, (∀ a, x ∉ h a '' openUnitSquare) → Φ x = x := by
  have := τ.t2Space
  obtain ⟨g, hg, hg', hr⟩ := exists_apexMove squareCentre_mem
    (show (⟨1 / 2, 3 / 4⟩ : ℂ) ∈ openUnitSquare by constructor <;> constructor <;> norm_num)
  obtain ⟨Φ, hΦ, h1, h2⟩ :=
    exists_multiDiscMove H.disc H.disjoint_disc (fun _ => hg) fun _ => hg'
  have hm : ∀ a, ∀ x ∈ h a '' unitSquare, Φ x ∈ h a '' unitSquare := by
    rintro a _ ⟨z, hz, rfl⟩
    exact ⟨g z, (hg.mapsTo g.injective).2 hz, (h1 a z hz).symm⟩
  refine ⟨Φ, hΦ, fun a s hs => ?_, fun a x => ⟨?_, hm a x⟩, h2⟩
  · rw [h1 a _ (mem_unitSquare_half ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
    have e (y : ℝ) : (1 - 2 * s) • (⟨1 / 2, y⟩ : ℂ) + (2 * s) • (⟨1 / 2, 1⟩ : ℂ) =
        ⟨1 / 2, y + 2 * s * (1 - y)⟩ := by
      apply Complex.ext <;> simp <;> ring
    have e' := hr (2 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨1 / 2, 1⟩
      ⟨mem_unitSquare_half ⟨zero_le_one, le_rfl⟩, fun h => h.2.2.ne rfl⟩
    rw [squareCentre, e, e] at e'
    rw [show 1 / 2 + s = 1 / 2 + 2 * s * (1 - 1 / 2) by ring, e',
      show 3 / 4 + 2 * s * (1 - 3 / 4) = 3 / 4 + s / 2 by ring]
  · rintro ⟨z, hz, e⟩
    have hz' := (hg'.mapsTo g.symm.injective).2 hz
    have e' := h1 a _ hz'
    rw [g.apply_symm_apply, e] at e'
    exact ⟨_, hz', Φ.injective e'⟩

/-- The automorphism that pulls the marked points up. -/
noncomputable def pull : T ≃ₜ T :=
  H.exists_pull.choose

theorem isSurfaceAut_pull : IsSurfaceAut τ H.pull :=
  H.exists_pull.choose_spec.1

theorem pull_ray (a : A) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    H.pull (h a ⟨1 / 2, 1 / 2 + s⟩) = h a ⟨1 / 2, 3 / 4 + s / 2⟩ :=
  H.exists_pull.choose_spec.2.1 a s hs

theorem pull_mem_iff (a : A) (x : T) : H.pull x ∈ h a '' unitSquare ↔ x ∈ h a '' unitSquare :=
  H.exists_pull.choose_spec.2.2.1 a x

/-- Off the discs nothing moves. -/
theorem pull_eq {x : T} (hx : ∀ a, x ∉ h a '' openUnitSquare) : H.pull x = x :=
  H.exists_pull.choose_spec.2.2.2 x hx

variable {H} {G : ColouredGraph C τ (univ : Set T)}

/-- The pulled graph in a disc runs straight up from half way to the rim. -/
theorem exists_of_pull_eq (hG : IsClean h G.toGraphData) {x : T} (hx : x ∈ G.support) {a : A}
    {z : ℂ} (hz : z ∈ unitSquare) (e : H.pull x = h a z) : z.re = 1 / 2 ∧ 3 / 4 ≤ z.im := by
  obtain ⟨w, hw, rfl⟩ := (H.pull_mem_iff a x).1 (e ▸ mem_image_of_mem _ hz)
  obtain ⟨h1, h2⟩ := hG.straight a w hw hx
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc (0 : ℝ) (1 / 2), (⟨1 / 2, 1 / 2 + s⟩ : ℂ) = w :=
    ⟨w.im - 1 / 2, ⟨by linarith, by linarith [hw.2.2]⟩, Complex.ext h1.symm (by simp)⟩
  rw [H.pull_ray a hs] at e
  rw [← (H.disc a).injOn (mem_unitSquare_half ⟨by linarith [hs.1], by linarith [hs.2]⟩) hz e]
  exact ⟨rfl, by linarith [hs.1]⟩

/-- The pulled graph misses the marked points. -/
theorem pull_notMem (hG : IsClean h G.toGraphData) {x : T} (hx : x ∈ G.support) :
    H.pull x ∉ range fun a => h a squareCentre := by
  rintro ⟨a, e⟩
  have := (exists_of_pull_eq hG hx (openUnitSquare_subset squareCentre_mem) e.symm).2
  norm_num at this

/-- A point off the glued discs lies above the boundary circles. -/
theorem pos_of_back_eq {x : T} (hx : ∀ a, x ∉ h a '' unitSquare) {a : A} {y : Cylinder}
    (e : H.back (H.pull x) = c.map a y) : 0 < y.2 := by
  by_contra hy
  have hx' : x ∉ range fun a => h a squareCentre := fun ⟨b, hb⟩ =>
    hx b ⟨_, openUnitSquare_subset squareCentre_mem, hb⟩
  rw [H.pull_eq fun a ha => hx a (image_mono openUnitSquare_subset ha)] at e
  refine hx a ⟨polar y, polar_mem (not_lt.1 hy), ?_⟩
  rw [← H.collar a y (not_lt.1 hy), ← e, H.apply_back hx']

variable (H) [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

/-- The pulled graph is one on the surface with the boundary circles. -/
theorem exists_trim (hG : IsClean h G.toGraphData) : ∃ G' : ColouredGraph C σ (univ : Set S),
    G'.toGraphData = mapData (H.back ∘ H.pull) G.toGraphData := by
  have := τ.t2Space
  obtain hS | hS := isEmpty_or_nonempty S
  · have : IsEmpty T := ⟨fun x => not_isEmpty_iff.2 (H.nonempty x) hS⟩
    have hb : IsSurfaceEmbedding τ σ (H.back ∘ H.pull) := by
      refine ⟨?_, fun x => isEmptyElim x, fun _ _ _ _ x => isEmptyElim x⟩
      exact continuous_iff_continuousAt.2 fun x => isEmptyElim x
    exact ⟨imageGraph hb (mapsTo_univ _ _) G, rfl⟩
  obtain ⟨G', hG'⟩ := exists_graph_compl (mapGraph H.isSurfaceAut_pull (mapsTo_univ _ univ) G)
    (finite_range fun a => h a squareCentre) (disjoint_left.2 fun x hx => by
      rw [support_mapData] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact pull_notMem hG hy)
  exact ⟨preimageGraph H.isSurfaceEmbedding (image_univ.trans H.range_eq) G',
    congrArg (mapData (invFun ι)) hG'⟩

/-- **The graph with the marked points pulled up**, as a graph on the surface with the boundary
circles. -/
noncomputable def trim (hG : IsClean h G.toGraphData) : ColouredGraph C σ (univ : Set S) :=
  (H.exists_trim hG).choose

theorem toGraphData_trim (hG : IsClean h G.toGraphData) :
    (H.trim hG).toGraphData = mapData (H.back ∘ H.pull) G.toGraphData :=
  (H.exists_trim hG).choose_spec

/-- On the surface with the discs the trimmed graph is the pulled one. -/
theorem agreeOutside_image_trim (hG : IsClean h G.toGraphData) :
    (mapData H.pull G.toGraphData).AgreeOutside (mapData ι (H.trim hG).toGraphData) ∅ := by
  rw [H.toGraphData_trim]
  refine agreeOutside_mapData_of_fix (mapGraph H.isSurfaceAut_pull (mapsTo_univ _ univ) G)
    (φ := ι ∘ H.back) (fun x hx => ?_) ∅
  rw [support_mapData] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact H.apply_back (pull_notMem hG hy)

variable {H} in
/-- In the collars below the boundary circles the trimmed graph runs straight up from the
height `-1`. -/
theorem exists_of_mem_support_trim (hG : IsClean h G.toGraphData) {a : A} {x : Cylinder}
    (hx : x.2 ≤ 0) (h' : c.map a x ∈ (H.trim hG).support) :
    ∃ y ∈ Icc (-1 : ℝ) 0, x = proj ⟨1 / 2, y⟩ := by
  rw [H.toGraphData_trim, support_mapData] at h'
  obtain ⟨w, hw, e⟩ := h'
  have e' : H.pull w = h a (polar x) := by
    rw [← H.collar a x hx, ← e, comp_apply, H.apply_back (pull_notMem hG hw)]
  obtain ⟨h1, h2⟩ := exists_of_pull_eq hG hw (polar_mem hx) e'
  obtain ⟨y, hy⟩ := exists_radius_eq (r := 2 * ((polar x).im - 1 / 2)) (by linarith)
  obtain rfl : x = proj ⟨1 / 2, y⟩ := injective_polar (by
    rw [polar_half, hy, lineMap_rim]
    exact Complex.ext h1 (by ring))
  have h3 : radius (-1) = 1 / 2 := by simpa using radius_intCast (-1)
  exact ⟨y, ⟨strictMono_radius.le_iff_le.1 (by linarith), hx⟩, rfl⟩

/-- **The loose ends of the trimmed graph** lie at the height `-1`. -/
theorem exists_looseEnd_trim [Preadditive C] (hG : IsClean h G.toGraphData) {V : A → C}
    (hV : IsMarkedGraph (range fun a => h a squareCentre) (ray h) V G.toGraphData) (a : A) :
    ∃ e p, (H.trim hG).colour e = V a ∧ (H.trim hG).source e = p ∧
      (H.trim hG).vertex p = c.map a (proj ⟨1 / 2, -1⟩) ∧
        (H.trim hG).halfEdges p = [(e, true)] ∧ (H.trim hG).vertexColour p = 0 := by
  obtain ⟨p, e, hp, hh, h0, hc, -⟩ := hV.leg a
  have hs : G.source e = p := by
    have := (G.mem_halfEdges p (e, true)).1 (by simp [hh])
    simpa using this
  have hx : H.back (H.pull (G.vertex p)) = c.map a (proj ⟨1 / 2, -1⟩) := by
    have e' := H.pull_ray a (s := 0) ⟨le_rfl, by norm_num⟩
    rw [add_zero, zero_div, add_zero, ← polar_half_neg_one,
      ← H.collar a (proj ⟨1 / 2, -1⟩) (show (-1 : ℝ) ≤ 0 by norm_num)] at e'
    rw [hp, ray_zero, squareCentre, e', H.back_apply]
  rw [H.toGraphData_trim]
  exact ⟨e, p, hc, hs, hx, hh, h0⟩

/-- Graphs that agree outside a set are trimmed to such graphs. -/
theorem agreeOutside_trim {G' : ColouredGraph C τ (univ : Set T)} (hG : IsClean h G.toGraphData)
    (hG' : IsClean h G'.toGraphData) {K : Set T} (ha : G.AgreeOutside G'.toGraphData K) :
    (H.trim hG).AgreeOutside (H.trim hG').toGraphData ((H.back ∘ H.pull) '' K) := by
  rw [H.toGraphData_trim, H.toGraphData_trim]
  exact agreeOutside_image ha

/-- Values in a part of the surface that becomes one off the marked points are kept. -/
theorem hasValue_trim [PivotalCategoryB C] (hG : IsClean h G.toGraphData) {g : ℂ → T} {Q : Set ℂ}
    {L : List (Leg C)} {y : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData g Q L y)
    (hQ : ∀ z ∈ Q, H.pull (g z) ∉ range fun a => h a squareCentre) :
    HasValue (H.trim hG).toGraphData (H.back ∘ H.pull ∘ g) Q L y := by
  rw [H.toGraphData_trim]
  refine HasValue.mapData_of_injOn (K := H.pull ⁻¹' (range fun a => h a squareCentre)ᶜ)
    (fun x hx y hy e => H.pull.injective ?_) (fun x hx => pull_notMem hG hx) hv
      (image_subset_iff.2 hQ)
  rw [← H.apply_back hx, ← H.apply_back hy]
  exact congrArg ι e

/-- A disc off the glued discs is one on the surface with the boundary circles. -/
theorem isEmbeddedDisc_trim {g : ℂ → T} (hg : IsEmbeddedDisc τ univ g)
    (hd : ∀ a, Disjoint (g '' unitSquare) (h a '' unitSquare)) :
    IsEmbeddedDisc σ univ (H.back ∘ H.pull ∘ g) := by
  have hn : ∀ z ∈ unitSquare, ∀ a, g z ∉ h a '' unitSquare := fun z hz a =>
    disjoint_left.1 (hd a) ⟨z, hz, rfl⟩
  have hc : ∀ z ∈ unitSquare, g z ∈ (range fun a => h a squareCentre)ᶜ := fun z hz ⟨b, hb⟩ =>
    hn z hz b ⟨_, openUnitSquare_subset squareCentre_mem, hb⟩
  refine isEmbeddedDisc_of_comp H.isSurfaceEmbedding (isEmbeddedDisc_congr (h := g)
    ⟨hg.isPLMap, hg.injOn, ?_, hg.positive⟩ fun z hz => ?_)
  · rw [image_univ, H.range_eq]
    exact hc
  · rw [comp_apply, comp_apply, comp_apply,
      H.pull_eq fun a ha => hn z hz a (image_mono openUnitSquare_subset ha), H.apply_back (hc z hz)]

end IsFilling

end RefinedNotions.StringNet
