import Canon.Lemmas.RefinedNotions.StringNet.CappedLeg
import Canon.Lemmas.RefinedNotions.StringNet.FillingShift
import Canon.Lemmas.RefinedNotions.StringNet.Proofs.Uncapped

/-!
# Legs continued to the marked points and cut off again

A graph on a surface with one leg at every boundary circle is continued to the centres of the discs
that are glued to the circles, pushed out of these discs along the collars, and made a graph with
legs again. On the collars the new graph lies on the lines of the old legs.

## Main results

* `RefinedNotions.StringNet.IsFilling.exists_of_mem_trim`: the points above the circles.
* `RefinedNotions.StringNet.IsFilling.exists_of_mem_uncapped`: the points on the collars.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open FurtherNotions.StringNetUnion Published5.StringNet
open scoped Manifold

universe s t v u

/-- The points of the cylinder whose images in the disc are straight above the centre. -/
theorem eq_proj_of_polar {x : Cylinder} (h₁ : (polar x).re = 1 / 2) (h₂ : 1 / 2 ≤ (polar x).im) :
    x = proj ⟨1 / 2, x.2⟩ := by
  have h₃ : 1 / 2 < (polar x).im := h₂.lt_of_ne fun h => polar_ne x (Complex.ext h₁ h.symm)
  obtain ⟨y, hy⟩ := exists_radius_eq (r := 2 * ((polar x).im - 1 / 2)) (by linarith)
  have e : x = proj ⟨1 / 2, y⟩ := injective_polar (by
    rw [polar_half, hy, lineMap_rim]
    exact Complex.ext h₁ (by ring))
  exact e.trans (congrArg (fun r : ℝ => proj ⟨1 / 2, r⟩) (congrArg Prod.snd e).symm)

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T]
  [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type} [Fintype A]
  {c : Collars σ A} {τ : SurfaceOrientation T} {ι : S → T} {h : A → ℂ → T}

namespace IsFilling

variable (H : IsFilling c τ ι h) {Y : A → C} {W : A → CircleValue C}
  (hW : ∀ a, (W a).points = [(1 / 2, Y a)])

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [Fintype A] in
include H in
/-- Points above the circles are off the glued discs. -/
theorem notMem_disc {x : S} (hx : ∀ a y, c.map a y = x → 0 < y.2) (a : A) :
    ι x ∉ h a '' unitSquare := by
  rintro ⟨z, hz, e⟩
  obtain rfl | ⟨y, hy, e'⟩ := H.eq_or_exists a hz
  · exact H.apply_ne _ a e.symm
  · exact (hx a y (H.isSurfaceEmbedding.injective (e'.trans e))).not_ge hy

variable {f : ℝ ≃o ℝ} {Γ : GraphWithLegs σ c.interior (c.value W)}
  {G : MarkedGraph τ (range fun a => h a squareCentre) (ray h) fun a => (Y a)ᘁ}
  (e : G.1.toGraphData = mapData (fill ι (c.shift f)) (H.capped hW Γ).1.toGraphData)
  (hG : IsClean h G.1.toGraphData)

include e in
/-- **The points above the circles** come from points of the continued graph. -/
theorem exists_of_mem_trim {x : S} (hx : x ∈ (H.trim (G := G.1) hG).support)
    (h0 : ∀ a y, c.map a y = x → 0 < y.2) :
    ∃ x', ι x' ∈ (H.capped hW Γ).1.support ∧ c.shift f x' = x := by
  rw [H.toGraphData_trim, support_mapData] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  have e₁ := H.apply_back (pull_notMem (H := H) hG hw)
  have hn := H.notMem_disc h0
  simp only [Function.comp_apply, e₁, H.pull_mem_iff] at hn
  have e₂ := H.pull_eq fun a ha => hn a (image_mono openUnitSquare_subset ha)
  simp only [e₂, Function.comp_apply] at e₁ ⊢
  rw [e, support_mapData] at hw
  obtain ⟨w', hw', rfl⟩ := hw
  by_cases h' : w' ∈ range ι
  · obtain ⟨x', rfl⟩ := h'
    refine ⟨x', hw', ?_⟩
    rw [fill_apply H.isSurfaceEmbedding.injective, H.back_apply]
  · rw [fill_of_notMem _ h'] at e₁
    exact (h' ⟨_, e₁⟩).elim

include e in
/-- **The points on the collars** up to the height to which the circles are raised are on the lines
of the legs. -/
theorem exists_of_mem_uncapped {a : A} {y : Cylinder}
    (hy : c.map a y ∈ (H.uncapped hW G hG).support) (h0 : y.2 ≤ squeezeUp (f 0)) :
    y = proj ⟨1 / 2, y.2⟩ := by
  rcases (H.isInward_trim hW hG G.2).meetAtLegs.support_join_subset hy with hy | hy
  · obtain ⟨b, p, hp, s, -, e'⟩ := exists_of_mem_turnPieces hy
    obtain ⟨rfl, rfl⟩ := c.eq_of_map_eq e'
    obtain rfl : p = (1 / 2, Y a) := by simpa [hW] using hp
    rfl
  rw [pushed, support_mapData] at hy
  obtain ⟨x, hx, e'⟩ := hy
  obtain rfl := c.shift_eq_map_iff.1 e'
  suffices key : heightMap squeezeUp.symm y = proj ⟨1 / 2, squeezeUp.symm y.2⟩ from
    Prod.ext (congrArg Prod.fst key :) rfl
  rcases le_or_gt (squeezeUp.symm y.2) 0 with h1 | h1
  · obtain ⟨s, -, e''⟩ := exists_of_mem_support_trim hG h1 hx
    exact e''.trans (congrArg (fun r : ℝ => proj ⟨1 / 2, r⟩) (congrArg Prod.snd e'').symm)
  obtain ⟨x', hx', e''⟩ := H.exists_of_mem_trim hW e hG hx fun b z hz => by
    obtain ⟨rfl, rfl⟩ := c.eq_of_map_eq hz
    exact h1
  obtain rfl := c.shift_eq_map_iff.1 e''
  have h2 : f.symm (squeezeUp.symm y.2) ≤ 0 := by
    rwa [f.symm_apply_le, squeezeUp.symm_apply_le]
  rw [H.collar a _ h2] at hx'
  obtain ⟨s, hs, e₃⟩ := H.exists_of_mem_capped hW Γ (polar_mem h2) hx'
  have := eq_proj_of_polar (congrArg Complex.re e₃) (hs.1.trans_eq (congrArg Complex.im e₃).symm)
  exact Prod.ext (congrArg Prod.fst this :) rfl

end IsFilling

end RefinedNotions.StringNet
