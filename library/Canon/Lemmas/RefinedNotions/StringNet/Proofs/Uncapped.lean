import Canon.Lemmas.RefinedNotions.StringNet.Proofs.TurnedLegs
import Canon.Lemmas.RefinedNotions.StringNet.Trim

/-!
# Graphs that leave marked points as graphs with one leg at every boundary circle

A disc is glued to every boundary circle of a surface, and a coloured graph leaves the centres of
the discs and runs straight up in them. Without the discs it has legs that run into the surface.
They are turned, so that the result is a graph with one leg at every boundary circle.

## Main definitions

* `RefinedNotions.StringNet.IsFilling.uncapped`: the graph with the legs.

## Main results

* `RefinedNotions.StringNet.IsFilling.sum_uncapped`: null combinations.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet
open scoped Manifold

universe w s t v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T]
  [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type} [Fintype A]
  {c : Collars σ A} {τ : SurfaceOrientation T} {ι : S → T} {h : A → ℂ → T}

namespace IsFilling

variable (H : IsFilling c τ ι h) {Y : A → C} {W : A → CircleValue C}
  (hW : ∀ a, (W a).points = [(1 / 2, Y a)])

omit [PivotalCategoryB C] in
include hW in
/-- The legs of the trimmed graph run into the surface. -/
theorem isInward_trim {G : ColouredGraph C τ (univ : Set T)} (hG : IsClean h G.toGraphData)
    (hV : IsMarkedGraph (range fun a => h a squareCentre) (ray h) (fun a => (Y a)ᘁ)
      G.toGraphData) : IsInward c W (H.trim hG) where
  leg a p hp := by
    obtain rfl : p = (1 / 2, Y a) := by simpa [hW] using hp
    obtain ⟨e, q, hc, rfl, hv, hh, -⟩ := H.exists_looseEnd_trim hG hV a
    exact ⟨e, hc, hh, ((H.trim hG).edge_zero e).trans hv⟩
  height a y hy := by
    rcases le_total y.2 0 with h0 | h0
    · obtain ⟨s, hs, rfl⟩ := exists_of_mem_support_trim hG h0 hy
      exact ⟨hs.1, fun h => ⟨(1 / 2, Y a), by simp [hW], Prod.ext rfl h⟩⟩
    · exact ⟨by linarith, fun h => by linarith⟩

/-- **The graph on the surface with one leg at every boundary circle.** -/
noncomputable def uncapped
    (G : MarkedGraph τ (range fun a => h a squareCentre) (ray h) fun a => (Y a)ᘁ)
    (hG : IsClean h G.1.toGraphData) : GraphWithLegs σ c.interior (c.value W) :=
  (H.isInward_trim hW hG G.2).turned

/-- **Null combinations off the discs** become null combinations. -/
theorem sum_uncapped (k : Type w) [Field k] [Linear k C] {n : ℕ} {x : Fin n → k}
    {G : Fin n → MarkedGraph τ (range fun a => h a squareCentre) (ray h) fun a => (Y a)ᘁ}
    (hG : ∀ i, IsClean h (G i).1.toGraphData) {M : List (Leg C)} {g : ℂ → T}
    {y : Fin n → (𝟙_ C ⟶ legsObj M)} (hg : IsEmbeddedDisc τ univ g)
    (hd : ∀ a, Disjoint (g '' unitSquare) (h a '' unitSquare))
    (hy : ∀ i, HasValue (G i).1.toGraphData g unitSquare M (y i))
    (ha : ∀ i j, (G i).1.AgreeOutside (G j).1.toGraphData (g '' unitSquare))
    (h0 : ∑ i, x i • y i = 0) : ∑ i, x i • SpaceWithLegs.mk k (H.uncapped hW (G i) (hG i)) = 0 := by
  have hn : ∀ z ∈ unitSquare, ∀ a, g z ∉ h a '' unitSquare := fun z hz a =>
    disjoint_left.1 (hd a) ⟨z, hz, rfl⟩
  have hg' := H.isEmbeddedDisc_trim hg hd
  refine sum_turned k (fun i => H.isInward_trim hW (hG i) (G i).2)
    ⟨hg'.isPLMap, hg'.injOn, fun z hz => ?_, hg'.positive⟩
    (fun i => H.hasValue_trim (hG i) (hy i) ?_) (fun i j => ?_) h0
  · rcases c.exists_or_forall ((H.back ∘ H.pull ∘ g) z) with ⟨a, x, e⟩ | h'
    · rw [← e]
      exact (c.map_mem_interior a x).2 (pos_of_back_eq (hn z hz) e.symm)
    · exact fun h => by
        obtain ⟨a, x, -, e⟩ := mem_iUnion.1 h
        exact h' a ⟨x, e⟩
  · rintro z hz ⟨a, e⟩
    exact hn z hz a ((H.pull_mem_iff a _).1 ⟨_, openUnitSquare_subset squareCentre_mem, e⟩)
  · have := H.agreeOutside_trim (hG i) (hG j) (ha i j)
    rwa [← image_comp] at this

end IsFilling

end RefinedNotions.StringNet
