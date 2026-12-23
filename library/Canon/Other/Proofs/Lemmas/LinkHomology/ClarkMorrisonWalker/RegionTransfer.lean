import Canon.Other.Proofs.Lemmas.LinkHomology.OrbitTransfer
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Surface

/-!
# Regions carried into larger or relabelled boundaries

An injective renaming of atoms that matches sides of marks and their intervals carries regions to
regions of the same genus.
-/

namespace Canon.ClarkMorrisonWalker

open BarNatan Sum Relation

variable {S T S' T' : DisorientedSmoothing} {Z Z' : Type} [Fintype Z] [DecidableEq Z] [Fintype Z']
  [DecidableEq Z'] {o : S.Mark ⊕ T.Mark → Z} {o' : S'.Mark ⊕ T'.Mark → Z'}
  {φ : SurfaceAtom S T Z → SurfaceAtom S' T' Z'} {k : BoundarySide S T → BoundarySide S' T'}

omit [DecidableEq Z] in
/-- Two atoms lie on one boundary curve iff intervals join them. -/
theorem boundaryCurve_eq_iff {a b : SurfaceAtom S T Z} :
    boundaryCurve o a = boundaryCurve o b ↔
      EqvGen (IntervalStep o) a b := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : b ∈ boundaryCurve o b := by simp [boundaryCurve, EqvGen.refl]
    rw [← h] at this
    simpa [boundaryCurve] using this
  · ext c
    simp only [boundaryCurve, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hc => .trans _ _ _ (.symm _ _ h) hc, fun hc => .trans _ _ _ h hc⟩

omit [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z'] in
/-- Boundary curves correspond under such a renaming. -/
theorem eqvGen_intervalStep_iff (hφ : Function.Injective φ)
    (hside : ∀ x, φ (sideAtom o x) = sideAtom o' (k x))
    (hint : ∀ x, boundaryInterval S' T' (k x) = k (boundaryInterval S T x))
    (hrange : ∀ y a, φ a = sideAtom o' y → ∃ x, k x = y) {a b : SurfaceAtom S T Z} :
    EqvGen (IntervalStep o') (φ a) (φ b) ↔ EqvGen (IntervalStep o) a b := by
  constructor
  · suffices H : ∀ u v, EqvGen (IntervalStep o') u v →
        (∀ a, φ a = u → ∃ b, φ b = v ∧ EqvGen (IntervalStep o) a b) ∧
        (∀ b, φ b = v → ∃ a, φ a = u ∧ EqvGen (IntervalStep o) a b) by
      intro h
      obtain ⟨c, hc, hac⟩ := (H _ _ h).1 a rfl
      exact hφ hc ▸ hac
    intro u v h
    induction h with
    | rel u v h =>
      obtain ⟨y, rfl, rfl⟩ := h
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · obtain ⟨x, rfl⟩ := hrange y c hc
        obtain rfl : c = sideAtom o x := hφ (hc.trans (hside x).symm)
        exact ⟨_, by rw [hside, hint], .rel _ _ ⟨x, rfl, rfl⟩⟩
      · obtain ⟨x, hx⟩ := hrange _ c hc
        have hy : y = k (boundaryInterval S T x) := by
          rw [← hint, hx, boundaryInterval_boundaryInterval]
        obtain rfl : c = sideAtom o x := hφ (hc.trans (by rw [hside, hx]))
        exact ⟨_, by rw [hside, hy], .rel _ _ ⟨_, rfl, by rw [boundaryInterval_boundaryInterval]⟩⟩
    | refl u => exact ⟨fun c hc => ⟨c, hc, .refl c⟩, fun c hc => ⟨c, hc, .refl c⟩⟩
    | symm u v _ ih =>
      exact ⟨fun c hc => (ih.2 c hc).imp fun d hd => ⟨hd.1, hd.2.symm⟩,
        fun c hc => (ih.1 c hc).imp fun d hd => ⟨hd.1, hd.2.symm⟩⟩
    | trans u v w _ _ ih ih' =>
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · obtain ⟨d, hd, h₁⟩ := ih.1 c hc
        obtain ⟨e, he, h₂⟩ := ih'.1 d hd
        exact ⟨e, he, h₁.trans _ _ _ h₂⟩
      · obtain ⟨d, hd, h₁⟩ := ih'.2 c hc
        obtain ⟨e, he, h₂⟩ := ih.2 d hd
        exact ⟨e, he, h₂.trans _ _ _ h₁⟩
  · intro h
    induction h with
    | rel a b h =>
      obtain ⟨x, rfl, rfl⟩ := h
      exact .rel _ _ ⟨k x, (hside x).symm, by rw [hint, hside]⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- A renaming that matches sides and intervals carries regions to regions. -/
theorem IsRegion.map {p : ComponentData (SurfaceAtom S T Z)} (hp : IsRegion o p)
    (hφ : Function.Injective φ) (hk : Function.Injective k)
    (hside : ∀ x, φ (sideAtom o x) = sideAtom o' (k x))
    (hint : ∀ x, boundaryInterval S' T' (k x) = k (boundaryInterval S T x))
    (hrange : ∀ y a, φ a = sideAtom o' y → ∃ x, k x = y) : IsRegion o' (p.map φ) := by
  classical
  have hs : regionSides o' (p.map φ) = (regionSides o p).image k := by
    ext y
    simp only [regionSides, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      ComponentData.map_boundary]
    refine ⟨fun ⟨a, ha, hay⟩ => ?_, fun ⟨x, hx, hxy⟩ => ⟨_, hx, hxy ▸ hside x⟩⟩
    obtain ⟨x, rfl⟩ := hrange y a hay
    exact ⟨x, (hφ (hay.trans (hside x).symm)) ▸ ha, rfl⟩
  obtain ⟨hclosed, g, hg⟩ := hp
  refine ⟨?_, g, ?_⟩
  · rw [hs]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_image.2 ⟨_, hclosed x hx, (hint x).symm⟩
  · have hc : ((p.map φ).boundary.image (boundaryCurve o')).card =
        (p.boundary.image (boundaryCurve o)).card := by
      rw [ComponentData.map_boundary, Finset.image_image]
      refine (card_image_eq_card_image fun a b => ?_)
      simp only [Function.comp_apply, boundaryCurve_eq_iff, eqvGen_intervalStep_iff hφ
          hside hint hrange]
    rw [hs, Finset.card_image_of_injective _ hk, hc]
    exact hg

end Canon.ClarkMorrisonWalker
