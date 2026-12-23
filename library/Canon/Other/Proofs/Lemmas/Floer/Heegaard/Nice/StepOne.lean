import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Assembly
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.StepOne.Crossed
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.StepOne.Descent
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.StepOne.OneFace

/-!
# Polygon regions by fingers

The first step to a nice diagram. Fingers cross every circle and then cut every region down to
one face; such a region is a disc, so all regions are polygons. The systems of curves range over
any class which realises each finger.

## Main results

* `Canon.Floer.Heegaard.PointedHeegaardDiagram.exists_hasPolygonRegions_of_fingers`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard.PointedHeegaardDiagram

open CurveSystem

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable (H : PointedHeegaardDiagram) {l : ℕ} (z : Fin l → H.surface)

/-- If a class of systems on the surface of a diagram realises every finger, one system of it has
polygons as regions. At least one circle in each family is needed: a sphere without curves is no
polygon. -/
theorem exists_hasPolygonRegions_of_fingers
    (Good : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints → Prop)
    (hgood : ∀ c, Good c → (∀ i, z i ∈ c.complement) ∧ ∃ H', H.IsCurveChange c H')
    (hmove : ∀ c, Good c → ∀ χ : (c.addBases z).FingerChart H.orientation,
      ∃ d, Good d ∧ χ.IsFingered (d.addBases z))
    (hm : 0 < H.genus + H.numBasepoints - 1)
    {c : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints} (hc : Good c) :
    ∃ d, Good d ∧ (d.addBases z).HasPolygonRegions H.orientation := by
  have : ConnectedSpace H.surface := H.isSurfaceOfGenus.connectedSpace
  have hdata : ∀ c, Good c → Nonempty ((c.addBases z).CurveFrame H.orientation) ∧
      Finite (c.addBases z).Region ∧
      (∀ i, (c.addBases z).base i ∈ (c.addBases z).complement) ∧
      ∀ y ∉ c.alphaUnion, ∃ i, c.base i ∈ connectedComponentIn c.alphaUnionᶜ y := by
    intro c hc
    obtain ⟨hz, H', hα, hβ, hαd, hβd, ht, hw, hwα, -⟩ := hgood c hc
    have slice : ∀ d : Fin (H.genus + H.numBasepoints - 1) → Set H.surface,
        (∀ i, ∃ f : Circle → H.surface,
          Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = d i) →
        ∀ i, IsSliceCircle (d i) := fun d hd i => by
      obtain ⟨f, hf, hr⟩ := hd i
      exact hr ▸ isSliceCircle_range hf
    refine ⟨exists_frame ht hα hβ hαd hβd, finite_region (slice _ hα) (slice _ hβ) ht hαd hβd,
      Fin.addCases (fun i => ?_) (fun i => ?_), fun y hy => (hwα y hy).exists⟩
    · show Fin.append c.base z _ ∈ c.complement
      rw [Fin.append_left]
      exact hw i
    · show Fin.append c.base z _ ∈ c.complement
      rw [Fin.append_right]
      exact hz i
  -- a system with all circles crossed: fingers between the faces of one region
  have hsplit : ∀ n, ∀ c, Good c → ∀ F : (c.addBases z).CurveFrame H.orientation,
      (∀ a i, (F.times a i).Nonempty) → F.faceCount = Nat.card (c.addBases z).Region + n →
      ∃ d, Good d ∧ (d.addBases z).HasPolygonRegions H.orientation := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro c hc F hne hn
    obtain ⟨-, -, hw, hwα⟩ := hdata c hc
    by_cases hface : ∀ t a, dartRegion F.isTransverse t = dartRegion F.isTransverse a →
        F.SameFace t a
    · let F₀ : c.CurveFrame H.orientation :=
        ⟨F.isTransverse, F.band, F.isOrientedBand, F.range_core, F.disjoint⟩
      exact ⟨c, hc, F₀.hasPolygonRegions_of_sameFace H.isSurfaceOfGenus (by omega) hm hwα hne
        hface⟩
    push Not at hface
    obtain ⟨t, a, hR, hta⟩ := hface
    obtain ⟨χ, hχ⟩ := F.exists_fingerChart_faceCount hw hne hR hta
    obtain ⟨d, hd, hfd⟩ := hmove c hc χ
    obtain ⟨⟨F'⟩, hfin, -, -⟩ := hdata d hd
    obtain ⟨F', hne', hlt⟩ := hχ _ F' hfd hfin
    have := F'.card_region_le_faceCount hm hne'
    exact ih (F'.faceCount - Nat.card (d.addBases z).Region) (by omega) d hd F' hne' (by omega)
  -- crossing the circles
  have hcross : ∀ n, ∀ c, Good c → (c.addBases z).uncrossed.ncard = n →
      ∃ d, Good d ∧ (d.addBases z).HasPolygonRegions H.orientation := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro c hc hn
    obtain ⟨⟨F⟩, hfin, hw, -⟩ := hdata c hc
    rcases (c.addBases z).uncrossed.eq_empty_or_nonempty with h | h
    · have hne : ∀ a i, (F.times a i).Nonempty := fun a i => by
        by_contra h'
        exact (Set.eq_empty_iff_forall_notMem.1 h) (a, i) (F.mem_uncrossed_iff.2 h')
      have := F.card_region_le_faceCount hm hne
      exact hsplit _ c hc F hne (Nat.add_sub_of_le this).symm
    · obtain ⟨χ, hχ⟩ := F.exists_fingerChart_crossing hw h
      obtain ⟨d, hd, hfd⟩ := hmove c hc χ
      obtain ⟨⟨F'⟩, -⟩ := hdata d hd
      exact ih _ (hn ▸ hχ _ F' hfd) d hd rfl
  exact hcross _ c hc rfl

end Canon.Floer.Heegaard.PointedHeegaardDiagram

end
