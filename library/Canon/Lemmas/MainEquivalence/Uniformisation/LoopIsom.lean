import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.MainEquivalence.Regular.FramePoints
import Canon.Lemmas.MainEquivalence.Regular.RationalMaps
import Canon.Lemmas.MainEquivalence.Torsors.RationalPlaces
import Canon.Lemmas.MainEquivalence.Uniformisation.ChartFrames

/-!
# Bundles with the same loops

Two bundles on a curve with rational frames are isomorphic, by a map that carries one rational frame
to the other, if at each point of the curve the loops between the rational frames and some frames on
the disc are the same.

## Main results

* `SatakeTheory.MainEquivalence.exists_hom_of_isLoop`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  Opposite TensorProduct
open BeilinsonDrinfeldGrassmannian ClassicalLanglands
open ClassicalLanglands.BunG (TwoChartTorsor)
open LanglandsStatement (hopfGroup)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H]
  {T T' : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}

/-- **Bundles with the same loops are isomorphic.** -/
theorem exists_hom_of_isLoop (s : RationalFrame X ⟨.of k k, T⟩) (s' : RationalFrame X ⟨.of k k, T'⟩)
    (h : ∀ x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X,
      ∃ (t : X.left.presheaf.stalk (ratPointImage x)) (ht : IsUniformizerAt x t)
        (r : DiscFrame ht ⟨.of k k, T⟩) (r' : DiscFrame ht ⟨.of k k, T'⟩) (g : LoopGroup k H k),
        IsLoop s r g ∧ IsLoop s' r' g) :
    ∃ u : (⟨.of k k, T'⟩ : BunPoint X (hopfGroup k H)) ⟶ ⟨.of k k, T⟩,
      u.map = 𝟙 _ ∧ s.hom ≫ u.torsor.hom = s'.hom := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  let B := restriction C ⟨.of k k, T⟩
  let B' := restriction C ⟨.of k k, T'⟩
  obtain ⟨p, rfl⟩ := (bijective_ofPoint B).2 s
  obtain ⟨p', rfl⟩ := (bijective_ofPoint B').2 s'
  obtain ⟨φ, hφ⟩ := p'.exists_hom_of_forall_pairing_mem p (isFunctionField_ofOverlap C)
    (fun y hy b => by
      obtain ⟨x, rfl⟩ := FunctionField.exists_place_eq y
      obtain ⟨t, ht, r, r', g, hr, hr'⟩ := h x
      obtain ⟨β, hβ⟩ := exists_comp_chart₀_eq ht ((coord_mem_ring_iff C x).1.1 hy)
      exact pairing_mem_ring hβ (mono_chart₀ C) B.isRealisation.isBaseChange₀ ofPoint_hom₀
        B'.isRealisation.isBaseChange₀ ofPoint_hom₀ _ hr hr' b) fun y hy b => by
      obtain ⟨x, rfl⟩ := FunctionField.exists_place_eq y
      obtain ⟨t, ht, r, r', g, hr, hr'⟩ := h x
      obtain ⟨β, hβ⟩ := exists_comp_chart₁_eq ht ((coord_mem_ring_iff C x).2.1 hy)
      exact pairing_mem_ring hβ (mono_chart₁ C) B.isRealisation.isBaseChange₁ ofPoint_hom₁
        B'.isRealisation.isBaseChange₁ ofPoint_hom₁ _ hr hr' b
  obtain ⟨m, rfl⟩ := B'.exists_hom_eq B (f := 𝟙 _) φ
  refine ⟨⟨𝟙 _, m⟩, rfl, ?_⟩
  let φ := B'.hom B ⟨𝟙 _, m⟩
  have h₀ : (p.eval.comp B.family.ι₀.toAlgHom).comp φ.map₀ =
      p'.eval.comp B'.family.ι₀.toAlgHom := by
    rw [← hφ, AlgHom.comp_assoc, AlgHom.comp_assoc, φ.comm₀]
  have h₁ : B.family.P₀.specPoint (p.eval.comp B.family.ι₀.toAlgHom) ≫ B.map₀ ≫ m.hom =
      B'.family.P₀.specPoint (p'.eval.comp B'.family.ι₀.toAlgHom) ≫ B'.map₀ := by
    rw [← h₀]
    refine (congrArg (_ ≫ ·) (B'.hom_spec B ⟨𝟙 _, m⟩).1.symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ B'.map₀) (algHomEquivSpec_comp _ _).symm)
  refine (congrArg (· ≫ m.hom) ofPoint_hom₀).trans (Eq.trans ?_
    ((congrArg (fst _ _ ≫ genericToSpec X ≫ ·) h₁).trans (ofPoint_hom₀ (p := p')).symm))
  exact (Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (genericToSpec X ≫ ·) (Category.assoc _ _ _))))

end SatakeTheory.MainEquivalence

end
