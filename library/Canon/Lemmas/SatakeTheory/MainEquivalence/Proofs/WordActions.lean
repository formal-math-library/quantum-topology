import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.NilpotentCrystals
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.ActionsAtTwoPoints

/-!
# Words of representations

Representations act at several points of the curve on half-twisted crystals, one after the other.
These functors are exact, have left adjoints of the same kind, and may be taken at different points.

## Main results

* `SatakeTheory.MainEquivalence.exists_adjunction_wordActions`
* `SatakeTheory.MainEquivalence.exists_pairwise_wordActions`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits Pretriangulated MonoidalCategory
  CartesianMonoidalCategory ClassicalLanglands HopfAlgebra LanglandsStatement DerivedGeometry
  InfinityCat SSet DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor LanglandsSpectral
  LanglandsTheory SatakeTheory.Tori
open DerivedGeometry.Prestack (QCoh)
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}

/-- The action of two words, one after the other. -/
theorem nonempty_wordActions_comp_iso (v w : List (CurvePoint X × RepresentationSheaf X η)) :
    Nonempty (wordActions η b v ⋙ wordActions η b w ≅ wordActions η b (w ++ v)) := by
  induction w with
  | nil => exact ⟨Functor.rightUnitor _⟩
  | cons p w ih => exact ih.map fun i => (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight i (representationActions η b p.1 p.2)

variable [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {Pd : BorelTorus k Hd (Module.Dual ℤ Λ)}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P Pd η S)
  (hb : IsColourValue hS.1 hG' b)

include hH hb

/-- The actions of words are exact. -/
theorem exists_isTriangulated_wordActions (v : List (CurvePoint X × RepresentationSheaf X η)) :
    ∃ _ : (wordActions η b v).CommShift ℤ, (wordActions η b v).IsTriangulated := by
  induction v with
  | nil => exact ⟨inferInstanceAs ((𝟭 _).CommShift ℤ), inferInstanceAs (𝟭 _).IsTriangulated⟩
  | cons p v ih =>
    obtain ⟨_, _⟩ := ih
    obtain ⟨_, _⟩ : ∃ _ : (representationActions η b p.1 p.2).CommShift ℤ,
        (representationActions η b p.1 p.2).IsTriangulated :=
      StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_halfTwisted L)
        (hD := isStableCategory_halfTwisted L)
        (preservesSmallColimits_actionAtPoint p.1 p.2.1 hH hb)
    exact ⟨inferInstanceAs
      ((wordActions η b v ⋙ representationActions η b p.1 p.2).CommShift ℤ),
      inferInstanceAs (wordActions η b v ⋙ representationActions η b p.1 p.2).IsTriangulated⟩

include hη

/-- **The actions of words have left adjoints** of the same kind. -/
theorem exists_adjunction_wordActions (w : List (CurvePoint X × RepresentationSheaf X η)) :
    ∃ v, Nonempty (wordActions η b v ⊣ wordActions η b w) := by
  induction w with
  | nil => exact ⟨[], ⟨Adjunction.id⟩⟩
  | cons p w ih =>
    obtain ⟨v, ⟨a⟩⟩ := ih
    obtain ⟨O, -, ⟨a'⟩⟩ := exists_representationActions_adjunction hH p.1 hη hS hb p.2
    obtain ⟨i⟩ := nonempty_wordActions_comp_iso (b := b) [(p.1, O)] v
    exact ⟨v ++ [(p.1, O)], ⟨(Adjunction.comp a' a).ofNatIsoLeft i⟩⟩

/-- A representation after a word at different points is such a word. -/
theorem exists_pairwise_cons (x : CurvePoint X) (O : RepresentationSheaf X η)
    {v : List (CurvePoint X × RepresentationSheaf X η)} (hv : v.Pairwise fun p q => p.1 ≠ q.1) :
    ∃ v' : List (CurvePoint X × RepresentationSheaf X η), v'.Pairwise (fun p q => p.1 ≠ q.1) ∧
      (∀ p ∈ v', p.1 = x ∨ ∃ q ∈ v, p.1 = q.1) ∧
        Nonempty (wordActions η b v ⋙ representationActions η b x O ≅ wordActions η b v') := by
  induction v with
  | nil => exact ⟨[(x, O)], List.pairwise_singleton _ _, by simp, ⟨Iso.refl _⟩⟩
  | cons p v ih =>
    obtain ⟨y, O₁⟩ := p
    obtain ⟨hy, hv'⟩ := List.pairwise_cons.1 hv
    obtain rfl | hxy := eq_or_ne x y
    · obtain ⟨O', ⟨i⟩⟩ := exists_representationActions_comp_iso hH x hη hb O₁ O
      exact ⟨(x, O') :: v, List.pairwise_cons.2 ⟨hy, hv'⟩, fun p hp => (List.mem_cons.1 hp).imp
        (congrArg Prod.fst) fun h => ⟨p, List.mem_cons_of_mem _ h, rfl⟩,
        ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (wordActions η b v) i.symm⟩⟩
    · obtain ⟨v', hv', hp, ⟨i⟩⟩ := ih hv'
      obtain ⟨j⟩ := nonempty_representationActions_comm hH hb y x O₁ O
      refine ⟨(y, O₁) :: v', List.pairwise_cons.2 ⟨fun p hp' => ?_, hv'⟩, fun p hp' => ?_,
        ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (wordActions η b v) j ≪≫
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight i (representationActions η b y O₁)⟩⟩
      · obtain h | ⟨q, hq, h⟩ := hp p hp'
        exacts [h ▸ hxy.symm, h ▸ hy q hq]
      · obtain rfl | h := List.mem_cons.1 hp'
        · exact .inr ⟨_, List.mem_cons_self .., rfl⟩
        · exact (hp p h).imp_right fun ⟨q, hq, h⟩ => ⟨q, List.mem_cons_of_mem _ hq, h⟩

/-- A word may be replaced by one at different points. -/
theorem exists_pairwise_wordActions (w : List (CurvePoint X × RepresentationSheaf X η)) :
    ∃ v : List (CurvePoint X × RepresentationSheaf X η), v.Pairwise (fun p q => p.1 ≠ q.1) ∧
      Nonempty (wordActions η b w ≅ wordActions η b v) := by
  induction w with
  | nil => exact ⟨[], List.Pairwise.nil, ⟨Iso.refl _⟩⟩
  | cons p w ih =>
    obtain ⟨v, hv, ⟨i⟩⟩ := ih
    obtain ⟨v', hv', -, ⟨j⟩⟩ := exists_pairwise_cons hH hη hS hb p.1 p.2 hv
    exact ⟨v', hv', ⟨Functor.isoWhiskerRight i (representationActions η b p.1 p.2) ≪≫ j⟩⟩

end SatakeTheory.MainEquivalence

end
