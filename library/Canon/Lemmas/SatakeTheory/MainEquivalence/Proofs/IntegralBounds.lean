import Canon.Lemmas.CategoryTheory.Triangulated.UpperBounds
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.DualColours
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.ActionsOnIntegrals

/-!
# Bounds of maps from integrals of colours

The maps from the integral of the value of a colour to a half-twisted crystal are maps to the
integral of a dual colour.  So bounds of the maps to the actions of representations at a point are
kept by these integrals.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main result

* `SatakeTheory.MainEquivalence.exists_noMaps_of_isColourIntegral`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory ClassicalLanglands SSet
  LanglandsStatement LanglandsSpectral LanglandsTheory DerivedGeometry SatakeTheory.CoarseFunctor
  InfinityCat Triangulated
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh sheafClass)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P Pd η S)
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (hb : IsColourValue hS.1 hG' b) (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))

include hG hη hb

/-- **Bounds of maps from integrals of colours.**  Let a class `B` of half-twisted crystals be
closed under integrals of colours at one point.  If the maps from `A` to the actions of some
representations at `x` on each member of `B` are bounded above, then so are those from the integrals
of colours on `A`. -/
theorem exists_noMaps_of_isColourIntegral {J : Set (RepresentationSheaf X η)}
    {B : ObjectProperty (HoHalfTwisted L)}
    (hB : ∀ O, sheafClass O ∈ crystalClasses X BG (Labels.{u} 0) →
      ∀ F T, B F → IsColourIntegral b O F T → B T) {A : HoHalfTwisted L}
    (hA : ∀ F, B F → ∃ n : ℤ, ∀ V ∈ J, ∀ i > n, NoMaps A ((representationActions η b x V).obj F) i)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O ∈ crystalClasses X BG (Labels.{u} 0)) {T : HoHalfTwisted L}
    (hT : IsColourIntegral b O A T) {F : HoHalfTwisted L} (hF : B F) :
    ∃ n : ℤ, ∀ V ∈ J, ∀ i > n, NoMaps T ((representationActions η b x V).obj F) i := by
  have hL := (leftFibrations_chains (X := X) hG).1
  have hA' := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  obtain ⟨I, τ, hI, hτ⟩ := exists_colourIntegral hG hb
  let Ψ (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌) :=
    (StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwisted L) I).obj (hoObj O)
  have hΨ (O F) : IsColourIntegral b O F ((Ψ O).obj F) := ⟨_, hτ (hoObj O) F⟩
  let Q := mapsBoundedAbove (representationActions η b x) J B
  obtain ⟨e⟩ := (hΨ O A).nonempty_iso hT
  refine Q.prop_of_iso e (hb.prop_integral_of_dual hG hτ hS.2.1 (fun e _ hO N =>
    isAction_of_sheafClass_eq_one hG' hL hG hS hA' e N hO) hI Q (fun O₁ O₂ R hO₂ adj hR F hF => ?_)
      hO) F hF
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map₂_obj (hA := isStableCategory_qcoh _)
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_halfTwisted L) hI (hoObj O₁)
  obtain ⟨n, hn⟩ := hA ((Ψ O₂).obj F) (hB O₂ hO₂ F _ hF (hΨ O₂ F))
  refine ⟨n, fun V hV i hi => .obj_of_adjunction adj ?_⟩
  obtain ⟨r⟩ := hR ((representationActions η b x V).obj F)
  obtain ⟨e⟩ := ((hΨ O₂ F).action hG hη hS hb x V).nonempty_iso (hΨ O₂ _)
  exact (hn V hV i hi).of_iso (e ≪≫ r.symm)

end SatakeTheory.MainEquivalence

end
