import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.ActionLaws
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.RepresentationSummands
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.RepresentationBound
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.ExteriorClasses

/-!
# Summands of Hecke functors at a point

Each representation of the dual group is a direct summand of the product of a given one, which is
not zero, with a third one.  So its Hecke functor at a point of the curve is a direct summand of the
composite of the other two.

## Main results

* `SatakeTheory.MainEquivalence.exists_retract_hoActionAtPoint`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory ClassicalLanglands DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsTheory LanglandsSpectral LanglandsStatement
  SatakeTheory.CoarseFunctor SatakeTheory.Tori SSet
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  (hHd : HopfAlgebra.IsReductive k Hd)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : IsSatakeMap P Pd η S} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (hb : IsColourValue hS.1 hG b) (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))

include hH hHd hη hb

/-- **The Hecke functor of a representation is a summand** of the composite of that of a given one,
which is not zero, with a third one. -/
theorem exists_retract_hoActionAtPoint {O₀ : RepresentationSheaf X η}
    (h₀ : ∃ (V : FDComod.{u, u} k Hd) (c : SheafClasses BG), Nontrivial V ∧
      IsRepresentationClass η (degreeZero V) c ∧
        sheafClass O₀.1 = pullbackClass (entryValue X BG ⟨0⟩) c)
    (O : RepresentationSheaf X η) :
    ∃ O' : RepresentationSheaf X η, ∀ F, Nonempty (Retract ((hoActionAtPoint b x O.1).obj F)
      ((hoActionAtPoint b x O₀.1).obj ((hoActionAtPoint b x O'.1).obj F))) := by
  obtain ⟨V₀, c₀, _, hc₀, hO₀⟩ := h₀
  obtain ⟨V, c, hc, hO⟩ := O.2
  obtain ⟨V', ⟨r⟩⟩ := exists_retract_tensor hη hHd.isSemisimple_comod V₀ V
  obtain ⟨χ, hχ, hmul⟩ := exists_representationClass hη
  let r₀ := pullbackClass (entryValue X BG (⟨0⟩ : Labels.{u} 0))
  obtain ⟨O', hO'⟩ := exists_sheafClass_eq (r₀ (χ V'))
  obtain ⟨O'', hO''⟩ := exists_sheafClass_eq (r₀ (χ (V₀ ⊗ V')))
  refine ⟨⟨O', V', χ V', hχ V', hO'⟩, fun F => ?_⟩
  obtain ⟨i⟩ := nonempty_actionAtPoint_comp_iso (O := O') (O' := O₀.1) (O'' := O'') hH
    (hS := hS) hb x (by rw [hO'', hO', hO₀, hmul, map_mul, mul_comm, hc₀.unique hη (hχ V₀)])
  obtain ⟨e⟩ := nonempty_retract_pullback hη r _ hc (hχ _) hO hO''
  obtain ⟨e'⟩ := nonempty_retract_actionAtPoint b x e F
  exact ⟨e'.trans (Retract.ofIso (i.app F))⟩

end SatakeTheory.MainEquivalence
