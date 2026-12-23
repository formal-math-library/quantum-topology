import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.Representations
import Canon.Lemmas.MainEquivalence.TStructure.RightAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsAtPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.RepresentationBundles

/-!
# Representations and the right adjoint of a Langlands functor

Let a Langlands functor `c` raise degrees by at most `n`, and let `r` be its right adjoint.  Then
`r` lowers degrees by at most `n`, and so do the composites of `r` with the functors of all
representations of the dual group at a point of the curve.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.exists_map_satakeAt_iso`: the Langlands functor.
* `SatakeTheory.MainEquivalence.ge_satakeAt_rightAdjoint`: its right adjoint.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement SatakeTheory.CoarseFunctor SSet Triangulated
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **Langlands functors and representations at a point**: the functor of a representation becomes
the tensor product with a connective sheaf. -/
theorem exists_map_satakeAt_iso [ConnectedSpace (PrimeSpectrum Hd)]
    (hH : HopfAlgebra.IsReductive k H) (hHd : HopfAlgebra.IsReductive k Hd)
    (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P Pd η S)
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc : HasLanglandsLaws η S coeff c) :
    ∃ (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ),
      ∀ {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
        {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
          (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))},
        IsColourValue hS.1 hG b → ∀ (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))
          (O : RepresentationSheaf X η), ∃ w ∈ Tori.connectiveClasses (localSystems X BG),
            ∀ F, Nonempty ((StableHomotopy.map (isStableCategory_halfTwisted L)
                (isStableCategory_qcoh (localSystems X BG)) c).obj ((satakeAt η b x O).obj F) ≅
              (Tori.tensorClass w).obj ((StableHomotopy.map (isStableCategory_halfTwisted L)
                (isStableCategory_qcoh (localSystems X BG)) c).obj F)) := by
  obtain ⟨χ, hχ, h⟩ := exists_map_actionAtPoint_iso hH hHd hη hS hc
  refine ⟨χ, hχ, fun {hG b} hb x O => ?_⟩
  obtain ⟨z, hz⟩ := exists_point_withConstant x
  obtain ⟨V, w, hw, hO⟩ := O.2
  exact ⟨_, Tori.pullbackClass_mem_connectiveClasses _
    (mem_connectiveClasses_of_isRepresentationClass hη hw), h hb (hz _) hO⟩

/-- **The right adjoint of a Langlands functor** lowers degrees by a bounded number, also after the
functors of all representations at a point, if the Langlands functor raises them by this number. -/
theorem ge_satakeAt_rightAdjoint (hH : HopfAlgebra.IsReductive k H)
    (hη : IsClassifyingStack k Hd η) {hS : IsSatakeMap P Pd η S}
    {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
    {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (hb : IsColourValue hS.1 hG b) (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc : SSet.PreservesSmallColimits.{u} c)
    (h : ∀ O : RepresentationSheaf X η, ∃ w ∈ Tori.connectiveClasses (localSystems X BG),
      ∀ F, Nonempty ((StableHomotopy.map (isStableCategory_halfTwisted L)
          (isStableCategory_qcoh (localSystems X BG)) c).obj ((satakeAt η b x O).obj F) ≅
        (Tori.tensorClass w).obj ((StableHomotopy.map (isStableCategory_halfTwisted L)
          (isStableCategory_qcoh (localSystems X BG)) c).obj F)))
    {T : TStructure (StableHomotopy (isStableCategory_qcoh (localSystems X BG)))}
    (hT : ∀ E, T.le 0 E ↔ E.as.as ∈ connectiveSheaves (localSystems X BG))
    {t : TStructure (StableHomotopy (isStableCategory_halfTwisted L))} {n : ℤ}
    (hn : ∀ F, t.le 0 F → T.le n ((StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c).obj F))
    {r : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)}
    (adj : StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c ⊣ r)
    (O : RepresentationSheaf X η) {m : ℤ} {E} (hE : T.ge m E) :
    t.ge (m - n) ((satakeAt η b x O).obj (r.obj E)) := by
  obtain ⟨O', -, ⟨a⟩⟩ := exists_satakeAt_adjunction hH hη (hS := hS) hb x O
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh (localSystems X BG)) hc
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_halfTwisted L) (preservesSmallColimits_actionAtPoint x O'.1 hH hb)
  obtain ⟨w, hw, i⟩ := h O'
  exact t.ge_rightAdjoint T (a.comp adj) (fun m F hF => t.le_obj_obj T hn (fun F hF =>
    (T.le 0).prop_of_iso (i F).some.symm
      ((hT _).2 (Tori.connectiveHo_tensorClass hw ((hT _).1 hF)))) hF) hE

end SatakeTheory.MainEquivalence

end
