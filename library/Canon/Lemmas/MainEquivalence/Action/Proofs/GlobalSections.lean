import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeStable
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.SectionsAdjoint
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Canon.Lemmas.LanglandsStatement.LanglandsLaws

/-!
# The vacuum coefficient as global sections

The coefficient of a Langlands functor is the functor followed by global sections on the stack of
local systems.  So what the functor kills has no coefficient in any degree.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.exists_areNaturallyEquivalent_sections`
* `SatakeTheory.MainEquivalence.isZero_coeff_of_isZero_langlands`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} {Hd : Type u} [CommRing Hd]
  [HopfAlgebra k Hd] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}

/-- **The coefficient of a Langlands functor** is the functor, followed by global sections, which
are right adjoint to pullback from the point. -/
theorem exists_areNaturallyEquivalent_sections [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    {L : StackLine (bunStack X (hopfGroup k H))}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hLS : (localSystems X BG).IsPerfectArtinStack) (hc : HasLanglandsLaws η S coeff c) :
    ∃ Γ : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ QCoh (point k),
      SSet.PreservesSmallColimits.{u} Γ ∧
        Nonempty (StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
          (underlyingPullback (toPoint (localSystems X BG))) ⊣
            StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _) Γ) ∧
        AreNaturallyEquivalent coeff (c ≫ Γ) := by
  obtain ⟨χ, hχ, Φ, e, ⟨hΦ, -, -, -, -, -, hce⟩, hs⟩ := hc
  have := quasicategory_dgAlgebra k
  obtain ⟨⟨Γ, ⟨adj⟩⟩, h⟩ := exists_globalSections (isCoCartesianFamily_moduleFamilyProj k) hLS
  exact ⟨Γ.hom, (h Γ adj).1, ⟨adj.homotopyCategoryAdjunction⟩, (isRightAdjointOn_iff adj c coeff).1
    (CoarseFunctor.isRightAdjointOn_of_sections hLS hΦ.proj hce hs)⟩

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [ConnectedSpace (PrimeSpectrum Hd)]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}

/-- **What a Langlands functor kills has no vacuum coefficient**, in any degree. -/
theorem isZero_coeff_of_isZero_langlands (hGd : HopfAlgebra.IsReductive k Hd)
    (hη : IsClassifyingStack k Hd η) (hc : SSet.PreservesSmallColimits.{u} c)
    (hc' : HasLanglandsLaws η S coeff c) {N : StableHomotopy (isStableCategory_halfTwisted L)}
    (hN : IsZero ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _)
      c).obj N)) (n : ℤ) :
    IsZero ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _)
      coeff).obj (N⟦n⟧)) := by
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨Γ, hΓ, -, h⟩ := exists_areNaturallyEquivalent_sections
    (LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hGd hη) hc'
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh _) h
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (localSystems X BG)) hc
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_qcoh (localSystems X BG)) (hD := isStableCategory_qcoh (point k)) hΓ
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh (localSystems X BG))] at i
  let F := StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c
  have h₀ : IsZero (F.obj (N⟦n⟧)) :=
    ((shiftFunctor _ n).map_isZero hN).of_iso ((F.commShiftIso n).app N)
  exact (Functor.map_isZero (StableHomotopy.map _ (isStableCategory_qcoh (point k)) Γ) h₀).of_iso
    (i.app _)

end SatakeTheory.MainEquivalence

end
