import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.KeptUnit

/-!
# Global sections from values of characters

Let the modules of a family over the operators of Hecke actions be the sheaves on local systems with
tuples of points, with values of characters as in the spectral family.  A map to the spectral family
that keeps the values of colours turns a module into a sheaf on local systems.  The coefficient that
is global sections on sheaves is then global sections of this sheaf.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.Tori.HasCharacterValues.isRightAdjointOn`: the coefficient is global sections.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory InfinityCat
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory
  DerivedGeometry.Prestack LanglandsTheory.ModuleLabels LanglandsTheory.BunPicard
  InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {Λ : Type u} [AddCommGroup Λ]
  {ψ : Multiplicative Λ →* (SheafClasses BG)ˣ}
  {A : SSet.{u + 1}} {Q : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {D : ∀ n, (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
    fibre Q (nerveEquiv.symm (HeckeActionOperad.moduleObject n))}
  {colA : plainPart Q ⟶ representationFamily X BG}
  {YA : ColourEmbedding (plainProj Q) (representationFamily.proj X BG) colA}
  {colB : plainPart (spectralFamily.proj X BG) ⟶ representationFamily X BG}
  {YB : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
    colB}

/-- **The coefficient is global sections of the functor of a map of families**: `i` are modules
without labels, `d` turns sheaves on local systems into them, and `c` is the functor. -/
theorem HasCharacterValues.isRightAdjointOn (hV : HasCharacterValues ψ D YA)
    (hη : IsClassifyingStack k Hd η) (hHd : HopfAlgebra.IsReductive k Hd)
    (hψ : HasWeights BG fun l : Λ => (ψ (.ofAdd l)).val)
    (hW : IsPerfectArtinStack (localSystems X BG)) (x : point k ⟶ tuplesDeRham X (Labels.{u} 0))
    (hQ : IsCoCartesianFibration Q) (hD : ∀ n, IsEquivalence (D n))
    (hDc : ∀ {m n} (f : HeckeActionOperad.moduleObject m ⟶ HeckeActionOperad.moduleObject n),
      Carries Q f (D m) (underlyingPullback
        (tupleChange X BG fun i : ULift.{u} (Fin m) => ULift.up (f.label i.down)) ≫ D n))
    (hVB : HasRestrictionValues (fromTupleSheaves X BG) YB)
    {N : SSet.{u + 1}}
    {i : N ⟶ fibre (plainProj Q) (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    {d : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ N} (hd : IsEquivalence d)
    {i' : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶
      fibre (plainProj Q) (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hi' : i' ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
      (underlyingPullback (forgetTuple X BG (ULift.{u} (Fin 0))) ≫ D 0) ≫ (fibre _ _).ι)
    (hdi : AreNaturallyEquivalent (d ≫ i) i') {coeff : N ⟶ QCoh (point k)}
    [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
    {Γ : underlyingQCat (qcohMonoidal hq (localSystems X BG)) ⟶
      underlyingQCat (qcohMonoidal hq (point k))}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (point k))
      (D := qcohMonoidal hq (localSystems X BG))
      (isSymMonFunctor_pullback hq (toPoint (localSystems X BG)))) Γ)
    (hcoeff : AreNaturallyEquivalent (d ≫ coeff) Γ.hom)
    {Φ : plainPart Q ⟶ plainPart (spectralFamily.proj X BG)}
    (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj Q)
    (hΦY : AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ YB.map) YA.map)
    {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶
      fibre (plainProj (spectralFamily.proj X BG))
        (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
      (underlyingPullback (forgetTuple X BG (ULift.{u} (Fin 0))) ≫ fromTupleSheaves X BG 0) ≫
        (fibre _ _).ι)
    {c : N ⟶ QCoh (localSystems X BG)}
    (hc : AreNaturallyEquivalent (i ≫ InfinityCat.fibreMap Φ hΦ _) (c ≫ j)) :
    IsRightAdjointOn (underlyingPullback (toPoint (localSystems X BG))) c coeff := by
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have : InnerFibration (plainProj Q) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hQ).1
  have : InnerFibration (plainProj (spectralFamily.proj X BG)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hB).1
  have := (isCoCartesianFibration_representationFamily X BG).1
  obtain ⟨E, hE, hE'⟩ := exists_newColours_of_spreadSheaves X BG (Fin.elim0 : Fin 0 → Fin 1)
  obtain ⟨M, G, hM, hG, h₀, h₁, h₂, h₃⟩ := hV.exists_newValues hQ hD hDc hVB hi' hj hE'
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (spreadPrestack X BG (Labels 0)))
  choose O hO using fun l : Labels.{u} 0 → Λ => exists_sheafClass_eq
    (characterClass X ψ (Labels 0) (.ofAdd l) : SheafClasses (spreadPrestack X BG (Labels.{u} 0)))
  have : Quasicategory ((spreadSheaves X BG).obj (ULift.up ⟨Labels 0⟩)) := quasicategory_qcoh _
  obtain ⟨P, hP, -⟩ := exists_characterParts hq X ψ
    (isPresentable_spreadSheaves X hη hHd (ULift.up ⟨Labels 0⟩))
    (fun _ => isZero_of_characters X ψ hη hψ) hT hO
  obtain ⟨a⟩ := hP 0
  obtain ⟨F', ⟨a'⟩, -⟩ := exists_adjoints_of_isEquivalence (C := underlyingQCat
    (qcohMonoidal hq (spreadPrestack X BG (Labels.{u} 0)))) (D := ⟨_, hE.2.1⟩)
    (Φ := ObjectProperty.homMk E) hE
  obtain ⟨a'⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨a'⟩
  obtain ⟨b⟩ := a.nonempty_comp a'
  have := hG.2.1
  have h₁' : (characterClass X ψ (Labels.{u} 0) (.ofAdd 0)).val = 1 := by
    rw [ofAdd_zero, map_one, Units.val_one]
  exact ColourEmbedding.isRightAdjointOn_of_restriction hq YB (newLabels 0) YA hW x adj hT
    ((hO 0).trans h₁') hE b hM h₀ h₁ hd hG ((hdi.comp_right _).trans h₂) (h₃ hq hT 0 (hO 0))
    hcoeff hΦ hΦY hc

end SatakeTheory.Tori
