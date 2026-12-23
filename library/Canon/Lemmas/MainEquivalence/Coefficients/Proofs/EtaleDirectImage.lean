import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.AffineSpaceDirectImage
import Canon.Lemmas.MainEquivalence.Koszul.OperatorFunctor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.OperatorExtension

/-!
# Direct images along étale maps and to a point

Operators extend along étale maps of smooth affine schemes, and the direct image of modules over the
operators is the restriction of scalars. A smooth affine scheme with `m` coordinates is étale over
affine space. So its direct image to a point is, naturally, the Koszul complex of the coordinate
derivations, in degrees moved by `m`.

## Main results

* `DerivedGeometry.nonempty_directImage_iso_of_etale`: étale maps.
* `SatakeTheory.CoarseFunctor.Joint.nonempty_pointImage_iso`: the map to a point.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.SmoothCrystals MulOpposite
open SatakeTheory.CoarseFunctor.Joint
open SatakeTheory.CoarseFunctor.Spencer (extendOperator extendOperator_algebraMap extendOperator_eq)

namespace DerivedGeometry

section Operators

variable (k S B : Type u) [CommRing k] [CommRing S] [CommRing B] [Algebra k S] [Algebra k B]
  [Algebra S B] [IsScalarTower k S B] [Algebra.FormallyEtale S B]

/-- The extension of operators along an étale map, linear over the constants. -/
def extendOperatorHom : differentialOperators k S →ₐ[k] differentialOperators k B where
  __ := extendOperator k S B
  commutes' c := extendOperator_eq fun s =>
    ((IsScalarTower.toAlgHom k S B).toLinearMap.map_smul c s).symm

variable {k S B}

/-- The transfer module of an étale map is free on the structure map. -/
theorem bijective_smul_transferUnit_of_formallyEtale :
    Function.Bijective fun P : differentialOperators k B => P • transferUnit k S B := by
  have h := restrictOperator_bijOn_operators (k := k) (R := S) (S := B) (N := B)
  refine ⟨fun P Q hPQ => Subtype.ext (h.injOn ((mem_operators k B B).2 P.2)
    ((mem_operators k B B).2 Q.2) (congrArg Subtype.val hPQ)), fun T => ?_⟩
  obtain ⟨P, hP, hPT⟩ := h.surjOn ((mem_operators k S B).2 T.2)
  exact ⟨⟨P, (mem_operators k B B).1 hP⟩, Subtype.ext hPT⟩

end Operators

/-- **The direct image along an étale map** is the restriction of scalars. -/
theorem nonempty_directImage_iso_of_etale {k : Type u} [Field k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {S B : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S] [CommRing B] [Algebra k B]
    [Algebra S B] [IsScalarTower k S B] [Algebra.Etale S B] {f : S →ₐ[k] B}
    (hf : ∀ s, algebraMap S B s = f s) :
    Nonempty (directImage f ≅ (restrictAlong (extendOperatorHom k S B)).mapDerivedCategory) :=
  nonempty_directImage_iso_restrictAlong hf
    (fun P => Subtype.ext (LinearMap.ext fun s => extendOperator_algebraMap P s))
    bijective_smul_transferUnit_of_formallyEtale

end DerivedGeometry

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A] {m : ℕ}

/-- The direct image to a point, as a complex over the operators of the point. -/
theorem exists_pointImage_iso (c : CoordinateSystem k A (Fin m)) :
    ∃ T : CochainComplex (ModuleCat.{u} (differentialOperators k A)) ℤ ⥤
        CochainComplex (ModuleCat.{u} (differentialOperators k k)) ℤ,
      Nonempty (DerivedCategory.Q ⋙ directImage (Algebra.ofId k A) ⋙ shiftFunctor _ (m : ℤ) ≅
        T ⋙ DerivedCategory.Q) ∧
      Nonempty (T ⋙ (ModuleCat.overConstants k _).mapHomologicalComplex _ ≅
        ModuleCat.operatorConeFunctor k c.differentialFrame.op_commute) := by
  let S := MvPolynomial (ULift.{u} (Fin m)) k
  let c' := c.reindex Equiv.ulift.{u}.symm
  let φ : S →ₐ[k] A := MvPolynomial.aeval c'.coord
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k S A := .of_algebraMap_eq fun r => (φ.commutes r).symm
  have hX (i) : algebraMap S A (MvPolynomial.X i) = c'.coord i := MvPolynomial.aeval_X _ _
  have := CoordinateSystem.formallyEtale_mvPolynomial c' hX
  have : Algebra.FinitePresentation S A :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation k _ _
  have : Algebra.Etale S A := { }
  let b : Module.Basis (Fin m →₀ ℕ) k S := (MvPolynomial.basisMonomials _ k).reindex
    (Finsupp.domCongr Equiv.ulift).toEquiv
  have hb₀ := isMonomialBasis_mvPolynomial (ULift.{u} (Fin m)) k
  have hb : IsMonomialBasis b :=
    { zero_eq_one := by simp [b]
      add_eq_mul := fun i j => by
        simp only [b, Module.Basis.reindex_apply]
        rw [← hb₀.add_eq_mul]
        exact congrArg _ (map_add (Finsupp.domCongr (M := ℕ) Equiv.ulift).symm i j) }
  let D (i : Fin m) : Derivation k S S := MvPolynomial.pderiv (ULift.up i)
  have hDX (i : Fin m) (j) : D i (MvPolynomial.X j) = if i = j.down then 1 else 0 := by
    refine (MvPolynomial.pderiv_X _ _).trans ?_
    by_cases h : i = j.down
    · simp [h]
    · simp [h, ULift.ext_iff, eq_comm]
  have hD (i j) : D i (b (.single j 1)) = if i = j then 1 else 0 := by
    rw [← hDX i (ULift.up j)]
    simp [b, MvPolynomial.X]
  have : Algebra.Smooth k S := hb.smooth
  obtain ⟨i₁⟩ := hb.nonempty_directImage_iso_koszul m hD (f := Algebra.ofId k S) fun _ => rfl
  obtain ⟨i₂⟩ := nonempty_directImage_iso_of_etale (f := φ) fun _ => rfl
  obtain ⟨i₃⟩ : Nonempty (directImage (Algebra.ofId k A) ≅
      directImage φ ⋙ directImage (Algebra.ofId k S)) := by
    rw [show Algebra.ofId k A = φ.comp (Algebra.ofId k S) from
      AlgHom.ext fun a => (φ.commutes a).symm]
    exact ⟨directImageComp _ _⟩
  let ρ := extendOperatorHom k S A
  let G := (restrictAlong ρ).mapHomologicalComplex (ComplexShape.up ℤ)
  refine ⟨G ⋙ hb.deRham k hD, ⟨Functor.isoWhiskerLeft DerivedCategory.Q (Functor.isoWhiskerRight
      (i₃ ≪≫ Functor.isoWhiskerRight i₂ (directImage (Algebra.ofId k S))) (shiftFunctor _ (m : ℤ)))
    ≪≫ Functor.isoWhiskerRight (Functor.mapDerivedCategoryFactors _)
      (directImage (Algebra.ofId k S) ⋙ shiftFunctor _ (m : ℤ)) ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft G i₁ ≪≫ (Functor.associator _ _ _).symm⟩, ?_⟩
  obtain ⟨i₄⟩ : Nonempty (hb.deRham k hD ⋙ (ModuleCat.overConstants k _).mapHomologicalComplex _ ≅
      ModuleCat.operatorConeFunctor k fun i j => hb.derivative_commute hD i j) :=
    nonempty_scalarKoszul_comp_restrictScalars_iso
      (RingHom.ext fun a => ((hb.operatorMap k).commutes a).symm) _ _ _
  obtain ⟨i₅⟩ : Nonempty (G ⋙ ModuleCat.operatorConeFunctor k
      (fun i j => hb.derivative_commute hD i j) ≅
        ModuleCat.operatorConeFunctor k c.differentialFrame.op_commute) :=
    nonempty_restrictScalars_comp_scalarKoszul_iso (RingHom.ext fun a => (ρ.commutes a).symm)
      _ _ _ _ fun i => extendOperator_eq fun s => Derivation.congr_fun (MvPolynomial.derivation_ext
        (D₁ := (c.deriv i).compAlgebraMap S) (D₂ := (Algebra.linearMap S A).compDer (D i)) fun j =>
          (congrArg (c.deriv i) (hX j)).trans ((c.deriv_coord i j.down).trans (by
            refine Eq.trans ?_ (congrArg (algebraMap S A) (hDX i j)).symm
            split_ifs <;> simp))) s
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft G i₄ ≪≫ i₅⟩

/-- **The direct image to a point** is the Koszul complex of the coordinate derivations. -/
theorem nonempty_pointImage_iso (c : CoordinateSystem k A (Fin m)) {i j : ℤ} (hij : i + m = j) :
    Nonempty (DerivedCategory.Q ⋙ directImage (Algebra.ofId k A) ⋙
      DerivedCategory.homologyFunctor _ j ⋙ forget₂ _ AddCommGrpCat ≅
        ModuleCat.operatorConeFunctor k c.differentialFrame.op_commute ⋙
          HomologicalComplex.homologyFunctor _ _ i ⋙ forget₂ _ AddCommGrpCat) := by
  obtain ⟨S, ⟨i₁⟩, ⟨i₂⟩⟩ := exists_pointImage_iso c
  let T := ModuleCat.overConstants.{u} k (differentialOperators k k)
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k k))
  let i₃ : shiftFunctor _ (m : ℤ) ⋙ H i ≅ H j := (H 0).shiftIso (m : ℤ) i j (by lia)
  let i₄ : T.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ (.up ℤ) i ≅
      HomologicalComplex.homologyFunctor _ (.up ℤ) i ⋙ T :=
    NatIso.ofComponents (fun K => (K.sc i).mapHomologyIso T) fun f =>
      ShortComplex.mapHomologyIso_hom_naturality
        ((HomologicalComplex.shortComplexFunctor _ _ i).map f) T
  let i₅ : T ⋙ forget₂ _ AddCommGrpCat.{u} ≅ forget₂ _ AddCommGrpCat.{u} :=
    NatIso.ofComponents fun M => Iso.refl _
  exact ⟨Functor.isoWhiskerLeft (DerivedCategory.Q ⋙ directImage (Algebra.ofId k A))
      (Functor.isoWhiskerRight i₃.symm (forget₂ _ AddCommGrpCat)) ≪≫
    Functor.isoWhiskerRight i₁ (H i ⋙ forget₂ _ AddCommGrpCat) ≪≫
    Functor.isoWhiskerLeft S (Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors _ i)
        (forget₂ _ AddCommGrpCat) ≪≫
      Functor.isoWhiskerLeft (HomologicalComplex.homologyFunctor _ _ i) i₅.symm ≪≫
      Functor.isoWhiskerRight i₄.symm (forget₂ _ AddCommGrpCat)) ≪≫
    Functor.isoWhiskerRight i₂ (HomologicalComplex.homologyFunctor _ _ i ⋙
      forget₂ _ AddCommGrpCat)⟩

end SatakeTheory.CoarseFunctor.Joint

end
