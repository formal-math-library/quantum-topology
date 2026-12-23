import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Family
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.OpenDual
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.StalkDuality

/-!
# The stalks of the dual of a sheaf in one degree

The dual of a complex is computed on the charts, and its stalks at the points of an open part only
depend on the restriction to this part. So the stalks of a sheaf in one degree and of its dual, with
coefficients in the algebraic closure of the `ℓ`-adic numbers, are dual to each other if the stalks
on the charts are.

## Main results

* `WebsterWilliamson.isDualAt_largeDual_of_isDualAt`
-/

open CategoryTheory Limits DerivedCategory Idempotents Opposite StatementNotions.WebsterWilliamson

attribute [local instance] WebsterWilliamson.linearOpposite

noncomputable section

namespace WebsterWilliamson

attribute [local instance] linearOpposite

/-- Linear functors on the direct summands of the objects of an extension of scalars are dual if
they are so before the extension. -/
theorem IsDualAt.of_karoubi {R C : Type*} {K : Type} [CommRing R] [Field K] [Algebra R K]
    [Category* C] [Preadditive C] [Linear R C] {c : K}
    {E : Karoubi (ScalarExtension R K C) ⥤ (Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ))ᵒᵖ}
    [E.Additive] [E.Linear K]
    {G : Karoubi (ScalarExtension R K C) ⥤ Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)}
    [G.Additive] [G.Linear K] {X : C}
    (h : IsDualAt c ((ScalarExtension.of R K C ⋙ toKaroubi _) ⋙ E)
      ((ScalarExtension.of R K C ⋙ toKaroubi _) ⋙ G) X) :
    IsDualAt c E G ((ScalarExtension.of R K C ⋙ toKaroubi _).obj X) :=
  (IsDualAt.of_scalarExtension (E := toKaroubi _ ⋙ E) (G := toKaroubi _ ⋙ G)
    (fun a f ↦ congrArg Quiver.Hom.unop ((toKaroubi _ ⋙ E).map_smul a f)) h).of_comp

section

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] {T : A ⥤ B} [T.Additive] [PreservesFiniteLimits T]
  [PreservesFiniteColimits T] [T.Full] {K : Type} [Field K] {c : K}
  {Q : B ⥤ Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)} {M : (Plus A)ᵒᵖ ⥤ A}
  {D D' : (Plus B)ᵒᵖ ⥤ B} {e : ℤ}

/-- Let `D` and `D'` be contravariant functors on complexes that differ by a shift, and let `M`
compute `D` along an equivalence `T`. If the values of `M` on objects in degree zero are dual to the
objects, then the values of `D'` on objects in degree `e` are dual to their cohomology. -/
theorem IsDualAt.shift (h₁ : Nonempty (T.mapDerivedPlus.op ⋙ D ≅ M ⋙ T))
    (h₂ : Nonempty ((shiftFunctor (Plus B) (-e)).op ⋙ D' ≅ D)) {X : A}
    (h : IsDualAt c (((Plus.singleFunctor A 0).op ⋙ M) ⋙ T ⋙ Q).rightOp (T ⋙ Q) X) :
    IsDualAt c (D' ⋙ Q).rightOp (Plus.homologyFunctor B e ⋙ Q)
      (((Plus.singleFunctor B 0).obj (T.obj X))⟦-e⟧) := by
  obtain ⟨i₁⟩ := h₁
  obtain ⟨i₂⟩ := h₂
  let I : A ⥤ Plus B := T ⋙ Plus.singleFunctor B 0 ⋙ shiftFunctor (Plus B) (-e)
  let a : I.op ⋙ D' ⋙ Q ≅ ((Plus.singleFunctor A 0).op ⋙ M) ⋙ T ⋙ Q :=
    Functor.isoWhiskerLeft (T ⋙ Plus.singleFunctor B 0).op (Functor.isoWhiskerRight i₂ Q) ≪≫
      Functor.isoWhiskerRight (NatIso.op (singlePlusIso T)) (D ⋙ Q) ≪≫
        Functor.isoWhiskerLeft (Plus.singleFunctor A 0).op (Functor.isoWhiskerRight i₁ Q)
  let b : I ⋙ Plus.homologyFunctor B e ⋙ Q ≅ T ⋙ Q :=
    Functor.isoWhiskerLeft T (Functor.isoWhiskerRight (Functor.isoWhiskerLeft
      (Plus.singleFunctor B 0) ((Plus.homologyFunctor B 0).shiftIso (-e) e 0 (neg_add_cancel e)) ≪≫
        homologySingleIso B) Q)
  have : I.Full := inferInstance
  refine IsDualAt.of_comp (F := I) (h.of_iso ?_ b)
  exact NatIso.ofComponents (fun X ↦ (a.app (op X)).op.symm) fun g ↦
    congrArg Quiver.Hom.op (a.inv.naturality g.op).symm

end

open QuotientStack Weil

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R] {P : GeometricPoint S F} {n : ℕ}
  (φ : frobeniusPoint^[n] P.toPoint ≅ P.toPoint) {V : OpenPart S} (hP : P.point ∈ V.1 F)

include hP

/-- Families of sheaves that are isomorphic on an open part have isomorphic stalks at its points. -/
theorem nonempty_comp_systemStalk_iso {C : Type*} [Category* C] {A B : C ⥤ Charts.WeilSheaf S F R}
    (h : Nonempty (A ⋙ Charts.restriction F R V ≅ B ⋙ Charts.restriction F R V)) :
    Nonempty (A ⋙ toSystem S F R ⋙ systemStalk φ ≅ B ⋙ toSystem S F R ⋙ systemStalk φ) := by
  obtain ⟨i⟩ := h
  let N := (openSheaves F R V ⋙ toSystem (openSubstack V) F R) ⋙
    (Weil.restriction F V R).leftAdjoint ⋙ systemStalk φ
  let a : toSystem S F R ⋙ systemStalk φ ≅ Charts.restriction F R V ⋙ N :=
    Functor.isoWhiskerLeft (toSystem S F R) (extendedStalkIso R φ hP).symm ≪≫
      Functor.isoWhiskerRight (restrictionIso F R V).symm
        ((Weil.restriction F V R).leftAdjoint ⋙ systemStalk φ)
  exact ⟨Functor.isoWhiskerLeft A a ≪≫ Functor.isoWhiskerRight i N ≪≫
    (Functor.isoWhiskerLeft B a).symm⟩

end

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {P : GeometricPoint S F} {n : ℕ} (φ : frobeniusPoint^[n] P.toPoint ≅ P.toPoint)
  {c : AlgebraicClosure ℚ_[ℓ]}

omit [FiniteDimensional ℚ_[ℓ] E] in
/-- The stalks of the dual of a complex are dual to those of the complex, with coefficients in the
algebraic closure, if this is true before the extension of the coefficients. -/
theorem isDualAt_largeDual {X : Plus (WeilSystem S F (IntegerRing E))} {i j : ℤ}
    (h : IsDualAt c (dualStalk φ i).rightOp
      ((Plus.homologyFunctor _ j ⋙ systemStalk φ ⋙ productRep _) ⋙ extendRep _ _ _) X) :
    IsDualAt c (largeDual E φ i) (largeCohomology φ j)
      ((ScalarExtension.of _ _ _ ⋙ toKaroubi _).obj X) :=
  IsDualAt.of_karoubi (h.of_iso (largeDualIso E φ i) (homologyStalkIso E φ j))

omit [FiniteDimensional ℚ_[ℓ] E] in
/-- The stalks of the dual of a sheaf in degree `e` are dual to those of the sheaf, if this is true
on the charts. -/
theorem isDualAt_largeDual_of_isDualAt {G : Charts.WeilSheaf S F (IntegerRing E)} {m e : ℤ}
    (h : IsDualAt c (((Plus.singleFunctor _ 0).op ⋙ (sheafMaps _ (IntegerRing E)).obj
      (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) 1
        (∅ : Set (SemiInvariant S))))⟦m⟧)) ⋙ chartStalk (AlgebraicClosure ℚ_[ℓ]) φ).rightOp
          (chartStalk (AlgebraicClosure ℚ_[ℓ]) φ) G) :
    IsDualAt c (largeDual E φ (m - e)) (largeCohomology φ e) ((ScalarExtension.of _ _ _ ⋙
      toKaroubi _).obj (((Plus.singleFunctor _ 0).obj ((toSystem S F _).obj G))⟦-e⟧)) :=
  isDualAt_largeDual φ (IsDualAt.shift nonempty_toSystem_dualHomology_iso
    (nonempty_shift_dualHomology_iso (by lia)) h)

end

end WebsterWilliamson
