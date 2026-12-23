import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorPairs
import Canon.Lemmas.SatakeTheory.Tori.Fibres.EquivalenceCancel
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HalfTwistedTensors
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TwistedExterior
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TransformLinear
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TupleTransform

/-!
# The transform with a tuple of points is linear over the tuples

The transform from sheaves on `W × (X^ι)_dR` to half-twisted crystals on `B × X^ι` carries tensor
products with crystals on `X^ι` to tensor products, naturally in both factors.

## Main results

* `SatakeTheory.Tori.IsTupleTransform.exists_isPointwiseTensorOf`

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.10.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack LanglandsStatement
  InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory LanglandsTheory
  AlgebraicGeometry ClassicalLanglands

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k]

variable [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
  {W : Prestack k}

/-- **Transforms with values in a part of the sheaves are linear**: let this part be equivalent to
the sheaves on `C` by pullback, and closed under tensor products with sheaves from `Z`. -/
theorem IsTransform.exists_isPointwiseTensorOf (hW : IsPerfectArtinStack W) {R E C Z : Prestack k}
    {q : prod W C ⟶ E} {c : SheafClasses (prod W C)} {S : (QCoh R : SSet.{u + 1}).Subcomplex}
    (hS : ∀ {K : SSet.{u + 1}} (f : K ⟶ (QCoh R : SSet.{u + 1})),
      (∀ v : K _⦋0⦌, f.app _ v ∈ S.obj (op ⦋0⦌)) → Subfunctor.range f ≤ S)
    {σ : C ⟶ R} (hσ : InfinityCat.IsEquivalence (S.ι ≫ underlyingPullback σ))
    {D : (QCoh E : SSet.{u + 1}) ⟶ (S : SSet.{u + 1})}
    (h : IsTransform hq q c (D ≫ S.ι ≫ underlyingPullback σ)) {a : R ⟶ Z}
    (ha : ∀ (N : (S : SSet.{u + 1}) _⦋0⦌) (V) (M),
      sheafClass M = sheafClass N.1 * pullbackClass a (sheafClass V) → M ∈ S.obj (op ⦋0⦌))
    {b : E ⟶ Z} (hab : q ≫ b = prod.snd W C ≫ σ ≫ a)
    {T : (QCoh E : SSet.{u + 1}) ⊗ (QCoh E : SSet.{u + 1}) ⟶ (QCoh E : SSet.{u + 1})}
    (hT : (qcohMonoidal hq E).IsTensorProduct T) {K : SSet.{u + 1}}
    (M : K ⟶ (QCoh E : SSet.{u + 1})) (V : K ⟶ (QCoh Z : SSet.{u + 1})) :
    ∃ x pr t, IsPointwiseTensorOf (qcohProj R) ![V ≫ underlyingPullback a, (M ≫ D) ≫ S.ι] x pr
      (((lift M (V ≫ underlyingPullback b) ≫ T) ≫ D) ≫ S.ι) t := by
  have hZ : ∀ Z : Prestack k, Quasicategory (QCoh Z : SSet.{u + 1}) := quasicategory_qcoh
  have : Quasicategory (S : SSet.{u + 1}) := hσ.1
  obtain ⟨T₁, hT₁⟩ := Operators.exists_tensorProduct (qcohMonoidal hq R)
  obtain ⟨T₂, hT₂⟩ := Operators.exists_tensorProduct (qcohMonoidal hq C)
  let Q : K ⟶ (QCoh R : SSet.{u + 1}) := (M ≫ D) ≫ S.ι
  obtain ⟨N, hN⟩ : ∃ N : K ⟶ (S : SSet.{u + 1}),
      N ≫ S.ι = lift (V ≫ underlyingPullback a) Q ≫ T₁ :=
    ⟨Subcomplex.lift _ (hS _ fun v => ha ((M ≫ D).app _ v) (V.app _ v) _ (by
      rw [sheafClass_lift_tensor hT₁, mul_comm, pullbackClass_sheafClass]
      rfl)),
      Subcomplex.lift_ι _ _⟩
  have h₁ := areNaturallyEquivalent_lift_comp_tensor (C := qcohMonoidal hq R)
    (D := qcohMonoidal hq C) (isSymMonFunctor_pullback hq σ) hT₁ hT₂ (V ≫ underlyingPullback a) Q
  have h₂ := h.areNaturallyEquivalent_tensor hW hT hT₂ M (j := V ≫ underlyingPullback b)
    (i := V ≫ underlyingPullback (σ ≫ a)) (by
      rw [Category.assoc, Category.assoc, ← Prestack.underlyingPullback_comp,
        ← Prestack.underlyingPullback_comp, hab]
      exact areNaturallyEquivalent_refl _)
  have h₃ : AreNaturallyEquivalent ((lift (V ≫ underlyingPullback a) Q ≫ T₁) ≫ underlyingPullback σ)
      (lift (M ≫ D ≫ S.ι ≫ underlyingPullback σ) (V ≫ underlyingPullback (σ ≫ a)) ≫ T₂) := by
    have hP : (V ≫ underlyingPullback a) ≫ underlyingPullback σ =
        V ≫ underlyingPullback (σ ≫ a) := by
      rw [Category.assoc, ← Prestack.underlyingPullback_comp]
    have hQ : Q ≫ underlyingPullback σ = M ≫ D ≫ S.ι ≫ underlyingPullback σ := by
      simp only [Q, Category.assoc]
    rw [← hP, ← hQ]
    have := hZ C
    exact h₁.symm.trans (areNaturallyEquivalent_tensor_comm (C := qcohMonoidal hq C) hT₂ _ _)
  refine exists_isPointwiseTensorOf_pair hT₁ (P := V ≫ underlyingPullback a) (Q := Q) ?_
  rw [← hN, Category.assoc] at h₃
  refine (congrArg (AreNaturallyEquivalent · _) hN).mp ((hσ.cancel_right ?_).comp_right S.ι)
  exact h₃.trans h₂.symm

variable {X : Over (Spec (CommRingCat.of k))} {B : ClassicalPrestack k} {L : StackLine B}
  {e : StackLine.Iso (StackLine.trivial B) L} {c : SheafClasses (prod W B.deRham)} {ι : Type u}
  {D : (QCoh (prod W (tuplesDeRham X ι)) : SSet.{u + 1}) ⟶
    (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1})}

omit [CharZero k] [Quasicategory (DGAlgebra k)] in
/-- The section of the gerbe keeps the tuple. -/
theorem prodSection_tuplePart (e : StackLine.Iso (StackLine.trivial B) L) (ι : Type u) :
    ClassicalPrestack.deRhamMap (prodSection (pointsStack X ι) e) ≫
      tuplePart (squareRootGerbe L) ι = tuplePart B ι :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ stackTuples X ι)
    (deRhamMap_comp_eq (prodSection (pointsStack X ι) e) (fiberProductSnd _ _)))

/-- **The transform with a tuple of points is linear over the tuples.** -/
theorem IsTupleTransform.exists_isPointwiseTensorOf (hW : IsPerfectArtinStack W)
    (h : IsTupleTransform ι hq e c D)
    {T : (QCoh (prod W (tuplesDeRham X ι)) : SSet.{u + 1}) ⊗
        (QCoh (prod W (tuplesDeRham X ι)) : SSet.{u + 1}) ⟶
      (QCoh (prod W (tuplesDeRham X ι)) : SSet.{u + 1})}
    (hT : (qcohMonoidal hq (prod W (tuplesDeRham X ι))).IsTensorProduct T) {K : SSet.{u + 1}}
    (M : K ⟶ (QCoh (prod W (tuplesDeRham X ι)) : SSet.{u + 1}))
    (V : K ⟶ (QCoh (tuplesDeRham X ι) : SSet.{u + 1})) :
    ∃ x pr t, IsPointwiseTensorOf (qcohProj ((squareRootGerbe L).prod (pointsStack X ι)).deRham)
      ![V ≫ underlyingPullback (tuplePart (squareRootGerbe L) ι),
        (M ≫ D) ≫ (halfTwistedProd L _).ι] x pr
      (((lift M (V ≫ underlyingPullback (prod.snd W _)) ≫ T) ≫ D) ≫ (halfTwistedProd L _).ι) t :=
  IsTransform.exists_isPointwiseTensorOf hW (S := halfTwistedProd L (pointsStack X ι))
    (fun f hf => range_le_fullSubcomplex f fun v => (vertex_mem_fullSubcomplex_iff _).1 (hf v))
    (isEquivalence_halfTwistedProd_prodSection (pointsStack X ι) e) h
    (fun N V _ => mem_halfTwistedProd_tuplePart N.2 V)
    ((prod.map_snd _ _).trans (congrArg (prod.snd _ _ ≫ ·) (prodSection_tuplePart e ι).symm))
    hT M V

end SatakeTheory.Tori

end
