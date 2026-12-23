import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.ClassicalLanglands.DModule.DirectImageHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferFormCoefficients
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.FreeOnTensor

/-!
# The derived tensor product with the transfer bimodule on a chart

Let `f : X ⟶ Y`, let `V` be a chart of `Y` and `A` a chart of `X` inside its preimage. The
sections of `D_{Y←X}` over `A` form a bimodule over the operators of `V` and of `A` that is free
over the functions of `A`, and tensoring a projective resolution of a module of growth `dim X`
with it gives cohomology of growth `dim Y`.

## Main definitions

* `ClassicalLanglands.chartLeftModule`, `ClassicalLanglands.chartCoeffModule`: the actions.

## Main results

* `ClassicalLanglands.hasCharDimLE_homology_chartTensor`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace Opposite MvPolynomial
  BalancedTensorProduct SatakePackage.BalancedTensorProduct

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) {V : Y.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
  (c : CoordinateSystem k Γ(Y.left, V) (Fin n)) (hn : V ≤ dimensionLocus Y n)
  {A : X.left.Opens} (hA : IsAffineOpen A) {d : ℕ}
  (cA : CoordinateSystem k Γ(X.left, A) (Fin d)) (hd : A ≤ dimensionLocus X d)
  (hAV : A ≤ f.left ⁻¹ᵁ V)

/-- The sections of the left transfer bimodule on an open. -/
abbrev chartSections (A : X.left.Opens) : Type u :=
  ((transferBimoduleLeft f).carrier.obj (op A) :)

/-- The operators of the chart of `Y` act from the left. -/
@[implicit_reducible]
def chartLeftModule : Module (differentialOperatorsOn Y V) (chartSections f A) :=
  Module.compHom (chartSections f A)
    (show differentialOperatorsOn Y V →+*
        (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj).obj.obj (op A) from
      toGerms (f := f.left.base) (P := (differentialOperatorSheaf Y).obj) hAV)

/-- The operators of `A` act from the right. -/
@[implicit_reducible]
def chartRightModule : Module (differentialOperatorsOn X A)ᵐᵒᵖ (chartSections f A) :=
  (transferBimoduleLeft f).sectionsRightModule A

/-- The two actions commute. -/
theorem smulCommClass_chartSections :
    letI := chartLeftModule f hAV
    letI := chartRightModule f (A := A)
    SMulCommClass (differentialOperatorsOn Y V) (differentialOperatorsOn X A)ᵐᵒᵖ
      (chartSections f A) :=
  letI := chartLeftModule f hAV
  letI := chartRightModule f (A := A)
  ⟨fun P Q t => (((transferBimoduleLeft f).act (RelativeBimodule.openNhds A).2 Q).map_smul
    (show (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj).obj.obj (op A) from
      toGerms (f := f.left.base) (P := (differentialOperatorSheaf Y).obj) hAV P) t).symm⟩

/-- The functions of `A` act from the right. -/
@[implicit_reducible]
def chartCoeffModule : Module Γ(X.left, A) (chartSections f A) :=
  letI := chartRightModule f (A := A)
  Module.compHom (chartSections f A) ((differentialFrameOn X hA cA).coeff.toOpposite fun r r' =>
    (Commute.all r r').map (differentialFrameOn X hA cA).coeff)

/-- An operator of `A` acts by postcomposition with its transpose. -/
theorem chartRightModule_smul (Q : differentialOperatorsOn X A) (t : chartSections f A) :
    letI := chartRightModule f (A := A)
    MulOpposite.op Q • t = formPostcompose f (transposeOn le_rfl Q) t := by
  have h : formRightAction f (RelativeBimodule.openNhds A).2 (MulOpposite.op Q) =
      formPostcompose f (transposeOn (RelativeBimodule.openNhds A).2 Q) := by exact rfl
  refine Eq.trans (b := formRightAction f (RelativeBimodule.openNhds A).2 (MulOpposite.op Q) t)
    ?_ ?_
  · exact rfl
  · refine Eq.trans (DFunLike.congr_fun h t) ?_
    congr 1

/-- The action of a function of `A` is that of multiplication by it, transposed. -/
theorem chartCoeffModule_smul (r : Γ(X.left, A)) (t : chartSections f A) :
    letI := chartCoeffModule f hA cA
    r • t = formPostcompose f (transposeOn le_rfl (mulOn X A r)) t := by
  rw [← coe_differentialFrameOn_coeff X hA cA r]
  exact chartRightModule_smul f _ t

/-- The section of `D_{Y←X}` over `A` with given coefficients. -/
def chartCoefficients : MvPolynomial (Fin n) Γ(X.left, A) →+ chartSections f A :=
  formCoefficients f hV c hn hA cA hd hAV le_rfl

/-- Every section over `A` has coefficients, exactly one family of them. -/
theorem chartCoefficients_bijective :
    Function.Bijective (chartCoefficients f hV c hn hA cA hd hAV) :=
  formCoefficients_bijective f hV c hn hA cA hd hAV le_rfl hA.isCompact

/-- Functions of `A` act on the coefficients. -/
theorem smul_chartCoefficients (b : Γ(X.left, A)) (q : MvPolynomial (Fin n) Γ(X.left, A)) :
    letI := chartCoeffModule f hA cA
    b • chartCoefficients f hV c hn hA cA hd hAV q =
      chartCoefficients f hV c hn hA cA hd hAV (b • q) :=
  (chartCoeffModule_smul f hA cA b _).trans
    (formPostcompose_mulOn_formCoefficients f hV c hn hA cA hd hAV b q)

/-- An operator of `V` acts by precomposition. -/
theorem chartLeftModule_smul (Q : differentialOperatorsOn Y V) (t : chartSections f A) :
    letI := chartLeftModule f hAV
    Q • t = formPrecompose f hAV Q t :=
  (formRelativeAction f).smul_toGerms hAV Q t

/-- A monomial in the derivations of `V` applied to the section of coefficient `1`. -/
theorem opMonomial_smul_chartCoefficients_one (m : Fin n →₀ ℕ) :
    letI := chartLeftModule f hAV
    (differentialFrameOn Y hV c).opMonomial m • chartCoefficients f hV c hn hA cA hd hAV 1 =
      chartCoefficients f hV c hn hA cA hd hAV
        (monomial m (((-1 : ℤ) ^ m.degree : ℤ) : Γ(X.left, A))) :=
  (chartLeftModule_smul f hAV _ _).trans
    (formPrecompose_opMonomial_formCoefficients f hV c hn hA cA hd hAV m)

/-- Functions of `V` act on the section of coefficient `1` through their pullbacks. -/
theorem coeff_smul_chartCoefficients_one (r : Γ(Y.left, V)) :
    letI := chartLeftModule f hAV
    letI := chartCoeffModule f hA cA
    (differentialFrameOn Y hV c).coeff r • chartCoefficients f hV c hn hA cA hd hAV 1 =
      pullbackSections f hAV r • chartCoefficients f hV c hn hA cA hd hAV 1 := by
  refine (chartLeftModule_smul f hAV _ _).trans
    (Eq.trans ?_ (chartCoeffModule_smul f hA cA _ _).symm)
  rw [coe_differentialFrameOn_coeff]
  exact formPrecompose_mulOn_formCoefficients_one f hV c hn hA cA hd hAV r

/-- The derivations of `A` on the section of coefficient `1`. -/
theorem op_smul_chartCoefficients_one (i : Fin d) :
    letI := chartLeftModule f hAV
    letI := chartRightModule f (A := A)
    letI := chartCoeffModule f hA cA
    MulOpposite.op ((differentialFrameOn X hA cA).op i) •
        chartCoefficients f hV c hn hA cA hd hAV 1 =
      ∑ l, pullbackDeriv f c cA hAV i l •
        ((differentialFrameOn Y hV c).op l • chartCoefficients f hV c hn hA cA hd hAV 1) := by
  refine (chartRightModule_smul f _ _).trans
    ((formPostcompose_op_formCoefficients f hV c hn hA cA hd hAV i).trans ?_)
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Eq.trans ?_ (chartCoeffModule_smul f hA cA _ _).symm
  exact congrArg _ (chartLeftModule_smul f hAV _ _).symm

/-- The monomials in the derivations of `V` applied to the section of coefficient `1` span. -/
theorem span_chartCoefficients_eq_top :
    letI := chartLeftModule f hAV
    letI := chartCoeffModule f hA cA
    Submodule.span Γ(X.left, A) (Set.range fun m => (differentialFrameOn Y hV c).opMonomial m •
      chartCoefficients f hV c hn hA cA hd hAV 1) = ⊤ := by
  let := chartLeftModule f hAV
  let := chartCoeffModule f hA cA
  refine eq_top_iff.2 fun t _ => ?_
  obtain ⟨q, rfl⟩ := (chartCoefficients_bijective f hV c hn hA cA hd hAV).2 t
  induction q using MvPolynomial.induction_on' with
  | monomial m r =>
    have h : chartCoefficients f hV c hn hA cA hd hAV (monomial m r) =
        (r * ((-1 : ℤ) ^ m.degree : ℤ)) • ((differentialFrameOn Y hV c).opMonomial m •
          chartCoefficients f hV c hn hA cA hd hAV 1) := by
      rw [opMonomial_smul_chartCoefficients_one, smul_chartCoefficients, smul_monomial,
        smul_eq_mul, mul_assoc, ← Int.cast_mul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
        Int.cast_one, mul_one]
    exact h ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  | add q q' hq hq' =>
    rw [map_add]
    exact add_mem (hq trivial) (hq' trivial)

include hV c hn hd hAV in
/-- Over the functions of `A` the sections are free. -/
theorem free_chartSections :
    letI := chartCoeffModule f hA cA
    Module.Free Γ(X.left, A) (chartSections f A) := by
  let := chartCoeffModule f hA cA
  let e : MvPolynomial (Fin n) Γ(X.left, A) →ₗ[Γ(X.left, A)] chartSections f A :=
    { toFun := chartCoefficients f hV c hn hA cA hd hAV
      map_add' := map_add _
      map_smul' := fun r q => (smul_chartCoefficients f hV c hn hA cA hd hAV r q).symm }
  exact Module.Free.of_equiv (LinearEquiv.ofBijective e
    (chartCoefficients_bijective f hV c hn hA cA hd hAV))

include hn hd in
/-- **The direct image on charts.** Tensoring a bounded above projective resolution of a module of
growth the dimension of `A` with the transfer bimodule gives cohomology with characteristic
varieties of dimension at most that of `V`. -/
theorem hasCharDimLE_homology_chartTensor
    (P : CochainComplex (ModuleCat.{u} (differentialOperatorsOn X A)) ℤ) (b : ℤ) [P.IsStrictlyLE b]
    [∀ p, Projective (P.X p)] {M : ModuleCat.{u} (differentialOperatorsOn X A)}
    (ε : P ⟶ (HomologicalComplex.single (ModuleCat.{u} (differentialOperatorsOn X A))
      (ComplexShape.up ℤ) 0).obj M) [QuasiIso ε]
    [Module k M] [IsScalarTower k (differentialOperatorsOn X A) M] {σ' : Type*}
    {g' : σ' → Γ(X.left, A)} (hg' : Algebra.adjoin k (Set.range g') = ⊤)
    (hM : (differentialFrameOn X hA cA).HasGrowth k g' M d) (p : ℤ) :
    letI := chartLeftModule f hAV
    letI := chartRightModule f (A := A)
    haveI := smulCommClass_chartSections f hAV
    (differentialFrameOn Y hV c).HasCharDimLE
      ((((leftTensor (differentialOperatorsOn Y V) (differentialOperatorsOn X A)
        (chartSections f A)).mapHomologicalComplex _).obj P).homology p :
          ModuleCat.{u} (differentialOperatorsOn Y V)) n := by
  classical
  let := chartLeftModule f hAV
  let := chartRightModule f (A := A)
  have := smulCommClass_chartSections f hAV
  let := chartCoeffModule f hA cA
  have := free_chartSections f hV c hn hA cA hd hAV
  let Φ := differentialFrameOn Y hV c
  let Φ' := differentialFrameOn X hA cA
  have : SMulCommClass Γ(X.left, A) (differentialOperatorsOn Y V) (chartSections f A) :=
    ⟨fun r P t => (smul_comm P ((differentialFrameOn X hA cA).coeff.toOpposite
      (fun r r' => (Commute.all r r').map _) r) t).symm⟩
  have := smooth_sections (X := Y) hV
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType k Γ(Y.left, V)).out
  have hg : Algebra.adjoin k (Set.range (Subtype.val : s → Γ(Y.left, V))) = ⊤ := by
    rw [Subtype.range_coe_subtype]
    exact hs
  exact DifferentialFrame.hasCharDimLE_homology_leftTensor (T := chartSections f A)
    (Φ' := Φ') (hT := fun _ _ => rfl) Φ (differentialFrameOn_coeff_algebraMap hV c) c.coord
    (fun i j => c.deriv_coord i j) hg (differentialFrameOn_coeff_algebraMap hA cA) cA.coord
    (fun i j => cA.deriv_coord i j) hg' (pullbackSections f hAV).toRingHom
    (fun r => (pullbackSections f hAV).commutes r) (chartCoefficients f hV c hn hA cA hd hAV 1)
    (coeff_smul_chartCoefficients_one f hV c hn hA cA hd hAV)
    (span_chartCoefficients_eq_top f hV c hn hA cA hd hAV)
    (fun i l => pullbackDeriv f c cA hAV i l)
    (op_smul_chartCoefficients_one f hV c hn hA cA hd hAV) P b ε hM p

end SatakePackage.ClassicalLanglands
