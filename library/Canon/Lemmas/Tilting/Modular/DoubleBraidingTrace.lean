/-
The trace of the double braiding of the R-matrix on a module with a highest weight vector.
-/
import Canon.Lemmas.Tilting.Linkage.CentralMaximal
import Canon.Lemmas.Tilting.Modular.CharacterAt
import Canon.Tilting.Category

/-!
# The trace of the double braiding

Let `C` be a Cartan datum of finite type, `k` a field of characteristic zero, `s` a unit of `k`
and `P` a class of finite-dimensional modules of type 1 of the restricted quantum group at
`q = s ^ D`, closed under tensor products and duals, with the pivotal structure of `K_{2ρ}` and
the braiding of the R-matrix along a reduced word of the longest element of the Weyl group.
The trace of the double braiding of two objects `X` and `Y` (the value of the Hopf link) is
computed when every endomorphism of `X` is a scalar and `X` has a highest weight vector of
weight `x`: it is the value `χ_Y(x)` of the character of `Y` at `q ^ (2 (x + ρ))` times the
dimension of `X`.  This is the place of the formula `S_{λ,γ} = qdim(λ) χ_λ(Ψ(qtr_γ))` in the
proof that the semisimplified category of tilting modules is modular.

The trace over `X ⊗ Y` is the trace over `X` of the partial trace over `Y`
(`Hopf.FDRep.quantumTraceB_partialTrace`); the partial trace of the double braiding is the
central operator `Tilting.centralOperator`, a scalar on `X`, whose value on a vector of maximal
weight is `χ_Y(x)` (`Tilting.centralOperator_apply_of_maximal`).

## Main results

* `Hopf.FDRep.quantumTraceB_partialTrace`: the quantum trace of a partial trace.
* `Tilting.rightTrace_hom`: the right trace on the subcategory is the quantum trace at `K_{2ρ}`.
* `Tilting.rightTrace_id_eq_characterAt_zero`: the dimension of `Y` is `χ_Y(0)`.
* `Tilting.rightTrace_braiding_comp_braiding`: the trace of the double braiding is
  `χ_Y(x) · dim X`.
-/

universe u v

namespace Hopf.FDRep

open CategoryTheory TensorProduct MonoidalCategory HopfAlgebra

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {g : A}

/-- **The quantum trace of a partial trace.**  For a pivotal element `g`, the quantum trace at
`g` of the partial trace over `W` of an endomorphism `f` of `M ⊗ W` is the quantum trace at `g`
of `f`. -/
theorem quantumTraceB_partialTrace (hg : IsPivotalElem k g) {M W : FDRep k A}
    (f : M ⊗ W ⟶ M ⊗ W) :
    Hopf.quantumTraceB M.ρ g (partialTrace hg f).1 = Hopf.quantumTraceB (M ⊗ W).ρ g f.1 := by
  classical
  let bM := Module.finBasis k M.V
  let bW := Module.finBasis k W.V
  have hρ : (M ⊗ W).ρ g = TensorProduct.map (M.ρ g) (W.ρ g) :=
    tensorRep_of_isGroupLikeElem M.ρ W.ρ hg.isGroupLikeElem
  have key : ∀ (t : M.V ⊗[k] W.V) i j,
      bM.repr (M.ρ g (TensorProduct.rid k M.V
        (LinearMap.lTensor M.V (bW.coord j ∘ₗ W.ρ g) t))) i =
        (bM.tensorProduct bW).repr (TensorProduct.map (M.ρ g) (W.ρ g) t) (i, j) := by
    intro t i j
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m w =>
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, map_smul,
        TensorProduct.map_tmul, Module.Basis.tensorProduct_repr_tmul_apply]
      simp [mul_comm]
    | add t₁ t₂ h₁ h₂ => simp only [map_add, Finsupp.add_apply, h₁, h₂]
  have h1 : LinearMap.trace k M.V (M.ρ g ∘ₗ (partialTrace hg f).1) =
      ∑ i, bM.repr (M.ρ g ((partialTrace hg f).1 (bM i))) i := by
    rw [LinearMap.trace_eq_matrix_trace k bM, Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply]
  have h2 : LinearMap.trace k (M.V ⊗[k] W.V) (TensorProduct.map (M.ρ g) (W.ρ g) ∘ₗ f.1) =
      ∑ i, ∑ j, (bM.tensorProduct bW).repr
        (TensorProduct.map (M.ρ g) (W.ρ g) (f.1 (bM i ⊗ₜ[k] bW j))) (i, j) := by
    rw [LinearMap.trace_eq_matrix_trace k (bM.tensorProduct bW), Matrix.trace,
      Fintype.sum_prod_type]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
      Module.Basis.tensorProduct_apply]
  change LinearMap.trace k M.V (M.ρ g ∘ₗ (partialTrace hg f).1) =
    LinearMap.trace k (M.V ⊗[k] W.V) ((M ⊗ W).ρ g ∘ₗ f.1)
  rw [hρ, h1, h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [partialTrace_val_apply hg f bW (bM i), map_sum, map_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun j _ => key _ i j

end Hopf.FDRep

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ)

section Subcategory

variable [Fact C.IsFiniteType]
  (P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))))
  [ObjectProperty.IsMonoidal P] [Fact (∀ M, P M → P Mᘁ)]

/-- The right trace of an endomorphism `f` of an object of a class of representations closed
under tensor products and duals, for the pivotal structure of `K_{2ρ}`, is the quantum trace
`Tr (K_{2ρ} ∘ f)`. -/
theorem rightTrace_hom (T : P.FullSubcategory) (f : T ⟶ T) :
    (PivotalCategoryB.rightTrace f).hom =
      Hopf.quantumTraceB T.obj.ρ
          (RestrictedUq.K (RootDatum.rootLattice C) k (s ^ C.index) C.twoRho) f.hom.1 •
        𝟙 (𝟙_ (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)))) :=
  Hopf.FDRep.rightTrace_eq (RestrictedUq.isPivotalElem_K_twoRho C (s ^ C.index) Fact.out) f.hom

/-- **The dimension of a module is the value of its character at `0`.** -/
theorem rightTrace_id_eq_characterAt_zero (hP : ∀ M, P M → RestrictedUq.IsTypeOne M.ρ)
    (Y : P.FullSubcategory) :
    PivotalCategoryB.rightTrace (𝟙 Y) =
      characterAt C s Y.obj 0 • 𝟙 (𝟙_ P.FullSubcategory) := by
  apply ObjectProperty.hom_ext
  rw [rightTrace_hom, Hopf.quantumTraceB]
  have h : LinearMap.trace k Y.obj.V
      (Y.obj.ρ (RestrictedUq.K (RootDatum.rootLattice C) k (s ^ C.index) C.twoRho) ∘ₗ
        (𝟙 Y : Y ⟶ Y).hom.1) = characterAt C s Y.obj 0 :=
    trace_K_twoRho_eq_characterAt_zero s Fact.out Y.obj (hP _ Y.property)
  rw [h]
  rfl

/-- **The trace of the double braiding from the central operator.**  On a class `P` of
finite-dimensional modules of type 1 closed under tensor products and duals, with the pivotal
structure of `K_{2ρ}` and the braiding of the R-matrix along a reduced word `w` of the longest
element: if every endomorphism of `X` is a scalar and the central operator of `Y` multiplies a
nonzero vector of `X` by `χ`, then the trace of the double braiding of `X` and `Y` is `χ` times
the dimension of `X`. -/
theorem rightTrace_braiding_comp_braiding_of_centralOperator
    (hP : ∀ M, P M → RestrictedUq.IsTypeOne M.ρ) [BraidedCategory P.FullSubcategory]
    {w : List I} (hw : C.IsLongestWord w)
    (hβ : ∀ (X Y : P.FullSubcategory) (t : TensorProduct k X.obj.V Y.obj.V),
      (β_ X Y).hom.hom t = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w t)
    (X Y : P.FullSubcategory) {χ : k} {v : X.obj.V} (hv0 : v ≠ 0)
    (hz : (centralOperator C s Fact.out w Y.obj X.obj).1 v = χ • v)
    (hend : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) :
    PivotalCategoryB.rightTrace ((β_ X Y).hom ≫ (β_ Y X).hom) =
      χ • PivotalCategoryB.rightTrace (𝟙 X) := by
  have hC : C.IsFiniteType := Fact.out
  have hrep : Hopf.IsRepHom (X.obj ⊗ Y.obj).ρ (X.obj ⊗ Y.obj).ρ
      (doubleBraiding C s w X.obj Y.obj) :=
    isRepHom_doubleBraiding_of_isTypeOne hw (hP _ X.property) (hP _ Y.property)
  have hD : ((β_ X Y).hom ≫ (β_ Y X).hom).hom.1 = doubleBraiding C s w X.obj Y.obj := by
    refine LinearMap.ext fun t => ?_
    exact (hβ Y X _).trans (congrArg _ (hβ X Y t))
  -- the central operator is the scalar `χ`
  obtain ⟨c, hc⟩ := hend (ObjectProperty.homMk (centralOperator C s hC w Y.obj X.obj))
  have hc' : (centralOperator C s hC w Y.obj X.obj).1 = c • LinearMap.id :=
    congrArg (fun f : X ⟶ X => f.hom.1) hc
  have hcχ : c = χ := by
    rw [hc', LinearMap.smul_apply, LinearMap.id_apply] at hz
    exact smul_left_injective k hv0 hz
  -- the trace of the double braiding is the trace of the central operator
  have h1 := Hopf.FDRep.quantumTraceB_partialTrace
    (RestrictedUq.isPivotalElem_K_twoRho C (s ^ C.index) hC)
    (⟨doubleBraiding C s w X.obj Y.obj, hrep⟩ : X.obj ⊗ Y.obj ⟶ X.obj ⊗ Y.obj)
  have h2 : centralOperator C s hC w Y.obj X.obj =
      Hopf.FDRep.partialTrace (RestrictedUq.isPivotalElem_K_twoRho C (s ^ C.index) hC)
        (⟨doubleBraiding C s w X.obj Y.obj, hrep⟩ : X.obj ⊗ Y.obj ⟶ X.obj ⊗ Y.obj) := by
    rw [centralOperator, dif_pos hrep]
  rw [← h2, hc', hcχ] at h1
  apply ObjectProperty.hom_ext
  have hR : (χ • PivotalCategoryB.rightTrace (𝟙 X)).hom =
      χ • (PivotalCategoryB.rightTrace (𝟙 X)).hom := rfl
  rw [hR, rightTrace_hom, rightTrace_hom, smul_smul]
  congr 1
  rw [hD]
  exact h1.symm.trans (Hopf.quantumTrace_smul _ _ _ _)

/-- **The trace of the double braiding.**  On a class `P` of finite-dimensional modules of
type 1 closed under tensor products and duals, with the pivotal structure of `K_{2ρ}` and the
braiding of the R-matrix along a reduced word `w` of the longest element: if every endomorphism
of `X` is a scalar and `X` has a nonzero vector of weight `x` with no weight of `X` above `x`,
then the trace of the double braiding of `X` and `Y` is `χ_Y(x)` times the dimension of `X`. -/
theorem rightTrace_braiding_comp_braiding (hP : ∀ M, P M → RestrictedUq.IsTypeOne M.ρ)
    [BraidedCategory P.FullSubcategory] {w : List I} (hw : C.IsLongestWord w)
    (hβ : ∀ (X Y : P.FullSubcategory) (t : TensorProduct k X.obj.V Y.obj.V),
      (β_ X Y).hom.hom t = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w t)
    (X Y : P.FullSubcategory) {x : I → ℤ} {v : X.obj.V}
    (hv : v ∈ RestrictedUq.weightSpace X.obj.ρ x) (hv0 : v ≠ 0)
    (hmax : ∀ y : I → ℤ, RestrictedUq.weightSpace X.obj.ρ y ≠ ⊥ →
      y - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → y = x)
    (hend : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) :
    PivotalCategoryB.rightTrace ((β_ X Y).hom ≫ (β_ Y X).hom) =
      characterAt C s Y.obj x • PivotalCategoryB.rightTrace (𝟙 X) :=
  rightTrace_braiding_comp_braiding_of_centralOperator C s P hP hw hβ X Y hv0
    (centralOperator_apply_of_maximal C s Fact.out hw (hP _ Y.property) (hP _ X.property) hv
      hmax) hend

end Subcategory

end Tilting
