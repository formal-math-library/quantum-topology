import Canon.Other.Proofs.Lemmas.Category.Modular.Encircling
import Canon.Other.Proofs.Lemmas.Category.Modular.GaussSum
import Canon.Other.Proofs.Lemmas.HopfAlgebra.ModuleTrace
import Canon.Other.Proofs.Lemmas.HopfAlgebra.RibbonUnimodular
import Canon.Other.Proofs.Lemmas.HopfAlgebra.SimpleCharacters

/-!
# The integral of a semisimple factorizable Hopf algebra is the Kirby colour

For a semisimple factorizable ribbon Hopf algebra over an algebraically closed field the category of
modules is modular, and a left integral is a multiple of the balanced character of the Kirby
colour, the sum of the balanced characters of the simple modules times their dimensions.

## Main results

* `Canon.IsFactorizable.isModularCategory`
* `Canon.IsFactorizable.leftIntegral_eq_smul_sum_balancedCharacter`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon

open FinDimModule

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}

/-- The contraction of the monodromy with a functional in its second leg. -/
def monodromyContraction (R : H ⊗[k] H) : Module.Dual k H →ₗ[k] H :=
  (TensorProduct.rid k H).toLinearMap ∘ₗ LinearMap.applyₗ (monodromy R) ∘ₗ LinearMap.lTensorHom H

/-- Its value. -/
theorem monodromyContraction_apply (g : Module.Dual k H) :
    monodromyContraction R g = TensorProduct.rid k H (g.lTensor H (monodromy R)) :=
  rfl

/-- The counit of a contraction is the functional at the unit. -/
theorem counit_monodromyContraction (hR : IsUniversalRMatrix R) (g : Module.Dual k H) :
    Coalgebra.counit (R := k) (monodromyContraction R g) = g 1 := by
  rw [monodromyContraction_apply, ← apply_drinfeldMap, drinfeldMap_counit hR]

/-- For a factorizable R-matrix the contraction is bijective, as the Drinfeld map is. -/
theorem IsFactorizable.bijective_monodromyContraction [FiniteDimensional k H]
    (hR : IsFactorizable R) : Function.Bijective (monodromyContraction R) := by
  have hi : Function.Injective (monodromyContraction R) :=
    (injective_iff_map_eq_zero _).2 fun g hg => LinearMap.ext fun x => by
      obtain ⟨f, rfl⟩ := hR.bijective.2 x
      rw [apply_drinfeldMap, ← monodromyContraction_apply, hg, map_zero, LinearMap.zero_apply]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := monodromyContraction R) Subspace.dual_finrank_eq).1 hi⟩

variable (hv : IsRibbonElement R v)

/-- A balanced character is ad-invariant. -/
theorem FinDimModule.isAdInvariant_balancedCharacter (X : FinDimModule k H) :
    IsAdInvariant (balancedCharacter hv X) := by
  refine isAdInvariant_of_mul_comm fun x a => ?_
  show LinearMap.trace k X (X.action (balancedElement hv * (x * a))) =
    LinearMap.trace k X (X.action (balancedElement hv *
      (a * HopfAlgebra.antipode k (HopfAlgebra.antipode k x))))
  set G := balancedElement hv
  have hp := isPivotalElement_balancedElement hv
  set g := HopfAlgebra.antipode k G
  have hgG : g * G = 1 := hp.isGroupLikeElem.antipode_mul_cancel
  have hS2 : HopfAlgebra.antipode k (HopfAlgebra.antipode k x) = G * x * g := by
    rw [hp.mul_eq, mul_assoc, hp.isGroupLikeElem.mul_antipode_cancel, mul_one]
  have hc : ∀ p q : H, LinearMap.trace k X (X.action (p * q)) =
      LinearMap.trace k X (X.action (q * p)) := fun p q => by
    rw [map_mul X.action, map_mul X.action]
    exact LinearMap.trace_mul_comm k _ _
  rw [hS2, show G * (a * (G * x * g)) = G * (a * (G * x)) * g by simp only [mul_assoc], hc _ g,
    ← mul_assoc g, hgG, one_mul, hc a, mul_assoc]

variable [FiniteDimensional k H] [IsSemisimpleRing H]

/-- A central element that the balanced character of a simple module does not see acts on that
module as zero. -/
theorem FinDimModule.action_eq_zero_of_balancedCharacter_eq_zero [IsAlgClosed k] {z : H}
    (hz : ∀ x, x * z = z * x) (X : FinDimModule k H) [Simple X]
    (h : balancedCharacter hv X z = 0) : X.action z = 0 := by
  let := FinDimModule.braidedCategory hv.isUniversalRMatrix
  let := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
  let := FinDimModule.ribbonCategory hv
  have := isFusionCategory (k := k) (H := H)
  let f : X ⟶ X := ⟨FGModuleCat.ofHom (X.action z), fun h =>
    show X.action z * X.action h = X.action h * X.action z by rw [← map_mul, ← map_mul, hz]⟩
  have hf : X.action z = endScalar k f • LinearMap.id :=
    (congrArg (fun m : X ⟶ X => m.hom.hom.hom) (endScalar_smul_id (k := k) f)).symm
  have hd : qdim k X ≠ 0 :=
    have := simple_unit k (C := FinDimModule k H)
    qdim_ne_zero (k := k) X (id_nonzero _)
  have e : balancedCharacter hv X z = endScalar k f * balancedCharacter hv X 1 := by
    show LinearMap.trace k X (X.action (balancedElement hv * z)) =
      endScalar k f * LinearMap.trace k X (X.action (balancedElement hv * 1))
    rw [map_mul, mul_one, hf]
    show LinearMap.trace k X (X.action (balancedElement hv) ∘ₗ _) = _
    rw [LinearMap.comp_smul, LinearMap.comp_id, map_smul, smul_eq_mul]
  rw [← qdim_eq hv, h] at e
  rw [hf, (mul_eq_zero.1 e.symm).resolve_right hd, zero_smul]

omit [FiniteDimensional k H] [IsSemisimpleRing H] in
/-- The contraction of a combination of balanced characters is central. -/
theorem monodromyContraction_sum_comm {ι : Type*} (s : Finset ι) (c : ι → k)
    (X : ι → FinDimModule k H) (x : H) :
    x * monodromyContraction R (∑ t ∈ s, c t • balancedCharacter hv (X t)) =
      monodromyContraction R (∑ t ∈ s, c t • balancedCharacter hv (X t)) * x := by
  simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun t _ => congrArg _ ?_
  exact (commute_rid_lTensor_monodromy hv.isUniversalRMatrix
    (isAdInvariant_balancedCharacter hv _) x).eq

omit [FiniteDimensional k H] [IsSemisimpleRing H] in
/-- The Hopf link of two modules is a balanced character at the contraction of the other. -/
theorem FinDimModule.hopfLinkScalar_eq_monodromyContraction (X Y : FinDimModule k H) :
    letI := FinDimModule.braidedCategory hv.isUniversalRMatrix
    letI := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
    letI := FinDimModule.ribbonCategory hv
    ∀ [HasScalarEnd_o k (𝟙_ (FinDimModule k H))],
      hopfLinkScalar k X Y =
        balancedCharacter hv X (monodromyContraction R (balancedCharacter hv Y)) := by
  intro _
  rw [hopfLinkScalar_eq hv, apply_drinfeldMap, monodromyContraction_apply]

/-- The module category of a semisimple factorizable ribbon Hopf algebra is modular. -/
theorem IsFactorizable.isModularCategory [IsAlgClosed k] (hR : IsFactorizable R) :
    letI := FinDimModule.braidedCategory hv.isUniversalRMatrix
    letI := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
    letI := FinDimModule.ribbonCategory hv
    IsModularCategory k (FinDimModule k H) := by
  let := FinDimModule.braidedCategory hv.isUniversalRMatrix
  let := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
  let := FinDimModule.ribbonCategory hv
  have := FinDimModule.isFusionCategory (k := k) (H := H)
  refine { isUnit_sMatrix := fun {_} => Matrix.mulVec_injective_iff_isUnit.1 ?_ }
  intro a b hab
  rw [← sub_eq_zero]
  have hc : (sMatrix k (FinDimModule k H)).mulVec (a - b) = 0 := by
    rw [Matrix.mulVec_sub, sub_eq_zero]
    exact hab
  generalize a - b = c at hc ⊢
  set g : Module.Dual k H := ∑ t, c t • balancedCharacter hv (SimpleClass.rep t)
  have hZ : monodromyContraction R g = 0 := by
    refine eq_zero_of_forall_action_eq_zero (k := k) fun s =>
      action_eq_zero_of_balancedCharacter_eq_zero hv (monodromyContraction_sum_comm hv _ _ _) _ ?_
    refine Eq.trans ?_ (congrFun hc s)
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [sMatrix, Matrix.of_apply, hopfLinkScalar_eq_monodromyContraction hv, mul_comm]
  have hg : g = 0 := hR.bijective_monodromyContraction.1 (hZ.trans (map_zero _).symm)
  have hli := linearIndependent_trace_simpleClass (k := k) (H := H)
  refine funext (Fintype.linearIndependent_iff.1 hli c (LinearMap.ext fun x => ?_))
  have h := LinearMap.congr_fun hg (HopfAlgebra.antipode k (balancedElement hv) * x)
  simpa [g, balancedCharacter, ← mul_assoc,
    (isPivotalElement_balancedElement hv).isGroupLikeElem.mul_antipode_cancel] using h

include hv in
/-- A left integral contracts the monodromy to an element that is zero on every simple module
other than the trivial one. -/
theorem IsFactorizable.action_monodromyContraction_eq_zero [IsAlgClosed k] (hR : IsFactorizable R)
    {χ : H →ₗ[k] k} (hχ : IsLeftIntegral χ) (hne : χ ≠ 0) (X : FinDimModule k H) [Simple X]
    (hX : IsEmpty (X ≅ 𝟙_ (FinDimModule k H))) : X.action (monodromyContraction R χ) = 0 := by
  let := rigidCategory (k := k) (H := H) hv.isUniversalRMatrix.antipode_bijective
  have := isFusionCategory (k := k) (H := H)
  have := simple_unit k (C := FinDimModule k H)
  have hneg := hv.apply_inv_ne_zero hχ hR hne
  set Z := monodromyContraction R χ with hZ
  have hint : ∀ h, h * Z = Coalgebra.counit (R := k) h • Z := fun h => by
    obtain ⟨g, rfl⟩ := hR.bijective_monodromyContraction.2 h
    rw [counit_monodromyContraction hR.isUniversalRMatrix]
    simp only [hZ, monodromyContraction_apply]
    rw [← hv.rid_lTensor_monodromy_mem_center hχ hneg]
    have e : ∀ (a : H) (V : H ⊗[k] H),
        a * TensorProduct.rid k H (g.lTensor H V) =
          TensorProduct.rid k H (g.lTensor H ((a ⊗ₜ[k] (1 : H)) * V)) := fun a V => by
      induction V using TensorProduct.induction_on with
      | zero => simp
      | tmul b c => simp
      | add b c hb hc => simp only [mul_add, map_add, hb, hc]
    rw [e, hv.rid_lTensor_monodromy_tmul_one_mul hχ hneg]
    simp
  refine LinearMap.ext fun x => ?_
  by_contra hy
  let f : 𝟙_ (FinDimModule k H) ⟶ X :=
    ⟨FGModuleCat.ofHom (LinearMap.toSpanSingleton k X (X.action Z x)), fun h =>
      LinearMap.ext fun c => by
        show (Coalgebra.counit (R := k) h * c : k) • X.action Z x = X.action h (c • X.action Z x)
        rw [map_smul, ← Module.End.mul_apply (X.action h), ← map_mul, hint, map_smul,
          LinearMap.smul_apply, smul_smul, mul_comm]⟩
  have hf : f ≠ 0 := fun e => hy ((one_smul k _).symm.trans
    (congrArg (fun m : 𝟙_ (FinDimModule k H) ⟶ X => m.hom.hom.hom (1 : k)) e))
  exact hX.false (@asIso _ _ _ _ f (isIso_of_hom_simple hf)).symm

/-- In a semisimple factorizable ribbon Hopf algebra over an algebraically closed field the
dimension of the category of modules is not zero, and a left integral `χ` is `χ(1)` over it times
the sum of the balanced characters of the simple modules times their dimensions. -/
theorem IsFactorizable.leftIntegral_eq_smul_sum_balancedCharacter [IsAlgClosed k]
    (hR : IsFactorizable R) {χ : H →ₗ[k] k} (hχ : IsLeftIntegral χ) (hne : χ ≠ 0) :
    letI := FinDimModule.braidedCategory hv.isUniversalRMatrix
    letI := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
    letI := FinDimModule.ribbonCategory hv
    haveI : IsFusionCategory k (FinDimModule k H) := FinDimModule.isFusionCategory
    haveI : Finite (SimpleClass (FinDimModule k H)) := FinDimModule.finite_simpleClass
    sphericalDim k (FinDimModule k H) ≠ 0 ∧
      χ = (χ 1 / sphericalDim k (FinDimModule k H)) • ∑ t : SimpleClass (FinDimModule k H),
        qdim k t.rep • balancedCharacter hv t.rep := by
  let := FinDimModule.braidedCategory hv.isUniversalRMatrix
  let := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
  let := FinDimModule.ribbonCategory hv
  have := FinDimModule.isFusionCategory (k := k) (H := H)
  have := FinDimModule.finite_simpleClass (k := k) (H := H)
  have := hR.isModularCategory hv
  have := simple_unit k (C := FinDimModule k H)
  have hD : sphericalDim k (FinDimModule k H) ≠ 0 := by
    have h := ((isUnit_sMatrix_iff k).1 (IsModularCategory.isUnit_sMatrix (k := k)
      (C := FinDimModule k H))).1
    rw [sphericalDim]
    convert h using 2
  refine ⟨hD, ?_⟩
  set D := sphericalDim k (FinDimModule k H)
  set g : Module.Dual k H := ∑ t : SimpleClass (FinDimModule k H),
    qdim k t.rep • balancedCharacter hv t.rep
  have hg1 : g 1 = D := by
    simp only [g, LinearMap.sum_apply, LinearMap.smul_apply, ← qdim_eq hv, smul_eq_mul, ← sq]
    show _ = sphericalDim k (FinDimModule k H)
    rw [sphericalDim]
  refine sub_eq_zero.1 (hR.bijective_monodromyContraction.1 ?_)
  rw [map_zero, map_sub, map_smul]
  refine eq_zero_of_forall_action_eq_zero (k := k) fun s => ?_
  rw [map_sub, map_smul, sub_eq_zero]
  by_cases hs : IsEmpty (s.rep ≅ 𝟙_ (FinDimModule k H))
  · rw [hR.action_monodromyContraction_eq_zero hv hχ hne s.rep hs,
      action_eq_zero_of_balancedCharacter_eq_zero hv (monodromyContraction_sum_comm hv _ _ _) s.rep
        ?_, smul_zero]
    rw [← sum_qdim_mul_sMatrix_of_isModular (k := k) s hs]
    simp only [map_sum, map_smul, smul_eq_mul, sMatrix, Matrix.of_apply]
    exact Finset.sum_congr rfl fun t _ => by rw [hopfLinkScalar_eq_monodromyContraction hv]
  · obtain ⟨e⟩ := not_isEmpty_iff.1 hs
    have he : Function.Injective e.hom.hom.hom.hom := Function.HasLeftInverse.injective
      ⟨e.inv.hom.hom.hom, fun y =>
        congrArg (fun m : s.rep ⟶ s.rep => m.hom.hom.hom y) e.hom_inv_id⟩
    refine LinearMap.ext fun x => he ?_
    have hε : ∀ (z : H) (x : s.rep), e.hom.hom.hom.hom (s.rep.action z x) =
        (Coalgebra.counit (R := k) z * e.hom.hom.hom.hom x : k) := fun z x =>
      comm_apply e.hom z x
    show e.hom.hom.hom.hom _ = e.hom.hom.hom.hom _
    rw [LinearMap.smul_apply, map_smul, hε, hε, counit_monodromyContraction hR.isUniversalRMatrix,
      counit_monodromyContraction hR.isUniversalRMatrix, hg1]
    show χ 1 * _ = (χ 1 / D) * (D * _)
    rw [← mul_assoc, div_mul_cancel₀ _ hD]

end Canon

end
