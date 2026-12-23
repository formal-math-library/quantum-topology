/-
The action of the small quantum group and linear maps on the entries of a loop.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.PointFunctional

/-!
# The small quantum group and point functionals

* `StatementNotions.SmallHopf.IsPointFunctional.comp_act`: point functionals stay so after the action
  of the small quantum group.
* `StatementNotions.SmallHopf.IsAverage.apply_act`: averages are invariant.
-/

open Coalgebra TensorProduct QuantumGroup ChainFactorization
open AffineGroup ChainFactorization.ClassicalCharacterVariety
open ChainFactorization.IsFrobeniusMap (pullFree)
open FurtherTheory.CharacterVariety ShortProofs.CharacterVariety.Model
open ShortProofs.CharacterVariety.Vacuum (loopEntries entrySpan_le_loopEntries)

noncomputable section

namespace StatementNotions.SmallHopf

section Integrals

variable {k H V : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]
  (ρ : H →ₐ[k] Module.End k V) {t : H} (h : H) (e : Module.End k V)

private theorem sum_antipode_smul (y : Module.End k V) :
    ∑ i ∈ (ℛ k h).index, ρ (HopfAlgebra.antipode k ((ℛ k h).left i)) *
      (counit (R := k) ((ℛ k h).right i) • y) = ρ (HopfAlgebra.antipode k h) * y := by
  have h1 : ∑ i ∈ (ℛ k h).index, counit (R := k) ((ℛ k h).right i) • (ℛ k h).left i = h := by
    have h2 := congr(TensorProduct.rid k H $(Coalgebra.sum_tmul_counit_eq (R := k) (ℛ k h)))
    simpa [-Coalgebra.sum_tmul_counit_eq, map_sum] using h2
  conv_rhs => rw [← h1]
  simp only [map_sum, map_smul, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

/-- The conjugation, times a left integral. -/
private theorem conjMap_mul_integral (ht : Hopf.IsLeftIntegral k t) :
    conjMap ρ h e * ρ t = ρ (HopfAlgebra.antipode k h) * (e * ρ t) := by
  rw [conjMap_apply ρ _ _ _ (ℛ k h).eq, Finset.sum_mul, ← sum_antipode_smul]
  simp only [mul_assoc, ← map_mul, ht _, map_smul, mul_smul_comm]

/-- The conjugation of a map times a right integral. -/
private theorem conjMap_apply_mul_integral (ht : Hopf.IsRightIntegral k t) :
    conjMap ρ h (e * ρ t) = ρ (HopfAlgebra.antipode k h) * (e * ρ t) := by
  rw [conjMap_apply ρ _ _ _ (ℛ k h).eq, ← sum_antipode_smul]
  simp only [mul_assoc, ← map_mul, ht _, map_smul, mul_smul_comm]

end Integrals

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The coproduct of an element of the small quantum group, in the whole one. -/
theorem sum_coe_tmul_coe (a : G.smallSubalgebra q) :
    ∑ i ∈ (ℛ ℂ a).index, ((ℛ ℂ a).left i : RestrictedUq G.latticeDatum ℂ q) ⊗ₜ[ℂ]
      ((ℛ ℂ a).right i : RestrictedUq G.latticeDatum ℂ q) =
        comul (a : RestrictedUq G.latticeDatum ℂ q) := by
  have h : (G.smallSubalgebra q).tensorVal (K := ℂ) (comul a) =
      comul (a : RestrictedUq G.latticeDatum ℂ q) :=
    (G.smallSubalgebra q).tensorVal_comulOfFractionRing _ a
  rw [← h, ← (ℛ ℂ a).eq, map_sum]
  rfl

variable {D : RibbonDatum G ℂ q} {g : ℕ}
  {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}
  [hq : Fact (G.IsFrobeniusOrder q)]

omit hq in
/-- The conjugation by an element of the small quantum group. -/
theorem conjMap_coe (V : FreeLusztigRep G ℂ q) (a : G.smallSubalgebra q) :
    conjMap V.obj.ρ (a : RestrictedUq G.latticeDatum ℂ q) =
      conjMap (rep V) (Ideal.Quotient.mk _ a) := by
  refine LinearMap.ext fun M => ?_
  have h : ∑ i ∈ (ℛ ℂ a).index, (Ideal.Quotient.mk (kernel G q) ((ℛ ℂ a).left i)) ⊗ₜ[ℂ]
      (Ideal.Quotient.mk (kernel G q) ((ℛ ℂ a).right i)) = comul (Ideal.Quotient.mk _ a) := by
    change _ = TensorProduct.map (Ideal.Quotient.mkₐ ℂ (kernel G q)).toLinearMap
      (Ideal.Quotient.mkₐ ℂ (kernel G q)).toLinearMap (comul a)
    rw [← (ℛ ℂ a).eq, map_sum]
    rfl
  rw [conjMap_apply _ _ _ _ (sum_coe_tmul_coe a), conjMap_apply (rep V) _ _ _ h]
  rfl

/-- The small quantum group acts on the functions of the points by the counit. -/
theorem act_coe_map (hFr : IsFrobeniusMap D g Fr) (a : G.smallSubalgebra q) (s : Loops g)
    (h : ClassicalFunctions G) :
    (moduliAlgebra.action D g).act (a : RestrictedUq G.latticeDatum ℂ q)
        (Fr ((invertedPoint G g s).hom h)) =
      counit (R := ℂ) a • Fr ((invertedPoint G g s).hom h) := by
  obtain ⟨κ, b, hb⟩ := exists_basis_coeff G
  suffices h1 : (moduliAlgebra.action D g).act (a : RestrictedUq G.latticeDatum ℂ q) ∘ₗ
      Fr.toLinearMap ∘ₗ (invertedPoint G g s).hom.toLinearMap =
        counit (R := ℂ) a • Fr.toLinearMap ∘ₗ (invertedPoint G g s).hom.toLinearMap from
    LinearMap.congr_fun h1 h
  refine b.ext fun i => ?_
  obtain ⟨V, hV, v, φ, hi⟩ := hb i
  have h2 : Fr ((invertedPoint G g s).hom (ClassicalFunctions.coeff V v φ)) =
      entriesOf (loopMatrix D g (placeLoop s) (pullFree hq.1 V))
        (φ ∘ₗ LinearMap.applyₗ (R := ℂ) v) := by
    rw [← map_invertSecond_coeff hq.1 hFr V v φ s, ← map_invertSecond]
    rfl
  have h3 (M : Module.End ℂ (pullFree hq.1 V).obj.V) :
      conjMap (pullFree hq.1 V).obj.ρ (a : RestrictedUq G.latticeDatum ℂ q) M =
        counit (R := ℂ) a • M := by
    have h4 (x : SmallHopf G q) : rep (pullFree hq.1 V) x = counit (R := ℂ) x • 1 :=
      LinearMap.ext fun v => rep_apply_of_mem_smallInvariants
        ((IsFrobeniusMap.smallInvariants_pullFree hq.1 V).ge Submodule.mem_top) x
    rw [conjMap_coe, conjMap_apply _ _ _ _ (ℛ ℂ _).eq]
    simp only [mul_assoc]
    have h5 (x : SmallHopf G q) : M * rep (pullFree hq.1 V) x = rep (pullFree hq.1 V) x * M := by
      rw [h4, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]
    simp only [h5, ← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]
    rw [HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rfl
  rw [hi]
  change (moduliAlgebra.action D g).act _ (Fr ((invertedPoint G g s).hom _)) =
    counit (R := ℂ) a • Fr ((invertedPoint G g s).hom _)
  rw [h2, act_entriesOf_loopMatrix, ← map_smul]
  congr 1
  refine LinearMap.ext fun M => ?_
  rw [coadjointAction_apply, h3, map_smul]
  rfl

omit hq in
/-- The quantum group keeps the entries of a loop. -/
theorem act_mem_loopEntries (a : RestrictedUq G.latticeDatum ℂ q) {l : SurfaceLoop g}
    {x : moduliAlgebra D g} (hx : x ∈ loopEntries D g l) :
    (moduliAlgebra.action D g).act a x ∈ loopEntries D g l := by
  induction hx using Submodule.iSup_induction' with
  | mem W x hx =>
    obtain ⟨ξ, rfl⟩ := hx
    rw [act_entriesOf_loopMatrix]
    exact entrySpan_le_loopEntries l W ⟨_, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy

omit hq in
/-- The action of the small quantum group on a product. -/
theorem act_coe_mul (a : G.smallSubalgebra q) (x y : moduliAlgebra D g) :
    (moduliAlgebra.action D g).act (a : RestrictedUq _ ℂ q) (x * y) = ∑ i ∈ (ℛ ℂ a).index,
      (moduliAlgebra.action D g).act ((ℛ ℂ a).left i : RestrictedUq _ ℂ q) x *
        (moduliAlgebra.action D g).act ((ℛ ℂ a).right i : RestrictedUq _ ℂ q) y := by
  rw [(moduliAlgebra.action D g).act_mul, ← sum_coe_tmul_coe]
  simp only [TensorProduct.sum_tmul, map_sum, TensorProduct.tensorTensorTensorComm_tmul,
    TensorProduct.map_tmul, TensorProduct.lift.tmul, AlgHom.toLinearMap_apply,
    LinearMap.mul'_apply]

omit hq in
/-- The action of the small quantum group after the counit. -/
theorem sum_counit_smul_act_coe (a : G.smallSubalgebra q) (x : moduliAlgebra D g) :
    ∑ i ∈ (ℛ ℂ a).index, counit (R := ℂ) ((ℛ ℂ a).left i) •
      (moduliAlgebra.action D g).act ((ℛ ℂ a).right i : RestrictedUq _ ℂ q) x =
        (moduliAlgebra.action D g).act (a : RestrictedUq _ ℂ q) x := by
  have h : ∑ i ∈ (ℛ ℂ a).index, counit (R := ℂ) ((ℛ ℂ a).left i) •
      ((ℛ ℂ a).right i : RestrictedUq G.latticeDatum ℂ q) = a := by
    have h1 := congr(((TensorProduct.lid ℂ _ $(Coalgebra.sum_counit_tmul_eq (R := ℂ) (ℛ ℂ a)) :
      G.smallSubalgebra q) : RestrictedUq G.latticeDatum ℂ q))
    simpa [-Coalgebra.sum_counit_tmul_eq, map_sum] using h1
  conv_rhs => rw [← h]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

/-- **Point functionals after the action of the small quantum group.** -/
theorem IsPointFunctional.comp_act (hFr : IsFrobeniusMap D g Fr) {s : Loops g}
    {ψ : moduliAlgebra D g →ₗ[ℂ] ClassicalFunctions G} (hψ : IsPointFunctional Fr s ψ)
    (a : G.smallSubalgebra q) :
    IsPointFunctional Fr s (ψ ∘ₗ (moduliAlgebra.action D g).act (a : RestrictedUq _ ℂ q)) := by
  intro h x hx
  have h1 : (moduliAlgebra.action D g).act (a : RestrictedUq _ ℂ q)
      (Fr ((invertedPoint G g s).hom h) * x) = Fr ((invertedPoint G g s).hom h) *
        (moduliAlgebra.action D g).act (a : RestrictedUq _ ℂ q) x := by
    rw [act_coe_mul, ← sum_counit_smul_act_coe]
    simp only [act_coe_map hFr, smul_mul_assoc, Finset.mul_sum, mul_smul_comm]
  rw [LinearMap.comp_apply, h1, hψ _ _ (act_mem_loopEntries _ hx), LinearMap.comp_apply]

omit hq in
/-- A function is determined by its value at a point of the surface. -/
private theorem injective_invertedPoint (s : Loops g) :
    Function.Injective (invertedPoint G g s).hom := by
  let e : Points ℂ (ClassicalFunctions G) (ClassicalFunctions G) := .of (AlgHom.id ℂ _)
  have h : Points.map (framedLift (Sum.elim (fun _ => e) fun _ => e⁻¹)) (invertedPoint G g s) =
      e := by
    rcases s with n | n
    · exact map_framedLift_universalPoint _ _
    · simp only [invertedPoint, Sum.elim_inr, map_inv, map_framedLift_universalPoint, inv_inv]
  exact Function.LeftInverse.injective (g := framedLift (Sum.elim (fun _ => e) fun _ => e⁻¹))
    fun x => AlgHom.congr_fun (congrArg Points.hom h) x

/-- **Averages are invariant** under the small quantum group. -/
theorem IsAverage.apply_act (hFr : IsFrobeniusMap D g Fr) {t : SmallHopf G q}
    (hl : Hopf.IsLeftIntegral ℂ t) (hr : Hopf.IsRightIntegral ℂ t) {s : Loops g}
    {ψ : moduliAlgebra D g →ₗ[ℂ] ClassicalFunctions G} (hψ : IsAverage Fr t s ψ)
    (a : G.smallSubalgebra q) {x : moduliAlgebra D g} (hx : x ∈ loopEntries D g (placeLoop s)) :
    ψ ((moduliAlgebra.action D g).act (a : RestrictedUq _ ℂ q) x) =
      counit (R := ℂ) a • ψ x := by
  induction hx using Submodule.iSup_induction' with
  | mem W x hx =>
    obtain ⟨ξ, rfl⟩ := hx
    refine injective_invertedPoint s (injective_of_isFrobeniusMap hFr ?_)
    rw [act_entriesOf_loopMatrix, hψ, map_smul, map_smul, hψ]
    have h1 (X : Module.End ℂ W.obj.V ⊗[ℂ] moduliAlgebra D g) :
        (conjMap W.obj.ρ (a : RestrictedUq _ ℂ q)).rTensor _ X * (rep W t ⊗ₜ[ℂ] 1) =
          (conjMap W.obj.ρ (a : RestrictedUq _ ℂ q)).rTensor _ (X * (rep W t ⊗ₜ[ℂ] 1)) := by
      rw [conjMap_coe]
      induction X using TensorProduct.induction_on with
      | zero => simp
      | tmul e b => simp [conjMap_mul_integral _ _ _ hl, conjMap_apply_mul_integral _ _ _ hr]
      | add x y hx hy => simp only [map_add, add_mul, hx, hy]
    have h2 (X : Module.End ℂ W.obj.V ⊗[ℂ] moduliAlgebra D g) :
        ((moduliAlgebra.action D g).act (a : RestrictedUq _ ℂ q)).lTensor _ X *
            (rep W t ⊗ₜ[ℂ] 1) =
          ((moduliAlgebra.action D g).act (a : RestrictedUq _ ℂ q)).lTensor _
            (X * (rep W t ⊗ₜ[ℂ] 1)) := by
      induction X using TensorProduct.induction_on with
      | zero => simp
      | tmul e b => simp
      | add x y hx hy => simp only [map_add, add_mul, hx, hy]
    have h3 (X : Module.End ℂ W.obj.V ⊗[ℂ] moduliAlgebra D g) :
        entriesOf X (coadjointAction W.obj.ρ (a : RestrictedUq _ ℂ q) ξ) =
          entriesOf ((conjMap W.obj.ρ (a : RestrictedUq _ ℂ q)).rTensor _ X) ξ := by
      induction X using TensorProduct.induction_on with
      | zero => simp
      | tmul e b => simp [entriesOf_tmul, coadjointAction_apply]
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    have h4 (X : Module.End ℂ W.obj.V ⊗[ℂ] moduliAlgebra D g) :
        entriesOf (((moduliAlgebra.action D g).act (a : RestrictedUq _ ℂ q)).lTensor _ X) ξ =
          (moduliAlgebra.action D g).act (a : RestrictedUq _ ℂ q) (entriesOf X ξ) := by
      induction X using TensorProduct.induction_on with
      | zero => simp
      | tmul e b => simp [entriesOf_tmul]
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    rw [h3, ← h1, ← isInvariantMatrix_loopMatrix, h2, h4, ← hψ, act_coe_map hFr]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, smul_add, hx, hy]

end StatementNotions.SmallHopf
