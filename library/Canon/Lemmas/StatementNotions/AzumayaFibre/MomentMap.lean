/-
The moment map of the small quantum group over representations of the closed surface.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.BoundaryCommutation
import Canon.Lemmas.Hopf.DrinfeldMapTrace
import Canon.Lemmas.ShortProofs.CharacterVariety.FactorisablePair
import Canon.Lemmas.StatementNotions.AzumayaFibre.FusionMap
import Canon.Lemmas.StatementNotions.SmallHopf.Criterion
import Canon.Lemmas.StatementNotions.TwistedTrace.LoopReflection

/-!
# The moment map of the small quantum group

Over a representation of the closed surface the boundary matrices of the moduli algebra are the
values of an algebra map of the small quantum group, and the matrices of all loops are invariant.

## Main results

* `StatementNotions.SmallHopf.commute_map_comul`: what commutes with the monodromy is invariant.
* `StatementNotions.SmallHopf.exists_smallMomentMap`: the moment map.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ShortProofs ShortProofs.CharacterVariety.Model ClassicalCharacterVariety

noncomputable section

namespace StatementNotions.SmallHopf

section Hopf

open Hopf

variable {k H B : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Ring B] [Algebra k B] {P W : Type*}
  [AddCommGroup P] [Module k P] [Module.Finite k P] [AddCommGroup W] [Module k W]
  [Module.Finite k W]

/-- What commutes with the values of a linear map on the monodromy commutes with all values. -/
theorem commute_of_lTensor [Module.Finite k H] {R : H ⊗[k] H} (hR : IsFactorizable k R)
    (F : H →ₗ[k] B) {X : B}
    (h : Commute (1 ⊗ₜ X) (F.lTensor H (TensorProduct.comm k H H R * R))) (x : H) :
    Commute X (F x) := by
  obtain ⟨b, b', hb⟩ := (isFactorizable_iff_exists_basis (Module.finBasis k H)
    hR.toIsUniversalRMatrix).1 hR
  have h1 := h.eq
  simp only [hb, map_sum, LinearMap.lTensor_tmul, Finset.mul_sum, Finset.sum_mul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at h1
  refine LinearMap.congr_fun (f := LinearMap.mulLeft k X ∘ₗ F) (g := LinearMap.mulRight k X ∘ₗ F)
    (b'.ext fun i => ?_) x
  have h2 := congrArg (fun z => equivFinsuppOfBasisLeft b z i) h1
  simpa [equivFinsuppOfBasisLeft_apply_tmul_apply, Finsupp.single_apply] using h2

/-- **What commutes with the monodromy** on a faithful representation commutes with coproducts. -/
theorem commute_map_comul [Module.Finite k H] {R : H ⊗[k] H} (hR : IsFactorizable k R)
    {ρ : H →ₐ[k] Module.End k P} (hρ : Function.Injective ρ) (σ : H →ₐ[k] Module.End k W)
    (φ : H →ₐ[k] B) {X : Module.End k W ⊗[k] B}
    (h : Commute (rightFactor P X) (pairRep ρ σ (TensorProduct.comm k H H R) ⊗ₜ 1 *
      leftFactor W (Algebra.TensorProduct.map ρ φ (TensorProduct.comm k H H R * R)) *
        pairRep ρ σ R ⊗ₜ 1)) (x : H) :
    Commute X (Algebra.TensorProduct.map σ φ (Coalgebra.comul x)) := by
  let τ := pairRep ρ (AlgHom.id k (Module.End k W))
  have hτ : Function.Injective (Algebra.TensorProduct.map τ (AlgHom.id k B)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := B) τ.toLinearMap
      (pairRep_injective hρ fun _ _ h => h)
  let J : H ⊗[k] (Module.End k W ⊗[k] B) →ₐ[k] Module.End k (P ⊗[k] W) ⊗[k] B :=
    (Algebra.TensorProduct.map τ (AlgHom.id k B)).comp
      (Algebra.TensorProduct.assoc k k k H (Module.End k W) B).symm.toAlgHom
  have hJ : Function.Injective J :=
    hτ.comp (Algebra.TensorProduct.assoc k k k H (Module.End k W) B).symm.injective
  have h1 (Y) : J (1 ⊗ₜ Y) = rightFactor P Y := by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy]
    | tmul w c =>
      refine congrArg (· ⊗ₜ[k] c) (TensorProduct.ext' fun u v => ?_)
      exact congrArg (· ⊗ₜ[k] w v) (LinearMap.congr_fun (map_one ρ) u)
  let Ψ : (H ⊗[k] H) ⊗[k] H →ₐ[k] Module.End k (P ⊗[k] W) ⊗[k] B :=
    Algebra.TensorProduct.map (pairRep ρ σ) φ
  have h2 (Y : H ⊗[k] H) : Ψ (leg13 k Y) = leftFactor W (Algebra.TensorProduct.map ρ φ Y) := by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul w c =>
      refine congrArg (· ⊗ₜ[k] φ c) (TensorProduct.ext' fun u v => ?_)
      exact congrArg (ρ w u ⊗ₜ[k] ·) (LinearMap.congr_fun (map_one σ) v)
  have h3 (Y : H ⊗[k] H) : Ψ (comulSnd k H Y) = J (((Algebra.TensorProduct.map σ φ).toLinearMap ∘ₗ
      Coalgebra.comul).lTensor H Y) := by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul w c =>
      rw [comulSnd_apply, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply]
      generalize Coalgebra.comul (R := k) c = Z
      induction Z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
      | tmul x y => rfl
  have h4 (Y : H ⊗[k] H) : Ψ (leg12 k Y) = pairRep ρ σ Y ⊗ₜ 1 :=
    congrArg (pairRep ρ σ Y ⊗ₜ[k] ·) (map_one φ)
  rw [← h1, ← h2, ← h4, ← h4, ← map_mul, ← map_mul,
    ← hR.toIsUniversalRMatrix.comulSnd_monodromy, h3] at h
  exact commute_of_lTensor hR _ (hJ ((map_mul J _ _).trans (h.eq.trans (map_mul J _ _).symm))) x

end Hopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} [hq : Fact (G.IsFrobeniusOrder q)]
  {g : ℕ} {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}
  {B : Type*} [Ring B] [Algebra ℂ B] (π : moduliAlgebra D g →ₐ[ℂ] B)

omit hq in
/-- A tensor that acts trivially on the unit object has counit one. -/
theorem counit_rTensor_eq_one {m : SmallHopf G q ⊗[ℂ] B}
    (hm : Algebra.TensorProduct.map (rep (𝟙_ (FreeLusztigRep G ℂ q))) (AlgHom.id ℂ B) m = 1) :
    TensorProduct.lid ℂ B ((Coalgebra.counit (R := ℂ) (A := SmallHopf G q)).rTensor B m) = 1 := by
  have h := entriesOf_map_rep (rep (𝟙_ (FreeLusztigRep G ℂ q))) m (LinearMap.applyₗ (1 : ℂ))
  rw [hm] at h
  refine Eq.trans (congrArg (fun t : SmallHopf G q →ₗ[ℂ] ℂ => TensorProduct.lid ℂ B
    (t.rTensor B m)) ?_) (h.symm.trans ((entriesOf_tmul _ _ _).trans (one_smul ℂ 1)))
  refine LinearMap.ext fun h => Eq.symm ?_
  exact (rep_apply_of_mem_smallInvariants (V := 𝟙_ (FreeLusztigRep G ℂ q)) (v := (1 : ℂ))
    (fun a ha => SmallImage.trivial_rho_eq ha 1) h).trans
      (mul_one (Coalgebra.counit (R := ℂ) h))

/-- **The moment map of the small quantum group** over representations of the closed surface. -/
theorem exists_smallMomentMap (hD : IsFactorisableBraiding D) (hFr : IsFrobeniusMap D g Fr)
    (hπ : ∀ j ∈ relationIdeal (ClassicalFunctions G) g, π (Fr j) = 0)
    {R : SmallHopf G q ⊗[ℂ] SmallHopf G q} (hF : Hopf.IsFactorizable ℂ R)
    (hR : ∀ V W : FreeLusztigRep G ℂ q, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map (rep V) (rep W) R) = rMatrix D V W) :
    ∃ φ : SmallHopf G q →ₐ[ℂ] B,
      (∀ V : FreeLusztigRep G ℂ q,
        Algebra.TensorProduct.map (rep V) φ (TensorProduct.comm ℂ _ _ R * R) =
          Algebra.TensorProduct.map (AlgHom.id ℂ _) π (momentMatrix D g V)) ∧
      ∀ (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) (h : SmallHopf G q),
        Commute (Algebra.TensorProduct.map (AlgHom.id ℂ _) π (loopMatrix D g l V))
          (Algebra.TensorProduct.map (rep V) φ (Coalgebra.comul h)) := by
  have hb := hD.bicharacter_nsmul_left hq.1
  have hX := FurtherNotions.ModuliAlgebra.isLoopFamily_onEntries π
    (FurtherTheory.CharacterVariety.isLoopFamily_momentMatrix D g)
  obtain ⟨m, hm⟩ := exists_forall_map_rep_eq _ hX.natural fun F _ V =>
    tensorValue_pullFree_eq hb hX F (map_momentMatrix_pullFree_eq_one hFr hb π hπ F) V
  obtain ⟨P, hP⟩ := exists_injective_rep hq.1
  obtain ⟨φ, hφ⟩ := exists_algHom_of_fusion hF (fusion_of_matrices hP (R := R) (m := m) (by
    rw [hR, hm, ← rep_tensorObj]
    exact (congrArg (Slot.sc B (rMatrix D P P) * ·) (hm (P ⊗ P))).trans (hX.fusion P P)))
      (counit_rTensor_eq_one ((hm _).trans hX.unit))
  have h1 (V : FreeLusztigRep G ℂ q) :
      Algebra.TensorProduct.map (rep V) φ (TensorProduct.comm ℂ _ _ R * R) =
        Algebra.TensorProduct.map (AlgHom.id ℂ _) π (momentMatrix D g V) := by
    rw [← hm V, ← hφ]
    generalize TensorProduct.comm ℂ _ _ R * R = T
    induction T using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => rfl
  refine ⟨φ, h1, fun l V h => commute_map_comul hF hP _ _ ?_ h⟩
  rw [h1, TwistedTrace.pairRep_comm_eq_rMatrixOp (hR V P), show pairRep _ _ R = _ from hR P V]
  exact commute_rightFactor_loopMatrix π P V l

end StatementNotions.SmallHopf

end
