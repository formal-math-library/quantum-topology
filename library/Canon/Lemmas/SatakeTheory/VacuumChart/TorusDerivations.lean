import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.OrbitChart
import Canon.Lemmas.SatakeTheory.VacuumChart.Weights

/-!
# Adjoint rows of weight zero

Let a torsor of a connected reductive group have a reduction to a maximal torus. The Lie algebra of
the torus is its own centraliser. So the derivation of an adjoint row of weight zero restricts to
one of the torsor of the torus.

## Main results

* `SatakeTheory.CoarseFunctor.toForm_eq_zero_of_mem_weightSpace`: tangent vectors fixed by the torus.
* `SatakeTheory.CoarseFunctor.exists_verticalDerivation_of_weight_zero`: adjoint rows of weight zero.
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode IsReductive BorelTorus
  adjointComodule)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H Λ B : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [CommRing B] [Algebra k B] (hG : IsReductive k H)
  {P : BorelTorus k H Λ} {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  {d : Fin n → Fin n → H} (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

include hG in
/-- **Tangent vectors fixed by the torus** are tangent to it. -/
theorem toForm_eq_zero_of_mem_weightSpace {x : PointDerivation k H}
    (hx : x ∈ FDComod.weightSpace P.torus (adjointComodule k H) 0) {a : H} (ha : P.torus a = 0) :
    PointDerivation.toForm k H x a = 0 := by
  have h1 := hG.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
    (ξ := x) fun l ↦ by
      rw [HopfAlgebra.mem_weightSpace_adjointComodule_iff.1 hx l, map_zero, zero_smul]
  rw [HopfAlgebra.range_torusLieHom] at h1
  obtain ⟨y, rfl⟩ := h1
  show PointDerivation.toForm k _ y (P.torus a) = 0
  rw [ha, map_zero]

include hG hd in
/-- Sums of tangent vectors with coefficients in an algebra that are fixed by the torus. -/
theorem sum_toForm_smul_eq_zero {β : Fin n → B}
    (hβ : ∀ i, ∑ l, β l ⊗ₜ[k] P.torus (antipode k (d i l)) = β i ⊗ₜ 1) {a : H}
    (ha : P.torus a = 0) : ∑ l, PointDerivation.toForm k H (b l) a • β l = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun f ↦ ?_
  have h1 : ∑ l, f (β l) • b l ∈ FDComod.weightSpace P.torus (adjointComodule k H) 0 := by
    have h2 (i) : ∑ l, f (β l) • P.torus (d i l) = f (β i) • 1 := by
      have h3 (x : AddMonoidAlgebra k Λ) : antipode k (antipode k x) = x := by
        induction x using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add x y hx hy => rw [map_add, map_add, hx, hy]
        | single χ r => simp
      have h4 := congrArg (fun z ↦ antipode k (TensorProduct.lid k _ (f.rTensor _ z))) (hβ i)
      simpa only [LanglandsSpectral.map_antipode, map_sum, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, map_smul, h3, HopfAlgebra.antipode_one] using h4
    refine FDComod.mem_weightSpace.2 ?_
    show P.torus.toCoalgHom.toLinearMap.lTensor (PointDerivation k H)
      (adjointCoact k H (∑ l, f (β l) • b l)) = (∑ l, f (β l) • b l) ⊗ₜ 1
    simp only [map_sum, map_smul, hd, LinearMap.lTensor_tmul, Finset.smul_sum, sum_tmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [← tmul_smul, ← tmul_sum, smul_tmul]
    exact congrArg _ (h2 i)
  have h2 := toForm_eq_zero_of_mem_weightSpace hG h1 ha
  simpa [map_sum, LinearMap.sum_apply, mul_comm] using h2

include hG in
/-- **Adjoint rows of weight zero come from the torus**: their derivations restrict to vertical
derivations of the torus torsor. -/
theorem exists_verticalDerivation_of_weight_zero {Q : AffineTorsor k H B}
    {V : AffineTorsor k (AddMonoidAlgebra k Λ) B}
    (r : LanglandsSpectral.HomAlong P.torus (AlgHom.id k B) Q V)
    {w : Q.rows fun i j ↦ antipode k (d j i)} (hw : w ∈ weightRows r _ 0) :
    ∃ ε ∈ verticalDerivations V, ∀ a, r.toAlgHom ((adjointDerivation Q hd w).1 a) =
      ε (r.toAlgHom a) := by
  choose β hβ using fun l ↦ V.isTorsor.mem_range_algebraMap (mem_invariants.2 (hw l))
  have h1 (i) : ∑ l, β l ⊗ₜ[k] P.torus (antipode k (d i l)) = β i ⊗ₜ 1 := by
    have := V.isTorsor.faithfullyFlat
    refine Module.Flat.rTensor_preserves_injective_linearMap (M := AddMonoidAlgebra k Λ)
      ((Algebra.linearMap B V).restrictScalars k) (FaithfulSMul.algebraMap_injective B V) ?_
    have h2 := ((IsAlgebraCoaction.mem_equivariantRows _ _).1 (r.comp_mem_rows w.2) i).symm.trans
      (hw i)
    rw [map_sum]
    simpa [hβ, AddMonoidAlgebra.one_def] using h2
  obtain ⟨s, hs⟩ := (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ).toLinearMap
    |>.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 P.torus_surjective)
  replace hs x : P.torus (s x) = x := LinearMap.congr_fun hs x
  let τ : H →ₗ[k] B := formOfRow b β
  have hτ a : τ (s (P.torus a)) = τ a := by
    rw [← sub_eq_zero, ← map_sub]
    exact (formOfRow_apply b β _).trans (sum_toForm_smul_eq_zero hG hd h1 (by
      rw [map_sub, hs, sub_self]))
  let δ : AddMonoidAlgebra k Λ →ₗ[k] V := (Algebra.linearMap B V).restrictScalars k ∘ₗ τ ∘ₗ s
  have hδ1 a : δ (P.torus a) = algebraMap B V (τ a) := congrArg _ (hτ a)
  have hδ : IsAlgebraCoaction.IsPointedDerivation δ := fun x y ↦ by
    rw [← hs x, ← hs y, ← map_mul, hδ1, hδ1, hδ1,
      show τ (s x * s y) = _ from isPointedDerivation_formOfRow b β (s x) (s y), map_add]
    have h2 a : Coalgebra.counit (R := k) (P.torus a) = Coalgebra.counit (R := k) a :=
      CoalgHomClass.counit_comp_apply P.torus a
    have h3 (c : k) (t : B) : algebraMap B V (c • t) = c • algebraMap B V t :=
      map_smul ((Algebra.linearMap B V).restrictScalars k) c t
    rw [h2, h2, h3, h3]
  let ε := V.isAlgebraCoaction.derivationOfForm V.isTorsor.isInvariantOver δ hδ
  refine ⟨(ε : V →ₗ[B] V).restrictScalars k, ⟨fun a c ↦ ε.leibniz a c, ?_, fun x ↦ ?_⟩, fun a ↦ ?_⟩
  · refine LinearMap.ext fun v ↦ ?_
    obtain ⟨t, ht⟩ := exists_sum_weightPart V.coaction v
    rw [← ht t subset_rfl, map_sum, map_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    set x := weightPart V.coaction χ v
    have hx : V.coaction.coact x = x ⊗ₜ AddMonoidAlgebra.single χ 1 := coact_weightPart _ _ _
    have h2 : ε x = τ (s (AddMonoidAlgebra.single χ 1)) • x := by
      show IsAlgebraCoaction.formPairing δ (V.coaction.coact x) = _
      rw [hx, IsAlgebraCoaction.formPairing_tmul, Algebra.smul_def, mul_comm]
      rfl
    have h3 : ε x ∈ torusWeight V χ := h2 ▸ Submodule.smul_mem _ _ hx
    refine Eq.trans ?_ (h3 : V.coaction.coact (ε x) = _).symm
    rw [LinearMap.comp_apply, hx]
    rfl
  · exact (ε.map_algebraMap x).trans (map_zero _).symm
  · rw [adjointDerivation_apply]
    refine Eq.trans ?_ (congrArg (IsAlgebraCoaction.formPairing δ) (r.coact_apply a)).symm
    induction Q.coaction.coact a with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x h =>
      simp only [IsAlgebraCoaction.formPairing_tmul, map_mul, Algebra.TensorProduct.map_tmul]
      refine congrArg _ (Eq.trans ?_ (hδ1 h).symm)
      simp only [τ, formOfRow_apply, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, ← hβ l]
      exact (map_smul ((Algebra.linearMap B V).restrictScalars k) _ _).symm

end SatakeTheory.CoarseFunctor
