import Canon.ClassicalLanglands.BunBorel
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.SatakeTheory.VacuumChart.RegularReduction
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightLine

/-!
# Rows of weights in the Lie algebra of a reduction

Let a torsor have a reduction to a Borel subgroup that contains a reduction to its torus. The
derivations of adjoint rows whose weights belong to the Borel subgroup preserve the reduction.

## Main result

* `SatakeTheory.CoarseFunctor.exists_verticalDerivation_of_mem_weightRows`
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor BorelTorus PointDerivation adjointCoact adjointComodule antipode
  IsReductive)
open LanglandsSpectral (HomAlong)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H Λ B : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [CommRing B] [Algebra k B] (hG : IsReductive k H) {Q : BorelTorus k H Λ}
  {T : AffineTorsor k H B} {Z : AffineTorsor k (H ⧸ Q.borel) B}
  {U : AffineTorsor k (AddMonoidAlgebra k Λ) B} (r : HomAlong Q.torus (AlgHom.id k B) T U)
  (q : HomAlong (Bialgebra.Quotient.mkBialgHom Q.borel) (AlgHom.id k B) T Z) (s : Z →ₐ[k] U)
  (hs : ∀ a, s (q.toAlgHom a) = r.toAlgHom a) {n : ℕ}
  {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

include hG in
/-- The weight spaces of the torus and of the roots of a Borel subgroup lie in its Lie algebra. -/
theorem weightSpace_le_borelLie {α : Λ} (hα : α = 0 ∨ α ∈ Q.positiveRoots) :
    FDComod.weightSpace Q.torus (adjointComodule k H) α ≤ Q.borelLie := by
  obtain ⟨ι, _, R, F, β, hβ, -⟩ := Q.exists_rootDecomposition hG
  rw [F.borelLie_eq hβ]
  rcases hα with rfl | hα
  · rw [F.weightSpace_zero]
    rintro _ ⟨l, rfl⟩
    exact F.torusLie_mem_borelSubalgebra β l
  · rw [F.positiveRoots_eq hβ] at hα
    obtain ⟨i, hi, rfl⟩ := hα
    rw [F.weightSpace_root]
    exact (Submodule.span_singleton_le_iff_mem (M := PointDerivation k H) _ _).2
      ((F.rootVec_mem_borelSubalgebra_iff β).2 hi)

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
include hd in
/-- The combinations of tangent vectors with the coordinates of a row of a weight. -/
theorem sum_smul_mem_weightSpace {ψ : Λ} {v : T.rows fun i j ↦ antipode k (d j i)}
    (hv : v ∈ weightRows r _ ψ) (y : U →ₗ[k] k) :
    ∑ j, y (r.toAlgHom ((v : Fin n → T) j)) • b j ∈
      FDComod.weightSpace Q.torus (adjointComodule k H) (-ψ) := by
  have h (i : Fin n) : ∑ j, y (r.toAlgHom ((v : Fin n → T) j)) • Q.torus (d i j) =
      y (r.toAlgHom ((v : Fin n → T) i)) • AddMonoidAlgebra.single (-ψ) 1 := by
    have h := congrArg (fun z ↦ TensorProduct.lid k _ (TensorProduct.map y (antipode k) z))
      ((IsWeightLine.coact_toAlgHom r v i).symm.trans (hv i))
    have hS (a : AddMonoidAlgebra k Λ) : antipode k (antipode k a) = a := by
      induction a using AddMonoidAlgebra.induction_linear <;>
        simp_all [AddMonoidAlgebra.antipode_single]
    simpa [AddMonoidAlgebra.antipode_single, hS] using h
  refine FDComod.mem_weightSpace.2 ?_
  show LinearMap.lTensor (PointDerivation k H) (Q.torus : H →ₗ[k] AddMonoidAlgebra k Λ)
    (adjointCoact k H (∑ j, y (r.toAlgHom ((v : Fin n → T) j)) • b j)) =
      (∑ j, y (r.toAlgHom ((v : Fin n → T) j)) • b j) ⊗ₜ AddMonoidAlgebra.single (-ψ) 1
  rw [map_sum, map_sum, sum_tmul]
  simp only [map_smul, hd, map_sum, LinearMap.lTensor_tmul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [← tmul_smul, ← tmul_sum, smul_tmul]
  exact congrArg _ (h i)

include hG hd in
/-- Rows of weights in the Lie algebra of a Borel subgroup are tangent to it. -/
theorem sum_toForm_smul_eq_zero_of_mem_borel {ψ : Λ} (hψ : ψ = 0 ∨ -ψ ∈ Q.positiveRoots)
    {v : T.rows fun i j ↦ antipode k (d j i)} (hv : v ∈ weightRows r _ ψ) {f : H}
    (hf : f ∈ Q.borel) :
    ∑ j, PointDerivation.toForm k H (b j) f • r.toAlgHom ((v : Fin n → T) j) = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun y ↦ ?_
  have h := Q.mem_borelLie.1 (weightSpace_le_borelLie hG (hψ.imp_left neg_eq_zero.2)
    (sum_smul_mem_weightSpace r hd hv y)) f hf
  simpa [map_sum, LinearMap.sum_apply, mul_comm] using h

include hG hs in
/-- **Rows of weights in the Lie algebra of a Borel subgroup** preserve a reduction to it that
contains the reduction to the torus. -/
theorem exists_verticalDerivation_of_mem_weightRows {ψ : Λ} (hψ : ψ = 0 ∨ -ψ ∈ Q.positiveRoots)
    {v : T.rows fun i j ↦ antipode k (d j i)} (hv : v ∈ weightRows r _ ψ) :
    ∃ η ∈ verticalDerivations Z, ∀ a,
      q.toAlgHom ((adjointDerivation T hd v).1 a) = η (q.toAlgHom a) := by
  have hq := q.surjective Ideal.Quotient.mk_surjective
  let s' : HomAlong Q.torusRestriction (AlgHom.id k B) Z U :=
    { toAlgHom := s
      coact_apply := fun z ↦ by
        obtain ⟨a, rfl⟩ := hq z
        rw [hs, r.coact_apply, q.coact_apply]
        induction T.coaction.coact a with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul x f => 
          simp only [Algebra.TensorProduct.map_tmul, ← hs]
          rfl
      map_algebraMap := fun t ↦ by
        rw [← r.map_algebraMap, ← hs, q.map_algebraMap]
        rfl }
  let D := (adjointDerivation T hd v).1
  have hD := (adjointDerivation T hd v).2
  let τ : H →ₗ[k] U := formOfRow b (r.toAlgHom ∘ (v : Fin n → T))
  let δ : H ⧸ Q.borel →ₗ[k] U := (Q.borel.restrictScalars k).liftQ τ fun f hf ↦
    (formOfRow_apply b _ f).trans (sum_toForm_smul_eq_zero_of_mem_borel hG r hd hψ hv hf)
  let g : Z →ₗ[k] U := IsAlgebraCoaction.formPairing δ ∘ₗ s'.toAlgHom.toLinearMap.rTensor _ ∘ₗ
    Z.coaction.coact
  have hg a : g (q.toAlgHom a) = r.toAlgHom (D a) := by
    show IsAlgebraCoaction.formPairing δ (s'.toAlgHom.toLinearMap.rTensor _
      (Z.coaction.coact (q.toAlgHom a))) = r.toAlgHom ((adjointDerivation T hd v).1 a)
    rw [q.coact_apply, adjointDerivation_apply]
    induction T.coaction.coact a with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x f =>
      rw [IsAlgebraCoaction.formPairing_tmul, map_mul, ← hs x]
      refine congrArg _ ((formOfRow_apply b _ f).trans ?_)
      simp [formOfRow_apply]
  have hc a : Z.coaction.coact (q.toAlgHom (D a)) = TensorProduct.map (q.toAlgHom.toLinearMap ∘ₗ D)
      (Ideal.Quotient.mkₐ k Q.borel).toLinearMap (T.coaction.coact a) := by
    rw [q.coact_apply, ← hD.isEquivariant.apply]
    induction T.coaction.coact a with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x f => rfl
  have hker a (ha : q.toAlgHom a = 0) : q.toAlgHom (D a) = 0 := by
    refine s'.injective_shearHom ?_
    have h := congrArg (g.rTensor _) ((q.coact_apply a).symm.trans (by rw [ha, map_zero]))
    rw [s'.shearHom_apply, map_zero, hc, ← map_zero (g.rTensor _), ← h]
    induction T.coaction.coact a with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x f => exact congrArg (· ⊗ₜ _) ((hs _).trans (hg x).symm)
  obtain ⟨σ, hσ⟩ := q.toAlgHom.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hq)
  have hη a : q.toAlgHom (D (σ (q.toAlgHom a))) = q.toAlgHom (D a) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    refine hker _ ?_
    rw [map_sub, sub_eq_zero]
    exact LinearMap.congr_fun hσ _
  refine ⟨q.toAlgHom.toLinearMap ∘ₗ D ∘ₗ σ, ⟨fun x y ↦ ?_, LinearMap.ext fun x ↦ ?_, fun t ↦ ?_⟩,
    fun a ↦ (hη a).symm⟩
  · obtain ⟨x, rfl⟩ := hq x
    obtain ⟨y, rfl⟩ := hq y
    refine (congrArg (fun z ↦ q.toAlgHom (D (σ z))) (map_mul q.toAlgHom x y).symm).trans
      ((hη _).trans ((congrArg _ (hD.leibniz x y)).trans ?_))
    rw [map_add, map_mul, map_mul]
    exact congrArg₂ (q.toAlgHom x * · + q.toAlgHom y * ·) (hη y).symm (hη x).symm
  · obtain ⟨x, rfl⟩ := hq x
    refine Eq.trans ?_ ((hc x).symm.trans (congrArg _ (hη x).symm))
    rw [LinearMap.comp_apply, q.coact_apply]
    induction T.coaction.coact x with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x f => exact congrArg (· ⊗ₜ _) (hη x)
  · refine (congrArg (fun z ↦ q.toAlgHom (D (σ z))) (q.map_algebraMap t).symm).trans
      ((hη _).trans ((congrArg _ (hD.apply_algebraMap t)).trans ?_))
    simp

end SatakeTheory.CoarseFunctor

end
