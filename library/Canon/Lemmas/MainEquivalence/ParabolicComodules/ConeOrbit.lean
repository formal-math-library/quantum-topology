import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Density
import Canon.Lemmas.MainEquivalence.Borel.ClosedOrbit
import Canon.Lemmas.MainEquivalence.HighestWeightLine.Quadrics
import Canon.Lemmas.MainEquivalence.ParabolicComodules.ConeSections
import Canon.Lemmas.MainEquivalence.ParabolicComodules.SemiInvariants
import Canon.Lemmas.MainEquivalence.Reducible.OrbitMap

/-!
# The orbit of a highest weight vector is open in its cone

Let `P` be a parabolic subgroup of a connected reductive group `G` and `g` a character of `P` that
extends to a function on `G` which cuts out the open cell.  The functions on `G × 𝔾ₘ` that the pairs
`(p, g p⁻¹)` keep are the functions on the cone of a highest weight vector `v₀`.  Its orbit is the
complement of the zeros of the functions of degree one, and its stabiliser consists of these pairs.

## Main definitions

* `MainEquivalence.degreeOneIdeal`: the ideal of the functions of degree one.

## Main results

* `MainEquivalence.IsCellFunction.mem_span_leftShift`: the translates of one function of degree one
  span all of them.
* `MainEquivalence.IsCellFunction.isOpenOrbit`: the orbit.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open Algebra.TensorProduct (includeRight map productMap)
open scoped TensorProduct

namespace MainEquivalence

section

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  (π : B →ₐc[k] A)

/-- The orbit map of the unit, on the functions that do not change under right translations. -/
theorem orbitMap_invariantCoaction : orbitMap (invariantCoaction π)
    ((Bialgebra.counitAlgHom k B).comp (rightInvariants π).val) = (rightInvariants π).val := by
  refine AlgHom.ext fun b => ?_
  have h (x : B ⊗[k] rightInvariants π) : productMap (AlgHom.id k B) ((Algebra.ofId k B).comp
      ((Bialgebra.counitAlgHom k B).comp (rightInvariants π).val)) x =
        TensorProduct.rid k B ((Coalgebra.counit (R := k)).lTensor B
          (map (AlgHom.id k B) (rightInvariants π).val x)) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [Algebra.smul_def, Algebra.ofId_apply, mul_comm]
  refine (h (invariantCoact π b)).trans ?_
  rw [map_val_invariantCoact, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
  rfl

/-- Functions that do not change under right translations are constant on the subgroup. -/
theorem comp_val_rightInvariants : (π : B →ₐ[k] A).comp (rightInvariants π).val =
    (Algebra.ofId k A).comp ((Bialgebra.counitAlgHom k B).comp (rightInvariants π).val) := by
  refine AlgHom.ext fun b => ?_
  have h := mem_rightInvariants_iff_pointHom.1 b.2 1 (Points.ofAlgHom k A (AlgHom.id k A))
  rw [one_mul] at h
  exact h

end

section Degree

variable {k A H : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing H] [HopfAlgebra k H]
  {π : H →ₐc[k] A} {g : GroupLike k A}

/-- The subgroup of the graph of a character is closed if the group is. -/
theorem surjective_graphHom (hπ : Function.Surjective π) : Function.Surjective (graphHom π g) :=
  fun a => by
    obtain ⟨f, rfl⟩ := hπ a
    refine ⟨f ⊗ₜ 1, ?_⟩
    change π f * groupLikeHom g⁻¹ 1 = π f
    rw [map_one, mul_one]

variable (π g) in
/-- The functions of degree one on the cone of a character, as an ideal. -/
def degreeOneIdeal : Ideal (rightInvariants (graphHom π g)) :=
  .span {x | ∃ f, (x : H ⊗[k] AddMonoidAlgebra k ℤ) = f ⊗ₜ AddMonoidAlgebra.single 1 1}

/-- The part of degree one of a function on the cone. -/
theorem coeff_tmul_mem_rightInvariants {F : H ⊗[k] AddMonoidAlgebra k ℤ}
    (hF : F ∈ rightInvariants (graphHom π g)) :
    Comod.coeffAt H 1 F ⊗ₜ AddMonoidAlgebra.single 1 1 ∈ rightInvariants (graphHom π g) := by
  have h := mem_rightInvariants_graphHom.1 hF 1
  rw [zpow_one] at h
  exact tmul_mem_rightInvariants_graphHom.2 h

/-- The ideal of the functions of degree one is stable. -/
theorem invariantCoact_mem {r : rightInvariants (graphHom π g)} (hr : r ∈ degreeOneIdeal π g) :
    invariantCoact (graphHom π g) r ∈ (degreeOneIdeal π g).map
      (includeRight : _ →ₐ[k] (H ⊗[k] AddMonoidAlgebra k ℤ) ⊗[k] _) := by
  let B := H ⊗[k] AddMonoidAlgebra k ℤ
  let R := rightInvariants (graphHom π g)
  let T : AddMonoidAlgebra k ℤ := AddMonoidAlgebra.single 1 1
  let e : B →ₗ[k] B := (TensorProduct.mk k H _).flip T ∘ₗ Comod.coeffAt H 1
  let e' : R →ₗ[k] R := e.restrict (p := Subalgebra.toSubmodule R) (q := Subalgebra.toSubmodule R)
    fun F hF => coeff_tmul_mem_rightInvariants hF
  have hle : degreeOneIdeal π g ≤ ((degreeOneIdeal π g).map
      (includeRight : R →ₐ[k] B ⊗[k] R)).comap (invariantCoact (graphHom π g)) := by
    refine Ideal.span_le.2 fun r ⟨f, hf⟩ => ?_
    have h₁ (y : B ⊗[k] R) : e'.lTensor B y ∈
        (degreeOneIdeal π g).map (includeRight : R →ₐ[k] B ⊗[k] R) := by
      induction y using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact zero_mem _
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
      | tmul x y =>
        have h : x ⊗ₜ[k] e' y = (x ⊗ₜ 1) * includeRight (e' y) := by
          rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
            mul_one, one_mul]
        rw [LinearMap.lTensor_tmul, h]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl⟩))
    have h₂ : e'.lTensor B (invariantCoact (graphHom π g) r) = invariantCoact (graphHom π g) r := by
      refine injective_map_val R B ?_
      have h (y : B ⊗[k] R) : map (AlgHom.id k B) R.val (e'.lTensor B y) =
          e.lTensor B (map (AlgHom.id k B) R.val y) := by
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul x y => rfl
      rw [h, map_val_invariantCoact, hf, TensorProduct.comul_tmul, AddMonoidAlgebra.comul_single,
        CommSemiring.comul_apply, TensorProduct.map_tmul]
      induction Coalgebra.comul (R := k) f using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul x y =>
        change (x ⊗ₜ[k] T) ⊗ₜ[k] (Comod.coeffAt H 1 (y ⊗ₜ[k] T) ⊗ₜ[k] T) = (x ⊗ₜ T) ⊗ₜ (y ⊗ₜ T)
        rw [Comod.coeffAt_tmul, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, one_smul]
    exact Ideal.mem_comap.2 (h₂.symm ▸ h₁ _)
  exact hle hr

/-- Where a function of degree one on the cone is not zero, one of a generating set is not zero. -/
theorem exists_notMem_of_mem_span {D : Set H} (hD : ∀ f, (π : H →ₐ[k] A).toLinearMap.lTensor H
    (Coalgebra.comul f) = f ⊗ₜ (g : A) → f ∈ Submodule.span k D)
    {q : Ideal (rightInvariants (graphHom π g))} (hq : ¬ degreeOneIdeal π g ≤ q) :
    ∃ d ∈ D, ∀ r ∈ q, (r : H ⊗[k] AddMonoidAlgebra k ℤ) ≠ d ⊗ₜ AddMonoidAlgebra.single 1 1 := by
  by_contra! h
  refine hq (Ideal.span_le.2 fun x ⟨f, hf⟩ => ?_)
  let Q : Submodule k H := ((q.restrictScalars k).map
    (rightInvariants (graphHom π g)).val.toLinearMap).comap
      ((TensorProduct.mk k H _).flip (AddMonoidAlgebra.single 1 1))
  have hle : Submodule.span k D ≤ Q := Submodule.span_le.2 h
  obtain ⟨y, hy, hyx⟩ := hle (hD f (tmul_mem_rightInvariants_graphHom.1 (hf ▸ x.2)))
  obtain rfl : y = x := Subtype.ext (hyx.trans hf.symm)
  exact hy

end Degree

section Reductive

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {l : X →+ ℤ} (hH : IsReductive k H) (B : BorelTorus k H X)
  (hl : B.IsDominant l) {d : H} {g : GroupLike k (ParabolicFunctions B.torus l)}
  (hd : IsCellFunction B.torus l d g)

include hH hl hd

/-- The functions with the character of a cell function are combinations of its translates. -/
theorem IsCellFunction.mem_span_leftShift {f : H}
    (hf : (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction B.torus) l)).toLinearMap.lTensor H
      (Coalgebra.comul f) = f ⊗ₜ[k] (g : ParabolicFunctions B.torus l)) :
    f ∈ Submodule.span k (Set.range fun γ : H →ₐ[k] k => leftShift γ d) := by
  have : IsDomain H := isDomain_of_connectedSpace k H
  obtain rfl | hf₀ := eq_or_ne f 0
  · exact zero_mem _
  obtain ⟨V, _, v₀, ξ, hv₀, hχ, rfl⟩ := exists_simple_of_semiInvariant hH B hl hf₀ hf
  obtain ⟨η, hη, -⟩ := existsUnique_dual_eq hH B hl hv₀ hχ hd.lTensor_comul
  replace hη : FDComod.coeffMap V η v₀ = d := hη
  have hη₁ : η v₀ = 1 := by
    have h := FDComod.apply_act V η (Coalgebra.counit (R := k)) v₀
    rwa [FDComod.act_counit, LinearMap.id_apply, hη, hd.counit_eq] at h
  let L : Module.Dual k V →ₗ[k] H := (TensorProduct.lid k H).toLinearMap ∘ₗ
    LinearMap.applyₗ (V.coact v₀) ∘ₗ LinearMap.rTensorHom H
  have hL (ζ : Module.Dual k V) : L ζ = FDComod.coeffMap V ζ v₀ := rfl
  have htop : Submodule.span k (Set.range fun γ : H →ₐ[k] k =>
      (η ∘ₗ FDComod.act γ.toLinearMap V : Module.Dual k V)) = ⊤ := by
    by_contra h
    obtain ⟨F, hF, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    obtain ⟨γ, hγ⟩ := exists_point_apply_act_ne_zero hη₁
      ((Module.evalEquiv k V).symm.map_ne_zero_iff.2 hF)
    exact hγ ((Module.apply_evalEquiv_symm_apply k V (η ∘ₗ FDComod.act γ.toLinearMap V) F).trans
      (hle (Submodule.subset_span ⟨γ, rfl⟩)))
  have h := Submodule.mem_map_of_mem (f := L) (htop ▸ Submodule.mem_top : ξ ∈ _)
  rw [Submodule.map_span, ← Set.range_comp] at h
  refine Submodule.span_mono (Set.range_subset_range_iff_exists_comp.2 ⟨id, funext fun γ => ?_⟩) h
  exact (FDComod.leftShift_coeffMap V η γ v₀).symm.trans (congrArg (leftShift γ) hη)

/-- **The highest weight vectors are an open orbit in their cone.**  The orbit is the complement of
the zeros of the functions of degree one. -/
theorem IsCellFunction.isOpenOrbit :
    let π := graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction B.torus) l)) g
    IsOpenOrbit (invariantCoaction π) ((Bialgebra.counitAlgHom k _).comp (rightInvariants π).val) π
      (degreeOneIdeal _ g) := by
  intro π
  have : IsDomain H := isDomain_of_connectedSpace k H
  obtain ⟨r, hr, -, hfib⟩ := hd.exists_section_leftShift (1 : WithConv (H →ₐ[k] k)).ofConv
  have hr₁ : Coalgebra.counit (R := k) (r : H ⊗[k] AddMonoidAlgebra k ℤ) = 1 := by
    rw [hr, leftShift_one, TensorProduct.counit_tmul, AlgHom.id_apply, hd.counit_eq,
      AddMonoidAlgebra.counit_single]
    simp
  have hrI : r ∈ degreeOneIdeal _ g := Ideal.subset_span ⟨_, hr⟩
  have h (f : H) (hf : (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction B.torus) l) : H →ₐ[k] _).toLinearMap.lTensor H
        (Coalgebra.comul f) = f ⊗ₜ (g : ParabolicFunctions B.torus l)) :
      f ∈ Submodule.span k (Set.range fun γ : H →ₐ[k] k => leftShift γ d) :=
    hd.mem_span_leftShift hH B hl hf
  refine .of_exists_section {
    surjective := surjective_graphHom Ideal.Quotient.mk_surjective
    comp_orbitMap := (congrArg _ (orbitMap_invariantCoaction π)).trans (comp_val_rightInvariants π)
    exists_comp_eq := fun {A _ _ γ} hγ => by
      rw [orbitMap_invariantCoaction] at hγ
      obtain ⟨p, hp⟩ := hfib (x := Points.ofAlgHom k _ γ) (y := 1)
        (fun b hb => DFunLike.congr_fun hγ ⟨b, hb⟩)
        ((congrArg IsUnit ((DFunLike.congr_fun hγ r).trans ((congrArg _ hr₁).trans
          (map_one (Algebra.ofId k A))))).mpr isUnit_one)
      rw [one_mul] at hp
      exact ⟨pointHom p, (congrArg pointHom hp).symm⟩ } invariantCoact_mem
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hrI)
      ((congrArg IsUnit hr₁).mpr isUnit_one)) fun {q} hq => ?_
  rw [orbitMap_invariantCoaction]
  obtain ⟨_, ⟨γ, rfl⟩, hγ⟩ := exists_notMem_of_mem_span h hq
  obtain ⟨r, hr, hs, -⟩ := hd.exists_section_leftShift γ
  exact ⟨r, fun h => hγ r h hr, hs⟩

end Reductive

end MainEquivalence
