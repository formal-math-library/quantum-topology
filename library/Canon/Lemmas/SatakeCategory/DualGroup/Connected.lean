/-
Connectedness of a group in which a torus detects the trivial representations.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.Comodule.ActSemisimple
import Canon.Lemmas.Comodule.Tannaka.RegularSubcomodule
import Canon.Lemmas.Comodule.WeightDecomposition
import Canon.Lemmas.AffineGroupScheme.Connected
import Canon.Lemmas.RingTheory.OpenOrbit

/-!
# Connectedness from a torus

Let `H` be the coordinate algebra of an affine group `G`, the ground field being algebraically
closed, of characteristic `0`, and `T → G` a torus, given by `φ : H → k[X]`. An idempotent function on `G` is constant on
the cosets of `T`, so the representation that it generates is trivial on `T`. If a representation
trivial on `T` is trivial, then `G` has no idempotent functions but `0` and `1`. For the
Tannakian group of the Satake category this replaces the argument by tensor powers of Zhu's
Lemma 5.3.1.

## Main results

* `SatakeCategory.forall_act_eq_of_weightSpace_zero_eq_top`: with semisimplicity, it is enough
  that the simple representations trivial on `T` be trivial.
* `SatakeCategory.connectedSpace_of_torus`: connectedness.
-/

noncomputable section

open scoped TensorProduct

open Coalgebra CategoryTheory HopfAlgebra

universe u v w

namespace SatakeCategory

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] {X : Type w}
  [AddCommGroup X]

/-- The functional of a character takes on an element sent to a constant the value of that
constant at the character `0` and vanishes at the others. -/
theorem weightFunctional_of_eq_algebraMap (φ : H →ₐc[k] AddMonoidAlgebra k X) [DecidableEq X]
    {a : H} {c : k} (h : φ a = algebraMap k (AddMonoidAlgebra k X) c) (χ : X) :
    FDComod.weightFunctional φ χ a = if χ = 0 then c else 0 := by
  change (φ a).coeff χ = _
  rw [h, AddMonoidAlgebra.coe_algebraMap]
  simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, eq_comm]

/-- An idempotent function is fixed by the translations by the torus. -/
theorem regAct_weightFunctional_of_isIdempotentElem [IsAlgClosed k] [CharZero k]
    [Algebra.FiniteType k H] (φ : H →ₐc[k] AddMonoidAlgebra k X)
    [IsDomain (AddMonoidAlgebra k X)] [DecidableEq X] {e : H} (he : IsIdempotentElem e) (χ : X) :
    FDComod.regAct (FDComod.weightFunctional φ χ) e = if χ = 0 then e else 0 := by
  have : IsReduced H := isReduced_of_charZero (k := k)
  refine sub_eq_zero.1 (OpenOrbit.eq_zero_of_forall_point (k := k) _ fun g => ?_)
  set c : H := leftShift g e with hc
  have hval : g (FDComod.regAct (FDComod.weightFunctional φ χ) e) =
      FDComod.weightFunctional φ χ c :=
    FDComod.apply_rid_lTensor (V := H) g.toLinearMap (FDComod.weightFunctional φ χ)
      (comul (R := k) e)
  have hidem : IsIdempotentElem (φ c) := (he.map (leftShift g)).map φ
  have hε : counit (R := k) c = g e := by
    change Bialgebra.counitAlgHom k H (leftShift g e) = g e
    rw [apply_leftShift, show WithConv.toConv g * WithConv.toConv (Bialgebra.counitAlgHom k H) =
      WithConv.toConv g from mul_one _]
  have hφc : φ c = algebraMap k (AddMonoidAlgebra k X) (g e) := by
    have hεφ : counit (R := k) (φ c) = g e :=
      (CoalgHomClass.counit_comp_apply φ c).trans hε
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 hidem with h0 | h1
    · rw [h0, map_zero] at hεφ
      rw [h0, ← hεφ, map_zero]
    · rw [h1, Bialgebra.counit_one] at hεφ
      rw [h1, ← hεφ, map_one]
  rw [map_sub, hval, weightFunctional_of_eq_algebraMap φ hφc, apply_ite g, map_zero, sub_self]

/-- The translates of a function by functionals are combinations of its translates by points. -/
theorem orbitSpan_le_span_range [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] (a : H) :
    FDComod.orbitSpan (k := k) a ≤
      Submodule.span k (Set.range fun g : H →ₐ[k] k => FDComod.regAct g.toLinearMap a) := by
  intro b hb
  obtain ⟨ψ, rfl⟩ := FDComod.mem_orbitSpan.1 hb
  by_contra hmem
  obtain ⟨ξ, hξ, hle⟩ := Submodule.exists_le_ker_of_notMem hmem
  have hz : TensorProduct.lid k H (ξ.rTensor H (comul (R := k) a)) = 0 := by
    have : IsReduced H := isReduced_of_charZero (k := k)
    refine OpenOrbit.eq_zero_of_forall_point (k := k) _ fun g => ?_
    exact (FDComod.apply_rid_lTensor ξ g.toLinearMap (comul (R := k) a)).symm.trans
      (hle (Submodule.subset_span ⟨g, rfl⟩))
  refine hξ ((FDComod.apply_rid_lTensor ξ ψ (comul (R := k) a)).trans ?_)
  rw [hz, map_zero]

/-- If all comodules are act-semisimple, a representation trivial on the torus is trivial as soon
as the simple ones are. -/
theorem forall_act_eq_of_weightSpace_zero_eq_top (φ : H →ₐc[k] AddMonoidAlgebra k X)
    (hss : ∀ M : FDComod k H, FDComod.IsActSemisimple M)
    (hsimple : ∀ Z : FDComod k H, Simple Z → FDComod.weightSpace φ Z 0 = ⊤ →
      ∀ (ψ : H →ₗ[k] k) (z : Z), FDComod.act ψ Z z = ψ 1 • z)
    (M : FDComod k H) (hM : FDComod.weightSpace φ M 0 = ⊤) (ψ : H →ₗ[k] k) (v : M) :
    FDComod.act ψ M v = ψ 1 • v := by
  induction hn : Module.finrank k M using Nat.strong_induction_on generalizing M ψ with
  | _ n ih =>
    classical
    by_cases h0 : Module.finrank k M = 0
    · have : Subsingleton M := Module.finrank_zero_iff.1 h0
      exact Subsingleton.elim _ _
    · obtain ⟨Z, p, hZ, hp⟩ := FDComod.exists_simple_quotient M h0
      set q := FDComod.Hom.toLinearMap p with hq
      have hadd := FDComod.finrank_of_shortExact (FDComod.shortExact_kernelι p hp)
      change Module.finrank k M = Module.finrank k (FDComod.kernel p) + Module.finrank k Z at hadd
      have hZ0 := FDComod.finrank_ne_zero_of_simple Z
      set i := FDComod.Hom.toLinearMap (FDComod.kernelι p) with hi
      have hqact : ∀ (ψ : H →ₗ[k] k) m, q (FDComod.act ψ M m) = FDComod.act ψ Z (q m) :=
        fun ψ m => LinearMap.congr_fun (FDComod.act_comm ψ p) m
      have hiact : ∀ (ψ : H →ₗ[k] k) w,
          i (FDComod.act ψ (FDComod.kernel p) w) = FDComod.act ψ M (i w) :=
        fun ψ w => LinearMap.congr_fun (FDComod.act_comm ψ (FDComod.kernelι p)) w
      have hM' : ∀ χ m, FDComod.act (FDComod.weightFunctional φ χ) M m =
          if (0 : X) = χ then m else 0 := fun χ m =>
        FDComod.act_weightFunctional_eq φ M (hM ▸ Submodule.mem_top) χ
      have hmem : ∀ (N : FDComod k H), (∀ χ (w : N),
          FDComod.act (FDComod.weightFunctional φ χ) N w = if (0 : X) = χ then w else 0) →
          FDComod.weightSpace φ N 0 = ⊤ := fun N hN => eq_top_iff.2 fun w _ => by
        rw [FDComod.mem_weightSpace_iff_coeffs]
        ext χ
        rw [FDComod.monoidAlgebraCoeffs_coact, hN, Finsupp.single_apply]
      have hZtriv := hsimple Z hZ (hmem Z fun χ z => by
        obtain ⟨m, rfl⟩ := hp z
        rw [← hqact, hM', apply_ite q, map_zero])
      have hKtriv := fun ψ w => ih _ (by omega) (FDComod.kernel p) (hmem _ fun χ w => by
        apply FDComod.kernelι_injective p
        rw [hiact, hM', apply_ite i, map_zero]) ψ w rfl
      obtain ⟨W', hW', hW'st⟩ := hss M (LinearMap.range i)
        fun χ w hw => FDComod.act_mem_range (FDComod.kernelι p) χ hw
      have hrange : LinearMap.range i = LinearMap.ker q := FDComod.range_kernelι p
      obtain ⟨a, ha, b, hb, rfl⟩ :=
        Submodule.mem_sup.1 (hW'.sup_eq_top.symm ▸ (Submodule.mem_top : v ∈ ⊤))
      obtain ⟨w, rfl⟩ := ha
      rw [map_add, smul_add, ← hiact, hKtriv, map_smul]
      congr 1
      have hdiff : FDComod.act ψ M b - ψ 1 • b ∈ LinearMap.range i := by
        rw [hrange, LinearMap.mem_ker, map_sub, map_smul, hqact, hZtriv, sub_self]
      have := Submodule.disjoint_def.1 hW'.disjoint _ hdiff
        (W'.sub_mem (hW'st ψ b hb) (W'.smul_mem _ hb))
      exact sub_eq_zero.1 this

/-- An affine algebraic group in characteristic zero is connected if a torus detects its
non-trivial representations: one of Zhu's steps towards the dual group, Lemma 5.3.1. -/
theorem connectedSpace_of_torus [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    (φ : H →ₐc[k] AddMonoidAlgebra k X) [IsDomain (AddMonoidAlgebra k X)]
    (htriv : ∀ M : FDComod k H, FDComod.weightSpace φ M 0 = ⊤ →
      ∀ (ψ : H →ₗ[k] k) (v : M), FDComod.act ψ M v = ψ 1 • v) :
    ConnectedSpace (PrimeSpectrum H) := by
  classical
  have : Nontrivial H := (Bialgebra.counitAlgHom k H).toRingHom.domain_nontrivial
  refine (AlgebraicGeometry.AffineGroupScheme.ConnectedExample.connectedSpace_primeSpectrum_iff
    H).2 ⟨inferInstance, fun e he => ?_⟩
  set W := FDComod.orbitSpan (k := k) e with hW
  have hWst : ∀ ψ : H →ₗ[k] k, ∀ w ∈ W, FDComod.regAct ψ w ∈ W :=
    fun ψ w hw => FDComod.regAct_mem_orbitSpan e ψ hw
  have hidem : ∀ g : H →ₐ[k] k, IsIdempotentElem (FDComod.regAct g.toLinearMap e) := fun g => by
    have hr : FDComod.regAct g.toLinearMap e = rightShift g e := rfl
    rw [hr]
    exact he.map (rightShift g)
  have hfix : ∀ (χ : X), ∀ b ∈ W,
      FDComod.regAct (FDComod.weightFunctional φ χ) b = if χ = 0 then b else 0 := by
    intro χ b hb
    have hb' := orbitSpan_le_span_range e hb
    clear hb
    induction hb' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      exact regAct_weightFunctional_of_isIdempotentElem φ (hidem g) χ
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, hx, hy]
      split_ifs <;> simp
    | smul c x _ hx =>
      rw [map_smul, hx]
      split_ifs <;> simp
  set V := FDComod.regularSub W hWst with hV
  have hV0 : FDComod.weightSpace φ V 0 = ⊤ := eq_top_iff.2 fun v _ => by
    rw [FDComod.mem_weightSpace_iff_coeffs]
    ext χ
    apply FDComod.regularSubIncl_injective W hWst
    rw [FDComod.monoidAlgebraCoeffs_coact, FDComod.regularSubIncl_act,
      hfix χ _ (FDComod.regularSubIncl_mem W hWst v), Finsupp.single_apply]
    by_cases hχ : χ = 0
    · subst hχ; simp
    · simp [hχ, Ne.symm hχ]
  obtain ⟨x, hx⟩ :=
    FDComod.exists_regularSubIncl_eq W hWst (FDComod.self_mem_orbitSpan (k := k) e)
  have hscalar : e = algebraMap k H (counit (R := k) e) := by
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ψ => ?_)
    have h := congrArg (FDComod.regularSubIncl W hWst) (htriv V hV0 ψ x)
    rw [FDComod.regularSubIncl_act, map_smul, hx] at h
    have h' := congrArg (counit (R := k)) h
    rw [FDComod.counit_regAct, map_smul, smul_eq_mul] at h'
    rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, h', smul_eq_mul, mul_comm, sub_self]
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 (he.map (Bialgebra.counitAlgHom k H)) with h0 | h1
  · left
    rw [hscalar, show counit (R := k) e = 0 from h0, map_zero]
  · right
    rw [hscalar, show counit (R := k) e = 1 from h1, map_one]

end SatakeCategory
