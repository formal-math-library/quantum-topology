import Canon.Lemmas.MainEquivalence.Regular.BorelTangent
import Canon.Lemmas.MainEquivalence.Regular.NilpotentBorel
import Canon.Lemmas.SatakeCategory.DualGroup.FrameAutomorphism
import Canon.MainEquivalence.IntegrableModule
import Mathlib.Data.Set.Finite.List

/-!
# Vectors of the Borel subgroup on integrable modules

A Borel subgroup acts on an integrable module, so each element lies in a finite-dimensional space
that its Lie algebra keeps.  So each vector of the Lie algebra satisfies a polynomial there.

## Main results

* `HopfAlgebra.TriangularFrame.IsIntegrable.exists_monic_aeval_smul_eq_zero`
* `HopfAlgebra.TriangularFrame.mem_lieSpan_of_toTangent_mem`
-/

noncomputable section

universe u

open DerivedGeometry HopfAlgebra Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HopfAlgebra.TriangularFrame

section Integrable

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H] {X ι Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : RootDatum ι X Y} {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {b : D.Base} {F : TriangularFrame φ b} {R : Type*} [CommRing R] [Algebra k R]
  {P : RightComodule k H R} {hP : P.IsAlgebraCoaction} [Finite b.support] {L : Type*}
  [AddCommGroup L] [Module (differentialOperators k R) L]

/-- **Vectors of the Borel subgroup satisfy polynomials** on each element of an integrable
module. -/
theorem IsIntegrable.exists_monic_aeval_smul_eq_zero (h : F.IsIntegrable hP L)
    {v : PointDerivation k H} (hv : v ∈ LieSubalgebra.lieSpan k (PointDerivation k H)
      (range (torusLie φ) ∪ range F.e)) (x : L) :
    ∃ p : Polynomial k, p.Monic ∧ Polynomial.aeval (hP.field v).toOperator p • x = 0 := by
  let ρ : PointDerivation k H →ₗ⁅k⁆ differentialOperators k R :=
    { toFun v := (hP.field v).toOperator
      map_add' v w := Subtype.ext (map_add P.lieAction v w)
      map_smul' c v := Subtype.ext (map_smul P.lieAction c v)
      map_lie' := fun {v w} ↦ Subtype.ext (P.lieAction.map_lie v w) }
  let : Module k L := Module.compHom L (algebraMap k (differentialOperators k R))
  have : IsScalarTower k (differentialOperators k R) L := ⟨fun c A y ↦ by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  change ∃ p : Polynomial k, p.Monic ∧ Polynomial.aeval (ρ v) p • x = 0
  induction h.weight x using AddSubgroup.closure_induction with
  | zero => exact ⟨1, Polynomial.monic_one, smul_zero _⟩
  | neg x _ hx =>
    obtain ⟨p, hp, hx⟩ := hx
    exact ⟨p, hp, by rw [smul_neg, hx, neg_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, hp, hx⟩ := hx
    obtain ⟨q, hq, hy⟩ := hy
    refine ⟨p * q, hp.mul hq, ?_⟩
    have h1 : Polynomial.aeval (ρ v) (p * q) • y = 0 := by rw [map_mul, mul_smul, hy, smul_zero]
    have h2 : Polynomial.aeval (ρ v) (q * p) • x = 0 := by rw [map_mul, mul_smul, hx, smul_zero]
    rw [smul_add, h1, add_zero, mul_comm, h2]
  | mem x hx =>
    obtain ⟨χ, hχ⟩ := hx
    obtain ⟨N, hN⟩ := h.nilpotent x
    let g (w : List b.support) : L := (w.map fun i ↦ ρ (F.e i)).prod • x
    have he (i) (w) : ρ (F.e i) • g w = g (i :: w) := by
      simp only [g, List.map_cons, List.prod_cons, mul_smul]
    have ht (l) (w) : ∃ c : k, ρ (torusLie φ l) • g w = c • g w := by
      induction w with
      | nil =>
        refine ⟨l χ, ?_⟩
        rw [show g [] = x from one_smul _ x]
        exact hχ l
      | cons i w ih =>
        obtain ⟨c, hc⟩ := ih
        refine ⟨l (D.root i) + c, ?_⟩
        have h1 : ρ (torusLie φ l) * ρ (F.e i) =
            l (D.root i) • ρ (F.e i) + ρ (F.e i) * ρ (torusLie φ l) := by
          rw [← map_smul, ← F.lie_torus_e, LieHom.map_lie, Ring.lie_def, sub_add_cancel]
        rw [← he, ← mul_smul, h1, add_smul, mul_smul, hc, smul_assoc, add_smul,
          smul_comm (ρ (F.e i)) c (g w)]
    let W : Submodule k L := Submodule.span k (range g)
    have hW : W.FG := by
      refine ⟨((List.finite_length_lt b.support N).image g).toFinset, le_antisymm
        (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)⟩
      · rw [Finite.coe_toFinset]
        exact image_subset_range _ _
      · rintro _ ⟨w, rfl⟩
        by_cases hw : w.length < N
        · exact Submodule.subset_span (by simpa using ⟨w, hw, rfl⟩)
        · rw [show g w = 0 from hN w (not_lt.1 hw)]
          exact zero_mem _
    let S : LieSubalgebra k (PointDerivation k H) :=
      { carrier := {v | ∀ y ∈ W, ρ v • y ∈ W}
        add_mem' := fun {v w} hv hw y hy ↦ by
          rw [map_add, add_smul]
          exact add_mem (hv y hy) (hw y hy)
        zero_mem' := fun y _ ↦ by
          rw [map_zero, zero_smul]
          exact zero_mem _
        smul_mem' := fun c v hv y hy ↦ by
          rw [map_smul, smul_assoc]
          exact W.smul_mem c (hv y hy)
        lie_mem' := fun {v w} hv hw y hy ↦ by
          rw [LieHom.map_lie, Ring.lie_def, sub_smul, mul_smul, mul_smul]
          exact sub_mem (hv _ (hw y hy)) (hw _ (hv y hy)) }
    have key {v : PointDerivation k H} (hv : ∀ w, ρ v • g w ∈ W) : v ∈ S := fun y hy ↦ by
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨w, rfl⟩ := hy
        exact hv w
      | zero =>
        rw [smul_zero]
        exact zero_mem _
      | add y z _ _ hy hz =>
        rw [smul_add]
        exact add_mem hy hz
      | smul c y _ hy =>
        rw [smul_comm]
        exact W.smul_mem c hy
    have hS : ∀ y ∈ W, ρ v • y ∈ W := (LieSubalgebra.lieSpan_le.2 (by
      rintro _ (⟨l, rfl⟩ | ⟨i, rfl⟩)
      · refine key fun w ↦ ?_
        obtain ⟨c, hc⟩ := ht l w
        rw [hc]
        exact W.smul_mem c (Submodule.subset_span ⟨w, rfl⟩)
      · exact key fun w ↦ he i w ▸ Submodule.subset_span ⟨_, rfl⟩) : _ ≤ S) hv
    have : Module.Finite k W := Module.Finite.iff_fg.2 hW
    let T : Module.End k W := (Algebra.lsmul k k L (ρ v)).restrict hS
    obtain ⟨p, hp, hpT⟩ := LinearMap.exists_monic_and_aeval_eq_zero k T
    refine ⟨p, hp, ?_⟩
    have h1 (q : Polynomial k) (y : W) :
        Polynomial.aeval (ρ v) q • (y : L) = (Polynomial.aeval T q y : W) := by
      induction q using Polynomial.induction_on generalizing y with
      | C a =>
        rw [Polynomial.aeval_C, Polynomial.aeval_C, algebraMap_smul]
        rfl
      | add p q hp hq => rw [map_add, map_add, add_smul, hp, hq]; rfl
      | monomial n a hn =>
        have h2 : Polynomial.C a * Polynomial.X ^ (n + 1) =
            Polynomial.C a * Polynomial.X ^ n * Polynomial.X := by rw [pow_succ, mul_assoc]
        rw [h2, map_mul (Polynomial.aeval (ρ v)), map_mul (Polynomial.aeval T), mul_smul,
          Polynomial.aeval_X, Polynomial.aeval_X]
        exact hn (T y)
    have hx : x ∈ W := Submodule.subset_span ⟨[], by simp [g]⟩
    exact (h1 p ⟨x, hx⟩).trans (by rw [hpT]; rfl)

end Integrable

section Borel

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u}
  [AddCommGroup X]

/-- The vectors of a torus as tangent vectors. -/
theorem _root_.HopfAlgebra.toTangent_torusLie (φ : H →ₐc[k] AddMonoidAlgebra k X) (c : X →+ k) :
    toTangent (torusLie φ c) = torusTangent φ c := by
  refine tangentPoint_injective ?_
  rw [tangentPoint_torusTangent]
  refine Points.toAlgHom_injective ((toAlgHom_tangentPoint _).trans ?_)
  refine Eq.trans (AlgHom.ext fun a ↦ ?_) (Points.toAlgHom_ofAlgHom _).symm
  have h (f : AddMonoidAlgebra k X) : AddMonoidAlgebra.lift k (DualNumber k) X (dualCharacter c) f =
      TrivSqZeroExt.inl (Coalgebra.counit f) + TrivSqZeroExt.inr (characterForm c f) := by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, hf, hg, map_add, map_add, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]
      abel
    | single x r =>
      rw [characterForm_single]
      refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  refine Eq.trans ?_ (h (φ a)).symm
  rw [CoalgHomClass.counit_comp_apply, ← toForm_torusLie]
  rfl

variable [CharZero k] [Algebra.FiniteType k H] [Module.Free ℤ X] {ι Y : Type u} [AddCommGroup Y]
  [Fintype ι] {D : CellDatum k H ι X Y} [D.P.IsReduced] {b : D.P.Base}
  (F : TriangularFrame D.torus b)
  {F₀ : RootDecomposition D.torus D.P} (hF : D.root = F₀.rootCurve)

include hF in
/-- The tangent vectors of the Borel subgroup are generated by the torus and the simple root
vectors. -/
theorem mem_lieSpan_of_toTangent_mem {v : PointDerivation k H}
    (hv : toTangent v ∈ D.borelTangent b k) : v ∈ LieSubalgebra.lieSpan k (PointDerivation k H)
      (range (torusLie D.torus) ∪ range F.e) := by
  obtain ⟨T, hT, h⟩ := F₀.exists_triangularFrame b F.e (fun i l ↦ F.lie_torus_e l i) F.e_ne_zero
  obtain ⟨c, a, hca⟩ := D.exists_bigCellTangent_eq (toTangent v)
  rw [← hca, D.bigCellTangent_mem_borelTangent_iff] at hv
  have hinj : Function.Injective (toTangent : PointDerivation k H →ₗ[k] _) := fun x y hxy ↦
    PointDerivation.ext fun a ↦ LinearMap.congr_fun (Subtype.ext_iff.1 hxy) a
  obtain rfl : torusLie D.torus c + ∑ i, a i • F₀.rootVec i = v := hinj (by
    rw [← hca, bigCellTangent_apply, map_add, toTangent_torusLie, map_sum]
    simp only [map_smul, D.toTangent_rootVec hF])
  rw [← hT, ← LieSubalgebra.mem_toSubmodule, h]
  refine add_mem (Submodule.mem_sup_left ⟨c, rfl⟩) (Submodule.mem_sup_right
    (sum_mem fun i _ ↦ ?_))
  by_cases hi : b.IsPos i
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · rw [hv i hi, zero_smul]
    exact zero_mem _

end Borel

end HopfAlgebra.TriangularFrame
