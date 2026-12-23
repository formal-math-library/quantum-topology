/-
The adjoint bundle of a torsor under a semisimple group is a self-dual bundle of Lie algebras.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.Adjoint
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Adjoint
import Canon.Lemmas.MainEquivalence.Connected.AdjointFibre
import Canon.Lemmas.MainEquivalence.Connected.KillingExtension
import Canon.Lemmas.MainEquivalence.CurveBundle.SelfDual
import Canon.Lemmas.FurtherProofs.SemistableCriterion.RowDegree
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointAction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.AdjointAction

/-!
# The Killing form of the adjoint bundle

The generic fibre of the adjoint bundle of a torsor under a semisimple group is a semisimple Lie
algebra.  Its lattices are closed under the bracket and their own duals for the Killing form, as the
bundle has degree zero.

## Main results

* `HopfAlgebra.AffineTorsor.isKilling_vertical`: vertical derivations over a field.
* `ClassicalLanglands.BunG.TwoChartTorsor.lie_mem_lattice`.
* `ClassicalLanglands.BunG.TwoChartTorsor.isKilling_fibre`.
* `ClassicalLanglands.BunG.TwoChartTorsor.isSelfDual_lattice`.
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace HopfAlgebra.AffineTorsor

open SatakeTheory.CoarseFunctor RightComodule.IsAlgebraCoaction RightComodule

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [Algebra.FiniteType k H] {d : ℕ} (e : Module.Basis (Fin d) k (adjointComodule k H))
  {P : AffineTorsor k H B}

/-- The commutator of vertical derivations is the action of the adjoint bundle on itself. -/
theorem rowsEquivVertical_adjointAction (hc : FDComod.IsComatrix (k := k) (adjointCoeff e))
    (v w : P.rows (adjointCoeff e)) : rowsEquivVertical e P (P.adjointAction e hc v w) =
      ⁅rowsEquivVertical e P v, rowsEquivVertical e P w⁆ := by
  have h := (adjointDerivation P (Lambda.adjointCoact_basis e) v).2
  rw [show P.adjointAction e hc v w = h.mapRows w from
    Subtype.ext (funext (Lambda.adjointAction_eq e hc v w))]
  exact Subtype.ext (Derivation.ext fun a =>
    LinearMap.congr_fun (adjointDerivation_mapRows (Lambda.adjointCoact_basis e) h w) a)

omit [CommRing B] [Algebra k B] in
/-- The structure constants of the Lie algebra are the derivatives of the adjoint matrix. -/
theorem lie_basis (e : Module.Basis (Fin d) k (PointDerivation k H)) (i j : Fin d) :
    ⁅e i, e j⁆ = -∑ l, PointDerivation.toForm k H (e i) (adjointCoeff (k := k) e j l) • e l := by
  rw [← lieAction_adjointComodule]
  have h : (adjointComodule k H).toRightComodule.lieAction (e i) (e j) =
      TensorProduct.rid k (PointDerivation k H) ((PointDerivation.toForm k H (e i)).lTensor
        (PointDerivation k H) (adjointCoact k H (e j))) := rfl
  rw [h, Lambda.adjointCoact_basis e j, map_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h2 : PointDerivation.toForm k H (e i) (adjointCoeff (k := k) e j l) =
      -PointDerivation.toForm k H (e i) (FDComod.coeff (adjointComodule k H) e l j) :=
    PointDerivation.toForm_antipode _ _
  rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, h2, neg_smul, neg_neg]

/-- **The vertical derivations of a torsor over a field** form a Killing Lie algebra if those of the
group do. -/
theorem isKilling_vertical {F : Type u} [Field F] [Algebra k F]
    [LieAlgebra.IsKilling k (PointDerivation k H)] (Q : AffineTorsor k H F) :
    LieAlgebra.IsKilling F Q.vertical := by
  let e := Module.finBasis k (adjointComodule k H)
  have hc : FDComod.IsComatrix (k := k) (adjointCoeff e) :=
    (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  obtain ⟨Ω, _, _, _, p, hp⟩ := Q.exists_point
  have : FiniteDimensional F (Q.rows (adjointCoeff e)) := Q.isTorsor.finite_equivariantRows hc
  let b := Module.finBasisOfFinrankEq F _ (Q.finrank_rows hc)
  let e' : Module.Basis _ k (PointDerivation k H) := e
  let E := (Module.Basis.baseChange Ω e').equivFun.symm
  have hE (w : _ → Ω) : E w = ∑ l, w l ⊗ₜ[k] e' l := by
    rw [Module.Basis.equivFun_symm_apply]
    exact Finset.sum_congr rfl fun l _ => by
      rw [Module.Basis.baseChange_apply, smul_tmul', smul_eq_mul, mul_one]
  let r := (rowsEquivVertical e Q).symm
  let θ : Q.vertical →ₛₗ[algebraMap F Ω] Ω ⊗[k] PointDerivation k H :=
    { toFun := fun v => -E fun l => p ((r v).1 l)
      map_add' := fun v w => by
        rw [← neg_add, ← map_add, map_add r]
        exact congrArg (-E ·) (funext fun l => map_add p _ _)
      map_smul' := fun a v => by
        rw [smul_neg, ← map_smul E, map_smul r]
        exact congrArg (-E ·) (funext fun l => (map_smul p _ _).trans (Algebra.smul_def _ _)) }
  have hθ (v w) : θ ⁅v, w⁆ = ⁅θ v, θ w⁆ := by
    have h1 : r ⁅v, w⁆ = Q.adjointAction e hc (r v) (r w) := by
      rw [LinearEquiv.symm_apply_eq, rowsEquivVertical_adjointAction]
      simp [r]
    change -E (fun l => p ((r ⁅v, w⁆).1 l)) = ⁅-E fun l => p ((r v).1 l), -E fun l => p ((r w).1 l)⁆
    have h2 (x y : Ω ⊗[k] PointDerivation k H) : ⁅-x, -y⁆ = ⁅x, y⁆ :=
      (neg_lie x (-y)).trans ((congrArg Neg.neg (lie_neg x y)).trans (neg_neg _))
    have h3 (a b : _ → Ω) : ⁅∑ j, a j ⊗ₜ[k] e' j, ∑ m, b m ⊗ₜ[k] e' m⁆ =
        ∑ j, ∑ m, (a j * b m) ⊗ₜ[k] ⁅e' j, e' m⁆ :=
      (sum_lie _ _ _).trans (Finset.sum_congr rfl fun j _ => (lie_sum _ _ _).trans
        (Finset.sum_congr rfl fun m _ => LieAlgebra.ExtendScalars.bracket_tmul ..))
    rw [h1, h2, hE, hE, hE, h3]
    simp only [adjointAction_apply, map_sum, hp, map_mul]
    simp only [lie_basis e', tmul_neg, tmul_sum, sum_tmul, tmul_smul, smul_tmul', Algebra.smul_def,
      Finset.sum_neg_distrib]
    refine congrArg Neg.neg (Finset.sum_comm.trans (Eq.trans ?_ Finset.sum_comm))
    exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
  have hr (u : Q.rows (adjointCoeff e)) : θ (rowsEquivVertical e Q u) =
      (-E.toLinearMap) (p.toRingHom ∘ (u : _ → Q)) := by
    change -E (fun l => p ((r (rowsEquivVertical e Q u)).1 l)) = _
    rw [show r (rowsEquivVertical e Q u) = u from LinearEquiv.symm_apply_apply _ _]
    rfl
  have hspan : ⊤ ≤ Submodule.span Ω (Set.range fun i => θ (rowsEquivVertical e Q (b i))) := by
    set S := Submodule.span Ω (Set.range fun i => θ (rowsEquivVertical e Q (b i)))
    have h1 : ⊤ ≤ S.comap (-E.toLinearMap) := by
      rw [← Q.span_range_comp hc p.toRingHom, Submodule.span_le]
      rintro _ ⟨u, rfl⟩
      change (-E.toLinearMap) _ ∈ S
      rw [← hr, ← b.sum_repr u, map_sum, map_sum]
      refine sum_mem fun i _ => ?_
      rw [map_smul, map_smulₛₗ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    intro z _
    have h2 := h1 (Submodule.mem_top (x := -E.symm z))
    simpa using h2
  let c := basisOfTopLeSpanOfCardEqFinrank _ hspan (by
    rw [Fintype.card_fin, finrank_baseChange]
    rfl)
  have h1 := LieAlgebra.isKilling_iff_of_basis hθ (b.map (rowsEquivVertical e Q)) (c := c) fun i =>
    (congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ hspan _) i).symm
  let κ : PointDerivation k H →ₛₗ[algebraMap k Ω] Ω ⊗[k] PointDerivation k H :=
    { toFun := fun ξ => 1 ⊗ₜ ξ
      map_add' := tmul_add 1
      map_smul' := fun a ξ => by rw [tmul_smul, algebraMap_smul] }
  have h2 := LieAlgebra.isKilling_iff_of_basis (θ := κ)
    (fun ξ η => (by rw [mul_one] : (1 : Ω) ⊗ₜ[k] ⁅ξ, η⁆ = (1 * 1 : Ω) ⊗ₜ[k] ⁅ξ, η⁆)) e'
    (c := Module.Basis.baseChange Ω e') fun i => (Module.Basis.baseChange_apply ..).symm
  exact h1.1 (h2.2 inferInstance)

end HopfAlgebra.AffineTorsor

/-- **The Killing form is integral** on lattices that are closed under the bracket. -/
theorem CurveField.killingForm_mem_ring {k K V : Type*} [Field k] [Field K] [Algebra k K]
    [LieRing V] [LieAlgebra K V] [Module k V] [IsScalarTower k K V]
    {L : Place k K → Submodule k V} (hL : IsLatticeFamily L) {x : Place k K}
    (hlie : ∀ u ∈ L x, ∀ v ∈ L x, ⁅u, v⁆ ∈ L x) {u v : V} (hu : u ∈ L x) (hv : v ∈ L x) :
    killingForm K V u v ∈ x.ring := by
  obtain ⟨b, hb⟩ := hL.exists_basis x
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace K b]
  refine sum_mem fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  exact mem_basisLattice.1 (hb ▸ hlie u hu _ (hlie v hv _ (hb ▸ self_mem_basisLattice b x i))) i

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {C : TwoChartCurve k} [Field K] [Algebra k K] [Field F] [Algebra K F] [Algebra k F]
  [IsScalarTower k K F] {d : ℕ} {e : Basis (Fin d) k (adjointComodule k H)}
  {T : TwoChartTorsor H C K} {ψ : K ⊗[k] C.A →ₐ[K] F}

/-- The bracket is the action of the adjoint bundle on itself. -/
theorem adjointAction_eq_lie (hc : FDComod.IsComatrix (k := k) (adjointCoeff e))
    (v w : T.Fibre ψ (adjointCoeff e)) : adjointAction e T ψ hc v w = ⁅v, w⁆ :=
  fibreEquivVertical.injective ((AffineTorsor.rowsEquivVertical_adjointAction e hc v w).trans
    (fibreEquivVertical_lie v w).symm)

/-- **The lattices of the adjoint bundle are closed under the bracket.** -/
theorem lie_mem_lattice {x : Place K F} {v w : T.Fibre ψ (adjointCoeff e)}
    (hv : v ∈ T.lattice ψ (adjointCoeff e) x) (hw : w ∈ T.lattice ψ (adjointCoeff e) x) :
    ⁅v, w⁆ ∈ T.lattice ψ (adjointCoeff e) x :=
  have hc := (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  adjointAction_eq_lie hc v w ▸ adjointAction_mem_lattice e hc hv hw

/-- **The generic fibre of the adjoint bundle is semisimple** if the group is. -/
theorem isKilling_fibre [LieAlgebra.IsKilling k (PointDerivation k H)] :
    LieAlgebra.IsKilling F (T.Fibre ψ (adjointCoeff e)) :=
  have := (T.generic ψ).isKilling_vertical
  let E : T.Fibre ψ (adjointCoeff e) ≃ₗ⁅F⁆ (T.generic ψ).vertical :=
    { fibreEquivVertical with map_lie' := fibreEquivVertical_lie _ _ }
  E.symm.isKilling

variable [IsAlgClosed k] [IsAlgClosed K] [IsDedekindDomain (K ⊗[k] C.A₀)]
  [IsDedekindDomain (K ⊗[k] C.A₁)]

/-- **The adjoint bundle is its own dual** for the Killing form. -/
theorem isSelfDual_lattice [LieAlgebra.IsKilling k (PointDerivation k H)]
    (hψ : TwoChartCurve.IsFunctionField ψ)
    (hdet : (Matrix.of (FDComod.coeff (adjointComodule k H) e)).det = 1) :
    IsSelfDual (T.lattice ψ (adjointCoeff e)) (killingForm F (T.Fibre ψ (adjointCoeff e))) := by
  have := hψ.isCurveField
  have hc := FDComod.isComatrix_coeff (adjointComodule k H) e
  have hL := T.isLatticeFamily_lattice hψ hc.transpose_antipode
  have := isKilling_fibre (T := T) (ψ := ψ) (e := e)
  refine isSelfDual_of_chi_eq hL (LieAlgebra.IsKilling.killingForm_nondegenerate F _)
    (fun x u hu v hv => killingForm_mem_ring hL (fun _ hu _ hv => lie_mem_lattice hu hv) hu hv) ?_
  rw [T.chi_lattice hψ hc.transpose_antipode (hc.det_transpose_antipode hdet),
    T.finrank_fibre ψ hc.transpose_antipode]

end ClassicalLanglands.BunG.TwoChartTorsor
