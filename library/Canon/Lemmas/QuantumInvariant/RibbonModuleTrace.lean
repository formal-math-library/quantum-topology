/-
The traces of braids in the ribbon category of the modules of a topological ribbon Hopf algebra.
-/
import Canon.BraidRep.Basic
import Canon.Lemmas.FormalHom.Matrix
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.QuantumInvariant.WordRepresentation
import Canon.QuantumInvariant.KillingLinkValue.RibbonModule

/-!
# Traces of braids over a topological ribbon Hopf algebra

Let `A` be a topological ribbon Hopf algebra with Drinfeld element `u` and ribbon element `v`.  In
the ribbon category of its modules of finite rank the trace of an endomorphism `f` is the trace of
`u v⁻¹ f`.  When `u v⁻¹` is group-like, the trace of a braid on the powers of a module is computed
by matrices: it is the trace of the operator of the braid word followed by `u v⁻¹` on every factor.

## Main results

* `QuantumInvariant.RibbonModule.scalar_ribbonTrace`: the trace of an endomorphism.
* `QuantumInvariant.RibbonModule.map_scalar_ribbonTrace_rep`: the trace of a braid.
-/

open CategoryTheory MonoidalCategory PowerSeries Hadic
open scoped TensorProduct

universe u v

namespace Hadic.ModuleDual

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
  {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}

open TopologicallyFreeModule

/-- The element `∑ eᵢ ⊗ eⁱ` and the pairing of a module with its dual give the trace. -/
theorem contractLeft_comm_rTensor_copairing {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Free k V] [Module.Finite k V] (T : V →ₗ[k] V) :
    contractLeft k V (TensorProduct.comm k V (Module.Dual k V)
      (T.rTensor (Module.Dual k V) (copairing k V 1))) = LinearMap.trace k V T := by
  classical
  rw [copairing, LinearMap.toSpanSingleton_apply, one_smul, map_sum, map_sum, map_sum,
    LinearMap.trace_eq_matrix_trace k (Module.Free.chooseBasis k V)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.rTensor_tmul, TensorProduct.comm_tmul, contractLeft_apply, Matrix.diag_apply,
    LinearMap.toMatrix_apply]
  rfl

/-- The Drinfeld element is `∑ S(β) α` for `R = ∑ α ⊗ β`. -/
theorem mulMap_completedTensorComm (R : completedTensor k A A) :
    mulMap k S LinearMap.id (completedTensorComm k A A R) = drinfeldElement k S R := by
  refine (LinearMap.congr_fun (f := completionLinearLift k _)
    (g := mulMap k S LinearMap.id ∘ₗ (completedTensorComm k A A).toLinearMap)
    (completedTensor_linearMap_ext k fun a b => ?_) R).symm
  refine (drinfeldElement_tmul k S a b).trans ?_
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, completedTensorComm_tmul, mulMap_tmul]
  rfl

/-- A series of endomorphisms of a module, followed by the action of `R` on the module and its
dual and by the exchange, closes up to the trace with the action of the Drinfeld element. -/
theorem pairing_comm_tensorAction_coform (h : IsAntipode k Δ ε S)
    (M : TopologicallyFreeModule k A) [Module.Finite k M.V] (R : completedTensor k A A)
    (g : ℕ → (M.V →ₗ[k] M.V)) (n : ℕ) :
    FormalHom.comp (FormalHom.comp (FormalHom.comp (FormalHom.const (pairing h M))
        (FormalHom.comp (FormalHom.const (TensorProduct.comm k M.V (dual h M).V).toLinearMap)
          (FormalHom.ofSeries (FormalSeries.toPowerSeries (tensorAction M (dual h M) R)))))
        (FormalHom.rTensor (dual h M).V g)) (FormalHom.const (coform h M)) n 1 =
      LinearMap.trace k M.V (FormalHom.comp (FormalHom.ofSeries (FormalSeries.toPowerSeries
        (M.ρ (drinfeldElement k S R)))) g n) := by
  let σ := (TensorProduct.comm k M.V (dual h M).V).toLinearMap
  have h1 : FormalHom.comp (FormalHom.const σ)
      (FormalHom.ofSeries (FormalSeries.toPowerSeries (tensorAction M (dual h M) R))) =
      FormalHom.comp (FormalHom.ofSeries (FormalSeries.toPowerSeries (tensorAction (dual h M) M
        (completedTensorComm k A A R)))) (FormalHom.const σ) := by
    have := intertwines_comm M (dual h M) (completedTensorComm k A A R)
    rwa [completedTensorComm_completedTensorComm] at this
  have h2 : ∀ a : FormalSeries (Module.End k M.V),
      FormalHom.comp (FormalHom.ofSeries (FormalSeries.toPowerSeries
        (FormalSeries.map (Module.End.lTensorAlgHom k M.V (dual h M).V) a))) (FormalHom.const σ) =
      FormalHom.comp (FormalHom.const σ) (FormalHom.rTensor (dual h M).V
        (FormalHom.ofSeries (FormalSeries.toPowerSeries a))) := by
    intro a
    rw [FormalHom.comp_const, FormalHom.const_comp]
    funext n
    rw [toPowerSeries_map_lTensor, FormalHom.ofSeries_apply, FormalHom.coeff_mapAlgHom_lTensor]
    exact TensorProduct.ext' fun x y => rfl
  rw [h1, ← FormalHom.comp_assoc (FormalHom.const _), const_pairing_comp_tensorAction,
    mulMap_completedTensorComm, FormalHom.comp_assoc (FormalHom.const (pairing h M)), h2,
    ← FormalHom.comp_assoc (FormalHom.const (pairing h M)), FormalHom.const_comp_const,
    FormalHom.comp_assoc (FormalHom.const _), ← FormalHom.rTensor_comp, FormalHom.const_comp,
    FormalHom.comp_const]
  exact contractLeft_comm_rTensor_copairing _

end Hadic.ModuleDual

namespace QuantumInvariant.RibbonModule

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
  {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {v : A}
  {hS : IsAntipode k Δ ε S} {hv : IsRibbonElement k Δ ε S R v} {M : RibbonModule hS hv}

open TopologicallyFreeModule FormalHom

/-- **The trace of the ribbon category.** The trace of an endomorphism `f` is the trace of the
action of `u v⁻¹` after `f`, where `u` is the Drinfeld element. -/
theorem scalar_ribbonTrace (f : M ⟶ M) :
    scalar hS hv (TensorCat.ribbonTrace (twist hS hv) f) =
      PowerSeries.mk fun n => LinearMap.trace k M.obj.V (comp (ofSeries (FormalSeries.toPowerSeries
        (M.obj.ρ (drinfeldElement k S R * Ring.inverse v)))) f.hom.1 n) := by
  have : Module.Finite k M.obj.V := M.property
  ext n
  rw [TensorCat.ribbonTrace_eq_braiding_comp_evaluation, scalar, coeff_mk, coeff_mk, map_mul,
    map_mul, ofSeries_mul, comp_assoc]
  refine Eq.trans (b := LinearMap.trace k M.obj.V (comp (ofSeries
    (FormalSeries.toPowerSeries (M.obj.ρ (drinfeldElement k S (braidElement Δ R))))) _ n))
    (ModuleDual.pairing_comm_tensorAction_coform hS M.obj (braidElement Δ R) _ n) ?_
  rw [braidElement_of_forall Δ hv.mul_comul]
  rfl

variable {ι : Type*} (b : Module.Basis ι k M.obj.V)

/-- The matrix of the action of an element of the algebra. -/
noncomputable def actMatrix (a : A) : Matrix ι ι k⟦X⟧ :=
  toMatrix b b (ofSeries (FormalSeries.toPowerSeries (M.obj.ρ a)))

/-- The matrix of the braiding of a module with itself. -/
noncomputable def braidMatrix : Matrix (ι × ι) (ι × ι) k⟦X⟧ :=
  toMatrix (b.tensorProduct b) (b.tensorProduct b) (β_ M M).hom.hom.1

/-- The basis of a tensor power by the pure tensors of vectors of a basis. -/
noncomputable def powBasis : (n : ℕ) → Module.Basis (Fin n → ι) k (BraidRep.tensorPow M n).obj.V
  | 0 => Module.Basis.singleton (Fin 0 → ι) k
  | n + 1 => (b.tensorProduct (powBasis n)).reindex (Fin.consEquiv fun _ => ι)

/-- The matrix of an endomorphism of a tensor power. -/
noncomputable def powMatrix {n : ℕ} (f : BraidRep.tensorPow M n ⟶ BraidRep.tensorPow M n) :
    Matrix (Fin n → ι) (Fin n → ι) k⟦X⟧ :=
  toMatrix (powBasis b n) (powBasis b n) f.hom.1

/-- A group-like element acts on a tensor power by the tensor power of its matrix. -/
theorem toMatrix_tensorPow_ρ {a : A} (ha : Δ a = tmul k a a) (hε : ε a = 1) : ∀ (n : ℕ)
    (x y : Fin n → ι), toMatrix (powBasis b n) (powBasis b n) (ofSeries
      (FormalSeries.toPowerSeries ((BraidRep.tensorPow M n).obj.ρ a))) x y =
        ∏ j, actMatrix b a (x j) (y j)
  | 0, x, y => by
    have h : (BraidRep.tensorPow M 0).obj.ρ a = 1 :=
      (congrArg (Algebra.ofId k⟦X⟧ (FormalSeries (Module.End k k))) hε).trans (map_one _)
    classical
    rw [h, map_one, ofSeries_one, Fin.prod_univ_zero]
    refine (congrFun (congrFun (toMatrix_const_id (powBasis b 0)) x) y).trans ?_
    rw [Subsingleton.elim x y, Matrix.one_apply_eq]
  | n + 1, x, y => by
    have h : ofSeries (FormalSeries.toPowerSeries ((BraidRep.tensorPow M (n + 1)).obj.ρ a)) =
        comp (rTensor (BraidRep.tensorPow M n).obj.V
            (ofSeries (FormalSeries.toPowerSeries (M.obj.ρ a))))
          (lTensor M.obj.V (ofSeries
            (FormalSeries.toPowerSeries ((BraidRep.tensorPow M n).obj.ρ a)))) := by
      rw [rTensor_ofSeries, lTensor_ofSeries, ← ofSeries_mul, ← toPowerSeries_map_rTensor,
        ← toPowerSeries_map_lTensor, ← map_mul, ← tensorAction_tmul, ← ha]
      rfl
    rw [h, Fin.prod_univ_succ, ← toMatrix_tensorPow_ρ ha hε n]
    exact (toMatrix_reindex _ _ _ _ _ _ _).trans
      (toMatrix_rTensor_comp_lTensor b b (powBasis b n) (powBasis b n) _ _ _ _)

theorem powMatrix_comp [Fintype ι] {n : ℕ}
    (f g : BraidRep.tensorPow M n ⟶ BraidRep.tensorPow M n) :
    powMatrix b (f ≫ g) = powMatrix b g * powMatrix b f :=
  toMatrix_comp _ _ _ g.hom.1 f.hom.1

variable [DecidableEq ι]

theorem powMatrix_id {n : ℕ} : powMatrix b (𝟙 (BraidRep.tensorPow M n)) = 1 :=
  toMatrix_const_id _

/-- The matrix of an endomorphism of all factors but the first. -/
theorem powMatrix_whiskerLeft {n : ℕ} (f : BraidRep.tensorPow M n ⟶ BraidRep.tensorPow M n)
    (x y : Fin (n + 1) → ι) :
    powMatrix b (n := n + 1) (M ◁ f) x y =
      if x 0 = y 0 then powMatrix b f (Fin.tail x) (Fin.tail y) else 0 := by
  have h : (M ◁ f).hom.1 = comp (rTensor (BraidRep.tensorPow M n).obj.V (const LinearMap.id))
      (lTensor M.obj.V f.hom.1) := by
    rw [rTensor_const_id, const_id_comp]
    rfl
  have h1 : powMatrix b (n := n + 1) (M ◁ f) x y =
      toMatrix (b.tensorProduct (powBasis b n)) (b.tensorProduct (powBasis b n))
        (comp (rTensor (BraidRep.tensorPow M n).obj.V (const LinearMap.id))
          (lTensor M.obj.V f.hom.1)) (x 0, Fin.tail x) (y 0, Fin.tail y) :=
    (toMatrix_reindex _ _ _ _ _ _ _).trans (by rw [h]; rfl)
  rw [h1, toMatrix_rTensor_comp_lTensor, toMatrix_const_id, Matrix.one_apply]
  split_ifs
  · exact one_mul _
  · exact zero_mul _

/-- The matrix of the braiding of the first two factors. -/
theorem powMatrix_braidFirst (n : ℕ) (x y : Fin (n + 2) → ι) :
    powMatrix b (n := n + 2) (BraidRep.braidFirst M (BraidRep.tensorPow M n)).hom x y =
      if Fin.tail (Fin.tail x) = Fin.tail (Fin.tail y) then
        braidMatrix b (x 0, x 1) (y 0, y 1) else 0 := by
  refine (toMatrix_reindex _ _ _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (toMatrix_assoc_rTensor b (powBasis b n) (β_ M M).hom.hom.1
    (x 0, x 1, Fin.tail (Fin.tail x)) (y 0, y 1, Fin.tail (Fin.tail y)))
  exact toMatrix_tensorProduct_reindex b (b.tensorProduct (powBasis b n))
    (Fin.consEquiv fun _ => ι) _ (x 0, Fin.tail x) (y 0, Fin.tail y)

section Field

variable {K : Type*} [Field K] (φ : k⟦X⟧ →+* K)

open IsLinkValue

/-- The braiding of two neighbouring factors acts by its matrix on the two slots. -/
theorem map_powMatrix_gen : ∀ (n : ℕ) (i : Fin n),
    (powMatrix b (n := n + 1) (BraidRep.gen M n i).hom).map φ =
      siteOp (n := n + 1) i ((braidMatrix b).map φ)
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      ext x y
      have h : Fin.tail (Fin.tail x) = Fin.tail (Fin.tail y) ↔
          ∀ j : Fin (n + 2), j.val ≠ 0 → j.val ≠ Nat.succ 0 → x j = y j := by
        refine ⟨fun h j h0 h1 => ?_, fun h => funext fun j => h _ (by simp) (by simp)⟩
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (fun h => h0 (congrArg Fin.val h))
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (fun h : j = 0 => h1 (by rw [h]; rfl))
        exact congrFun h j
      rw [Matrix.map_apply]
      refine (congrArg φ (powMatrix_braidFirst b n x y)).trans ?_
      rw [apply_ite φ, map_zero]
      exact if_congr h rfl rfl
    | succ i =>
      ext x y
      have h : (x 0 = y 0 ∧ ∀ j : Fin (n + 1), j.val ≠ i.val → j.val ≠ i.val.succ →
          Fin.tail x j = Fin.tail y j) ↔
          ∀ j : Fin (n + 2), j.val ≠ i.succ.val → j.val ≠ i.succ.val.succ → x j = y j := by
        refine ⟨fun h j h0 h1 => ?_, fun h => ⟨h 0 (by simp) (by simp), fun j h0 h1 =>
          h j.succ (by simpa using h0) (by simpa using h1)⟩⟩
        induction j using Fin.cases with
        | zero => exact h.1
        | succ j => exact h.2 j (by simpa using h0) (by simpa using h1)
      rw [Matrix.map_apply]
      refine (congrArg φ (powMatrix_whiskerLeft b (BraidRep.gen M n i).hom x y)).trans ?_
      have := congrFun (congrFun (map_powMatrix_gen n i) (Fin.tail x)) (Fin.tail y)
      rw [Matrix.map_apply] at this
      rw [apply_ite φ, map_zero, this]
      refine Eq.trans ?_ (if_congr h rfl rfl)
      rw [ite_and]
      rfl

variable [Fintype ι]

/-- The matrices of the endomorphisms of a tensor power, over a field to which the power series
are mapped. -/
noncomputable def powHom (n : ℕ) :
    End (BraidRep.tensorPow M n) →* Matrix (Fin n → ι) (Fin n → ι) K :=
  φ.mapMatrix.toMonoidHom.comp
    { toFun := powMatrix b
      map_one' := powMatrix_id b
      map_mul' := fun f g => powMatrix_comp b g f }

/-- The operator of a braid on a tensor power is the operator of its word, read backwards. -/
theorem map_powMatrix_rep {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    (powMatrix b (BraidRep.rep M n (Braid.BraidGroup.mk n (FreeGroup.mk w.reverse))).hom).map φ =
      wordOp ((braidMatrix b).map φ) w := by
  refine val_mk_reverse_eq_wordOp ((Units.map (powHom b φ n)).comp
    ((Aut.unitsEndEquivAut _).symm.toMonoidHom.comp (BraidRep.rep M n))) ?_ (fun i => ?_) w
  · refine IsUnit.of_mul_eq_one ((toMatrix (b.tensorProduct b) (b.tensorProduct b)
      (β_ M M).inv.hom.1).map φ) ?_
    have h : comp (β_ M M).hom.hom.1 (β_ M M).inv.hom.1 = const LinearMap.id :=
      congrArg (fun f : M ⊗ M ⟶ M ⊗ M => f.hom.1) (β_ M M).inv_hom_id
    have h1 : braidMatrix b * toMatrix (b.tensorProduct b) (b.tensorProduct b)
        (β_ M M).inv.hom.1 = 1 :=
      (toMatrix_comp _ _ _ _ _).symm.trans ((congrArg _ h).trans (toMatrix_const_id _))
    rw [← Matrix.map_mul, h1, Matrix.map_one _ φ.map_zero φ.map_one]
  · cases n with
    | zero => exact i.elim0
    | succ n =>
      refine Eq.trans ?_ (map_powMatrix_gen b φ n i)
      exact congrArg (fun z : Aut (BraidRep.tensorPow M (n + 1)) => (powMatrix b z.hom).map φ)
        (Braid.BraidGroup.lift_σ (n := n + 1) (BraidRep.gen M n) (BraidRep.gen_comm M n)
          (BraidRep.gen_braid M n) i)

/-- **The trace of a braid.** When `u v⁻¹` is the group-like element `a`, the trace of a braid on a
tensor power is the trace of the operator of its word, read backwards, followed by `a` on every
factor. -/
theorem map_scalar_ribbonTrace_rep {a : A} (ha : Δ a = tmul k a a) (hε : ε a = 1)
    (hav : drinfeldElement k S R * Ring.inverse v = a) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    φ (scalar hS hv (TensorCat.ribbonTrace (twist hS hv)
        (BraidRep.rep M n (Braid.BraidGroup.mk n (FreeGroup.mk w.reverse))).hom)) =
      (powOp ((actMatrix b a).map φ) * wordOp ((braidMatrix b).map φ) w :
        Matrix (Fin n → ι) (Fin n → ι) K).trace := by
  have h : (powOp ((actMatrix b a).map φ) : Matrix (Fin n → ι) (Fin n → ι) K) =
      (toMatrix (powBasis b n) (powBasis b n) (ofSeries
        (FormalSeries.toPowerSeries ((BraidRep.tensorPow M n).obj.ρ a)))).map φ := by
    ext x y
    rw [Matrix.map_apply, toMatrix_tensorPow_ρ b ha hε, map_prod]
    rfl
  rw [scalar_ribbonTrace, hav, ← trace_toMatrix (powBasis b n),
    toMatrix_comp (powBasis b n) (powBasis b n), h, ← map_powMatrix_rep, ← Matrix.map_mul]
  exact AddMonoidHom.map_trace φ.toAddMonoidHom _

end Field

end QuantumInvariant.RibbonModule
