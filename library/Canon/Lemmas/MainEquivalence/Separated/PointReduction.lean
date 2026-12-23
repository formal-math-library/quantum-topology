/-
Reductions of a torsor given by a point over a field.
-/
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.TorsorOrder
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Along
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Connections
import Canon.Lemmas.MainEquivalence.Separated.ConnectionElement

/-!
# Reductions given by points

A point of a torsor over a field gives a reduction of the torsor over this field to every closed
subgroup: the translates of the point by the subgroup.  If the connection at the point lies in the
subgroup, it keeps the functions that vanish on the reduction.

## Main definitions

* `MainEquivalence.productTorsor`: the trivial torsor over a field.
* `MainEquivalence.reductionOfPoint`: the reduction given by a point.

## Main results

* `MainEquivalence.reductionOfPoint_derivation_eq_zero`: horizontal reductions.
-/

noncomputable section

universe u

open HopfAlgebra LanglandsSpectral RightComodule RightComodule.IsAlgebraCoaction TrivSqZeroExt
open PositiveGradedBialgebra WithConv
open scoped TensorProduct

namespace MainEquivalence

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {E : Type u} [Field E] [Algebra k E]

variable (k H E) in
/-- The product of a field and the group is a torsor over the field. -/
theorem isTorsor_cofree : (isAlgebraCoaction_cofree k H E).IsTorsor E := by
  have hinv : (cofree k H E).IsInvariantOver E := fun e =>
    mem_invariants.2 (cofree_coact_tmul_one e)
  have : Nontrivial H := nontrivial_of_ne (1 : H) 0 fun h => one_ne_zero <|
    (Bialgebra.counit_one (R := k) (A := H)).symm.trans ((congrArg _ h).trans (map_zero _))
  refine ⟨hinv, inferInstance, ?_⟩
  refine (isTorsor_regular k H).bijective_relShear_of_isEquivariant _ hinv
    Algebra.TensorProduct.includeRight (LinearMap.ext fun h => (cofree_coact_one_tmul h).symm)
    (fun c => ⟨algebraMap k E c, ?_⟩) fun u v h h' => ?_
  · rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  · exact Algebra.TensorProduct.ext (AlgHom.ext h) h'

variable (k H E) in
/-- The trivial torsor over a field. -/
def productTorsor : AffineTorsor k H E where
  A := E ⊗[k] H
  coaction := cofree k H E
  isAlgebraCoaction := isAlgebraCoaction_cofree k H E
  isTorsor := isTorsor_cofree k H E

variable {S : Type u} [CommRing S] [Algebra k S] {T : AffineTorsor k H S} {π : H →ₐc[k] H'}

variable (π) in
/-- Translations of the functions on the trivial torsor that come from another one. -/
theorem cofree_coact_map {A : Type u} [CommRing A] [Algebra k A] (x : A →ₐ[k] E) (z : A ⊗[k] H) :
    (cofree k H' E).coact (Algebra.TensorProduct.map x (π : H →ₐ[k] H') z) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map x (π : H →ₐ[k] H')) (π : H →ₐ[k] H')
        ((TensorProduct.assoc k A H H).symm (Coalgebra.comul.lTensor A z)) := by
  induction z with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a h =>
    have h1 : (x a ⊗ₜ[k] π h : E ⊗[k] H') = (x a ⊗ₜ 1) * (1 ⊗ₜ π h) := by simp
    rw [Algebra.TensorProduct.map_tmul, BialgHom.coe_toAlgHom, h1,
      (isAlgebraCoaction_cofree k H' E).coact_mul, cofree_coact_tmul_one, cofree_coact_one_tmul,
      ← CoalgHomClass.map_comp_comul_apply, LinearMap.lTensor_tmul]
    induction Coalgebra.comul (R := k) h with
    | zero => simp
    | add b c hb hc => simp only [map_add, mul_add, hb, hc, TensorProduct.tmul_add]
    | tmul b c => simp

private theorem assoc_symm_lTensor_comul (a : T.A) :
    (TensorProduct.assoc k T.A H H).symm (Coalgebra.comul.lTensor T.A (T.coaction.coact a)) =
      T.coaction.coact.rTensor H (T.coaction.coact a) := by
  rw [LinearEquiv.symm_apply_eq]
  exact (LinearMap.congr_fun T.coaction.coassoc a).symm

variable (π) in
/-- A point of a torsor over a field gives a reduction to every subgroup. -/
def reductionOfPoint {ψ : S →ₐ[k] E} (x : T.A →ₐ[k] E) (hx : ∀ s, x (algebraMap S T.A s) = ψ s) :
    HomAlong π ψ T (productTorsor k H' E) where
  toAlgHom := (Algebra.TensorProduct.map x (π : H →ₐ[k] H')).comp T.isAlgebraCoaction.algHom
  coact_apply a := by
    refine (cofree_coact_map π x (T.coaction.coact a)).trans ?_
    rw [assoc_symm_lTensor_comul]
    induction T.coaction.coact a with
    | zero => simp only [map_zero]; rfl
    | add b c hb hc => simp only [map_add, hb, hc]; rfl
    | tmul b c => rfl
  map_algebraMap s := by
    change Algebra.TensorProduct.map x (π : H →ₐ[k] H') (T.coaction.coact (algebraMap S T.A s)) = _
    rw [mem_invariants.1 (T.isTorsor.isInvariantOver s), Algebra.TensorProduct.map_tmul, hx,
      map_one]
    rfl

/-- The functions that vanish on a reduction vanish on its translates by the subgroup. -/
theorem map_act_eq_zero {B : Type u} [CommRing B] [Algebra k B] {x : T.A →ₐ[k] B}
    {c : WithConv (H →ₐ[k] B)} (hπ : Function.Surjective π) (hc : ∀ h, π h = 0 → c.ofConv h = 0)
    {a : T.A} (ha : Algebra.TensorProduct.map x (π : H →ₐ[k] H') (T.coaction.coact a) = 0) :
    Algebra.TensorProduct.map (T.isAlgebraCoaction.act x c) (π : H →ₐ[k] H')
      (T.coaction.coact a) = 0 := by
  let c₀ : H' →ₐ[k] B := (π : H →ₐ[k] H').liftOfSurjective hπ c.ofConv hc
  have hc₀ : ∀ h, c₀ (π h) = c.ofConv h :=
    DFunLike.congr_fun ((π : H →ₐ[k] H').liftOfSurjective_comp hπ c.ofConv hc)
  let Φ : B ⊗[k] H' →ₐ[k] B ⊗[k] H' := Algebra.TensorProduct.productMap
    Algebra.TensorProduct.includeLeft
    ((Algebra.TensorProduct.map c₀ (AlgHom.id k H')).comp (Bialgebra.comulAlgHom k H'))
  have h1 : ∀ z : T.A ⊗[k] H, Algebra.TensorProduct.map (Algebra.TensorProduct.productMap x
      c.ofConv) (π : H →ₐ[k] H') ((TensorProduct.assoc k T.A H H).symm
        (Coalgebra.comul.lTensor T.A z)) = Φ (Algebra.TensorProduct.map x (π : H →ₐ[k] H') z) :=
    fun z => by
      induction z with
      | zero => simp only [map_zero]
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul t h =>
        rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.productMap_apply_tmul,
          AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, BialgHom.coe_toAlgHom,
          ← CoalgHomClass.map_comp_comul_apply, LinearMap.lTensor_tmul]
        induction Coalgebra.comul (R := k) h with
        | zero => simp
        | add b c hb hc => simp only [map_add, mul_add, hb, hc, TensorProduct.tmul_add]
        | tmul b c => simp [hc₀]
  have h2 := h1 (T.coaction.coact a)
  rw [ha, map_zero, assoc_symm_lTensor_comul] at h2
  rw [← h2]
  induction T.coaction.coact a with
  | zero => simp only [map_zero]
  | add b c hb hc => simp only [map_add, hb, hc]
  | tmul b c => rfl

variable {d : Derivation k S S}
  {δ : Derivation k T.A T.A} {ψ : S →ₐ[k] E} {x : T.A →ₐ[k] E}

/-- **The functions that vanish on a horizontal reduction** are stable under the connection. -/
theorem reductionOfPoint_derivation_eq_zero (hπ : Function.Surjective π)
    (hδ : T.IsConnectionOver d δ) (hx : ∀ s, x (algebraMap S T.A s) = ψ s) {D : Derivation k E E}
    {c : Points k H (DualNumber E)} (hc : IsConnectionAt T.isAlgebraCoaction δ D x c)
    (hcπ : ∀ h, π h = 0 → pointHom c h = 0) {a : T.A}
    (ha : (reductionOfPoint π x hx).toAlgHom a = 0) :
    (reductionOfPoint π x hx).toAlgHom (δ a) = 0 := by
  have h1 : Algebra.TensorProduct.map ((flow D).comp x) (π : H →ₐ[k] H') (T.coaction.coact a) =
      0 := by
    rw [← AlgHom.id_comp (π : H →ₐ[k] H'), Algebra.TensorProduct.map_comp, AlgHom.comp_apply]
    exact (congrArg _ ha).trans (map_zero _)
  have h2 := map_act_eq_zero hπ hcπ h1
  rw [hc] at h2
  let s : DualNumber E →ₗ[k] E := (TrivSqZeroExt.sndHom E E).restrictScalars k
  have h3 : ∀ z : T.A ⊗[k] H, Algebra.TensorProduct.map x (π : H →ₐ[k] H')
      (δ.toLinearMap.rTensor H z) =
        s.rTensor H' (Algebra.TensorProduct.map (displace δ x) (π : H →ₐ[k] H') z) := fun z => by
    induction z with
    | zero => simp only [map_zero]
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul t h => simp [s]
  change Algebra.TensorProduct.map x (π : H →ₐ[k] H') (T.coaction.coact (δ a)) = 0
  rw [show T.coaction.coact (δ a) = _ from (hδ.isEquivariant.apply a).symm, h3, h2, map_zero]

end MainEquivalence
