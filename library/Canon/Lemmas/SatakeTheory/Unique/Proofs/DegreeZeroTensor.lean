import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.WeightLines
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.GeneratingLineBundle

/-!
# Tensor products of comodules in degree zero

A complex of comodules in degree zero is a comodule.  The tensor product of two finite-dimensional
ones, as complexes, is the tensor product of vector spaces with the product coaction.

## Main results

* `SatakeTheory.nonempty_tensorPoint_iso`: the comparison, in the form of an isomorphism with any
  complex in degree zero that carries the tensor product.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ComoduleComplex DerivedGeometry.ComoduleTuple
  DerivedGeometry.Koszul
open scoped TensorProduct

namespace SatakeTheory

section Pair

variable {S : Finset (Fin 2)} {F : Fin 2 → Type*}

/-- A pair as a family on positions. -/
def pairOf (S : Finset (Fin 2)) (x : F 0) (y : F 1) : ∀ a : {a // a ∈ S}, F a.1 :=
  fun a => (Fin.cons x (Fin.cons y fun i => i.elim0) : ∀ a, F a) a.1

/-- Changing the first member of a pair. -/
theorem update_pairOf_zero (h : 0 ∈ S) (x x' : F 0) (y : F 1) :
    Function.update (pairOf S x y) ⟨0, h⟩ x' = pairOf S x' y := by
  refine funext fun ⟨a, ha⟩ => ?_
  fin_cases a
  · exact Function.update_self _ _ _
  · exact Function.update_of_ne (fun e => by simpa using congrArg Subtype.val e) _ _

/-- Changing the second member of a pair. -/
theorem update_pairOf_one (h : 1 ∈ S) (x : F 0) (y y' : F 1) :
    Function.update (pairOf S x y) ⟨1, h⟩ y' = pairOf S x y' := by
  refine funext fun ⟨a, ha⟩ => ?_
  fin_cases a
  · exact Function.update_of_ne (fun e => by simpa using congrArg Subtype.val e) _ _
  · exact Function.update_self _ _ _

/-- A family on the positions is a pair. -/
theorem eq_pairOf (h₀ : 0 ∈ S) (h₁ : 1 ∈ S) (v : ∀ a : {a // a ∈ S}, F a.1) :
    v = pairOf S (v ⟨0, h₀⟩) (v ⟨1, h₁⟩) := by
  refine funext fun ⟨a, ha⟩ => ?_
  fin_cases a <;> rfl

end Pair

variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Bialgebra k B]
  {M N T : ComoduleComplex k B}

/-- A complex in degree zero has nothing in the other degrees. -/
theorem deg_eq_bot_of_deg_zero_eq_top (hM : M.deg 0 = ⊤) {n : ℤ} (hn : n ≠ 0) : M.deg n = ⊥ :=
  disjoint_top.1 (hM ▸ M.isInternal.submodule_iSupIndep.pairwiseDisjoint hn)

/-- A complex in degree zero has no differential. -/
theorem diff_eq_zero_of_deg_zero_eq_top (hM : M.deg 0 = ⊤) : M.diff = 0 :=
  LinearMap.ext fun x => (Submodule.mem_bot k).1
    ((deg_eq_bot_of_deg_zero_eq_top hM (n := 0 - 1) (by omega)).le
      (M.d_mem (hM.symm.le (Submodule.mem_top (x := x)))))

variable (S : Finset (Fin 2)) (h₀ : 0 ∈ S) (h₁ : 1 ∈ S) (hM : M.deg 0 = ⊤) (hN : N.deg 0 = ⊤)

/-- The members of degree zero of two complexes in degree zero. -/
def degreeZeroPair (x : M.toComod.carrier) (y : N.toComod.carrier) :
    ∀ a : {a // a ∈ S}, (![M, N] a.1).deg ((0 : {a // a ∈ S} → ℤ) a) :=
  pairOf (F := fun a => (![M, N] a).deg 0) S ⟨x, hM.symm.le Submodule.mem_top⟩
    ⟨y, hN.symm.le Submodule.mem_top⟩

include h₀ h₁ in
/-- The universal bilinear map of two complexes in degree zero. -/
def degreeZeroTensor : M.toComod.carrier ⊗[k] N.toComod.carrier →ₗ[k]
    (ComoduleComplex.tensor ![M, N] S).toComod.carrier :=
  let f := evalAt (tensorMap ![M, N] S) 0
  let x₁ : M.toComod.carrier → M.deg 0 := fun x => ⟨x, hM.symm.le Submodule.mem_top⟩
  let y₁ : N.toComod.carrier → N.deg 0 := fun y => ⟨y, hN.symm.le Submodule.mem_top⟩
  have e₀ : ∀ x x' y, Function.update (degreeZeroPair S hM hN x y) ⟨0, h₀⟩ (x₁ x') =
      degreeZeroPair S hM hN x' y := fun _ _ _ => update_pairOf_zero h₀ _ _ _
  have e₁ : ∀ x y y', Function.update (degreeZeroPair S hM hN x y) ⟨1, h₁⟩ (y₁ y') =
      degreeZeroPair S hM hN x y' := fun _ _ _ => update_pairOf_one h₁ _ _ _
  TensorProduct.lift (LinearMap.mk₂ k (fun x y => f (degreeZeroPair S hM hN x y))
    (fun x x' y => by
      have h := f.map_update_add (degreeZeroPair S hM hN x y) ⟨0, h₀⟩ (x₁ x) (x₁ x')
      rw [e₀, e₀] at h
      exact (congrArg f (e₀ x (x + x') y)).symm.trans h)
    (fun c x y => by
      have h := f.map_update_smul (degreeZeroPair S hM hN x y) ⟨0, h₀⟩ c (x₁ x)
      rw [e₀] at h
      exact (congrArg f (e₀ x (c • x) y)).symm.trans h)
    (fun x y y' => by
      have h := f.map_update_add (degreeZeroPair S hM hN x y) ⟨1, h₁⟩ (y₁ y) (y₁ y')
      rw [e₁, e₁] at h
      exact (congrArg f (e₁ x y (y + y'))).symm.trans h)
    (fun c x y => by
      have h := f.map_update_smul (degreeZeroPair S hM hN x y) ⟨1, h₁⟩ c (y₁ y)
      rw [e₁] at h
      exact (congrArg f (e₁ x y (c • y))).symm.trans h))

/-- The map of tensors on a pure tensor. -/
theorem degreeZeroTensor_tmul (x : M.toComod.carrier) (y : N.toComod.carrier) :
    degreeZeroTensor S h₀ h₁ hM hN (x ⊗ₜ y) =
      evalAt (tensorMap ![M, N] S) 0 (degreeZeroPair S hM hN x y) :=
  rfl

/-- Every tensor is a sum of values of the universal bilinear map. -/
theorem surjective_degreeZeroTensor : Function.Surjective (degreeZeroTensor S h₀ h₁ hM hN) := by
  refine LinearMap.range_eq_top.1 (eq_top_iff.2
    ((tensorBasis ![M, N] S).span_eq.symm.le.trans (Submodule.span_le.2 ?_)))
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, tensorBasis_apply]
  have hi : (fun a : {a // a ∈ S} => (i a).1) = 0 := funext fun a => by
    by_contra hne
    refine ((![M, N] a.1).basisIn _).ne_zero (i a).2 (Subtype.ext ((Submodule.mem_bot k).1
      ((?_ : (![M, N] a.1).deg (i a).1 = ⊥).le ((![M, N] a.1).basisIn _ (i a).2).2)))
    obtain ⟨a, ha⟩ := a
    fin_cases a
    · exact deg_eq_bot_of_deg_zero_eq_top hM hne
    · exact deg_eq_bot_of_deg_zero_eq_top hN hne
  suffices ∀ d, d = 0 → ∀ x : ∀ a : {a // a ∈ S}, (![M, N] a.1).deg (d a),
      evalAt (tensorMap ![M, N] S) d x ∈ LinearMap.range (degreeZeroTensor S h₀ h₁ hM hN) from
    this _ hi _
  rintro _ rfl x
  refine ⟨(x ⟨0, h₀⟩).1 ⊗ₜ (x ⟨1, h₁⟩).1,
    (degreeZeroTensor_tmul S h₀ h₁ hM hN (x ⟨0, h₀⟩).1 (x ⟨1, h₁⟩).1).trans ?_⟩
  exact congrArg _ (eq_pairOf (F := fun a => (![M, N] a).deg 0) h₀ h₁ x).symm

/-- The dimension of the tensor product of two complexes. -/
theorem finrank_tensor_pair :
    Module.finrank k (ComoduleComplex.tensor ![M, N] Finset.univ).toComod.carrier =
      Module.finrank k M.toComod.carrier * Module.finrank k N.toComod.carrier := by
  rw [Module.finrank_eq_nat_card_basis (tensorBasis ![M, N] Finset.univ),
    Module.finrank_eq_nat_card_basis M.adaptedBasis,
    Module.finrank_eq_nat_card_basis N.adaptedBasis, Nat.card_pi]
  exact (Finset.prod_coe_sort Finset.univ
    fun a => Nat.card (Σ n, (![M, N] a).IndexIn n)).trans (Fin.prod_univ_two _)

/-- The extension of the universal bilinear map to tensors with functions. -/
theorem evalTensor_pairOf (t₀ : M.deg 0 ⊗[k] B) (t₁ : N.deg 0 ⊗[k] B) :
    evalTensor (tensorMap ![M, N] S) 0 B
        (pairOf (F := fun a => (![M, N] a).deg 0 ⊗[k] B) S t₀ t₁) =
      TensorProduct.map (degreeZeroTensor S h₀ h₁ hM hN) (LinearMap.mul' k B)
        (TensorProduct.tensorTensorTensorComm k _ _ _ _
          ((M.deg 0).subtype.rTensor B t₀ ⊗ₜ[k] (N.deg 0).subtype.rTensor B t₁)) := by
  let g := evalTensor (tensorMap ![M, N] S) 0 B
  let p := pairOf (F := fun a => (![M, N] a).deg 0 ⊗[k] B) S
  have e₀ : ∀ x x' y, Function.update (p x y) ⟨0, h₀⟩ x' = p x' y := fun _ _ _ =>
    update_pairOf_zero (F := fun a => (![M, N] a).deg 0 ⊗[k] B) h₀ _ _ _
  have e₁ : ∀ x y y', Function.update (p x y) ⟨1, h₁⟩ y' = p x y' := fun _ _ _ =>
    update_pairOf_one (F := fun a => (![M, N] a).deg 0 ⊗[k] B) h₁ _ _ _
  change g (p t₀ t₁) = _
  induction t₀ with
  | zero =>
    rw [map_zero, TensorProduct.zero_tmul, map_zero, map_zero]
    exact g.map_coord_zero ⟨0, h₀⟩ rfl
  | add x x' hx hx' =>
    refine ((congrArg g (e₀ x (x + x') t₁)).symm.trans
      (g.map_update_add (p x t₁) ⟨0, h₀⟩ x x')).trans ((congrArg₂ (· + ·)
        ((congrArg g (e₀ x x t₁)).trans hx) ((congrArg g (e₀ x x' t₁)).trans hx')).trans ?_)
    rw [map_add, TensorProduct.add_tmul, map_add, map_add]
  | tmul v r =>
    induction t₁ with
    | zero =>
      rw [map_zero, TensorProduct.tmul_zero, map_zero, map_zero]
      exact g.map_coord_zero ⟨1, h₁⟩ rfl
    | add y y' hy hy' =>
      refine ((congrArg g (e₁ (v ⊗ₜ r) y (y + y'))).symm.trans
        (g.map_update_add (p (v ⊗ₜ r) y) ⟨1, h₁⟩ y y')).trans ((congrArg₂ (· + ·)
          ((congrArg g (e₁ (v ⊗ₜ r) y y)).trans hy)
          ((congrArg g (e₁ (v ⊗ₜ r) y y')).trans hy')).trans ?_)
      rw [map_add, TensorProduct.tmul_add, map_add, map_add]
    | tmul w s =>
      let v₀ := pairOf (F := fun a => (![M, N] a).deg 0) S v w
      let r₀ := pairOf (F := fun _ => B) S r s
      have hp : p (v ⊗ₜ r) (w ⊗ₜ s) = fun a => v₀ a ⊗ₜ r₀ a := funext fun ⟨a, ha⟩ => by
        fin_cases a <;> rfl
      have hr : ∏ a, r₀ a = r * s := by
        obtain rfl : S = Finset.univ := Finset.eq_univ_of_forall fun a => by
          fin_cases a <;> assumption
        exact (Finset.prod_coe_sort Finset.univ fun a =>
          (Fin.cons r (Fin.cons s fun i => i.elim0) : Fin 2 → B) a).trans (Fin.prod_univ_two _)
      refine (congrArg g hp).trans ((evalTensor_tmul _ _ _ v₀ r₀).trans ?_)
      rw [hr]
      rfl

/-- The coaction on the tensor product of two complexes in degree zero. -/
theorem coact_degreeZeroTensor (x : M.toComod.carrier) (y : N.toComod.carrier) :
    (ComoduleComplex.tensor ![M, N] S).toComod.coact (degreeZeroTensor S h₀ h₁ hM hN (x ⊗ₜ y)) =
      TensorProduct.map (degreeZeroTensor S h₀ h₁ hM hN) (LinearMap.mul' k B)
        (TensorProduct.tensorTensorTensorComm k _ _ _ _
          (M.toComod.coact x ⊗ₜ[k] N.toComod.coact y)) := by
  let x₀ : M.deg 0 := ⟨x, hM.symm.le Submodule.mem_top⟩
  let y₀ : N.deg 0 := ⟨y, hN.symm.le Submodule.mem_top⟩
  rw [degreeZeroTensor_tmul]
  refine ((isEquivariant_iff _).1 (isEquivariant_tensorMap ![M, N] S) _ _).trans
    (Eq.trans (congrArg _ (funext fun ⟨a, ha⟩ => ?_))
      ((evalTensor_pairOf S h₀ h₁ hM hN ((M.piece 0).coact x₀) ((N.piece 0).coact y₀)).trans ?_))
  · fin_cases a <;> rfl
  · rw [M.rTensor_subtype_piece_coact, N.rTensor_subtype_piece_coact]

/-- **The tensor product of two finite-dimensional comodules in degree zero** is the tensor product
of vector spaces with the product coaction. -/
theorem nonempty_tensorPoint_iso [Module.Finite k M.toComod.carrier]
    [Module.Finite k N.toComod.carrier] (hM : M.deg 0 = ⊤) (hN : N.deg 0 = ⊤) (hT : T.deg 0 = ⊤)
    (e : M.toComod.carrier ⊗[k] N.toComod.carrier ≃ₗ[k] T.toComod.carrier)
    (he : ∀ x y, T.toComod.coact (e (x ⊗ₜ y)) =
      TensorProduct.map e.toLinearMap (LinearMap.mul' k B)
        (TensorProduct.tensorTensorTensorComm k _ _ _ _
          (M.toComod.coact x ⊗ₜ[k] N.toComod.coact y))) :
    Nonempty (tensorPoint ![M, N] ≅ DerivedGeometry.ComoduleTuple.point T) := by
  unfold tensorPoint
  rw [LanglandsStatement.fibre_fold_eq_univ 2]
  let ψ := degreeZeroTensor Finset.univ (Finset.mem_univ _) (Finset.mem_univ _) hM hN
  have hs : Function.Surjective ψ := surjective_degreeZeroTensor _ _ _ hM hN
  have : Module.Finite k (ComoduleComplex.tensor ![M, N] Finset.univ).toComod.carrier :=
    Module.Finite.of_surjective ψ hs
  have hi : Function.Injective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((Module.finrank_tensorProduct ..).trans finrank_tensor_pair.symm)).2 hs
  let φ := (LinearEquiv.ofBijective ψ ⟨hi, hs⟩).symm.trans e
  have hφ : ∀ t, φ (ψ t) = e t := fun t =>
    congrArg e ((LinearEquiv.ofBijective ψ ⟨hi, hs⟩).symm_apply_apply t)
  have h0 : (ComoduleComplex.tensor ![M, N] Finset.univ).deg 0 = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨t, rfl⟩ := hs x
    induction t with
    | zero => rw [map_zero]; exact zero_mem _
    | add t t' ht ht' => rw [map_add]; exact add_mem (ht trivial) (ht' trivial)
    | tmul x y =>
      have := toFun_fillTuple_mem (tensorMap ![M, N] Finset.univ) 0
        (degreeZeroPair Finset.univ hM hN x y)
      rwa [Finset.sum_congr rfl fun a _ => Pi.zero_apply a, Finset.sum_const_zero] at this
  refine ⟨(ComoduleTuple.toCochainFunctor k _).preimageIso (toCochainIsoOfEquiv φ (fun n => ?_)
    (fun x => ?_) fun x => ?_)⟩
  · by_cases hn : n = 0
    · subst hn
      rw [h0, hT, Submodule.map_top]
      exact LinearMap.range_eq_top.2 φ.surjective
    · rw [deg_eq_bot_of_deg_zero_eq_top h0 hn, deg_eq_bot_of_deg_zero_eq_top hT hn,
        Submodule.map_bot]
  · obtain ⟨t, rfl⟩ := hs x
    rw [hφ]
    induction t with
    | zero => simp only [map_zero]
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul x y =>
      rw [he, coact_degreeZeroTensor, LinearMap.rTensor, ← LinearMap.comp_apply,
        ← TensorProduct.map_comp, LinearMap.id_comp]
      exact congrArg (fun f => TensorProduct.map f _ _) (LinearMap.ext fun t => (hφ t).symm)
  · rw [diff_eq_zero_of_deg_zero_eq_top h0, diff_eq_zero_of_deg_zero_eq_top hT]
    exact map_zero φ

end SatakeTheory

end
