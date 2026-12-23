import Canon.Other.Proofs.Lemmas.Algebra.Homology.SimplexCochains
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# Tensor powers of the simplicial group of cocycles

The `j`-th tensor power of the simplicial group of cocycles of degree `m` has no homology outside
degree `j * m`: tensoring with the cocycles of degree `m + 1` shifts degrees by one, the cochains
between them being contractible.

## Main definitions

* `Canon.tensorSimplicial`, `Canon.tensorPowerSimplicial`: the levelwise products and powers.

## Main results

* `Canon.isExactFacesAt_tensorPower_cocycles`
-/

open CategoryTheory Simplicial Opposite
open scoped TensorProduct

namespace Canon

/-- The product of two maps of abelian groups on the tensor products. -/
noncomputable def intTensorMap {A A' B B' : Type*} [AddCommGroup A] [AddCommGroup A']
    [AddCommGroup B] [AddCommGroup B'] (f : A →+ A') (g : B →+ B') : A ⊗[ℤ] B →+ A' ⊗[ℤ] B' :=
  (TensorProduct.map f.toIntLinearMap g.toIntLinearMap).toAddMonoidHom

@[simp]
theorem intTensorMap_tmul {A A' B B' : Type*} [AddCommGroup A] [AddCommGroup A'] [AddCommGroup B]
    [AddCommGroup B'] (f : A →+ A') (g : B →+ B') (a : A) (b : B) :
    intTensorMap f g (a ⊗ₜ b) = f a ⊗ₜ g b :=
  rfl

/-- Maps out of a tensor product agree once they do on pure tensors. -/
theorem intTensorHom_ext {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f g : A ⊗[ℤ] B →+ C} (h : ∀ a b, f (a ⊗ₜ b) = g (a ⊗ₜ b)) : f = g :=
  AddMonoidHom.ext fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => exact h a b
    | add a b ha hb => simp only [map_add, ha, hb]

/-- The levelwise tensor product of simplicial abelian groups. -/
noncomputable def tensorSimplicial (X Y : SimplicialObject AddCommGrpCat.{0}) :
    SimplicialObject AddCommGrpCat.{0} where
  obj n := AddCommGrpCat.of (X.obj n ⊗[ℤ] Y.obj n)
  map f := AddCommGrpCat.ofHom (intTensorMap (X.map f).hom (Y.map f).hom)
  map_id _ := AddCommGrpCat.hom_ext (intTensorHom_ext fun a b ↦ by simp)
  map_comp _ _ := AddCommGrpCat.hom_ext (intTensorHom_ext fun a b ↦ by simp)

/-- The product of maps of simplicial abelian groups. -/
noncomputable def tensorSimplicialMap {X X' Y Y' : SimplicialObject AddCommGrpCat.{0}}
    (f : X ⟶ X') (g : Y ⟶ Y') : tensorSimplicial X Y ⟶ tensorSimplicial X' Y' where
  app n := AddCommGrpCat.ofHom (intTensorMap (f.app n).hom (g.app n).hom)
  naturality _ _ α := AddCommGrpCat.hom_ext (intTensorHom_ext fun a b ↦
    congrArg₂ (· ⊗ₜ ·) congr($(f.naturality α).hom a) congr($(g.naturality α).hom b))

/-- The levelwise tensor power of a simplicial abelian group. -/
noncomputable def tensorPowerSimplicial (X : SimplicialObject AddCommGrpCat.{0}) (j : ℕ) :
    SimplicialObject AddCommGrpCat.{0} where
  obj n := AddCommGrpCat.of (⨂[ℤ]^j (X.obj n))
  map f := AddCommGrpCat.ofHom
    (PiTensorProduct.map fun _ : Fin j ↦ (X.map f).hom.toIntLinearMap).toAddMonoidHom
  map_id _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ by
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r a => simp
    | add a b ha hb => simp only [map_add, ha, hb])
  map_comp _ _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ by
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r a => simp
    | add a b ha hb => simp only [map_add, ha, hb])

theorem IsExactFacesAt.of_iso {X Y : SimplicialObject AddCommGrpCat.{0}} (e : X ≅ Y) {q : ℕ}
    (h : IsExactFacesAt X q) : IsExactFacesAt Y q := fun z hz ↦ by
  obtain ⟨u, hu⟩ := h (app_mem_faceCycles e.inv hz)
  refine ⟨(e.hom.app _).hom u, ?_⟩
  rw [faceBoundary_app, hu]
  exact congr($(e.inv_hom_id_app (op ⦋q⦌)).hom z)

section Shift

variable (m : ℕ) (X : SimplicialObject AddCommGrpCat.{0})

theorem isExactFacesAt_tensor_cochains (q : ℕ) :
    IsExactFacesAt (tensorSimplicial (simplexCochainGroup m) X) q := fun z hz ↦ by
  have h := sub_mem_range_faceBoundary_of_interval (𝟙 (tensorSimplicial (simplexCochainGroup m) X))
    (tensorSimplicialMap 0 (𝟙 X))
    (fun {n} t ↦ AddCommGrpCat.ofHom (intTensorMap (simplexScale m t) (AddMonoidHom.id _)))
    (fun {m' n'} α t ↦ AddCommGrpCat.hom_ext (intTensorHom_ext fun a b ↦
      congrArg (· ⊗ₜ _) (simplexScale_natural α t a)))
    (fun n ↦ AddCommGrpCat.hom_ext (intTensorHom_ext fun a b ↦
      congrArg (· ⊗ₜ b) (DFunLike.congr_fun simplexScale_zero a).symm))
    (fun n ↦ AddCommGrpCat.hom_ext (intTensorHom_ext fun a b ↦
      congrArg (· ⊗ₜ b) (DFunLike.congr_fun simplexScale_one a).symm)) hz
  have h0 : ((tensorSimplicialMap (0 : simplexCochainGroup m ⟶ simplexCochainGroup m) (𝟙 X)).app
      (op ⦋q⦌)).hom = 0 := intTensorHom_ext fun a b ↦ TensorProduct.zero_tmul _ _
  rw [h0, AddMonoidHom.zero_apply, sub_zero] at h
  exact h

/-- The retraction of the cochains onto the cocycles along the cone. -/
def simplexCocycles.retraction (q : ℕ) : (SimplexFace m q → ℤ) →+ simplexCocycles m q :=
  (AddMonoidHom.id _ - ((simplexCone m q).comp (simplexCoboundary m q))).codRestrict _ fun c ↦ by
    show simplexCoboundary m q (c - simplexCone m q _) = 0
    rw [map_sub, sub_eq_zero]
    exact (simplexCoboundary_simplexCone (simplexCoboundary_simplexCoboundary c)).symm

theorem simplexCocycles.retraction_coe {q : ℕ} (c : simplexCocycles m q) :
    retraction m q c.1 = c := Subtype.ext <| by
  show c.1 - simplexCone m q (simplexCoboundary m q c.1) = c.1
  rw [show simplexCoboundary m q c.1 = 0 from c.2, map_zero, sub_zero]

theorem intTensorMap_retraction (q : ℕ)
    (a : (tensorSimplicial (simplexCocycleGroup m) X) _⦋q⦌) :
    intTensorMap (simplexCocycles.retraction m q) (AddMonoidHom.id (X _⦋q⦌))
      (((tensorSimplicialMap (simplexCocycleGroup.incl m) (𝟙 X)).app (op ⦋q⦌)).hom a) = a :=
  DFunLike.congr_fun (f := (intTensorMap (simplexCocycles.retraction m q) (AddMonoidHom.id _)).comp
    ((tensorSimplicialMap (simplexCocycleGroup.incl m) (𝟙 X)).app (op ⦋q⦌)).hom)
    (g := AddMonoidHom.id _)
    (intTensorHom_ext fun c b ↦ congrArg (· ⊗ₜ b) (simplexCocycles.retraction_coe m c)) a

/-- Tensoring with the cocycles one degree up shifts the degrees with homology by one. -/
theorem isExactFacesAt_tensor_cocycles_succ {s : ℕ}
    (h : ∀ q, q ≠ s → IsExactFacesAt (tensorSimplicial (simplexCocycleGroup m) X) q) {q : ℕ}
    (hq : q ≠ s + 1) : IsExactFacesAt (tensorSimplicial (simplexCocycleGroup (m + 1)) X) q := by
  intro z hz
  let P := tensorSimplicialMap (simplexCocycleGroup.ofCochain m) (𝟙 X)
  let I := tensorSimplicialMap (simplexCocycleGroup.incl m) (𝟙 X)
  let S : ∀ q, (tensorSimplicial (simplexCocycleGroup (m + 1)) X) _⦋q⦌ →+
      (tensorSimplicial (simplexCochainGroup m) X) _⦋q⦌ := fun q ↦ intTensorMap
    ((simplexCone m q).comp (simplexCocycles (m + 1) q).subtype) (AddMonoidHom.id _)
  obtain ⟨y, rfl⟩ : ∃ y, (P.app (op ⦋q⦌)).hom y = z :=
    ⟨S q z, DFunLike.congr_fun (f := (P.app (op ⦋q⦌)).hom.comp (S q)) (g := AddMonoidHom.id _)
      (intTensorHom_ext fun c b ↦
        congrArg (· ⊗ₜ b) (Subtype.ext (simplexCoboundary_simplexCone c.2))) z⟩
  cases q with
  | zero =>
    obtain ⟨u, hu⟩ := isExactFacesAt_tensor_cochains m X 0 (show y ∈ faceCycles _ 0 from trivial)
    exact ⟨(P.app _).hom u, by rw [faceBoundary_app, hu]⟩
  | succ q =>
    let R : (tensorSimplicial (simplexCochainGroup m) X) _⦋q⦌ →+
        (tensorSimplicial (simplexCocycleGroup m) X) _⦋q⦌ :=
      intTensorMap (simplexCocycles.retraction m q) (AddMonoidHom.id _)
    have hsplit : ∀ w, (I.app (op ⦋q⦌)).hom (R w) + S q ((P.app (op ⦋q⦌)).hom w) = w :=
      DFunLike.congr_fun (f := (I.app (op ⦋q⦌)).hom.comp R + (S q).comp (P.app (op ⦋q⦌)).hom)
        (g := AddMonoidHom.id _) (intTensorHom_ext fun c b ↦
          (TensorProduct.add_tmul _ _ b).symm.trans (congrArg (· ⊗ₜ b)
            (sub_add_cancel c (simplexCone m q (simplexCoboundary m q c)))))
    have hy : (P.app (op ⦋q⦌)).hom (faceBoundary _ q y) = 0 :=
      (faceBoundary_app P y).symm.trans hz
    obtain ⟨a, ha⟩ : ∃ a, (I.app (op ⦋q⦌)).hom a = faceBoundary _ q y :=
      ⟨_, by have := hsplit (faceBoundary _ q y); rwa [hy, map_zero, add_zero] at this⟩
    have hac : a ∈ faceCycles (tensorSimplicial (simplexCocycleGroup m) X) q := by
      cases q with
      | zero => trivial
      | succ q =>
        show faceBoundary _ q a = 0
        have e : ∀ b, (I.app (op ⦋q⦌)).hom b = 0 → b = 0 := fun b hb ↦
          (intTensorMap_retraction m X q b).symm.trans ((congrArg _ hb).trans
            (map_zero (intTensorMap (simplexCocycles.retraction m q) (AddMonoidHom.id (X _⦋q⦌)))))
        exact e _ ((faceBoundary_app I a).symm.trans
          ((congrArg _ ha).trans (faceBoundary_faceBoundary _ y)))
    obtain ⟨b, rfl⟩ := h q (by omega) hac
    have hy' : y - (I.app _).hom b ∈ faceCycles _ (q + 1) := by
      show faceBoundary _ q _ = 0
      rw [map_sub, faceBoundary_app, ha, sub_self]
    obtain ⟨u, hu⟩ := isExactFacesAt_tensor_cochains m X (q + 1) hy'
    refine ⟨(P.app _).hom u, ?_⟩
    rw [faceBoundary_app, hu, map_sub, sub_eq_self]
    exact DFunLike.congr_fun (f := (P.app (op ⦋q + 1⦌)).hom.comp (I.app (op ⦋q + 1⦌)).hom) (g := 0)
      (intTensorHom_ext fun c d ↦ by
        show simplexCocycles.ofCochain m (q + 1) c.1 ⊗ₜ[ℤ] d = 0
        rw [simplexCocycles.ofCochain_eq_zero.2 c.2, TensorProduct.zero_tmul]) b

/-- The cocycles of degree zero are constant. -/
noncomputable def tensorCocyclesZeroIso :
    tensorSimplicial (simplexCocycleGroup 0) X ≅ X :=
  NatIso.ofComponents
    (fun n ↦ AddEquiv.toAddCommGrpIso
      (((TensorProduct.congr (simplexCocycles.zeroEquiv n.unop.len).toIntLinearEquiv
        (LinearEquiv.refl ℤ (X.obj n))).trans (TensorProduct.lid ℤ (X.obj n))).toAddEquiv))
    fun {n n'} α ↦ AddCommGrpCat.hom_ext (intTensorHom_ext fun c b ↦ by
      show simplexCocycles.zeroEquiv n'.unop.len (simplexCocycles.pull α.unop.toOrderHom c) •
          (X.map α).hom b =
        (X.map α).hom (simplexCocycles.zeroEquiv n.unop.len c • b)
      rw [map_zsmul]
      congr 1
      obtain ⟨k, rfl⟩ := (simplexCocycles.zeroEquiv n.unop.len).symm.surjective c
      rw [AddEquiv.apply_symm_apply]
      exact degenerateExtend_const (q := n.unop.len) k (α.unop.toOrderHom.comp
        (OrderEmbedding.ofStrictMono (fun _ : Fin 1 ↦ (0 : Fin (n'.unop.len + 1)))
          fun a b h ↦ absurd h (by rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
                                   exact lt_irrefl _)).toOrderHom))

/-- Tensoring with the cocycles of degree `m` shifts the degrees with homology by `m`. -/
theorem isExactFacesAt_tensor_cocycles {s : ℕ} (h : ∀ q, q ≠ s → IsExactFacesAt X q) :
    ∀ (m : ℕ) {q : ℕ}, q ≠ s + m → IsExactFacesAt (tensorSimplicial (simplexCocycleGroup m) X) q
  | 0, q, hq => (h q hq).of_iso (tensorCocyclesZeroIso X).symm
  | m + 1, _, hq => isExactFacesAt_tensor_cocycles_succ m X
      (fun _ hq' ↦ isExactFacesAt_tensor_cocycles h m hq') hq

end Shift

section Powers

/-- A tensor power of positive degree is the product with the power one lower. -/
noncomputable def tensorPowerConsEquiv (A : Type*) [AddCommGroup A] (j : ℕ) :
    A ⊗[ℤ] (⨂[ℤ]^j A) ≃ₗ[ℤ] ⨂[ℤ]^(1 + j) A :=
  (TensorProduct.congr (PiTensorProduct.subsingletonEquiv (R := ℤ) (0 : Fin 1)).symm
    (LinearEquiv.refl ℤ (⨂[ℤ]^j A))).trans TensorPower.mulEquiv

theorem tensorPowerConsEquiv_tprod {A : Type*} [AddCommGroup A] {j : ℕ} (a : A) (g : Fin j → A) :
    tensorPowerConsEquiv A j (a ⊗ₜ PiTensorProduct.tprod ℤ g) =
      PiTensorProduct.tprod ℤ (Sum.elim (fun _ : Fin 1 ↦ a) g ∘ finSumFinEquiv.symm) := by
  rw [tensorPowerConsEquiv]
  erw [LinearEquiv.trans_apply]
  erw [TensorProduct.congr_tmul]
  rw [PiTensorProduct.subsingletonEquiv_symm_apply', LinearEquiv.refl_apply, TensorPower.mulEquiv,
    LinearEquiv.trans_apply]
  erw [PiTensorProduct.tmulEquiv_apply, PiTensorProduct.reindex_tprod]

theorem tensorPowerConsEquiv_map {A A' : Type*} [AddCommGroup A] [AddCommGroup A'] (f : A →+ A')
    {j : ℕ} (a : A) (b : ⨂[ℤ]^j A) :
    tensorPowerConsEquiv A' j (f a ⊗ₜ PiTensorProduct.map (fun _ ↦ f.toIntLinearMap) b) =
      PiTensorProduct.map (fun _ ↦ f.toIntLinearMap) (tensorPowerConsEquiv A j (a ⊗ₜ b)) := by
  induction b using PiTensorProduct.induction_on with
  | smul_tprod r g =>
    simp only [map_zsmul, TensorProduct.tmul_smul, PiTensorProduct.map_tprod,
      tensorPowerConsEquiv_tprod]
    congr 2
    funext i
    show _ = f (Sum.elim (fun _ ↦ a) g (finSumFinEquiv.symm i))
    rw [Function.comp_apply]
    rcases finSumFinEquiv.symm i with k | k <;> rfl
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]

/-- A tensor power of positive degree of a simplicial group as a product. -/
noncomputable def tensorPowerSuccIso (X : SimplicialObject AddCommGrpCat.{0}) (j : ℕ) :
    tensorSimplicial X (tensorPowerSimplicial X j) ≅ tensorPowerSimplicial X (1 + j) :=
  NatIso.ofComponents
    (fun n ↦ AddEquiv.toAddCommGrpIso (tensorPowerConsEquiv (X.obj n) j).toAddEquiv)
    fun α ↦ AddCommGrpCat.hom_ext (intTensorHom_ext fun a b ↦
      tensorPowerConsEquiv_map (X.map α).hom a b)

theorem isExactFacesAt_tensorPower_zero (X : SimplicialObject AddCommGrpCat.{0}) {q : ℕ}
    (hq : q ≠ 0) : IsExactFacesAt (tensorPowerSimplicial X 0) q := by
  intro z hz
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  let Y := tensorPowerSimplicial X 0
  have hcomp : ∀ {n n'} (α β : n ⟶ n') (x : Y.obj n), (Y.map α).hom x = (Y.map β).hom x :=
    fun α β x ↦ congrArg (fun φ ↦ PiTensorProduct.map φ x) (funext fun i ↦ i.elim0)
  refine ⟨(Y.σ 0).hom z, ?_⟩
  rw [faceBoundary_apply]
  refine (sum_alternating_extraDegeneracy (fun i ↦ (Y.δ i).hom)
    (fun i ↦ (Y.δ i).hom) (Y.σ 0).hom (Y.σ 0).hom z ?_ fun i ↦ ?_).trans ?_
  · exact congr($(Y.δ_comp_σ_self' (j := 0) (i := 0) rfl).hom z)
  · show ((Y.map _) ≫ (Y.map _)).hom z = ((Y.map _) ≫ (Y.map _)).hom z
    rw [← Y.map_comp, ← Y.map_comp]
    exact hcomp _ _ z
  · rw [← faceBoundary_apply, show faceBoundary Y q z = 0 from hz, map_zero, sub_zero]

/-- The tensor powers of the cocycles of degree `m` have no homology outside degree `j * m`. -/
theorem isExactFacesAt_tensorPower_cocycles (m : ℕ) :
    ∀ (j : ℕ) {q : ℕ}, q ≠ j * m →
      IsExactFacesAt (tensorPowerSimplicial (simplexCocycleGroup m) j) q
  | 0, q, hq => isExactFacesAt_tensorPower_zero _ (by simpa using hq)
  | j + 1, q, hq => by
    rw [add_comm j 1]
    exact (isExactFacesAt_tensor_cocycles _ (fun _ hq' ↦
      isExactFacesAt_tensorPower_cocycles m j hq') m (by rwa [← add_one_mul])).of_iso
        (tensorPowerSuccIso _ j)

end Powers

end Canon
