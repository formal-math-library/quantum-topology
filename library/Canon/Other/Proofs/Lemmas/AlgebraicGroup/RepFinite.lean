import Canon.Other.Proofs.AlgebraicGroup.Representation
import Canon.Other.Proofs.AlgebraicGroup.Points
import Canon.Other.Proofs.Lemmas.AlgebraicGroup.TrivialRepresentations
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Finiteness.Lattice
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Representations are unions of finite-dimensional ones

A group functor has a universal point when it has one of which every point is an image, as the
finite powers of affine groups have. Then a representation over a field is determined by the
action of that point, and every finite set of vectors lies in a finite-dimensional
subrepresentation.
-/

open CategoryTheory TensorProduct WithConv

noncomputable section

namespace Canon.AlgebraicRep

universe u

section Universal

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- Every point of `G` is an image of the point `w` over the algebra `U`. -/
def IsUniversalPoint (U : CommAlgCat.{u} k) (w : G.obj U) : Prop :=
  ∀ (R : CommAlgCat.{u} k) (g : G.obj R), ∃ f : U ⟶ R, G.map f w = g

variable (k) in
/-- The identity of the coordinate ring is a universal point of an affine group. -/
theorem isUniversalPoint_id (O : Type u) [CommRing O] [HopfAlgebra k O] :
    IsUniversalPoint (G := affineGroupPoints k O) (CommAlgCat.of k O) (toConv (AlgHom.id k O)) :=
  fun _ g ↦ ⟨CommAlgCat.ofHom g.ofConv, WithConv.ofConv_injective (AlgHom.comp_id g.ofConv)⟩

variable (k) in
/-- The tensor power of the coordinate ring carries a universal point of a finite power of an affine
group. -/
theorem isUniversalPoint_singleAlgHom (O : Type u) [CommRing O] [HopfAlgebra k O] (ι : Type u)
    [Fintype ι] [DecidableEq ι] :
    IsUniversalPoint (G := groupFunctorPi k (affineGroupPoints k O) ι)
      (CommAlgCat.of k (⨂[k] _ : ι, O)) (fun i ↦ toConv
          (PiTensorProduct.singleAlgHom (A := fun _ : ι ↦ O) i : O →ₐ[k] ⨂[k] _ : ι, O)) := by
  intro R g
  let f : MultilinearMap k (fun _ : ι ↦ O) R :=
    (MultilinearMap.mkPiAlgebra k ι R).compLinearMap fun i ↦ (g i).ofConv.toLinearMap
  refine ⟨CommAlgCat.ofHom (PiTensorProduct.liftAlgHom f (by simp [f])
    fun x y ↦ by simp [f, Finset.prod_mul_distrib]), funext fun i ↦
      WithConv.ofConv_injective (A := O →ₐ[k] R) (AlgHom.ext fun a ↦ ?_)⟩
  show PiTensorProduct.lift f (PiTensorProduct.tprod k (MonoidHom.mulSingle _ i a)) = _
  simp [f, MonoidHom.mulSingle_apply, Pi.mulSingle, Function.update_apply, apply_ite]

variable {U : CommAlgCat.{u} k} (w : G.obj U)

/-- The coaction: the image of a vector under a chosen point. -/
def coaction (V : AlgebraicRep G) : V.module →ₗ[k] U ⊗[k] V.module :=
  (V.action U w).toLinearMap.restrictScalars k ∘ₗ TensorProduct.mk k U V.module 1

theorem coaction_apply (V : AlgebraicRep G) (v : V.module) :
    coaction w V v = V.action U w (1 ⊗ₜ v) :=
  rfl

/-- The action of an image of a point on a vector is the image of the coaction. -/
theorem action_map_one_tmul (V : AlgebraicRep G) {R : CommAlgCat.{u} k} (f : U ⟶ R) (v : V.module) :
    V.action R (G.map f w) (1 ⊗ₜ v) = f.hom.toLinearMap.rTensor V.module (coaction w V v) := by
  rw [coaction_apply, V.natural, LinearMap.rTensor_tmul]
  simp

variable {w} (hw : IsUniversalPoint U w)

include hw in
/-- A linear map which commutes with the action of a universal point commutes with all actions. -/
theorem comm_of_universal {V W : AlgebraicRep G} (φ : V.module →ₗ[k] W.module)
    (h : ∀ v, φ.lTensor U (coaction w V v) = coaction w W (φ v)) (R : CommAlgCat.{u} k)
    (g : G.obj R) (x : R ⊗[k] V.module) :
    φ.lTensor R (V.action R g x) = W.action R g (φ.lTensor R x) := by
  obtain ⟨f, rfl⟩ := hw R g
  suffices h' : φ.baseChange R ∘ₗ (V.action R (G.map f w)).toLinearMap =
      (W.action R (G.map f w)).toLinearMap ∘ₗ φ.baseChange R from LinearMap.congr_fun h' x
  refine AlgebraTensorModule.ext fun r v ↦ ?_
  rw [show r ⊗ₜ[k] v = r • ((1 : R) ⊗ₜ[k] v) by rw [smul_tmul', smul_eq_mul, mul_one]]
  simp only [map_smul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.baseChange_tmul]
  rw [action_map_one_tmul, action_map_one_tmul, ← h]
  congr 1
  show φ.lTensor R _ = _
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.comp_apply]

/-- A linear map which commutes with the coactions of a universal point, as a map of
representations. -/
def homOfUniversal {V W : AlgebraicRep G} (φ : V.module →ₗ[k] W.module)
    (h : ∀ v, φ.lTensor U (coaction w V v) = coaction w W (φ v)) : V ⟶ W :=
  ⟨φ, comm_of_universal hw φ h⟩

theorem coaction_hom {V W : AlgebraicRep G} (f : V ⟶ W) (v : V.module) :
    f.hom.lTensor U (coaction w V v) = coaction w W (f.hom v) := by
  rw [coaction_apply, f.comm, LinearMap.lTensor_tmul, coaction_apply]

end Universal

section Slice

variable {k : Type u} [CommRing k] {A B : Type u} [AddCommGroup A] [Module k A] [AddCommGroup B]
  [Module k B] {V : Type u} [AddCommGroup V] [Module k V]

/-- Contraction of the first factor with a functional. -/
def slice : Module.Dual k A →ₗ[k] A ⊗[k] V →ₗ[k] V :=
  LinearMap.llcomp k (A ⊗[k] V) (k ⊗[k] V) V (TensorProduct.lid k V).toLinearMap ∘ₗ
    LinearMap.rTensorHom V

@[simp]
theorem slice_tmul (φ : Module.Dual k A) (a : A) (v : V) : slice φ (a ⊗ₜ v) = φ a • v := by
  simp [slice]

theorem slice_rTensor (φ : Module.Dual k B) (f : A →ₗ[k] B) (z : A ⊗[k] V) :
    slice φ (f.rTensor V z) = slice (φ ∘ₗ f) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp
  | add x y hx hy => simp only [map_add, hx, hy]

end Slice

section Field

variable {k : Type u} [Field k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- An element of `A ⊗ V` all whose slices lie in a subspace comes from the extension of it. -/
theorem mem_range_lTensor_of_slice {A V : Type u} [AddCommGroup A] [Module k A] [AddCommGroup V]
    [Module k V] {W : Submodule k V} {z : A ⊗[k] V} (h : ∀ φ : Module.Dual k A, slice φ z ∈ W) :
    z ∈ LinearMap.range (W.subtype.lTensor A) := by
  classical
  let b := Module.Basis.ofVectorSpace k A
  rw [← (TensorProduct.equivFinsuppOfBasisLeft b).symm_apply_apply z,
    TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun i _ ↦ ⟨b i ⊗ₜ ⟨_, ?_⟩, rfl⟩
  erw [TensorProduct.equivFinsuppOfBasisLeft_apply]
  exact h (b.coord i)

/-- The slices of one tensor span a finite-dimensional space. -/
theorem finite_range_slice {A V : Type u} [AddCommGroup A] [Module k A] [AddCommGroup V]
    [Module k V] (z : A ⊗[k] V) :
    Module.Finite k (LinearMap.range ((slice : Module.Dual k A →ₗ[k] _).flip z)) := by
  suffices ∃ P : Submodule k V, P.FG ∧ ∀ φ : Module.Dual k A, slice φ z ∈ P by
    obtain ⟨P, hP, h⟩ := this
    have : Module.Finite k P := Module.Finite.iff_fg.2 hP
    have hle : LinearMap.range ((slice : Module.Dual k A →ₗ[k] _).flip z) ≤ P := by
      rintro _ ⟨φ, rfl⟩
      exact h φ
    exact Module.Finite.of_injective _ (Submodule.inclusion_injective hle)
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨⊥, Submodule.fg_bot, fun φ ↦ by simp⟩
  | tmul a v =>
    exact ⟨Submodule.span k {v}, Submodule.fg_span_singleton v, fun φ ↦ by
      rw [slice_tmul]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)⟩
  | add x y hx hy =>
    obtain ⟨P, hP, h⟩ := hx
    obtain ⟨Q, hQ, h'⟩ := hy
    exact ⟨P ⊔ Q, hP.sup hQ, fun φ ↦ by
      rw [map_add]; exact Submodule.add_mem_sup (h φ) (h' φ)⟩

section Sub

variable (V : AlgebraicRep G)

/-- A subspace whose extensions are stable under the actions. -/
def IsStable (W : Submodule k V.module) : Prop :=
  ∀ (R : CommAlgCat.{u} k) (g : G.obj R), ∀ v ∈ W,
    V.action R g (1 ⊗ₜ v) ∈ LinearMap.range (W.subtype.baseChange R)

variable {V} {W : Submodule k V.module} (hW : IsStable V W)

include hW in
theorem IsStable.action_mem (R : CommAlgCat.{u} k) (g : G.obj R) (x : R ⊗[k] W) :
    V.action R g (W.subtype.baseChange R x) ∈ LinearMap.range (W.subtype.baseChange R) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add]; exact add_mem hx hy
  | tmul r v =>
    rw [show W.subtype.baseChange R (r ⊗ₜ[k] v) = r • ((1 : R) ⊗ₜ[k] (v : V.module)) by
      simp [smul_tmul'], map_smul]
    exact Submodule.smul_mem _ r (hW R g v v.2)

/-- The extension of the inclusion of a subspace is injective. -/
theorem subtype_baseChange_injective (R : CommAlgCat.{u} k) :
    Function.Injective (W.subtype.baseChange R) :=
  Module.Flat.lTensor_preserves_injective_linearMap _ W.subtype_injective

/-- The action on the extension of a stable subspace. -/
def subAct (R : CommAlgCat.{u} k) (g : G.obj R) : R ⊗[k] W →ₗ[R] R ⊗[k] W :=
  (LinearEquiv.ofInjective _ (subtype_baseChange_injective (W := W) R)).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict _ ((V.action R g).toLinearMap ∘ₗ W.subtype.baseChange R)
      (hW.action_mem R g)

@[simp]
theorem baseChange_subAct (R : CommAlgCat.{u} k) (g : G.obj R) (x : R ⊗[k] W) :
    W.subtype.baseChange R (subAct hW R g x) = V.action R g (W.subtype.baseChange R x) :=
  congrArg Subtype.val ((LinearEquiv.ofInjective _
    (subtype_baseChange_injective (W := W) R)).apply_symm_apply _)

/-- A stable subspace as a representation. -/
def subRep : AlgebraicRep G where
  module := ModuleCat.of k W
  action R :=
    { toFun := fun g ↦ LinearEquiv.ofLinearMap (subAct hW R g) (subAct hW R g⁻¹)
        (LinearMap.ext fun x ↦ subtype_baseChange_injective (W := W) R (by
          rw [LinearMap.comp_apply, baseChange_subAct, baseChange_subAct, ← LinearEquiv.mul_apply,
            ← map_mul, mul_inv_cancel, map_one]
          rfl))
        (LinearMap.ext fun x ↦ subtype_baseChange_injective (W := W) R (by
          rw [LinearMap.comp_apply, baseChange_subAct, baseChange_subAct, ← LinearEquiv.mul_apply,
            ← map_mul, inv_mul_cancel, map_one]
          rfl))
      map_one' := LinearEquiv.ext fun x ↦ subtype_baseChange_injective (W := W) R (by
        show W.subtype.baseChange R (subAct hW R 1 x) = _
        rw [baseChange_subAct, map_one]
        rfl)
      map_mul' := fun g h ↦ LinearEquiv.ext fun x ↦ subtype_baseChange_injective (W := W) R (by
        show W.subtype.baseChange R (subAct hW R (g * h) x) =
          W.subtype.baseChange R (subAct hW R g (subAct hW R h x))
        rw [baseChange_subAct, baseChange_subAct, baseChange_subAct, map_mul]
        rfl) }
  natural {R S} f g x := by
    refine subtype_baseChange_injective (W := W) S ?_
    have h : ∀ y : R ⊗[k] W, W.subtype.baseChange S (f.hom.toLinearMap.rTensor W y) =
        f.hom.toLinearMap.rTensor V.module (W.subtype.baseChange R y) := fun y ↦ by
      show W.subtype.lTensor S _ = f.hom.toLinearMap.rTensor _ (W.subtype.lTensor R y)
      rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
        ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
    show W.subtype.baseChange S (f.hom.toLinearMap.rTensor W (subAct hW R g x)) =
      W.subtype.baseChange S (subAct hW S (G.map f g) (f.hom.toLinearMap.rTensor W x))
    rw [h, baseChange_subAct, baseChange_subAct, h, V.natural]

/-- The inclusion of a stable subspace. -/
def subRepι : subRep hW ⟶ V :=
  ⟨W.subtype, fun R g x ↦ baseChange_subAct hW R g x⟩

@[simp]
theorem subRepι_hom : (subRepι hW).hom = W.subtype :=
  rfl

end Sub

variable {U : CommAlgCat.{u} k} {w : G.obj U} (hw : IsUniversalPoint U w) (V : AlgebraicRep G)

/-- Slicing the product of the two inclusions with two functionals applies both of them. -/
theorem slice_shift {A M : Type u} [CommRing A] [Algebra k A] [AddCommGroup M] [Module k M]
    (ψ φ : Module.Dual k A) (a : A) (z : A ⊗[k] M) :
    slice ((TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map ψ φ)
        ((1 : A) ⊗ₜ[k] a •
          (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).toLinearMap.rTensor M z) =
      slice ψ (φ a • z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul b m => simp [smul_tmul', Algebra.TensorProduct.tmul_mul_tmul, mul_comm]

include hw in
/-- A subspace is stable if the coaction of a universal point sends it into its extension. -/
theorem isStable_of_slice {W : Submodule k V.module}
    (h : ∀ v ∈ W, ∀ φ : Module.Dual k U, slice φ (coaction w V v) ∈ W) : IsStable V W := by
  intro R g v hv
  obtain ⟨f, rfl⟩ := hw R g
  rw [action_map_one_tmul]
  obtain ⟨y, hy⟩ := mem_range_lTensor_of_slice (h v hv)
  refine ⟨f.hom.toLinearMap.rTensor W y, ?_⟩
  show W.subtype.lTensor R _ = _
  rw [← hy, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]

/-- The space spanned by the slices of the coaction of one vector. -/
def orbitSpan (v : V.module) : Submodule k V.module :=
  LinearMap.range ((slice : Module.Dual k U →ₗ[k] _).flip (coaction w V v))

include hw in
theorem self_mem_orbitSpan (v : V.module) : v ∈ orbitSpan (w := w) V v := by
  obtain ⟨f, hf⟩ := hw (CommAlgCat.of k k) 1
  refine ⟨f.hom.toLinearMap, ?_⟩
  have h : f.hom.toLinearMap.rTensor V.module (coaction w V v) = (1 : k) ⊗ₜ v := by
    rw [← action_map_one_tmul, hf, map_one]
    rfl
  show TensorProduct.lid k V.module (f.hom.toLinearMap.rTensor V.module (coaction w V v)) = v
  rw [h, TensorProduct.lid_tmul, one_smul]

include hw in
theorem slice_coaction_mem_orbitSpan {v x : V.module} (hx : x ∈ orbitSpan (w := w) V v)
    (ψ : Module.Dual k U) : slice ψ (coaction w V x) ∈ orbitSpan (w := w) V v := by
  obtain ⟨φ, rfl⟩ := hx
  let S : CommAlgCat.{u} k := CommAlgCat.of k (U ⊗[k] U)
  let l : U ⟶ S := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let r : U ⟶ S := CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  obtain ⟨m, hm⟩ := hw S (G.map l w * G.map r w)
  let χ : Module.Dual k S := (TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map ψ φ
  refine ⟨χ ∘ₗ m.hom.toLinearMap, ?_⟩
  show slice (χ ∘ₗ m.hom.toLinearMap) (coaction w V v) =
    slice ψ (coaction w V (slice φ (coaction w V v)))
  rw [← slice_rTensor, ← action_map_one_tmul, hm, map_mul, LinearEquiv.mul_apply,
      action_map_one_tmul]
  induction coaction w V v using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a y =>
    have h : r.hom.toLinearMap.rTensor V.module (a ⊗ₜ y) = r.hom a • ((1 : S) ⊗ₜ[k] y) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
      rfl
    rw [h, map_smul, action_map_one_tmul, slice_tmul, map_smul (coaction w V)]
    exact slice_shift ψ φ a _

include hw in
/-- Finitely many vectors lie in a stable finite-dimensional subspace. -/
theorem exists_isStable_finite (s : Finset V.module) :
    ∃ W : Submodule k V.module, IsStable V W ∧ Module.Finite k W ∧ ↑s ⊆ (W : Set V.module) := by
  refine ⟨⨆ v : s, orbitSpan (w := w) V v, isStable_of_slice hw V fun x hx ψ ↦ ?_, ?_, fun v hv ↦
    Submodule.mem_iSup_of_mem ⟨v, hv⟩ (self_mem_orbitSpan hw V v)⟩
  · induction hx using Submodule.iSup_induction' with
    | mem i x hi => exact Submodule.mem_iSup_of_mem i (slice_coaction_mem_orbitSpan hw V hi ψ)
    | zero => simp
    | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
  · have : ∀ v : s, Module.Finite k (orbitSpan (w := w) V v) := fun v ↦ finite_range_slice _
    exact Submodule.finite_iSup _

end Field

end Canon.AlgebraicRep

end
