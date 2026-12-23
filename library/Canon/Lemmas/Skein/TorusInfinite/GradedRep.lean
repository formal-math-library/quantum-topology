import Canon.QuantumGroup.LusztigRepTensor
import Canon.Lemmas.QuantumGroup.LusztigRep.Grading
import Canon.Lemmas.TensorCat.VecG.GradedModules

/-!
# Weights modulo a subgroup

An object of `Rep_q(G)` over a field that has finite dimension is graded by the weight lattice.
Along a homomorphism from the weight lattice to a finite abelian group `Γ` it becomes a vector
space graded by `Γ`, and this is a monoidal functor.

## Main definitions

* `QuantumGroup.LusztigRep.classProj`.
* `QuantumGroup.FreeLusztigRep.toGraded`.
-/

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace QuantumGroup

universe u

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

namespace LusztigRep

variable {k : Type u} [CommRing k] {q : kˣ} {Γ : Type*} [DecidableEq Γ] (cls : Λ → Γ)
  (V : LusztigRep G k q) [Module.Finite k V.V]

/-- The projection onto the sum of the graded pieces whose degrees have the class `g`. -/
def classProj (g : Γ) : V.V →ₗ[k] V.V :=
  ∑ x ∈ V.exists_finset_weight.choose with cls x = g, V.proj x

/-- The projection on a homogeneous vector. -/
theorem classProj_of_mem {x : Λ} {v : V.V} (hv : v ∈ V.weight x) (g : Γ) :
    V.classProj cls g v = if cls x = g then v else 0 := by
  classical
  set S := V.exists_finset_weight.choose with hS
  have h0 : x ∉ S → v = 0 := fun hx => by
    have h := LinearMap.congr_fun (V.sum_proj V.exists_finset_weight.choose_spec) v
    rw [LinearMap.sum_apply, LinearMap.id_apply] at h
    rw [← h]
    exact Finset.sum_eq_zero fun y hy => V.proj_of_mem_of_ne hv fun e => hx (e ▸ hy)
  rw [classProj, LinearMap.sum_apply, Finset.sum_filter, Finset.sum_eq_single x, V.proj_of_mem hv]
  · intro y _ hy
    rw [V.proj_of_mem_of_ne hv hy.symm, ite_self]
  · intro hx
    rw [h0 hx, map_zero, ite_self]

/-- Two linear maps out of a tensor product of objects agree if they do on the tensors of weight
vectors. -/
theorem tensor_ext {k : Type*} [CommRing k] {q : kˣ} {X Y : LusztigRep G k q} {P : Type*}
    [AddCommGroup P] [Module k P] {f g : X.V ⊗[k] Y.V →ₗ[k] P}
    (h : ∀ x y, ∀ v ∈ X.weight x, ∀ w ∈ Y.weight y, f (v ⊗ₜ w) = g (v ⊗ₜ w)) : f = g :=
  TensorProduct.ext (X.linearMap_ext fun x v hv => Y.linearMap_ext fun y w hw => h x y v hv w hw)

end LusztigRep

namespace FreeLusztigRep

open TensorCat TensorCat.VecG LusztigRep

variable {k : Type} [Field k] {q : kˣ} {Γ : Type} [CommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  (φ : Multiplicative Λ →* Γ)

/-- The class of a weight. -/
abbrev weightClass (x : Λ) : Γ := φ (.ofAdd x)

/-- The vector space graded by the classes of the weights. -/
def gradedObj (X : FreeLusztigRep G k q) : GradedModules k Γ where
  obj := ModuleCat.of k X.obj.V
  proj g := ModuleCat.ofHom (X.obj.classProj (weightClass φ) g)
  proj_comp g h := ModuleCat.hom_ext (X.obj.linearMap_ext fun x v hv => by
    change X.obj.classProj _ h (X.obj.classProj _ g v) = _
    by_cases hgh : g = h
    · subst hgh
      rw [if_pos rfl]
      change _ = X.obj.classProj _ g v
      simp only [classProj_of_mem _ _ hv]
      split_ifs with h
      · rw [classProj_of_mem _ _ hv, if_pos h]
      · rw [map_zero]
    · rw [if_neg hgh]
      change _ = (0 : X.obj.V)
      rw [classProj_of_mem _ _ hv]
      split_ifs with h
      · rw [classProj_of_mem _ _ hv, if_neg fun h' => hgh (h.symm.trans h')]
      · rw [map_zero])
  sum_proj := ModuleCat.hom_ext (X.obj.linearMap_ext fun x v hv => by
    rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    change ∑ g, X.obj.classProj _ g v = v
    simp only [classProj_of_mem _ _ hv, Finset.sum_ite_eq, Finset.mem_univ, if_true])

theorem gradedObj_proj_of_mem {X : FreeLusztigRep G k q} {x : Λ} {v : X.obj.V}
    (hv : v ∈ X.obj.weight x) (g : Γ) :
    ((gradedObj φ X).proj g).hom v = if weightClass φ x = g then v else 0 :=
  classProj_of_mem _ _ hv g

/-- A weight vector is homogeneous. -/
theorem gradedObj_proj_self {X : FreeLusztigRep G k q} {x : Λ} {v : X.obj.V}
    (hv : v ∈ X.obj.weight x) : ((gradedObj φ X).proj (weightClass φ x)).hom v = v :=
  (gradedObj_proj_of_mem φ hv _).trans (if_pos rfl)

/-- **Weights modulo a subgroup.** The functor to vector spaces graded by the classes. -/
def toGraded : FreeLusztigRep G k q ⥤ GradedModules k Γ where
  obj := gradedObj φ
  map {X Y} f := GroupGradedObj.homMk (ModuleCat.ofHom f.hom.1) fun g =>
    ModuleCat.hom_ext (X.obj.linearMap_ext fun x v hv => by
      change f.hom.1 (((gradedObj φ X).proj g).hom v) = ((gradedObj φ Y).proj g).hom (f.hom.1 v)
      rw [gradedObj_proj_of_mem φ hv, gradedObj_proj_of_mem φ (f.hom.2.2 x v hv)]
      split_ifs
      · rfl
      · exact map_zero _)
  map_id _ := rfl
  map_comp _ _ := rfl

omit [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Fintype Γ] [DecidableEq Γ] in
theorem weightClass_zero : weightClass φ (0 : Λ) = 1 :=
  map_one φ

omit [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Fintype Γ] [DecidableEq Γ] in
theorem weightClass_add (x y : Λ) :
    weightClass φ (x + y) = weightClass φ x * weightClass φ y :=
  map_mul φ (.ofAdd x) (.ofAdd y)

/-- The comparison of tensor products. -/
def toGradedμ (X Y : FreeLusztigRep G k q) :
    gradedObj φ X ⊗ gradedObj φ Y ≅ gradedObj φ (X ⊗ Y) :=
  GroupGradedObj.isoMk (Iso.refl _) fun n => ModuleCat.hom_ext (tensor_ext fun x y v hv w hw => by
    have h : v ⊗ₜ[k] w ∈ (X ⊗ Y).obj.weight (x + y) := Submodule.tmul_mem_tensorGrading hv hw
    refine (tensor_proj_tmul (gradedObj_proj_self φ hv) (gradedObj_proj_self φ hw) n).trans
      (Eq.trans ?_ (gradedObj_proj_of_mem φ h n).symm)
    rw [weightClass_add]
    rfl)

/-- The comparison of units. -/
def toGradedε : 𝟙_ (GradedModules k Γ) ≅ gradedObj φ (𝟙_ (FreeLusztigRep G k q)) :=
  GroupGradedObj.isoMk (Iso.refl _) fun n => ModuleCat.hom_ext (LinearMap.ext fun (r : k) => by
    have h : r ∈ (𝟙_ (FreeLusztigRep G k q)).obj.weight 0 :=
      (singleDegree_self k k (0 : Λ)).ge Submodule.mem_top
    refine Eq.trans ?_ (gradedObj_proj_of_mem φ h n).symm
    change ((GroupGradedObj.single 1 (𝟙_ (ModuleCat k))).proj n).hom r = _
    rw [GroupGradedObj.single_proj, weightClass_zero]
    by_cases hn : n = 1
    · rw [if_pos hn]
      exact (if_pos hn.symm).symm
    · rw [if_neg hn]
      exact (if_neg (Ne.symm hn)).symm)

/-- The functor is monoidal. -/
instance toGradedMonoidal :
    (toGraded φ : FreeLusztigRep G k q ⥤ GradedModules k Γ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := toGradedε φ
      μIso := toGradedμ φ
      μIso_hom_natural_left := fun _ _ => rfl
      μIso_hom_natural_right := fun _ _ => rfl
      associativity := fun _ _ _ => GroupGradedObj.hom_ext (ModuleCat.hom_ext
        (TensorProduct.ext_threefold fun _ _ _ => rfl))
      left_unitality := fun _ => GroupGradedObj.hom_ext (ModuleCat.hom_ext
        (TensorProduct.ext' fun _ _ => rfl))
      right_unitality := fun _ => GroupGradedObj.hom_ext (ModuleCat.hom_ext
        (TensorProduct.ext' fun _ _ => rfl)) }

end FreeLusztigRep

end QuantumGroup
