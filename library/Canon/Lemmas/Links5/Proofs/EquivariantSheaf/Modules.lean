/-
The two categories of equivariant modules on a representation variety.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Representations.Equivalence
import Canon.Lemmas.Published5.Conjugation
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterStack.EquivariantModules

/-!
# Equivariant modules: the two versions agree

Let `G = Spec H` be an affine group scheme over a field and let `Γ` be a group.  The factorization
homology of surfaces uses equivariant modules `Canon.EquivariantModule k H Γ`, which are
representations of the group functor of `G` with an action of the algebra that represents the
homomorphisms from `Γ` to `G`.  `Published5.EquivariantModule k H Γ` are the equivariant modules of
the source, which are comodules over `H`.  The two algebras are the same, and a comodule is the same
as a representation, with the same vector space.

## Main definitions

* `Links5.EquivariantSheaf.ringEquiv`: the isomorphism of the two algebras.
* `Links5.EquivariantSheaf.moduleFunctor`: the functor from the one category of equivariant modules
  to the other, which is an equivalence.
-/

open AffineGroup CategoryTheory FactorizationHomology.Bridge Published5 TensorProduct

universe u

noncomputable section

namespace Links5.EquivariantSheaf

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Γ : Type u} [Group Γ]

section Ring

variable (k H Γ) in
/-- The functions on the representation variety are the algebra that represents the homomorphisms
to the points of the group. -/
def ringEquiv : HomCoordinateRing k H Γ ≃ₐ[k] Canon.HomAlgebra k H Γ :=
  AlgEquiv.ofAlgHom
    (HomCoordinateRing.eval (R := Canon.HomAlgebra k H Γ) (Canon.HomAlgebra.universal (O := H)))
    (Canon.HomAlgebra.lift (R := CommAlgCat.of k (HomCoordinateRing k H Γ)) (O := H)
      HomCoordinateRing.universal)
    (Canon.HomAlgebra.algHom_ext fun γ h =>
      (congrArg _ (Canon.HomAlgebra.lift_coord (O := H) _ γ h)).trans
        (HomCoordinateRing.eval_coordinate (R := Canon.HomAlgebra k H Γ) _ γ h))
    (HomCoordinateRing.algHom_ext fun γ => Points.ext fun h =>
      (congrArg _ (HomCoordinateRing.eval_coordinate (R := Canon.HomAlgebra k H Γ) _ γ h)).trans
        (Canon.HomAlgebra.lift_coord (O := H) _ γ h))

/-- The isomorphism sends coordinates to coordinates. -/
theorem ringEquiv_coordinate (γ : Γ) (h : H) :
    ringEquiv k H Γ (HomCoordinateRing.coordinate γ h) = Canon.HomAlgebra.coord γ h :=
  HomCoordinateRing.eval_coordinate (R := Canon.HomAlgebra k H Γ) _ γ h

/-- The evaluations at a homomorphism agree. -/
theorem lift_ringEquiv {R : CommAlgCat.{u} k} (ρ : Γ →* Points k H R)
    (a : HomCoordinateRing k H Γ) : Canon.HomAlgebra.lift (R := R) (O := H) ρ (ringEquiv k H Γ a) =
      HomCoordinateRing.eval ρ a := by
  suffices h : (Canon.HomAlgebra.lift (R := R) (O := H) ρ).comp (ringEquiv k H Γ).toAlgHom =
    HomCoordinateRing.eval ρ from AlgHom.congr_fun h a
  refine HomCoordinateRing.algHom_ext fun γ => Points.ext fun h => ?_
  refine (congrArg (Canon.HomAlgebra.lift (R := R) (O := H) ρ) (ringEquiv_coordinate γ h)).trans ?_
  exact (Canon.HomAlgebra.lift_coord (R := R) (O := H) ρ γ h).trans
    (HomCoordinateRing.eval_coordinate ρ γ h).symm

end Ring

section Conjugation

variable {R : Type u} [CommRing R] [Algebra k R]

/-- The evaluation at a point of the group of the functions on the representation variety and the
group, with values in the functions on the representation variety over `R`. -/
def evalSecond (g : Points k H R) :
    HomCoordinateRing k H Γ ⊗[k] H →ₐ[k] R ⊗[k] Canon.HomAlgebra k H Γ :=
  (Algebra.TensorProduct.comm k (Canon.HomAlgebra k H Γ) R).toAlgHom.comp
    (Algebra.TensorProduct.map (ringEquiv k H Γ).toAlgHom g.hom)

/-- Its value on pure tensors. -/
theorem evalSecond_tmul (g : Points k H R) (a : HomCoordinateRing k H Γ) (h : H) :
    evalSecond g (a ⊗ₜ h) = g.hom h ⊗ₜ ringEquiv k H Γ a :=
  rfl

/-- The evaluation sends the universal point to the point. -/
theorem map_evalSecond_includeRight (g : Points k H R) :
    Points.map (evalSecond (Γ := Γ) g) (Points.of Algebra.TensorProduct.includeRight) =
      Points.map (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] Canon.HomAlgebra k H Γ) g := by
  refine Points.ext fun h => ?_
  rw [Points.map_hom, AlgHom.comp_apply, Points.hom_of, Algebra.TensorProduct.includeRight_apply,
    evalSecond_tmul, map_one, Points.map_hom, AlgHom.comp_apply,
    Algebra.TensorProduct.includeLeft_apply]

/-- The evaluation keeps the universal homomorphism. -/
theorem map_evalSecond_includeLeft (g : Points k H R) (γ : Γ) :
    Points.map (evalSecond (Γ := Γ) g)
        (Points.map Algebra.TensorProduct.includeLeft (HomCoordinateRing.universal γ)) =
      Points.map (Algebra.TensorProduct.includeRight : _ →ₐ[k] R ⊗[k] Canon.HomAlgebra k H Γ)
        (Points.of (Canon.HomAlgebra.coordHom γ)) := by
  refine Points.ext fun h => ?_
  rw [Points.map_hom, AlgHom.comp_apply, Points.map_hom, AlgHom.comp_apply,
    Algebra.TensorProduct.includeLeft_apply, evalSecond_tmul, map_one, Points.map_hom,
    AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
    HomCoordinateRing.universal_hom_apply, ringEquiv_coordinate]
  rfl

/-- The conjugation actions on the two algebras agree. -/
theorem conjMap_ringEquiv {R : CommAlgCat.{u} k} (g : Points k H R)
    (a : HomCoordinateRing k H Γ) :
    Canon.HomAlgebra.conjMap (R := R) (O := H) g (ringEquiv k H Γ a) =
      evalSecond g (conjugation k H Γ a) := by
  refine (lift_ringEquiv (R := Canon.HomAlgebra.baseChange R H Γ)
    (Canon.HomAlgebra.conjugate (O := H) (R := R) g) a).trans ?_
  suffices h : HomCoordinateRing.eval (R := R ⊗[k] Canon.HomAlgebra k H Γ)
      (Canon.HomAlgebra.conjugate (O := H) (R := R) g) =
      (evalSecond g).comp (conjugation k H Γ) from AlgHom.congr_fun h a
  refine HomCoordinateRing.algHom_ext fun γ => ?_
  rw [Points.map_comp, map_conjugation_universal, map_mul, map_mul, map_inv,
    map_evalSecond_includeRight, map_evalSecond_includeLeft]
  refine (HomCoordinateRing.map_eval_universal (R := R ⊗[k] Canon.HomAlgebra k H Γ) _ γ).trans ?_
  exact Canon.HomAlgebra.conjugate_apply (O := H) (R := R) g γ

variable {M : Type u} [AddCommGroup M] [Module k M] [Module (HomCoordinateRing k H Γ) M]
  [IsScalarTower k (HomCoordinateRing k H Γ) M] {μ : Canon.HomAlgebra k H Γ →ₐ[k] Module.End k M}

/-- The evaluation at a point of the group is compatible with the actions on a module. -/
theorem baseChangeAction_evalSecond (hμ : ∀ a (m : M), μ (ringEquiv k H Γ a) m = a • m)
    {R : CommAlgCat.{u} k} (g : Points k H R) (x : HomCoordinateRing k H Γ ⊗[k] H)
    (z : M ⊗[k] H) :
    Canon.baseChangeAction μ R (evalSecond g x)
        (TensorProduct.comm k M R (g.hom.toLinearMap.lTensor M z)) =
      TensorProduct.comm k M R (g.hom.toLinearMap.lTensor M (tensorSMul x z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul m h =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul a h' =>
      rw [evalSecond_tmul, tensorSMul_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        TensorProduct.comm_tmul, TensorProduct.comm_tmul, Canon.baseChangeAction_tmul,
        LinearMap.baseChange_tmul, hμ]
      simp [smul_tmul']

end Conjugation

section Functor

variable (M : Published5.EquivariantModule k H Γ)

/-- The action of the algebra of homomorphisms on an equivariant module. -/
def smulHom : Canon.HomAlgebra k H Γ →ₐ[k] Module.End k M.rep.carrier :=
  (Algebra.lsmul k k M.rep.carrier).comp (ringEquiv k H Γ).symm.toAlgHom

/-- It is the action of the functions on the representation variety. -/
theorem smulHom_ringEquiv (a : HomCoordinateRing k H Γ) (m : M.rep.carrier) :
    smulHom M (ringEquiv k H Γ a) m = a • m :=
  congrArg (· • m) ((ringEquiv k H Γ).symm_apply_apply a)

/-- The action of a point of the group in terms of the coaction. -/
theorem action_one_tmul {R : CommAlgCat.{u} k} (g : Points k H R) (m : M.rep.carrier) :
    ((comodToRep k H).obj M.rep).action R g ((1 : R) ⊗ₜ[k] m) =
      TensorProduct.comm k _ R (g.hom.toLinearMap.lTensor M.rep.carrier (M.rep.coact m)) :=
  (pointAct_tmul M.rep g 1 m).trans (one_smul _ _)

/-- The action of the functions is equivariant. -/
theorem action_smul {R : CommAlgCat.{u} k} (g : Points k H R) (a : HomCoordinateRing k H Γ)
    (m : M.rep.carrier) :
    ((comodToRep k H).obj M.rep).action R g ((1 : R) ⊗ₜ[k] (a • m)) =
      Canon.baseChangeAction (smulHom M) R
        (Canon.HomAlgebra.conjMap (R := R) (O := H) g (ringEquiv k H Γ a))
        (((comodToRep k H).obj M.rep).action R g ((1 : R) ⊗ₜ[k] m)) := by
  rw [conjMap_ringEquiv]
  refine (action_one_tmul M g _).trans ?_
  rw [M.coact_smul, ← baseChangeAction_evalSecond (smulHom_ringEquiv M)]
  exact congrArg _ (action_one_tmul M g m).symm

variable (k H Γ) in
/-- The functor between the two categories of equivariant modules: the representation of the
comodule, with the same action of the functions. -/
def moduleFunctor : Published5.EquivariantModule k H Γ ⥤ Canon.EquivariantModule k H Γ where
  obj M :=
    { rep := (comodToRep k H).obj M.rep
      smul := smulHom M
      equivariant := fun R g a m => by
        obtain ⟨a, rfl⟩ := (ringEquiv k H Γ).surjective a
        exact (congrArg (fun m : M.rep.carrier =>
          ((comodToRep k H).obj M.rep).action R g ((1 : R) ⊗ₜ[k] m))
            (smulHom_ringEquiv M a m)).trans (action_smul M g a m) }
  map α := ⟨(comodToRep k H).map (Comod.ofHom (α.1.restrictScalars k) (LinearMap.ext α.2)),
    fun a m => α.1.map_smul ((ringEquiv k H Γ).symm a) m⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end Functor

section Inverse

variable (V : Canon.EquivariantModule k H Γ)

instance instModule : Module (HomCoordinateRing k H Γ) V.rep.module :=
  Module.compHom V.rep.module (V.smul.comp (ringEquiv k H Γ).toAlgHom).toRingHom

/-- The action of the functions on the representation variety. -/
theorem smul_ringEquiv (a : HomCoordinateRing k H Γ) (v : V.rep.module) :
    V.smul (ringEquiv k H Γ a) v = a • v :=
  rfl

instance instIsScalarTower : IsScalarTower k (HomCoordinateRing k H Γ) V.rep.module :=
  .of_algebraMap_smul fun c v => by
    rw [← smul_ringEquiv, AlgEquiv.commutes, AlgHom.commutes, Module.algebraMap_end_apply]

/-- The coaction on a representation is the action of the identity point. -/
theorem comm_repCoact (v : V.rep.module) :
    TensorProduct.comm k V.rep.module H (repCoact V.rep v) =
      V.rep.action (CommAlgCat.of k H) (idPoint k H) ((1 : H) ⊗ₜ[k] v) :=
  (TensorProduct.comm k H V.rep.module).symm_apply_apply _

/-- The coaction on a representation is semilinear. -/
theorem repCoact_smul (a : HomCoordinateRing k H Γ) (v : V.rep.module) :
    repCoact V.rep (a • v) = tensorSMul (conjugation k H Γ a) (repCoact V.rep v) := by
  have e : Canon.HomAlgebra.conjMap (idPoint k H) (ringEquiv k H Γ a) =
      evalSecond (Points.of (AlgHom.id k H)) (conjugation k H Γ a) :=
    conjMap_ringEquiv (R := CommAlgCat.of k H) (Points.of (AlgHom.id k H)) a
  have h := V.equivariant (CommAlgCat.of k H) (idPoint k H) (ringEquiv k H Γ a) v
  have h' := baseChangeAction_evalSecond (R := CommAlgCat.of k H) (smul_ringEquiv V)
    (Points.of (AlgHom.id k H)) (conjugation k H Γ a) (repCoact V.rep v)
  have h'' : ∀ z : V.rep.module ⊗[k] H,
      (Points.of (AlgHom.id k H)).hom.toLinearMap.lTensor V.rep.module z = z := fun z =>
    LinearMap.lTensor_id_apply V.rep.module H z
  rw [e] at h
  refine (TensorProduct.comm k V.rep.module H).injective ?_
  refine (comm_repCoact V (a • v)).trans (h.trans ?_)
  refine Eq.trans (congrArg _ (comm_repCoact V v).symm) ?_
  refine Eq.trans ?_ (h'.trans (congrArg _ (h'' _)))
  exact congrArg _ (congrArg _ (h'' _).symm)

/-- The equivariant module of a representation with an equivariant action of the algebra of
homomorphisms. -/
def ofModule : Published5.EquivariantModule k H Γ where
  rep := (repToComod k H).obj V.rep
  module := instModule V
  isScalarTower := instIsScalarTower V
  coact_smul := repCoact_smul V

end Inverse

instance : (moduleFunctor k H Γ).Faithful where
  map_injective h := Subtype.ext (LinearMap.ext fun m =>
    LinearMap.congr_fun (congrArg (fun f => f.hom.hom) h) m)

instance : (moduleFunctor k H Γ).Full where
  map_surjective {M N} f := by
    have : (comodToRep k H).IsEquivalence :=
      inferInstanceAs (comodRepEquivalence k H).functor.IsEquivalence
    obtain ⟨φ, hφ⟩ := (comodToRep k H).map_surjective f.hom
    have h : ∀ m : M.rep.carrier, Comod.Hom.toLinearMap φ m = f.hom.hom m := fun m =>
      LinearMap.congr_fun (congrArg (fun f => f.hom) hφ) m
    refine ⟨⟨{ Comod.Hom.toLinearMap φ with map_smul' := fun a m => ?_ },
      Comod.Hom.comm_apply φ⟩, Canon.EquivariantModule.hom_ext (LinearMap.ext h)⟩
    change Comod.Hom.toLinearMap φ (a • m) = a • Comod.Hom.toLinearMap φ m
    rw [h, h]
    refine (congrArg f.hom.hom (smulHom_ringEquiv M a m).symm).trans ?_
    exact (f.map_smul _ m).trans (smulHom_ringEquiv N a _)

instance : (moduleFunctor k H Γ).EssSurj where
  mem_essImage V := ⟨ofModule V, ⟨Canon.EquivariantModule.isoMk
    ((comodRepEquivalence k H).counitIso.app V.rep) fun a v =>
      congrArg (fun a => V.smul a v) ((ringEquiv k H Γ).apply_symm_apply a)⟩⟩

/-- The two categories of equivariant modules are equivalent. -/
instance : (moduleFunctor k H Γ).IsEquivalence where

end Links5.EquivariantSheaf
