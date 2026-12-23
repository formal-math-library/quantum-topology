/-
Equivariant modules on a representation variety and sheaves on its quotient stack.
-/
import Canon.Lemmas.Published5.SheafIso
import Canon.Published5.EquivariantSheaf
import Canon.Published5.SheafModule

/-!
# Descent for the quotient stack of a representation variety

An equivariant module on the representation variety `Hom(Γ, G)` has a quasi-coherent sheaf on the
quotient stack `[Hom(Γ, G) / G]`, and a sheaf on the quotient stack has an equivariant module, its
sections over the universal point.  The two constructions are inverse to each other.

## Main results

* `Published5.EquivariantModule.bijective_counitApp`: the sections over the universal point of the
  sheaf of an equivariant module are the elements of the module.
* `Published5.EquivariantModule.bijective_unitApp`: a sheaf has the same sections as the sheaf of
  its equivariant module.
* `Published5.EquivariantModule.isEquivalence_toSheaf`: the sheaf of an equivariant module is an
  equivalence of categories.
-/

open AffineGroup CategoryTheory CharacterStack TensorProduct

universe u

noncomputable section

namespace Published5

/-- The unit of an equivalence whose inverse is replaced by a functor `G` that has an isomorphism
from its composite with the equivalence to the identity. -/
theorem unitIso_changeInverse {C D : Type*} [Category C] [Category D] (E : C ≌ D) (G : D ⥤ C)
    (i : E.functor ⋙ G ≅ 𝟭 C) (X : C) :
    (E.changeInverse (i.isoInverseComp ≪≫ Functor.rightUnitor _).symm).unitIso.inv.app X =
      i.hom.app X := by
  have h : i.hom.app (E.inverse.obj (E.functor.obj X)) ≫ E.unitIso.inv.app X =
      G.map (E.functor.map (E.unitIso.inv.app X)) ≫ i.hom.app X :=
    (i.hom.naturality (E.unitIso.inv.app X)).symm
  simp [Equivalence.changeInverse, h, ← G.map_comp_assoc]

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Γ : Type u} [Group Γ] {R : Type u} [CommRing R] [Algebra k R]
  {S : Type u} [CommRing S] [Algebra k S]

open HomQuotientStack HomCoordinateRing

namespace EquivariantModule

section ExtendCoact

variable {k H A C M : Type*} [CommRing k] [CommRing H] [Algebra k H] [CommRing A] [Algebra k A]
  [CommRing C] [Algebra k C] [Algebra A C] [AddCommGroup M] [Module k M] [Module A M]
  [IsScalarTower k A M] {coactA : A →ₐ[k] A ⊗[k] H} {coactM : M →ₗ[k] M ⊗[k] H}
  (v : C →ₐ[k] A ⊗[k] H) (hv : ∀ a, v (algebraMap A C a) = coactA a)
  (hM : ∀ (a : A) (m : M), coactM (a • m) = tensorSMul (coactA a) (coactM m))

/-- The map `c ⊗ m ↦ v c • coactM m` out of an extension of scalars of the module `M`, for an
algebra map `v` that extends the coaction on `A`. -/
def extendCoact : C ⊗[A] M →+ M ⊗[k] H :=
  TensorProduct.liftAddHom
    { toFun := fun c => (tensorSMul (v c) ∘ₗ coactM).toAddMonoidHom
      map_zero' := AddMonoidHom.ext fun m => by
        rw [map_zero, map_zero]
        rfl
      map_add' := fun c d => AddMonoidHom.ext fun m => by
        rw [map_add, map_add]
        rfl } fun a c m => by
    change tensorSMul (v (a • c)) (coactM m) = tensorSMul (v c) (coactM (a • m))
    rw [hM, ← tensorSMul_mul, ← hv, ← map_mul, mul_comm, Algebra.smul_def]

/-- Its value on pure tensors. -/
theorem extendCoact_tmul (c : C) (m : M) :
    extendCoact v hv hM (c ⊗ₜ m) = tensorSMul (v c) (coactM m) :=
  rfl

/-- It is semilinear. -/
theorem extendCoact_smul (c : C) (n : C ⊗[A] M) :
    extendCoact v hv hM (c • n) = tensorSMul (v c) (extendCoact v hv hM n) := by
  induction n using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul d m =>
    rw [smul_tmul', extendCoact_tmul, extendCoact_tmul, smul_eq_mul, map_mul, tensorSMul_mul]

end ExtendCoact

/-- The restriction to the unit section of the coaction of a trivial torsor. -/
theorem unitSection_trivialCoact (b : R ⊗[k] H) :
    Torsor.unitSection (Torsor.trivialCoact k H R b) = b := by
  have h : ∀ z : (R ⊗[k] H) ⊗[k] H, Torsor.unitSection z =
      TensorProduct.rid k _ ((Coalgebra.counit (R := k) (A := H)).lTensor _ z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x h => simp [Torsor.unitSection, Algebra.smul_def, mul_comm]
  rw [h, Torsor.trivialCoact_counit, TensorProduct.rid_tmul, one_smul]

/-- The unit sections of trivial torsors are compatible with maps of the bases. -/
theorem unitSection_map (f : R →ₐ[k] S) (b : R ⊗[k] H) :
    Torsor.unitSection (Algebra.TensorProduct.map f (AlgHom.id k H) b) =
      f (Torsor.unitSection b) := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r h => simp [Torsor.unitSection]

namespace Pullback

variable {M : EquivariantModule k H Γ} {y : HomQuotientPoint k H Γ R}

/-- Additive maps out of a pullback are equal when they agree on pure tensors. -/
theorem addHom_ext {X : Type*} [AddCommMonoid X] {f g : Pullback M y →+ X}
    (h : ∀ (b : y.torsor.carrier) (m : M.rep.carrier), f (b ⊗ₜ m) = g (b ⊗ₜ m))
    (n : Pullback M y) : f n = g n :=
  TensorProduct.induction_on n (f.map_zero.trans g.map_zero.symm) h fun x y hx hy =>
    (f.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (g.map_add x y).symm)

/-- The image of the coaction on a pullback under a semilinear map. -/
theorem rTensor_coact_tmul {N : Type u} [AddCommGroup N] [Module k N] [Module S N]
    [IsScalarTower k S N] (s : y.torsor.carrier →ₐ[k] S) (j : Pullback M y →ₗ[k] N)
    (hj : ∀ b n, j (b • n) = s b • j n) (b : y.torsor.carrier) (m : M.rep.carrier) :
    j.rTensor H (Pullback.coact M y (b ⊗ₜ m)) =
      tensorSMul (Algebra.TensorProduct.map s (AlgHom.id k H) (y.torsor.coact b))
        ((j ∘ₗ inclusion k (HomCoordinateRing k H Γ) y.torsor.carrier M.rep.carrier).rTensor H
          (M.rep.coact m)) :=
  (rTensor_tensorSMul s j hj (y.torsor.coact b) _).trans
    (congrArg _ (LinearMap.rTensor_comp_apply H j _ _).symm)

variable (M y) in
/-- The sections of the sheaf of an equivariant module, as elements of the pullback. -/
def ofFiber : Fiber (toSheaf.obj M) y →ₗ[k] Pullback M y where
  toFun n := Invariants.val (isSemilinear_coact M y) n
  map_add' := map_add (Invariants.val (isSemilinear_coact M y))
  map_smul' c n := (congrArg (· • Invariants.val (isSemilinear_coact M y) n)
    (y.torsor.str.commutes c)).trans (algebraMap_smul y.torsor.carrier c _)

/-- The functions on the base act through the functions on the torsor. -/
theorem ofFiber_smul (r : R) (n : Fiber (toSheaf.obj M) y) :
    ofFiber M y (r • n) = y.torsor.str r • ofFiber M y n :=
  rfl

/-- The restriction of sections is the restriction of the elements of the pullbacks. -/
theorem ofFiber_map {z : HomQuotientPoint k H Γ S} (φ : of y ⟶ of z)
    (n : Fiber (toSheaf.obj M) y) :
    ofFiber M z (Fiber.map (toSheaf.obj M) φ n) = Pullback.map M φ.2 (ofFiber M y n) :=
  rfl

/-- The sections are invariant. -/
theorem coact_ofFiber (n : Fiber (toSheaf.obj M) y) :
    Pullback.coact M y (ofFiber M y n) = ofFiber M y n ⊗ₜ[k] (1 : H) :=
  Invariants.coact_val (isSemilinear_coact M y) n

end Pullback

section Counit

variable (M : EquivariantModule k H Γ)

/-- The evaluation at the conjugates of the universal homomorphism is the conjugation action. -/
theorem eval_conjugates_universal (a : HomCoordinateRing k H Γ) :
    eval (conjugates universal) a = conjugation k H Γ a := by
  suffices h : eval (conjugates universal) = conjugation k H Γ from AlgHom.congr_fun h a
  exact algHom_ext fun γ => by rw [map_eval_universal, map_conjugation_eq_conjugates]

/-- The evaluation of the functions on the trivial torsor at the unit section. -/
def evalUnit : (universalPoint k H Γ).torsor.carrier →ₐ[HomCoordinateRing k H Γ]
    HomCoordinateRing k H Γ :=
  { Torsor.unitSection (k := k) (H := H) (R := HomCoordinateRing k H Γ) with
    commutes' := fun a => (congrArg Torsor.unitSection (eval_conjugates_universal a)).trans
      (unitSection_conjugation a) }

/-- The evaluation of the pullback to the universal point at the unit section. -/
def unitEval : Pullback M (universalPoint k H Γ) →ₗ[k] M.rep.carrier :=
  ((TensorProduct.lid (HomCoordinateRing k H Γ) M.rep.carrier).toLinearMap ∘ₗ
    evalUnit.toLinearMap.rTensor M.rep.carrier).restrictScalars k

/-- Its value on pure tensors. -/
theorem unitEval_tmul (b : (universalPoint k H Γ).torsor.carrier) (m : M.rep.carrier) :
    unitEval M (b ⊗ₜ m) = evalUnit b • m :=
  rfl

/-- The evaluation is semilinear. -/
theorem unitEval_smul (b : (universalPoint k H Γ).torsor.carrier)
    (n : Pullback M (universalPoint k H Γ)) :
    unitEval M (b • n) = Torsor.unitSection b • unitEval M n :=
  (congrArg (TensorProduct.lid (HomCoordinateRing k H Γ) M.rep.carrier)
    (rTensor_smul evalUnit b n)).trans ((TensorProduct.lid _ M.rep.carrier).map_smul _ _)

/-- The sections of the sheaf of an equivariant module over the universal point, as elements of the
module: their values at the unit section. -/
def counitApp : Fiber (toSheaf.obj M) (universalPoint k H Γ) →ₗ[HomCoordinateRing k H Γ]
    M.rep.carrier where
  toFun n := unitEval M (Pullback.ofFiber M _ n)
  map_add' m n := by rw [map_add, map_add]
  map_smul' a n := (unitEval_smul M (Torsor.trivialStr k H _ a) _).trans
    (congrArg (· • unitEval M (Pullback.ofFiber M _ n))
      (AlgHom.congr_fun Torsor.unitSection_comp_trivialStr a))

/-- The sections over the universal point are the elements of the module. -/
theorem bijective_counitApp : Function.Bijective (counitApp M) :=
  Invariants.bijective_comp_val (Pullback.isSemilinear_coact M (universalPoint k H Γ))
    (Pullback.coassoc_coact M _) (Pullback.counit_coact M _) Torsor.unitSection
    (AlgHom.congr_fun Torsor.unitSection_comp_trivialStr) (unitEval M).toAddMonoidHom
    (unitEval_smul M) fun X _ _ g hg => by
      obtain ⟨l, hl, hu⟩ := existsUnique_lift_rTensor evalUnit g hg
      let e := TensorProduct.lid (HomCoordinateRing k H Γ) M.rep.carrier
      refine ⟨l ∘ₗ e.symm.toLinearMap, fun n => ?_, fun l' hl' => ?_⟩
      · exact (congrArg l (e.symm_apply_apply _)).trans (hl n)
      · rw [← hu (l' ∘ₗ e.toLinearMap) hl']
        exact LinearMap.ext fun m => congrArg l' (e.apply_symm_apply m).symm

/-- The evaluation at the conjugates of the conjugates, at the unit section. -/
theorem unitSection_eval_conjugates (a : HomCoordinateRing k H Γ) :
    Torsor.unitSection (eval (conjugates (conjugates universal)) a) = conjugation k H Γ a := by
  suffices h : Torsor.unitSection.comp (eval (conjugates (conjugates universal))) =
    conjugation k H Γ from AlgHom.congr_fun h a
  exact algHom_ext fun γ => by
    rw [Points.map_comp, map_eval_universal, map_unitSection_conjugates,
      map_conjugation_eq_conjugates]

/-- The evaluation at the unit section of the pullback to the conjugates of the universal
homomorphism. -/
def twistConj : Pullback M (trivialPoint (conjugates universal)) →+ M.rep.carrier ⊗[k] H :=
  extendCoact (C := (trivialPoint (conjugates universal)).torsor.carrier)
    (Torsor.unitSection (R := HomCoordinateRing k H Γ ⊗[k] H)) unitSection_eval_conjugates
    M.coact_smul

/-- The evaluation is semilinear. -/
theorem twistConj_smul
    (b : (trivialPoint (conjugates (universal (k := k) (H := H) (Γ := Γ)))).torsor.carrier)
    (n : Pullback M (trivialPoint (conjugates universal))) : twistConj M (b • n) =
      tensorSMul (Torsor.unitSection (R := HomCoordinateRing k H Γ ⊗[k] H) b) (twistConj M n) :=
  extendCoact_smul (C := (trivialPoint (conjugates universal)).torsor.carrier)
    (Torsor.unitSection (R := HomCoordinateRing k H Γ ⊗[k] H)) unitSection_eval_conjugates
    M.coact_smul b n

/-- The unit section is a section. -/
theorem unitSection_trivialStr (r : R) : Torsor.unitSection (Torsor.trivialStr k H R r) = r :=
  AlgHom.congr_fun Torsor.unitSection_comp_trivialStr r

/-- The evaluation is linear over the functions on the base. -/
theorem twistConj_str_smul (x : HomCoordinateRing k H Γ ⊗[k] H)
    (n : Pullback M (trivialPoint (conjugates universal))) :
    twistConj M ((trivialPoint (conjugates universal)).torsor.str x • n) =
      tensorSMul x (twistConj M n) :=
  (twistConj_smul M _ n).trans
    (congrArg (fun x => tensorSMul x (twistConj M n)) (unitSection_trivialStr x))

/-- The evaluation of the coaction on the pullback. -/
theorem rTensor_unitEval_coact (b : (universalPoint k H Γ).torsor.carrier) (m : M.rep.carrier) :
    (unitEval M).rTensor H (Pullback.coact M (universalPoint k H Γ) (b ⊗ₜ m)) =
      tensorSMul (show HomCoordinateRing k H Γ ⊗[k] H from b) (M.rep.coact m) := by
  have e : unitEval M ∘ₗ inclusion k (HomCoordinateRing k H Γ)
      (universalPoint k H Γ).torsor.carrier M.rep.carrier = LinearMap.id :=
    LinearMap.ext fun m => (unitEval_tmul M 1 m).trans (by rw [map_one, one_smul]; rfl)
  refine (Pullback.rTensor_coact_tmul Torsor.unitSection (unitEval M) (unitEval_smul M)
    b m).trans ?_
  rw [e, LinearMap.rTensor_id_apply]
  exact congrArg (fun x => tensorSMul x (M.rep.coact m))
    (AlgHom.congr_fun Torsor.unitSection_tensor_comp_trivialCoact b)

/-- The evaluation of the restriction to the conjugates. -/
theorem twistConj_toConjugates (n : Pullback M (universalPoint k H Γ)) :
    twistConj M (Pullback.map M (toConjugates universal).2 n) =
      (unitEval M).rTensor H (Pullback.coact M (universalPoint k H Γ) n) :=
  Pullback.addHom_ext
    (f := (twistConj M).comp (Pullback.map M (toConjugates universal).2).toAddMonoidHom)
    (g := ((unitEval M).rTensor H ∘ₗ Pullback.coact M (universalPoint k H Γ)).toAddMonoidHom)
    (fun b m => Eq.trans (congrArg (fun x => tensorSMul x (M.rep.coact m))
      (unitSection_trivialCoact _)) (rTensor_unitEval_coact M b m).symm) n

/-- The evaluation of the restriction along the conjugation action. -/
theorem twistConj_ofMap (n : Pullback M (universalPoint k H Γ)) :
    twistConj M (Pullback.map M (ofMap (conjugation k H Γ) map_conjugation_eq_conjugates).2 n) =
      M.rep.coact (unitEval M n) :=
  Pullback.addHom_ext
    (f := (twistConj M).comp (Pullback.map M
      (ofMap (conjugation k H Γ) map_conjugation_eq_conjugates).2).toAddMonoidHom)
    (g := (M.rep.coact ∘ₗ unitEval M).toAddMonoidHom)
    (fun b m => Eq.trans (congrArg (fun x => tensorSMul x (M.rep.coact m))
      (unitSection_map (conjugation k H Γ) b)) (M.coact_smul _ m).symm) n

/-- The evaluation at the conjugates of sections over the universal point. -/
theorem twistConj_conjugate (z : Fiber (toSheaf.obj M) (universalPoint k H Γ) ⊗[k] H) :
    twistConj M (Pullback.ofFiber M _ (Fiber.conjugate (toSheaf.obj M) universal z)) =
      ((counitApp M).restrictScalars k).rTensor H z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul n h =>
    rw [Fiber.conjugate_tmul, Pullback.ofFiber_smul, twistConj_str_smul, Pullback.ofFiber_map,
      twistConj_toConjugates, Pullback.coact_ofFiber, LinearMap.rTensor_tmul, tensorSMul_tmul,
      one_smul, mul_one]
    rfl

/-- The identification of the sections with the elements of the module is equivariant. -/
theorem coact_counitApp (n : Fiber (toSheaf.obj M) (universalPoint k H Γ)) :
    M.rep.coact (counitApp M n) = ((counitApp M).restrictScalars k).rTensor H
      (Fiber.coact (toSheaf.obj M) (conjugation k H Γ) map_conjugation_eq_conjugates n) := by
  rw [← twistConj_conjugate, Fiber.conjugate_coact]
  exact (twistConj_ofMap M _).symm

/-- The identification of the sections with the elements of the module is natural. -/
theorem counitApp_map {M N : EquivariantModule k H Γ} (α : M ⟶ N)
    (n : Fiber (toSheaf.obj M) (universalPoint k H Γ)) :
    counitApp N (Fiber.app (toSheaf.map α) _ n) = α.1 (counitApp M n) :=
  Pullback.addHom_ext
    (f := (unitEval N ∘ₗ Pullback.mapModule α (universalPoint k H Γ)).toAddMonoidHom)
    (g := (α.1.restrictScalars k ∘ₗ unitEval M).toAddMonoidHom)
    (fun b m => (map_smul α.1 (evalUnit b) m).symm) (Pullback.ofFiber M _ n)

end Counit

section Unit

/-- A map with the universal property of an extension of scalars, as an isomorphism. -/
def extendEquiv {A B M N : Type u} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M]
    [Module A M] [AddCommGroup N] [Module B N] (j : M →+ N)
    (hj : ∀ (a : A) (m : M), j (a • m) = algebraMap A B a • j m)
    (h : ∀ (X : Type u) [AddCommGroup X] [Module B X] (g : M →+ X),
      (∀ (a : A) (m : M), g (a • m) = algebraMap A B a • g m) →
        ∃! l : N →ₗ[B] X, ∀ m, l (j m) = g m) : B ⊗[A] M ≃ₗ[B] N :=
  let _ : Module A N := Module.compHom N (algebraMap A B)
  have : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let j' : M →ₗ[A] N := { j with map_smul' := hj }
  (isBaseChange_of_existsUnique j' h).equiv

/-- Its value on pure tensors. -/
theorem extendEquiv_tmul {A B M N : Type u} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M]
    [Module A M] [AddCommGroup N] [Module B N] (j : M →+ N) (hj) (h) (b : B) (m : M) :
    (extendEquiv j hj h : B ⊗[A] M ≃ₗ[B] N) (b ⊗ₜ m) = b • j m := by
  let _ : Module A N := Module.compHom N (algebraMap A B)
  have : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let j' : M →ₗ[A] N := { j with map_smul' := hj }
  exact (isBaseChange_of_existsUnique j' h).equiv_tmul b m

variable (F : (HomQuotientStack k H Γ).QCoh) (y : HomQuotientPoint k H Γ R)

/-- The morphism from the universal point to the point of the homomorphism of a point `y`, over the
functions on the torsor of `y`. -/
def fromUniversal : of (universalPoint k H Γ) ⟶ of (trivialPoint y.rep) :=
  ofMap (eval y.rep) (map_eval_universal y.rep)

/-- The pullback of the module of a sheaf to the torsor of a point is the fibre of the sheaf at the
homomorphism of the point. -/
def pullbackEquiv :
    Pullback (ofSheaf.obj F) y ≃ₗ[y.torsor.carrier] Fiber F (trivialPoint y.rep) :=
  let _ : Module y.torsor.carrier (Fiber F (trivialPoint y.rep)) :=
    Fiber.instModule F (trivialPoint y.rep)
  extendEquiv (A := HomCoordinateRing k H Γ) (B := y.torsor.carrier)
    (Fiber.map F (fromUniversal y)).toAddMonoidHom (Fiber.map_smul F (fromUniversal y))
    (Fiber.existsUnique_lift F (fromUniversal y))

/-- Its value on pure tensors. -/
theorem pullbackEquiv_tmul (b : y.torsor.carrier) (m : Fiber F (universalPoint k H Γ)) :
    pullbackEquiv F y (TensorProduct.tmul _ (M := y.torsor.carrier) b m) =
      b • Fiber.map F (fromUniversal y) m :=
  let _ : Module y.torsor.carrier (Fiber F (trivialPoint y.rep)) :=
    Fiber.instModule F (trivialPoint y.rep)
  extendEquiv_tmul (A := HomCoordinateRing k H Γ) (B := y.torsor.carrier)
    (Fiber.map F (fromUniversal y)).toAddMonoidHom (Fiber.map_smul F (fromUniversal y))
    (Fiber.existsUnique_lift F (fromUniversal y)) b m

/-- It is equivariant. -/
theorem coact_pullbackEquiv (n : Pullback (ofSheaf.obj F) y) :
    Fiber.coact F y.torsor.coact (map_coact_rep y) (pullbackEquiv F y n) =
      ((pullbackEquiv F y).toLinearMap.restrictScalars k).rTensor H
        (Pullback.coact (ofSheaf.obj F) y n) := by
  let j := (pullbackEquiv F y).toLinearMap.restrictScalars k
  refine Pullback.addHom_ext
    (f := (Fiber.coact F y.torsor.coact (map_coact_rep y) ∘ₗ j).toAddMonoidHom)
    (g := (j.rTensor H ∘ₗ Pullback.coact (ofSheaf.obj F) y).toAddMonoidHom) (fun b m => ?_) n
  refine Eq.trans ?_ (Pullback.rTensor_coact_tmul (AlgHom.id k y.torsor.carrier) j
    (map_smul (pullbackEquiv F y)) b m).symm
  have e : j ∘ₗ inclusion k (HomCoordinateRing k H Γ) y.torsor.carrier
      (ofSheaf.obj F).rep.carrier = Fiber.map F (fromUniversal y) :=
    LinearMap.ext fun m => (pullbackEquiv_tmul F y 1 m).trans (one_smul y.torsor.carrier _)
  rw [e, Algebra.TensorProduct.map_id]
  refine (congrArg (Fiber.coact F y.torsor.coact (map_coact_rep y))
    (pullbackEquiv_tmul F y b m)).trans ?_
  refine (Fiber.coact_smul F (map_coact_rep y) b _).trans ?_
  exact congrArg _ (Fiber.coact_map F map_conjugation_eq_conjugates (eval y.rep)
    (map_eval_universal y.rep) (map_coact_rep y) (coact_eval_rep y) m)

/-- The sections over a point are invariant elements of the pullback to its torsor. -/
theorem coact_pullbackEquiv_symm (m : Fiber F y) :
    Pullback.coact (ofSheaf.obj F) y ((pullbackEquiv F y).symm (Fiber.map F (toRep y) m)) =
      (pullbackEquiv F y).symm (Fiber.map F (toRep y) m) ⊗ₜ[k] (1 : H) := by
  let e := (pullbackEquiv F y).restrictScalars k
  have h := coact_pullbackEquiv F y ((pullbackEquiv F y).symm (Fiber.map F (toRep y) m))
  rw [LinearEquiv.apply_symm_apply, Fiber.coact_toRep] at h
  refine (e.rTensor H).injective (h.symm.trans ?_)
  exact congrArg (· ⊗ₜ[k] (1 : H)) (e.apply_symm_apply _).symm

/-- The sections of a sheaf over a point, as sections of the sheaf of its equivariant module: their
restrictions to the torsor of the point. -/
def unitApp : Fiber F y →ₗ[R] Fiber (toSheaf.obj (ofSheaf.obj F)) y where
  toFun m := ⟨(pullbackEquiv F y).symm (Fiber.map F (toRep y) m), coact_pullbackEquiv_symm F y m⟩
  map_add' m n := Subtype.ext ((congrArg (pullbackEquiv F y).symm
    (map_add (Fiber.map F (toRep y)) m n)).trans (map_add _ _ _))
  map_smul' r m := Subtype.ext
    ((congrArg (pullbackEquiv F y).symm (Fiber.map_smul F (toRep y) r m)).trans (map_smul _ _ _))

/-- The restriction of a section to the torsor of the point. -/
theorem pullbackEquiv_ofFiber_unitApp (m : Fiber F y) :
    pullbackEquiv F y (Pullback.ofFiber _ y (unitApp F y m)) = Fiber.map F (toRep y) m :=
  (pullbackEquiv F y).apply_symm_apply _

/-- Every sheaf has the same sections as the sheaf of its equivariant module. -/
theorem bijective_unitApp : Function.Bijective (unitApp F y) :=
  Invariants.bijective_codRestrict (Pullback.isSemilinear_coact (ofSheaf.obj F) y)
    (Pullback.coassoc_coact _ y) (Pullback.counit_coact _ y)
    ((pullbackEquiv F y).symm.toAddEquiv.toAddMonoidHom.comp (Fiber.map F (toRep y)).toAddMonoidHom)
    (fun r m => (congrArg (pullbackEquiv F y).symm (Fiber.map_smul F (toRep y) r m)).trans
      (map_smul (pullbackEquiv F y).symm _ _)) (fun X _ _ g hg => by
      obtain ⟨l, hl, hu⟩ := Fiber.existsUnique_lift F (toRep y) X g hg
      refine ⟨l ∘ₗ (pullbackEquiv F y).toLinearMap, fun m => ?_, fun l' hl' => ?_⟩
      · exact (congrArg l ((pullbackEquiv F y).apply_symm_apply _)).trans (hl m)
      · rw [← hu (l' ∘ₗ (pullbackEquiv F y).symm.toLinearMap) hl']
        exact LinearMap.ext fun m => congrArg l' ((pullbackEquiv F y).symm_apply_apply m).symm)
    (unitApp F y) fun _ => rfl

variable {y} {z : HomQuotientPoint k H Γ S} (φ : of y ⟶ of z)

/-- The identification with the pullback is natural in the point. -/
theorem pullbackEquiv_map (n : Pullback (ofSheaf.obj F) y) :
    pullbackEquiv F z (Pullback.map _ φ.2 n) =
      Fiber.map F (ofMap φ.1.2 φ.2.2) (pullbackEquiv F y n) := by
  refine Pullback.addHom_ext
    (f := (pullbackEquiv F z).toAddEquiv.toAddMonoidHom.comp (Pullback.map _ φ.2).toAddMonoidHom)
    (g := (Fiber.map F (ofMap φ.1.2 φ.2.2)).toAddMonoidHom.comp
      (pullbackEquiv F y).toAddEquiv.toAddMonoidHom) (fun b m => ?_) n
  refine (pullbackEquiv_tmul F z (torsorMap φ.2 b) m).trans (Eq.symm ?_)
  refine (congrArg (Fiber.map F (ofMap φ.1.2 φ.2.2)) (pullbackEquiv_tmul F y b m)).trans ?_
  refine (Fiber.map_smul F (ofMap φ.1.2 φ.2.2) _ _).trans (congrArg (φ.1.2 b • ·) ?_)
  exact Fiber.map_ofMap_map_ofMap F (eval y.rep) (map_eval_universal y.rep) φ.1.2 φ.2.2 _ _
    (torsorMap φ.2).commutes m

/-- The identification of the sections is natural in the point. -/
theorem unitApp_map (m : Fiber F y) :
    unitApp F z (Fiber.map F φ m) = Fiber.map (toSheaf.obj (ofSheaf.obj F)) φ (unitApp F y m) := by
  refine Invariants.val_injective (Pullback.isSemilinear_coact (ofSheaf.obj F) z)
    ((pullbackEquiv F z).injective ?_)
  refine (pullbackEquiv_ofFiber_unitApp F z _).trans (Eq.symm ?_)
  refine (pullbackEquiv_map F φ (Pullback.ofFiber _ y (unitApp F y m))).trans ?_
  rw [pullbackEquiv_ofFiber_unitApp]
  exact (Fiber.map_comp F (toRep y) (ofMap φ.1.2 φ.2.2) m).symm.trans
    ((congrArg (fun ψ => Fiber.map F ψ m) (comp_toRep φ).symm).trans
      (Fiber.map_comp F φ (toRep z) m))

/-- The identification with the pullback is natural in the sheaf. -/
theorem pullbackEquiv_mapModule {G : (HomQuotientStack k H Γ).QCoh} (α : F ⟶ G)
    (n : Pullback (ofSheaf.obj F) y) :
    pullbackEquiv G y (Pullback.mapModule (ofSheaf.map α) y n) =
      Fiber.app α (trivialPoint y.rep) (pullbackEquiv F y n) := by
  refine Pullback.addHom_ext
    (f := (pullbackEquiv G y).toAddEquiv.toAddMonoidHom.comp
      (Pullback.mapModule (ofSheaf.map α) y).toAddMonoidHom)
    (g := (Fiber.app α (trivialPoint y.rep)).toAddMonoidHom.comp
      (pullbackEquiv F y).toAddEquiv.toAddMonoidHom) (fun b m => ?_) n
  refine (pullbackEquiv_tmul G y b (Fiber.app α _ m)).trans (Eq.symm ?_)
  refine (congrArg (Fiber.app α _) (pullbackEquiv_tmul F y b m)).trans ?_
  exact (map_smul (Fiber.app α _) _ _).trans (congrArg _ (Fiber.app_map α (fromUniversal y) m))

/-- The identification of the sections is natural in the sheaf. -/
theorem unitApp_app {G : (HomQuotientStack k H Γ).QCoh} (α : F ⟶ G) (m : Fiber F y) :
    unitApp G y (Fiber.app α y m) = Fiber.app (toSheaf.map (ofSheaf.map α)) y (unitApp F y m) := by
  refine Invariants.val_injective (Pullback.isSemilinear_coact (ofSheaf.obj G) y)
    ((pullbackEquiv G y).injective ?_)
  refine (pullbackEquiv_ofFiber_unitApp G y _).trans (Eq.symm ?_)
  refine (pullbackEquiv_mapModule F α (Pullback.ofFiber _ y (unitApp F y m))).trans ?_
  rw [pullbackEquiv_ofFiber_unitApp, Fiber.app_map]

end Unit

/-- The quasi-coherent sheaves on the quotient stack are the sheaves of equivariant modules, and the
maps of sheaves are the maps of equivariant modules. -/
instance isEquivalence_toSheaf :
    (toSheaf : EquivariantModule k H Γ ⥤ (HomQuotientStack k H Γ).QCoh).IsEquivalence :=
  let ε : toSheaf ⋙ ofSheaf ⟶ 𝟭 (EquivariantModule k H Γ) :=
    { app := fun M => ⟨counitApp M, coact_counitApp M⟩
      naturality := fun _ _ α => Subtype.ext (LinearMap.ext (counitApp_map α)) }
  let η : 𝟭 (HomQuotientStack k H Γ).QCoh ⟶ ofSheaf ⋙ toSheaf :=
    { app := fun F => ⟨fun x => unitApp F x.2, fun φ m => unitApp_map F φ m⟩
      naturality := fun F _ α => Subtype.ext (funext fun _ => LinearMap.ext (unitApp_app F α)) }
  have : ∀ M, IsIso (ε.app M) := fun M => isIso_of_bijective _ (bijective_counitApp M)
  have : ∀ F, IsIso (η.app F) := fun F =>
    isIso_of_bijective_app _ fun x => bijective_unitApp F x.2
  have := NatIso.isIso_of_isIso_app ε
  have := NatIso.isIso_of_isIso_app η
  (CategoryTheory.Equivalence.mk ofSheaf toSheaf (asIso η) (asIso ε)).isEquivalence_inverse

end EquivariantModule

end Published5
