/-
Sections of the sheaf of an equivariant module over trivial torsors.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Stack.Cover
import Canon.Lemmas.Links5.Proofs.EquivariantSheaf.Modules
import Canon.Lemmas.Links5.Proofs.EquivariantSheaf.Restriction
import Canon.Lemmas.Published5.SheafEquivalence
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterStack.EquivariantSheaf

/-!
# The sheaf of an equivariant module over trivial torsors

The sections of `Published5.EquivariantModule.toSheaf` over a point on a trivial torsor are the
invariant elements of the pullback of the module to the torsor.  The module of
`Canon.EquivariantModule.toSheaf` at the same point is the extension of scalars to the base.  The
value at the unit section of the torsor identifies the two, and the identification is natural.

## Main definitions

* `Links5.EquivariantSheaf.sectionsToFiber`: the value at the unit section.

## Main results

* `Links5.EquivariantSheaf.bijective_sectionsToFiber`: it is bijective.
* `Links5.EquivariantSheaf.sectionsToFiber_map`, `Links5.EquivariantSheaf.sectionsToFiber_app`: it
  is natural in the point and in the module.
-/

open AffineGroup CategoryTheory CharacterStack FactorizationHomology.Bridge Published5
open TensorProduct

universe u

noncomputable section

namespace Links5.EquivariantSheaf

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Γ : Type u} [Group Γ]

/-- Maps out of the module at a point of the sheaf of an equivariant module. -/
theorem existsUnique_lift_fiber (V : Canon.EquivariantModule k H Γ)
    (p : Canon.CharacterStackPoint (Canon.affineGroupPoints k H) Γ) {X : Type u} [AddCommGroup X]
    [Module k X] [Module p.ring X] [IsScalarTower k p.ring X] (g : V.rep.module →ₗ[k] X)
    (hg : ∀ a v, g (V.smul a v) = Canon.HomAlgebra.lift p.hom a • g v) :
    ∃! l : Canon.EquivariantModule.Fiber V p →ₗ[p.ring] X,
      ∀ v, l (Submodule.Quotient.mk ((1 : p.ring) ⊗ₜ[k] v)) = g v := by
  have h : Canon.EquivariantModule.relations V p ≤ LinearMap.ker (g.liftBaseChange p.ring) := by
    rw [Canon.EquivariantModule.relations, Submodule.span_le]
    rintro _ ⟨⟨a, v⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero, LinearMap.liftBaseChange_tmul,
      LinearMap.liftBaseChange_tmul, one_smul, hg]
  refine ⟨(Canon.EquivariantModule.relations V p).liftQ (g.liftBaseChange p.ring) h, fun v => ?_,
    fun l hl => Submodule.linearMap_qext _ (TensorProduct.AlgebraTensorModule.curry_injective
      (LinearMap.ext_ring (LinearMap.ext fun v => ?_)))⟩
  · simp
  · simpa using hl v

variable (M : Published5.EquivariantModule k H Γ)

section Fiber

variable (p : Canon.CharacterStackPoint (Canon.affineGroupPoints k H) Γ)

/-- The module at a point of the sheaf of the equivariant module `M`. -/
abbrev fiber : Type u :=
  Canon.EquivariantModule.Fiber ((moduleFunctor k H Γ).obj M) p

/-- The element of the module at a point given by a function on the base and an element of `M`. -/
def mkFiber : p.ring →ₗ[k] M.rep.carrier →ₗ[k] fiber M p :=
  (TensorProduct.mk k p.ring M.rep.carrier).compr₂
    ((Canon.EquivariantModule.relations ((moduleFunctor k H Γ).obj M) p).mkQ.restrictScalars k)

/-- The functions on the base act on the first factor. -/
theorem smul_mkFiber (r s : p.ring) (m : M.rep.carrier) :
    r • mkFiber M p s m = mkFiber M p (r * s) m :=
  rfl

/-- The functions on the representation variety can be moved to the first factor. -/
theorem mkFiber_smul (a : HomCoordinateRing k H Γ) (r : p.ring) (m : M.rep.carrier) :
    mkFiber M p r (a • m) = mkFiber M p (HomCoordinateRing.eval (R := p.ring) p.hom a * r) m := by
  have h := Canon.EquivariantModule.mk_lift_tmul ((moduleFunctor k H Γ).obj M) p
    (ringEquiv k H Γ a) m
  have h₁ : Canon.HomAlgebra.lift p.hom (ringEquiv k H Γ a) =
      HomCoordinateRing.eval (R := p.ring) p.hom a :=
    lift_ringEquiv (R := p.ring) p.hom a
  rw [h₁] at h
  have h₂ : mkFiber M p 1 (a • m) =
      mkFiber M p (HomCoordinateRing.eval (R := p.ring) p.hom a) m :=
    Eq.trans (congrArg (mkFiber M p 1) (smulHom_ringEquiv M a m).symm) h.symm
  rw [← mul_one r, ← smul_mkFiber, h₂, smul_mkFiber, mul_comm, mul_one]

/-- The restriction of the functions on the trivial torsor to the unit section. -/
def unitHom : (pointOf p).torsor.carrier →ₐ[k] p.ring :=
  Torsor.unitSection (R := p.ring) (H := H)

/-- The functions on the representation variety at the unit section. -/
theorem unitHom_algebraMap (a : HomCoordinateRing k H Γ) :
    unitHom p (algebraMap (HomCoordinateRing k H Γ) ((pointOf p).torsor.carrier) a) =
      HomCoordinateRing.eval (R := p.ring) p.hom a := by
  suffices h : Torsor.unitSection.comp (HomCoordinateRing.eval (conjugates (R := p.ring) p.hom)) =
    HomCoordinateRing.eval (R := p.ring) p.hom from AlgHom.congr_fun h a
  refine HomCoordinateRing.algHom_ext fun γ => ?_
  rw [Points.map_comp, HomCoordinateRing.map_eval_universal]
  exact (map_unitSection_conjugates (R := p.ring) p.hom γ).trans
    (HomCoordinateRing.map_eval_universal (R := p.ring) p.hom γ).symm

/-- The value at the unit section of an element of the pullback to the trivial torsor. -/
def toFiber : EquivariantModule.Pullback M (pointOf p) →+ fiber M p :=
  TensorProduct.liftAddHom (LinearMap.toAddMonoidHom'.comp
    (mkFiber M p ∘ₗ (unitHom p).toLinearMap).toAddMonoidHom) fun a b m => by
    refine Eq.trans ?_ (mkFiber_smul M p a _ m).symm
    rw [← unitHom_algebraMap, AlgHom.toLinearMap_apply, ← map_mul, ← Algebra.smul_def]
    rfl

/-- The value on pure tensors. -/
theorem toFiber_tmul (b : (pointOf p).torsor.carrier) (m : M.rep.carrier) :
    toFiber M p (b ⊗ₜ m) = mkFiber M p (unitHom p b) m :=
  rfl

/-- The value on the elements of the module. -/
theorem toFiber_one_tmul (m : M.rep.carrier) :
    toFiber M p ((1 : (pointOf p).torsor.carrier) ⊗ₜ m) = mkFiber M p 1 m := by
  rw [toFiber_tmul, map_one]

/-- The value at the unit section is semilinear. -/
theorem toFiber_smul (b : (pointOf p).torsor.carrier)
    (n : EquivariantModule.Pullback M (pointOf p)) :
    toFiber M p (b • n) = unitHom p b • toFiber M p n :=
  EquivariantModule.Pullback.addHom_ext
    (f := (toFiber M p).comp (DistribSMul.toAddMonoidHom _ b))
    (g := (DistribSMul.toAddMonoidHom _ (unitHom p b)).comp (toFiber M p))
    (fun c m => congrArg (fun r => mkFiber M p r m) (map_mul (unitHom p) b c)) n

/-- The value at the unit section as a linear map. -/
def toFiberLinear : EquivariantModule.Pullback M (pointOf p) →ₗ[k] fiber M p :=
  { toFiber M p with
    map_smul' := fun c n => by
      change toFiber M p (c • n) = c • toFiber M p n
      rw [← algebraMap_smul (pointOf p).torsor.carrier c n, toFiber_smul]
      refine (congrArg (· • toFiber M p n) ((unitHom p).commutes c)).trans ?_
      exact algebraMap_smul p.ring c _ }

/-- The module at a point is the restriction of the pullback to the unit section. -/
theorem existsUnique_lift_toFiber (X : Type u) [AddCommGroup X] [Module p.ring X]
    (g : EquivariantModule.Pullback M (pointOf p) →+ X)
    (hg : ∀ (b : (pointOf p).torsor.carrier) n, g (b • n) = unitHom p b • g n) :
    ∃! l : fiber M p →ₗ[p.ring] X, ∀ n, l (toFiber M p n) = g n := by
  let : Module k X := Module.compHom X (algebraMap k p.ring)
  have : IsScalarTower k p.ring X := .of_algebraMap_smul fun _ _ => rfl
  have h : ∀ (b : (pointOf p).torsor.carrier) (m : M.rep.carrier),
      g (b ⊗ₜ m) = unitHom p b • g ((1 : (pointOf p).torsor.carrier) ⊗ₜ m) := fun b m =>
    (congrArg (fun b : (pointOf p).torsor.carrier => g (b ⊗ₜ m)) (mul_one b).symm).trans
      (hg b ((1 : (pointOf p).torsor.carrier) ⊗ₜ m))
  have h' : ∀ (a : HomCoordinateRing k H Γ) (m : M.rep.carrier),
      g ((1 : (pointOf p).torsor.carrier) ⊗ₜ (a • m)) =
        HomCoordinateRing.eval (R := p.ring) p.hom a •
          g ((1 : (pointOf p).torsor.carrier) ⊗ₜ m) := fun a m => by
    rw [← smul_tmul, h, Algebra.smul_def, mul_one, unitHom_algebraMap]
  let g₁ : M.rep.carrier →ₗ[k] X :=
    { toFun := fun m => g ((1 : (pointOf p).torsor.carrier) ⊗ₜ m)
      map_add' := fun m n => (congrArg g (tmul_add _ m n)).trans (map_add g _ _)
      map_smul' := fun c m => by
        rw [← algebraMap_smul (HomCoordinateRing k H Γ), h', AlgHom.commutes]
        rfl }
  obtain ⟨l, hl, hu⟩ := existsUnique_lift_fiber ((moduleFunctor k H Γ).obj M) p g₁ fun a v => by
    obtain ⟨a, rfl⟩ := (ringEquiv k H Γ).surjective a
    refine (congrArg g₁ (smulHom_ringEquiv M a v)).trans ((h' a v).trans ?_)
    exact congrArg (· • g₁ v) (lift_ringEquiv (R := p.ring) p.hom a).symm
  refine ⟨l, EquivariantModule.Pullback.addHom_ext (f := l.toAddMonoidHom.comp (toFiber M p))
    (g := g) fun b m => ?_, fun l' hl' => hu l' fun v => ?_⟩
  · refine Eq.trans ?_ (h b m).symm
    refine Eq.trans ?_ (congrArg (unitHom p b • ·) (hl m))
    refine Eq.trans ?_ (l.map_smul _ _)
    exact congrArg l (congrArg (fun r => mkFiber M p r m) (mul_one (unitHom p b)).symm)
  · exact (congrArg l' (toFiber_one_tmul M p v).symm).trans (hl' _)

/-- The value at the unit section of a section over a trivial torsor of the sheaf of an equivariant
module. -/
def sectionsToFiber :
    Fiber (EquivariantModule.toSheaf.obj M) (pointOf p) →ₗ[p.ring] fiber M p where
  toFun n := toFiber M p (EquivariantModule.Pullback.ofFiber M _ n)
  map_add' m n := by rw [map_add, map_add]
  map_smul' r n := (toFiber_smul M p (Torsor.trivialStr k H p.ring r) _).trans
    (congrArg (· • toFiber M p (EquivariantModule.Pullback.ofFiber M _ n))
      (AlgHom.congr_fun Torsor.unitSection_comp_trivialStr r))

/-- The sections over a trivial torsor are determined by their values at the unit section, which are
arbitrary. -/
theorem bijective_sectionsToFiber : Function.Bijective (sectionsToFiber M p) :=
  Invariants.bijective_comp_val (EquivariantModule.Pullback.isSemilinear_coact M (pointOf p))
    (EquivariantModule.Pullback.coassoc_coact M _) (EquivariantModule.Pullback.counit_coact M _)
    (unitHom p) (AlgHom.congr_fun Torsor.unitSection_comp_trivialStr) (toFiber M p)
    (toFiber_smul M p) (existsUnique_lift_toFiber M p)

end Fiber

section Evaluation

/-- The evaluation of the image under a map of algebras on the first factor. -/
theorem lift_map_id {B S : Type u} [CommRing B] [Algebra k B] [CommRing S] [Algebra k S]
    (s : B →ₐ[k] S) (g : H →ₐ[k] S) (x : B ⊗[k] H) :
    Algebra.TensorProduct.lift (AlgHom.id k S) g (fun _ _ => Commute.all _ _)
      (Algebra.TensorProduct.map s (AlgHom.id k H) x) =
        Algebra.TensorProduct.lift s g (fun _ _ => Commute.all _ _) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b h => simp

/-- The unit section, moved by a map of trivial torsors and moved back by the point of the group. -/
theorem lift_unitSection_torsorMap {R S : Type u} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] (f : R →ₐ[k] S) (g : Points k H S) (b : R ⊗[k] H) :
    Algebra.TensorProduct.lift (Torsor.unitSection.comp (Stack.torsorMap f g)) g.hom
      (fun _ _ => Commute.all _ _) (Torsor.trivialCoact k H R b) = f (Torsor.unitSection b) := by
  have h : (Torsor.trivial k H R).act (Torsor.unitSection.comp (Stack.torsorMap f g)) g =
      f.comp Torsor.unitSection :=
    (congrArg ((Torsor.trivial k H R).act · g) (Stack.act_unitSection_torsorMap f g)).symm.trans
      ((Stack.act_act _ _ _).trans (by rw [inv_mul_cancel]; exact Stack.act_one _))
  exact AlgHom.congr_fun h b

variable {S N : Type u} [CommRing S] [Algebra k S] [AddCommGroup N] [Module k N] [Module S N]
  [IsScalarTower k S N] (g : Points k H S)

/-- The evaluation of the second factor at a point of the group. -/
def evalAt : N ⊗[k] H →ₗ[k] N :=
  TensorProduct.lift ((Algebra.lsmul k k N).toLinearMap ∘ₗ g.hom.toLinearMap).flip

/-- Its value on pure tensors. -/
theorem evalAt_tmul (n : N) (h : H) : evalAt g (n ⊗ₜ h) = g.hom h • n :=
  rfl

/-- The evaluation is semilinear. -/
theorem evalAt_tensorSMul (x : S ⊗[k] H) (z : N ⊗[k] H) :
    evalAt g (tensorSMul x z) =
      Algebra.TensorProduct.lift (AlgHom.id k S) g.hom (fun _ _ => Commute.all _ _) x •
        evalAt g z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, smul_add, hz, hw]
  | tmul m h =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, add_smul, hx, hy]
    | tmul a h' => simp [evalAt_tmul, smul_smul, mul_comm, mul_left_comm]

end Evaluation

section Naturality

variable {p q : Canon.CharacterStackPoint (Canon.affineGroupPoints k H) Γ} (j : p ⟶ q)

/-- The restriction along a conjugation, followed by the value at the unit section. -/
def restrictFiber : EquivariantModule.Pullback M (pointOf p) →ₗ[k] fiber M q :=
  toFiberLinear M q ∘ₗ EquivariantModule.Pullback.map M (morphismOf j).2

/-- The restriction is semilinear. -/
theorem restrictFiber_smul (b : (pointOf p).torsor.carrier)
    (n : EquivariantModule.Pullback M (pointOf p)) : restrictFiber M j (b • n) =
      Torsor.unitSection.comp (Stack.torsorMap j.ringHom.hom j.conj) b • restrictFiber M j n :=
  (congrArg (toFiber M q) (EquivariantModule.Pullback.map_smul M (morphismOf j).2 b n)).trans
    (toFiber_smul M q _ _)

/-- The restriction of the elements of the module. -/
theorem restrictFiber_inclusion : restrictFiber M j ∘ₗ
    inclusion k (HomCoordinateRing k H Γ) ((pointOf p).torsor.carrier) M.rep.carrier =
      mkFiber M q 1 :=
  LinearMap.ext fun m => (congrArg (fun b : (pointOf q).torsor.carrier => toFiber M q (b ⊗ₜ m))
    (map_one (torsorMap (morphismOf j).2))).trans (toFiber_one_tmul M q m)

variable (q) in
/-- The class of an element of the extension of scalars. -/
def classOf : q.ring ⊗[k] M.rep.carrier →ₗ[q.ring] fiber M q :=
  (Canon.EquivariantModule.relations ((moduleFunctor k H Γ).obj M) q).mkQ

/-- The evaluation at a point of the group, in the module at a point of the stack. -/
theorem evalAt_rTensor_mkFiber (g : Points k H q.ring) (z : M.rep.carrier ⊗[k] H) :
    evalAt g ((mkFiber M q 1).rTensor H z) =
      classOf M q (TensorProduct.comm k _ q.ring (g.hom.toLinearMap.lTensor M.rep.carrier z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m h =>
    refine (evalAt_tmul g (mkFiber M q 1 m) h).trans ?_
    rw [smul_mkFiber, mul_one]
    rfl

/-- The transition map of the sheaf on trivial torsors. -/
theorem fiberMap_mkFiber (r : p.ring) (m : M.rep.carrier) :
    Canon.EquivariantModule.fiberMap ((moduleFunctor k H Γ).obj M) j (mkFiber M p r m) =
      j.ringHom.hom r • classOf M q (TensorProduct.comm k _ q.ring
        ((Points.hom (R := q.ring) j.conj).toLinearMap.lTensor M.rep.carrier (M.rep.coact m))) := by
  rw [← mul_one r, ← smul_mkFiber, map_smulₛₗ, mul_one]
  refine congrArg (j.ringHom.hom r • ·) (congrArg (classOf M q) ?_)
  refine Eq.trans ?_ (action_one_tmul M (R := q.ring) j.conj m)
  exact congrArg (fun x : q.ring =>
    ((comodToRep k H).obj M.rep).action q.ring j.conj (x ⊗ₜ[k] m)) (map_one j.ringHom.hom)

/-- The transition map in terms of the coaction on the pullback. -/
theorem evalAt_coact (n : EquivariantModule.Pullback M (pointOf p)) :
    evalAt (S := q.ring) j.conj ((restrictFiber M j).rTensor H
        (EquivariantModule.Pullback.coact M (pointOf p) n)) =
      Canon.EquivariantModule.fiberMap ((moduleFunctor k H Γ).obj M) j (toFiber M p n) := by
  refine EquivariantModule.Pullback.addHom_ext
    (f := (evalAt (S := q.ring) j.conj ∘ₗ (restrictFiber M j).rTensor H ∘ₗ
        EquivariantModule.Pullback.coact M (pointOf p)).toAddMonoidHom)
    (g := (Canon.EquivariantModule.fiberMap ((moduleFunctor k H Γ).obj M) j).toAddMonoidHom.comp
      (toFiber M p)) (fun b m => ?_) n
  refine Eq.trans ?_ (fiberMap_mkFiber M j (unitHom p b) m).symm
  refine (congrArg (evalAt (S := q.ring) j.conj) (EquivariantModule.Pullback.rTensor_coact_tmul _
    (restrictFiber M j) (restrictFiber_smul M j) b m)).trans ?_
  refine (evalAt_tensorSMul (S := q.ring) j.conj _ _).trans (congrArg₂ (· • ·) ?_ ?_)
  · exact (lift_map_id _ _ _).trans
      (lift_unitSection_torsorMap (R := p.ring) (S := q.ring) j.ringHom.hom j.conj b)
  · rw [restrictFiber_inclusion]
    exact evalAt_rTensor_mkFiber M (q := q) j.conj (M.rep.coact m)

/-- The value at the unit section is natural in the point. -/
theorem sectionsToFiber_map (n : Fiber (EquivariantModule.toSheaf.obj M) (pointOf p)) :
    sectionsToFiber M q (Fiber.map (EquivariantModule.toSheaf.obj M) (morphismOf j) n) =
      Canon.EquivariantModule.fiberMap ((moduleFunctor k H Γ).obj M) j (sectionsToFiber M p n) := by
  refine Eq.trans ?_ (evalAt_coact M j (EquivariantModule.Pullback.ofFiber M _ n))
  rw [EquivariantModule.Pullback.coact_ofFiber, LinearMap.rTensor_tmul]
  refine Eq.trans ?_ (evalAt_tmul (S := q.ring) j.conj _ 1).symm
  rw [map_one, one_smul]
  rfl

/-- The value at the unit section is natural in the module. -/
theorem sectionsToFiber_app {M N : Published5.EquivariantModule k H Γ} (α : M ⟶ N)
    (n : Fiber (EquivariantModule.toSheaf.obj M) (pointOf p)) :
    sectionsToFiber N p (Fiber.app (EquivariantModule.toSheaf.map α) (pointOf p) n) =
      Canon.EquivariantModule.fiberHom ((moduleFunctor k H Γ).map α) p (sectionsToFiber M p n) :=
  EquivariantModule.Pullback.addHom_ext
    (f := (toFiber N p).comp (EquivariantModule.Pullback.mapModule α (pointOf p)).toAddMonoidHom)
    (g := (Canon.EquivariantModule.fiberHom ((moduleFunctor k H Γ).map α) p).toAddMonoidHom.comp
      (toFiber M p)) (fun _ _ => rfl) (EquivariantModule.Pullback.ofFiber M _ n)

end Naturality

end Links5.EquivariantSheaf
