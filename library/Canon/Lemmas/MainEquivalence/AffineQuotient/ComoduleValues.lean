import Canon.Comodule.Basic
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.TwistedBaseChange
import Canon.Lemmas.DerivedGeometry.SmoothDescent.NerveModules

/-!
# Modules of a representation at the trivial torsors

A representation `V` of an affine group has the modules `S ⊗ V` at the trivial torsors over algebras
`S`, on which maps of torsors act by their elements of the group.

## Main definition

* `MainEquivalence.HasComoduleValues`: diagrams of modules of this form.

## Main results

* `MainEquivalence.HasComoduleValues.of_iso` and `MainEquivalence.HasComoduleValues.nonempty_iso`:
  these diagrams form one isomorphism class.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors
open scoped TensorProduct

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The modules `W` at the trivial torsors are those of a representation `V`: the extensions of
scalars of `V`, on which maps of torsors act by their elements. -/
def HasComoduleValues (V : Comod.{u, u, u} k H) (W : TrivialTorsors k H ⥤ RingModule k) : Prop :=
  ∃ (ρ : ∀ a : TrivialTorsors k H, a.base ≅ (W.obj a).ring)
    (v : ∀ a : TrivialTorsors k H, (a.base ⊗[k] V.carrier) ≃+ (W.obj a).module),
    (∀ {a b : TrivialTorsors k H} (f : a ⟶ b), f.base ≫ (ρ b).hom = (ρ a).hom ≫ (W.map f).ring) ∧
    (∀ a (r : a.base) t, v a (r • t) = (ρ a).hom.hom r • v a t) ∧
    ∀ {a b : TrivialTorsors k H} (f : a ⟶ b) (x : V.carrier), (W.map f).map (v a (1 ⊗ₜ x)) =
      v b (TensorProduct.comm k _ _ ((pointHom f).toLinearMap.lTensor V.carrier (V.coact x)))

/-- Modules identified with the same module are isomorphic. -/
theorem exists_iso_of_moduleEquiv {M M' : RingModule k} {R : CommAlgCat.{u} k} {T : Type u}
    [AddCommGroup T] [Module R T] (ρ : R ≅ M.ring) (ρ' : R ≅ M'.ring) (v : T ≃+ M.module)
    (v' : T ≃+ M'.module) (hv : ∀ (r : R) t, v (r • t) = ρ.hom.hom r • v t)
    (hv' : ∀ (r : R) t, v' (r • t) = ρ'.hom.hom r • v' t) :
    ∃ w : M ≅ M', w.hom.ring = ρ.inv ≫ ρ'.hom ∧ ∀ t, w.hom.map (v t) = v' t := by
  have h : ∀ (r : M.ring) m, v' (v.symm (r • m)) = ρ'.hom.hom (ρ.inv.hom r) • v' (v.symm m) :=
    fun r m => by
      rw [← hv', ← v.apply_symm_apply m]
      refine congrArg v' (v.injective ?_)
      rw [v.apply_symm_apply, hv, v.symm_apply_apply]
      exact congrArg (· • v (v.symm m)) (ConcreteCategory.congr_hom ρ.inv_hom_id r).symm
  have h' : ∀ (r : M'.ring) m, v (v'.symm (r • m)) = ρ.hom.hom (ρ'.inv.hom r) • v (v'.symm m) :=
    fun r m => by
      rw [← hv, ← v'.apply_symm_apply m]
      refine congrArg v (v'.injective ?_)
      rw [v'.apply_symm_apply, hv', v'.symm_apply_apply]
      exact congrArg (· • v' (v'.symm m)) (ConcreteCategory.congr_hom ρ'.inv_hom_id r).symm
  refine ⟨⟨⟨ρ.inv ≫ ρ'.hom, (v.symm.trans v').toAddMonoidHom, h⟩,
    ⟨ρ'.inv ≫ ρ.hom, (v'.symm.trans v).toAddMonoidHom, h'⟩,
    RingModule.Hom.ext (ρ.symm ≪≫ ρ').hom_inv_id
      (AddMonoidHom.ext (v.symm.trans v').symm_apply_apply),
    RingModule.Hom.ext (ρ.symm ≪≫ ρ').inv_hom_id
      (AddMonoidHom.ext (v.symm.trans v').apply_symm_apply)⟩, rfl, fun t => ?_⟩
  exact congrArg v' (v.symm_apply_apply t)

namespace HasComoduleValues

variable {V : Comod.{u, u, u} k H} {W W' : TrivialTorsors k H ⥤ RingModule k}

/-- Isomorphic diagrams are of this form for the same representations. -/
theorem of_iso (h : HasComoduleValues V W) (β : W ≅ W') : HasComoduleValues V W' := by
  obtain ⟨ρ, v, hρ, hs, hv⟩ := h
  let e : ∀ a, (W.obj a).module ≃+ (W'.obj a).module := fun a =>
    { toFun := (β.hom.app a).map
      invFun := (β.inv.app a).map
      left_inv := fun m => congrArg (fun φ => RingModule.Hom.map φ m) (β.hom_inv_id_app a)
      right_inv := fun m => congrArg (fun φ => RingModule.Hom.map φ m) (β.inv_hom_id_app a)
      map_add' := map_add _ }
  refine ⟨fun a => ρ a ≪≫ RingModule.ringFunctor.mapIso (β.app a), fun a => (v a).trans (e a),
    fun {a b} f => ?_, fun a r t => ?_, fun {a b} f x => ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hρ f)).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg ((ρ a).hom ≫ ·) (congrArg RingModule.Hom.ring (β.hom.naturality f))
  · exact (congrArg (β.hom.app a).map (hs a r t)).trans ((β.hom.app a).map_smul _ _)
  · refine (congrArg (fun φ => RingModule.Hom.map φ (v a (1 ⊗ₜ x))) (β.hom.naturality f)).symm.trans
      ?_
    exact congrArg (β.hom.app b).map (hv f x)

/-- Diagrams of this form for one representation are isomorphic. -/
theorem nonempty_iso (h : HasComoduleValues V W) (h' : HasComoduleValues V W') :
    Nonempty (W ≅ W') := by
  have key : ∀ {W : TrivialTorsors k H ⥤ RingModule k}
      {ρ : ∀ a : TrivialTorsors k H, a.base ≅ (W.obj a).ring}
      {v : ∀ a : TrivialTorsors k H, (a.base ⊗[k] V.carrier) ≃+ (W.obj a).module},
      (∀ {a b : TrivialTorsors k H} (f : a ⟶ b),
        f.base ≫ (ρ b).hom = (ρ a).hom ≫ (W.map f).ring) →
      (∀ a (r : a.base) t, v a (r • t) = (ρ a).hom.hom r • v a t) →
      (∀ {a b : TrivialTorsors k H} (f : a ⟶ b) (x : V.carrier), (W.map f).map (v a (1 ⊗ₜ x)) =
        v b (TensorProduct.comm k _ _ ((pointHom f).toLinearMap.lTensor V.carrier (V.coact x)))) →
      ∀ {a b : TrivialTorsors k H} (f : a ⟶ b) (r : a.base) (x : V.carrier),
        (W.map f).map (v a (r ⊗ₜ x)) = v b (f.base.hom r • TensorProduct.comm k _ _
          ((pointHom f).toLinearMap.lTensor V.carrier (V.coact x))) := by
    intro W ρ v hρ hs hv a b f r x
    have hr : r ⊗ₜ[k] x = r • ((1 : a.base) ⊗ₜ[k] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hr, hs, (W.map f).map_smul, hv f x, hs]
    exact congrArg (· • v b _) (ConcreteCategory.congr_hom (hρ f) r).symm
  obtain ⟨ρ, v, hρ, hs, hv⟩ := h
  obtain ⟨ρ', v', hρ', hs', hv'⟩ := h'
  choose w hw hw' using fun a => exists_iso_of_moduleEquiv (ρ a) (ρ' a) (v a) (v' a) (hs a) (hs' a)
  refine ⟨NatIso.ofComponents w fun {a b} f => RingModule.Hom.ext ?_ (AddMonoidHom.ext fun m => ?_)⟩
  · change (W.map f).ring ≫ (w b).hom.ring = (w a).hom.ring ≫ (W'.map f).ring
    rw [hw, hw, Category.assoc, ← hρ' f, Iso.eq_inv_comp, ← Category.assoc, ← hρ f,
      Category.assoc, Iso.hom_inv_id_assoc]
  · obtain ⟨t, rfl⟩ := (v a).surjective m
    change (w b).hom.map ((W.map f).map (v a t)) = (W'.map f).map ((w a).hom.map (v a t))
    rw [hw']
    induction t with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r x => rw [key hρ hs hv, key hρ' hs' hv', hw']

end HasComoduleValues

end MainEquivalence

end
