/-
The isomorphisms `b ⊙ m ≅ F(b) ⊙ m` of alpha-induction.
-/
import Canon.Lemmas.TensorCat.Picard.ActIso
import Canon.TensorCat.Picard.AlphaInduction

/-!
# The components of alpha-induction

Alpha-induction sends a module category `M` to `F` by an isomorphism of module endofunctors, whose
components are isomorphisms `b ⊙ m ≅ F(b) ⊙ m`.

* `TensorCat.InducedAut.twist`: the components, with their behaviour at `a ⊙ m` and `b ⊗ b'`.
* `TensorCat.InducedAut.ofTwist`: components that behave so come from an isomorphism.
-/

noncomputable section

namespace TensorCat.InducedAut

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction

open Functor.LaxMonoidal

universe w v u

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  [IsSemisimple C.carrier] {M : SemisimpleModuleCat k C} {F : BraidedAutGroupoid k C.carrier}

/-- The isomorphism `b ⊙ m ≅ F(b) ⊙ m`. -/
def twist (s : InducedAut M F) (b : C.carrier) (m : M.carrier) :
    b ⊙ₗ m ≅ F.of.obj.toFunctor.obj b ⊙ₗ m where
  hom := (s.iso.hom.app b).unmop.1.app m
  inv := (s.iso.inv.app b).unmop.1.app m
  hom_inv_id := congrArg (fun f => f.unmop.1.app m) (s.iso.hom_inv_id_app b)
  inv_hom_id := congrArg (fun f => f.unmop.1.app m) (s.iso.inv_hom_id_app b)

variable (s : InducedAut M F)

theorem twist_naturality_left {b b' : C.carrier} (f : b ⟶ b') (m : M.carrier) :
    f ⊵ₗ m ≫ (s.twist b' m).hom = (s.twist b m).hom ≫ F.of.obj.toFunctor.map f ⊵ₗ m :=
  congrArg (fun f => (ModuleEnd.natTrans (Quiver.Hom.unmop f)).app m) (s.iso.hom.naturality f)

theorem twist_naturality_right (b : C.carrier) {m m' : M.carrier} (f : m ⟶ m') :
    b ⊴ₗ f ≫ (s.twist b m').hom = (s.twist b m).hom ≫ F.of.obj.toFunctor.obj b ⊴ₗ f :=
  (ModuleEnd.natTrans (s.iso.hom.app b).unmop).naturality f

/-- The isomorphisms are natural. -/
theorem twist_naturality {b b' : C.carrier} {m m' : M.carrier} (f : b ⟶ b') (f' : m ⟶ m') :
    (f ⊙ₗₘ f') ≫ (s.twist b' m').hom = (s.twist b m).hom ≫ (F.of.obj.toFunctor.map f ⊙ₗₘ f') := by
  rw [MonoidalLeftAction.actionHom_def, MonoidalLeftAction.actionHom_def, Category.assoc,
    twist_naturality_right, ← Category.assoc, twist_naturality_left, Category.assoc]

/-- On `a ⊙ m` the isomorphism is that on `m`, between the two braidings of `b` with `a`. -/
theorem twist_action (b a : C.carrier) (m : M.carrier) :
    (s.twist b (a ⊙ₗ m)).hom =
      (αₗ b a m).inv ≫ (β_ b a).hom ⊵ₗ m ≫ (αₗ a b m).hom ≫ a ⊴ₗ (s.twist b m).hom ≫
        (αₗ a (F.of.obj.toFunctor.obj b) m).inv ≫ (β_ a (F.of.obj.toFunctor.obj b)).hom ⊵ₗ m ≫
          (αₗ (F.of.obj.toFunctor.obj b) a m).hom := by
  have h : ((αₗ b a m).inv ≫ (β_ b a).hom ⊵ₗ m ≫ (αₗ a b m).hom) ≫ a ⊴ₗ (s.twist b m).hom =
      (s.twist b (a ⊙ₗ m)).hom ≫ (αₗ (F.of.obj.toFunctor.obj b) a m).inv ≫
        (β_ a (F.of.obj.toFunctor.obj b)).inv ⊵ₗ m ≫ (αₗ a (F.of.obj.toFunctor.obj b) m).hom :=
    ModuleEnd.δₗ_natTrans (s.iso.hom.app b).unmop a m
  simp only [Category.assoc] at h
  rw [reassoc_of% h]
  simp

/-- At `b ⊗ b'`, which acts on the right as `b` and then `b'`, it is made from those at both. -/
theorem twist_tensor (b b' : C.carrier) (m : M.carrier) :
    (s.twist (b ⊗ b') m).hom =
      (β_ b' b).inv ⊵ₗ m ≫ (αₗ b' b m).hom ≫ b' ⊴ₗ (s.twist b m).hom ≫
        (αₗ b' (F.of.obj.toFunctor.obj b) m).inv ≫ (β_ b' (F.of.obj.toFunctor.obj b)).hom ⊵ₗ m ≫
          (αₗ (F.of.obj.toFunctor.obj b) b' m).hom ≫
            F.of.obj.toFunctor.obj b ⊴ₗ (s.twist b' m).hom ≫
              (αₗ (F.of.obj.toFunctor.obj b) (F.of.obj.toFunctor.obj b') m).inv ≫
                μ F.of.obj.toFunctor b b' ⊵ₗ m := by
  have := s.isMonoidal
  have h := congrArg (fun f => (ModuleEnd.natTrans (Quiver.Hom.unmop f)).app m)
    (NatTrans.IsMonoidal.tensor (τ := s.iso.hom) b b')
  replace h : ((αₗ b' b m).inv ≫ (β_ b' b).hom ⊵ₗ m) ≫ (s.twist (b ⊗ b') m).hom =
      ((s.twist b' (b ⊙ₗ m)).hom ≫ F.of.obj.toFunctor.obj b' ⊴ₗ (s.twist b m).hom) ≫
        ((αₗ (F.of.obj.toFunctor.obj b') (F.of.obj.toFunctor.obj b) m).inv ≫
          (β_ (F.of.obj.toFunctor.obj b) (F.of.obj.toFunctor.obj b')).inv ⊵ₗ m) ≫
            μ F.of.obj.toFunctor b b' ⊵ₗ m := h
  rw [← twist_naturality_right, twist_action] at h
  rw [← cancel_epi ((αₗ b' b m).inv ≫ (β_ b' b).hom ⊵ₗ m), h]
  simp

/-- At the unit the isomorphism is the unit of `F`. -/
theorem twist_unit (m : M.carrier) :
    (s.twist (𝟙_ C.carrier) m).hom = ε F.of.obj.toFunctor ⊵ₗ m := by
  have := s.isMonoidal
  have h := congrArg (fun f => (ModuleEnd.natTrans (Quiver.Hom.unmop f)).app m)
    (NatTrans.IsMonoidal.unit (τ := s.iso.hom))
  replace h : (λₗ m).inv ≫ (s.twist (𝟙_ C.carrier) m).hom =
      (λₗ m).inv ≫ ε F.of.obj.toFunctor ⊵ₗ m := h
  exact (cancel_epi (λₗ m).inv).1 h

variable {s} in
/-- The components determine the isomorphism. -/
theorem ext_twist {t : InducedAut M F} (h : ∀ b m, (s.twist b m).hom = (t.twist b m).hom) :
    s = t := by
  have e : s.iso = t.iso := Iso.ext (NatTrans.ext (funext fun b =>
    Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun m => h b m)))
  cases s
  cases t
  cases e
  rfl

/-- **Isomorphisms `b ⊙ m ≅ F(b) ⊙ m` that behave so** make alpha-induction send `M` to `F`. -/
def ofTwist (hC : IsFusion k C.carrier ∧ HasTrivialMugerCenter C.carrier)
    (hM : @SemisimpleModuleCat.IsInvertible k _ C (reverseBraiding C.carrier) _ M)
    (t : ∀ (b : C.carrier) (m : M.carrier), b ⊙ₗ m ≅ F.of.obj.toFunctor.obj b ⊙ₗ m)
    (hn : ∀ {b b' : C.carrier} {m m' : M.carrier} (f : b ⟶ b') (f' : m ⟶ m'),
      (f ⊙ₗₘ f') ≫ (t b' m').hom = (t b m).hom ≫ (F.of.obj.toFunctor.map f ⊙ₗₘ f'))
    (ha : ∀ (b a : C.carrier) (m : M.carrier), (t b (a ⊙ₗ m)).hom =
      (αₗ b a m).inv ≫ (β_ b a).hom ⊵ₗ m ≫ (αₗ a b m).hom ≫ a ⊴ₗ (t b m).hom ≫
        (αₗ a (F.of.obj.toFunctor.obj b) m).inv ≫ (β_ a (F.of.obj.toFunctor.obj b)).hom ⊵ₗ m ≫
          (αₗ (F.of.obj.toFunctor.obj b) a m).hom)
    (ht : ∀ (b b' : C.carrier) (m : M.carrier), (t (b ⊗ b') m).hom =
      (β_ b' b).inv ⊵ₗ m ≫ (αₗ b' b m).hom ≫ b' ⊴ₗ (t b m).hom ≫
        (αₗ b' (F.of.obj.toFunctor.obj b) m).inv ≫ (β_ b' (F.of.obj.toFunctor.obj b)).hom ⊵ₗ m ≫
          (αₗ (F.of.obj.toFunctor.obj b) b' m).hom ≫ F.of.obj.toFunctor.obj b ⊴ₗ (t b' m).hom ≫
            (αₗ (F.of.obj.toFunctor.obj b) (F.of.obj.toFunctor.obj b') m).inv ≫
              μ F.of.obj.toFunctor b b' ⊵ₗ m) :
    InducedAut M F :=
  letI : F.of.obj.toFunctor.Monoidal :=
    haveI := F.of.property.1.1
    haveI := F.of.property.1.2
    Functor.Monoidal.ofLaxMonoidal _
  let κ := SemisimpleModuleCat.ActIso.ofComponents t hn ha ht
  ⟨hC, hM, κ.1, κ.2⟩

end TensorCat.InducedAut

end
