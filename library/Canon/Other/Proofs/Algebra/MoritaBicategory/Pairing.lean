import Canon.Other.Proofs.Algebra.MoritaBicategory.Context

/-!
# Pairings of composed Morita contexts

The pairings of the reversed and of the composite Morita context, and a criterion for two
isomorphisms of bimodules to form an isomorphism of Morita contexts: they preserve the pairing into
the target algebra.
-/

open CategoryTheory Bicategory

universe u

namespace Canon.Alg2

variable {k : Type u} [CommRing k] {A B C : Alg2 k}

/-- The counit pairing of the reversed context is the unit pairing. -/
@[simp] lemma counitPairing_symm (e : A ≌ B) (n : space e.inv) (m : space e.hom) :
    counitPairing (AdjointEquivalence.symm e) n m = unitPairing e n m := rfl

/-- The unit pairing of the reversed context is the counit pairing. -/
@[simp] lemma unitPairing_symm (e : A ≌ B) (m : space e.hom) (n : space e.inv) :
    unitPairing (AdjointEquivalence.symm e) m n = counitPairing e m n := rfl

/-- The counit pairing of a composite context: the inner pairing acts on the outer factor. -/
lemma counitPairing_trans (e : A ≌ B) (e' : B ≌ C) (m' : space e'.hom) (m : space e.hom)
    (n : space e.inv) (n' : space e'.inv) :
    counitPairing (AdjointEquivalence.trans e e') (cmk e.hom e'.hom m' m) (cmk e'.inv e.inv n n') =
      counitPairing e' (ract e'.hom m' (counitPairing e m n)) n' := by
  have hc : (AdjointEquivalence.trans e e').counit.hom =
      (α_ e'.inv e.inv (e.hom ≫ e'.hom)).hom ≫ e'.inv ◁ (α_ e.inv e.hom e'.hom).inv ≫
        e'.inv ◁ e.counit.hom ▷ e'.hom ≫ e'.inv ◁ (λ_ e'.hom).hom ≫ e'.counit.hom := by
    simp [AdjointEquivalence.trans, bicategoricalIsoComp]
  refine (congrArg (fun φ : (e'.inv ≫ e.inv) ≫ e.hom ≫ e'.hom ⟶ 𝟙 C =>
    app φ (cmk (e'.inv ≫ e.inv) (e.hom ≫ e'.hom) (cmk e.hom e'.hom m' m)
      (cmk e'.inv e.inv n n'))) hc).trans ?_
  rw [app_comp, app_comp, app_comp, app_comp]
  rw [app_associator_hom_cmk, app_whiskerLeft_cmk, app_associator_inv_cmk, app_whiskerLeft_cmk,
    app_whiskerRight_cmk, app_whiskerLeft_cmk]
  exact congrArg (fun z => app e'.counit.hom (cmk e'.inv e'.hom z n'))
    (app_leftUnitor_hom_cmk e'.hom m' (counitPairing e m n))

/-- The unit pairing of a composite context: the inner pairing acts on the outer factor. -/
lemma unitPairing_trans (e : A ≌ B) (e' : B ≌ C) (m' : space e'.hom) (m : space e.hom)
    (n : space e.inv) (n' : space e'.inv) :
    unitPairing (AdjointEquivalence.trans e e') (cmk e'.inv e.inv n n') (cmk e.hom e'.hom m' m) =
      unitPairing e (ract e.inv n (unitPairing e' n' m')) m := by
  have hc : (AdjointEquivalence.trans e e').unit.inv =
      (α_ e.hom e'.hom (e'.inv ≫ e.inv)).hom ≫ e.hom ◁ (α_ e'.hom e'.inv e.inv).inv ≫
        e.hom ◁ e'.unit.inv ▷ e.inv ≫ e.hom ◁ (λ_ e.inv).hom ≫ e.unit.inv := by
    simp [AdjointEquivalence.trans, bicategoricalIsoComp]
  refine (congrArg (fun φ : (e.hom ≫ e'.hom) ≫ e'.inv ≫ e.inv ⟶ 𝟙 A =>
    app φ (cmk (e.hom ≫ e'.hom) (e'.inv ≫ e.inv) (cmk e'.inv e.inv n n')
      (cmk e.hom e'.hom m' m))) hc).trans ?_
  rw [app_comp, app_comp, app_comp, app_comp]
  rw [app_associator_hom_cmk, app_whiskerLeft_cmk, app_associator_inv_cmk, app_whiskerLeft_cmk,
    app_whiskerRight_cmk, app_whiskerLeft_cmk]
  exact congrArg (fun z => app e.unit.inv (cmk e.hom e.inv z m))
    (app_leftUnitor_hom_cmk e.inv n (unitPairing e' n' m'))

/-- If a pair of isomorphisms of bimodules preserves the pairing into the target algebra then it
preserves the pairing into the source algebra. -/
lemma unitPairing_comp_of_counitPairing_comp {e e' : A ≌ B} (p : e.hom ≅ e'.hom)
    (q : e.inv ≅ e'.inv)
    (h : ∀ m n, counitPairing e' (app p.hom m) (app q.hom n) = counitPairing e m n)
    (n : space e.inv) (m : space e.hom) :
    unitPairing e' (app q.hom n) (app p.hom m) = unitPairing e n m := by
  refine eq_of_lact_inv e' fun x => ?_
  obtain ⟨x, rfl⟩ : ∃ y, app q.hom y = x := ⟨app q.inv x, app_hom_app_inv q x⟩
  rw [pairing_assoc', h, ← app_lact, ← app_ract, pairing_assoc']

/-- Isomorphisms of bimodules preserving the pairing into the target algebra give an isomorphism of
Morita contexts. -/
noncomputable def equivalenceIsoOfPairing {e e' : A ≌ B} (p : e.hom ≅ e'.hom)
    (q : e.inv ≅ e'.inv)
    (h : ∀ m n, counitPairing e' (app p.hom m) (app q.hom n) = counitPairing e m n) :
    EquivalenceIso e e' where
  homIso := p
  invIso := q
  unit_comp := by
    rw [← cancel_mono e'.unit.inv, Iso.hom_inv_id, Category.assoc, Category.assoc,
      ← Iso.eq_inv_comp, Category.comp_id]
    refine hom₂_ext fun x => ?_
    induction x using cmk_induction with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul n m =>
      rw [app_comp, app_comp, app_whiskerRight_cmk, app_whiskerLeft_cmk]
      exact unitPairing_comp_of_counitPairing_comp p q h n m
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
  counit_comp := hom₂_ext fun x => by
    induction x using cmk_induction with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul m n =>
      rw [app_comp, app_comp, app_whiskerRight_cmk, app_whiskerLeft_cmk]
      exact h m n
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)

/-- An isomorphism of Morita contexts preserves the counit pairing. -/
lemma counitPairing_equivalenceIso {e e' : A ≌ B} (α : EquivalenceIso e e') (m : space e.hom)
    (n : space e.inv) :
    counitPairing e' (app α.homIso.hom m) (app α.invIso.hom n) = counitPairing e m n := by
  have h := LinearMap.congr_fun (congrArg app α.counit_comp) (cmk e.inv e.hom m n)
  rw [app_comp, app_comp, app_whiskerRight_cmk, app_whiskerLeft_cmk] at h
  exact h

/-- An isomorphism of Morita contexts preserves the unit pairing. -/
lemma unitPairing_equivalenceIso {e e' : A ≌ B} (α : EquivalenceIso e e') (n : space e.inv)
    (m : space e.hom) :
    unitPairing e' (app α.invIso.hom n) (app α.homIso.hom m) = unitPairing e n m :=
  unitPairing_comp_of_counitPairing_comp _ _ (counitPairing_equivalenceIso α) n m

/-- Two isomorphisms of Morita contexts agree if they agree on elements. -/
lemma equivalenceIso_ext {e e' : A ≌ B} {α β : EquivalenceIso e e'}
    (h : ∀ m, app α.homIso.hom m = app β.homIso.hom m)
    (h' : ∀ n, app α.invIso.hom n = app β.invIso.hom n) : α = β :=
  EquivalenceIso.ext (Iso.ext (hom₂_ext h)) (Iso.ext (hom₂_ext h'))

section TransMk

variable (e : A ≌ B) (e' : B ≌ C)

/-- The pure tensor `n ⊗ m` in the composite of two contexts. -/
noncomputable def transMk :
    space e'.hom →ₗ[k] space e.hom →ₗ[k] space (AdjointEquivalence.trans e e').hom :=
  cmk e.hom e'.hom

/-- The pure tensor `n ⊗ m` in the inverse of the composite of two contexts. -/
noncomputable def transMkInv :
    space e.inv →ₗ[k] space e'.inv →ₗ[k] space (AdjointEquivalence.trans e e').inv :=
  cmk e'.inv e.inv

/-- Linear maps out of the composite of two contexts agree if they agree on pure tensors. -/
lemma transMk_ext {X : Type u} [AddCommGroup X] [Module k X]
    {φ ψ : space (AdjointEquivalence.trans e e').hom →ₗ[k] X}
    (h : ∀ n m, φ (transMk e e' n m) = ψ (transMk e e' n m)) : φ = ψ :=
  cmk_ext e.hom e'.hom h

/-- Linear maps out of the inverse of a composite agree if they agree on pure tensors. -/
lemma transMkInv_ext {X : Type u} [AddCommGroup X] [Module k X]
    {φ ψ : space (AdjointEquivalence.trans e e').inv →ₗ[k] X}
    (h : ∀ n m, φ (transMkInv e e' n m) = ψ (transMkInv e e' n m)) : φ = ψ :=
  cmk_ext e'.inv e.inv h

/-- The right action on a pure tensor. -/
lemma ract_transMk (n : space e'.hom) (m : space e.hom) (a : A) :
    ract (AdjointEquivalence.trans e e').hom (transMk e e' n m) a =
      transMk e e' n (ract e.hom m a) :=
  ract_cmk e.hom e'.hom n m a

/-- The counit pairing of a composite on pure tensors. -/
lemma counitPairing_transMk (m' : space e'.hom) (m : space e.hom) (n : space e.inv)
    (n' : space e'.inv) :
    counitPairing (AdjointEquivalence.trans e e') (transMk e e' m' m) (transMkInv e e' n n') =
      counitPairing e' (ract e'.hom m' (counitPairing e m n)) n' :=
  counitPairing_trans e e' m' m n n'

/-- The unit pairing of a composite on pure tensors. -/
lemma unitPairing_transMk (m' : space e'.hom) (m : space e.hom) (n : space e.inv)
    (n' : space e'.inv) :
    unitPairing (AdjointEquivalence.trans e e') (transMkInv e e' n n') (transMk e e' m' m) =
      unitPairing e (ract e.inv n (unitPairing e' n' m')) m :=
  unitPairing_trans e e' m' m n n'

/-- Two pairings on the bimodules of a composite agree if they agree on pure tensors. -/
lemma transPairing_ext {X : Type u} [AddCommGroup X] [Module k X]
    {φ ψ : space (AdjointEquivalence.trans e e').hom →ₗ[k]
      space (AdjointEquivalence.trans e e').inv →ₗ[k] X}
    (h : ∀ m' m n n', φ (transMk e e' m' m) (transMkInv e e' n n') =
      ψ (transMk e e' m' m) (transMkInv e e' n n')) : φ = ψ :=
  transMk_ext e e' fun m' m => transMkInv_ext e e' fun n n' => h m' m n n'

end TransMk

/-- An isomorphism of Morita contexts is determined by its isomorphism of the bimodules. -/
lemma equivalenceIso_ext_hom {A B : Alg2 k} {e e' : A ≌ B} {α β : EquivalenceIso e e'}
    (h : ∀ m, app α.homIso.hom m = app β.homIso.hom m) : α = β := by
  refine equivalenceIso_ext h fun n => ?_
  have hm : ∀ m', counitPairing e' m' (app α.invIso.hom n) =
      counitPairing e' m' (app β.invIso.hom n) := fun m' => by
    obtain ⟨m, rfl⟩ : ∃ m, app α.homIso.hom m = m' :=
      ⟨app α.homIso.inv m', app_hom_app_inv α.homIso m'⟩
    rw [counitPairing_equivalenceIso, h, counitPairing_equivalenceIso]
  have key : ∀ a : A, lact e'.inv a (app α.invIso.hom n) = lact e'.inv a (app β.invIso.hom n) :=
    fun a => by
      induction a using unitPairing_induction e' with
      | zero => simp
      | pairing x m => rw [pairing_assoc', pairing_assoc', hm]
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  simpa using key 1

end Canon.Alg2
