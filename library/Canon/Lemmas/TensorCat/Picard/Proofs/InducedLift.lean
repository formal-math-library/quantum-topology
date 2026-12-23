/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SharedLemmasB.Proofs.GroupActions
import Canon.Lemmas.CategoryTheory.Monoidal.OfTensor
import Canon.Lemmas.Checks.TensorCat.InducedSymmetry
import Canon.TensorCat.Picard.LiftedExtension

/-!
# The lift that a braided `G`-crossed extension induces

A braided `G`-crossed extension `E` of `C` acts on `C`, so it has an associated monoidal functor
`L_E : G → Aut^br(C)`.  An extension with lift `L` is an extension `E` with a monoidal isomorphism
of `L_E` with `L`.

## Main results

* `TensorCat.braidedLift`: the monoidal functor into `Aut^br(C)` of a braided action on `C`.
* `TensorCat.LiftedExtension.changeLift`: the identification of the action with `L`, followed by an
  isomorphism of `L` with another monoidal functor.
* `TensorCat.LiftedExtension.exists_extension_eq_iff`: the lifts of an extension are the monoidal
  functors that are isomorphic to one of them.
* `TensorCat.BraidedGCrossedExtension.exists_lift_forall_existsUnique`: every extension has a lift,
  and its identifications with a monoidal functor are the isomorphisms of the lift with it.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal BraidedEquivalenceGroupoid

universe w v u t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G] {L L' : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}

/-- The isomorphism of functors at `g` of an isomorphism of monoidal functors into `Aut^br(C)`. -/
def autFunctorIso (e : L ≅ L') (g : G) : autFunctor L g ≅ autFunctor L' g where
  hom := natTrans (e.hom.hom.app ⟨g⟩)
  inv := natTrans (e.inv.hom.app ⟨g⟩)
  hom_inv_id := congrArg (fun f : L ⟶ L => natTrans (f.hom.app ⟨g⟩)) e.hom_inv_id
  inv_hom_id := congrArg (fun f : L' ⟶ L' => natTrans (f.hom.app ⟨g⟩)) e.inv_hom_id

theorem isMonoidal_autFunctorIso (e : L ≅ L') (g : G) :
    NatTrans.IsMonoidal (autFunctorIso e g).hom :=
  (e.hom.hom.app ⟨g⟩).iso.hom.hom.isMonoidal

/-- The isomorphisms carry the tensorators of one functor to those of the other. -/
theorem autTensorator_comp_autFunctorIso (e : L ≅ L') (g h : G) (b : C.carrier) :
    autTensorator L (rfl : g * h = g * h) b ≫ (autFunctorIso e (g * h)).hom.app b =
      (autFunctor L g).map ((autFunctorIso e h).hom.app b) ≫
        (autFunctorIso e g).hom.app ((autFunctor L' h).obj b) ≫
          autTensorator L' (rfl : g * h = g * h) b := by
  have h₁ := congrArg (fun f => (natTrans f).app b)
    (NatTrans.IsMonoidal.tensor (τ := e.hom.hom) (⟨g⟩ : Discrete G) ⟨h⟩)
  have h₂ := (autFunctorIso e g).hom.naturality ((autFunctorIso e h).hom.app b)
  change (_ ≫ 𝟙 _) ≫ _ = _ ≫ _ ≫ _ ≫ 𝟙 _
  rw [Category.comp_id, Category.comp_id]
  refine h₁.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (· ≫ _) h₂.symm

/-- A square of morphisms continued by two commutative squares. -/
private theorem comp_square {A : Type*} [Category* A] {B : Type*} [Category* B] (F : A ⥤ A)
    (E : B ⥤ A) {P : A} {Q₁ Q₂ R R' S : B} {X₀ X₁ X₂ : A} {l : P ⟶ E.obj Q₁} {d : Q₁ ⟶ Q₂}
    {l₁ : X₀ ⟶ X₁} {d₁ : X₁ ⟶ X₂} {l₂ : F.obj X₁ ⟶ E.obj R} {t : R ⟶ Q₁}
    {l₂' : F.obj X₂ ⟶ E.obj R'} {f : R ⟶ R'} {d₂ : R' ⟶ S} {t' : S ⟶ Q₂} {γ : F.obj X₀ ⟶ P}
    (h₁ : γ ≫ l = F.map l₁ ≫ l₂ ≫ E.map t) (h₂ : F.map d₁ ≫ l₂' = l₂ ≫ E.map f)
    (h₃ : t ≫ d = f ≫ d₂ ≫ t') :
    γ ≫ l ≫ E.map d = F.map (l₁ ≫ d₁) ≫ (l₂' ≫ E.map d₂) ≫ E.map t' := by
  simp only [Functor.map_comp, Category.assoc, reassoc_of% h₁, reassoc_of% h₂]
  rw [← E.map_comp, h₃, E.map_comp, E.map_comp]

/-- A square of morphisms divided by two commutative squares. -/
private theorem cancel_square {A : Type*} [Category* A] {B : Type*} [Category* B] (F : A ⥤ A)
    (E : B ⥤ A) [E.Faithful] {P : A} {Q₁ Q₂ R R' S : B} {X₀ X₁ X₂ : A} {l : P ⟶ E.obj Q₁}
    {l' : P ⟶ E.obj Q₂} {d : Q₁ ⟶ Q₂} {l₁ : X₀ ⟶ X₁} {l₁' : X₀ ⟶ X₂} {d₁ : X₁ ⟶ X₂}
    {l₂ : F.obj X₁ ⟶ E.obj R} {t : R ⟶ Q₁} {m : F.obj X₂ ⟶ E.obj R'} {f : R ⟶ R'}
    {d₂ : R' ⟶ S} {m' : F.obj X₂ ⟶ E.obj S} {t' : S ⟶ Q₂} {γ : F.obj X₀ ⟶ P}
    (i₁ : IsIso l₁) (i₂ : IsIso l₂) (h₁ : γ ≫ l = F.map l₁ ≫ l₂ ≫ E.map t)
    (h₁' : γ ≫ l' = F.map l₁' ≫ m' ≫ E.map t')
    (h₂ : F.map d₁ ≫ m = l₂ ≫ E.map f) (hl : l ≫ E.map d = l') (hl₁ : l₁ ≫ d₁ = l₁')
    (hm : m ≫ E.map d₂ = m') : t ≫ d = f ≫ d₂ ≫ t' := by
  subst hl hl₁ hm
  refine E.map_injective ((cancel_epi l₂).1 ((cancel_epi (F.map l₁)).1 ?_))
  simp only [Functor.map_comp, Category.assoc, reassoc_of% h₁] at h₁' ⊢
  rw [h₁', reassoc_of% h₂]

namespace LiftedExtension

/-- The identification of the action with `L`, followed by an isomorphism of `L` with `L'`. -/
def changeLift (X : LiftedExtension L) (e : L ≅ L') : LiftedExtension L' where
  extension := X.extension
  liftIso g := X.liftIso g ≪≫ Functor.isoWhiskerRight (autFunctorIso e g) X.extension.emb
  liftIso_monoidal g := by
    have := X.liftIso_monoidal g
    have := isMonoidal_autFunctorIso e g
    exact inferInstanceAs (NatTrans.IsMonoidal ((X.liftIso g).hom ≫
      Functor.whiskerRight (autFunctorIso e g).hom X.extension.emb))
  liftIso_γ g h b :=
    comp_square _ X.incl (X.liftIso_γ g h b) (congrArg (fun f => f.hom)
      ((X.liftIso g).hom.naturality ((autFunctorIso e h).hom.app b)))
        (autTensorator_comp_autFunctorIso e g h b)

/-- **All identifications of an extension with a lift arise from one**, by an isomorphism of the
lifts, each once. -/
theorem existsUnique_changeLift (X : LiftedExtension L) (X' : LiftedExtension L')
    (h : X'.extension = X.extension) : ∃! e : L ≅ L', X.changeLift e = X' := by
  obtain ⟨E, i, hi, hiγ⟩ := X
  obtain ⟨E', j, hj, hjγ⟩ := X'
  obtain rfl : E' = E := h
  have := E'.isEquivalence
  have ih (g b) : IsIso ((i g).hom.app b).hom :=
    inferInstanceAs (IsIso ((E'.total.crossed.grading.component 1).ι.map ((i g).hom.app b)))
  let σ (g : G) : autFunctor L g ≅ autFunctor L' g :=
    Functor.fullyFaithfulCancelRight E'.emb ((i g).symm ≪≫ j g)
  have hσ (g b) : (i g).hom.app b ≫ E'.emb.map ((σ g).hom.app b) = (j g).hom.app b := by
    simp [σ]
  have hσm (g) : NatTrans.IsMonoidal (σ g).hom := by
    have := hi g
    have := hj g
    have h : Functor.whiskerRight (σ g).hom E'.emb = (i g).inv ≫ (j g).hom :=
      NatTrans.ext (funext fun b => (Iso.eq_inv_comp ((i g).app b)).2 (hσ g b))
    have h' : NatTrans.IsMonoidal (Functor.whiskerRight (σ g).hom E'.emb) := by
      rw [h]
      infer_instance
    let _ : (autFunctor L g).Monoidal := equivalenceFunctorMonoidal (L.obj ⟨g⟩)
    let _ : (autFunctor L' g).Monoidal := equivalenceFunctorMonoidal (L'.obj ⟨g⟩)
    exact Checks.InducedSymmetry.isMonoidal_of_whiskerRight _ E'.emb h'
  let τ : L.toFunctor ≅ L'.toFunctor := Discrete.natIso fun g => isoMk (σ g.as) (hσm g.as)
  have hτ : NatTrans.IsMonoidal τ.hom := isMonoidal_of_tensor τ fun ⟨g⟩ ⟨h⟩ => hom_ext fun b => by
    have h₁ := (i g).hom.naturality ((σ h).hom.app b)
    have h₂ := cancel_square _ (E'.emb ⋙ (E'.total.crossed.grading.component 1).ι) (ih h b)
      (ih g _) (hiγ g h b) (hjγ g h b) (congrArg (fun f => f.hom) h₁)
      (congrArg (fun f => f.hom) (hσ (g * h) b)) (congrArg (fun f => f.hom) (hσ h b))
      (congrArg (fun f => f.hom) (hσ g ((autFunctor L' h).obj b)))
    rw [autTensorator, autTensorator, eqToHom_refl, eqToHom_refl, Category.comp_id,
      Category.comp_id] at h₂
    exact h₂.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) ((σ g).hom.naturality ((σ h).hom.app b))))
  let e : L ≅ L' := ⟨⟨τ.hom, hτ⟩, ⟨τ.inv, inferInstance⟩,
    MonoidalFunctor.Hom.ext τ.hom_inv_id, MonoidalFunctor.Hom.ext τ.inv_hom_id⟩
  refine ⟨e, ?_, fun e' he' => ?_⟩
  · have : (fun g => i g ≪≫ Functor.isoWhiskerRight (autFunctorIso e g) E'.emb) = j :=
      funext fun g => Iso.ext (NatTrans.ext (funext fun b => hσ g b))
    exact (LiftedExtension.mk.injEq ..).mpr ⟨rfl, heq_of_eq this⟩
  · have h₁ := eq_of_heq (LiftedExtension.mk.inj he').2
    refine Iso.ext (MonoidalFunctor.Hom.ext (NatTrans.ext (funext fun ⟨g⟩ => hom_ext fun b => ?_)))
    refine E'.emb.map_injective ((cancel_epi ((i g).hom.app b)).1 ?_)
    exact congr(($h₁ g).hom.app b).trans (hσ g b).symm

end LiftedExtension

section GroupAction

open SharedLemmasB.GroupActions

variable {T : GroupAction G C.carrier} (hT : T.IsBraided)
  (hl : ∀ g, ∃ _ : (T.F g).Additive, (T.F g).Linear k)

/-- The braided autoequivalence by which an element of the group acts. -/
def braidedObj (g : G) : BraidedAutGroupoid k C.carrier :=
  ⟨⟨LaxMonoidalFunctor.of (T.F g), ⟨inferInstanceAs (IsIso (ε (T.F g))), fun X Y =>
    inferInstanceAs (IsIso (μ (T.F g) X Y))⟩, hl g, T.isEquivalence g, fun X Y =>
      (Iso.eq_inv_comp (Functor.Monoidal.μIso (T.F g) X Y)).1 (hT g X Y)⟩⟩

/-- For equal elements of the group the isomorphism between the autoequivalences consists of
identities. -/
theorem braidedObj_eqToHom {g h : G} (e : g = h) (X : C.carrier) :
    (natTrans (eqToHom (congrArg (braidedObj hT hl) e))).app X =
      eqToHom (congrArg (fun m => (T.F m).obj X) e) := by
  subst e
  rfl

/-- **The monoidal functor into `Aut^br(C)` of a braided linear action on `C`.** -/
def braidedLift : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier) where
  toFunctor := Discrete.functor (braidedObj hT hl)
  monoidal :=
    have h1 : NatTrans.IsMonoidal T.unitIso.symm.hom :=
      inferInstanceAs (NatTrans.IsMonoidal T.unitIso.inv)
    (coreMonoidal (braidedObj hT hl)
    (isoMk (F := 𝟙_ _) (G := braidedObj hT hl 1) T.unitIso.symm h1)
    (fun g h => isoMk (F := braidedObj hT hl g ⊗ braidedObj hT hl h) (G := braidedObj hT hl (g * h))
      (T.γ g h) (T.γ_monoidal g h))
    (fun g h l => hom_ext fun X => (congrArg (fun t => (T.γ g h).hom.app ((T.F l).obj X) ≫
      (T.γ (g * h) l).hom.app X ≫ t) (braidedObj_eqToHom hT hl (mul_assoc g h l) X)).trans
        ((assoc_eq T.toCategoryGroupAction g h l X).trans (Category.id_comp _).symm))
    (fun g => hom_ext fun X => (left_eq T.toCategoryGroupAction g X).symm.trans
      (congrArg (fun t => T.unitIso.inv.app ((T.F g).obj X) ≫ (T.γ 1 g).hom.app X ≫ t)
        (braidedObj_eqToHom hT hl (one_mul g) X).symm))
    fun g => hom_ext fun X => (right_eq T.toCategoryGroupAction g X).symm.trans
      (congrArg (fun t => (T.F g).map (T.unitIso.inv.app X) ≫ (T.γ g 1).hom.app X ≫ t)
        (braidedObj_eqToHom hT hl (mul_one g) X).symm)).toMonoidal

end GroupAction

/-- **Every braided `G`-crossed extension has an associated lift**: the action on the component of
degree `1`, carried to `C`. -/
theorem BraidedGCrossedExtension.exists_liftedExtension
    (E : BraidedGCrossedExtension k G C.carrier) :
    ∃ (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)) (X : LiftedExtension L),
      X.extension = E := by
  obtain ⟨T, hT⟩ := Checks.InducedSymmetry.exists_intertwines E
  have hb := Checks.InducedSymmetry.isBraided_of_intertwines hT
  obtain ⟨i, hi, hiγ⟩ := hT
  have := E.isEquivalence
  have hl (g : G) : ∃ _ : (T.F g).Additive, (T.F g).Linear k := by
    obtain ⟨_, _, -⟩ := E.isTensorFunctor
    have : (E.total.crossed.translateComponent g).Additive :=
      ⟨fun {_ _ f f'} => ObjectProperty.hom_ext _ (E.total.crossed.map_add g f.hom f'.hom)⟩
    have : (E.total.crossed.translateComponent g).Linear k :=
      ⟨fun f r => ObjectProperty.hom_ext _ (E.total.crossed.map_smul g r f.hom)⟩
    have : (E.emb ⋙ E.total.crossed.trivialComponentAction.1.F g).Additive :=
      inferInstanceAs (E.emb ⋙ E.total.crossed.translateComponent g).Additive
    have : (E.emb ⋙ E.total.crossed.trivialComponentAction.1.F g).Linear k :=
      inferInstanceAs ((E.emb ⋙ E.total.crossed.translateComponent g).Linear k)
    have : (T.F g ⋙ E.emb).Additive := Functor.additive_of_iso (i g).symm
    have : (T.F g ⋙ E.emb).Linear k := Functor.linear_of_iso k (i g).symm
    refine ⟨Functor.additive_of_comp_faithful (T.F g) E.emb,
      ⟨fun f r => E.emb.map_injective ?_⟩⟩
    rw [E.emb.map_smul]
    exact (T.F g ⋙ E.emb).map_smul r f
  refine ⟨braidedLift hb hl, ⟨E, fun g => (i g).symm, fun g => ?_, fun g h b => ?_⟩, rfl⟩
  · have := hi g
    exact inferInstanceAs (NatTrans.IsMonoidal (i g).inv)
  · let A := E.total.crossed.trivialComponentAction.1
    have h₁ : (A.γ g h).hom.app (E.emb.obj b) ≫ (i (g * h)).inv.app b =
        (A.F g).map ((i h).inv.app b) ≫ (i g).inv.app ((T.F h).obj b) ≫
          E.emb.map ((T.γ g h).hom.app b) := by
      have h₂ := hiγ g h b
      rw [← cancel_epi ((A.F g).map ((i h).hom.app b)), ← cancel_epi ((i g).hom.app _),
        ← Functor.map_comp_assoc, Iso.hom_inv_id_app, ← cancel_mono ((i (g * h)).hom.app b)]
      simpa [A] using h₂
    have h₂ : autTensorator (braidedLift hb hl) (rfl : g * h = g * h) b = (T.γ g h).hom.app b :=
      Category.comp_id _
    rw [h₂]
    exact congrArg (fun f => f.hom) h₁

/-- **An extension with lift `L` is an extension with an isomorphism of its lift with `L`.** Every
braided `G`-crossed extension `E` of `C` has an associated lift `L_E`, and its identifications with
another monoidal functor `L'` are the monoidal isomorphisms of `L_E` with `L'`: each gives one
extension with lift `L'` that is `E`, and all of these arise, each once. -/
theorem BraidedGCrossedExtension.exists_lift_forall_existsUnique
    (E : BraidedGCrossedExtension k G C.carrier) :
    ∃ (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)) (X : LiftedExtension L),
      X.extension = E ∧ ∀ (L' : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier))
        (X' : LiftedExtension L'), X'.extension = E → ∃! e : L ≅ L', X.changeLift e = X' := by
  obtain ⟨L, X, rfl⟩ := E.exists_liftedExtension
  exact ⟨L, X, rfl, fun _ => X.existsUnique_changeLift⟩

/-- The lifts of an extension are the monoidal functors isomorphic to one of them. -/
theorem LiftedExtension.exists_extension_eq_iff (X : LiftedExtension L) :
    (∃ X' : LiftedExtension L', X'.extension = X.extension) ↔ Nonempty (L ≅ L') :=
  ⟨fun ⟨X', h⟩ => ⟨(X.existsUnique_changeLift X' h).choose⟩, fun ⟨e⟩ => ⟨X.changeLift e, rfl⟩⟩

end TensorCat
