import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.TensorYoneda
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Generator.StrongGenerator
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

/-!
# Subobjects stable under operators on maps out of tensor products

A map lies in a small family of subobjects to which given endomorphisms of the functors
`X ↦ Hom(X₁ ⊗ ⋯ ⊗ Xᵣ, N)` restrict: the images of compact tuples are added countably often,
and stability at compact tuples gives stability at all of them.

## Main definitions

* `Canon.DiscTuple.Restricts`: an endomorphism passes to a subobject.

## Main results

* `Canon.DiscTuple.restricts_of_isCompact`: it is enough to look at compact tuples;
* `Canon.DiscTuple.exists_family_restricts`: stable subobjects through a map form a small family;
* `Canon.DiscTuple.small_tensorYoneda_hom`: the transformations form a small type.
-/

open CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

namespace Canon.DiscTuple

universe w v u

attribute [local instance] ModuleActions.linearOpposite

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
  [MonoidalCategory A] {r : ℕ} {N N' : A}

/-- An endomorphism of the maps from tensor products into an object passes to a map into it. -/
def Restricts (i : N' ⟶ N)
    (φ : (tensorYoneda k A r).obj (op N) ⟶ (tensorYoneda k A r).obj (op N)) : Prop :=
  ∃ φ', φ ≫ (tensorYoneda k A r).map i.op = (tensorYoneda k A r).map i.op ≫ φ'

/-- The map into the object that an endomorphism gives for another one. -/
def applyHom (φ : (tensorYoneda k A r).obj (op N) ⟶ (tensorYoneda k A r).obj (op N))
    {X : Fin r → A} (g : (tensor A r).obj X ⟶ N) : (tensor A r).obj X ⟶ N :=
  (φ.app X).unop.hom g

theorem applyHom_map (φ : (tensorYoneda k A r).obj (op N) ⟶ (tensorYoneda k A r).obj (op N))
    {X Y : Fin r → A} (t : Y ⟶ X) (g : (tensor A r).obj X ⟶ N) :
    applyHom φ ((tensor A r).map t ≫ g) = (tensor A r).map t ≫ applyHom φ g :=
  congr(($(φ.naturality t)).unop.hom g).symm

instance epi_map_tensorYoneda (i : N' ⟶ N) [Mono i] : Epi ((tensorYoneda k A r).map i.op) :=
  NatTrans.epi_of_epi_app _

/-- An automorphism which passes to a subobject with its inverse gives an automorphism there. -/
theorem exists_iso_restrict (i : N' ⟶ N) [Mono i]
    (φ : (tensorYoneda k A r).obj (op N) ≅ (tensorYoneda k A r).obj (op N))
    (h : Restricts i φ.hom) (h' : Restricts i φ.inv) :
    ∃ φ' : (tensorYoneda k A r).obj (op N') ≅ (tensorYoneda k A r).obj (op N'),
      φ.hom ≫ (tensorYoneda k A r).map i.op = (tensorYoneda k A r).map i.op ≫ φ'.hom := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩ <;> rw [← cancel_epi ((tensorYoneda k A r).map i.op)]
  · rw [← reassoc_of% ha, ← hb, φ.hom_inv_id_assoc, Category.comp_id]
  · rw [← reassoc_of% hb, ← ha, φ.inv_hom_id_assoc, Category.comp_id]

variable [BraidedCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  [IsLocallyFinitelyPresentable.{v} A]

omit [MonoidalPreadditive A] [MonoidalLinear k A] in
/-- An endomorphism passes to a subobject if it does on tuples of finitely presentable objects. -/
theorem restricts_of_isCompact (i : N' ⟶ N) [Mono i]
    (φ : (tensorYoneda k A r).obj (op N) ⟶ (tensorYoneda k A r).obj (op N))
    (h : ∀ Y : Fin r → A, IsCompact Y → ∀ g : (tensor A r).obj Y ⟶ N',
      ∃ g', g' ≫ i = applyHom φ (g ≫ i)) : Restricts i φ := by
  let u := (tensorYoneda k A r).map (cokernel.π i).op ≫ φ ≫ (tensorYoneda k A r).map i.op
  have hu : ∀ X, u.app X = 0 := fun X => by
    refine (isMulticocontinuous_tensorYoneda _).hom_ext fun Y t hY => ?_
    have hY' : u.app Y = 0 := Quiver.Hom.unop_inj (ModuleCat.hom_ext (LinearMap.ext fun g => by
      obtain ⟨g', hg'⟩ := h Y hY g
      show applyHom φ (g ≫ i) ≫ cokernel.π i = 0
      rw [← hg', Category.assoc, cokernel.condition, comp_zero]))
    rw [u.naturality t, hY', zero_comp, comp_zero]
  have hlift : ∀ X (g : (tensor A r).obj X ⟶ N'),
      applyHom φ (g ≫ i) ≫ cokernel.π i = 0 := fun X g =>
    congr(($(hu X)).unop.hom g)
  let l : ∀ X : Fin r → A, ((tensor A r).obj X ⟶ N') → ((tensor A r).obj X ⟶ N') := fun X g =>
    Abelian.monoLift i (applyHom φ (g ≫ i)) (hlift X g)
  have hl : ∀ X g, l X g ≫ i = applyHom φ (g ≫ i) := fun X g => Abelian.monoLift_comp _ _ _
  let L : ∀ X : Fin r → A, ((tensor A r).obj X ⟶ N') →ₗ[k] ((tensor A r).obj X ⟶ N') := fun X =>
    { toFun := l X
      map_add' := fun g g' => (cancel_mono i).1 <| by
        rw [Preadditive.add_comp, hl, hl, hl, Preadditive.add_comp]
        exact map_add (φ.app X).unop.hom _ _
      map_smul' := fun c g => (cancel_mono i).1 <| by
        rw [RingHom.id_apply, Linear.smul_comp, hl, hl, Linear.smul_comp]
        exact map_smul (φ.app X).unop.hom c _ }
  refine ⟨{ app := fun X => (ModuleCat.ofHom (L X)).op, naturality := fun Y X t => ?_ }, ?_⟩
  · refine Quiver.Hom.unop_inj (ModuleCat.hom_ext (LinearMap.ext
      fun (g : (tensor A r).obj X ⟶ N') => ?_))
    show (tensor A r).map t ≫ l X g = l Y ((tensor A r).map t ≫ g)
    rw [← cancel_mono i, hl, Category.assoc, Category.assoc, hl, applyHom_map]
  · exact NatTrans.ext (funext fun X => Quiver.Hom.unop_inj (ModuleCat.hom_ext
      (LinearMap.ext fun g => (hl X g).symm)))

section Family

omit [Linear k A] [MonoidalCategory A] [BraidedCategory A] [MonoidalPreadditive A]
  [MonoidalLinear k A] [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]

omit [Abelian A] in
variable (A) in
theorem exists_compactFamily : ∃ (Q : Type v) (obj : Q → A),
    (∀ q, IsFinitelyPresentable.{v} (obj q)) ∧
      ∀ X : A, IsFinitelyPresentable.{v} X → ∃ q, Nonempty (X ≅ obj q) := by
  obtain ⟨Q, _, hQ, hP⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{v}
    (ObjectProperty.isFinitelyPresentable.{v} A)
  refine ⟨Shrink.{v} (Subtype Q), fun q => ((equivShrink _).symm q).1,
    fun q => hQ _ ((equivShrink _).symm q).2, fun X hX => ?_⟩
  obtain ⟨Y, hY, ⟨e⟩⟩ := hP X hX
  exact ⟨equivShrink _ ⟨Y, hY⟩, ⟨e ≪≫ eqToIso (by simp)⟩⟩

instance wellPowered : WellPowered.{v} A := by
  have := Cardinal.fact_isRegular_aleph0.{v}
  obtain ⟨P, _, hP⟩ :=
    HasCardinalFilteredGenerator.exists_small_generator A Cardinal.aleph0.{v}
  exact wellPowered_of_isDetecting hP.isStrongGenerator.isSeparating.isDetecting

/-- The quotients of an object form a small family. -/
theorem exists_quotientFamily (P : A) : ∃ (Q : Type v) (obj : Q → A), ∀ {N : A} (D : P ⟶ N),
    ∃ (q : Q) (p : P ⟶ obj q) (m : obj q ⟶ N), Mono m ∧ p ≫ m = D := by
  refine ⟨Shrink.{v} (Subobject P), fun q => cokernel ((equivShrink _).symm q).arrow,
    fun {N} D => ⟨equivShrink _ (Subobject.mk (kernel.ι D)), cokernel.π _, ?_⟩⟩
  have key : ∀ S : Subobject P, S = Subobject.mk (kernel.ι D) →
      ∃ m : cokernel S.arrow ⟶ N, Mono m ∧ cokernel.π S.arrow ≫ m = D := by
    rintro S rfl
    let e : cokernel (Subobject.mk (kernel.ι D)).arrow ≅ Abelian.coimage D :=
      cokernelIsoOfEq (Subobject.underlyingIso_hom_comp_eq_mk (kernel.ι D)).symm ≪≫
        cokernelEpiComp _ _
    exact ⟨e.hom ≫ Abelian.factorThruCoimage D, inferInstance, by simp [e]⟩
  exact key _ (Equiv.symm_apply_apply _ _)

end Family

variable (hunit : IsFinitelyPresentable.{v} (𝟙_ A))
  (hcompact : ∀ X Y : A, IsFinitelyPresentable.{v} X → IsFinitelyPresentable.{v} Y →
    IsFinitelyPresentable.{v} (X ⊗ Y))

omit [MonoidalPreadditive A] [MonoidalLinear k A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] [BraidedCategory A] in
/-- One step: the images at compact tuples are added. -/
theorem exists_stepFamily {I : Type v} (deg : I → ℕ) (M : A) :
    ∃ (Q : Type v) (obj : Q → A), ∀ {N : A}
      (φ : ∀ i, (tensorYoneda k A (deg i)).obj (op N) ⟶ (tensorYoneda k A (deg i)).obj (op N))
      (j : M ⟶ N),
      ∃ (q : Q) (l : M ⟶ obj q) (j' : obj q ⟶ N), Mono j' ∧ l ≫ j' = j ∧
        ∀ i Y, IsCompact Y → ∀ g : (tensor A (deg i)).obj Y ⟶ M,
          ∃ g', g' ≫ j' = applyHom (φ i) (g ≫ j) := by
  obtain ⟨C, C₀, -, hC⟩ := exists_compactFamily A
  let T := Σ (i : I) (c : Fin (deg i) → C), (tensor A (deg i)).obj (fun a => C₀ (c a)) ⟶ M
  let F : T → A := fun t => (tensor A (deg t.1)).obj fun a => C₀ (t.2.1 a)
  obtain ⟨Q, obj, hQ⟩ := exists_quotientFamily (M ⊞ ∐ F)
  refine ⟨Q, obj, fun φ j => ?_⟩
  obtain ⟨q, p, j', hj', hp⟩ :=
    hQ (biprod.desc j (Sigma.desc fun t => applyHom (φ t.1) (t.2.2 ≫ j)))
  refine ⟨q, biprod.inl ≫ p, j', hj', by simp [hp], fun i Y hY g => ?_⟩
  choose c hc using fun a => hC (Y a) (hY a)
  let e : Y ≅ fun a => C₀ (c a) := Pi.isoMk fun a => (hc a).some
  refine ⟨(tensor A _).map e.hom ≫
    Sigma.ι F ⟨i, c, (tensor A _).map e.inv ≫ g⟩ ≫ biprod.inr ≫ p, ?_⟩
  simp only [Category.assoc, hp, biprod.inr_desc, Sigma.ι_desc]
  rw [← applyHom_map, ← Category.assoc, ← Category.assoc, ← Functor.map_comp, e.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

omit [Linear k A] [MonoidalCategory A] [BraidedCategory A] [MonoidalPreadditive A]
  [MonoidalLinear k A] [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
/-- A map out of a filtered colimit which is mono on each object is mono. -/
theorem mono_of_isColimit {J : Type v} [SmallCategory J] [IsFiltered J] {D : J ⥤ A}
    {c : Cocone D} (hc : IsColimit c) (m : c.pt ⟶ N) (hm : ∀ j, Mono (c.ι.app j ≫ m)) :
    Mono m := by
  refine Preadditive.mono_of_cancel_zero _ fun {Z} h hh => ?_
  obtain ⟨J', _, _, ⟨p⟩⟩ := exists_presentation Z
  refine p.isColimit.hom_ext fun a => ?_
  have : IsFinitelyPresentable.{v} (p.diag.obj a) := p.prop_diag_obj a
  obtain ⟨j, g, hg⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc (p.ι.app a ≫ h)
  have := hm j
  have hz : g = 0 := zero_of_comp_mono (c.ι.app j ≫ m) (by
    rw [reassoc_of% hg, hh, comp_zero])
  rw [comp_zero, ← hg, hz, zero_comp]

omit [MonoidalPreadditive A] [MonoidalLinear k A] in
include hunit hcompact in
/-- Subobjects through a map to which given endomorphisms pass form a small family. -/
theorem exists_family_restricts {I : Type v} (deg : I → ℕ) (a : A) :
    ∃ (S : Type v) (obj : S → A), ∀ {N : A}
      (φ : ∀ i, (tensorYoneda k A (deg i)).obj (op N) ⟶ (tensorYoneda k A (deg i)).obj (op N))
      (f : a ⟶ N),
      ∃ (s : S) (m : obj s ⟶ N) (f' : a ⟶ obj s), Mono m ∧ f' ≫ m = f ∧
        ∀ i, Restricts m (φ i) := by
  obtain ⟨Q₀, obj₀, h₀⟩ := exists_quotientFamily a
  choose Q obj hQ using exists_stepFamily (k := k) (A := A) deg
  let S : ℕ → Σ K : Type v, K → A := fun n =>
    n.rec ⟨Q₀, obj₀⟩ fun _ K => ⟨Σ c : K.1, Q (K.2 c), fun c => obj (K.2 c.1) c.2⟩
  let T := Σ c : ∀ n, (S n).1, ∀ n, (S n).2 (c n) ⟶ (S (n + 1)).2 (c (n + 1))
  have : HasColimitsOfShape (AsSmall.{v} ℕ) A := inferInstance
  refine ⟨T, fun t => colimit
    ((AsSmall.down : AsSmall.{v} ℕ ⥤ ℕ) ⋙ Functor.ofSequence t.2), fun {N} φ f => ?_⟩
  obtain ⟨q₀, p₀, j₀, hj₀, hp₀⟩ := h₀ f
  choose next l j' hj' hl hstep using fun (n : ℕ) (x : Σ c : (S n).1, (S n).2 c ⟶ N) =>
    hQ ((S n).2 x.1) φ x.2
  let x : ∀ n, Σ c : (S n).1, (S n).2 c ⟶ N := fun n =>
    n.rec ⟨q₀, j₀⟩ fun n y => ⟨⟨y.1, next n y⟩, j' n y⟩
  let t : T := ⟨fun n => (x n).1, fun n => l n (x n)⟩
  let D := (AsSmall.down : AsSmall.{v} ℕ ⥤ ℕ) ⋙ Functor.ofSequence t.2
  let cN : Cocone (Functor.ofSequence t.2) :=
    { pt := N
      ι := NatTrans.ofSequence (fun n => (x n).2) fun n => by
        simp only [Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
        exact (hl n (x n)).trans (Category.comp_id _).symm }
  let m : colimit D ⟶ N := colimit.desc D (cN.whisker AsSmall.down)
  have hm : ∀ n, colimit.ι D (AsSmall.up.obj n) ≫ m = (x n).2 := fun n => colimit.ι_desc _ _
  have hmono : ∀ n, Mono (x n).2 := fun n => match n with
    | 0 => hj₀
    | n + 1 => hj' n (x n)
  have : Mono m := mono_of_isColimit (colimit.isColimit D) m fun j => by
    show Mono (colimit.ι D j ≫ m)
    erw [hm (AsSmall.down.obj j)]
    exact hmono _
  refine ⟨t, m, p₀ ≫ colimit.ι D (AsSmall.up.obj 0), this, ?_, fun i => ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (p₀ ≫ ·) (hm 0)).trans hp₀)
  · refine restricts_of_isCompact m _ fun Y hY g => ?_
    have : IsFinitelyPresentable.{v} ((tensor A (deg i)).obj Y) :=
      isFinitelyPresentable_tensor hunit hcompact Y hY
    obtain ⟨j, g₁, hg⟩ :=
      IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit D) g
    obtain ⟨g₂, hg₂⟩ := hstep _ (x (AsSmall.down.obj j)) i Y hY g₁
    refine ⟨g₂ ≫ colimit.ι D (AsSmall.up.obj (AsSmall.down.obj j + 1)), ?_⟩
    exact (Category.assoc _ _ _).trans ((congrArg (g₂ ≫ ·) (hm _)).trans (hg₂.trans
      (congrArg (applyHom (φ i)) ((congrArg (g₁ ≫ ·) (hm _).symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ m) hg))))))

omit [MonoidalPreadditive A] [MonoidalLinear k A] in
/-- Transformations between maps out of tensor products form a small type. -/
theorem small_tensorYoneda_hom (N N' : Aᵒᵖ) :
    Small.{v} ((tensorYoneda k A r).obj N ⟶ (tensorYoneda k A r).obj N') := by
  obtain ⟨C, C₀, hC₀, hC⟩ := exists_compactFamily A
  refine small_of_injective (β := ∀ c : Fin r → C,
    ((tensor A r).obj (fun a => C₀ (c a)) ⟶ N'.unop) →
      ((tensor A r).obj (fun a => C₀ (c a)) ⟶ N.unop))
    (f := fun α c g => (α.app _).unop.hom g) fun α β h => ?_
  refine NatTrans.ext (funext fun X => (isMulticocontinuous_tensorYoneda N).hom_ext
    fun Y t hY => ?_)
  choose c hc using fun a => hC (Y a) (hY a)
  let e : Y ≅ fun a => C₀ (c a) := Pi.isoMk fun a => (hc a).some
  rw [α.naturality, β.naturality]
  congr 1
  rw [← cancel_epi (((tensorYoneda k A r).obj N).map e.inv), α.naturality, β.naturality]
  congr 1
  exact Quiver.Hom.unop_inj (ModuleCat.hom_ext (LinearMap.ext fun g => congrFun (congrFun h c) g))

end Canon.DiscTuple

end
