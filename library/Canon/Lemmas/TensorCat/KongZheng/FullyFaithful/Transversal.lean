/-
Transversals of the components of a semisimple module category.
-/
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.ActionAdjunction
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Transfer
import Canon.Lemmas.TensorCat.VecGModule.Transitive

/-!
# Transversals

Two objects of a module category are *linked* when some translate of the first maps nonzero to
the second. An idempotent endomorphism of the identity functor is a *transversal* when, in terms
of the idempotents commuting with the action, its simple objects meet every component exactly
once.

* `TensorCat.KongZheng.IsLinked`, with `refl`, `symm` and `trans` on simple objects;
* `TensorCat.KongZheng.exists_isActionEnd_indicator`: a class of simple objects closed under
  linkage is cut out by an idempotent commuting with the action;
* `TensorCat.KongZheng.IsTransversal`: the definition, `exists_linked` and `eq_of_linked` its
  meaning on simple objects, and `exists_isTransversal`.
-/

universe w v₁ u₁ v₃ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

noncomputable section

namespace TensorCat.KongZheng

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {M : Type u₃} [Category.{v₃} M] [Preadditive M] [MonoidalLeftAction A M]

omit [Preadditive M] [MonoidalLeftAction A M] in
/-- The component of an endomorphism of the identity functor, as an endomorphism. -/
def endApp (e : 𝟭 M ⟶ 𝟭 M) (p : M) : p ⟶ p :=
  e.app p

omit [Preadditive M] [MonoidalLeftAction A M] in
/-- The components are natural. -/
@[reassoc]
theorem endApp_naturality (e : 𝟭 M ⟶ 𝟭 M) {p q : M} (f : p ⟶ q) :
    f ≫ endApp e q = endApp e p ≫ f :=
  e.naturality f

omit [Preadditive M] [MonoidalLeftAction A M] in
/-- The components of a composite. -/
theorem endApp_comp (e e' : 𝟭 M ⟶ 𝟭 M) (p : M) :
    endApp (e ≫ e') p = endApp e p ≫ endApp e' p := rfl

omit [Preadditive M] in
/-- An endomorphism commuting with the action, on components. -/
theorem IsActionEnd.endApp_action {e : 𝟭 M ⟶ 𝟭 M} (he : IsActionEnd A e) (c : A) (p : M) :
    c ⊴ₗ endApp e p = endApp e (c ⊙ₗ p) :=
  he c p

variable (A) in
/-- Some translate of `p` has a nonzero morphism to `q`. -/
def IsLinked (p q : M) : Prop :=
  ∃ (c : A) (f : c ⊙ₗ p ⟶ q), f ≠ 0

variable (A) in
/-- An idempotent of the identity functor that meets every idempotent commuting with the action
and whose sub-idempotents all come from those. -/
structure IsTransversal (δ : 𝟭 M ⟶ 𝟭 M) : Prop where
  idem : δ ≫ δ = δ
  meets (e : 𝟭 M ⟶ 𝟭 M) : IsActionEnd A e → e ≫ e = e → δ ≫ e = 0 → e = 0
  separates (ε : 𝟭 M ⟶ 𝟭 M) : ε ≫ ε = ε → δ ≫ ε = ε →
    ∃ e : 𝟭 M ⟶ 𝟭 M, IsActionEnd A e ∧ e ≫ e = e ∧ δ ≫ e = ε

omit [MonoidalLeftAction A M] in
/-- An idempotent endomorphism of the identity is `0` or `1` at a simple object. -/
theorem app_eq_zero_or_eq_id [HasKernels M] {e : 𝟭 M ⟶ 𝟭 M} (he : e ≫ e = e) (p : M)
    [Simple p] : endApp e p = 0 ∨ endApp e p = 𝟙 p := by
  refine or_iff_not_imp_left.2 fun h => ?_
  have : IsIso (endApp e p) := isIso_of_hom_simple h
  exact (cancel_epi (endApp e p)).1
    ((congrArg (fun t => endApp t p) he).trans (Category.comp_id _).symm)

section Linked

variable (k : Type w) [Field k] [Preadditive A] [Linear k A] [Linear k M] [ActionLinear k A M]
  [IsLocallyFinite k M] [IsSemisimple M]

omit [Preadditive A] [Linear k M] [ActionLinear k A M] [IsLocallyFinite k M] [IsSemisimple M] in
/-- A simple object is linked with itself. -/
theorem IsLinked.refl (p : M) [Simple p] : IsLinked A p p :=
  ⟨𝟙_ A, (λₗ p).hom, fun h => id_nonzero p (by rw [← (λₗ[A] p).inv_hom_id, h, comp_zero])⟩

include k in
omit [Preadditive A] [Linear k A] [ActionLinear k A M] in
/-- A nonzero morphism to a simple object has a section. -/
theorem exists_section_of_hom_ne_zero {x q : M} [Simple q] (f : x ⟶ q) (hf : f ≠ 0) :
    ∃ s : q ⟶ x, s ≫ f = 𝟙 q := by
  have := IsLocallyFinite.hasKernels k M
  obtain ⟨g, hg⟩ := exists_comp_comp_eq_of_isSemisimple k f
  have h0 : g ≫ f ≠ 0 := fun h => hf (by rw [← hg, h, comp_zero])
  have : IsIso (g ≫ f) := isIso_of_hom_simple h0
  refine ⟨g, (cancel_epi (g ≫ f)).1 ?_⟩
  rw [Category.comp_id, Category.assoc, hg]

include k in
omit [Preadditive A] [Linear k A] [ActionLinear k A M] in
/-- Linkage of simple objects is transitive. -/
theorem IsLinked.trans {p q r : M} [Simple q] (h : IsLinked A p q) (h' : IsLinked A q r) :
    IsLinked A p r := by
  obtain ⟨c, f, hf⟩ := h
  obtain ⟨d, g, hg⟩ := h'
  obtain ⟨s, hs⟩ := exists_section_of_hom_ne_zero k f hf
  refine ⟨d ⊗ c, (αₗ d c p).hom ≫ d ⊴ₗ f ≫ g, fun h0 => hg ?_⟩
  have h1 : d ⊴ₗ f ≫ g = 0 := (cancel_epi (αₗ d c p).hom).1 (h0.trans comp_zero.symm)
  rw [← Category.id_comp g, ← actionHomRight_id, ← hs, actionHomRight_comp, Category.assoc, h1,
    comp_zero]

include k in
/-- Linkage of simple objects is symmetric. -/
theorem IsLinked.symm [RigidCategory A] {p q : M} [Simple p] (h : IsLinked A p q) :
    IsLinked A q p := by
  have := IsLocallyFinite.hasKernels k M
  obtain ⟨c, f, hf⟩ := h
  let adj := actionLeftAdjunction M (ᘁc) c
  let φ := adj.homEquiv p q f
  have hφ : φ ≠ 0 := fun h0 => hf <| by
    rw [show f = (adj.homEquiv p q).symm φ from ((adj.homEquiv p q).symm_apply_apply f).symm,
      Adjunction.homEquiv_counit, h0]
    exact (congrArg (· ≫ _) (ActionLinear.actionHomRight_zero k c p _)).trans zero_comp
  obtain ⟨g, hg⟩ := exists_comp_comp_eq_of_isSemisimple k φ
  exact ⟨ᘁc, g, fun h0 => hφ (hg.symm.trans
    ((congrArg (fun t => φ ≫ t ≫ φ) h0).trans ((congrArg (φ ≫ ·) zero_comp).trans comp_zero)))⟩

variable [IsAlgClosed k]

include k in
omit [IsAlgClosed k] in
/-- An endomorphism of the identity commuting with the action that vanishes at `p` vanishes at
the simple objects linked with `p`. -/
theorem IsActionEnd.app_eq_zero_of_isLinked {e : 𝟭 M ⟶ 𝟭 M} (he : IsActionEnd A e) {p q : M}
    [Simple q] (h : IsLinked A p q) (hp : endApp e p = 0) : endApp e q = 0 := by
  obtain ⟨c, f, hf⟩ := h
  obtain ⟨s, hs⟩ := exists_section_of_hom_ne_zero k f hf
  have hn := endApp_naturality e f
  rw [← Category.id_comp (endApp e q), ← hs, Category.assoc]
  refine Eq.trans (congrArg (s ≫ ·) hn) ?_
  rw [← he.endApp_action c p, hp, ActionLinear.actionHomRight_zero k, zero_comp, comp_zero]

include k in
/-- A class of simple objects closed under linkage is cut out by an idempotent commuting with
the action. -/
theorem exists_isActionEnd_indicator (P : SimpleClass M → Prop)
    (hP : ∀ a b : SimpleClass M, IsLinked A a.out b.out → (P a ↔ P b)) :
    ∃ e : 𝟭 M ⟶ 𝟭 M, IsActionEnd A e ∧ e ≫ e = e ∧
      (∀ a, P a → endApp e a.out = 𝟙 _) ∧ ∀ a, ¬ P a → endApp e a.out = 0 := by
  classical
  have hadd : ∀ c : A, (actionLeft M c).Additive := fun c =>
    ⟨fun {_ _} {f g} => ActionLinear.actionHomRight_add (k := k) c f g⟩
  obtain ⟨e, he'⟩ := VecGModule.exists_natTrans_of_simpleClass k (𝟭 M) (𝟭 M)
    (fun a => if P a then 𝟙 a.out else 0)
  have he : ∀ a : SimpleClass M, endApp e a.out = if P a then 𝟙 a.out else 0 := he'
  refine ⟨e, fun c p => ?_, VecGModule.natTrans_ext_of_simpleClass k fun a => ?_,
    fun a ha => (he a).trans (if_pos ha), fun a ha => (he a).trans (if_neg ha)⟩
  · have := hadd c
    let l : actionLeft M c ⟶ actionLeft M c := Functor.whiskerRight e (actionLeft M c)
    let r : actionLeft M c ⟶ actionLeft M c := Functor.whiskerLeft (actionLeft M c) e
    suffices hlr : l = r from congrArg (fun t => t.app p) hlr
    refine VecGModule.natTrans_ext_of_simpleClass k fun a => ?_
    obtain ⟨D⟩ := nonempty_decomposition_out k (c ⊙ₗ a.out)
    have hD : ∀ j, P (D.idx j) ↔ P a := fun j => (hP a _ ⟨c, D.π j, fun h0 =>
      SimpleClass.id_out_ne_zero (D.idx j) (by rw [← D.ι_π j, h0, comp_zero])⟩).symm
    change c ⊴ₗ endApp e a.out = endApp e (c ⊙ₗ a.out)
    have hsum : endApp e (c ⊙ₗ a.out) = ∑ j, D.π j ≫ endApp e (D.idx j).out ≫ D.ι j := by
      conv_lhs => rw [← Category.id_comp (endApp e (c ⊙ₗ a.out)), ← D.total, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Category.assoc]
      exact congrArg (D.π j ≫ ·) (endApp_naturality e (D.ι j))
    rw [hsum, he]
    by_cases ha : P a
    · rw [if_pos ha, actionHomRight_id, ← D.total]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [he, if_pos ((hD j).2 ha), Category.id_comp]
    · rw [if_neg ha, ActionLinear.actionHomRight_zero k]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      rw [he, if_neg (fun h => ha ((hD j).1 h)), zero_comp, comp_zero]
  · change endApp e a.out ≫ endApp e a.out = endApp e a.out
    rw [he]
    by_cases ha : P a <;> simp [ha]

variable [RigidCategory A]

include k in
/-- A transversal meets every component. -/
theorem IsTransversal.exists_linked {δ : 𝟭 M ⟶ 𝟭 M} (hδ : IsTransversal A δ)
    (q : SimpleClass M) : ∃ a : SimpleClass M, endApp δ a.out = 𝟙 _ ∧ IsLinked A a.out q.out := by
  classical
  have := IsLocallyFinite.hasKernels k M
  obtain ⟨e, he, hee, h1, h0⟩ := exists_isActionEnd_indicator k (A := A)
    (fun a => IsLinked A q.out a.out)
    (fun a b hab => ⟨fun h => h.trans k hab, fun h => h.trans k (hab.symm k)⟩)
  by_contra hne
  have hz : δ ≫ e = 0 := VecGModule.natTrans_ext_of_simpleClass k fun a => by
    change endApp δ a.out ≫ endApp e a.out = 0
    rcases app_eq_zero_or_eq_id hδ.idem a.out with hd | hd
    · rw [hd, zero_comp]
    · rw [h0 a fun h => hne ⟨a, hd, h.symm k⟩, comp_zero]
  refine SimpleClass.id_out_ne_zero q ((h1 q (IsLinked.refl q.out)).symm.trans ?_)
  rw [hδ.meets e he hee hz]
  rfl

include k in
omit [RigidCategory A] in
/-- A transversal meets every component once. -/
theorem IsTransversal.eq_of_linked {δ : 𝟭 M ⟶ 𝟭 M} (hδ : IsTransversal A δ)
    {a b : SimpleClass M} (ha : endApp δ a.out = 𝟙 _) (hb : endApp δ b.out = 𝟙 _)
    (h : IsLinked A a.out b.out) : a = b := by
  classical
  by_contra hab
  obtain ⟨ε, hε'⟩ := VecGModule.exists_natTrans_of_simpleClass k (𝟭 M) (𝟭 M)
    (fun x => if x = b then 𝟙 x.out else 0)
  have hε : ∀ x : SimpleClass M, endApp ε x.out = if x = b then 𝟙 x.out else 0 := hε'
  obtain ⟨e, he, -, hδe⟩ := hδ.separates ε
    (VecGModule.natTrans_ext_of_simpleClass k fun x => by
      change endApp ε x.out ≫ endApp ε x.out = endApp ε x.out
      rw [hε]
      by_cases hx : x = b <;> simp [hx])
    (VecGModule.natTrans_ext_of_simpleClass k fun x => by
      change endApp δ x.out ≫ endApp ε x.out = endApp ε x.out
      by_cases hx : x = b
      · subst hx
        rw [hb, Category.id_comp]
      · rw [hε, if_neg hx, comp_zero])
  have hea : endApp e a.out = 0 := by
    have := congrArg (fun t => endApp t a.out) hδe
    rwa [endApp_comp, ha, Category.id_comp, hε, if_neg hab] at this
  have heb : endApp e b.out = 𝟙 _ := by
    have := congrArg (fun t => endApp t b.out) hδe
    rwa [endApp_comp, hb, Category.id_comp, hε, if_pos rfl] at this
  exact SimpleClass.id_out_ne_zero b (heb.symm.trans (he.app_eq_zero_of_isLinked k h hea))

variable (A) in
include k in
/-- A semisimple module category has a transversal. -/
theorem exists_isTransversal : ∃ δ : 𝟭 M ⟶ 𝟭 M, IsTransversal A δ := by
  classical
  have := IsLocallyFinite.hasKernels k M
  let s : Setoid (SimpleClass M) :=
    { r := fun a b => IsLinked A a.out b.out
      iseqv := ⟨fun a => IsLinked.refl a.out, fun h => h.symm k, fun h h' => h.trans k h'⟩ }
  let rep : SimpleClass M → SimpleClass M := fun a => (Quotient.mk s a).out
  have hrep : ∀ a, IsLinked A (rep a).out a.out := fun a => Quotient.mk_out (s := s) a
  have hrr : ∀ a, rep (rep a) = rep a := fun a =>
    congrArg Quotient.out (Quotient.out_eq (Quotient.mk s a))
  obtain ⟨δ, hδ'⟩ := VecGModule.exists_natTrans_of_simpleClass k (𝟭 M) (𝟭 M)
    (fun a => if rep a = a then 𝟙 a.out else 0)
  have hδ : ∀ a : SimpleClass M, endApp δ a.out = if rep a = a then 𝟙 a.out else 0 := hδ'
  refine ⟨δ, VecGModule.natTrans_ext_of_simpleClass k fun a => ?_, fun e he hee hz => ?_,
    fun ε hεε hδε => ?_⟩
  · change endApp δ a.out ≫ endApp δ a.out = endApp δ a.out
    rw [hδ]
    by_cases ha : rep a = a <;> simp [ha]
  · refine VecGModule.natTrans_ext_of_simpleClass k fun a => ?_
    have := congrArg (fun t => endApp t (rep a).out) hz
    rw [endApp_comp, hδ, if_pos (hrr a), Category.id_comp] at this
    exact he.app_eq_zero_of_isLinked k (hrep a) this
  · obtain ⟨e, he, hee, h1, h0⟩ := exists_isActionEnd_indicator k (A := A)
      (fun a => endApp ε (rep a).out ≠ 0)
      (fun a b hab => by rw [show rep a = rep b from congrArg Quotient.out (Quotient.sound hab)])
    refine ⟨e, he, hee, VecGModule.natTrans_ext_of_simpleClass k fun a => ?_⟩
    change endApp δ a.out ≫ endApp e a.out = endApp ε a.out
    rw [← congrArg (fun t => endApp t a.out) hδε]
    change _ = endApp δ a.out ≫ endApp ε a.out
    rw [hδ]
    by_cases ha : rep a = a
    · rw [if_pos ha, Category.id_comp, Category.id_comp]
      rcases app_eq_zero_or_eq_id hεε a.out with h | h
      · rw [h, h0 a fun hn => hn (by rw [ha, h])]
      · rw [h, h1 a (by rw [ha, h]; exact SimpleClass.id_out_ne_zero a)]
    · rw [if_neg ha, zero_comp, zero_comp]

end Linked

end TensorCat.KongZheng
