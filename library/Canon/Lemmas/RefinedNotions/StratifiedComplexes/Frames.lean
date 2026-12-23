import Canon.AlgebraicGeometry.Perverse.Lisse
import Mathlib.CategoryTheory.Sites.EpiMono

/-!
# Frames of sheaves of modules on a site

A frame of a sheaf `F` over an object `V` is a linear map from a module `M` to the sections of `F`
over `V` that identifies `F` over `V` with the constant sheaf with values in `M`.

## Main definitions

* `RefinedNotions.StratifiedComplexes.Locally`: a property holds on the members of a covering.
* `RefinedNotions.StratifiedComplexes.IsFrame`

## Main results

* `RefinedNotions.StratifiedComplexes.nonempty_over_iso`: sheaves with frames with values in the same
  module are isomorphic over `V`.
* `RefinedNotions.StratifiedComplexes.isLocallyConstantFinite_iff`: a sheaf is locally constant with
  finite values exactly when it has locally frames with values in finite modules.
-/

universe v₁ u₁ u

open CategoryTheory Limits Opposite

namespace RefinedNotions.StratifiedComplexes

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}

/-- `P` holds on the members of a covering of `W`. -/
def Locally (J : GrothendieckTopology C) (W : C) (P : ∀ W', (W' ⟶ W) → Prop) : Prop :=
  ∃ S ∈ J W, ∀ ⦃W'⦄ (g : W' ⟶ W), S g → P W' g

namespace Locally

variable {W : C} {P Q : ∀ W', (W' ⟶ W) → Prop}

theorem of_forall (h : ∀ W' g, P W' g) : Locally J W P :=
  ⟨⊤, J.top_mem W, fun W' g _ => h W' g⟩

theorem mono (h : Locally J W P) (h' : ∀ W' g, P W' g → Q W' g) : Locally J W Q :=
  let ⟨S, hS, hP⟩ := h
  ⟨S, hS, fun W' g hg => h' W' g (hP g hg)⟩

theorem and (h : Locally J W P) (h' : Locally J W Q) :
    Locally J W fun W' g => P W' g ∧ Q W' g :=
  let ⟨S, hS, hP⟩ := h
  let ⟨S', hS', hQ⟩ := h'
  ⟨S ⊓ S', J.intersection_covering hS hS', fun _ g hg => ⟨hP g hg.1, hQ g hg.2⟩⟩

theorem pullback (h : Locally J W P) {V : C} (f : V ⟶ W) :
    Locally J V fun W' g => P W' (g ≫ f) :=
  let ⟨S, hS, hP⟩ := h
  ⟨S.pullback f, J.pullback_stable f hS, fun _ g hg => hP (g ≫ f) hg⟩

theorem bind (h : Locally J W P)
    (h' : ∀ W' g, P W' g → Locally J W' fun W'' k => Q W'' (k ≫ g)) : Locally J W Q := by
  obtain ⟨S, hS, hP⟩ := h
  choose S' hS' hQ using fun W' (g : W' ⟶ W) (hg : S g) => h' W' g (hP g hg)
  refine ⟨_, J.bind_covering hS fun W' g hg => hS' W' g hg, ?_⟩
  rintro W'' _ ⟨W', k, g, hg, hk, rfl⟩
  exact hQ W' g hg k hk

theorem forall_fin {n : ℕ} {P : Fin n → ∀ W', (W' ⟶ W) → Prop} (h : ∀ i, Locally J W (P i)) :
    Locally J W fun W' g => ∀ i, P i W' g := by
  induction n with
  | zero => exact of_forall fun _ _ i => i.elim0
  | succ n ih => exact ((h 0).and (ih fun i => h i.succ)).mono fun _ _ hg =>
      Fin.forall_fin_succ.2 hg

/-- An object that is covered by objects with empty coverings has an empty covering. -/
theorem bot_mem {W : C} (h : Locally J W fun W' _ => ⊥ ∈ J W') : ⊥ ∈ J W :=
  let ⟨_, hS, h⟩ := h
  J.transitive hS ⊥ fun _ g hg => J.superset_covering bot_le (h g hg)

end Locally

variable {R : Type u} [CommRing R] {F G : Sheaf J (ModuleCat.{u} R)} {V : C}

variable (F) in
/-- Restriction of sections. -/
abbrev res {V W : C} (f : V ⟶ W) : F.obj.obj (op W) →ₗ[R] F.obj.obj (op V) :=
  (F.obj.map f.op).hom

variable (F) in
theorem res_res {U V W : C} (g : U ⟶ V) (f : V ⟶ W) (s : F.obj.obj (op W)) :
    res F g (res F f s) = res F (g ≫ f) s :=
  (congrArg (fun x => x.hom s) (F.obj.map_comp f.op g.op)).symm

theorem res_app (φ : F ⟶ G) {V W : C} (f : V ⟶ W) (s : F.obj.obj (op W)) :
    (φ.hom.app (op V)).hom (res F f s) = res G f ((φ.hom.app (op W)).hom s) :=
  congrArg (fun x => x.hom s) (φ.hom.naturality f.op)

variable {M : Type u} [AddCommGroup M] [Module R M] {a : M →ₗ[R] F.obj.obj (op V)}
  {b : M →ₗ[R] G.obj.obj (op V)}

variable (F a) in
/-- A frame of `F` over `V`: over every `W` over `V` that is not covered by the empty family the
values are determined by their sections, and every section is locally a value. -/
structure IsFrame : Prop where
  inj : ∀ ⦃W⦄ (f : W ⟶ V) (m : M), res F f (a m) = 0 → m = 0 ∨ ⊥ ∈ J W
  surj : ∀ ⦃W⦄ (f : W ⟶ V) (s : F.obj.obj (op W)),
    Locally J W fun _ g => ∃ m, res F g s = res F (g ≫ f) (a m)

/-- Frames may be restricted. -/
theorem IsFrame.restrict (ha : IsFrame F a) {V' : C} (g : V' ⟶ V) :
    IsFrame F (res F g ∘ₗ a) where
  inj _ f m hm := ha.inj (f ≫ g) m ((res_res F f g _).symm.trans hm)
  surj _ f s := (ha.surj (f ≫ g) s).mono fun _ k ⟨m, hm⟩ => ⟨m, hm.trans (by
    rw [LinearMap.comp_apply, res_res, Category.assoc])⟩

/-- Frames are carried along isomorphisms over `V`. -/
theorem exists_isFrame_of_iso (e : F.over V ≅ G.over V) (hb : IsFrame G b) :
    ∃ a : M →ₗ[R] F.obj.obj (op V), IsFrame F a := by
  let i {W : C} (f : W ⟶ V) : F.obj.obj (op W) →ₗ[R] G.obj.obj (op W) :=
    (e.hom.hom.app (op (Over.mk f))).hom
  let j {W : C} (f : W ⟶ V) : G.obj.obj (op W) →ₗ[R] F.obj.obj (op W) :=
    (e.inv.hom.app (op (Over.mk f))).hom
  have hij {W : C} (f : W ⟶ V) (s : F.obj.obj (op W)) : j f (i f s) = s :=
    congrArg (fun x => (x.hom.app (op (Over.mk f))).hom s) e.hom_inv_id
  have hji {W : C} (f : W ⟶ V) (s : G.obj.obj (op W)) : i f (j f s) = s :=
    congrArg (fun x => (x.hom.app (op (Over.mk f))).hom s) e.inv_hom_id
  have hj {W W' : C} (f : W ⟶ V) (g : W' ⟶ W) (f' : W' ⟶ V) (hf : g ≫ f = f')
      (s : G.obj.obj (op W)) : j f' (res G g s) = res F g (j f s) :=
    congrArg (fun x => x.hom s)
      (e.inv.hom.naturality (Over.homMk g hf : Over.mk f' ⟶ Over.mk f).op)
  refine ⟨j (𝟙 V) ∘ₗ b, ⟨fun W f m hm => hb.inj f m ?_, fun W f s => ?_⟩⟩
  · rw [← hji f (res G f (b m)), hj (𝟙 V) f f (Category.comp_id f)]
    exact (congrArg (i f) hm).trans (map_zero _)
  · refine (hb.surj f (i f s)).mono fun W' g ⟨m, hm⟩ => ⟨m, ?_⟩
    rw [← hij f s, ← hj f g _ rfl, hm, hj (𝟙 V) (g ≫ f) _ (Category.comp_id _)]
    rfl

variable (a b) in
/-- Sections of two sheaves that have locally the same coordinates in two frames. -/
def Same {W : C} (f : W ⟶ V) (s : F.obj.obj (op W)) (t : G.obj.obj (op W)) : Prop :=
  Locally J W fun _ g => ∃ m, res F g s = res F (g ≫ f) (a m) ∧ res G g t = res G (g ≫ f) (b m)

namespace Same

variable {W : C} {f : W ⟶ V} {s s' : F.obj.obj (op W)} {t t' : G.obj.obj (op W)}

theorem add (h : Same a b f s t) (h' : Same a b f s' t') : Same a b f (s + s') (t + t') :=
  (h.and h').mono fun _ _ ⟨⟨m, h₁, h₂⟩, ⟨m', h₁', h₂'⟩⟩ =>
    ⟨m + m', by simp only [map_add, h₁, h₁'], by simp only [map_add, h₂, h₂']⟩

theorem smul (r : R) (h : Same a b f s t) : Same a b f (r • s) (r • t) :=
  h.mono fun _ _ ⟨m, h₁, h₂⟩ =>
    ⟨r • m, by simp only [map_smul, h₁], by simp only [map_smul, h₂]⟩

theorem symm (h : Same a b f s t) : Same b a f t s :=
  h.mono fun _ _ ⟨m, h₁, h₂⟩ => ⟨m, h₂, h₁⟩

theorem restrict (h : Same a b f s t) {W' : C} (g : W' ⟶ W) {f' : W' ⟶ V} (hf : g ≫ f = f') :
    Same a b f' (res F g s) (res G g t) :=
  (h.pullback g).mono fun _ k ⟨m, h₁, h₂⟩ =>
    ⟨m, by rw [res_res, h₁, Category.assoc, hf], by rw [res_res, h₂, Category.assoc, hf]⟩

end Same

section

variable [J.HasSheafCompose (forget (ModuleCat.{u} R))]

variable (F) in
theorem isSheaf_forget : Presieve.IsSheaf J (F.obj ⋙ forget (ModuleCat.{u} R)) :=
  (isSheaf_iff_isSheaf_of_type _ _).1 ((sheafCompose J (forget (ModuleCat.{u} R))).obj F).property

variable (F) in
/-- Sections that agree locally are equal. -/
theorem ext_locally {W : C} {s t : F.obj.obj (op W)}
    (h : Locally J W fun _ g => res F g s = res F g t) : s = t :=
  let ⟨S, hS, h⟩ := h
  (isSheaf_forget F).isSeparated S hS |>.ext h

variable (F) in
/-- There is only one section over an object with an empty covering. -/
theorem eq_of_bot {W : C} (h : ⊥ ∈ J W) (s t : F.obj.obj (op W)) : s = t :=
  ext_locally F ⟨⊥, h, fun _ _ hg => hg.elim⟩

theorem IsFrame.res_eq (ha : IsFrame F a) {W : C} (f : W ⟶ V) {m m' : M}
    (h : res F f (a m) = res F f (a m')) : res G f (b m) = res G f (b m') := by
  have h' : res F f (a (m - m')) = 0 := by rw [map_sub, map_sub, h, sub_self]
  obtain h' | h' := ha.inj f _ h'
  · rw [sub_eq_zero.1 h']
  · exact eq_of_bot G h' _ _

theorem Same.unique (ha : IsFrame F a) {W : C} {f : W ⟶ V} {s : F.obj.obj (op W)}
    {t t' : G.obj.obj (op W)} (h : Same a b f s t) (h' : Same a b f s t') : t = t' :=
  ext_locally G ((h.and h').mono fun _ _ ⟨⟨_, h₁, h₂⟩, ⟨_, h₁', h₂'⟩⟩ =>
    h₂.trans ((ha.res_eq _ (h₁.symm.trans h₁')).trans h₂'.symm))

theorem exists_same (ha : IsFrame F a) {W : C} (f : W ⟶ V) (s : F.obj.obj (op W)) :
    ∃ t, Same a b f s t := by
  obtain ⟨S, hS, h⟩ := ha.surj f s
  choose m hm using h
  let x : Presieve.FamilyOfElements (G.obj ⋙ forget (ModuleCat.{u} R)) S.arrows :=
    fun _ g hg => res G (g ≫ f) (b (m g hg))
  have hx : x.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ e
    have e' : g₁ ≫ f₁ ≫ f = g₂ ≫ f₂ ≫ f := by rw [reassoc_of% e]
    refine (res_res G g₁ (f₁ ≫ f) _).trans (Eq.trans ?_ (res_res G g₂ (f₂ ≫ f) _).symm)
    rw [← e']
    refine ha.res_eq _ ?_
    rw [← res_res, ← hm f₁ h₁, e', ← res_res, ← hm f₂ h₂, res_res, res_res, e]
  exact ⟨(isSheaf_forget G S hS).amalgamate x hx, S, hS, fun _ g hg => ⟨m g hg, hm g hg,
    (isSheaf_forget G S hS).valid_glue hx g hg⟩⟩

/-- Two sheaves with frames over `V` with values in the same module are isomorphic over `V`. -/
theorem nonempty_over_iso (ha : IsFrame F a) (hb : IsFrame G b) :
    Nonempty (F.over V ≅ G.over V) := by
  choose e he using fun W : Over V => fun s : F.obj.obj (op W.left) =>
    exists_same (b := b) ha W.hom s
  choose e' he' using fun W : Over V => fun s : G.obj.obj (op W.left) =>
    exists_same (b := a) hb W.hom s
  let E (W : Over V) : F.obj.obj (op W.left) ≃ₗ[R] G.obj.obj (op W.left) :=
    { toFun := e W
      invFun := e' W
      map_add' s s' := (he W _).unique ha ((he W s).add (he W s'))
      map_smul' r s := (he W _).unique ha ((he W s).smul r)
      left_inv s := (he' W _).unique hb (he W s).symm
      right_inv s := (he W _).unique ha (he' W s).symm }
  exact ⟨(fullyFaithfulSheafToPresheaf _ _).preimageIso (NatIso.ofComponents
    (fun W => (E W.unop).toModuleIso) fun {W W'} f => by
      ext s
      exact (he W'.unop _).unique ha ((he W.unop s).restrict f.unop.left (Over.w f.unop)))⟩

end

variable (F V) in
/-- `F` has a frame over `V` with values in a finite module. -/
def IsFramed : Prop :=
  ∃ (M : ModuleCat.{u} R) (_ : Module.Finite R M) (a : M →ₗ[R] F.obj.obj (op V)), IsFrame F a

variable [HasWeakSheafify J (ModuleCat.{u} R)] [J.WEqualsLocallyBijective (ModuleCat.{u} R)]

/-- The frame of a constant sheaf. -/
theorem isFrame_constantSheaf (M : ModuleCat.{u} R) (V : C) :
    IsFrame ((constantSheaf J (ModuleCat.{u} R)).obj M)
      ((toSheafify J ((Functor.const Cᵒᵖ).obj M)).app (op V)).hom where
  inj W f m hm := by
    let i := toSheafify J ((Functor.const Cᵒᵖ).obj M)
    have h : (i.app (op W)).hom m = (i.app (op W)).hom 0 :=
      ((congrArg (fun x => x.hom m) (i.naturality f.op)).trans hm).trans (map_zero _).symm
    by_cases hm0 : m = 0
    · exact .inl hm0
    · exact .inr (J.superset_covering (fun _ _ hg => hm0 hg)
        (Presheaf.equalizerSieve_mem J i (X := op W) m 0 h))
  surj W f s := by
    let i := toSheafify J ((Functor.const Cᵒᵖ).obj M)
    exact ⟨_, Presheaf.imageSieve_mem J i s, fun W' g ⟨m, hm⟩ => ⟨m, hm.symm.trans
      (congrArg (fun x => x.hom m) (i.naturality (g ≫ f).op))⟩⟩

/-- A sheaf is locally constant with finite values exactly when it has locally frames with values in
finite modules. -/
theorem isLocallyConstantFinite_iff [J.HasSheafCompose (forget (ModuleCat.{u} R))] :
    F.IsLocallyConstantFinite ↔ ∀ U, Locally J U fun V _ => IsFramed F V := by
  refine forall_congr' fun U => ⟨fun ⟨S, hS, h⟩ => ⟨S, hS, fun V f hf => ?_⟩,
    fun ⟨S, hS, h⟩ => ⟨S, hS, fun V f hf => ?_⟩⟩
  · obtain ⟨M, hM, ⟨e⟩⟩ := h f hf
    obtain ⟨a, ha⟩ := exists_isFrame_of_iso e (isFrame_constantSheaf M V)
    exact ⟨M, hM, a, ha⟩
  · obtain ⟨M, hM, a, ha⟩ := h f hf
    exact ⟨M, hM, nonempty_over_iso ha (isFrame_constantSheaf M V)⟩

end RefinedNotions.StratifiedComplexes
