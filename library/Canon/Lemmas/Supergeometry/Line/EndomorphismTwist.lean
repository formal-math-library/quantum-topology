import Canon.Lemmas.Supergeometry.FlatHom
import Canon.Lemmas.Supergeometry.Line.FlatTwist
import Canon.Lemmas.Supergeometry.Line.GluingObjects

/-!
# The twist of endomorphisms

A locally constant twist gives super vector spaces of objects, those of their identity bordisms.
The linear maps between those of the ends of a bordism form another twist.

## Main definitions

* `Supermanifold.FlatTwist.onObject`, `Supermanifold.FlatTwist.onUnion`: the maps and products of
  the super vector spaces of objects.
* `Supermanifold.FlatTwist.endomorphisms`: the twist of the linear maps.
-/

open TopologicalSpace Set Filter Topology Function SuperCommAlgebra
open scoped TensorProduct

noncomputable section

namespace Supermanifold

open LineBordism

namespace FlatTwist

variable (T : FlatTwist.{0}) {S' S : Supermanifold.{0}} {f : Hom S' S}

/-- The map of the super vector spaces of two objects that belongs to a map of these. -/
def onObject {Y' : LineObject S'} {Y : LineObject S} (φ : LineObject.Map f Y' Y)
    (h : φ.IsFibrewise) : LocalSystem.Map f (T.obj Y.refl) (T.obj Y'.refl) :=
  T.map (.ofObject φ) (Map.isFibrewise_ofObject h)

/-- The product of the super vector spaces of two objects with values in that of their disjoint
union. -/
def onUnion {Y Z W : LineObject S} {φ : LineObject.Map (.id S) Y W}
    {ψ : LineObject.Map (.id S) Z W} (h : φ.IsUnion ψ) :
    LocalSystem.Product (T.obj Y.refl) (T.obj Z.refl) (T.obj W.refl) :=
  T.union (Map.isUnion_ofObject h)

theorem map_congr {Y₀' Y₁' : LineObject S'} {Y₀ Y₁ : LineObject S} {B' : LineBordism Y₀' Y₁'}
    {B : LineBordism Y₀ Y₁} {φ ψ : LineBordism.Map f B' B} (e : φ = ψ) (h : φ.IsFibrewise)
    (h' : ψ.IsFibrewise) (t v) : (T.map φ h).app t v = (T.map ψ h').app t v := by
  subst e
  rfl

theorem onObject_congr {Y' : LineObject S'} {Y : LineObject S} {φ ψ : LineObject.Map f Y' Y}
    (e : φ = ψ) (h : φ.IsFibrewise) (h' : ψ.IsFibrewise) (t) :
    (T.onObject φ h).app t = (T.onObject ψ h').app t := by
  subst e
  rfl

theorem bijective_onObject {Y' : LineObject S'} {Y : LineObject S} {φ : LineObject.Map f Y' Y}
    (h : φ.IsFibrewise) (t : S'.space) : Bijective ((T.onObject φ h).app t) :=
  T.bijective_map _ _ t

theorem onObject_id {Y : LineObject S} (h : (LineObject.Map.id Y).IsFibrewise) (s v) :
    (T.onObject (.id Y) h).app s v = v :=
  have e : Map.ofObject (.id Y) = .id Y.refl := Map.eq_of_onSource rfl
  (T.map_congr e _ (Map.isFibrewise_id _) s v).trans (T.map_id _ s v)

theorem onObject_comp {S'' : Supermanifold.{0}} {g : Hom S'' S'} {Y'' : LineObject S''}
    {Y' : LineObject S'} {Y : LineObject S} {φ : LineObject.Map f Y' Y}
    {ψ : LineObject.Map g Y'' Y'} (hφ : φ.IsFibrewise) (hψ : ψ.IsFibrewise)
    (h : (φ.comp ψ).IsFibrewise) (t v) : (T.onObject (φ.comp ψ) h).app t v =
      (T.onObject ψ hψ).app t ((T.onObject φ hφ).app (g t) v) :=
  have e : Map.ofObject (φ.comp ψ) = (Map.ofObject φ).comp (Map.ofObject ψ) :=
    Map.eq_of_onSource rfl
  (T.map_congr e _ (Map.isFibrewise_comp (Map.isFibrewise_ofObject hφ)
    (Map.isFibrewise_ofObject hψ)) t v).trans (T.map_comp _ _ _ _ _ t v)

theorem onObject_flip {Y : LineObject S} (h : Y.flip.IsFibrewise) (s v) :
    (T.onObject Y.flip h).app s v = (T.obj Y.refl).parity s v :=
  have e : Map.ofObject Y.flip = Y.refl.flip := Map.eq_of_onSource rfl
  (T.map_congr e _ (isFibrewise_flip _) s v).trans (T.map_flip _ s v)

theorem onUnion_congr {Y Z W : LineObject S} {φ φ' : LineObject.Map (.id S) Y W}
    {ψ ψ' : LineObject.Map (.id S) Z W} (e : φ = φ') (e' : ψ = ψ') (h : φ.IsUnion ψ)
    (h' : φ'.IsUnion ψ') : T.onUnion h = T.onUnion h' := by
  subst e e'
  rfl

theorem bijective_onUnion {Y Z W : LineObject S} {φ : LineObject.Map (.id S) Y W}
    {ψ : LineObject.Map (.id S) Z W} (h : φ.IsUnion ψ) (s) :
    Bijective (TensorProduct.lift ((T.onUnion h).app s)) :=
  T.bijective_union _ s

theorem onUnion_assoc {A₁ A₂ A₃ A₁₂ A₂₃ A : LineObject S} {a₁ : LineObject.Map (.id S) A₁ A₁₂}
    {a₂ : LineObject.Map (.id S) A₂ A₁₂} {b₁ : LineObject.Map (.id S) A₁₂ A}
    {b₂ : LineObject.Map (.id S) A₃ A} {c₁ : LineObject.Map (.id S) A₂ A₂₃}
    {c₂ : LineObject.Map (.id S) A₃ A₂₃} {d₁ : LineObject.Map (.id S) A₁ A}
    {d₂ : LineObject.Map (.id S) A₂₃ A} (a : a₁.IsUnion a₂) (b : b₁.IsUnion b₂)
    (c : c₁.IsUnion c₂) (d : d₁.IsUnion d₂) (h : b₁.comp a₁ = d₁) (h' : b₁.comp a₂ = d₂.comp c₁)
    (h'' : b₂ = d₂.comp c₂) (s x y z) : (T.onUnion b).app s ((T.onUnion a).app s x y) z =
      (T.onUnion d).app s x ((T.onUnion c).app s y z) :=
  T.union_assoc (Map.isUnion_ofObject a) (Map.isUnion_ofObject b) (Map.isUnion_ofObject c)
    (Map.isUnion_ofObject d) (Map.eq_of_onSource h) (Map.eq_of_onSource h')
    (Map.eq_of_onSource h'') s x y z

theorem onObject_onUnion {Y' Z' W' : LineObject S'} {Y Z W : LineObject S}
    {φ' : LineObject.Map (.id S') Y' W'} {ψ' : LineObject.Map (.id S') Z' W'}
    {φ : LineObject.Map (.id S) Y W} {ψ : LineObject.Map (.id S) Z W} (w' : φ'.IsUnion ψ')
    (w : φ.IsUnion ψ) {a : LineObject.Map f Y' Y} {b : LineObject.Map f Z' Z}
    {c : LineObject.Map f W' W} (ha : a.IsFibrewise) (hb : b.IsFibrewise) (hc : c.IsFibrewise)
    (h : c.comp φ' = φ.comp a) (h' : c.comp ψ' = ψ.comp b) (t x y) :
    (T.onObject c hc).app t ((T.onUnion w).app (f t) x y) =
      (T.onUnion w').app t ((T.onObject a ha).app t x) ((T.onObject b hb).app t y) :=
  T.map_union (Map.isUnion_ofObject w') (Map.isUnion_ofObject w) (.ofObject a) (.ofObject b)
    (.ofObject c) _ _ _ (Map.eq_of_onSource h) (Map.eq_of_onSource h') t x y

theorem one_onUnion {Y Z W : LineObject S} {a : LineObject.Map (.id S) Y W}
    {φ : LineObject.Map (.id S) Z W} (w : a.IsUnion φ) (h : φ.IsFibrewise)
    (hY : IsEmpty Y.core.space) (s x) :
    (T.onObject φ h).app s ((T.onUnion w).app s (T.one Y s) x) = x :=
  T.one_union (Map.isUnion_ofObject w) _ hY s x

/-- The twist of the linear maps from the super vector space of the source of a bordism to that of
its target. -/
def endomorphisms (h : ∀ {S : Supermanifold.{0}} (Y : LineObject S) s, T.one Y s ≠ 0) :
    FlatTwist.{0} where
  obj {S Y₀ Y₁} _ := .hom (T.obj Y₀.refl) (T.obj Y₁.refl)
  map φ h := .conj (T.bijective_onObject h.1) (T.bijective_onObject h.2.1)
  bijective_map φ h t := LinearEquiv.bijective _
  map_id {S Y₀ Y₁ B} h s (v : (T.obj Y₀.refl).fibre s →ₗ[ℝ] (T.obj Y₁.refl).fibre s) :=
    homMap_eq _ _ fun w => (congrArg v (T.onObject_id h.1 s w)).trans (T.onObject_id h.2.1 s _).symm
  map_comp φ ψ hφ hψ h t v := homMap_eq _ _ fun w => by
    refine (congrArg _ (T.onObject_comp hφ.1 hψ.1 h.1 t w)).trans ((homMap_apply _ _ _ _).trans ?_)
    exact (congrArg _ (homMap_apply _ _ _ _)).trans (T.onObject_comp hφ.2.1 hψ.2.1 h.2.1 t _).symm
  map_flip h s v := homMap_eq _ _ fun w => by
    refine (congrArg _ (T.onObject_flip h.1 s w)).trans (Eq.trans ?_
      (T.onObject_flip h.2.1 s _).symm)
    exact congrArg _ (congrArg _ (LocalSystem.parity_parity _ s w))
  glue _ := LocalSystem.composition _ _ _
  existsUnique_glue g s W _ _ b hb := existsUnique_comp (h _ s) b hb
  glue_assoc _ _ _ _ _ _ _ _ _ _ _ := rfl
  map_glue g' g φ₁ φ₂ φ h₁ h₂ h e₁ e₂ t x y :=
    have ⟨e₀, e₁, e₂⟩ := g'.onObjects g e₁ e₂
    homMap_comp (T.onObject_congr e₀ _ _ t) (T.onObject_congr e₁.symm _ _ t)
      (T.onObject_congr e₂ _ _ t) (T.bijective_onObject h.1 t) (T.bijective_onObject h.2.1 t)
      (T.bijective_onObject h₁.1 t) (T.bijective_onObject h₁.2.1 t) (T.bijective_onObject h₂.1 t)
      (T.bijective_onObject h₂.2.1 t) x y
  one Y s := LinearMap.id
  isFlat_one Y s := by
    filter_upwards [(T.obj Y.refl).bijective_transport s] with t h
    exact (LinearMap.congr_fun (LocalSystem.homTransport_eq h h) _).trans
      (homMap_eq _ _ fun _ => rfl)
  map_one φ h t := homMap_eq _ _ (LinearMap.congr_fun (T.onObject_congr φ.onTarget_eq.symm _ _ t))
  one_glue B s x := rfl
  glue_one B s x := rfl
  union w := .homTensor (T.onUnion w.1) (T.bijective_onUnion w.1) (T.onUnion w.2.1)
  bijective_union w s := bijective_homTensor (LocalSystem.parity_parity _ s)
    (LocalSystem.parity_parity _ s) (LocalSystem.parity_parity _ s) (T.bijective_onUnion w.1 s)
    (T.bijective_onUnion w.2.1 s)
  union_comm w w' s x y p q := homTensor_comm (LocalSystem.parity_parity _ s)
    (LocalSystem.parity_parity _ s) (LocalSystem.parity_parity _ s) (LocalSystem.parity_parity _ s)
    (T.bijective_onUnion w.1 s) (T.bijective_onUnion w'.1 s) (T.union_comm _ _ s)
    (T.union_comm _ _ s)
  union_assoc a b c d h h' h'' s := homTensor_assoc (LocalSystem.parity_parity _ s)
    (LocalSystem.parity_parity _ s) (LocalSystem.parity_parity _ s) (LocalSystem.parity_parity _ s)
    (LocalSystem.parity_parity _ s) (LocalSystem.parity_parity _ s) (LocalSystem.parity_parity _ s)
    (T.bijective_onUnion a.1 s) (T.bijective_onUnion b.1 s) (T.bijective_onUnion c.1 s)
    (T.bijective_onUnion d.1 s) ((T.onUnion a.1).app_parity s) ((T.onUnion c.1).app_parity s)
    ((T.onUnion c.2.1).app_parity s)
    (T.onUnion_assoc a.1 b.1 c.1 d.1 (congrArg Map.onSource h) (congrArg Map.onSource h')
      (congrArg Map.onSource h'') s)
    (T.onUnion_assoc a.2.1 b.2.1 c.2.1 d.2.1 (congrArg Map.onTarget h) (congrArg Map.onTarget h')
      (congrArg Map.onTarget h'') s)
  map_union w' w φ ψ χ hφ hψ hχ h h' t x y := homMap_eq _ _ (homTensor_square
    (LocalSystem.parity_parity _ _) (LocalSystem.parity_parity _ _) (LocalSystem.parity_parity _ _)
    (LocalSystem.parity_parity _ t) (LocalSystem.parity_parity _ t) (T.bijective_onUnion w.1 _)
    (T.bijective_onUnion w'.1 t) ((T.onObject φ.onSource hφ.1).app_parity t)
    ((T.onObject ψ.onSource hψ.1).app_parity t) ((T.onObject ψ.onTarget hψ.2.1).app_parity t)
    (T.onObject_onUnion w'.1 w.1 hφ.1 hψ.1 hχ.1 (congrArg Map.onSource h)
      (congrArg Map.onSource h') t)
    (T.onObject_onUnion w'.2.1 w.2.1 hφ.2.1 hψ.2.1 hχ.2.1 (congrArg Map.onTarget h)
      (congrArg Map.onTarget h') t) (homMap_apply _ _ x) (homMap_apply _ _ y))
  glue_union g h k w₁ w₂ w h₁ h₂ h₃ h₄ s x₁ y₁ x₂ y₂ p q hx hy :=
    have ⟨e₀, e₁, e₂⟩ := g.onObjects k h₁ h₂
    have ⟨e₃, e₄, e₅⟩ := h.onObjects k h₃ h₄
    LocalSystem.Product.homTensor_comp (T.onUnion_congr e₀ e₃ _ _) (T.onUnion_congr e₁ e₄ _ _)
      (T.onUnion_congr e₂ e₅ _ _) (T.bijective_onUnion w₁.1) (T.bijective_onUnion w.1)
      (T.bijective_onUnion w₂.1) hx hy x₂ y₁
  existsUnique_smul_one Y hY s (v : (T.obj Y.refl).fibre s →ₗ[ℝ] (T.obj Y.refl).fibre s) := by
    obtain ⟨c, hc, hu⟩ := T.existsUnique_smul_one Y hY s (v (T.one Y s))
    refine ⟨c, LinearMap.ext fun w => ?_, fun d hd => hu d (LinearMap.congr_fun hd _)⟩
    obtain ⟨b, rfl, -⟩ := T.existsUnique_smul_one Y hY s w
    exact (smul_comm c b _).trans ((congrArg (b • ·) hc).trans (map_smul v b _).symm)
  one_union {S Y _ _ _ _ _ _ a φ} w h hY s x := homMap_eq _ _ fun v => by
    have e : (T.onUnion w.1).app s (T.one Y s) ((T.onObject φ.onSource h.1).app s v) = v :=
      (T.bijective_onObject h.1 s).1 (T.one_onUnion w.1 h.1 hY s _)
    have e₀ : (T.obj Y.refl).parity s (T.one Y s) = (-1 : ℤ) ^ 0 • T.one Y s := by
      rw [pow_zero, one_smul, T.parity_one]
    have e' := homTensor_apply (β' := (T.onUnion w.2.1).app s) (T.bijective_onUnion w.1 s) e₀
      (LocalSystem.parity_parity _ s) (LocalSystem.parity_parity _ s) .id x
      ((T.onObject φ.onSource h.1).app s v)
    rw [e] at e'
    exact ((congrArg _ e').trans (T.one_onUnion w.2.1 h.2.1 hY s _)).symm

end FlatTwist

end Supermanifold

end
