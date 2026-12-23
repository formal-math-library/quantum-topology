import Canon.Lemmas.Supergeometry.InternalTwist.Functor
import Canon.Lemmas.Supergeometry.Line.TwistAlgebra
import Canon.Lemmas.Supergeometry.Line.TwistDuality
import Canon.Lemmas.Supergeometry.Line.Untwisted

/-!
# The internal functor of a twist

A twist assigns to an object the algebra that belongs to its identity bordism, and to a bordism a
bimodule over the algebras of its ends.

## Main definitions

* `Supermanifold.LineTwist.toFunctor T`: the twist `T` as a functor of internal categories.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf LineBordism.Over

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type u}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]
  {S' S : Supermanifold.{u}} {f : Hom S' S}

namespace LineTwist

variable (T : LineTwist I X) {A₀' A₁' A' : LineObject.Over I X S'}
  {A₀ A₁ A₂ A C D : LineObject.Over I X S}

/-- The identity bordism of an object is glued from two copies of itself by identities. -/
theorem second_reflRight (A : LineObject.Over I X S) :
    (Gluing.reflRight (refl A)).second = .id _ :=
  LineBordism.outgoing_refl_comp A.1

/-- Gluing commutes with the action of the algebra of the outgoing end. -/
theorem glue_left {B₁ : LineBordism.Over A₀ A₁} {B₂ : LineBordism.Over A₁ A₂}
    {B : LineBordism.Over A₀ A₂} (g : Gluing B₁ B₂ B) (U : Opens S.space) (a x y) :
    (T.glue g).app U ((T.glue (.reflRight B₂)).app U a x) y =
      (T.glue (.reflRight B)).app U a ((T.glue g).app U x y) :=
  (T.glue_assoc g (.reflRight B) (.reflRight B₂) g g.first.id_comp
    (g.second.id_comp.trans g.second.comp_id.symm) ((congrArg (Germ.comp · (.ofSubset
      (LineBordism.core_refl A₂.1).subset)) g.isGluing.2.1.2.1).symm.trans (Germ.comp_assoc _ _ _))
    U y x a).symm

/-- Gluing commutes with the action of the algebra of the incoming end. -/
theorem glue_right {B₁ : LineBordism.Over A₀ A₁} {B₂ : LineBordism.Over A₁ A₂}
    {B : LineBordism.Over A₀ A₂} (g : Gluing B₁ B₂ B) (U : Opens S.space) (x y a) :
    (T.glue g).app U x ((T.glue (.reflLeft B₁)).app U y a) =
      (T.glue (.reflLeft B)).app U ((T.glue g).app U x y) a :=
  T.glue_assoc (.reflLeft B₁) g g (.reflLeft B) ((Germ.comp_assoc _ _ _).symm.trans (congrArg
    (Germ.comp · (.ofSubset (LineBordism.core_refl A₀.1).subset)) g.isGluing.2.1.1))
    (g.first.comp_id.trans g.first.id_comp.symm) g.second.id_comp.symm U a y x

/-- The algebra of an object. -/
def algebra (A : LineObject.Over I X S) : AlgebraSheaf S where
  obj := T.obj (refl A)
  mul := T.glue (.reflRight (refl A))
  one := T.one A
  parity_one := T.parity_one A
  mul_assoc := T.glue_left _
  one_mul := T.one_glue _ rfl
  mul_one := T.glue_one _ (second_reflRight A)

/-- The bimodule of a bordism. -/
def bimodule (B : LineBordism.Over A₀ A₁) : BimoduleSheaf (T.algebra A₁) (T.algebra A₀) where
  obj := T.obj B
  left := T.glue (.reflRight B)
  right := T.glue (.reflLeft B)
  one_left := T.one_glue _ rfl
  right_one := T.glue_one _ rfl
  mul_left := T.glue_left _
  right_mul U x a b := (congrArg (fun g => (T.glue (.reflLeft B)).app U x ((T.glue g).app U a b))
    (reflLeft_refl A₀).symm).trans (T.glue_right (.reflLeft B) U x a b)
  left_right U a x b := (T.glue_right (.reflRight B) U a x b).symm

/-- The map of algebras of a map of objects. -/
def algebraMap (φ : LineObject.Over.Map f A' A) : AlgebraSheaf.Map f (T.algebra A') (T.algebra A)
    where
  toCohomomorphism := T.map φ.refl
  isPullback := T.isPullback_map _
  map_mul := T.map_glue _ _ φ.refl φ.refl φ.refl ((Germ.comp_id _).trans (Germ.id_comp _).symm)
    (by
      rw [second_reflRight, second_reflRight]
      exact (Germ.comp_id _).trans (Germ.id_comp _).symm)
  map_one := T.map_one _

/-- The map of bimodules of a map of bordisms. -/
def bimoduleMap {B' : LineBordism.Over A₀' A₁'} {B : LineBordism.Over A₀ A₁}
    (φ : LineBordism.Over.Map f B' B) : BimoduleSheaf.Map (T.algebraMap φ.targetObject)
      (T.algebraMap φ.sourceObject) (T.bimodule B') (T.bimodule B) where
  toCohomomorphism := T.map φ
  isPullback := T.isPullback_map _
  map_left := T.map_glue (.reflRight B') (.reflRight B) φ φ.target φ
    (φ.onFamily.comp_id.trans φ.onFamily.id_comp.symm)
    (LineBordism.Map.comp_onFamily_ofObject φ.outgoing_comp)
  map_right := T.map_glue (.reflLeft B') (.reflLeft B) φ.source φ φ
    (LineBordism.Map.comp_onFamily_ofObject φ.incoming_comp)
    (φ.onFamily.comp_id.trans φ.onFamily.id_comp.symm)

theorem onFamily_comp_second_reflRight (φ : LineBordism.Map f (refl A').toLineBordism
    (refl A).toLineBordism) : φ.onFamily.comp (Gluing.reflRight (refl A')).second =
      (Gluing.reflRight (refl A)).second.comp φ.onFamily := by
  rw [second_reflRight, second_reflRight]
  exact (Germ.comp_id _).trans (Germ.id_comp _).symm

/-- Multiplication in the algebra of a disjoint union, up to the sign of the sections that pass each
other. -/
theorem glue_union_refl (w : Union (refl A) (refl C) (refl D)) (U : Opens S.space) (a c a' c' p q)
    (ha : (T.obj (refl A)).HasDegree a' p) (hc : (T.obj (refl C)).HasDegree c q) :
    (T.glue (.reflRight (refl D))).app U ((T.union w).app U a c) ((T.union w).app U a' c') =
      (-1 : ℤ) ^ (p * q) • (T.union w).app U ((T.glue (.reflRight (refl A))).app U a a')
        ((T.glue (.reflRight (refl C))).app U c c') :=
  T.glue_union (.reflRight (refl A)) (.reflRight (refl C)) (.reflRight (refl D)) w w w
    ((Germ.comp_id _).trans (Germ.id_comp _).symm) (onFamily_comp_second_reflRight w.left)
    ((Germ.comp_id _).trans (Germ.id_comp _).symm) (onFamily_comp_second_reflRight w.right)
    U a' c' a c p q ha hc

/-- The unit of a disjoint union is the product of the units. -/
theorem union_one (w : Union (refl A) (refl C) (refl D)) :
    (T.union w).app ⊤ (T.one A) (T.one C) = T.one D := by
  have he : (T.obj (refl D)).parity ⊤ ((T.union w).app ⊤ (T.one A) (T.one C)) =
      (T.union w).app ⊤ (T.one A) (T.one C) := by
    rw [(T.union w).app_parity, parity_one, parity_one]
  have e : (T.glue (.reflRight (refl D))).applyLeft he = .id _ := by
    refine (T.isTensor_union w _ (T.union w)).unique (fun U x x' => ?_) fun _ _ _ => rfl
    have h : ∀ x p, (T.obj (refl A)).HasDegree x p →
        (T.glue (.reflRight (refl D))).app U ((T.obj (refl D)).restrict le_top
          ((T.union w).app ⊤ (T.one A) (T.one C))) ((T.union w).app U x x') =
            (T.union w).app U x x' := fun x p hx => by
      have h := T.glue_union_refl w U ((T.obj (refl A)).restrict le_top (T.one A))
        ((T.obj (refl C)).restrict le_top (T.one C)) x x' p 0 hx (by
          rw [HasDegree, ← ModuleSheaf.restrict_parity, parity_one, pow_zero, one_smul])
      rw [(T.union w).natural, mul_zero, pow_zero, one_smul] at h
      exact h.trans (congrArg₂ ((T.union w).app U · ·) (T.one_glue _ rfl U x)
        (T.one_glue _ rfl U x'))
    refine induction_parity (fun x hx => h x 0 ?_) (fun x hx => h x 1 ?_) (fun x y hx hy => ?_) x
    · rw [HasDegree, hx, pow_zero, one_smul]
    · rw [HasDegree, hx, pow_one, neg_one_smul]
    · rw [map_add, LinearMap.add_apply, map_add]
      exact congrArg₂ (· + ·) hx hy
  exact (T.mul_one_refl D _).symm.trans ((congrArg ((T.glue _).app ⊤ · _)
    (ModuleSheaf.restrict_refl _ ⊤ _).symm).trans (congrArg (fun L : Operator _ _ => L.app ⊤ _) e))

/-- The functor on objects. -/
def objectFunctor : ObjectFunctor I X where
  obj := T.algebra
  map := T.algebraMap
  map_id _ := T.map_id _ (LineBordism.Map.eq_of_onSource rfl)
  map_comp φ ψ := T.map_comp φ.refl ψ.refl _ (LineBordism.Map.eq_of_onSource rfl)
  map_flip _ := T.map_flip _ (LineBordism.Map.eq_of_onSource rfl)
  union w := T.union w.refl
  isTensor_union _ := ⟨T.isTensor_union _, T.union_one _, T.glue_union_refl _⟩
  map_union w' w φ ψ χ h h' := T.map_union w'.refl w.refl φ.refl ψ.refl χ.refl
    (LineBordism.Map.eq_of_onSource h) (LineBordism.Map.eq_of_onSource h')
  union_comm w w' h h' := T.union_comm w.refl w'.refl (LineBordism.Map.eq_of_onSource h)
    (LineBordism.Map.eq_of_onSource h')
  union_assoc w₁₂ w w₂₃ w' h h' h'' := T.union_assoc w₁₂.refl w.refl w₂₃.refl w'.refl
    (LineBordism.Map.eq_of_onSource h) (LineBordism.Map.eq_of_onSource h')
    (LineBordism.Map.eq_of_onSource h'')
  isFreeOn_one := T.isFreeOn_one
  one_union w φ hA h := T.one_union w.refl φ.refl hA (LineBordism.Map.eq_of_onSource h)

/-- The functor on bordisms. -/
def bordismFunctor : BordismFunctor T.objectFunctor where
  obj := T.bimodule
  map := T.bimoduleMap
  map_id _ := T.map_id _ rfl
  map_comp φ ψ := T.map_comp φ ψ _ rfl
  map_flip _ := T.map_flip _ rfl
  union := T.union
  isTensor_union w := ⟨T.isTensor_union w, fun U a c x y p q => T.glue_union (.reflRight _)
    (.reflRight _) (.reflRight _) w w.target w ((Germ.comp_id _).trans (Germ.id_comp _).symm)
      (LineBordism.Map.comp_onFamily_ofObject w.left.outgoing_comp)
      ((Germ.comp_id _).trans (Germ.id_comp _).symm)
      (LineBordism.Map.comp_onFamily_ofObject w.right.outgoing_comp) U x y a c p q,
    fun U x y a c p q => T.glue_union (.reflLeft _) (.reflLeft _) (.reflLeft _) w.source w w
      (LineBordism.Map.comp_onFamily_ofObject w.left.incoming_comp)
      ((Germ.comp_id _).trans (Germ.id_comp _).symm)
      (LineBordism.Map.comp_onFamily_ofObject w.right.incoming_comp)
      ((Germ.comp_id _).trans (Germ.id_comp _).symm) U a c x y p q⟩
  map_union := T.map_union
  union_comm := T.union_comm
  union_assoc := T.union_assoc
  one A _ := T.one A
  map_one φ _ _ := T.map_one φ
  isFreeOn_one := T.isFreeOn_one
  one_union w φ h e := T.one_union w φ h e

/-- A **twist as a functor of internal categories**. -/
def toFunctor : InternalFunctor I X where
  onObjects := T.objectFunctor
  onBordisms := T.bordismFunctor
  mu := T.glue
  isComposite_mu g := ⟨T.isTensorOver_glue g _ _ rfl rfl, T.glue_left g, T.glue_right g⟩
  map_mu := T.map_glue
  mu_assoc := T.glue_assoc
  mu_union := T.glue_union
  eps _ := .id _
  epsInv _ := .id _
  epsInv_eps _ _ _ := rfl
  eps_epsInv _ _ _ := rfl
  eps_left _ _ _ _ := rfl
  eps_right A U x y := congrArg (fun g => (T.glue g).app U x y) (reflLeft_refl A).symm
  map_eps _ _ _ := rfl
  eps_union _ _ _ _ := rfl
  eps_one _ _ := rfl
  mu_eps_left _ _ _ _ := rfl
  mu_eps_right _ _ _ _ := rfl

end LineTwist

end Supermanifold

end
