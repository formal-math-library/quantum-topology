import Canon.Lemmas.Supergeometry.FlatEvaluation
import Canon.Lemmas.Supergeometry.Line.EndomorphismTwist
import Canon.Lemmas.Supergeometry.Line.FlatTheory

/-!
# The evaluation of endomorphisms

The twist of endomorphisms acts on the super vector spaces of the objects by evaluation.

## Main definitions

* `Supermanifold.FlatTwist.evaluation`: this action.

## Main results

* `Supermanifold.FlatTwist.existsUnique_operator`: this action gives each bilinear map between the
  super vector spaces of two objects in a unique way.
-/

open TopologicalSpace Set SuperCommAlgebra
open scoped Manifold ContDiff

noncomputable section

namespace Supermanifold.FlatTwist

open LineBordism

variable (T : FlatTwist.{0}) {S' S : Supermanifold.{0}} {f : Hom S' S}

theorem map_eq_onObject {Y' : LineObject S'} {Y : LineObject S}
    {φ : LineBordism.Map f Y'.refl Y.refl} {ψ : LineObject.Map f Y' Y} (e : φ.onSource = ψ)
    (h : φ.IsFibrewise) (h' : ψ.IsFibrewise) (t v) :
    (T.map φ h).app t v = (T.onObject ψ h').app t v :=
  T.map_congr (Map.eq_of_onSource e) _ _ t v

theorem union_eq_onUnion {Y Z W : LineObject S} {a : LineBordism.Map (.id S) Y.refl W.refl}
    {b : LineBordism.Map (.id S) Z.refl W.refl} {φ : LineObject.Map (.id S) Y W}
    {ψ : LineObject.Map (.id S) Z W} (e : a.onSource = φ) (e' : b.onSource = ψ) (w : a.IsUnion b)
    (h : φ.IsUnion ψ) : T.union w = T.onUnion h := by
  obtain rfl : a = .ofObject φ := Map.eq_of_onSource e
  obtain rfl : b = .ofObject ψ := Map.eq_of_onSource e'
  rfl

/-- The action of the linear maps between the super vector spaces of objects. -/
def evaluation (h : ∀ {S : Supermanifold.{0}} (Y : LineObject S) s, T.one Y s ≠ 0) :
    Action (T.endomorphisms h) T where
  act _ := LocalSystem.evaluation _ _
  one_act _ _ _ := rfl
  glue_act _ _ _ _ _ := rfl
  map_act h h₀ h₁ e₀ e₁ t x v := by
    rw [T.map_eq_onObject e₀ _ h.1, T.map_eq_onObject e₁ _ h.2.1]
    exact (homMap_apply (T.bijective_onObject h.1 t) (T.bijective_onObject h.2.1 t) x v).symm
  act_union {_ A₀ A₁ C₀ C₁ _ _ _ _ _ _ _ _ _ _ _} w w₀ w₁ h₁ h₂ h₃ h₄ s v v'
      (x : (T.obj A₀.refl).fibre s →ₗ[ℝ] (T.obj A₁.refl).fibre s)
      (y : (T.obj C₀.refl).fibre s →ₗ[ℝ] (T.obj C₁.refl).fibre s) p q hv hy := by
    rw [T.union_eq_onUnion h₁ h₂ w₀ w.1, T.union_eq_onUnion h₃ h₄ w₁ w.2.1]
    refine (homTensor_apply (T.bijective_onUnion w.1 s) hv (LocalSystem.parity_parity _ s)
      (LocalSystem.parity_parity _ s) x y v').trans ?_
    rw [homParity_pow hy, LinearMap.smul_apply, map_zsmul, mul_comm]
    rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {G : Type*}
  [TopologicalSpace G] {K : ModelWithCorners ℝ F G} [K.Boundaryless] {Z : Type}
  [TopologicalSpace Z] [ChartedSpace G Z] [IsManifold K ∞ Z] [T2Space Z] [SecondCountableTopology Z]

/-- Each bilinear map between the super vector spaces of two objects comes from the evaluation of
linear maps, in a unique way. -/
theorem existsUnique_operator (h : ∀ {S : Supermanifold.{0}} (Y : LineObject S) s, T.one Y s ≠ 0)
    (g : C^∞⟮I, X; K, Z⟯) {A₀ A₁ : LineObject.Over I X S} (B : LineBordism.Over A₀ A₁)
    {V : ModuleSheaf S} (b : ModuleSheaf.Bilinear V (((T.evaluation h).theory g).obj A₀)
      (((T.evaluation h).theory g).obj A₁)) :
    ∃! L : ModuleSheaf.Operator V ((((T.endomorphisms h).toLineTwist K Z).pullback g).obj B),
      ∀ U x e, (((T.evaluation h).theory g).act B).app U (L.app U x) e = b.app U x e :=
  LocalSystem.existsUnique_operator _ _ b

end Supermanifold.FlatTwist

end
