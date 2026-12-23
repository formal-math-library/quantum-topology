import Canon.Lemmas.FurtherNotions.RealScalars
import Canon.Lemmas.Supergeometry.Line.FlatTwist
import Canon.Supergeometry.EuclideanLine.FieldTheory

/-!
# Locally constant field theories

A locally constant twist can act on the super vector spaces of the objects of another one.  This is
a field theory.

## Main definitions

* `Supermanifold.FlatTwist.Action T' T`: the actions of `T'` on the super vector spaces of the
  objects of `T`.
* `Supermanifold.FlatTwist.Action.theory`: the field theory over a manifold `X`.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u

namespace Supermanifold.FlatTwist

open LineBordism

/-- An action of the locally constant twist `T'` on the super vector spaces of the objects of
`T`. -/
structure Action (T' T : FlatTwist.{u}) where
  /-- The action of the super vector space of a bordism. -/
  act : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁),
    LocalSystem.Product (T'.obj B) (T.obj Y₀.refl) (T.obj Y₁.refl)
  one_act : ∀ {S : Supermanifold.{u}} (Y : LineObject S) s v,
    (act Y.refl).app s (T'.one Y s) v = v
  glue_act : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ Y₂ : LineObject S} {B₁ : LineBordism Y₀ Y₁}
    {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂} {g₁ : Germ B₁.core B.core}
    {g₂ : Germ B₂.core B.core} (g : IsGluing g₁ g₂) s x y v,
      (act B).app s ((T'.glue g).app s x y) v = (act B₂).app s x ((act B₁).app s y v)
  map_act : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {Y₀' Y₁' : LineObject S'}
    {Y₀ Y₁ : LineObject S} {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁}
    {φ : LineBordism.Map f B' B} {φ₀ : LineBordism.Map f Y₀'.refl Y₀.refl}
    {φ₁ : LineBordism.Map f Y₁'.refl Y₁.refl} (h : φ.IsFibrewise) (h₀ : φ₀.IsFibrewise)
    (h₁ : φ₁.IsFibrewise), φ₀.onSource = φ.onSource → φ₁.onSource = φ.onTarget → ∀ t x v,
      (T.map φ₁ h₁).app t ((act B).app (f t) x v) =
        (act B').app t ((T'.map φ h).app t x) ((T.map φ₀ h₀).app t v)
  act_union : ∀ {S : Supermanifold.{u}} {A₀ A₁ C₀ C₁ D₀ D₁ : LineObject S} {B : LineBordism A₀ A₁}
    {C : LineBordism C₀ C₁} {D : LineBordism D₀ D₁} {a : LineBordism.Map (.id S) B D}
    {b : LineBordism.Map (.id S) C D} {a₀ : LineBordism.Map (.id S) A₀.refl D₀.refl}
    {b₀ : LineBordism.Map (.id S) C₀.refl D₀.refl} {a₁ : LineBordism.Map (.id S) A₁.refl D₁.refl}
    {b₁ : LineBordism.Map (.id S) C₁.refl D₁.refl} (w : a.IsUnion b) (w₀ : a₀.IsUnion b₀)
    (w₁ : a₁.IsUnion b₁), a₀.onSource = a.onSource → b₀.onSource = b.onSource →
      a₁.onSource = a.onTarget → b₁.onSource = b.onTarget → ∀ s v v' x y p q,
        (T.obj A₀.refl).parity s v = (-1 : ℤ) ^ p • v → (T'.obj C).parity s y = (-1 : ℤ) ^ q • y →
          (act D).app s ((T'.union w).app s x y) ((T.union w₀).app s v v') =
            (-1 : ℤ) ^ (p * q) • (T.union w₁).app s ((act B).app s x v) ((act C).app s y v')

namespace Action

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type u}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {G : Type*}
  [TopologicalSpace G] {K : ModelWithCorners ℝ F G} [K.Boundaryless] {Z : Type u}
  [TopologicalSpace Z] [ChartedSpace G Z] [IsManifold K ∞ Z] [T2Space Z]
  [SecondCountableTopology Z]

/-- The field theory of an action. -/
def theory {T' T : FlatTwist.{u}} (a : Action T' T) (g : C^∞⟮I, X; K, Z⟯) :
    LineFieldTheory (T'.toLineTwist K Z) I X g where
  obj A := (T.obj A.1.refl).sheaf
  scalars _ := .real _
  map φ := (T.map φ.toMap φ.isFibrewise).onSections
  isPullback_map φ := LocalSystem.Map.isPullback_onSections (T.bijective_map _ _)
  map_id := by
    rintro S A ⟨φ, hφ, hφ'⟩ rfl U x
    exact LocalSystem.Map.pullback_eq_self (T.map_id hφ) x
  map_comp := by
    rintro S'' S' S g f _ _ _ φ ψ ⟨χ, hχ, hχ'⟩ rfl U x
    exact LocalSystem.Map.pullback_pullback (T.map_comp _ _ φ.isFibrewise ψ.isFibrewise hχ) x
  map_flip := by
    rintro S A ⟨φ, hφ, hφ'⟩ rfl U x
    exact LocalSystem.Map.pullback_eq_parity (T.map_flip hφ) x
  act B := (a.act B.toLineBordism).onSections
  one_act A U x := LocalSystem.Product.one_mul (T'.isFlat_one_on A.1 U)
    (fun s => T'.parity_one _ _) (fun s => a.one_act A.1 s.1) x
  glue_act k U x₂ x₁ e := LocalSystem.Product.mul_assoc (a := T'.glue k.isGluing)
    (b := a.act _) (c := a.act _) (d := a.act _) (a.glue_act k.isGluing) x₂ x₁ e
  map_act φ φ₀ φ₁ h₀ h₁ U x e := LocalSystem.Map.pullback_mul
    (a.map_act φ.isFibrewise φ₀.isFibrewise φ₁.isFibrewise h₀ h₁) x e
  union w := (T.union w.isUnion).onSections
  isTensor_union w := FurtherNotions.Scalars.IsTensor.of_real
    (LocalSystem.Product.isTensor_onSections (T.bijective_union w.isUnion))
  union_comm := by
    rintro S _ _ _ ⟨a, b, w, _, _⟩ ⟨a', b', w', _, _⟩ rfl rfl U x y p q hx hy
    exact LocalSystem.Product.mul_comm (T.union_comm w w') hx hy
  union_assoc w₁₂ w w₂₃ w' h h' h'' U x y z := LocalSystem.Product.mul_assoc
    (T.union_assoc w₁₂.isUnion w.isUnion w₂₃.isUnion w'.isUnion h h' h'') _ _ _
  map_union w' w φ ψ χ h h' U x y := LocalSystem.Map.pullback_mul (T.map_union w'.isUnion w.isUnion
    φ.toMap ψ.toMap χ.toMap φ.isFibrewise ψ.isFibrewise χ.isFibrewise h h') x y
  act_union w w₀ w₁ h₁ h₂ h₃ h₄ U x y e e' p q hy he := by
    rw [mul_comm p q]
    exact LocalSystem.Product.mul_mul_mul_comm
      (a.act_union w.isUnion w₀.isUnion w₁.isUnion h₁ h₂ h₃ h₄ · · · · ·) he hy e' x
  unit A hA := (T.isFlat_one_on A.1 ⊤).toSection
  isFreeOn_unit {S} A hA := FurtherNotions.Scalars.IsFreeOn.of_real
    (LocalSystem.isFreeOn_toSection _ fun s => T.existsUnique_smul_one A.1 hA s.1)
    (Subtype.ext (funext fun s =>
      congrArg₂ (· ⊗ₜ ·) (_root_.map_one (S.stalk s.1).parity) (T.parity_one A.1 s.1)))
  map_unit φ _ _ := (LocalSystem.Map.pullback_toSection _ _).trans
    (Subtype.ext (funext fun t => congrArg (1 ⊗ₜ ·) (T.map_one φ.toMap φ.isFibrewise t.1)))
  unit_union := by
    rintro S A _ _ ⟨a, b, w, _, _⟩ hA ⟨φ, hφ, hφ'⟩ rfl U x
    exact LocalSystem.Product.pullback_one_mul (T.isFlat_one_on A.1 U) (fun s => T.parity_one _ _)
      (fun s => T.one_union w hφ hA s.1) x

end Action

end Supermanifold.FlatTwist

end
