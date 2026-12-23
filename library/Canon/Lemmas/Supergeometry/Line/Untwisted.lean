import Canon.Lemmas.FurtherNotions.RealScalars
import Canon.Lemmas.Supergeometry.Line.BordismOver
import Canon.Lemmas.Supergeometry.Line.ConstantTwist
import Canon.Supergeometry.EuclideanLine.FieldTheory

/-!
# Untwisted field theories

A field theory without a twist is a symmetric monoidal functor from the super Euclidean bordisms
over a manifold to topological vector spaces, in families.  These are the field theories of the
constant twist.

## Main definitions

* `Supermanifold.UntwistedTheory I X`: the untwisted field theories.
* `Supermanifold.untwistedEquiv`: their equivalence with the field theories of the constant twist.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf LineBordism.Over

namespace ModuleSheaf

variable {S : Supermanifold.{u}} {V V' W : ModuleSheaf S}

/-- Every section is the sum of an even and an odd one. -/
theorem induction_parity {U : Opens S.space} {P : V.sections U → Prop}
    (h₀ : ∀ x, V.parity U x = x → P x) (h₁ : ∀ x, V.parity U x = -x → P x)
    (h : ∀ x y, P x → P y → P (x + y)) (x : V.sections U) : P x := by
  have e : x = (2⁻¹ : ℝ) • (x + V.parity U x) + (2⁻¹ : ℝ) • (x - V.parity U x) := by module
  rw [e]
  refine h _ _ (h₀ _ ?_) (h₁ _ ?_)
  · rw [map_smul, map_add, V.parity_parity, add_comm]
  · rw [map_smul, map_sub, V.parity_parity, ← smul_neg, neg_sub]

/-- A bilinear map with an even global section as its first argument. -/
def Bilinear.applyLeft (b : Bilinear V V' W) {v : V.sections ⊤} (hv : V.parity ⊤ v = v) :
    Operator V' W where
  app U := b.app U (V.restrict le_top v)
  continuous U := (b.continuous U).comp (Continuous.prodMk_right _)
  natural {U _} h x := (congrArg (b.app U · _) (V.restrict_restrict h le_top v)).symm.trans
    (b.natural h (V.restrict le_top v) x)
  map_smul U a x := by
    rw [b.app_smul_right, ← V.restrict_parity, hv, ← add_smul, evenPart_add_oddComponent]
  map_parity U x := by rw [b.app_parity, ← V.restrict_parity, hv]

/-- Functions act on a family after an operator. -/
def Operator.smulBilinear (L : Operator V W) : Bilinear (functionsSheaf S) V W where
  app U := (Algebra.lsmul ℝ ℝ (W.sections U) : S.functions U →ₐ[ℝ] _).toLinearMap.compl₂ (L.app U)
  continuous U := by
    let := functionsTopology S U
    exact (W.continuous_smul U).comp (continuous_id.prodMap (L.continuous U))
  natural {U U'} h a x := by
    change S.restrict h (show S.functions U' from a) • L.app U (V.restrict h x) =
      W.restrict h ((show S.functions U' from a) • L.app U' x)
    rw [L.natural, W.restrict_smul]
  app_smul_left U a b x := mul_smul a (show S.functions U from b) _
  app_smul_right U a b x := by
    suffices ∀ b : S.functions U, b • L.app U (a • x) = evenPart a • b • L.app U x +
        oddComponent a • (S.functions U).parity b • L.app U x from this b
    intro b
    rw [L.map_smul, smul_smul, smul_smul, smul_smul, ← add_smul, ← mul_eq_evenPart_mul_add]
  app_parity U a x := (W.parity_smul U (show S.functions U from a) _).trans
    (congrArg ((S.functions U).parity (show S.functions U from a) • ·) (L.map_parity U x).symm)

/-- Moving a function past the first argument of a bilinear map gives the sign of the degrees. -/
theorem Bilinear.app_smul_right_of_degree (b : Bilinear V V' W) {U} {a : S.functions U}
    {x : V.sections U} {p q : ℕ} (ha : (S.functions U).parity a = (-1 : ℤ) ^ p • a)
    (hx : V.HasDegree x q) (y : V'.sections U) :
    b.app U x (a • y) = (-1 : ℤ) ^ (p * q) • a • b.app U x y := by
  rw [b.app_smul_right, evenPart, oddComponent, ha, hx]
  rcases p.even_or_odd with hp | hp
  · rw [hp.neg_one_pow, one_smul, (hp.mul_right q).neg_one_pow, one_smul, sub_self, smul_zero,
      zero_smul, add_zero, ← two_smul ℝ a, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  · rw [hp.neg_one_pow, neg_one_smul, sub_neg_eq_add, add_neg_cancel, smul_zero, zero_smul,
      zero_add, ← two_smul ℝ a, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, pow_mul,
      hp.neg_one_pow, map_zsmul, LinearMap.smul_apply, smul_comm]

/-- If the sections of a family act on the functions, they do so by multiplication. -/
theorem Bilinear.app_eq_mul (b : Bilinear V (functionsSheaf S) (functionsSheaf S))
    {U : Opens S.space} (v : V.sections U) :
    b.app U v = (mulBilinear S).app U (b.app U v (1 : S.functions U)) := LinearMap.ext fun y => by
  have h₁ : (functionsSheaf S).parity U (1 : S.functions U) = (1 : S.functions U) :=
    map_one (S.functions U).parity
  have h := b.app_parity U v (1 : S.functions U)
  rw [h₁] at h
  have e := b.app_smul_right U (show S.functions U from y) v (1 : S.functions U)
  rw [← h] at e
  exact (congrArg (b.app U v) (mul_one (show S.functions U from y)).symm).trans
    (e.trans (mul_eq_evenPart_mul_add (A := S.functions U) _ _).symm)

end ModuleSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H]

/-- An untwisted field theory: families of vector spaces for the objects over `X` and linear maps
for the bordisms over `X`. -/
@[ext]
structure UntwistedTheory (I : ModelWithCorners ℝ E H) [I.Boundaryless] (X : Type u)
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
    [SecondCountableTopology X] where
  /-- The family of vector spaces of an object. -/
  obj : ∀ {S : Supermanifold.{u}}, LineObject.Over I X S → ModuleSheaf S
  /-- The pullback of sections along a map of objects. -/
  map : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A' : LineObject.Over I X S'}
    {A : LineObject.Over I X S}, Map f (refl A') (refl A) → Cohomomorphism f (obj A) (obj A')
  isPullback_map : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A' : LineObject.Over I X S'}
    {A : LineObject.Over I X S} (φ : Map f (refl A') (refl A)), (map φ).IsPullback
  map_id : ∀ {S : Supermanifold.{u}} {A : LineObject.Over I X S}
    (φ : Map (.id S) (refl A) (refl A)), φ.toMap = .id _ → ∀ U x, (map φ).app U x = x
  map_comp : ∀ {S'' S' S : Supermanifold.{u}} {g : Hom S'' S'} {f : Hom S' S}
    {A'' : LineObject.Over I X S''} {A' : LineObject.Over I X S'} {A : LineObject.Over I X S}
    (φ : Map f (refl A') (refl A)) (ψ : Map g (refl A'') (refl A'))
    (χ : Map (f.comp g) (refl A'') (refl A)), χ.toMap = φ.toMap.comp ψ.toMap → ∀ U x,
      (map χ).app U x = (map ψ).app _ ((map φ).app U x)
  map_flip : ∀ {S : Supermanifold.{u}} {A : LineObject.Over I X S}
    (φ : Map (parityHom S) (refl A) (refl A)), φ.toMap = (refl A).toLineBordism.flip →
      ∀ U x, (map φ).app U x = (obj A).parity U x
  /-- The linear map of a bordism. -/
  hom : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over I X S}, LineBordism.Over A₀ A₁ →
    Operator (obj A₀) (obj A₁)
  hom_refl : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) U (x : (obj A).sections U),
    (hom (refl A)).app U x = x
  hom_glue : ∀ {S : Supermanifold.{u}} {A₀ A₁ A₂ : LineObject.Over I X S}
    {B₁ : LineBordism.Over A₀ A₁} {B₂ : LineBordism.Over A₁ A₂} {B : LineBordism.Over A₀ A₂},
      Gluing B₁ B₂ B → ∀ U (e : (obj A₀).sections U), (hom B).app U e =
      (hom B₂).app U ((hom B₁).app U e)
  map_hom : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A₀' A₁' : LineObject.Over I X S'}
    {A₀ A₁ : LineObject.Over I X S} {B' : LineBordism.Over A₀' A₁'} {B : LineBordism.Over A₀ A₁}
    (φ : Map f B' B) (φ₀ : Map f (refl A₀') (refl A₀)) (φ₁ : Map f (refl A₁') (refl A₁)),
    φ₀.onSource = φ.onSource → φ₁.onSource = φ.onTarget → ∀ U (e : (obj A₀).sections U),
      (map φ₁).app U ((hom B).app U e) = (hom B').app _ ((map φ₀).app U e)
  /-- The multiplication of sections by disjoint union. -/
  union : ∀ {S : Supermanifold.{u}} {A C D : LineObject.Over I X S},
    Union (refl A) (refl C) (refl D) → Bilinear (obj A) (obj C) (obj D)
  isTensor_union : ∀ {S : Supermanifold.{u}} {A C D : LineObject.Over I X S}
    (w : Union (refl A) (refl C) (refl D)), (union w).IsTensor
  union_comm : ∀ {S : Supermanifold.{u}} {A C D : LineObject.Over I X S}
    (w : Union (refl A) (refl C) (refl D)) (w' : Union (refl C) (refl A) (refl D)),
    w.left = w'.right → w.right = w'.left → ∀ U x y p q, (obj A).HasDegree x p →
    (obj C).HasDegree y q → (union w).app U x y = (-1 : ℤ) ^ (p * q) • (union w').app U y x
  union_assoc : ∀ {S : Supermanifold.{u}} {A₁ A₂ A₃ A₁₂ A₂₃ A : LineObject.Over I X S}
    (w₁₂ : Union (refl A₁) (refl A₂) (refl A₁₂)) (w : Union (refl A₁₂) (refl A₃) (refl A))
    (w₂₃ : Union (refl A₂) (refl A₃) (refl A₂₃)) (w' : Union (refl A₁) (refl A₂₃) (refl A)),
    w.left.comp w₁₂.left = w'.left → w.left.comp w₁₂.right = w'.right.comp w₂₃.left →
    w.right = w'.right.comp w₂₃.right → ∀ U x y z,
      (union w).app U ((union w₁₂).app U x y) z = (union w').app U x ((union w₂₃).app U y z)
  map_union : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A' C' D' : LineObject.Over I X S'}
    {A C D : LineObject.Over I X S} (w' : Union (refl A') (refl C') (refl D'))
    (w : Union (refl A) (refl C) (refl D)) (φ : Map f (refl A') (refl A))
    (ψ : Map f (refl C') (refl C)) (χ : Map f (refl D') (refl D)),
    χ.toMap.comp w'.left = w.left.comp φ.toMap → χ.toMap.comp w'.right = w.right.comp ψ.toMap →
    ∀ U x y, (map χ).app U ((union w).app U x y) =
      (union w').app _ ((map φ).app U x) ((map ψ).app U y)
  hom_union : ∀ {S : Supermanifold.{u}} {A₀ A₁ C₀ C₁ D₀ D₁ : LineObject.Over I X S}
    {B : LineBordism.Over A₀ A₁} {C : LineBordism.Over C₀ C₁} {D : LineBordism.Over D₀ D₁}
    (w : Union B C D) (w₀ : Union (refl A₀) (refl C₀) (refl D₀))
    (w₁ : Union (refl A₁) (refl C₁) (refl D₁)), w₀.left.onSource = w.left.onSource →
      w₀.right.onSource = w.right.onSource → w₁.left.onSource = w.left.onTarget →
      w₁.right.onSource = w.right.onTarget → ∀ U e e', (hom D).app U ((union w₀).app U e e') =
      (union w₁).app U ((hom B).app U e) ((hom C).app U e')
  /-- The unit section of an object with empty core. -/
  unit : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S), IsEmpty A.1.core.space →
      (obj A).sections ⊤
  isFreeOn_unit : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S)
    (h : IsEmpty A.1.core.space), (obj A).IsFreeOn (unit A h)
  map_unit : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A' : LineObject.Over I X S'}
    {A : LineObject.Over I X S} (φ : Map f (refl A') (refl A)) (h' : IsEmpty A'.1.core.space)
    (h : IsEmpty A.1.core.space), (map φ).app ⊤ (unit A h) = unit A' h'
  unit_union : ∀ {S : Supermanifold.{u}} {A C D : LineObject.Over I X S}
    (w : Union (refl A) (refl C) (refl D)) (h : IsEmpty A.1.core.space)
    (φ : Map (.id S) (refl C) (refl D)), φ.toMap = w.right → ∀ U x,
      (map φ).app U ((union w).app U ((obj A).restrict le_top (unit A h)) x) = x

variable {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type u} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {K : ModelWithCorners ℝ F G} [K.Boundaryless]
  {Z : Type u} [TopologicalSpace Z] [ChartedSpace G Z] [IsManifold K ∞ Z] [T2Space Z]
  [SecondCountableTopology Z]
  {g : C^∞⟮I, X; K, Z⟯}

namespace LineFieldTheory

variable (Φ : LineFieldTheory (constantTwist K Z) I X g) {S : Supermanifold.{u}}
  {A₀ A₁ : LineObject.Over I X S}

/-- The linear map by which a bordism acts in a field theory of the constant twist. -/
def evolution (B : LineBordism.Over A₀ A₁) : Operator (Φ.obj A₀) (Φ.obj A₁) :=
  (Φ.act B).applyLeft (v := (1 : S.functions ⊤)) (map_one (S.functions ⊤).parity)

theorem evolution_apply (B : LineBordism.Over A₀ A₁) {U} (e : (Φ.obj A₀).sections U) :
    (Φ.evolution B).app U e = (Φ.act B).app U (1 : S.functions U) e :=
  congrArg ((Φ.act B).app U · e) (restrict_one U)

/-- A function acts by the linear map of the bordism followed by multiplication. -/
theorem smul_evolution (B : LineBordism.Over A₀ A₁) {U} (x : S.functions U)
    (e : (Φ.obj A₀).sections U) : x • (Φ.evolution B).app U e = (Φ.act B).app U x e :=
  (congrArg (x • ·) (Φ.evolution_apply B e)).trans (((Φ.act B).app_smul_left U x _ e).symm.trans
    (congrArg ((Φ.act B).app U · e) (mul_one x)))

/-- The untwisted field theory of a field theory of the constant twist. -/
def untwist : UntwistedTheory.{u} I X where
  obj := Φ.obj
  map := Φ.map
  isPullback_map := Φ.isPullback_map
  map_id := Φ.map_id
  map_comp := Φ.map_comp
  map_flip := Φ.map_flip
  hom := Φ.evolution
  hom_refl := Φ.one_act
  hom_glue {S A₀ A₁ A₂ B₁ B₂ B} k U e := by
    rw [evolution_apply, evolution_apply, evolution_apply,
      ← Φ.glue_act k U (1 : S.functions U) (1 : S.functions U) e]
    exact congrArg ((Φ.act B).app U · e) (mul_one (1 : S.functions U)).symm
  map_hom {S' S f A₀' A₁' A₀ A₁ B' B} φ φ₀ φ₁ h h' U e := by
    rw [evolution_apply, evolution_apply]
    exact (Φ.map_act φ φ₀ φ₁ h h' U (1 : S.functions U) e).trans
      (congrArg ((Φ.act B').app _ · _) (map_one (f.pullback U).toAlgHom))
  union := Φ.union
  isTensor_union w := (Φ.isTensor_union w).real
  union_comm := Φ.union_comm
  union_assoc := Φ.union_assoc
  map_union := Φ.map_union
  hom_union {S A₀ A₁ C₀ C₁ D₀ D₁ B C D} w w₀ w₁ h₁ h₂ h₃ h₄ U e e' := by
    have key : ∀ e q, (Φ.obj A₀).HasDegree e q →
        (Φ.evolution D).app U ((Φ.union w₀).app U e e') =
          (Φ.union w₁).app U ((Φ.evolution B).app U e) ((Φ.evolution C).app U e') := by
      intro e q he
      have h₁ := Φ.act_union w w₀ w₁ h₁ h₂ h₃ h₄ U (1 : S.functions U) (1 : S.functions U) e e' 0 q
        ((map_one (S.functions U).parity).trans (one_smul ℤ _).symm) he
      rw [zero_mul, pow_zero, one_smul] at h₁
      rw [evolution_apply, evolution_apply, evolution_apply, ← h₁]
      exact congrArg ((Φ.act D).app U · _) (mul_one (1 : S.functions U)).symm
    induction e using induction_parity with
    | h₀ e he => exact key e 0 (he.trans (one_smul ℤ e).symm)
    | h₁ e he => exact key e 1 (he.trans (by rw [pow_one, neg_one_smul]))
    | h e₁ e₂ he₁ he₂ => simp only [map_add, LinearMap.add_apply, he₁, he₂]
  unit := Φ.unit
  isFreeOn_unit A h := (Φ.isFreeOn_unit A h).real
  map_unit := Φ.map_unit
  unit_union := Φ.unit_union

end LineFieldTheory

/-- The field theory of the constant twist given by an untwisted one: functions act by
multiplication after the linear map of the bordism. -/
def UntwistedTheory.toFieldTheory (Φ : UntwistedTheory.{u} I X) (g : C^∞⟮I, X; K, Z⟯) :
    LineFieldTheory (constantTwist K Z) I X g where
  obj := Φ.obj
  map := Φ.map
  isPullback_map := Φ.isPullback_map
  map_id := Φ.map_id
  map_comp := Φ.map_comp
  map_flip := Φ.map_flip
  act {S A₀ A₁} B := (Φ.hom B).smulBilinear
  one_act {S} A U x := by
    refine (congrArg (fun a : S.functions U => a • (Φ.hom (refl A)).app U x)
      (restrict_one U)).trans ?_
    rw [one_smul, Φ.hom_refl]
  glue_act {S A₀ A₁ A₂ B₁ B₂ B} k U x₂ x₁ e := by
    suffices ∀ x₂ x₁ : S.functions U, (x₂ * x₁) • (Φ.hom B).app U e =
      x₂ • (Φ.hom B₂).app U (x₁ • (Φ.hom B₁).app U e) from this x₂ x₁
    intro x₂ x₁
    rw [mul_smul, Φ.hom_glue k]
    exact congrArg (x₂ • ·) ((Φ.hom B₂).map_smul U x₁ _).symm
  map_act φ φ₀ φ₁ h h' U x e :=
    ((Φ.map φ₁).app_smul U _ _).trans (congrArg _ (Φ.map_hom φ φ₀ φ₁ h h' U e))
  union := Φ.union
  isTensor_union w := .of_real (Φ.isTensor_union w)
  union_comm := Φ.union_comm
  union_assoc := Φ.union_assoc
  map_union := Φ.map_union
  act_union {S A₀ A₁ C₀ C₁ D₀ D₁ B C D} w w₀ w₁ h₁ h₂ h₃ h₄ U x x' e e' p q hx he := by
    suffices ∀ x x' : S.functions U, (S.functions U).parity x' = (-1 : ℤ) ^ p • x' →
      (x * x') • (Φ.hom D).app U ((Φ.union w₀).app U e e') = (-1 : ℤ) ^ (p * q) •
        (Φ.union w₁).app U (x • (Φ.hom B).app U e) (x' • (Φ.hom C).app U e') from this x x' hx
    intro x x' hx
    have he' : (Φ.obj A₁).HasDegree ((Φ.hom B).app U e) q :=
      ((Φ.hom B).map_parity U e).symm.trans
        ((congrArg ((Φ.hom B).app U) he).trans (map_zsmul ((Φ.hom B).app U) _ _))
    rw [Φ.hom_union w w₀ w₁ h₁ h₂ h₃ h₄, (Φ.union w₁).app_smul_left,
      (Φ.union w₁).app_smul_right_of_degree hx he', smul_comm x,
      smul_smul ((-1 : ℤ) ^ (p * q)), ← pow_add, (Even.add_self (p * q)).neg_one_pow, one_smul,
      mul_smul]
  unit := Φ.unit
  isFreeOn_unit A h := .of_real (Φ.isFreeOn_unit A h)
    ((Φ.map_flip (LineBordism.Over.flip _) rfl ⊤ _).symm.trans (Φ.map_unit _ h h))
  map_unit := Φ.map_unit
  unit_union := Φ.unit_union

/-- The field theories of the constant twist are the untwisted ones. -/
def untwistedEquiv (g : C^∞⟮I, X; K, Z⟯) :
    LineFieldTheory (constantTwist K Z) I X g ≃ UntwistedTheory.{u} I X where
  toFun := LineFieldTheory.untwist
  invFun Φ := Φ.toFieldTheory g
  left_inv Φ := by
    have h : @(Φ.untwist.toFieldTheory g).act = @Φ.act := by
      funext S A₀ A₁ B
      exact Bilinear.ext (funext fun U => LinearMap.ext fun x =>
        LinearMap.ext (Φ.smul_evolution B x))
    have h' : @Φ.scalars = fun {_} _ => .real _ := by
      funext S A
      exact Subsingleton.elim _ _
    cases Φ
    dsimp only at h'
    subst h'
    exact (LineFieldTheory.mk.injEq ..).mpr
      ⟨rfl, HEq.rfl, HEq.rfl, heq_of_eq h, HEq.rfl, HEq.rfl⟩
  right_inv Φ := by
    refine UntwistedTheory.ext rfl HEq.rfl (heq_of_eq ?_) HEq.rfl HEq.rfl
    funext S A₀ A₁ B
    refine Operator.ext (funext fun U => LinearMap.ext fun e => ?_)
    exact ((Φ.toFieldTheory g).evolution_apply B e).trans (one_smul (S.functions U) _)

end Supermanifold

end
