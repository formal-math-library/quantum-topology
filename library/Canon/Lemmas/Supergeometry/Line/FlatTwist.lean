import Canon.Lemmas.Supergeometry.FlatTensor
import Canon.Lemmas.Supergeometry.Line.BordismOver

/-!
# Locally constant twists

A twist can be given by super vector spaces: one for every bordism and every parameter, locally
constant in the parameter.

## Main definitions

* `Supermanifold.FlatTwist`: the data of these super vector spaces.
* `Supermanifold.FlatTwist.toLineTwist`: the twist over a manifold `X`.
-/

open TopologicalSpace Set Filter Topology
open scoped ContDiff TensorProduct

noncomputable section

universe u

namespace Supermanifold

open LineBordism

/-- A locally constant family of super vector spaces for every bordism, with the operations of a
twist. -/
structure FlatTwist where
  /-- The super vector spaces of a bordism. -/
  obj : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S}, LineBordism Y₀ Y₁ → LocalSystem S.space
  /-- The map of the super vector spaces along a map of bordisms. -/
  map : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {Y₀' Y₁' : LineObject S'}
    {Y₀ Y₁ : LineObject S} {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁}
    (φ : LineBordism.Map f B' B), φ.IsFibrewise → LocalSystem.Map f (obj B) (obj B')
  bijective_map : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {Y₀' Y₁' : LineObject S'}
    {Y₀ Y₁ : LineObject S} {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁}
    (φ : LineBordism.Map f B' B) (h : φ.IsFibrewise) t, Function.Bijective ((map φ h).app t)
  map_id : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S} {B : LineBordism Y₀ Y₁}
    (h : (Map.id B).IsFibrewise) s v, (map (.id B) h).app s v = v
  map_comp : ∀ {S'' S' S : Supermanifold.{u}} {g : Hom S'' S'} {f : Hom S' S}
    {Y₀'' Y₁'' : LineObject S''} {Y₀' Y₁' : LineObject S'} {Y₀ Y₁ : LineObject S}
    {B'' : LineBordism Y₀'' Y₁''} {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁}
    (φ : LineBordism.Map f B' B) (ψ : LineBordism.Map g B'' B') (hφ : φ.IsFibrewise)
    (hψ : ψ.IsFibrewise) (h : (φ.comp ψ).IsFibrewise) t v,
      (map (φ.comp ψ) h).app t v = (map ψ hψ).app t ((map φ hφ).app (g t) v)
  map_flip : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S} {B : LineBordism Y₀ Y₁}
    (h : B.flip.IsFibrewise) s v, (map B.flip h).app s v = (obj B).parity s v
  /-- The multiplication by gluing. -/
  glue : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ Y₂ : LineObject S} {B₁ : LineBordism Y₀ Y₁}
    {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂} {g₁ : Germ B₁.core B.core}
    {g₂ : Germ B₂.core B.core}, IsGluing g₁ g₂ → LocalSystem.Product (obj B₂) (obj B₁) (obj B)
  existsUnique_glue : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ Y₂ : LineObject S} {B₁ : LineBordism Y₀ Y₁}
    {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂} {g₁ : Germ B₁.core B.core}
    {g₂ : Germ B₂.core B.core} (g : IsGluing g₁ g₂) s (W : Type u) [AddCommGroup W] [Module ℝ W]
    (b : (obj B₂).fibre s →ₗ[ℝ] (obj B₁).fibre s →ₗ[ℝ] W),
    (∀ x a y, b ((glue B₂.isGluing_reflLeft).app s x a) y =
      b x ((glue B₁.isGluing_reflRight).app s a y)) →
        ∃! L : (obj B).fibre s →ₗ[ℝ] W, ∀ x y, L ((glue g).app s x y) = b x y
  glue_assoc : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ Y₂ Y₃ : LineObject S} {B₁ : LineBordism Y₀ Y₁}
    {B₂ : LineBordism Y₁ Y₂} {B₃ : LineBordism Y₂ Y₃} {B₁₂ : LineBordism Y₀ Y₂}
    {B₂₃ : LineBordism Y₁ Y₃} {B : LineBordism Y₀ Y₃} {a₁ : Germ B₁.core B₁₂.core}
    {a₂ : Germ B₂.core B₁₂.core} {b₁ : Germ B₁₂.core B.core} {b₂ : Germ B₃.core B.core}
    {c₁ : Germ B₂.core B₂₃.core} {c₂ : Germ B₃.core B₂₃.core} {d₁ : Germ B₁.core B.core}
    {d₂ : Germ B₂₃.core B.core} (a : IsGluing a₁ a₂) (b : IsGluing b₁ b₂) (c : IsGluing c₁ c₂)
    (d : IsGluing d₁ d₂), b₁.comp a₁ = d₁ → b₁.comp a₂ = d₂.comp c₁ → b₂ = d₂.comp c₂ → ∀ s x y z,
      (glue b).app s z ((glue a).app s y x) = (glue d).app s ((glue c).app s z y) x
  map_glue : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {Y₀' Y₁' Y₂' : LineObject S'}
    {Y₀ Y₁ Y₂ : LineObject S} {B₁' : LineBordism Y₀' Y₁'} {B₂' : LineBordism Y₁' Y₂'}
    {B' : LineBordism Y₀' Y₂'} {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂}
    {B : LineBordism Y₀ Y₂} {g₁' : Germ B₁'.core B'.core} {g₂' : Germ B₂'.core B'.core}
    {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core} (g' : IsGluing g₁' g₂')
    (g : IsGluing g₁ g₂) (φ₁ : LineBordism.Map f B₁' B₁) (φ₂ : LineBordism.Map f B₂' B₂)
    (φ : LineBordism.Map f B' B) (h₁ : φ₁.IsFibrewise) (h₂ : φ₂.IsFibrewise) (h : φ.IsFibrewise),
      φ.onFamily.comp g₁' = g₁.comp φ₁.onFamily → φ.onFamily.comp g₂' = g₂.comp φ₂.onFamily →
      ∀ t x y, (map φ h).app t ((glue g).app (f t) x y) =
        (glue g').app t ((map φ₂ h₂).app t x) ((map φ₁ h₁).app t y)
  /-- The unit of an object. -/
  one : ∀ {S : Supermanifold.{u}} (Y : LineObject S) s, (obj Y.refl).fibre s
  isFlat_one : ∀ {S : Supermanifold.{u}} (Y : LineObject S) s, ∀ᶠ s' in 𝓝 s,
    (obj Y.refl).transport s s' (one Y s) = one Y s'
  map_one : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {Y' : LineObject S'} {Y : LineObject S}
    (φ : LineBordism.Map f Y'.refl Y.refl) (h : φ.IsFibrewise) t,
      (map φ h).app t (one Y (f t)) = one Y' t
  one_glue : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁) s x,
    (glue B.isGluing_reflRight).app s (one Y₁ s) x = x
  glue_one : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁) s x,
    (glue B.isGluing_reflLeft).app s x (one Y₀ s) = x
  /-- The multiplication by disjoint union. -/
  union : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ Z₀ Z₁ W₀ W₁ : LineObject S} {B : LineBordism Y₀ Y₁}
    {C : LineBordism Z₀ Z₁} {D : LineBordism W₀ W₁} {φ : LineBordism.Map (.id S) B D}
    {ψ : LineBordism.Map (.id S) C D}, φ.IsUnion ψ → LocalSystem.Product (obj B) (obj C) (obj D)
  bijective_union : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ Z₀ Z₁ W₀ W₁ : LineObject S}
    {B : LineBordism Y₀ Y₁} {C : LineBordism Z₀ Z₁} {D : LineBordism W₀ W₁}
    {φ : LineBordism.Map (.id S) B D} {ψ : LineBordism.Map (.id S) C D} (w : φ.IsUnion ψ) s,
      Function.Bijective (TensorProduct.lift ((union w).app s))
  union_comm : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ Z₀ Z₁ W₀ W₁ : LineObject S}
    {B : LineBordism Y₀ Y₁} {C : LineBordism Z₀ Z₁} {D : LineBordism W₀ W₁}
    {φ : LineBordism.Map (.id S) B D} {ψ : LineBordism.Map (.id S) C D} (w : φ.IsUnion ψ)
    (w' : ψ.IsUnion φ) s x y p q, (obj B).parity s x = (-1 : ℤ) ^ p • x →
      (obj C).parity s y = (-1 : ℤ) ^ q • y →
        (union w).app s x y = (-1 : ℤ) ^ (p * q) • (union w').app s y x
  union_assoc : ∀ {S : Supermanifold.{u}} {A₁ C₁ A₂ C₂ A₃ C₃ A₁₂ C₁₂ A₂₃ C₂₃ A C : LineObject S}
    {B₁ : LineBordism A₁ C₁} {B₂ : LineBordism A₂ C₂} {B₃ : LineBordism A₃ C₃}
    {B₁₂ : LineBordism A₁₂ C₁₂} {B₂₃ : LineBordism A₂₃ C₂₃} {B : LineBordism A C}
    {a₁ : LineBordism.Map (.id S) B₁ B₁₂} {a₂ : LineBordism.Map (.id S) B₂ B₁₂}
    {b₁ : LineBordism.Map (.id S) B₁₂ B} {b₂ : LineBordism.Map (.id S) B₃ B}
    {c₁ : LineBordism.Map (.id S) B₂ B₂₃} {c₂ : LineBordism.Map (.id S) B₃ B₂₃}
    {d₁ : LineBordism.Map (.id S) B₁ B} {d₂ : LineBordism.Map (.id S) B₂₃ B}
    (a : a₁.IsUnion a₂) (b : b₁.IsUnion b₂) (c : c₁.IsUnion c₂) (d : d₁.IsUnion d₂),
      b₁.comp a₁ = d₁ → b₁.comp a₂ = d₂.comp c₁ → b₂ = d₂.comp c₂ → ∀ s x y z,
      (union b).app s ((union a).app s x y) z = (union d).app s x ((union c).app s y z)
  map_union : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {Y₀' Y₁' Z₀' Z₁' W₀' W₁' : LineObject S'}
    {Y₀ Y₁ Z₀ Z₁ W₀ W₁ : LineObject S} {B' : LineBordism Y₀' Y₁'} {C' : LineBordism Z₀' Z₁'}
    {D' : LineBordism W₀' W₁'} {B : LineBordism Y₀ Y₁} {C : LineBordism Z₀ Z₁}
    {D : LineBordism W₀ W₁} {w₁' : LineBordism.Map (.id S') B' D'}
    {w₂' : LineBordism.Map (.id S') C' D'} {w₁ : LineBordism.Map (.id S) B D}
    {w₂ : LineBordism.Map (.id S) C D} (w' : w₁'.IsUnion w₂') (w : w₁.IsUnion w₂)
    (φ : LineBordism.Map f B' B) (ψ : LineBordism.Map f C' C) (χ : LineBordism.Map f D' D)
    (hφ : φ.IsFibrewise) (hψ : ψ.IsFibrewise) (hχ : χ.IsFibrewise),
      χ.comp w₁' = w₁.comp φ → χ.comp w₂' = w₂.comp ψ → ∀ t x y,
        (map χ hχ).app t ((union w).app (f t) x y) =
          (union w').app t ((map φ hφ).app t x) ((map ψ hψ).app t y)
  glue_union : ∀ {S : Supermanifold.{u}} {A₀ A₁ A₂ C₀ C₁ C₂ D₀ D₁ D₂ : LineObject S}
    {B₁ : LineBordism A₀ A₁} {B₂ : LineBordism A₁ A₂} {B : LineBordism A₀ A₂}
    {C₁' : LineBordism C₀ C₁} {C₂' : LineBordism C₁ C₂} {C : LineBordism C₀ C₂}
    {D₁' : LineBordism D₀ D₁} {D₂' : LineBordism D₁ D₂} {D : LineBordism D₀ D₂}
    {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core} {h₁ : Germ C₁'.core C.core}
    {h₂ : Germ C₂'.core C.core} {k₁ : Germ D₁'.core D.core} {k₂ : Germ D₂'.core D.core}
    {a₁ : LineBordism.Map (.id S) B₁ D₁'} {b₁ : LineBordism.Map (.id S) C₁' D₁'}
    {a₂ : LineBordism.Map (.id S) B₂ D₂'} {b₂ : LineBordism.Map (.id S) C₂' D₂'}
    {a : LineBordism.Map (.id S) B D} {b : LineBordism.Map (.id S) C D}
    (g : IsGluing g₁ g₂) (h : IsGluing h₁ h₂) (k : IsGluing k₁ k₂) (w₁ : a₁.IsUnion b₁)
    (w₂ : a₂.IsUnion b₂) (w : a.IsUnion b),
    a.onFamily.comp g₁ = k₁.comp a₁.onFamily → a.onFamily.comp g₂ = k₂.comp a₂.onFamily →
    b.onFamily.comp h₁ = k₁.comp b₁.onFamily → b.onFamily.comp h₂ = k₂.comp b₂.onFamily →
      ∀ s x₁ y₁ x₂ y₂ p q, (obj B₁).parity s x₁ = (-1 : ℤ) ^ p • x₁ →
        (obj C₂').parity s y₂ = (-1 : ℤ) ^ q • y₂ →
        (glue k).app s ((union w₂).app s x₂ y₂) ((union w₁).app s x₁ y₁) = (-1 : ℤ) ^ (p * q) •
          (union w).app s ((glue g).app s x₂ x₁) ((glue h).app s y₂ y₁)
  existsUnique_smul_one : ∀ {S : Supermanifold.{u}} (Y : LineObject S), IsEmpty Y.core.space →
    ∀ s v, ∃! c : ℝ, c • one Y s = v
  one_union : ∀ {S : Supermanifold.{u}} {Y Y₀ Y₁ Z₀ Z₁ : LineObject S} {B : LineBordism Y₀ Y₁}
    {C : LineBordism Z₀ Z₁} {a : LineBordism.Map (.id S) Y.refl C} {φ : LineBordism.Map (.id S) B C}
    (w : a.IsUnion φ) (h : φ.IsFibrewise), IsEmpty Y.core.space → ∀ s x,
      (map φ h).app s ((union w).app s (one Y s) x) = x

namespace FlatTwist

variable (T : FlatTwist.{u})

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

theorem parity_one {S : Supermanifold.{u}} (Y : LineObject S) (s : S.space) :
    (T.obj Y.refl).parity s (T.one Y s) = T.one Y s :=
  (T.map_flip (isFibrewise_flip _) s _).symm.trans (T.map_one _ _ _)

theorem isFlat_one_on {S : Supermanifold.{u}} (Y : LineObject S) (U : Opens S.space) :
    (T.obj Y.refl).IsFlat fun s : U => T.one Y s.1 :=
  fun s => (T.isFlat_one Y s.1).mono fun _ h _ => h

/-- The vectors of an object may be moved from one factor to the other. -/
theorem glue_balanced {S : Supermanifold.{u}} {Y₀ Y₁ Y₂ : LineObject S} {B₁ : LineBordism Y₀ Y₁}
    {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂} {g₁ : Germ B₁.core B.core}
    {g₂ : Germ B₂.core B.core} (g : IsGluing g₁ g₂) (s : S.space) x a y :
    (T.glue g).app s ((T.glue B₂.isGluing_reflLeft).app s x a) y =
      (T.glue g).app s x ((T.glue B₁.isGluing_reflRight).app s a y) :=
  (T.glue_assoc B₁.isGluing_reflRight g B₂.isGluing_reflLeft g g₁.comp_id
    ((Germ.comp_assoc _ _ _).symm.trans ((congrArg (Germ.comp · _) g.2.1.2.2).trans
      (Germ.comp_assoc _ _ _))) g₂.comp_id.symm s y a x).symm

/-- The twist over a manifold. -/
def toLineTwist (I : ModelWithCorners ℝ E H) [I.Boundaryless] (X : Type u) [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X] :
    LineTwist I X where
  obj B := (T.obj B.toLineBordism).sheaf
  map φ := (T.map φ.toMap φ.isFibrewise).onSections
  isPullback_map φ := LocalSystem.Map.isPullback_onSections (T.bijective_map _ _)
  map_id := by
    rintro S A₀ A₁ B ⟨φ, hφ, hφ'⟩ rfl U x
    exact LocalSystem.Map.pullback_eq_self (T.map_id hφ) x
  map_comp := by
    rintro S'' S' S g f _ _ _ _ _ _ B'' B' B φ ψ ⟨χ, hχ, hχ'⟩ rfl U x
    exact LocalSystem.Map.pullback_pullback (T.map_comp _ _ φ.isFibrewise ψ.isFibrewise hχ) x
  map_flip := by
    rintro S A₀ A₁ B ⟨φ, hφ, hφ'⟩ rfl U x
    exact LocalSystem.Map.pullback_eq_parity (T.map_flip hφ) x
  glue g := (T.glue g.isGluing).onSections
  isTensorOver_glue g r l hr hl := by
    obtain rfl := Over.Gluing.eq_reflLeft hr
    obtain rfl := Over.Gluing.eq_reflRight hl
    exact LocalSystem.Product.isTensorOver_onSections (T.glue_balanced g.isGluing)
      (T.existsUnique_glue g.isGluing)
  glue_assoc g₁₂ g g₂₃ g' h h' h'' U x y z := (LocalSystem.Product.mul_assoc (fun s v w u =>
    (T.glue_assoc g₁₂.isGluing g.isGluing g₂₃.isGluing g'.isGluing
      h h' h'' s u w v).symm) _ _ _).symm
  map_glue g' g φ₁ φ₂ φ h h' U x y := LocalSystem.Map.pullback_mul
    (T.map_glue g'.isGluing g.isGluing φ₁.toMap φ₂.toMap φ.toMap φ₁.isFibrewise φ₂.isFibrewise
      φ.isFibrewise h h') x y
  one A := (T.isFlat_one_on A.1 ⊤).toSection
  map_one φ := (LocalSystem.Map.pullback_toSection _ _).trans
    (Subtype.ext (funext fun t => congrArg (1 ⊗ₜ ·) (T.map_one φ.toMap φ.isFibrewise t.1)))
  one_glue {S} A₀ A₁ B g h U x := by
    obtain rfl := Over.Gluing.eq_reflRight h
    exact LocalSystem.Product.one_mul (T.isFlat_one_on A₁.1 U) (fun s => T.parity_one _ _)
      (fun s => T.one_glue _ s.1) x
  glue_one {S} A₀ A₁ B g h U x := by
    obtain rfl := Over.Gluing.eq_reflLeft h
    exact LocalSystem.Product.mul_one (T.isFlat_one_on A₀.1 U) (fun s => T.glue_one _ s.1) x
  union w := (T.union w.isUnion).onSections
  isTensor_union w := LocalSystem.Product.isTensor_onSections (T.bijective_union w.isUnion)
  union_comm := by
    rintro S _ _ _ _ _ _ B C D ⟨a, b, w, _, _⟩ ⟨a', b', w', _, _⟩ rfl rfl U x y p q hx hy
    exact LocalSystem.Product.mul_comm (T.union_comm w w') hx hy
  union_assoc w₁₂ w w₂₃ w' h h' h'' U x y z := LocalSystem.Product.mul_assoc
    (T.union_assoc w₁₂.isUnion w.isUnion w₂₃.isUnion w'.isUnion h h' h'') _ _ _
  map_union w' w φ ψ χ h h' U x y := LocalSystem.Map.pullback_mul (T.map_union w'.isUnion w.isUnion
    φ.toMap ψ.toMap χ.toMap φ.isFibrewise ψ.isFibrewise χ.isFibrewise h h') x y
  glue_union g g' k w₁ w₂ w h₁ h₂ h₃ h₄ U x₁ y₁ x₂ y₂ p q hx hy :=
    LocalSystem.Product.mul_mul_mul_comm (T.glue_union g.isGluing g'.isGluing k.isGluing
      w₁.isUnion w₂.isUnion w.isUnion h₁ h₂ h₃ h₄) hx hy y₁ x₂
  isFreeOn_one A hA := LocalSystem.isFreeOn_toSection _ fun s => T.existsUnique_smul_one A.1 hA s.1
  one_union := by
    rintro S A _ _ _ _ B C ⟨a, b, w, _, _⟩ ⟨φ, hφ, hφ'⟩ hA rfl U x
    exact LocalSystem.Product.pullback_one_mul (T.isFlat_one_on A.1 U) (fun s => T.parity_one _ _)
      (fun s => T.one_union w hφ hA s.1) x

end FlatTwist

end Supermanifold

end
