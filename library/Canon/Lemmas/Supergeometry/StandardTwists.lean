/-
The standard twists of dimension 0|1 as tensor powers.
-/
import Canon.Lemmas.Checks.Supergeometry.TwistPowers
import Canon.Supergeometry.EuclideanFieldTheory

/-!
# The standard twists are tensor powers

The source defines the twist `T^n` as the tensor power of `T^1` or of its dual `T^{-1}` with `|n|`
factors, and `T^0` is the constant twist.  The twists of dimension `0|1` in
`Supermanifold.EuclideanBordism.twist` have these properties: the products of their sections make
`T^{m+n}` the tensor product of `T^m` and `T^n`, and a section of `T^0` is a unit for the products.

## Main results

* `Supermanifold.EuclideanBordism.exists_products_twist`: the products and their unit.
-/

open TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold.EuclideanBordism

open OddFamily TwistSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (X : Type u) [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X]

/-- **The standard twists are the tensor powers of `T^1` and of its dual `T^{-1}`.**  On each
bordism sections of `T^m` and `T^n` have products, which make `T^{m+n}` the tensor product of `T^m`
and `T^n` as twists: they are natural in the morphisms of bordisms, and on a disjoint union they are
the products on the parts, up to the sign of the sections that pass each other.  The twist `T^0` is
constant: its sections are the multiples of one section on each bordism, natural and multiplicative
in disjoint unions, which is a unit for the products. -/
theorem exists_products_twist :
    ∃ (μ : ∀ {m n r : ℤ} (_ : m + n = r) {S : Supermanifold.{u}} (B : EuclideanBordism I X S),
        ModuleSheaf.Bilinear ((twist.power m).obj B) ((twist.power n).obj B)
          ((twist.power r).obj B))
      (e : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S),
        ((twist.power 0).obj B).sections ⊤),
      (∀ {m n r : ℤ} (h : m + n = r),
        (∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S), (μ h B).IsTensor) ∧
        (∀ {S S' : Supermanifold.{u}} {f : Supermanifold.Hom S' S} {B : EuclideanBordism I X S}
          {B' : EuclideanBordism I X S'} (i : EuclideanBordism.Hom f B' B) U x y,
          (twist i r).app U ((μ h B).app U x y) =
            (μ h B').app _ ((twist i m).app U x) ((twist i n).app U y)) ∧
        ∀ {S : Supermanifold.{u}} {B B₁ B₂ : EuclideanBordism I X S} (w : Union B₁ B₂ B) U
          x₁ x₂ y₁ y₂ p q, ((twist.power m).obj B₂).HasDegree x₂ p →
            ((twist.power n).obj B₁).HasDegree y₁ q →
          (μ h B).app U (((twist.power m).union w).app U x₁ x₂)
              (((twist.power n).union w).app U y₁ y₂) =
            (-1 : ℤ) ^ (p * q) • ((twist.power r).union w).app U
              ((μ h B₁).app U x₁ y₁) ((μ h B₂).app U x₂ y₂)) ∧
      (∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S),
        ((twist.power 0).obj B).IsFreeOn (e B) ∧ ∀ n U (x : ((twist.power n).obj B).sections U),
          (μ (zero_add n) B).app U (((twist.power 0).obj B).restrict le_top (e B)) x = x) ∧
      (∀ {S S' : Supermanifold.{u}} {f : Supermanifold.Hom S' S} {B : EuclideanBordism I X S}
        {B' : EuclideanBordism I X S'} (i : EuclideanBordism.Hom f B' B),
          (twist i 0).app ⊤ (e B) = e B') ∧
      ∀ {S : Supermanifold.{u}} {B B₁ B₂ : EuclideanBordism I X S} (w : Union B₁ B₂ B),
        ((twist.power 0).union w).app ⊤ (e B₁) (e B₂) = e B := by
  have key {S : Supermanifold.{u}} (B : EuclideanBordism I X S) :
      ∃ x : (B.twistSheaf 0 B.isProperMap).sections ⊤, ∀ {T : Supermanifold.{u}} {k : ℕ}
        (φ : B.Frame T k), (B.twistEquiv 0 B.isProperMap ⊤ x).coeff φ = 1 := by
    obtain ⟨x, hx⟩ := (B.twistEquiv 0 B.isProperMap ⊤).surjective (ofFunction .zero _ 1)
    exact ⟨x, fun φ => hx ▸ map_one (φ.base.pullTo le_rfl).toAlgHom⟩
  choose e he using @key
  have unit {n r : ℤ} (h : 0 + n = r) {S : Supermanifold.{u}} (B : EuclideanBordism I X S)
      {U : Opens S.space} (x : (B.twistSheaf n B.isProperMap).sections U) {T : Supermanifold.{u}}
      {k : ℕ} (φ : B.Frame T k) (hφ : φ.IsOver U) :
      (B.twistEquiv r B.isProperMap U ((h ▸ twistTensor B.isProperMap 0 n).app U
        ((B.twistSheaf 0 B.isProperMap).restrict le_top (e B)) x)).coeff φ hφ =
          (B.twistEquiv n B.isProperMap U x).coeff φ hφ := by
    subst h
    have hz : (B.twistEquiv 0 B.isProperMap U
        ((B.twistSheaf 0 B.isProperMap).restrict le_top (e B))).coeff φ hφ = 1 :=
      (congrArg (fun s => TwistSection.coeff s φ hφ) (twistEquiv_restrict _ _ _ _)).trans (he B φ)
    refine (congrArg (fun s => TwistSection.coeff s φ hφ) (twistEquiv_twistTensor _ _ _)).trans ?_
    simp [TwistSection.tensor, hz]
  refine ⟨fun {m n _} h _ B => h ▸ twistTensor B.isProperMap m n, e, ?_, fun B =>
    ⟨isFreeOn_of_coeff_eq_one _ (he B), fun n U x => (B.twistEquiv n B.isProperMap U).injective
      (TwistSection.ext fun φ hφ => unit (zero_add n) B x φ hφ)⟩, fun {_ _ _ B B'} i => ?_,
      fun {_ B B₁ B₂} w => ?_⟩
  · rintro m n _ rfl
    exact ⟨fun B => isTensor_twistTensor _ m n, fun i _ => twistMap_twistTensor _ _ i.existsUnique,
      fun w _ x₁ x₂ y₁ y₂ p q hx hy => mul_comm q p ▸
        twistTensor_twistMul _ _ _ w.isUnion.1 x₁ y₂ hx hy⟩
  · refine (B'.twistEquiv 0 B'.isProperMap _).injective (TwistSection.ext fun φ hφ => ?_)
    refine (congrArg (fun s => TwistSection.coeff s φ hφ)
      (twistEquiv_twistMap' _ _ i.existsUnique (e B))).trans ((he B _).trans (he B' φ).symm)
  · refine (B.twistEquiv 0 B.isProperMap _).injective (ext_of_union B₁.isProperMap B₂.isProperMap
      w.isUnion.1 fun φ₁ φ₂ φ h₁ h₂ h i₁ i₂ => ?_)
    refine (isProduct_twistMul _ _ _ 0 w.isUnion.1 _ _ φ₁ φ₂ φ h₁ h₂ h i₁ i₂).trans ?_
    simp [he]

end Supermanifold.EuclideanBordism

end
