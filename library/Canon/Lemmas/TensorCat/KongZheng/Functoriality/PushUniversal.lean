/-
Families between translates come from a morphism into the action of a universal central
object.
-/
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.PushFamily

/-!
# Pushing along a universal central object

Let `τ` be an action family of a central object `J` through which action families factor
uniquely.  Then a translate family is pushed from exactly one morphism `a ⟶ a' ⊙ᵣ J`
(`TensorCat.BalancedFunctor.exists_push_universal`, `push_universal_ext`).
-/

noncomputable section

namespace TensorCat.BalancedFunctor

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [MonoidalCategory B]
  [LeftRigidCategory B] [RightRigidCategory B]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
variable {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K]
variable {N₀ : Type u} [Category.{v} N₀] [MonoidalLeftAction B N₀] {g g' : N₀ ⥤ N}
  [g.LeftLinear B] [g'.LeftLinear B]
variable {T : BalancedFunctor k B M N K}
  (hT : ∀ (m m' : M) {n n' : N} (h : InternalHom B n n'),
    Function.Bijective (T.homMap (m := m) (m' := m') h))
  (ih : ∀ b b' : N, InternalHom B b b')
  {a a' : M} {Ω : B} {ω : a ⟶ a' ⊙ᵣ Ω} (hω : Corepresents ω) (L : ConjCoend Ω)
  {J : Center B} (τ : ∀ n, J.1 ⊙ₗ g.obj n ⟶ g'.obj n)

include hT ih hω in
omit [g.LeftLinear B] [g'.LeftLinear B] [MonoidalLeftAction B N₀] in
/-- A morphism into the action of `J` is determined by what it pushes, as soon as morphisms
into `J` are determined by their composites with `τ`. -/
theorem push_universal_ext
    (hinj : ∀ (φ φ' : L.center ⟶ J),
      (∀ n, φ.f ⊵ₗ g.obj n ≫ τ n = φ'.f ⊵ₗ g.obj n ≫ τ n) → φ = φ')
    {v v' : a ⟶ a' ⊙ᵣ J.1} (hv : ∀ Z n, T.push v (τ n) Z = T.push v' (τ n) Z) : v = v' := by
  have key : ∀ w : a ⟶ a' ⊙ᵣ J.1, ∃ φ : L.center ⟶ J,
      (ω ≫ a' ⊴ᵣ L.ι) ≫ a' ⊴ᵣ φ.f = w := by
    intro w
    obtain ⟨g₀, hg₀⟩ := (hω J.1).2 w
    refine ⟨L.lift J g₀, ?_⟩
    rw [Category.assoc, ← MonoidalRightAction.actionHomRight_comp, L.ι_lift]
    exact hg₀
  obtain ⟨φ, rfl⟩ := key v
  obtain ⟨φ', rfl⟩ := key v'
  rw [hinj φ φ' fun n => push_ext L hT hω (ih _ _) fun Z => ?_]
  rw [← push_hom, ← push_hom, hv]

include hT ih hω in
/-- A translate family is pushed from a morphism into the action of `J`, when the action
family that pushes to it factors through `τ`. -/
theorem exists_push_universal
    {H : ∀ (Z : B) (n : N₀), (T.functor.obj (a ⊙ᵣ Z)).obj (g.obj n) ⟶
      (T.functor.obj (a' ⊙ᵣ Z)).obj (g'.obj n)}
    (hH : T.IsTranslateFamily g g' a a' H)
    (hJ : ∀ t : ∀ n, L.T ⊙ₗ g.obj n ⟶ g'.obj n, IsActionFamily g g' L.center t →
      (∀ Z n, T.push (X := L.center) (ω ≫ a' ⊴ᵣ L.ι) (t n) Z = H Z n) →
      ∃ φ : L.center ⟶ J, ∀ n, φ.f ⊵ₗ g.obj n ≫ τ n = t n) :
    ∃ v : a ⟶ a' ⊙ᵣ J.1, ∀ Z n, T.push v (τ n) Z = H Z n := by
  obtain ⟨t, ht, hpush⟩ := exists_actionFamily L hT hω ih hH
  obtain ⟨φ, hφ⟩ := hJ t ht hpush
  exact ⟨(ω ≫ a' ⊴ᵣ L.ι) ≫ a' ⊴ᵣ φ.f, fun Z n => (T.push_hom _ φ (τ n) Z).trans
    ((congrArg (fun t => T.push (X := L.center) (ω ≫ a' ⊴ᵣ L.ι) t Z) (hφ n)).trans (hpush Z n))⟩

end TensorCat.BalancedFunctor
