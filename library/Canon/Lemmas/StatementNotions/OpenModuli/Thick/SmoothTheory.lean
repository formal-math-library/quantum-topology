/-
Orientations of families of surfaces along smooth isomorphisms.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.OrientationTheory
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Teichmuller

/-!
# Orientations along smooth isomorphisms

The orientations of a family of surfaces do not depend on the complex structures. So they are
carried along smooth isomorphisms.

## Main definitions

* `StatementNotions.OpenModuli.OrientationTheory.IsSmooth`: orientations are carried along smooth
  isomorphisms, do not change along isotopies, and there are two of them.
-/

universe u

open ChainFactorization
open scoped Manifold

namespace StatementNotions.OpenModuli

open SurfaceFamily

/-- Orientations are carried along smooth isomorphisms, do not change along isotopies, and there are
two of them. -/
structure OrientationTheory.IsSmooth {L : Type u} (T : OrientationTheory L) : Prop where
  exists_carries : ∀ {α β n} {X Y : SurfaceFamily α β n} {φ}, IsSmoothIso X Y φ → ∀ a : T.Or X,
    ∃ b : T.Or Y, T.Carries φ a b
  carries_trans : ∀ {α β n} {X Y Z : SurfaceFamily α β n} {φ ψ} {a : T.Or X} {b : T.Or Y}
    {c : T.Or Z}, IsSmoothIso X Y φ → IsSmoothIso Y Z ψ → T.Carries φ a b → T.Carries ψ b c →
      T.Carries (fun b => ψ b ∘ φ b) a c
  carries_symm : ∀ {α β n} {X Y : SurfaceFamily α β n} {φ ψ} {a : T.Or X} {b : T.Or Y},
    IsSmoothIso X Y φ → IsSmoothIso Y X ψ → (∀ b x, ψ b (φ b x) = x) → T.Carries φ a b →
      T.Carries ψ b a
  carries_comap : ∀ {α β m n} (θ : Fin (m + 1) → Fin (n + 1)) {X Y : SurfaceFamily α β n} {φ}
    {a : T.Or X} {b : T.Or Y}, IsSmoothIso X Y φ → T.Carries φ a b →
      T.Carries (fun b : ExtendedSimplex m => φ (ExtendedSimplex.map θ b)) (T.comap θ a)
        (T.comap θ b)
  carries_isotopy : ∀ {α β n} {Y : SurfaceFamily α β 0} (J : Y.Structures n)
    {φ : ExtendedSimplex n → isotopyGroup (𝓡∂ 2) Y.collars},
    (smoothIsotopyGroup (𝓡∂ 2) Y.collars).IsSimplex φ → ∀ a : T.Or (family J),
      T.Carries (fun b x => (φ b).1 x) a a
  eq_or_eq_neg : ∀ {α β n} {X : SurfaceFamily α β n} (a b : T.Or X), a = b ∨ a = T.neg b
  neg_ne : ∀ {α β n} {X : SurfaceFamily α β n} (a : T.Or X), T.neg a ≠ a
  nonempty : ∀ {α β n} (X : SurfaceFamily α β n), Nonempty (T.Or X)

namespace OrientationTheory.IsSmooth

variable {L : Type u} {T : OrientationTheory L} (hT : T.IsSmooth) {α β : OpenClosedBoundary L}
  {n : ℕ} {X Y : SurfaceFamily α β n} {φ : ExtendedSimplex n → X.carrier → Y.carrier}
  {a a' : T.Or X} {b b' : T.Or Y}

include hT

/-- The orientation to which another is carried is unique. -/
theorem eq_of_carries (h : IsSmoothIso X Y φ) (hb : T.Carries φ a b) (hb' : T.Carries φ a b') :
    b = b' := by
  let ψ : ExtendedSimplex n → Y.carrier → X.carrier := fun t =>
    (Equiv.ofBijective (φ t) ⟨h.injective t, h.surjective t⟩).symm
  have hψ : ∀ t x, ψ t (φ t x) = x := fun t =>
    (Equiv.ofBijective (φ t) ⟨h.injective t, h.surjective t⟩).symm_apply_apply
  have hψ' : ∀ t y, φ t (ψ t y) = y := fun t =>
    (Equiv.ofBijective (φ t) ⟨h.injective t, h.surjective t⟩).apply_symm_apply
  have := hT.carries_trans (h.symm hψ) h (hT.carries_symm h (h.symm hψ) hψ hb) hb'
  exact T.eq_of_carries ((funext₂ hψ' : (fun t => φ t ∘ ψ t) = fun _ x => x) ▸ this)

end OrientationTheory.IsSmooth

end StatementNotions.OpenModuli
