import Canon.Lemmas.MainEquivalence.Punctured.Proofs.Homotopy
import Canon.Lemmas.MainEquivalence.TwoCharts.Homotopy

/-!
# Maps of crystals along a path

Let a path of an algebra lead from the identity to a map that factors through a smaller algebra. Two
crystals that the path does not move have no other maps than those seen on the smaller algebra.

## Main results

* `SatakeTheory.MainEquivalence.injective_algHomPullback_map_of_path`
-/

universe u

open CategoryTheory DerivedGeometry Polynomial SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {A A' B D : Type u} [CommRing A] [Algebra k A]
  [CommRing A'] [Algebra k A'] [CommRing B] [Algebra k B] [CommRing D] [Algebra k D]

/-- **Maps of crystals along a path**: if a path leads from the identity of an algebra to a map that
factors through another one, maps between crystals that the path does not move are seen on this
one. -/
theorem injective_algHomPullback_map_of_path {q : B →ₐ[k] D} {s : D →ₐ[k] B} {p : B →ₐ[k] B[X]}
    (h₀ : ∀ b, (p b).eval 0 = s (q b)) (h₁ : ∀ b, (p b).eval 1 = b) {f : A →ₐ[k] B}
    {f' : A' →ₐ[k] B} (hf : ∀ a, p (f a) = C (f a)) (hf' : ∀ a, p (f' a) = C (f' a))
    (K : AlgSheaves (deRhamSpec k) A) (J : AlgSheaves (deRhamSpec k) A') :
    Function.Injective ((algHomPullback (deRhamSpec k) q).map :
      ((algHomPullback (deRhamSpec k) f).obj K ⟶ (algHomPullback (deRhamSpec k) f').obj J) →
        _) := by
  let F {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) :=
    algHomPullback (deRhamSpec k) f
  let ι := IsScalarTower.toAlgHom k B B[X]
  let e (b : B) : B[X] →ₐ[k] B := (aeval b).restrictScalars k
  have hι (b : B) : F ι ⋙ F (e b) = 𝟭 _ :=
    algHomPullback_retraction _ (AlgHom.ext fun a => aeval_C b a)
  have he (b c : B) : e b (p c) = (p c).eval b := congrFun (coe_aeval_eq_eval b) _
  have hp {R : Type u} [CommRing R] [Algebra k R] {f : R →ₐ[k] B} (hf : ∀ a, p (f a) = C (f a)) :
      F f ⋙ F p = F f ⋙ F ι := algHomPullback_comm _ (AlgHom.ext hf)
  exact Functor.injective_map_of_homotopy (C := F ι) (P := F p) (I := F s) (E₀ := F (e 0))
    (E₁ := F (e 1)) (Functor.congr_obj (hp hf) K) (Functor.congr_obj (hp hf') J) (hι 0) (hι 1)
    (algHomPullback_comm _ (AlgHom.ext fun b => (he 0 b).trans (h₀ b)))
    (algHomPullback_retraction _ (AlgHom.ext fun b => (he 1 b).trans (h₁ b)))
    (bijective_algHomPullback_polynomial _ _).2

end SatakeTheory.MainEquivalence
