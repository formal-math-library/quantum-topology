import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Smooth.Basic

/-!
# Connections on projective modules

A derivation of an algebra lifts to its projective modules, and extends to its formally smooth
algebras.

## Main results

* `Module.Projective.exists_connection`: the lift to a projective module.
* `Algebra.FormallySmooth.exists_derivation`: the extension to a formally smooth algebra.
-/

/-- **Connections exist on projective modules**: a derivation lifts. -/
theorem Module.Projective.exists_connection {k B P : Type*} [CommRing k] [CommRing B] [Algebra k B]
    [AddCommGroup P] [Module k P] [Module B P] [IsScalarTower k B P] [Module.Projective B P]
    (D : Derivation k B B) :
    ∃ c : P →ₗ[k] P, ∀ (b : B) (x : P), c (b • x) = D b • x + b • c x := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 ‹Module.Projective B P›
  have h (b : B) (f : P →₀ B) : Finsupp.mapRange.linearMap D.toLinearMap (b • f) =
      D b • f + b • Finsupp.mapRange.linearMap D.toLinearMap f := by
    ext p
    simp [mul_comm, add_comm]
  refine ⟨(Finsupp.linearCombination B id).restrictScalars k ∘ₗ
    Finsupp.mapRange.linearMap D.toLinearMap ∘ₗ s.restrictScalars k, fun b x => ?_⟩
  have hx : Finsupp.linearCombination B id (s x) = x := congr($hs x)
  simp [h, hx]

open TrivSqZeroExt in
/-- Derivations extend to formally smooth algebras. -/
theorem Algebra.FormallySmooth.exists_derivation {k A B : Type*} [CommRing k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FormallySmooth A B] (D : Derivation k A B) :
    ∃ D' : Derivation k B B, ∀ a, D' (algebraMap A B a) = D a := by
  let φ : A →+* TrivSqZeroExt B B :=
    { toFun a := inl (algebraMap A B a) + inr (D a)
      map_one' := by simp
      map_mul' a b := by
        ext <;> simp [Algebra.smul_def, mul_comm]
      map_zero' := by simp
      map_add' a b := by
        ext <;> simp }
  let _ : Algebra A (TrivSqZeroExt B B) := φ.toAlgebra
  let g : TrivSqZeroExt B B →ₐ[A] B :=
    { toRingHom := (fstHom B B B).toRingHom
      commutes' := fun a => show (φ a).fst = _ by simp [φ] }
  have hg : Function.Surjective g := fun b => ⟨inl b, rfl⟩
  have hg' : IsNilpotent (RingHom.ker g) := ⟨2, kerIdeal_sq B B⟩
  let s : B →ₐ[A] TrivSqZeroExt B B := liftOfSurjective (.id A B) g hg hg'
  have hs (b : B) : (s b).fst = b := liftOfSurjective_apply (.id A B) g hg hg' b
  have hk (c : k) : (s (algebraMap k B c)).snd = 0 := by
    rw [IsScalarTower.algebraMap_apply k A B, s.commutes]
    change (φ _).snd = 0
    simp [φ]
  refine ⟨.mk' ⟨⟨fun b => (s b).snd, fun a b => by simp⟩, fun c b => ?_⟩ fun a b => ?_, fun a => ?_⟩
  · simp [Algebra.smul_def, hs, hk]
  · simp [hs, mul_comm]
  · change (s _).snd = _
    rw [s.commutes]
    change (φ a).snd = _
    simp [φ]
