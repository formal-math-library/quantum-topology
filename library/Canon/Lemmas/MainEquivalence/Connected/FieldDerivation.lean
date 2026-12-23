/-
Derivations along a map to a field of characteristic zero.
-/
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Smooth.Field

/-!
# Derivations along a map to a field

A derivation along a map from a ring to a field of characteristic zero comes from a derivation of
the field if it kills the kernel.

## Main result

* `exists_derivation_of_ker`
-/

open Module TensorProduct

/-- A derivation along a map to a field that kills the kernel extends to the field. -/
theorem exists_derivation_of_ker {k R K : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R]
    [Field K] [Algebra k K] {f : R →ₐ[k] K} {δ : R →ₗ[k] K}
    (hδ : ∀ a b, δ (a * b) = f a * δ b + f b * δ a) (h : ∀ a, f a = 0 → δ a = 0) :
    ∃ D : Derivation k K K, ∀ a, D (f a) = δ a := by
  -- the field is formally smooth over the image
  let L := FractionRing f.range
  let _ : Algebra L K := FractionRing.liftAlgebra f.range K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' L K
  have := hx.isAlgebraic_field
  have : Algebra.FormallySmooth L K := .of_algebraicIndependent_of_isSeparable hx.1
  have : Algebra.FormallySmooth f.range L := .of_isLocalization (nonZeroDivisors _)
  have : Algebra.FormallySmooth f.range K := .comp _ L _
  -- the derivation of the image
  have hex (b : f.range) : ∃ a, f a = b := b.2
  choose g hg using hex
  have hg' {a b} (hab : f a = f b) : δ a = δ b := by
    rw [← sub_eq_zero, ← map_sub]
    exact h _ (by rw [map_sub, hab, sub_self])
  let d : Derivation k f.range K := .mk'
    { toFun := fun b ↦ δ (g b)
      map_add' := fun b c ↦ by rw [← map_add]; exact hg' (by simp [hg])
      map_smul' := fun r b ↦ by rw [← map_smul]; exact hg' (by simp [hg]) }
    fun b c ↦ (hg' (b := g b * g c) (by simp [hg])).trans (by simp [hδ, hg, Algebra.smul_def])
  have hinj : Function.Injective (KaehlerDifferential.mapBaseChange k f.range K) := by
    refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
    obtain ⟨z, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k f.range K y).1 hy
    rw [Subsingleton.elim z 0, map_zero]
  obtain ⟨l, hl⟩ := (KaehlerDifferential.mapBaseChange k f.range K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  refine ⟨((d.liftKaehlerDifferential.liftBaseChange K) ∘ₗ l).compDer (KaehlerDifferential.D k K),
    fun a ↦ ?_⟩
  have h₁ := LinearMap.congr_fun hl (1 ⊗ₜ KaehlerDifferential.D k f.range ⟨f a, a, rfl⟩)
  rw [LinearMap.comp_apply, KaehlerDifferential.mapBaseChange_tmul, one_smul,
    KaehlerDifferential.map_D] at h₁
  refine (congrArg (d.liftKaehlerDifferential.liftBaseChange K) h₁).trans ?_
  simp only [LinearMap.id_apply, LinearMap.liftBaseChange_tmul, one_smul,
    Derivation.liftKaehlerDifferential_comp_D]
  exact hg' (hg _)
