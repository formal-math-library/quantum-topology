import Canon.AlgebraicGeometry.Variety.WeilDescent
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Basic

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial

namespace NT.Witnesses.AlgebraicGeometry.Variety.WeilDescent

section BaseChange

variable {Ω k : Type u} [Field Ω] [Field k] [Algebra k Ω] {X₀ : Scheme.{u}}

theorem spec_conj_comp_algebraMap (σ : Ω ≃ₐ[k] Ω) :
    Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k Ω)) =
      Spec.map (CommRingCat.ofHom (algebraMap k Ω)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun g => Spec.map (CommRingCat.ofHom g)) (RingHom.ext fun x => σ.commutes x)

/-- The canonical descent datum on `V = X₀ ×_k Ω` for a `k`-scheme `f₀ : X₀ ⟶ Spec k`:
`f_σ : ^σV = X₀ ×_k Ω ×_{Ω,σ} Ω ≅ X₀ ×_k Ω`, `((x, ω'), ω) ↦ (x, ω)`. -/
noncomputable def baseChangeDatum (f₀ : X₀ ⟶ Spec (.of k)) :
    Scheme.WeilDescentDatum k (pullback.snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
    where
  iso σ := pullbackLeftPullbackSndIso f₀ _ _ ≪≫ pullback.congrHom rfl
    (spec_conj_comp_algebraMap σ)
  iso_hom_comp σ := by simp [pullback.lift_snd]
  cocycle σ τ := by
    apply pullback.hom_ext
    · simp [Scheme.conjugateMulHom, pullback.lift_fst, pullback.lift_fst_assoc]
    · simp [Scheme.conjugateMulHom, pullback.lift_snd]

end BaseChange

/-- The structure morphism `𝔸¹_ℚ = Spec ℚ[X] ⟶ Spec ℚ`. -/
noncomputable def affineLineRat : Spec (.of ℚ[X]) ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X]))

/-- The affine line `𝔸¹_ℂ = 𝔸¹_ℚ ×_ℚ ℂ`, defined over `ℚ`, with its canonical descent datum
relative to `Aut(ℂ/ℚ)`: `f_σ : ^σ𝔸¹_ℂ ≅ 𝔸¹_ℂ`, under which `σ` acts on `𝔸¹(ℂ) = ℂ` by
`a ↦ σ(a)` (Milne, Introduction to Shimura varieties, Remark 14.2(b): the descent data of a
variety defined over `k`; there `Ω` is algebraically closed of characteristic zero, as `ℂ` is).
-/
noncomputable def affineLineComplexDatum :
    Scheme.WeilDescentDatum ℚ
      (pullback.snd affineLineRat (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ)))) :=
  baseChangeDatum affineLineRat

end NT.Witnesses.AlgebraicGeometry.Variety.WeilDescent
