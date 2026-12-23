/-
An averaging datum of a multifusion category in characteristic zero.
-/
import Canon.Lemmas.DrinfeldCenter.CharZeroSeparable
import Canon.Lemmas.TensorCat.Dual.CenterCoendBraiding
import Canon.Lemmas.TensorCat.Dual.CenterCoendConstruction
import Canon.Lemmas.TensorCat.Dual.SemisimpleGenerator

/-!
# Averaging in characteristic zero

In characteristic zero every morphism of the centre of a multifusion category is von Neumann
regular, so the counit of the central coend has a central section without recourse to an abelian
structure of the centre.

* `TensorCat.IsMultifusion.exists_averagingDatum_of_charZero`: a multifusion category in
  characteristic zero has an additively presented averaging datum.
-/

open CategoryTheory MonoidalCategory Limits

universe w v u

namespace TensorCat

/-- A multifusion category over a field of characteristic zero has an additively presented
averaging datum. -/
theorem IsMultifusion.exists_averagingDatum_of_charZero (k : Type w) [Field k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [hmf : IsMultifusion k C] : ∃ D : AveragingDatum C, D.IsAdditivelyPresented := by
  have hadd : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have hlin : MonoidalLinear k C := IsMultitensor.monoidalLinear
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  obtain ⟨rig⟩ := hmf.rigid
  obtain ⟨g, hg, hsep⟩ := IsFiniteAbelian.exists_separable_generator k C
  obtain ⟨D₀, hD₀⟩ := DinaturalCoend.exists_of_separable_generator (k := k) g gᘁ hg hsep
  obtain ⟨D₁, hD₁⟩ := D₀.exists_centralCoend hD₀ (fun U => ⟨Uᘁ, ⟨inferInstance⟩⟩)
    fun U => ⟨ᘁU, ⟨inferInstance⟩⟩
  subst hD₁
  -- the counit as a morphism of the centre, with a regular inverse
  let e : DrinfeldCenter.mk D₁.pt D₁.β ⟶ 𝟙_ (DrinfeldCenter C) :=
    DrinfeldCenter.homMk D₁.ε fun U => D₁.ε_β U Uᘁ
  obtain ⟨ψ, hψ⟩ := DrinfeldCenter.exists_comp_comp_eq_of_charZero k e
  let s : 𝟙_ C ⟶ D₁.pt := (DrinfeldCenter.forget C).map ψ
  have hreg : D₁.ε ≫ s ≫ D₁.ε = D₁.ε := congrArg (DrinfeldCenter.forget C).map hψ
  have hs : s ≫ D₁.ε = 𝟙 (𝟙_ C) := by
    have : IsIso (ε_ (𝟙_ C) (𝟙_ C)) := by
      change IsIso (ρ_ (𝟙_ C)).hom
      infer_instance
    rw [← cancel_epi (ε_ (𝟙_ C) (𝟙_ C)), Category.comp_id, ← D₁.ι_ε (𝟙_ C) (𝟙_ C),
      Category.assoc]
    exact congrArg (fun t => D₁.ι (𝟙_ C) (𝟙_ C) ≫ t) hreg
  refine ⟨{ D₁ with s := s, s_ε := hs, s_β := fun U => ?_ }, hD₀⟩
  have h2 := DrinfeldCenter.halfBraiding_comm ψ U
  rw [DrinfeldCenter.halfBraiding_unit, Iso.trans_hom, Iso.symm_hom] at h2
  exact h2.trans (Category.assoc _ _ _)

end TensorCat
