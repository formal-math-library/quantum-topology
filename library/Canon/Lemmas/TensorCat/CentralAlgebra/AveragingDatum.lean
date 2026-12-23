/-
The averaging datum of a fusion category in characteristic zero.
-/
import Canon.Lemmas.DrinfeldCenter.CharZeroSeparable
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.Dual.CenterCoendBraiding
import Canon.Lemmas.TensorCat.Dual.CenterCoendConstruction
import Canon.Lemmas.TensorCat.Dual.SemisimpleGenerator
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi

/-!
# The averaging datum of a fusion category in characteristic zero

The coend of `Z ↦ Z' ⊗ Z` has a counit to the unit object of the Drinfeld centre.  Over an
algebraically closed field of characteristic zero the centre of a fusion category is a fusion
category, so this epimorphism splits in it.

* `TensorCat.exists_averagingDatum_of_charZero`: the resulting averaging datum.
-/

open CategoryTheory MonoidalCategory Limits

universe w v u

namespace TensorCat

/-- **A fusion category in characteristic zero has an averaging datum**, additively presented:
the counit of the coend of `Z ↦ Z' ⊗ Z` has a section in the Drinfeld centre. -/
theorem exists_averagingDatum_of_charZero (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [hC : IsFusion k C] : ∃ D : AveragingDatum C, D.IsAdditivelyPresented := by
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  obtain ⟨rig⟩ := (inferInstance : IsMultitensor k C).rigid
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have h := IsMultifusion.isSeparable_of_charZero k C
  have : PerfectField k := h.1
  obtain ⟨g, hg, hsep⟩ := IsFiniteAbelian.exists_separable_generator k C
  obtain ⟨D₀, hD₀⟩ := DinaturalCoend.exists_of_separable_generator (k := k) g gᘁ hg hsep
  obtain ⟨D, hD⟩ := D₀.exists_centralCoend hD₀ (fun U => ⟨Uᘁ, ⟨inferInstance⟩⟩)
    fun U => ⟨ᘁU, ⟨inferInstance⟩⟩
  subst hD
  let X : DrinfeldCenter C := DrinfeldCenter.mk D.pt D.β
  let e : X ⟶ 𝟙_ (DrinfeldCenter C) := DrinfeldCenter.homMk D.ε fun U => D.ε_β U Uᘁ
  have hε : Epi D.ε := by
    refine ⟨fun {W} a b hab => ?_⟩
    have h2 : D.ι (𝟙_ C) (𝟙_ C) ≫ D.ε ≫ a = D.ι (𝟙_ C) (𝟙_ C) ≫ D.ε ≫ b := by
      rw [hab]
    rw [← Category.assoc, ← Category.assoc, D.ι_ε (𝟙_ C) (𝟙_ C)] at h2
    have : IsIso (ε_ (𝟙_ C) (𝟙_ C)) := by
      change IsIso (ρ_ (𝟙_ C)).hom
      infer_instance
    exact (cancel_epi _).1 h2
  have hepi : Epi ((DrinfeldCenter.forget C).map e) := hε
  have : Epi e := (DrinfeldCenter.forget C).epi_of_epi_map hepi
  have : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  obtain ⟨⟨σ, hσ⟩⟩ :=
    (IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k e).exists_splitEpi
  refine ⟨{ D with
    s := (DrinfeldCenter.forget C).map σ
    s_ε := congrArg (fun f => (DrinfeldCenter.forget C).map f) hσ
    s_β := fun U => ?_ }, hD₀⟩
  have h2 := DrinfeldCenter.halfBraiding_comm σ U
  rw [DrinfeldCenter.halfBraiding_unit, Iso.trans_hom, Iso.symm_hom] at h2
  exact h2.trans (Category.assoc _ _ _)

end TensorCat
