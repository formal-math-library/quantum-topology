/-
The ad-locally finite part of a quantum group is the image of Rosso's map.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.SlNLOperators
import Canon.QuantumGroup.QuantumDModule.LocallyFinitePart
import Canon.Lemmas.StatementNotions.JosephLetzter.EvenPart
import Canon.Lemmas.StatementNotions.JosephLetzter.Evenness
import Canon.Lemmas.StatementNotions.JosephLetzter.Injective

/-!
# The theorem of Joseph and Letzter

Let `t` be no root of unity. The ad-locally finite part of the quantum group of the weight lattice
of a Cartan datum of finite type is the image of Rosso's map
(`StatementNotions.toSubmodule_rossoImage`), which is injective. In particular this holds for every
standard ribbon structure on `U_t(sl_N)` with L-operators (`StatementNotions.exists_rossoEquiv`).
-/

universe u

open Hopf Hopf.RibbonCompletion QuantumGroup HopfAlgebra
open QuantumGroup.LatticeDatum (weightLattice)

namespace StatementNotions

/-- **The theorem of Joseph and Letzter.** The image of Rosso's map is the ad-locally finite
part. -/
theorem toSubmodule_rossoImage {I : Type} {C : CartanDatum I} {k : Type u} [Field k] {t : kˣ}
    {χ : (I → ℤ) → (I → ℤ) → kˣ} {𝓡 : RibbonCompletion k (Uq k t (weightLattice C))} [𝓡.LOperators]
    (h𝓡 : HasExtremeValues χ 𝓡) [Fintype I] [DecidableEq I]
    (hχ : Uq.IsTorusForm t (weightLattice C) χ) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → t ^ n ≠ 1) :
    Subalgebra.toSubmodule (rossoImage 𝓡) =
      adLocallyFinitePart k (Uq k t (weightLattice C)) := by
  refine le_antisymm rossoImage_le_adLocallyFinitePart fun x hx => ?_
  have h0 := eq_parityProj_of_forall fun w hw =>
    parityProj_eq_zero_of_mem_adLocallyFinitePart h𝓡 hχ hC hq hx hw
  obtain ⟨N, hN, hxN, hst⟩ := hx
  simp only [adjointAction_eq_hopfAdjoint] at hst
  exact mem_rossoImage_of_parityProj h𝓡 hχ hC hq hst hxN h0

/-- **Rosso's map is a bijection** of the matrix coefficients onto the locally finite part. -/
theorem exists_rossoEquiv {I : Type} {C : CartanDatum I} {k : Type u} [Field k] {t : kˣ}
    {χ : (I → ℤ) → (I → ℤ) → kˣ} {𝓡 : RibbonCompletion k (Uq k t (weightLattice C))}
    [l : 𝓡.LOperators] (h𝓡 : HasExtremeValues χ 𝓡) [Fintype I] [DecidableEq I]
    (hχ : Uq.IsTorusForm t (weightLattice C) χ) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → t ^ n ≠ 1) :
    ∃ e : 𝓡.coefficientSpace ≃ₗ[k] (locallyFinitePart k (Uq k t (weightLattice C))).1,
      ∀ V hV ω, (e (𝓡.coefficient V hV ω) : Uq k t (weightLattice C)) =
        entry _ ω (𝓡.monodromy V hV) := by
  obtain ⟨T, hT, hv⟩ := exists_injective_rossoMap hχ h𝓡 hC hq
  have hr : LinearMap.range T =
      Subalgebra.toSubmodule (locallyFinitePart k (Uq k t (weightLattice C))).1 := by
    refine Eq.trans ?_ (toSubmodule_rossoImage h𝓡 hχ hC hq)
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨f, rfl⟩
      obtain ⟨V, hV, ω, rfl⟩ := exists_coefficient f
      exact ⟨V, hV, ω, (hv V hV ω).symm⟩
    · rintro ⟨V, hV, ω, rfl⟩
      exact ⟨_, hv V hV ω⟩
  exact ⟨LinearEquiv.ofInjective T hT ≪≫ₗ LinearEquiv.ofEq _ _ hr, hv⟩

section SlN

variable {k : Type u} [Field k] {m : ℕ} {q : kˣ}

/-- A standard ribbon structure has the standard values on extreme vectors. -/
theorem hasExtremeValues_of_isStandard
    {𝓡 : RibbonCompletion k (Uq k (q ^ (m + 1)) (weightLattice (CartanDatum.typeA m)))}
    [l : 𝓡.LOperators] (h : SlN.IsStandard m q 𝓡) : HasExtremeValues (SlN.torusForm m q) 𝓡 where
  category_iff W := (h.1 W).trans (SlN.isTypeOne_iff W)
  lPlus_apply W hW x v hv hE := l.hasEnoughModules.ext_of_applyₗ fun Z hZ z => by
    refine (actOn_apply_tmul Z.ρ _ v z).symm.trans ?_
    rw [← rMatrix_eq 𝓡 W Z hW hZ]
    exact (h.2.1 W Z hW hZ v z).1 x ⟨(SlN.isWeightVector_iff W x v).mpr hv, hE⟩
  lMinus_apply W hW x v hv hF := l.hasEnoughModules.ext_of_applyₗ fun Z hZ z => by
    refine (actOn_apply_tmul Z.ρ _ v z).symm.trans ?_
    rw [← rMatrixSwap_eq 𝓡 W Z hW hZ]
    exact congrArg (TensorProduct.comm k Z.V W.V)
      ((h.2.1 Z W hZ hW z v).2 x ⟨(SlN.isWeightVector_iff W x v).mpr hv, hF⟩)

/-- Rosso's map is a bijection of the matrix coefficients onto the locally finite part, for every
standard ribbon structure on `U_t(sl_N)` with L-operators. -/
theorem exists_rossoEquiv_slN {𝓡 : RibbonCompletion k (SlN.Algebra m (q ^ (m + 1)))}
    [l : 𝓡.LOperators] (h : SlN.IsStandard m q 𝓡) (hgen : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) :
    ∃ e : 𝓡.coefficientSpace ≃ₗ[k] (locallyFinitePart k (SlN.Algebra m (q ^ (m + 1)))).1,
      ∀ V hV ω, (e (𝓡.coefficient V hV ω) : SlN.Algebra m (q ^ (m + 1))) =
        entry _ ω (𝓡.monodromy V hV) :=
  exists_rossoEquiv (l := l) (hasExtremeValues_of_isStandard (l := l) h)
    (SlN.isTorusForm_torusForm hgen) (CartanDatum.isFiniteType_typeA m) (SlN.pow_ne_one hgen)

end SlN

end StatementNotions
