import Canon.Other.Proofs.LinkHomology.Khovanov.Homology
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-!
# Rational Khovanov homology

Khovanov homology over `ℚ` is the localisation of integral Khovanov homology at the non-zero
integers: denominators can be cleared in cycles and in preimages of boundaries. So it is the
rationalisation `ℚ ⊗[ℤ] H`.
-/

noncomputable section

namespace Canon.LinkHomology

open scoped TensorProduct nonZeroDivisors

variable (D : LinkDiagram)

/-- An integral chain as a rational one. -/
def castChain :
    (KhovanovGenerator D.toUnorientedDiagram → ℤ) →ₗ[ℤ]
      (KhovanovGenerator D.toUnorientedDiagram → ℚ) :=
  (Algebra.linearMap ℤ ℚ).compLeft _

variable {D}

lemma castChain_apply (v : KhovanovGenerator D.toUnorientedDiagram → ℤ)
    (g : KhovanovGenerator D.toUnorientedDiagram) : castChain D v g = v g :=
  rfl

lemma castChain_injective : Function.Injective (castChain D) := fun _ _ h =>
  funext fun g => Int.cast_injective (congrFun h g)

lemma cast_edgeCoeff {R : Type*} [CommRing R] (a : Fin D.numCrossings)
    (g g' : KhovanovGenerator D.toUnorientedDiagram) :
    ((KhovanovGenerator.edgeCoeff (0 : ℤ) 0 a g g' : ℤ) : R) =
      KhovanovGenerator.edgeCoeff (0 : R) 0 a g g' := by
  have hm : ∀ p q r, ((frobeniusMul (0 : ℤ) 0 p q r : ℤ) : R) = frobeniusMul (0 : R) 0 p q r :=
    fun p q r => by cases p <;> cases q <;> cases r <;> simp [frobeniusMul]
  have hc : ∀ p q r, ((frobeniusComul (0 : ℤ) 0 p q r : ℤ) : R) = frobeniusComul (0 : R) 0 p q r :=
    fun p q r => by cases p <;> cases q <;> cases r <;> simp [frobeniusComul]
  simp only [KhovanovGenerator.edgeCoeff]
  split_ifs <;> simp [hm, hc]

lemma khovanovDifferential_castChain (v : KhovanovGenerator D.toUnorientedDiagram → ℤ) :
    khovanovDifferential ℚ D (castChain D v) = castChain D (khovanovDifferential ℤ D v) := by
  funext g'
  simp only [khovanovDifferential, bracketDifferential, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Matrix.of_apply, castChain_apply, Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun g _ => congrArg (· * _) ?_
  simp only [KhovanovGenerator.differentialCoeff, Int.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split <;> simp [cast_edgeCoeff]

lemma castChain_mem_khovanovChains {i j : ℤ} {v : KhovanovGenerator D.toUnorientedDiagram → ℤ} :
    castChain D v ∈ khovanovChains ℚ D i j ↔ v ∈ khovanovChains ℤ D i j :=
  forall₂_congr fun g _ => by rw [castChain_apply, Int.cast_eq_zero]

/-- Denominators can be cleared in a rational chain. -/
lemma exists_smul_eq_castChain {i j : ℤ} {w : KhovanovGenerator D.toUnorientedDiagram → ℚ}
    (hw : w ∈ khovanovChains ℚ D i j) :
    ∃ N : ℤ⁰, ∃ v ∈ khovanovChains ℤ D i j, castChain D v = (N : ℤ) • w := by
  obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰ w
  choose v hv using hN
  have h : castChain D v = (N : ℤ) • w := funext fun g => by
    rw [castChain_apply, ← eq_intCast (algebraMap ℤ ℚ), hv, Pi.smul_apply]
  exact ⟨N, v, castChain_mem_khovanovChains.1 (h ▸ zsmul_mem hw _), h⟩

variable (D) (i j : ℤ)

/-- An integral cycle as a rational one. -/
def castCycle : khovanovCycles ℤ D i j →ₗ[ℤ] khovanovCycles ℚ D i j where
  toFun z := ⟨castChain D z, castChain_mem_khovanovChains.2 z.2.1, by
    have h : khovanovDifferential ℤ D z = 0 := z.2.2
    show khovanovDifferential ℚ D _ = 0
    rw [khovanovDifferential_castChain, h, map_zero]⟩
  map_add' z z' := Subtype.ext (map_add (castChain D) _ _)
  map_smul' c z := Subtype.ext (map_smul (castChain D) c _)

/-- The map from integral to rational Khovanov homology. -/
def castHomology : khovanovHomology ℤ D i j →ₗ[ℤ] khovanovHomology ℚ D i j :=
  ((khovanovBoundaries ℤ D i j).comap (khovanovCycles ℤ D i j).subtype).liftQ
    ((Submodule.mkQ _).restrictScalars ℤ ∘ₗ castCycle D i j) fun z hz => by
      obtain ⟨v, hv, hvz⟩ := hz
      refine (Submodule.Quotient.mk_eq_zero _).2
        ⟨castChain D v, castChain_mem_khovanovChains.2 hv, ?_⟩
      rw [khovanovDifferential_castChain, hvz]
      rfl

instance : IsLocalizedModule ℤ⁰ (castHomology D i j) where
  map_units N := by
    have hN : ((N : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero N)
    refine (Module.End.isUnit_iff _).2 ⟨fun x y h => ?_, fun x => ⟨((N : ℤ) : ℚ)⁻¹ • x, ?_⟩⟩
    · have h' : ((N : ℤ) : ℚ) • x = ((N : ℤ) : ℚ) • y := by
        rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
        exact h
      simpa [smul_smul, hN] using congrArg (((N : ℤ) : ℚ)⁻¹ • ·) h'
    · show (N : ℤ) • _ = x
      rw [← Int.cast_smul_eq_zsmul ℚ, Module.End.one_apply, smul_smul, mul_inv_cancel₀ hN, one_smul]
  surj y := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨N, v, hv, hvz⟩ := exists_smul_eq_castChain z.2.1
    have hd : khovanovDifferential ℤ D v = 0 := castChain_injective (by
      rw [← khovanovDifferential_castChain, hvz, map_zsmul,
        show khovanovDifferential ℚ D z.1 = 0 from z.2.2, smul_zero, map_zero])
    refine ⟨⟨Submodule.Quotient.mk ⟨v, hv, hd⟩, N⟩, ?_⟩
    show (N : ℤ) • (Submodule.Quotient.mk z : khovanovHomology ℚ D i j) =
      Submodule.Quotient.mk (castCycle D i j ⟨v, hv, hd⟩)
    rw [← Submodule.Quotient.mk_smul]
    exact congrArg _ (Subtype.ext hvz.symm)
  exists_of_eq {x y} h := by
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (x - y)
    have h0 : castHomology D i j (Submodule.Quotient.mk z) = 0 := by
      rw [hz, map_sub, h, sub_self]
    obtain ⟨u, hu, huz⟩ := (Submodule.Quotient.mk_eq_zero _).1
      (show (Submodule.Quotient.mk (castCycle D i j z) : khovanovHomology ℚ D i j) = 0 from h0)
    obtain ⟨N, v, hv, hvu⟩ := exists_smul_eq_castChain hu
    have hdv : khovanovDifferential ℤ D v = (N : ℤ) • z.1 := castChain_injective (by
      rw [← khovanovDifferential_castChain, hvu, map_zsmul, huz, map_zsmul]
      rfl)
    refine ⟨N, sub_eq_zero.1 ?_⟩
    show (N : ℤ) • x - (N : ℤ) • y = 0
    rw [← smul_sub, ← hz, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact ⟨v, hv, hdv⟩

/-- Khovanov homology over `ℚ` is the rationalisation of integral Khovanov homology. -/
theorem nonempty_khovanovHomology_rat_equiv :
    Nonempty (khovanovHomology ℚ D i j ≃ₗ[ℚ] ℚ ⊗[ℤ] khovanovHomology ℤ D i j) :=
  ⟨((isLocalizedModule_iff_isBaseChange ℤ⁰ ℚ (castHomology D i j)).1 inferInstance).equiv.symm⟩

end Canon.LinkHomology
