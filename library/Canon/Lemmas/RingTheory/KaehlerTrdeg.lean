import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Differentials and transcendence degree

For a finitely generated field extension of a perfect field the dimension of the space of
differentials is the transcendence degree.
-/

open TensorProduct KaehlerDifferential

universe u

variable (k : Type u) {K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K]
  [Algebra.EssFiniteType k K]

/-- A basis of the differentials of a finitely generated extension of a perfect field has as many
elements as a transcendence basis. -/
theorem Algebra.trdeg_eq_of_kaehlerBasis {n : ℕ} (b : Module.Basis (Fin n) K Ω[K⁄k]) :
    Algebra.trdeg k K = n := by
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  let F := IntermediateField.adjoin k (Set.range ((↑) : s → K))
  let e : FractionRing (MvPolynomial s k) ≃ₐ[k] F := hs.1.aevalEquivField
  let L := FractionRing (MvPolynomial s k)
  let _ : Algebra L K := (F.val.comp e.toAlgHom).toAlgebra
  have : IsScalarTower k L K := .of_algHom (F.val.comp e.toAlgHom)
  have : Algebra.IsSeparable F K := by
    convert! hsep <;> simp
  have : Algebra.IsSeparable L K :=
    Algebra.IsSeparable.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl K) (by
      ext x
      show ((e (e.symm x) : F) : K) = _
      rw [e.apply_symm_apply]
      rfl)
  have : Algebra.FormallyEtale L K := Algebra.FormallyEtale.of_isSeparable L K
  let bL : Module.Basis s L Ω[L⁄k] :=
    (mvPolynomialBasis k s).ofIsLocalizedModule L (nonZeroDivisors (MvPolynomial s k))
      (map k k (MvPolynomial s k) L)
  let bK : Module.Basis s K Ω[K⁄k] :=
    (bL.baseChange K).map (tensorKaehlerEquivOfFormallyEtale k L K)
  rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_fintype,
    ← Fintype.card_congr (b.indexEquiv bK), Fintype.card_fin]
