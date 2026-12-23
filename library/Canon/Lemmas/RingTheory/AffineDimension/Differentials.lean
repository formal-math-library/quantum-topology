import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Canon.Lemmas.RingTheory.KaehlerTrdeg
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Bounding dimensions by differentials

In characteristic zero the dimension of an affine domain is the rank of its differentials at the
generic point.  So if the differentials of a domain `B` over an affine domain `A` are spanned by
those of `A` and of `m` elements, and those of `n` elements of `A` are independent combinations
of the latter, the dimension of `B` exceeds that of `A` by at most `m - n`.

## Main results

* `Algebra.FiniteType.natCast_finrank_kaehlerDifferential`: the dimension is the generic rank.
* `Algebra.FiniteType.ringKrullDim_add_le_of_span_kaehler`: the bound.
-/

open KaehlerDifferential Module

universe u

namespace Algebra.FiniteType

variable (k : Type u) [Field k] [CharZero k] {A B : Type u} [CommRing A] [IsDomain A]
  [Algebra k A] [Algebra.FiniteType k A] [CommRing B] [IsDomain B] [Algebra k B]
  [Algebra.FiniteType k B]

/-- The dimension of an affine domain is the rank of the differentials of its fraction field. -/
theorem natCast_finrank_kaehlerDifferential :
    ringKrullDim A = finrank (FractionRing A) Ω[FractionRing A⁄k] := by
  let L := FractionRing A
  have : Algebra.EssFiniteType A L := .of_isLocalization L (nonZeroDivisors A)
  have : Algebra.EssFiniteType k L := .comp k A L
  have : Algebra.IsAlgebraic A L := IsLocalization.isAlgebraic L (nonZeroDivisors A)
  have : FaithfulSMul k A := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  refine ringKrullDim_eq_of_trdeg_eq k ?_
  rw [← Algebra.trdeg_eq_of_kaehlerBasis k (Module.finBasis L Ω[L⁄k]),
    ← trdeg_add_eq k A (A := L), trdeg_eq_zero (R := A), add_zero]

variable [Algebra A B] [IsScalarTower k A B] [FaithfulSMul A B]

/-- If the differentials of `B` are spanned by those of `A` and of `m` elements, among whose
combinations are `n` independent ones coming from `A`, then `dim B + n ≤ dim A + m`. -/
theorem ringKrullDim_add_le_of_span_kaehler {m n e : ℕ} (hA : ringKrullDim A ≤ e)
    (w : Fin m → B) (z : Fin n → A) (c : Fin m → Fin n → B) (a : Fin n → Fin m → B)
    (hac : ∀ l j, ∑ i, a l i * c i j = if l = j then 1 else 0)
    (hz : ∀ j, D k B (algebraMap A B (z j)) = ∑ i, c i j • D k B (w i))
    (hspan : Submodule.span B (Set.range (fun x => D k B (algebraMap A B x)) ∪
      Set.range (fun i => D k B (w i))) = ⊤) :
    ringKrullDim B + n ≤ (e + m : ℕ) := by
  classical
  let L := FractionRing A
  let K := FractionRing B
  let _ : Algebra L K := FractionRing.liftAlgebra A K
  have : IsScalarTower A L K := FractionRing.isScalarTower_liftAlgebra A K
  have : IsScalarTower k L K := .of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply k A L, ← IsScalarTower.algebraMap_apply A L K,
      IsScalarTower.algebraMap_apply A B K, ← IsScalarTower.algebraMap_apply k A B,
      ← IsScalarTower.algebraMap_apply k B K]
  have : Algebra.EssFiniteType A L := .of_isLocalization L (nonZeroDivisors A)
  have : Algebra.EssFiniteType k L := .comp k A L
  have : Algebra.EssFiniteType B K := .of_isLocalization K (nonZeroDivisors B)
  have : Algebra.EssFiniteType k K := .comp k B K
  let W : Submodule K Ω[K⁄k] := Submodule.span K (Set.range fun x => D k K (algebraMap A K x))
  have hW : finrank K W ≤ finrank L Ω[L⁄k] := by
    have hle : W ≤ LinearMap.range (mapBaseChange k L K) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨1 ⊗ₜ D k L (algebraMap A L x), by
        rw [mapBaseChange_tmul, one_smul, map_D, ← IsScalarTower.algebraMap_apply A L K]⟩
    refine (Submodule.finrank_mono hle).trans ((LinearMap.finrank_range_le _).trans ?_)
    rw [Module.finrank_baseChange]
  let φ : (Fin m → K) →ₗ[K] Ω[K⁄k] ⧸ W :=
    W.mkQ ∘ₗ Fintype.linearCombination K (fun i => D k K (algebraMap B K (w i)))
  have hmap : ∀ y : B, map k k B K (D k B y) = D k K (algebraMap B K y) :=
    fun y => map_D k k B K y
  have hφ : Function.Surjective φ := by
    intro q
    obtain ⟨y, rfl⟩ := W.mkQ_surjective q
    suffices h : (⊤ : Submodule K Ω[K⁄k]) ≤ Submodule.comap W.mkQ (LinearMap.range φ) from
      h (Submodule.mem_top (x := y))
    rw [← span_eq_top_of_isLocalizedModule K (nonZeroDivisors B) (map k k B K) hspan,
      Submodule.span_le]
    rintro _ ⟨_, ⟨x, rfl⟩ | ⟨i, rfl⟩, rfl⟩
    · refine ⟨0, ?_⟩
      rw [map_zero, hmap, ← IsScalarTower.algebraMap_apply A B K]
      exact ((Submodule.Quotient.mk_eq_zero W).2 (Submodule.subset_span ⟨x, rfl⟩)).symm
    · exact ⟨Pi.single i 1, by simp [φ, Fintype.linearCombination_apply_single, hmap]⟩
  let u : Fin n → LinearMap.ker φ := fun j => ⟨fun i => algebraMap B K (c i j), by
    have h := congrArg (map k k B K) (hz j)
    rw [hmap, map_sum, ← IsScalarTower.algebraMap_apply A B K] at h
    simp only [map_smul, hmap, ← algebraMap_smul K (c _ j)] at h
    rw [LinearMap.mem_ker]
    refine (Submodule.Quotient.mk_eq_zero W).2 ?_
    simp only [Fintype.linearCombination_apply, ← h]
    exact Submodule.subset_span ⟨z j, rfl⟩⟩
  have hu : LinearIndependent K u := by
    refine Fintype.linearIndependent_iff.2 fun g hg l => ?_
    have h0 : ∀ i, ∑ j, g j * algebraMap B K (c i j) = 0 := fun i => by
      have h := congrFun (congrArg Subtype.val hg) i
      simpa [u, Finset.sum_apply] using h
    calc g l = ∑ j, g j * algebraMap B K (∑ i, a l i * c i j) := by
          simp [hac, apply_ite (algebraMap B K)]
      _ = ∑ i, algebraMap B K (a l i) * ∑ j, g j * algebraMap B K (c i j) := by
          simp only [map_sum, map_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by simp [h0]
  have hker : n ≤ finrank K (LinearMap.ker φ) := by
    simpa using hu.fintype_card_le_finrank
  have hquot : finrank K (Ω[K⁄k] ⧸ W) + finrank K (LinearMap.ker φ) = m := by
    have h := φ.finrank_range_add_finrank_ker
    rwa [LinearMap.range_eq_top.2 hφ, finrank_top, Module.finrank_fin_fun] at h
  have hadd := W.finrank_quotient_add_finrank
  have hL : finrank L Ω[L⁄k] ≤ e := by
    have h := (natCast_finrank_kaehlerDifferential k (A := A)).symm.le.trans hA
    exact_mod_cast h
  rw [natCast_finrank_kaehlerDifferential k (A := B)]
  exact_mod_cast (show finrank K Ω[K⁄k] + n ≤ e + m by omega)

end Algebra.FiniteType
