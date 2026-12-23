/-
A basis of the two-handles of a negative definite filling adapted to its three parts.
-/
import Canon.Lemmas.LinearAlgebra.FreeOfSeparatingDual
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Data.Rat.Star

/-!
# Slides of the two-handles of a negative definite filling

A filling of a rational homology sphere, less a ball, has one-, two- and three-handles with chains
`V₃ → V → V₁`.  Suppose that `H₁` and `H₃` vanish rationally and that the linking form on the
cycles is negative definite off the classes that bound rationally, and zero on these.  Then some
basis of `V`, that is some slides of the two-handles, has three parts: cycles that bound
rationally, as many as three-handles; cycles with negative definite linking matrix; handles with
independent boundaries, as many as one-handles.

## Main results

* `Submodule.finrank_saturate_of_free`: a saturation has the rank of the submodule.
* `FloerAnalysis.exists_handle_basis`: the adapted basis.
-/

open Module
open scoped Matrix

/-- The saturation of a submodule of a free module of finite rank has the same rank. -/
theorem Submodule.finrank_saturate_of_free {A M : Type*} [CommRing A] [IsDomain A]
    [IsPrincipalIdealRing A] [AddCommGroup M] [Module A M] [Module.Free A M] [Module.Finite A M]
    (N : Submodule A M) : finrank A N.saturate = finrank A N := by
  refine le_antisymm ?_ (Submodule.finrank_mono N.le_saturate)
  let b := Module.finBasis A N.saturate
  choose a ha hmem using fun i => Submodule.mem_saturate_iff.1 (b i).2
  have hli : LinearIndependent A fun i => a i • (b i : M) := by
    have h := b.linearIndependent.map' N.saturate.subtype (Submodule.ker_subtype _)
    rw [Fintype.linearIndependent_iff] at h ⊢
    intro g hg i
    have := h (fun i => g i * a i) (by simpa [mul_smul, Function.comp_def] using hg) i
    exact (mul_eq_zero.1 this).resolve_right (nonZeroDivisors.ne_zero (ha i))
  have hli' : LinearIndependent A fun i => (⟨a i • (b i : M), hmem i⟩ : N) :=
    LinearIndependent.of_comp N.subtype hli
  simpa using hli'.fintype_card_le_finrank

namespace FloerAnalysis

variable {V V₁ V₃ : Type*} [AddCommGroup V] [Module.Free ℤ V] [Module.Finite ℤ V]
  [AddCommGroup V₁] [Module.Free ℤ V₁] [Module.Finite ℤ V₁] [AddCommGroup V₃]

/-- **Slides split the two-handles of a negative definite filling into three parts.** -/
theorem exists_handle_basis (d₂ : V →ₗ[ℤ] V₁) (d₃ : V₃ →ₗ[ℤ] V) (hd : d₂ ∘ₗ d₃ = 0)
    (h₃ : Function.Injective d₃) (h₁ : ∀ v, ∃ m : ℤ, m ≠ 0 ∧ m • v ∈ LinearMap.range d₂)
    (B : LinearMap.ker d₂ →ₗ[ℤ] LinearMap.ker d₂ →ₗ[ℤ] ℤ) (hB : ∀ u w, B u w = B w u)
    (hzero : ∀ u w : LinearMap.ker d₂, (u : V) ∈ LinearMap.range d₃ → B u w = 0)
    (hneg : ∀ u : LinearMap.ker d₂, (u : V) ∉ (LinearMap.range d₃).saturate → B u u < 0) :
    ∃ (n : ℕ) (b : Basis ((Fin (finrank ℤ V₃) ⊕ Fin n) ⊕ Fin (finrank ℤ V₁)) ℤ V)
      (hc : ∀ i, b (Sum.inl i) ∈ LinearMap.ker d₂),
      n + finrank ℤ V₃ = finrank ℤ (LinearMap.ker d₂) ∧
      (∀ i, b (Sum.inl (Sum.inl i)) ∈ (LinearMap.range d₃).saturate) ∧
      (∀ i w, B ⟨_, hc (Sum.inl i)⟩ w = 0) ∧
      (LinearIndependent ℤ fun j => d₂ (b (Sum.inr j))) ∧
      (-(Matrix.of fun i j : Fin n =>
        ((B ⟨_, hc (Sum.inr i)⟩ ⟨_, hc (Sum.inr j)⟩ : ℤ) : ℚ))).PosDef := by
  classical
  set R := (LinearMap.range d₃).saturate
  have hRK : R ≤ (LinearMap.ker d₂) := fun x hx => by
    obtain ⟨a, ha, y, hy⟩ := Submodule.mem_saturate_iff.1 hx
    have h0 : a • d₂ x = 0 := by
      rw [← map_smul, ← hy]
      exact LinearMap.congr_fun hd y
    exact LinearMap.mem_ker.2 ((smul_eq_zero.1 h0).resolve_left (nonZeroDivisors.ne_zero ha))
  have hBR : ∀ u w : (LinearMap.ker d₂), (u : V) ∈ R → B u w = 0 := fun u w hu => by
    obtain ⟨a, ha, hau⟩ := Submodule.mem_saturate_iff.1 hu
    have := hzero (a • u) w hau
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (nonZeroDivisors.ne_zero ha)
  let R' : Submodule ℤ (LinearMap.ker d₂) := R.comap (LinearMap.ker d₂).subtype
  have hR : finrank ℤ R' = finrank ℤ V₃ := by
    rw [(Submodule.comapSubtypeEquivOfLe hRK).finrank_eq, Submodule.finrank_saturate_of_free,
      LinearMap.finrank_range_of_inj h₃]
  have : Module.IsTorsionFree ℤ ((LinearMap.ker d₂) ⧸ R') := by
    rw [Submodule.isTorsionFree_iff_torsion_eq_bot, eq_bot_iff]
    rintro z ⟨⟨a, ha⟩, haz⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at haz
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_saturate_of_smul_mem ha haz)
  let bR : Basis (Fin (finrank ℤ V₃)) ℤ R' := Module.finBasisOfFinrankEq ℤ R' hR
  let bQ := Module.finBasis ℤ ((LinearMap.ker d₂) ⧸ R')
  let bK := Basis.sumQuot bR bQ
  have hV1 : finrank ℤ (V ⧸ (LinearMap.ker d₂)) = finrank ℤ V₁ := by
    rw [(LinearMap.quotKerEquivRange d₂).finrank_eq]
    have : (LinearMap.range d₂).saturate = ⊤ := eq_top_iff.2 fun v _ => by
      obtain ⟨m, hm, hmem⟩ := h₁ v
      exact Submodule.mem_saturate_iff.2 ⟨m, mem_nonZeroDivisors_of_ne_zero hm, hmem⟩
    rw [← Submodule.finrank_saturate_of_free, this, finrank_top]
  have : Module.Free ℤ (V ⧸ (LinearMap.ker d₂)) :=
    Module.Free.of_equiv (LinearMap.quotKerEquivRange d₂).symm
  let bP : Basis (Fin (finrank ℤ V₁)) ℤ (V ⧸ (LinearMap.ker d₂)) :=
    Module.finBasisOfFinrankEq ℤ _ hV1
  let b := Basis.sumQuot bK bP
  have hbl : ∀ i, b (Sum.inl i) = (bK i : V) := fun i => Basis.sumQuot_inl bK bP i
  have hc : ∀ i, b (Sum.inl i) ∈ (LinearMap.ker d₂) := fun i => by rw [hbl]; exact (bK i).2
  have hsub : ∀ i, (⟨_, hc i⟩ : (LinearMap.ker d₂)) = bK i := fun i => Subtype.ext (hbl i)
  refine ⟨_, b, hc, ?_, fun i => ?_, fun i w => ?_, ?_, ?_⟩
  · rw [finrank_eq_card_basis bK, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_comm]
  · rw [hbl, Basis.sumQuot_inl bR bQ i]
    exact (bR i).2
  · rw [hsub, Basis.sumQuot_inl bR bQ i]
    exact hBR _ _ (bR i).2
  · have h := bP.linearIndependent.map'
      ((LinearMap.range d₂).subtype ∘ₗ (LinearMap.quotKerEquivRange d₂).toLinearMap)
      (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp (LinearEquiv.injective _)))
    refine Fintype.linearIndependent_iff.2 fun g hg => Fintype.linearIndependent_iff.1 h g ?_
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hg
    simp only [Function.comp_apply, LinearMap.coe_comp, Submodule.coe_subtype,
      LinearEquiv.coe_coe]
    rw [← Basis.sumQuot_inr bK bP j]
    rfl
  · simp only [hsub]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · ext i j
      simp [hB (bK (Sum.inr j))]
    obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
    have hN0 : (N : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero N
    choose w hw using hN
    have hw' : ∀ k, (w k : ℚ) = (N : ℤ) * x k := fun k => by simpa [zsmul_eq_mul] using hw k
    set u : (LinearMap.ker d₂) := ∑ i, w i • bK (Sum.inr i)
    have hu : (u : V) ∉ R := fun hu => by
      have h0 : R'.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero _).2 hu
      simp only [u, map_sum, map_smul, Submodule.mkQ_apply] at h0
      have e : ∀ i, (Submodule.Quotient.mk (bK (Sum.inr i)) : (LinearMap.ker d₂) ⧸ R') = bQ i :=
        fun i => Basis.sumQuot_inr bR bQ i
      simp only [e] at h0
      have hz := Fintype.linearIndependent_iff.1 bQ.linearIndependent w h0
      exact hx (funext fun k => (mul_eq_zero.1 ((hw' k).symm.trans (by simp [hz k]))).resolve_left
        (Int.cast_ne_zero.2 hN0))
    have h := hneg u hu
    simp only [u, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum] at h
    have h' := (Int.cast_lt (R := ℚ)).2 h
    push_cast at h'
    simp only [hw'] at h'
    have hNq : (0 : ℚ) < ((N : ℤ) : ℚ) ^ 2 := by positivity
    refine pos_of_mul_pos_right (a := ((N : ℤ) : ℚ) ^ 2) ?_ hNq.le
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, mul_neg, neg_pos]
    refine lt_of_eq_of_lt ?_ h'
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hB]
    ring

end FloerAnalysis
