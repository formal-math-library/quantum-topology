/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.RingTheory.FreeResolutionDual.Annihilator
import Canon.Lemmas.RingTheory.RegularLocal.Domain
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Square
import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Syzygies over a regular local ring

Over a regular local ring of dimension `c` every exact sequence of finite free modules has free
images from the step `c` on; so the dual of a free resolution has no cohomology above `c`.

## Main results

* `IsRegularLocalRing.free_range`
* `IsRegularLocalRing.cochainsExactAt_succ_of_ringKrullDim_le`
-/

open IsLocalRing
open scoped Pointwise

universe u v

namespace IsRegularLocalRing

/-- A regular local ring of dimension zero is a field. -/
theorem isField_of_ringKrullDim_eq_zero {R : Type*} [CommRing R] [IsRegularLocalRing R]
    (h : ringKrullDim R = 0) : IsField R := by
  rw [IsLocalRing.isField_iff_maximalIdeal_eq]
  have h1 := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  rw [h] at h1
  exact (Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal R).fg_of_isNoetherianRing).1
    (by exact_mod_cast h1)

/-- Every module over a ring that is a field is free. -/
theorem free_of_isField {R : Type*} [CommRing R] (h : IsField R) (M : Type*) [AddCommGroup M]
    [Module R M] : Module.Free R M := by
  let _ : Field R := h.toField
  exact Module.Free.of_divisionRing R M

/-- A regular local ring of positive dimension has an element of the maximal ideal off its
square. -/
theorem exists_mem_maximalIdeal_notMem_sq {R : Type*} [CommRing R] [IsRegularLocalRing R]
    (h : ringKrullDim R ≠ 0) : ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 :=
  SetLike.exists_of_lt (IsLocalRing.maximalIdeal_sq_lt_of_ringKrullDim_ne_zero h)

/-- In an exact sequence of finite free modules over a regular local ring of dimension `c`, the
image of the map out of degree `q + 1` is free whenever `c ≤ q + 1`. -/
theorem free_range {R : Type u} [CommRing R] [IsRegularLocalRing R] {c : ℕ}
    (hc : ringKrullDim R = c) {F : ℕ → Type v} [∀ q, AddCommGroup (F q)] [∀ q, Module R (F q)]
    [∀ q, Module.Free R (F q)] [∀ q, Module.Finite R (F q)]
    (d : ∀ q, F (q + 1) →ₗ[R] F q) (hd : ∀ q, Function.Exact (d (q + 1)) (d q)) {q : ℕ}
    (hq : c ≤ q + 1) : Module.Free R (LinearMap.range (d q)) := by
  induction c generalizing R F q with
  | zero => exact free_of_isField (isField_of_ringKrullDim_eq_zero (by exact_mod_cast hc)) _
  | succ c ih =>
    have : IsDomain R := IsRegularLocalRing.isDomain R
    obtain ⟨x, hx, hx2⟩ := exists_mem_maximalIdeal_notMem_sq (R := R) (by
      rw [hc]
      exact_mod_cast Nat.succ_ne_zero c)
    have hx0 : x ≠ 0 := fun h => hx2 (h ▸ zero_mem _)
    obtain ⟨hRx, hdim⟩ := IsRegularLocalRing.quotient_span_singleton_of_notMem_sq hx hx2
    have hc' : ringKrullDim (R ⧸ Ideal.span {x}) = (c : ℕ) := by
      rw [hc] at hdim
      obtain ⟨m, hm⟩ : ∃ m : ℕ, ringKrullDim (R ⧸ Ideal.span {x}) = m :=
        ⟨_, IsRegularLocalRing.spanFinrank_maximalIdeal.symm⟩
      rw [hm] at hdim ⊢
      have : m + 1 = c + 1 := by exact_mod_cast hdim
      exact_mod_cast Nat.succ_injective this
    have hxj : x ∈ (⊥ : Ideal R).jacobson := by
      rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    have hregF : ∀ i, IsSMulRegular (F i) x := fun i =>
      Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero hx0)
    have hregK : ∀ i, IsSMulRegular (LinearMap.range (d i)) x := fun i =>
      (hregF i).submodule _ x
    have : Module.FinitePresentation R (LinearMap.range (d q)) :=
      Module.finitePresentation_of_finite R _
    rw [← Module.free_quotSMulTop_iff_free R _ hxj (hregK q)]
    cases q with
    | zero =>
      obtain rfl : c = 0 := by omega
      exact free_of_isField (isField_of_ringKrullDim_eq_zero (by exact_mod_cast hc')) _
    | succ r =>
      -- the reduction modulo `x` of the sequence starting in degree one
      let f : ∀ i, QuotSMulTop x (F (i + 1 + 1)) →ₗ[R ⧸ Ideal.span {x}] QuotSMulTop x (F (i + 1)) :=
        fun i => LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
          (QuotSMulTop.map x (d (i + 1)))
      have hfin : ∀ i, Module.Finite (R ⧸ Ideal.span {x}) (QuotSMulTop x (F (i + 1))) := fun i =>
        Module.Finite.of_restrictScalars_finite R _ _
      have hfc : ∀ i, ⇑(f i) = ⇑(QuotSMulTop.map x (d (i + 1))) := fun i => rfl
      have hf : ∀ i, Function.Exact (f (i + 1)) (f i) := fun i => by
        rw [hfc, hfc]
        exact QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last
          (hd (i + 1)) (hd i) (hregF i)
      have hfree := ih (F := fun i => QuotSMulTop x (F (i + 1))) hc' f hf (q := r) (by omega)
      -- the reduction of the image is the image of the reduction
      let g : QuotSMulTop x (LinearMap.range (d (r + 1))) →ₗ[R ⧸ Ideal.span {x}]
          QuotSMulTop x (F (r + 1)) :=
        LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
          (QuotSMulTop.map x (LinearMap.range (d (r + 1))).subtype)
      have hginj : Function.Injective g := by
        rw [injective_iff_map_eq_zero]
        intro y hy
        obtain ⟨⟨y, hy'⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        have hy1 : y ∈ x • (⊤ : Submodule R (F (r + 1))) :=
          (Submodule.Quotient.mk_eq_zero _).1 hy
        obtain ⟨z, -, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy1
        have hz' : z ∈ LinearMap.range (d (r + 1)) := by
          rw [← (hd r).linearMap_ker_eq, LinearMap.mem_ker]
          refine (hregF r).right_eq_zero_of_smul ?_
          rw [← map_smul, hz, ← LinearMap.mem_ker, (hd r).linearMap_ker_eq]
          exact hy'
        refine (Submodule.Quotient.mk_eq_zero _).2 ?_
        have : (⟨y, hy'⟩ : LinearMap.range (d (r + 1))) = x • ⟨z, hz'⟩ :=
          Subtype.ext hz.symm
        rw [this]
        exact Submodule.smul_mem_pointwise_smul _ x ⊤ trivial
      have hrange : LinearMap.range g = LinearMap.range (f r) := by
        ext y
        constructor
        · rintro ⟨z, rfl⟩
          obtain ⟨⟨z, w, rfl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
          exact ⟨Submodule.Quotient.mk w, rfl⟩
        · rintro ⟨z, rfl⟩
          obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
          exact ⟨Submodule.Quotient.mk ⟨d (r + 1) w, w, rfl⟩, rfl⟩
      exact Module.Free.of_equiv
        ((LinearEquiv.ofEq _ _ hrange.symm).trans (LinearEquiv.ofInjective g hginj).symm)

/-- Over a regular local ring of dimension `c`, the dual of an exact sequence of finite free
modules is exact in every degree above `c`. -/
theorem cochainsExactAt_succ_of_ringKrullDim_le {R : Type u} [CommRing R] [IsRegularLocalRing R]
    {c : ℕ} (hc : ringKrullDim R = c) {F : ℕ → Type v} [∀ q, AddCommGroup (F q)]
    [∀ q, Module R (F q)] [∀ q, Module.Free R (F q)] [∀ q, Module.Finite R (F q)]
    (d : ∀ q, F (q + 1) →ₗ[R] F q) (hd : ∀ q, Function.Exact (d (q + 1)) (d q))
    (M : Type*) [AddCommGroup M] [Module R M] {q : ℕ} (hq : c ≤ q) :
    LinearMap.CochainsExactAt d M (q + 1) := by
  intro φ hφ
  -- `φ` factors through the image of `d q`
  have hker : LinearMap.ker (d q) ≤ LinearMap.ker φ := by
    rw [(hd q).linearMap_ker_eq]
    rintro _ ⟨y, rfl⟩
    exact LinearMap.congr_fun hφ y
  let φ' : LinearMap.range (d q) →ₗ[R] M :=
    (Submodule.liftQ _ φ hker) ∘ₗ (d q).quotKerEquivRange.symm.toLinearMap
  -- the image is a direct summand
  have hproj : Module.Projective R (F q ⧸ LinearMap.range (d q)) := by
    cases q with
    | zero =>
      have := free_of_isField
        (isField_of_ringKrullDim_eq_zero (R := R) (by simpa [Nat.le_zero.1 hq] using hc))
        (F 0 ⧸ LinearMap.range (d 0))
      infer_instance
    | succ r =>
      have := free_range hc d hd (q := r) hq
      exact Module.Projective.of_equiv
        ((Submodule.quotEquivOfEq _ _ (hd r).linearMap_ker_eq.symm).trans
          (d r).quotKerEquivRange).symm
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (LinearMap.range (d q)).mkQ LinearMap.id
    (Submodule.mkQ_surjective _)
  let p : F q →ₗ[R] LinearMap.range (d q) :=
    (LinearMap.id - s ∘ₗ (LinearMap.range (d q)).mkQ).codRestrict _ fun z => by
      rw [← Submodule.Quotient.mk_eq_zero]
      have := LinearMap.congr_fun hs (Submodule.Quotient.mk z)
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
        Submodule.mkQ_apply] at this
      simp [LinearMap.sub_apply, this]
  refine ⟨φ' ∘ₗ p, LinearMap.ext fun z => ?_⟩
  have hz : p (d q z) = (d q).quotKerEquivRange (Submodule.Quotient.mk z) := by
    apply Subtype.ext
    have : Submodule.Quotient.mk (p := LinearMap.range (d q)) (d q z) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨z, rfl⟩
    simp [p, this]
  simp [φ', hz]

end IsRegularLocalRing
