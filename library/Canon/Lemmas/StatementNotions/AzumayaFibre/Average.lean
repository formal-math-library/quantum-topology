/-
Functions that are averages over the small quantum group.
-/
import Canon.Lemmas.Hopf.GaugeData.Basic
import Canon.Lemmas.StatementNotions.AzumayaFibre.Action
import Canon.Lemmas.StatementNotions.SmallHopf.FrobeniusCentral

/-!
# Averages over the small quantum group

Where the integral of the small quantum group has the value `1` on the fibre of the moduli algebra,
some function that is `1` at the point is an average of an element of the moduli algebra.

* `StatementNotions.AzumayaFibre.smallFixed`: the elements that the small quantum group fixes.
* `StatementNotions.AzumayaFibre.range_le_smallFixed`: the functions are fixed.
* `StatementNotions.AzumayaFibre.exists_act_eq_frobenius`: the average.
-/

open Coalgebra TensorProduct QuantumGroup ChainFactorization ClassicalCharacterVariety
open ShortProofs.CharacterVariety.Model

noncomputable section

namespace StatementNotions.AzumayaFibre

open SmallHopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q) (g : ℕ)

/-- The elements of the moduli algebra that the small quantum group fixes. -/
def smallFixed : Subalgebra ℂ (moduliAlgebra D g) where
  carrier := {x | ∀ a : G.smallSubalgebra q,
    (moduliAlgebra.action D g).act a x = counit (R := ℂ) a • x}
  mul_mem' {x y} hx hy a := by
    have h := congrArg (counit (R := ℂ)) (sum_counit_smul (ℛ ℂ a))
    simp only [map_sum, map_smul, smul_eq_mul] at h
    rw [act_coe_mul, ← h, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [hx, hy, smul_mul_smul_comm]
  add_mem' {x y} hx hy a := by rw [map_add, hx, hy, smul_add]
  algebraMap_mem' c a := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, (moduliAlgebra.action D g).act_one, counit_coe,
      smul_comm]

variable {D g}

/-- The fixed elements are constants for the small quantum group. -/
theorem act_mul_of_mem_smallFixed {u : moduliAlgebra D g} (hu : u ∈ smallFixed D g)
    (a : G.smallSubalgebra q) (x : moduliAlgebra D g) :
    (moduliAlgebra.action D g).act a (u * x) = u * (moduliAlgebra.action D g).act a x := by
  rw [act_coe_mul, ← sum_counit_smul_act_coe, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hu, smul_mul_assoc, mul_smul_comm]

variable [hq : Fact (G.IsFrobeniusOrder q)]
  {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

/-- The small quantum group fixes the functions. -/
theorem range_le_smallFixed (hFr : IsFrobeniusMap D g Fr) : Fr.range ≤ smallFixed D g := by
  classical
  have h : ((smallFixed D g).comap Fr).comap (invertSecond G g) = ⊤ :=
    Hopf.LatticeAlgebra.eq_top_of_single_mem _ fun s x a => by
      have h := act_coe_map hFr a s x
      rw [← map_invertSecond s] at h
      exact h
  rintro _ ⟨f, rfl⟩
  have h1 : invertSecond G g f ∈ ((smallFixed D g).comap Fr).comap (invertSecond G g) := h ▸ trivial
  exact (congrArg Fr (DFunLike.congr_fun invertSecond_invertSecond f)) ▸ h1

omit hq in
/-- Averages are fixed. -/
theorem act_mem_smallFixed {t : G.smallSubalgebra q}
    (ht : Hopf.IsLeftIntegral ℂ (Ideal.Quotient.mk (kernel G q) t)) (y : moduliAlgebra D g) :
    (moduliAlgebra.action D g).act t y ∈ smallFixed D g := fun a => by
  have h1 : a * t - counit (R := ℂ) a • t ∈ kernel G q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ht, sub_eq_zero]
    rfl
  have h2 := act_eq_zero_of_mem_kernel h1 y
  rw [Subalgebra.coe_sub, map_sub, LinearMap.sub_apply, sub_eq_zero, Subalgebra.coe_mul,
    map_mul, Subalgebra.coe_smul, map_smul] at h2
  exact h2

/-- **Near the point a function is an average.** -/
theorem exists_act_eq_frobenius (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    (hFr : IsFrobeniusMap D g Fr)
    {χ : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] ℂ} {W : Type} [AddCommGroup W] [Module ℂ W]
    {π : moduliAlgebra D g →ₐ[ℂ] Module.End ℂ W} {φ : SmallHopf G q →ₐ[ℂ] Module.End ℂ W}
    (h : IsFibreRep Fr χ π φ) {t : G.smallSubalgebra q}
    (ht : Hopf.IsLeftIntegral ℂ (Ideal.Quotient.mk (kernel G q) t)) {y₀ : Module.End ℂ W}
    (hy : innerAct φ (Ideal.Quotient.mk (kernel G q) t) y₀ = 1) :
    ∃ y s, χ s = 1 ∧ (moduliAlgebra.action D g).act t y = Fr s := by
  obtain ⟨y₁, rfl⟩ := h.surjective y₀
  have hZ := range_le_center hD hFr
  have hcomm (f) (x : moduliAlgebra D g) : Fr f * x = x * Fr f :=
    (Subalgebra.mem_center_iff.1 (hZ ⟨f, rfl⟩) x).symm
  let _ := Fr.toRingHom.toAlgebra' hcomm
  have hfin : Module.Finite (FramedRing (ClassicalFunctions G) g) (moduliAlgebra D g) := by
    obtain ⟨s, hs⟩ := (moduleFinite_frobeniusRange hq.1 hD hFr).fg_top
    refine ⟨⟨s, Submodule.eq_top_iff'.2 fun a => ?_⟩⟩
    induction (hs ▸ Submodule.mem_top : a ∈ Submodule.span Fr.range (s : Set _)) using
      Submodule.span_induction with
    | mem a ha => exact Submodule.subset_span ha
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha =>
      obtain ⟨_, f, rfl⟩ := r
      exact Submodule.smul_mem _ f ha
  set c := (moduliAlgebra.action D g).act t y₁ with hc
  have hcfix : c ∈ smallFixed D g := act_mem_smallFixed ht y₁
  have hπc : π (c - 1) = 0 := by rw [map_sub, hc, map_act h.isMomentMap, hy, map_one, sub_self]
  have hmul (b) (hb : b ∈ Ideal.span (Fr '' {f | χ f = 0})) (x : moduliAlgebra D g) :
      b * x ∈ RingHom.ker χ •
        (⊤ : Submodule (FramedRing (ClassicalFunctions G) g) (moduliAlgebra D g)) := by
    induction hb using Submodule.span_induction generalizing x with
    | mem b hb =>
      obtain ⟨f, hf, rfl⟩ := hb
      exact Submodule.smul_mem_smul (r := f) (n := x) hf trivial
    | zero => rw [zero_mul]; exact zero_mem _
    | add b b' _ _ hb hb' => rw [add_mul]; exact add_mem (hb x) (hb' x)
    | smul a b _ hb =>
      have h1 := Submodule.mem_map_of_mem (f := LinearMap.mulLeft _ a) (hb x)
      rw [Submodule.map_smul''] at h1
      rw [smul_eq_mul, mul_assoc]
      exact Submodule.smul_mono le_rfl le_top h1
  obtain ⟨p, hp, -, hcoeff, hp0⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero
      (FramedRing (ClassicalFunctions G) g) (LinearMap.mulLeft _ (c - 1)) (RingHom.ker χ)
      (by rintro _ ⟨x, rfl⟩; exact hmul _ (h.mem_span _ hπc) x)
  have hp1 : Polynomial.aeval (c - 1) p = 0 := by
    have h1 := LinearMap.congr_fun hp0 1
    rw [show LinearMap.mulLeft (FramedRing (ClassicalFunctions G) g) (c - 1) =
      Algebra.lmul (FramedRing (ClassicalFunctions G) g) _ (c - 1) from rfl,
      Polynomial.aeval_algHom_apply] at h1
    simpa using h1
  have hχ : p.map χ.toRingHom = Polynomial.X ^ p.natDegree := by
    refine Polynomial.ext fun k => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
    rcases lt_trichotomy k p.natDegree with hk | rfl | hk
    · rw [if_neg hk.ne]
      exact Ideal.pow_le_self (Nat.sub_pos_of_lt hk).ne' (hcoeff k)
    · rw [if_pos rfl, hp.coeff_natDegree, map_one]
    · rw [if_neg hk.ne', Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero]
  let r := p.comp (Polynomial.X - 1)
  have hr : χ (r.coeff 0) = (-1) ^ p.natDegree := by
    have h1 := Polynomial.eval₂_at_apply (p := p) χ.toRingHom (-1)
    rw [← Polynomial.eval_map, hχ, Polynomial.eval_pow, Polynomial.eval_X, map_neg, map_one] at h1
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, h1]
    simp
  let u := Polynomial.aeval c r.divX
  have hu : u ∈ smallFixed D g := by
    rw [show u = _ from Polynomial.aeval_eq_sum_range c]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (range_le_smallFixed hFr ⟨_, rfl⟩) (pow_mem hcfix i)
  have huc : u * c = -Fr (r.coeff 0) := by
    have h1 : Polynomial.aeval c r = 0 := by
      rw [Polynomial.aeval_comp, map_sub, Polynomial.aeval_X, map_one, hp1]
    rw [← Polynomial.divX_mul_X_add r, map_add, map_mul, Polynomial.aeval_X,
      Polynomial.aeval_C] at h1
    exact eq_neg_of_add_eq_zero_left h1
  refine ⟨-(-1 : ℂ) ^ p.natDegree • u * y₁, (-1 : ℂ) ^ p.natDegree • r.coeff 0, ?_, ?_⟩
  · rw [map_smul, hr, smul_eq_mul, ← mul_pow]
    simp
  · rw [act_mul_of_mem_smallFixed (Subalgebra.smul_mem _ hu _), ← hc, smul_mul_assoc, huc, map_smul,
      neg_smul, smul_neg, neg_neg]

end StatementNotions.AzumayaFibre

end
