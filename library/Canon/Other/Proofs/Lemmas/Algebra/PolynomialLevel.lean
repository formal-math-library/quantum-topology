import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Nakayama

/-!
# Finiteness from a reduction of levels

Give the monomials in two variables levels, finitely many of each. A module onto which polynomials
over a local ring map linearly is finitely generated if, from some level on, every monomial is over
the residue field a combination of monomials of lower level and of reductions of relations that
live at its own level: each filtration step is then onto by Nakayama's lemma.

## Main definitions

* `Canon.Polynomial.levelSubmodule`

## Main results

* `Canon.Polynomial.finite_of_level_reduction`
-/

noncomputable section

open Polynomial IsLocalRing

namespace Canon.Polynomial

variable {R : Type*} [CommRing R] (w : ℕ → ℕ → ℕ)

/-- The polynomials whose monomials `y ^ a * z ^ b` have level `w a b` at most `m`. The inner
variable is `y`, the outer one `z`. -/
def levelSubmodule (R : Type*) [CommRing R] (m : ℕ) : Submodule R R[X][X] where
  carrier := {f | ∀ a b, m < w a b → (f.coeff b).coeff a = 0}
  add_mem' hf hg a b h := by simp [hf a b h, hg a b h]
  zero_mem' _ _ _ := by simp
  smul_mem' r f hf a b h := by simp [hf a b h]

variable {w}

theorem levelSubmodule_mono {m k : ℕ} (h : m ≤ k) :
    levelSubmodule w R m ≤ levelSubmodule w R k := fun _ hf a b hab => hf a b (h.trans_lt hab)

/-- The monomial `y ^ a * z ^ b`. -/
def monomialPair (R : Type*) [CommRing R] (a b : ℕ) : R[X][X] := C (X ^ a) * X ^ b

theorem coeff_monomialPair (a b i j : ℕ) :
    ((monomialPair R a b).coeff j).coeff i = if i = a ∧ j = b then 1 else 0 := by
  rw [monomialPair, coeff_C_mul_X_pow]
  by_cases hj : j = b <;> simp [hj, coeff_X_pow]

theorem monomialPair_mem {m a b : ℕ} (h : w a b ≤ m) :
    monomialPair R a b ∈ levelSubmodule w R m := fun i j hij => by
  rw [coeff_monomialPair, if_neg fun e => (h.trans_lt hij).ne' (by rw [e.1, e.2])]

/-- A polynomial is the sum of its coefficients times monomials. -/
theorem eq_sum_monomialPair (f : R[X][X]) :
    f = ∑ b ∈ f.support, ∑ a ∈ (f.coeff b).support, (f.coeff b).coeff a • monomialPair R a b := by
  conv_lhs => rw [f.as_sum_support_C_mul_X_pow]
  refine Finset.sum_congr rfl fun b _ => ?_
  conv_lhs => rw [(f.coeff b).as_sum_support_C_mul_X_pow, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [monomialPair, map_mul, mul_assoc, Algebra.smul_def]
  rfl

/-- What contains the monomials of a polynomial, each times any element of an ideal that holds
its coefficients, contains the polynomial. -/
theorem mem_of_forall_monomialPair {N : Submodule R R[X][X]} {f : R[X][X]}
    (h : ∀ a b, (f.coeff b).coeff a ≠ 0 → (f.coeff b).coeff a • monomialPair R a b ∈ N) :
    f ∈ N := by
  rw [eq_sum_monomialPair f]
  exact sum_mem fun b _ => sum_mem fun a ha => h a b (mem_support_iff.1 ha)

theorem levelSubmodule_le_span {m : ℕ} :
    levelSubmodule w R m ≤
      Submodule.span R ((fun e : ℕ × ℕ => monomialPair R e.1 e.2) '' {e | w e.1 e.2 ≤ m}) :=
  fun _ hf => mem_of_forall_monomialPair fun a b hab =>
    Submodule.smul_mem _ _
      (Submodule.subset_span ⟨(a, b), not_lt.1 fun hlt => hab (hf a b hlt), rfl⟩)

/-- If polynomials over a local ring map onto a module, the levels have finitely many monomials
each and, from `m₀` on, over the residue field every level is spanned by the lower one and by the
reductions of the elements of the kernel at that level, the module is finitely generated. -/
theorem finite_of_level_reduction [IsLocalRing R] {F : Type*} [Field F] [Algebra R F]
    (hF : Function.Surjective (algebraMap R F)) (hw : ∀ m, {e : ℕ × ℕ | w e.1 e.2 ≤ m}.Finite)
    {M : Type*} [AddCommGroup M] [Module R M] (θ : R[X][X] →ₗ[R] M)
    (hθ : Function.Surjective θ) (m₀ : ℕ)
    (step : ∀ m, m₀ ≤ m → levelSubmodule w F (m + 1) ≤ levelSubmodule w F m ⊔
      Submodule.span F (mapRingHom (mapRingHom (algebraMap R F)) ''
        {s | s ∈ levelSubmodule w R (m + 1) ∧ θ s = 0})) :
    Module.Finite R M := by
  classical
  set π : R[X][X] →+* F[X][X] := mapRingHom (mapRingHom (algebraMap R F)) with hπ
  have hcoeff : ∀ (f : R[X][X]) a b,
      ((π f).coeff b).coeff a = algebraMap R F ((f.coeff b).coeff a) := fun f a b => by
    simp [hπ]
  have hker : RingHom.ker (algebraMap R F) = maximalIdeal R :=
    eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hF)
  have hsmul : ∀ (r : R) (f : R[X][X]), π (r • f) = algebraMap R F r • π f := fun r f => by
    ext b a
    simp only [hcoeff, coeff_smul, smul_eq_mul, map_mul]
  let U : ℕ → Submodule R M := fun m => (levelSubmodule w R m).map θ
  have hfg : ∀ m, (U m).FG := fun m => by
    have h : levelSubmodule w R m =
        Submodule.span R ((fun e : ℕ × ℕ => monomialPair R e.1 e.2) '' {e | w e.1 e.2 ≤ m}) :=
      le_antisymm levelSubmodule_le_span (Submodule.span_le.2 (by
        rintro _ ⟨e, he, rfl⟩; exact monomialPair_mem he))
    exact Submodule.FG.map _ (Submodule.fg_def.2 ⟨_, (hw m).image _, h.symm⟩)
  have hstep : ∀ m, m₀ ≤ m → U (m + 1) ≤ U m ⊔ maximalIdeal R • U (m + 1) := by
    intro m hm
    have hlift : ∀ g ∈ levelSubmodule w F m ⊔ Submodule.span F (π ''
        {s | s ∈ levelSubmodule w R (m + 1) ∧ θ s = 0}),
        ∃ s ∈ levelSubmodule w R (m + 1), π s = g ∧ θ s ∈ U m := by
      rintro g hg
      obtain ⟨l, hl, k, hk, rfl⟩ := Submodule.mem_sup.1 hg
      have hk' : ∃ s ∈ levelSubmodule w R (m + 1), π s = k ∧ θ s = 0 := by
        clear hg
        induction hk using Submodule.span_induction with
        | mem x hx => obtain ⟨s, ⟨hs, h0⟩, rfl⟩ := hx; exact ⟨s, hs, rfl, h0⟩
        | zero => exact ⟨0, zero_mem _, map_zero π, map_zero θ⟩
        | add u v _ _ hu hv =>
          obtain ⟨s, hs, rfl, h0⟩ := hu
          obtain ⟨s', hs', rfl, h0'⟩ := hv
          exact ⟨s + s', add_mem hs hs', map_add π s s', by rw [map_add, h0, h0', add_zero]⟩
        | smul c u _ hu =>
          obtain ⟨s, hs, rfl, h0⟩ := hu
          obtain ⟨r, rfl⟩ := hF c
          exact ⟨r • s, Submodule.smul_mem _ r hs, hsmul r s, by rw [map_smul, h0, smul_zero]⟩
      have hl' : ∃ s ∈ levelSubmodule w R m, π s = l := by
        clear hg
        replace hl := levelSubmodule_le_span hl
        induction hl using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨e, he, rfl⟩ := hx
          exact ⟨monomialPair R e.1 e.2, monomialPair_mem he, by simp [hπ, monomialPair]⟩
        | zero => exact ⟨0, zero_mem _, map_zero π⟩
        | add u v _ _ hu hv =>
          obtain ⟨s, hs, rfl⟩ := hu
          obtain ⟨s', hs', rfl⟩ := hv
          exact ⟨s + s', add_mem hs hs', map_add π s s'⟩
        | smul c u _ hu =>
          obtain ⟨s, hs, rfl⟩ := hu
          obtain ⟨r, rfl⟩ := hF c
          exact ⟨r • s, Submodule.smul_mem _ r hs, hsmul r s⟩
      obtain ⟨s, hs, rfl⟩ := hl'
      obtain ⟨s', hs', rfl, h0⟩ := hk'
      exact ⟨s + s', add_mem (levelSubmodule_mono m.le_succ hs) hs', map_add π s s', by
        rw [map_add, h0, add_zero]; exact Submodule.mem_map_of_mem hs⟩
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨s, hs, hsf, hθs⟩ := hlift (π f) (step m hm fun a b hab => by
      rw [hcoeff, hf a b hab, map_zero])
    have hd : f - s ∈ (maximalIdeal R • levelSubmodule w R (m + 1) : Submodule R R[X][X]) :=
      mem_of_forall_monomialPair fun a b hab =>
        Submodule.smul_mem_smul
          (by
            rw [← hker, RingHom.mem_ker, ← hcoeff, map_sub, hsf]
            simp)
          (monomialPair_mem (not_lt.1 fun hlt => hab (sub_mem hf hs a b hlt)))
    refine Submodule.mem_sup.2 ⟨θ s, hθs, θ (f - s), ?_, by rw [map_sub, add_sub_cancel]⟩
    have h := Submodule.mem_map_of_mem (f := θ) hd
    rwa [Submodule.map_smul''] at h
  have hle : ∀ m, U m ≤ U m₀ := by
    intro m
    induction m with
    | zero => exact Submodule.map_mono (levelSubmodule_mono (Nat.zero_le _))
    | succ m ih =>
      rcases le_or_gt m₀ m with h | h
      · exact (Submodule.le_of_le_smul_of_le_jacobson_bot (hfg (m + 1))
          (maximalIdeal_le_jacobson _) (hstep m h)).trans ih
      · exact Submodule.map_mono (levelSubmodule_mono h)
  refine Module.finite_def.2 ?_
  rw [show (⊤ : Submodule R M) = U m₀ from le_antisymm (fun x _ => ?_) le_top]
  · exact hfg m₀
  · obtain ⟨f, rfl⟩ := hθ x
    refine hle (f.support.sup fun b => (f.coeff b).support.sup fun a => w a b)
      (Submodule.mem_map_of_mem ?_)
    intro a b hlt
    by_contra hne
    have hb : b ∈ f.support := mem_support_iff.2 fun e => hne (by rw [e, coeff_zero])
    exact absurd hlt (not_lt.2 ((Finset.le_sup (f := fun a => w a b) (mem_support_iff.2 hne)).trans
      (Finset.le_sup (f := fun b => (f.coeff b).support.sup fun a => w a b) hb)))

end Canon.Polynomial

end
