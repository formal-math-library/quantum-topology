/-
Vector fields along maps with values in given convex sets.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Vector fields along maps with values in given convex sets

Let `γ` be a smooth map from a vector space to a manifold. If at every parameter a convex set of
tangent vectors at the point of `γ` is given, and near every parameter there are smooth choices from
these sets, then there is a smooth choice everywhere. If the map and the sets are periodic, so can
be the choice.

## Main results

* `Links5.SurfaceSkein.exists_field`: smooth vectors in given convex sets.
* `Links5.SurfaceSkein.exists_field_periodic`: periodic ones.

This file contains auxiliary lemmas only.
-/

open Set Bundle Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace Links5.SurfaceSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Vectors along a map are smooth when they are smooth as a section of the bundle pulled back. -/
theorem contMDiffAt_pullback_iff (f : ContMDiffMap 𝓘(ℝ, P) I P N ∞) {v : P → E} {p : P} :
    ContMDiffAt 𝓘(ℝ, P) (𝓘(ℝ, P).prod 𝓘(ℝ, E)) ∞
        (fun q => TotalSpace.mk' E (E := (f *ᵖ (TangentSpace I : N → Type _))) q (v q)) p ↔
      ContMDiffAt 𝓘(ℝ, P) I.tangent ∞ (fun q => (⟨f q, v q⟩ : TangentBundle I N)) p := by
  rw [contMDiffAt_totalSpace, contMDiffAt_totalSpace]
  exact and_congr (iff_of_true contMDiffAt_id f.contMDiff.contMDiffAt) Iff.rfl

variable [FiniteDimensional ℝ P]

/-- **Smooth vectors in given convex sets** along a map exist when they exist near every
parameter. -/
theorem exists_field {γ : P → N} {Q : P → Set E} (hQ : ∀ p, Convex ℝ (Q p))
    (hloc : ∀ p, ∃ v : P → E, (∀ᶠ q in 𝓝 p, v q ∈ Q q) ∧
      ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, P) I.tangent ∞ (fun q => (⟨γ q, v q⟩ : TangentBundle I N)) q) :
    ∃ v : P → E, (∀ q, v q ∈ Q q) ∧
      ContMDiff 𝓘(ℝ, P) I.tangent ∞ fun q => (⟨γ q, v q⟩ : TangentBundle I N) := by
  have hγ : ContMDiff 𝓘(ℝ, P) I ∞ γ := fun p => by
    obtain ⟨v, -, hv⟩ := hloc p
    exact (contMDiffAt_totalSpace.1 hv.self_of_nhds).1
  let f : ContMDiffMap 𝓘(ℝ, P) I P N ∞ := ⟨γ, hγ⟩
  let _ : ∀ x, AddCommGroup ((f *ᵖ (TangentSpace I : N → Type _)) x) := fun x =>
    inferInstanceAs (AddCommGroup (TangentSpace I (f x)))
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local 𝓘(ℝ, P) (n := ⊤)
    (F_fiber := E) (f *ᵖ (TangentSpace I : N → Type _)) Q hQ fun p => by
      obtain ⟨v, h₁, h₂⟩ := hloc p
      exact ⟨_, h₁.and h₂, v, fun q hq => ((contMDiffAt_pullback_iff f).2 hq.2).contMDiffWithinAt,
        fun q hq => hq.1⟩
  exact ⟨s, hs, fun p => (contMDiffAt_pullback_iff f).1 (s.contMDiff p)⟩

/-- The weights of a smooth partition of unity on the line whose members are the translates of one
function by integers. -/
theorem exists_weight : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≠ 0 → |x| < 1) ∧
    ∀ x, ∑ᶠ n : ℤ, φ (x + n) = 1 := by
  set σ := Real.smoothTransition
  refine ⟨fun x => σ (x + 1) - σ x, ?_, fun x => ?_, fun x hx => ?_, fun x => ?_⟩
  · exact (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
      Real.smoothTransition.contDiff
  · exact sub_nonneg.2 (Real.smoothTransition.monotone (by linarith))
  · contrapose! hx
    rcases le_abs.1 hx with h | h
    · simp only [σ]
      rw [Real.smoothTransition.one_of_one_le h, Real.smoothTransition.one_of_one_le (by linarith),
        sub_self]
    · simp only [σ]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]
  · have h₀ := Int.fract_nonneg x
    have h₁ := Int.fract_lt_one x
    have key : ∀ n : ℤ, σ (x + n + 1) - σ (x + n) ≠ 0 → n ∈ ({-⌊x⌋, -⌊x⌋ - 1} : Finset ℤ) := by
      intro n hn
      contrapose! hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have e : x + n = Int.fract x + ((⌊x⌋ + n : ℤ) : ℝ) := by
        rw [Int.fract]
        push_cast
        ring
      rw [e]
      rcases (show ⌊x⌋ + n ≤ -2 ∨ 1 ≤ ⌊x⌋ + n by omega) with h | h
      · have h' : ((⌊x⌋ + n : ℤ) : ℝ) ≤ -2 := by exact_mod_cast h
        simp only [σ]
        rw [Real.smoothTransition.zero_of_nonpos (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]
      · have h' : (1 : ℝ) ≤ ((⌊x⌋ + n : ℤ) : ℝ) := by exact_mod_cast h
        simp only [σ]
        rw [Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.one_of_one_le (by linarith), sub_self]
    rw [finsum_eq_sum_of_support_subset _ fun n hn => Finset.mem_coe.2 (key n hn),
      Finset.sum_pair (by omega)]
    have e : x + ((-⌊x⌋ : ℤ) : ℝ) = Int.fract x := by
      rw [Int.fract]
      push_cast
      ring
    have e' : x + ((-⌊x⌋ - 1 : ℤ) : ℝ) = Int.fract x - 1 := by
      rw [Int.fract]
      push_cast
      ring
    rw [e, e', sub_add_cancel, sub_add_sub_cancel]
    simp only [σ]
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

omit [FiniteDimensional ℝ P] in
/-- A function with a period has its integral multiples as periods. -/
theorem apply_add_int_smul {Z : Type*} {g : P → Z} {e : P} (hg : ∀ p, g (p + e) = g p) (n : ℤ)
    (p : P) : g (p + (n : ℝ) • e) = g p := by
  have h := (Function.Periodic.int_mul (f := fun x : ℝ => g (p + x • e)) (c := 1) (fun x => by
    show g (p + (x + 1) • e) = _
    rw [add_smul, one_smul, ← add_assoc, hg]) n) 0
  simpa using h

/-- **Periodic smooth vectors in given convex sets** along a periodic map exist when smooth vectors
exist near every parameter. -/
theorem exists_field_periodic {γ : P → N} {Q : P → Set E} {e : P} {l : P →L[ℝ] ℝ} (he : l e = 1)
    (hγ : ∀ p, γ (p + e) = γ p) (hQe : ∀ p, Q (p + e) = Q p) (hQ : ∀ p, Convex ℝ (Q p))
    (hloc : ∀ p, ∃ v : P → E, (∀ᶠ q in 𝓝 p, v q ∈ Q q) ∧
      ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, P) I.tangent ∞ (fun q => (⟨γ q, v q⟩ : TangentBundle I N)) q) :
    ∃ v : P → E, (∀ q, v q ∈ Q q) ∧ (∀ q, v (q + e) = v q) ∧
      ContMDiff 𝓘(ℝ, P) I.tangent ∞ fun q => (⟨γ q, v q⟩ : TangentBundle I N) := by
  obtain ⟨v, hv, hs⟩ := exists_field hQ hloc
  obtain ⟨φ, hφ, h₀, hsupp, hsum⟩ := exists_weight
  let f : ContMDiffMap 𝓘(ℝ, P) I P N ∞ := ⟨γ, fun p => (contMDiffAt_totalSpace.1 (hs p)).1⟩
  let _ : ∀ x, AddCommGroup ((f *ᵖ (TangentSpace I : N → Type _)) x) := fun x =>
    inferInstanceAs (AddCommGroup (TangentSpace I (f x)))
  have hsm := ContMDiff.finsum_section_of_locallyFinite (I := 𝓘(ℝ, P)) (F := E) (n := ∞)
    (V := (f *ᵖ (TangentSpace I : N → Type _)))
    (t := fun (n : ℤ) q => φ (l q + n) • (v (q + (n : ℝ) • e) : E)) ?_ fun n => ?_
  · refine ⟨fun q => ∑ᶠ n : ℤ, φ (l q + n) • v (q + (n : ℝ) • e), fun q => ?_, fun q => ?_,
      fun p => (contMDiffAt_pullback_iff f).1 (hsm p)⟩
    · exact (hQ q).finsum_mem (fun n => h₀ _) (hsum _) fun n _ =>
        apply_add_int_smul hQe n q ▸ hv _
    · refine Eq.trans (finsum_congr fun n => ?_) (finsum_comp_equiv (Equiv.addRight (1 : ℤ))
        (f := fun n : ℤ => φ (l q + n) • v (q + (n : ℝ) • e)))
      simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one, map_add, he, add_smul, one_smul]
      rw [add_right_comm, add_assoc (l q), add_assoc q, add_comm ((n : ℝ) • e)]
  · refine fun p => ⟨{q | |l q - l p| < 1}, ?_, (finite_Icc ⌊-l p - 2⌋ ⌈-l p + 2⌉).subset ?_⟩
    · exact (continuous_abs.comp (l.continuous.sub continuous_const)).continuousAt.eventually_lt
        continuousAt_const (by simp)
    · rintro n ⟨q, hq, hqp⟩
      have h := abs_lt.1 (hsupp _ (left_ne_zero_of_smul hq))
      have h' := abs_lt.1 (show |l q - l p| < 1 from hqp)
      exact ⟨Int.cast_le.1 ((Int.floor_le _).trans (by linarith)),
        Int.cast_le.1 (le_trans (by linarith) (Int.le_ceil (-l p + 2)))⟩
  · refine ContMDiff.smul_section (f := fun q => φ (l q + n)) ?_ fun p => ?_
    · exact (hφ.comp (l.contDiff.add contDiff_const)).contMDiff
    · refine (contMDiffAt_pullback_iff f).2 ?_
      have hc : ContDiff ℝ ∞ fun q : P => q + (n : ℝ) • e := contDiff_id.add contDiff_const
      refine ((hs (p + (n : ℝ) • e)).comp p hc.contMDiff.contMDiffAt).congr_of_eventuallyEq
        (.of_forall fun q => ?_)
      exact TotalSpace.ext (apply_add_int_smul hγ n q).symm (by rfl)

end Links5.SurfaceSkein

end
