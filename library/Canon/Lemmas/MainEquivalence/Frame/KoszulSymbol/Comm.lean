import Canon.Lemmas.MainEquivalence.Frame.KoszulSymbol.Deriv
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Finiteness.Ideal

open CochainComplex

namespace Koszul

variable {n : ℕ} {S G : Type*} [CommRing S] [AddCommGroup G] [Module S G]

/-- The differential for the multiplications by elements of a commutative ring. -/
abbrev smulDeriv (η : Fin n → S) : Module.End S (Finset (Fin n) → G) :=
  deriv fun i => LinearMap.lsmul S G (η i)

theorem smulDeriv_apply (η : Fin n → S) (a : Finset (Fin n) → G) (t : Finset (Fin n)) :
    smulDeriv η a t = ∑ i ∈ t, koszulSign t i • η i • a (t.erase i) := deriv_apply _ _ _

theorem smulDeriv_smulDeriv (η : Fin n → S) (a : Finset (Fin n) → G) :
    smulDeriv η (smulDeriv η a) = 0 :=
  deriv_deriv (fun _ _ => LinearMap.ext fun _ => smul_comm _ _ _) a

/-- Multiples of cocycles by elements of the ideal of the operators are coboundaries. -/
theorem span_smul_ker_le (η : Fin n → S) : Ideal.span (Set.range η) •
    LinearMap.ker (smulDeriv (G := G) η) ≤ LinearMap.range (smulDeriv (G := G) η) := by
  refine Submodule.smul_le.2 fun r hr z hz => ?_
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨i, rfl⟩ := hr
    refine ⟨contract (R := S) i z, funext fun t => ?_⟩
    have h1 := deriv_contract_add (fun i => LinearMap.lsmul S G (η i)) i z t
    rw [LinearMap.mem_ker.1 hz, map_zero, Pi.zero_apply, add_zero] at h1
    exact h1
  | zero => rw [zero_smul]; exact zero_mem _
  | add r s _ _ hr hs => rw [add_smul]; exact add_mem hr hs
  | smul c r _ hr => rw [smul_assoc]; exact Submodule.smul_mem _ _ hr

/-- The map from the complex for higher powers. -/
def raise (η : Fin n → S) (μ : Fin n → ℕ) : Module.End S (Finset (Fin n) → G) :=
  LinearMap.pi fun t => LinearMap.lsmul S G (∏ i ∈ tᶜ, η i ^ μ i) ∘ₗ LinearMap.proj t

theorem raise_apply (η : Fin n → S) (μ : Fin n → ℕ) (a : Finset (Fin n) → G)
    (t : Finset (Fin n)) : raise η μ a t = (∏ i ∈ tᶜ, η i ^ μ i) • a t := rfl

theorem smulDeriv_raise (η : Fin n → S) (ν μ : Fin n → ℕ) (a : Finset (Fin n) → G) :
    smulDeriv (fun i => η i ^ ν i) (raise η μ a) =
      raise η μ (smulDeriv (fun i => η i ^ (ν i + μ i)) a) := by
  funext t
  simp only [smulDeriv_apply, raise_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.compl_erase, Finset.prod_insert (Finset.notMem_compl.2 hi), smul_comm (∏ j ∈ tᶜ, _),
    smul_smul, smul_smul, pow_add]
  ring_nf

/-- **The cohomology for high powers** maps to zero in that for lower ones, but for the top
degree. -/
theorem exists_raise_mem_range [IsNoetherianRing S] [Module.Finite S G] (η : Fin n → S) (k : ℕ) :
    ∃ l, ∀ a : Finset (Fin n) → G, smulDeriv (fun i => η i ^ (k + l)) a = 0 → a Finset.univ = 0 →
      raise η (fun _ => l) a ∈ LinearMap.range (smulDeriv (G := G) fun i => η i ^ k) := by
  set J := Ideal.span (Set.range η)
  obtain ⟨p, hp⟩ : ∃ p, J ^ p ≤ Ideal.span (Set.range fun i => η i ^ k) := by
    refine Ideal.exists_pow_le_of_le_radical_of_fg (Ideal.span_le.2 ?_)
      ⟨(Set.finite_range η).toFinset, by simp [J]⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨k, Ideal.subset_span ⟨i, rfl⟩⟩
  obtain ⟨c, hc⟩ := J.exists_pow_inf_eq_pow_smul
    (LinearMap.ker (smulDeriv (G := G) fun i => η i ^ k))
  refine ⟨c + p, fun a ha h0 => ?_⟩
  have h1 : raise η (fun _ => c + p) a ∈ J ^ (c + p) • (⊤ : Submodule S (Finset (Fin n) → G)) := by
    have h2 : raise η (fun _ => c + p) a =
        ∑ t, (∏ i ∈ tᶜ, η i ^ (c + p)) • Pi.single (M := fun _ => G) t (a t) := by
      funext t
      rw [Finset.sum_apply, Finset.sum_eq_single t]
      · simp [raise_apply]
      · intro s _ hs
        simp [Pi.single_eq_of_ne hs.symm]
      · simp
    rw [h2]
    refine sum_mem fun t _ => ?_
    obtain rfl | ht := eq_or_ne t Finset.univ
    · simp [h0]
    obtain ⟨i, hi⟩ : tᶜ.Nonempty := by
      rwa [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [← Finset.mul_prod_erase _ _ hi]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _)
  have h2 : raise η (fun _ => c + p) a ∈ LinearMap.ker (smulDeriv (G := G) fun i => η i ^ k) := by
    rw [LinearMap.mem_ker, smulDeriv_raise η fun _ => k, ha, map_zero]
  have h3 := Submodule.mem_inf.2 ⟨h1, h2⟩
  rw [hc (c + p) (Nat.le_add_right c p), Nat.add_sub_cancel_left] at h3
  exact span_smul_ker_le _ (Submodule.smul_mono hp inf_le_right h3)

/-- If a finite submodule is contained in its multiple by an ideal, then an element of any ideal
with the same radical fixes it. -/
theorem exists_smul_eq {T : Submodule S G} (hT : T.FG) {J J' : Ideal S} (hJ : J.FG)
    (hJJ : J ≤ J'.radical) (h : T ≤ J • T) : ∃ s ∈ J', ∀ x ∈ T, s • x = x := by
  obtain ⟨r, hr, h1⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul J T hT h
  obtain ⟨p, hp⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJJ hJ
  refine ⟨(1 - r) ^ p, hp (Ideal.pow_mem_pow ?_ p), fun x hx => ?_⟩
  · rw [← neg_sub]
    exact neg_mem hr
  · have h2 : (1 - r) • x = x := by rw [sub_smul, one_smul, h1 x hx, sub_zero]
    clear hp
    induction p with
    | zero => rw [pow_zero, one_smul]
    | succ p ih => rw [pow_succ, mul_smul, h2, ih]

end Koszul
