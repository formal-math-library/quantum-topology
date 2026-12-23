/-
The sum of the translates of a potential over an abelian subgroup modulo a power of an element.
-/
import Canon.Lemmas.Manifold3.AnnulusLemma.Nesting
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# The sum of a potential over an abelian subgroup

A potential on the parts that is invariant under a power `a ^ k`, separates two parts at finitely
many cosets of its powers only and differs at `l` and `r`, which `a` fixes, but at no translate
of them by an element of the abelian subgroup `A` that is not a power of `a`, sums over the cosets
of `A` to a strip potential: the sum is translated along `A`.

## Main results

* `Manifold3.exists_isStripPotential`: the strip potential.
-/

open TorusTheorem

universe u v

namespace Manifold3

variable {G : Type v} {W : Type u} [Group G] [MulAction G W]

/-- **The strip potential of a potential that jumps at one strip.**  The sum over the cosets is
translated along `A`; two parts that no translate by `A` separates have one value. -/
theorem exists_isStripPotential {A : Subgroup G} {a b : G} {l r : W} {Φ : W → ℚ} {k : ℤ}
    (haA : a ∈ A) (hbA : b ∈ A) (hcomm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (hgen : ∀ g ∈ A, ∃ i j : ℤ, g = a ^ i * b ^ j) (hb : b • l = r ∨ b = 1)
    (hord : ∀ n : ℤ, n ≠ 0 → a ^ n ≠ 1) (hl : a • l = l) (hr : a • r = r)
    (hinv : ∀ w, Φ (a ^ k • w) = Φ w)
    (hcross : ∀ w w', ∃ F : Finset G, ∀ g, Φ (g • w) ≠ Φ (g • w') →
      ∃ f ∈ F, g * f⁻¹ ∈ Subgroup.zpowers (a ^ k))
    (hne : Φ l ≠ Φ r) (honly : ∀ t ∈ A, t ∉ Subgroup.zpowers a → Φ (t • l) = Φ (t • r))
    (hmal : ∀ (g : G) (i j : ℤ), i ≠ 0 → g * a ^ i * g⁻¹ = a ^ j → g ∈ A)
    (hcut : ∀ S : Set W, IsCut (⊥ : Subgroup G) S → S = ∅ ∨ S = Set.univ) :
    ∃ φ χ, IsStripPotential W A a φ χ l r ∧
      ∀ w w', (∀ t ∈ A, Φ (t • w) = Φ (t • w')) → φ w = φ w' := by
  classical
  wlog hlt : Φ l < Φ r generalizing Φ with H
  · obtain ⟨φ, χ, hφ, hconst⟩ := H (Φ := fun w => -Φ w) (fun w => by simp only [hinv])
      (fun w w' => by simpa only [ne_eq, neg_inj] using hcross w w')
      (fun e => hne (neg_inj.1 e)) (fun t ht ht' => by simp only [honly t ht ht'])
      (by have := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne); linarith)
    exact ⟨φ, χ, hφ, fun w w' hw => hconst w w' fun t ht => by simp only [hw t ht]⟩
  set H := Subgroup.zpowers (a ^ k) with hH
  have hHA : H ≤ A := Subgroup.zpowers_le.2 (A.zpow_mem haA k)
  have hΦH : ∀ h ∈ H, ∀ w, Φ (h • w) = Φ w := by
    rintro _ ⟨n, rfl⟩
    show ∀ w, Φ ((a ^ k) ^ n • w) = Φ w
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => exact fun w => by rw [zpow_add_one, mul_smul, ih, hinv]
    | pred n ih =>
      exact fun w => by rw [zpow_sub_one, mul_smul, ih, ← hinv, smul_inv_smul]
  let Q := A ⧸ H.subgroupOf A
  let f : W → Q → ℚ := fun w => Quotient.lift (fun t : A => Φ ((t : G) • w) - Φ ((t : G) • l))
    fun s t hst => by
      have hst : s⁻¹ * t ∈ H.subgroupOf A := QuotientGroup.leftRel_apply.1 hst
      rw [Subgroup.mem_subgroupOf] at hst
      have e : ((s⁻¹ * t : A) : G) * s = t := by
        rw [hcomm _ (s⁻¹ * t).2 _ s.2]
        simp
      rw [← e]
      simp only [mul_smul, hΦH _ hst]
  have hf : ∀ w (t : A), f w (QuotientGroup.mk t) = Φ ((t : G) • w) - Φ ((t : G) • l) :=
    fun w t => rfl
  have hfin : ∀ w, (Function.support (f w)).Finite := fun w => by
    obtain ⟨F, hF⟩ := hcross w l
    refine ((F.finite_toSet.preimage Subtype.val_injective.injOn).image
      (fun t : A => (QuotientGroup.mk t : Q))).subset fun q hq => ?_
    induction q using QuotientGroup.induction_on with
    | H t =>
      rw [Function.mem_support, hf, sub_ne_zero] at hq
      obtain ⟨g, hg, htg⟩ := hF _ hq
      have hgA : g ∈ A := by
        simpa using A.mul_mem (A.inv_mem (hHA htg)) t.2
      refine ⟨⟨g, hgA⟩, hg, QuotientGroup.eq.2 ?_⟩
      rw [Subgroup.mem_subgroupOf]
      show g⁻¹ * (t : G) ∈ H
      rwa [hcomm _ (A.inv_mem hgA) _ t.2]
  let φ : W → ℚ := fun w => ∑ᶠ q, f w q
  have htr : ∀ g ∈ A, ∀ w, φ (g • w) = φ w + φ (g • l) := by
    intro g hg w
    have hshift : φ (g • w) - φ (g • l) = φ w := by
      rw [show φ (g • w) - φ (g • l) = ∑ᶠ q, (f (g • w) q - f (g • l) q) from
        (finsum_sub_distrib (hfin _) (hfin _)).symm]
      refine finsum_eq_of_bijective (fun q : Q => MulAction.toPerm (⟨g, hg⟩ : A) q)
        (MulAction.toPerm (⟨g, hg⟩ : A)).bijective fun q => ?_
      induction q using QuotientGroup.induction_on with
      | H t =>
        show _ = f w (QuotientGroup.mk (⟨g, hg⟩ * t))
        rw [hf, hf, hf]
        show _ = Φ ((g * (t : G)) • w) - Φ ((g * (t : G)) • l)
        rw [hcomm g hg _ t.2, mul_smul, mul_smul]
        ring
    linarith
  have hφl : φ l = 0 := by simp only [φ, finsum_eq_zero_of_forall_eq_zero fun q => show f l q = 0 by
    induction q using QuotientGroup.induction_on with | H t => rw [hf, sub_self]]
  have hal : φ (a • l) = 0 := by rw [hl, hφl]
  have hzl : ∀ i : ℤ, a ^ i • l = l ∧ a ^ i • r = r := fun i =>
    ⟨MulAction.mem_stabilizer_iff.1 (Subgroup.zpow_mem _ (MulAction.mem_stabilizer_iff.2 hl) i),
      MulAction.mem_stabilizer_iff.1 (Subgroup.zpow_mem _ (MulAction.mem_stabilizer_iff.2 hr) i)⟩
  -- the jump
  have hpos : 0 < φ r := by
    have hnonneg : ∀ q, 0 ≤ f r q := fun q => by
      induction q using QuotientGroup.induction_on with
      | H t =>
        rw [hf]
        by_cases ht : (t : G) ∈ Subgroup.zpowers a
        · obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 ht
          rw [← hi, (hzl i).1, (hzl i).2]
          linarith
        · rw [honly _ t.2 ht, sub_self]
    refine finsum_pos (f := f r) hnonneg ⟨(1 : A), ?_⟩ (hfin r)
    show 0 < f r (QuotientGroup.mk 1)
    rw [hf]
    simpa using hlt
  have hrl : φ r - φ l = φ r := by rw [hφl, sub_zero]
  have hab : ∀ i j : ℤ, φ ((a ^ i * b ^ j) • l) = j * φ (b • l) := fun i j => by
    have hA' : a ^ i * b ^ j = b ^ j * a ^ i :=
      hcomm _ (A.zpow_mem haA i) _ (A.zpow_mem hbA j)
    rw [hA', mul_smul, (hzl i).1]
    induction j using Int.induction_on with
    | zero => simp [hφl]
    | succ n ih =>
      rw [zpow_add_one, mul_smul, htr _ (A.zpow_mem hbA _), ih]
      · push_cast; ring
      · exact hcomm _ (A.zpow_mem haA i) _ (A.zpow_mem hbA _)
    | pred n ih =>
      have hinvb : φ (b⁻¹ • l) = -φ (b • l) := by
        have := htr b hbA (b⁻¹ • l)
        rw [smul_inv_smul, hφl] at this
        linarith
      rw [zpow_sub_one, mul_smul, htr _ (A.zpow_mem hbA _), ih, hinvb]
      · push_cast; ring
      · exact hcomm _ (A.zpow_mem haA i) _ (A.zpow_mem hbA _)
  refine ⟨φ, fun g => φ (g • l), ⟨haA, hord, hl, hr, htr, fun g hg => ?_, fun g hg h0 => ?_,
    by rw [hφl]; exact hpos, fun w w' => ?_, hmal, hcut⟩, fun w w' hw => ?_⟩
  · obtain ⟨i, j, rfl⟩ := hgen g hg
    rcases hb with hb | rfl
    · exact ⟨j, by rw [hrl, hab, hb]⟩
    · exact ⟨0, by simp [(hzl i).1, hφl]⟩
  · obtain ⟨i, j, rfl⟩ := hgen g hg
    rcases hb with hb | rfl
    · rw [hab, hb, mul_eq_zero, or_iff_left hpos.ne'] at h0
      obtain rfl : j = 0 := by exact_mod_cast h0
      exact ⟨i, by simp⟩
    · exact ⟨i, by simp⟩
  · obtain ⟨F, hF⟩ := hcross w w'
    refine ⟨F, fun g hg => ?_⟩
    by_contra! hnot
    refine hg (finsum_congr fun q => ?_)
    induction q using QuotientGroup.induction_on with
    | H t =>
      rw [hf, hf, sub_left_inj, ← mul_smul, ← mul_smul]
      by_contra hne'
      obtain ⟨x, hx, hgx⟩ := hF _ hne'
      refine hnot x hx ?_
      have := A.mul_mem (A.inv_mem t.2) (hHA hgx)
      simpa [mul_assoc] using this
  · refine finsum_congr fun q => ?_
    induction q using QuotientGroup.induction_on with | H t => rw [hf, hf, hw _ t.2]

end Manifold3
