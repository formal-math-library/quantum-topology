/-
The pole count for finite groups of unit quaternions.
-/
import Canon.Lemmas.Quaternion.FourRotation
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Sylow

/-!
# Finite groups of unit quaternions

A unit quaternion other than `±1` commutes with two square roots of `-1`, its poles. A finite
group of unit quaternions containing `-1` permutes the poles of its elements by conjugation, and
counting them leaves two possibilities: it keeps a pair of poles, or it has order `24`, `48` or
`120`, with strong bounds for the orders of its elements.

## Main results

* `Quaternion.exists_axis_or_card`: the pole count.
* `Quaternion.exists_mul_self_eq_neg_one_mem`: a square root of `-1` when `4` divides the order.
-/

open Metric Finset
open scoped Quaternion

noncomputable section

namespace Quaternion

/-- The unit quaternions form a group. -/
local instance unitGroup : Group (sphere (0 : ℍ[ℝ]) 1) := Metric.unitSphere.instGroup

/-- The unit quaternions `±1`. -/
def IsSign (a : sphere (0 : ℍ[ℝ]) 1) : Prop := (a : ℍ[ℝ]) = 1 ∨ (a : ℍ[ℝ]) = -1

theorem eq_or_neg_of_commute {u w : ℍ[ℝ]} (hu : u * u = -1) (hw : w * w = -1)
    (h : u * w = w * u) : u = w ∨ u = -w := by
  have e : (u - w) * (u + w) = 0 := by rw [sub_mul, mul_add, mul_add, hu, hw, h]; abel
  exact (mul_eq_zero.1 e).imp sub_eq_zero.1 eq_neg_of_add_eq_zero_left

theorem ne_neg_of_mul_self {u : ℍ[ℝ]} (hu : u * u = -1) : u ≠ -u := fun h => by
  have h0 : u = 0 := by
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ u, smul_eq_zero] at h
    exact h.resolve_left two_ne_zero
  rw [h0, zero_mul] at hu
  exact one_ne_zero (neg_eq_zero.1 hu.symm)

/-- A unit quaternion other than `±1` is a real combination of `1` and a square root of `-1`. -/
theorem exists_pole (a : sphere (0 : ℍ[ℝ]) 1) (ha : ¬ IsSign a) :
    ∃ (r s : ℝ) (w : ℍ[ℝ]), s ≠ 0 ∧ w * w = -1 ∧ (a : ℍ[ℝ]) = r + s • w := by
  have him : (a : ℍ[ℝ]).im ≠ 0 := fun h => ha <| by
    have he : (a : ℍ[ℝ]) = (a : ℍ[ℝ]).re := by
      conv_lhs => rw [← re_add_im (a : ℍ[ℝ]), h, add_zero]
    have hn := norm_eq_of_mem_sphere a
    rw [he, norm_coe, Real.norm_eq_abs, abs_eq zero_le_one] at hn
    rcases hn with hn | hn <;> [left; right] <;> rw [he, hn] <;> simp
  have hn : ‖(a : ℍ[ℝ]).im‖ ≠ 0 := norm_ne_zero_iff.2 him
  refine ⟨(a : ℍ[ℝ]).re, ‖(a : ℍ[ℝ]).im‖, ‖(a : ℍ[ℝ]).im‖⁻¹ • (a : ℍ[ℝ]).im, hn,
    mul_self_eq_neg_one (by simp) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]), ?_⟩
  rw [smul_smul, mul_inv_cancel₀ hn, one_smul, re_add_im]

theorem commute_pole {r s : ℝ} (w : ℍ[ℝ]) :
    ((r : ℍ[ℝ]) + s • w) * w = w * ((r : ℍ[ℝ]) + s • w) := by
  rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, coe_commutes]

theorem commute_of_commute_pole {a u w : ℍ[ℝ]} {r s : ℝ} (hs : s ≠ 0) (ha : a = r + s • w)
    (h : a * u = u * a) : w * u = u * w := by
  rw [ha, add_mul, mul_add, coe_commutes, smul_mul_assoc, mul_smul_comm, add_right_inj] at h
  exact smul_right_injective _ hs h

/-- Two poles of a unit quaternion other than `±1` are equal or opposite. -/
theorem eq_or_neg_of_pole {a : sphere (0 : ℍ[ℝ]) 1} (ha : ¬ IsSign a) {u w : ℍ[ℝ]}
    (hu : u * u = -1) (hau : (a : ℍ[ℝ]) * u = u * a) (hw : w * w = -1)
    (haw : (a : ℍ[ℝ]) * w = w * a) : u = w ∨ u = -w := by
  obtain ⟨r, s, v, hs, hv, he⟩ := exists_pole a ha
  rcases eq_or_neg_of_commute hv hu (commute_of_commute_pole hs he hau) with rfl | rfl <;>
    rcases eq_or_neg_of_commute hv hw (commute_of_commute_pole hs he haw) with h | h <;>
    simp_all [neg_eq_iff_eq_neg]

theorem conj_eq_iff_commute (a : sphere (0 : ℍ[ℝ]) 1) (u : ℍ[ℝ]) :
    (a : ℍ[ℝ]) * u * star (a : ℍ[ℝ]) = u ↔ (a : ℍ[ℝ]) * u = u * a := by
  constructor
  · intro h
    conv_rhs => rw [← h]
    rw [mul_assoc, star_mul_sphere, mul_one]
  · intro h
    rw [h, mul_assoc, mul_star_sphere, mul_one]

theorem coe_inv_eq_star (a : sphere (0 : ℍ[ℝ]) 1) :
    ((a⁻¹ : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = star (a : ℍ[ℝ]) := by
  rw [Metric.unitSphere.coe_inv]
  exact inv_eq_of_mul_eq_one_right (mul_star_sphere a)

variable (A : Subgroup (sphere (0 : ℍ[ℝ]) 1))

/-- The poles of the elements of a group other than `±1`. -/
def poles : Set ℍ[ℝ] :=
  {u | u * u = -1 ∧ ∃ a ∈ A, ¬ IsSign a ∧ (a : ℍ[ℝ]) * u = u * a}

theorem finite_poles [Finite A] : (poles A).Finite := by
  classical
  have hsub : poles A ⊆ ⋃ a ∈ {a : A | ¬ IsSign (a : sphere (0 : ℍ[ℝ]) 1)},
      {u : ℍ[ℝ] | u * u = -1 ∧ (a.1 : ℍ[ℝ]) * u = u * a.1} := fun u ⟨hu, a, ha, hs, hc⟩ =>
    Set.mem_biUnion (show (⟨a, ha⟩ : A) ∈ _ from hs) ⟨hu, hc⟩
  refine ((Set.toFinite _).biUnion fun a ha => ?_).subset hsub
  rcases Set.eq_empty_or_nonempty {u : ℍ[ℝ] | u * u = -1 ∧ (a.1 : ℍ[ℝ]) * u = u * a.1} with
    h | ⟨w, hw, haw⟩
  · rw [h]; exact Set.finite_empty
  · refine ((Set.finite_singleton (-w)).insert w).subset fun u ⟨hu, hau⟩ => ?_
    simpa using eq_or_neg_of_pole ha hu hau hw haw

theorem conj_mem_poles (a : A) {u : ℍ[ℝ]} (hu : u ∈ poles A) :
    ((a : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) * u * star ((a : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) ∈
      poles A := by
  obtain ⟨hu, b, hb, hbs, hbu⟩ := hu
  refine ⟨(conj_mul_conj _ u u).trans (by rw [hu, mul_neg, mul_one, neg_mul, mul_star_sphere]),
    a.1 * b * a.1⁻¹, A.mul_mem (A.mul_mem a.2 hb) (A.inv_mem a.2), ?_, ?_⟩
  · have hb' : (b : ℍ[ℝ]) = star (a.1 : ℍ[ℝ]) * ((a.1 * b * a.1⁻¹ : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) *
        a.1 := by
      rw [Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul, coe_inv_eq_star]
      exact (star_conj_conj a.1 _).symm
    rintro (h | h) <;> rw [h] at hb'
    · exact hbs (Or.inl (by rw [hb', mul_one, star_mul_sphere]))
    · exact hbs (Or.inr (by rw [hb', mul_neg, mul_one, neg_mul, star_mul_sphere]))
  · rw [Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul, coe_inv_eq_star, conj_mul_conj,
      conj_mul_conj, hbu]

/-- Conjugation permutes the poles. -/
local instance poleAction : MulAction A (poles A) where
  smul a u := ⟨_, conj_mem_poles A a u.2⟩
  one_smul u := Subtype.ext (show ((1 : A).1 : ℍ[ℝ]) * u * star ((1 : A).1 : ℍ[ℝ]) = u by simp)
  mul_smul a b u := Subtype.ext (show ((a * b : A).1 : ℍ[ℝ]) * u * star ((a * b : A).1 : ℍ[ℝ]) =
    (a.1 : ℍ[ℝ]) * ((b.1 : ℍ[ℝ]) * u * star (b.1 : ℍ[ℝ])) * star (a.1 : ℍ[ℝ]) by
      rw [Subgroup.coe_mul, Metric.unitSphere.coe_mul, mul_conj])

theorem smul_eq_self_iff (a : A) (u : poles A) :
    a • u = u ↔ (a.1 : ℍ[ℝ]) * u = (u : ℍ[ℝ]) * a.1 :=
  Subtype.ext_iff.trans (conj_eq_iff_commute a.1 u)

/-- Three classes of poles: the only sizes. -/
theorem pole_count {N a b c ma mb mc : ℕ} (ha : ma * a = N) (hb : mb * b = N) (hc : mc * c = N)
    (ha2 : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hmc : 3 ≤ mc) (hs : ma + mb + mc = N + 2) :
    a = 2 ∧ b = 3 ∧ ((c = 3 ∧ N = 12) ∨ (c = 4 ∧ N = 24) ∨ (c = 5 ∧ N = 60)) := by
  have h1 : ∀ {m n k : ℕ}, m * n = N → k ≤ n → m * k ≤ N := fun h h' =>
    (Nat.mul_le_mul_left _ h').trans h.le
  have ha' : a = 2 := by
    by_contra h
    have := h1 ha (show 3 ≤ a by omega)
    have := h1 hb (show 3 ≤ b by omega)
    have := h1 hc (show 3 ≤ c by omega)
    omega
  subst ha'
  have hb' : b = 3 := by
    rcases eq_or_lt_of_le hab with h | h
    · subst h; omega
    by_contra h'
    have := h1 hb (show 4 ≤ b by omega)
    have := h1 hc (show 4 ≤ c by omega)
    omega
  subst hb'
  have hc6 : c < 6 := by
    by_contra h
    have := h1 hc (show 6 ≤ c by omega)
    omega
  refine ⟨rfl, rfl, ?_⟩
  interval_cases c <;> omega

/-- Three classes of poles in any order. -/
theorem pole_count' {N a b c ma mb mc : ℕ} (ha : ma * a = N) (hb : mb * b = N) (hc : mc * c = N)
    (a2 : 2 ≤ a) (b2 : 2 ≤ b) (c2 : 2 ≤ c) (hma : 3 ≤ ma) (hmb : 3 ≤ mb) (hmc : 3 ≤ mc)
    (hs : ma + mb + mc = N + 2) :
    ∃ d : ℕ, (d = 3 ∧ N = 12 ∨ d = 4 ∧ N = 24 ∨ d = 5 ∧ N = 60) ∧
      (a = 2 ∨ a = 3 ∨ a = d) ∧ (b = 2 ∨ b = 3 ∨ b = d) ∧ (c = 2 ∨ c = 3 ∨ c = d) := by
  rcases le_total a b with h | h <;> rcases le_total b c with h' | h'
  · obtain ⟨p, q, r⟩ := pole_count ha hb hc a2 h h' hmc hs
    exact ⟨c, r, by omega⟩
  · rcases le_total a c with h'' | h''
    · obtain ⟨p, q, r⟩ := pole_count ha hc hb a2 h'' h' hmb (by omega)
      exact ⟨b, r, by omega⟩
    · obtain ⟨p, q, r⟩ := pole_count hc ha hb c2 h'' h hmb (by omega)
      exact ⟨b, r, by omega⟩
  · rcases le_total a c with h'' | h''
    · obtain ⟨p, q, r⟩ := pole_count hb ha hc b2 h h'' hmc (by omega)
      exact ⟨c, r, by omega⟩
    · obtain ⟨p, q, r⟩ := pole_count hb hc ha b2 h' h'' hma (by omega)
      exact ⟨a, r, by omega⟩
  · obtain ⟨p, q, r⟩ := pole_count hc hb ha c2 h' h hma (by omega)
    exact ⟨a, r, by omega⟩

/-- **The pole count.** A finite group of unit quaternions containing `-1` keeps a pair of
poles, or has one of three orders. -/
theorem exists_axis_or_card [Finite A] (hneg : (-1 : sphere (0 : ℍ[ℝ]) 1) ∈ A) :
    (∃ u : ℍ[ℝ], u * u = -1 ∧ ∀ a ∈ A, (a : ℍ[ℝ]) * u * star (a : ℍ[ℝ]) = u ∨
        (a : ℍ[ℝ]) * u * star (a : ℍ[ℝ]) = -u) ∨
      ∃ c : ℕ, (c = 3 ∧ Nat.card A = 24 ∨ c = 4 ∧ Nat.card A = 48 ∨ c = 5 ∧ Nat.card A = 120) ∧
        ∀ a ∈ A, ¬ IsSign a → IsSign (a ^ 2) ∨ IsSign (a ^ 3) ∨ IsSign (a ^ c) := by
  classical
  by_cases hall : ∀ a ∈ A, IsSign a
  · refine Or.inl ⟨(Complex.I : ℍ[ℝ]), by ext <;> simp, fun a ha => Or.inl ?_⟩
    rcases hall a ha with h | h <;> simp [h]
  by_cases haxis : ∃ u : ℍ[ℝ], u * u = -1 ∧ ∀ a ∈ A, (a : ℍ[ℝ]) * u * star (a : ℍ[ℝ]) = u ∨
        (a : ℍ[ℝ]) * u * star (a : ℍ[ℝ]) = -u
  · exact Or.inl haxis
  right
  push Not at hall
  obtain ⟨a₀, ha₀, hs₀⟩ := hall
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype (poles A) := (finite_poles A).fintype
  let neg : A := ⟨-1, hneg⟩
  have hone : (1 : A) ≠ neg := fun h => by
    have h' := congrArg (fun z : A => ((z.1 : ℍ[ℝ])).re) h
    simp [neg] at h'
    linarith
  let Z : Finset A := {1, neg}
  have hZ : ∀ a : A, a ∈ Z ↔ IsSign a.1 := fun a => by
    simp only [Z, Finset.mem_insert, Finset.mem_singleton, IsSign, neg]
    refine or_congr ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext (Subtype.ext h)⟩
      ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext (Subtype.ext h)⟩
  have hZc : Z.card = 2 := Finset.card_pair hone
  set P := Fintype.card (poles A) with hPdef
  set n := Fintype.card A with hndef
  have hfix1 : ∀ a ∈ Z, Fintype.card (MulAction.fixedBy (poles A) a) = P := fun a ha => by
    refine Fintype.card_congr (Equiv.subtypeUnivEquiv fun u => (smul_eq_self_iff A a u).2 ?_)
    rcases (hZ a).1 ha with h | h <;> simp [h]
  have hfix2 : ∀ a ∈ Zᶜ, Fintype.card (MulAction.fixedBy (poles A) a) = 2 := fun a ha => by
    have hs : ¬ IsSign a.1 := fun h => Finset.mem_compl.1 ha ((hZ a).2 h)
    obtain ⟨r, s, w, -, hw, he⟩ := exists_pole a.1 hs
    have haw : (a.1 : ℍ[ℝ]) * w = w * a.1 := by rw [he]; exact commute_pole w
    have hwP : w ∈ poles A := ⟨hw, a, a.2, hs, haw⟩
    have hwP' : -w ∈ poles A := ⟨(neg_mul_neg w w).trans hw, a, a.2, hs, by
      rw [mul_neg, haw, neg_mul]⟩
    have heq : MulAction.fixedBy (poles A) a =
        {(⟨w, hwP⟩ : poles A), ⟨-w, hwP'⟩} := by
      ext u
      rw [MulAction.mem_fixedBy, smul_eq_self_iff]
      refine ⟨fun h => (eq_or_neg_of_pole hs u.2.1 h hw haw).imp Subtype.ext
        (fun e => Subtype.ext e), ?_⟩
      rintro (rfl | rfl)
      · exact haw
      · show (a.1 : ℍ[ℝ]) * -w = -w * a.1
        rw [mul_neg, haw, neg_mul]
    rw [← Nat.card_eq_fintype_card, heq, Nat.card_coe_set_eq,
      Set.ncard_pair fun h => ne_neg_of_mul_self hw (congrArg Subtype.val h)]
  let Ω := Quotient (MulAction.orbitRel A (poles A))
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group A (poles A)
  rw [← Finset.sum_add_sum_compl Z, Finset.sum_congr rfl hfix1, Finset.sum_congr rfl hfix2,
    Finset.sum_const, Finset.sum_const, hZc, Finset.card_compl, hZc, smul_eq_mul, smul_eq_mul]
    at hburn
  let m : Ω → ℕ := fun o => Fintype.card (MulAction.orbit A o.out)
  let e : Ω → ℕ := fun o => Fintype.card (MulAction.stabilizer A o.out)
  have hme : ∀ o, m o * e o = n := fun o =>
    MulAction.card_orbit_mul_card_stabilizer_eq_card_group A o.out
  have hsum : ∑ o, m o = P :=
    ((Fintype.card_congr (MulAction.selfEquivSigmaOrbits A (poles A))).trans
      Fintype.card_sigma).symm
  -- each stabiliser has the signs and something else
  have hstab : ∀ o : Ω, 2 ∣ e o ∧ 4 ≤ e o := by
    intro o
    obtain ⟨hu, b, hb, hbs, hbu⟩ := o.out.2
    have hmem : ∀ a ∈ Z, a ∈ MulAction.stabilizer A o.out := fun a ha => by
      rw [MulAction.mem_stabilizer_iff, smul_eq_self_iff]
      rcases (hZ a).1 ha with h | h <;> simp [h]
    have hneg' : (⟨neg, hmem _ (by simp [Z])⟩ : MulAction.stabilizer A o.out) ^ 2 = 1 := by
      refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
      simp [neg]
    have h2 : 2 ∣ e o := by
      have ho : orderOf (⟨neg, hmem _ (by simp [Z])⟩ : MulAction.stabilizer A o.out) = 2 :=
        orderOf_eq_prime hneg' fun h => hone (congrArg Subtype.val h).symm
      rw [← ho]
      exact orderOf_dvd_card
    have h3 : ({1, neg, ⟨b, hb⟩} : Finset A).card ≤ e o := by
      rw [show e o = Nat.card (MulAction.stabilizer A o.out) from
        Nat.card_eq_fintype_card.symm, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hmem _ (by simp [Z])
      · exact hmem _ (by simp [Z])
      · exact MulAction.mem_stabilizer_iff.2 ((smul_eq_self_iff A _ _).2 hbu)
    have h3' : ({1, neg, ⟨b, hb⟩} : Finset A).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, hone, fun h => hbs ((hZ ⟨b, hb⟩).1 (by simp [Z, ← h])),
        fun h => hbs ((hZ ⟨b, hb⟩).1 (by simp [Z, ← h])), rfl⟩
    obtain ⟨k, hk⟩ := h2
    exact ⟨⟨k, hk⟩, by omega⟩
  -- no class of poles has at most two members
  have hm3 : ∀ o : Ω, 3 ≤ m o := by
    intro o
    by_contra hlt
    refine haxis ⟨o.out.1, o.out.2.1, fun a ha => ?_⟩
    obtain ⟨hu, b, hb, hbs, hbu⟩ := o.out.2
    let g : A := ⟨a, ha⟩
    let b' : A := ⟨b, hb⟩
    have hb' : b' • o.out = o.out := (smul_eq_self_iff A _ _).2 hbu
    by_cases hg : g • o.out = o.out
    · exact Or.inl (congrArg Subtype.val hg)
    have hset : ∀ v ∈ MulAction.orbit A o.out, v = o.out ∨ v = g • o.out := by
      intro v hv
      by_contra hne
      push Not at hne
      refine hlt ?_
      have h3 : ({o.out, g • o.out, v} : Set (poles A)).ncard = 3 :=
        Set.ncard_eq_three.2 ⟨_, _, _, Ne.symm hg, hne.1.symm, hne.2.symm, rfl⟩
      rw [show m o = Nat.card (MulAction.orbit A o.out) from Nat.card_eq_fintype_card.symm,
        Nat.card_coe_set_eq, ← h3]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro x (rfl | rfl | rfl)
      exacts [MulAction.mem_orbit_self _, MulAction.mem_orbit _ _, hv]
    rcases hset (b' • g • o.out)
      (by rw [← mul_smul]; exact MulAction.mem_orbit _ _) with h | h
    · exact absurd (smul_left_cancel b' (h.trans hb'.symm)) hg
    · have hgu := (smul_eq_self_iff A _ _).1 h
      rcases eq_or_neg_of_pole hbs (g • o.out).2.1 hgu o.out.2.1 hbu with e' | e'
      · exact absurd (Subtype.ext e') hg
      · exact Or.inr e'
  obtain ⟨N, hN⟩ : 2 ∣ n := by
    have ho : orderOf neg = 2 :=
      orderOf_eq_prime (Subtype.ext (Subtype.ext (by simp [neg]))) hone.symm
    rw [← ho]
    exact orderOf_dvd_card
  have hne' : ∀ o, ∃ k, 2 ≤ k ∧ e o = 2 * k ∧ m o * k = N := fun o => by
    obtain ⟨⟨k, hk⟩, h4⟩ := hstab o
    refine ⟨k, by omega, hk, ?_⟩
    have h' := hme o
    rw [hk, hN, mul_left_comm] at h'
    exact Nat.eq_of_mul_eq_mul_left two_pos h'
  choose k hk2 hek hmk using hne'
  have hN2 : 2 ≤ N := by
    have : ({1, neg, ⟨a₀, ha₀⟩} : Finset A).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, hone, fun h => hs₀ ((hZ ⟨a₀, ha₀⟩).1 (by simp [Z, ← h])),
        fun h => hs₀ ((hZ ⟨a₀, ha₀⟩).1 (by simp [Z, ← h])), rfl⟩
    have := Finset.card_le_univ ({1, neg, ⟨a₀, ha₀⟩} : Finset A)
    omega
  have heq : P + 2 * N = Fintype.card Ω * N + 2 := by
    replace hburn : 2 * P + (n - 2) * 2 = Fintype.card Ω * n := hburn
    rw [hN] at hburn
    have : (2 * N - 2) * 2 = 4 * N - 4 := by omega
    have : Fintype.card Ω * (2 * N) = 2 * (Fintype.card Ω * N) := by ring
    omega
  have hupper : 2 * P ≤ Fintype.card Ω * N := by
    rw [← hsum, Finset.mul_sum, ← smul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun o _ => ?_
    rw [mul_comm, ← hmk o]
    exact Nat.mul_le_mul_left _ (hk2 o)
  have hlower : Fintype.card Ω * 3 ≤ P := by
    rw [← hsum, ← smul_eq_mul, ← Finset.card_univ]
    exact Finset.card_nsmul_le_sum _ _ _ fun o _ => hm3 o
  have hr : Fintype.card Ω = 3 := by
    have : Fintype.card Ω < 4 := by
      by_contra h
      have := Nat.mul_le_mul_right N (not_lt.1 h)
      omega
    interval_cases h : Fintype.card Ω <;> omega
  let σ := (Fintype.equivFinOfCardEq hr).symm
  rw [← hsum, ← σ.sum_comp, Fin.sum_univ_three, hr] at heq
  have hord : ∃ c : ℕ, (c = 3 ∧ N = 12 ∨ c = 4 ∧ N = 24 ∨ c = 5 ∧ N = 60) ∧
      ∀ o, k o = 2 ∨ k o = 3 ∨ k o = c := by
    have e0 := hmk (σ 0); have e1 := hmk (σ 1); have e2 := hmk (σ 2)
    have t0 := hm3 (σ 0); have t1 := hm3 (σ 1); have t2 := hm3 (σ 2)
    have l0 := hk2 (σ 0); have l1 := hk2 (σ 1); have l2 := hk2 (σ 2)
    obtain ⟨c, hc, d0, d1, d2⟩ := pole_count' e0 e1 e2 l0 l1 l2 t0 t1 t2 (by omega)
    refine ⟨c, hc, fun o => ?_⟩
    obtain ⟨i, rfl⟩ := σ.surjective o
    fin_cases i <;> assumption
  obtain ⟨c, hc, hk⟩ := hord
  refine ⟨c, by rw [Nat.card_eq_fintype_card, ← hndef, hN]; omega, fun a ha hs => ?_⟩
  obtain ⟨r, s, w, -, hw, he⟩ := exists_pole a hs
  have haw : (a : ℍ[ℝ]) * w = w * a := by rw [he]; exact commute_pole w
  let p : poles A := ⟨w, hw, a, ha, hs, haw⟩
  let o : Ω := Quotient.mk _ p
  obtain ⟨g, hg⟩ : ∃ g : A, g • o.out = p := by
    have h : o.out ∈ MulAction.orbit A p := Quotient.exact o.out_eq
    exact MulAction.mem_orbit_symm.1 h
  have hmemh : g⁻¹ * ⟨a, ha⟩ * g ∈ MulAction.stabilizer A o.out := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hg, (smul_eq_self_iff A _ p).2 haw,
      ← hg, inv_smul_smul]
  have hp : ((⟨a, ha⟩ : A) ^ k o) ^ 2 = 1 := by
    have h : (⟨_, hmemh⟩ : MulAction.stabilizer A o.out) ^ e o = 1 := pow_card_eq_one
    have h' : (g⁻¹ * ⟨a, ha⟩ * g) ^ e o = 1 := congrArg Subtype.val h
    have hc' : (g⁻¹ * ⟨a, ha⟩ * g⁻¹⁻¹) ^ e o = 1 := by rwa [inv_inv]
    rw [conj_pow, inv_inv, mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right, hek o, mul_comm,
      pow_mul] at hc'
    exact hc'
  have hsign : IsSign (a ^ k o) := by
    have h : ((a ^ k o : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) * (a ^ k o : sphere (0 : ℍ[ℝ]) 1) = 1 := by
      have := congrArg (fun z : A => ((z.1 : ℍ[ℝ]))) hp
      simpa [sq] using this
    exact mul_self_eq_one_iff.1 h
  rcases hk o with h | h | h <;> rw [h] at hsign
  exacts [Or.inl hsign, Or.inr (Or.inl hsign), Or.inr (Or.inr hsign)]

/-- A finite group of unit quaternions of order divisible by four contains a square root of
`-1`. -/
theorem exists_mul_self_eq_neg_one_mem [Finite A] (h : 4 ∣ Nat.card A) :
    ∃ a ∈ A, (a : ℍ[ℝ]) * a = -1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime 2 (n := 2) (G := A) (by norm_num; exact h)
  by_contra hno
  push Not at hno
  have hsign : ∀ x : K, (x.1.1 : ℍ[ℝ]) = 1 ∨ (x.1.1 : ℍ[ℝ]) = -1 := fun x => by
    have hx : x ^ (2 ^ 2) = 1 := by rw [← hK]; exact pow_card_eq_one'
    have hx' : ((x.1.1 : ℍ[ℝ]) * x.1.1) * ((x.1.1 : ℍ[ℝ]) * x.1.1) = 1 := by
      have := congrArg (fun z : K => (z.1.1 : ℍ[ℝ])) hx
      simpa [pow_succ, mul_assoc] using this
    rcases mul_self_eq_one_iff.1 hx' with h1 | h1
    · exact mul_self_eq_one_iff.1 h1
    · exact absurd h1 (hno _ x.1.2)
  have hle : Nat.card K ≤ 2 := by
    have : ∀ x : K, (x.1.1 : ℍ[ℝ]) ∈ ({1, -1} : Set ℍ[ℝ]) := hsign
    have hinj : Function.Injective fun x : K => (⟨_, this x⟩ : ({1, -1} : Set ℍ[ℝ])) :=
      fun x y h => Subtype.ext (Subtype.ext (Subtype.ext (congrArg Subtype.val h :)))
    refine (Nat.card_le_card_of_injective _ hinj).trans ?_
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_insert_le _ _).trans (by simp)
  omega

end Quaternion

end
