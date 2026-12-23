/-
The group of a small chamber with an annular wall.
-/
import Canon.Lemmas.LowDimensionalTopology.Homeo.Chambers.Horizontal
import Canon.Lemmas.LowDimensionalTopology.Homeo.Chambers.SmallVertex

/-!
# Moebius chambers

Let the mirror group of a chamber have an annular end of index two, and let its even part be
torsion free but not commutative.  Squares of even elements lie in the end, so they commute and
there are just two reflections.  The core of the end fixes both, the group of the chamber is
cyclic, and its mirror has the subgroup of index two: the mirror group is a Moebius vertex over
the end.

## Main results

* `LowDimensionalTopology.MirrorGroup.exists_isMoebiusVertex_of_annulus`.
* `LowDimensionalTopology.MirrorGroup.exists_isMirroredCusp_of_even`: a toral wall with mirrors.

This file contains auxiliary lemmas only.
-/

open DihedralGroup LowDimensionalTopology.GraphSystems

noncomputable section

namespace LowDimensionalTopology.MirrorGroup

/-- A subgroup of index two is no proper part of one of index two. -/
theorem eq_of_le_of_index_two {K : Type*} [Group K] {A B : Subgroup K} (hAB : A ≤ B)
    (hA : A.index = 2) (hB : B.index = 2) : A = B := by
  refine le_antisymm hAB fun x hx => by_contra fun hxA => ?_
  obtain ⟨y, hy⟩ : ∃ y, y ∉ B := by
    by_contra! hall
    rw [(Subgroup.eq_top_iff' B).2 hall, Subgroup.index_top] at hB
    omega
  have hxy : x⁻¹ * y ∈ A :=
    (Subgroup.mul_mem_iff_of_index_two hA).2 (iff_of_false (by simpa using hxA)
      fun h => hy (hAB h))
  exact hy (by simpa using mul_mem hx (hAB hxy))

/-- A group without torsion with a cyclic normal subgroup of index two or one that is centralised
is cyclic. -/
theorem exists_generator_of_commute {G : Type*} [Group G] (hG : ∀ x : G, x * x = 1 → x = 1)
    {g u : G} (hu : Commute u g) (huu : u * u ∈ Subgroup.zpowers g)
    (hcov : ∀ x, x ∈ Subgroup.zpowers g ∨ u⁻¹ * x ∈ Subgroup.zpowers g) :
    ∃ v : G, ∀ x, x ∈ Subgroup.zpowers v := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 huu
  rcases Int.even_or_odd k with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · have hug : u = g ^ l := by
      refine mul_inv_eq_one.1 (hG _ ?_)
      calc u * (g ^ l)⁻¹ * (u * (g ^ l)⁻¹) = u * ((g ^ l)⁻¹ * u) * (g ^ l)⁻¹ := by group
        _ = u * u * ((g ^ l)⁻¹ * (g ^ l)⁻¹) := by
          rw [((hu.zpow_right l).inv_right).symm.eq]; group
        _ = 1 := by rw [← hk, zpow_add]; group
    refine ⟨g, fun x => (hcov x).elim id fun hx => ?_⟩
    rw [hug] at hx
    simpa using mul_mem (zpow_mem (Subgroup.mem_zpowers g) l) hx
  · set v := u * (g ^ l)⁻¹
    have hv : v * v = g := by
      calc v * v = u * ((g ^ l)⁻¹ * u) * (g ^ l)⁻¹ := by simp only [v]; group
        _ = u * u * ((g ^ l)⁻¹ * (g ^ l)⁻¹) := by
          rw [((hu.zpow_right l).inv_right).symm.eq]; group
        _ = g := by rw [← hk]; group
    have hg : Subgroup.zpowers g ≤ Subgroup.zpowers v :=
      Subgroup.zpowers_le.2 (hv ▸ mul_mem (Subgroup.mem_zpowers v) (Subgroup.mem_zpowers v))
    refine ⟨v, fun x => (hcov x).elim (fun hx => hg hx) fun hx => ?_⟩
    have hu' : u ∈ Subgroup.zpowers v := by
      have := mul_mem (Subgroup.mem_zpowers v) (hg (zpow_mem (Subgroup.mem_zpowers g) l))
      rwa [show v * g ^ l = u by simp [v]] at this
    simpa using mul_mem hu' (hg hx)

variable {G ι : Type*} [Group G] {H : ι → Subgroup G} {μ : AnnulusEnd →* MirrorGroup H}

/-- Without involutions below, an involution of the mirror group lies over the unit. -/
theorem toBase_eq_one_of_sq (hG : ∀ g : G, g * g = 1 → g = 1) {x : MirrorGroup H}
    (hx : x * x = 1) : toBase H x = 1 :=
  hG _ (by rw [← map_mul, hx, map_one])

/-- The reflections of an annular end are involutions. -/
theorem annulusEnd_sr_mul_self (μ : AnnulusEnd →* MirrorGroup H) (i : ZMod 0) :
    μ (1, sr i) * μ (1, sr i) = 1 := by
  rw [← map_mul, Prod.mk_mul_mk, one_mul, sr_mul_self]
  exact map_one μ

/-- An annular end lies over the powers of its core. -/
theorem range_le_comap_of_core (hG : ∀ g : G, g * g = 1 → g = 1) {K : Subgroup G}
    (hK : toBase H (μ (Multiplicative.ofAdd 1, 1)) ∈ K) : μ.range ≤ K.comap (toBase H) := by
  rintro _ ⟨⟨t, y⟩, rfl⟩
  have hs : ∀ i, toBase H (μ (1, sr i)) = 1 := fun i =>
    toBase_eq_one_of_sq hG (annulusEnd_sr_mul_self μ i)
  have hy : toBase H (μ (1, y)) = 1 := by
    rcases y with i | i
    · rw [show ((1, r i) : AnnulusEnd) = (1, sr 0) * (1, sr i) by simp, map_mul, map_mul, hs, hs,
        one_mul]
    · exact hs i
  rw [Subgroup.mem_comap,
    show ((t, y) : AnnulusEnd) = (Multiplicative.ofAdd 1, 1) ^ t.toAdd * (1, y) by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_mul, Prod.pow_fst, mul_one, ← ofAdd_zsmul, smul_eq_mul, ofAdd_toAdd]
      · simp, map_mul, map_mul, hy, mul_one, map_zpow, map_zpow]
  exact zpow_mem hK _

/-- Of a group without elements the mirror group is even: an odd element names a letter. -/
theorem nonempty_of_odd {x : MirrorGroup H} (hx : parity H x ≠ 1) : Nonempty ι := by
  by_contra hι
  rw [not_nonempty_iff] at hι
  refine hx ?_
  clear hx
  induction x using induction_left H with
  | one => exact map_one _
  | incl_mul g x ih => rw [map_mul, parity_incl, one_mul, ih]
  | mirror_mul j => exact isEmptyElim j

/-- Reflections of different letters differ. -/
theorem injective_reflection : Function.Injective (reflection H) := fun s t h => by
  have hw : ∀ s : Letter H, word (reflection H s) = [s] := fun s => by
    conv_lhs => rw [← mul_one (reflection H s), word_reflection_mul, ← map_one (incl H), word_incl]
    rfl
  have h1 := congrArg word h
  rw [hw, hw, List.cons.injEq] at h1
  exact h1.1

/-- **When the even elements lie below there is one mirror, over everything.** -/
theorem exists_isMirroredCusp_of_even (hG : ∀ g : G, g * g = 1 → g = 1) {x : MirrorGroup H}
    (hx : parity H x ≠ 1) (heven : ∀ y, parity H y = 1 → y ∈ (incl H).range) :
    ∃ j, Fibred.IsMirroredCusp (incl H).range (mirror H j) := by
  have hone : ∀ s t : Letter H, s = t := fun s t => injective_reflection (by
    obtain ⟨g, hg⟩ := heven (reflection H s * reflection H t)
      (by rw [map_mul, parity_reflection, parity_reflection]; decide)
    have hg1 : g = 1 := by simpa using congrArg (toBase H) hg
    rw [hg1, map_one] at hg
    exact (eq_inv_of_mul_eq_one_left hg.symm).trans
      (inv_eq_of_mul_eq_one_right (reflection_mul_self t)))
  obtain ⟨j⟩ := nonempty_of_odd hx
  refine ⟨j, isMirroredCusp (fun i i' => congrArg Sigma.fst
    (hone (baseLetter H i) (baseLetter H i'))) j ((Subgroup.eq_top_iff' _).2 fun g => ?_) hG⟩
  have hq := hone (baseLetter H j) ⟨j, (g : G ⧸ H j)⟩
  simp only [baseLetter, Sigma.mk.injEq, heq_eq_eq, true_and, QuotientGroup.eq] at hq
  simpa using hq

/-- With squares of even elements commuting there are two letters. -/
theorem exists_two_letters_of_commute_sq (hG : ∀ g : G, g * g = 1 → g = 1) {r₀ r₁ : MirrorGroup H}
    (h₀ : r₀ * r₀ = 1) (h₁ : r₁ * r₁ = 1) (hp₀ : parity H r₀ ≠ 1) (hp₁ : parity H r₁ ≠ 1)
    (hne : r₀ ≠ r₁)
    (hsq : ∀ x y, parity H x = 1 → parity H y = 1 → Commute (x * x) (y * y)) :
    ∃ a b : Letter H, a ≠ b ∧ ∀ s, s = a ∨ s = b := by
  obtain ⟨j⟩ := nonempty_of_odd hp₀
  set a := baseLetter H j
  obtain ⟨b, hb⟩ : ∃ b, b ≠ a := by
    by_contra! hall
    have key : ∀ x : MirrorGroup H, toBase H x = 1 → parity H x ≠ 1 → x = reflection H a := by
      intro x hx hp
      obtain ⟨n, hn | hn⟩ := wordVal_of_two_letters (a := a) (b := a)
        (fun s => Or.inl (hall s)) (word x) <;>
        rw [wordVal_word_of_toBase_eq_one hx, reflection_mul_self, one_zpow] at hn
      · exact absurd (by rw [hn, map_one]) hp
      · rw [hn, one_mul]
    exact hne ((key r₀ (toBase_eq_one_of_sq hG h₀) hp₀).trans
      (key r₁ (toBase_eq_one_of_sq hG h₁) hp₁).symm)
  refine ⟨a, b, hb.symm, fun s => by_contra fun hs => ?_⟩
  push Not at hs
  refine not_commute_pow (H := H) (s := a) (s₁ := b) (s₂ := s) hb.symm hs.1.symm hs.2.symm
    two_pos two_pos ?_
  have hev : ∀ t, parity H (reflection H a * reflection H t) = 1 := fun t => by
    rw [map_mul, parity_reflection, parity_reflection]
    decide
  simpa only [pow_two] using hsq _ _ (hev b) (hev s)

variable {a b : Letter H}

/-- With two letters an even element is a power of their product times an element below. -/
theorem exists_eq_zpow_mul_incl (hall : ∀ s, s = a ∨ s = b) {x : MirrorGroup H}
    (hx : parity H x = 1) :
    ∃ n : ℤ, x = (reflection H a * reflection H b) ^ n * incl H (toBase H x) := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (mem_zpowers_of_two_letters hall
    (x := x * (incl H (toBase H x))⁻¹) (by simp) (by simp [hx]))
  exact ⟨n, by rw [hn, inv_mul_cancel_right]⟩

/-- **A chamber whose group has rank two with a lattice as even part has one mirror at most**, so
the even elements lie below. -/
theorem mem_range_incl_of_lattice {m : TorusEnd →* MirrorGroup H}
    (heven : ∀ x : MirrorGroup H, parity H x ≠ 1 → ∀ y, parity H y = 1 → y ∈ m.range)
    (hrank : ∃ u v : G, ∀ i j : ℤ, u ^ i * v ^ j = 1 → i = 0 ∧ j = 0) {y : MirrorGroup H}
    (hy : parity H y = 1) : y ∈ (incl H).range := by
  by_cases hone : ∀ s t : Letter H, s = t
  · rcases isEmpty_or_nonempty (Letter H) with hL | ⟨⟨a⟩⟩
    · have hw : word y = [] := List.eq_nil_iff_forall_not_mem.2 fun s => isEmptyElim s
      exact ⟨toBase H y, by rw [← wordVal_word_mul_incl y, hw, wordVal_nil, one_mul]; simp⟩
    · obtain ⟨n, hn⟩ := exists_eq_zpow_mul_incl (a := a) (b := a) (fun s => Or.inl (hone s a)) hy
      exact ⟨toBase H y, by rw [hn, reflection_mul_self, one_zpow, one_mul]; simp⟩
  push Not at hone
  obtain ⟨a, b, hab⟩ := hone
  exfalso
  obtain ⟨u, v, huv⟩ := hrank
  have hodd : parity H (reflection H a) ≠ 1 := by rw [parity_reflection]; decide
  obtain ⟨yu, hyu⟩ := heven _ hodd (incl H u) (parity_incl H u)
  obtain ⟨yv, hyv⟩ := heven _ hodd (incl H v) (parity_incl H v)
  obtain ⟨yp, hyp⟩ := heven _ hodd (reflection H a * reflection H b)
    (by rw [map_mul, parity_reflection, parity_reflection]; decide)
  set p := yu.toAdd
  set q := yv.toAdd
  set r := yp.toAdd
  -- a relation among three vectors of the lattice
  have key : ∀ A B C : ℤ, yu ^ A * yv ^ B * yp ^ C = 1 → A = 0 ∧ B = 0 := fun A B C e => by
    have e' := congrArg m e
    rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow, hyu, hyv, hyp, map_one] at e'
    exact huv A B (by simpa using congrArg (toBase H) e')
  have hvec : ∀ A B C : ℤ, (∀ i, A * p i + B * q i + C * r i = 0) →
      yu ^ A * yv ^ B * yp ^ C = 1 := fun A B C e => Multiplicative.toAdd.injective
    (funext fun i => by simpa [p, q, r] using e i)
  have hC : p 0 * q 1 - p 1 * q 0 = 0 := by
    by_contra hC
    have e := hvec (q 0 * r 1 - q 1 * r 0) (r 0 * p 1 - r 1 * p 0) (p 0 * q 1 - p 1 * q 0)
      fun i => by fin_cases i <;> simp <;> ring
    obtain ⟨hA, hB⟩ := key _ _ _ e
    rw [hA, hB, zpow_zero, zpow_zero, one_mul, one_mul] at e
    have e' := congrArg m e
    rw [map_zpow, hyp, map_one] at e'
    exact reflection_mul_zpow_ne_one hab hC e'
  obtain ⟨h0, h0'⟩ := key _ _ _ (hvec (q 0) (-(p 0)) 0 fun i => by
    fin_cases i <;> simp <;> linarith)
  obtain ⟨h1, h1'⟩ := key _ _ _ (hvec (q 1) (-(p 1)) 0 fun i => by
    fin_cases i <;> simp <;> linarith)
  have := (key 1 0 0 (hvec 1 0 0 fun i => by fin_cases i <;> simp <;> omega)).1
  omega

/-- With two letters an odd involution is a conjugate of one of them by a power of their
product. -/
theorem exists_eq_zpow_mul_reflection (hall : ∀ s, s = a ∨ s = b) {x : MirrorGroup H}
    (h0 : toBase H x = 1) (hx : parity H x ≠ 1) :
    ∃ n : ℤ, x = (reflection H a * reflection H b) ^ n * reflection H a := by
  obtain ⟨n, hn | hn⟩ := wordVal_of_two_letters hall (word x) <;>
    rw [wordVal_word_of_toBase_eq_one h0] at hn
  · refine absurd ?_ hx
    rw [hn, map_zpow, map_mul, parity_reflection, parity_reflection,
      show (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 by decide, one_zpow]
  · exact ⟨n, hn⟩

/-- A reflection moves past a power of the product of two. -/
theorem reflection_mul_zpow (n : ℤ) :
    reflection H a * (reflection H a * reflection H b) ^ n =
      (reflection H a * reflection H b) ^ (-n) * reflection H a := by
  rw [← reflection_conj_zpow, mul_assoc (_ * _ ^ n), reflection_mul_self, mul_one]

/-- The powers of the product of two letters differ. -/
theorem eq_of_reflection_mul_zpow_eq (hab : a ≠ b) {m n : ℤ}
    (h : (reflection H a * reflection H b) ^ m = (reflection H a * reflection H b) ^ n) : m = n :=
  by_contra fun hmn => reflection_mul_zpow_ne_one hab (sub_ne_zero.2 hmn)
    (by rw [zpow_sub, h, mul_inv_cancel])

/-- **The core of an annular end fixes both letters.** -/
theorem commute_core (hab : a ≠ b) (hall : ∀ s, s = a ∨ s = b)
    (hG : ∀ g : G, g * g = 1 → g = 1) (hev : ∀ t, parity H (μ (t, 1)) = 1)
    (hodd : ∀ i, parity H (μ (1, sr i)) ≠ 1) :
    Commute (incl H (toBase H (μ (Multiplicative.ofAdd 1, 1))))
      (reflection H a * reflection H b) := by
  set c := μ (Multiplicative.ofAdd 1, 1)
  set g := toBase H c
  set A := reflection H a
  set P := reflection H a * reflection H b
  obtain ⟨n, hcg⟩ := exists_eq_zpow_mul_incl hall (x := c) (hev _)
  by_contra hnot
  have hcases : (smulLetter g a = a ∧ smulLetter g b = b) ∨
      (smulLetter g a = b ∧ smulLetter g b = a) := by
    have hi := injective_smulLetter (H := H) g
    rcases hall (smulLetter g a) with ha | ha <;> rcases hall (smulLetter g b) with hb | hb
    · exact absurd (hi (ha.trans hb.symm)) hab
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · exact absurd (hi (ha.trans hb.symm)) hab
  rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine hnot ?_
    rw [commute_iff_eq, ← mul_inv_eq_iff_eq_mul, incl_conj_reflection_mul, ha, hb]
  have hgA : incl H g * A * (incl H g)⁻¹ = P ^ (-1 : ℤ) * A := by
    rw [incl_mul_reflection, mul_inv_cancel_right, ha, ← reflection_mul_zpow, zpow_one,
      ← mul_assoc, reflection_mul_self, one_mul]
  have hgP : incl H g * P * (incl H g)⁻¹ = P⁻¹ := by
    rw [incl_conj_reflection_mul, ha, hb]
    refine eq_inv_of_mul_eq_one_left ?_
    simp only [P]
    rw [mul_assoc, ← mul_assoc (reflection H a), reflection_mul_self, one_mul,
      reflection_mul_self]
  obtain ⟨i, hi⟩ := exists_eq_zpow_mul_reflection hall
    (toBase_eq_one_of_sq hG (annulusEnd_sr_mul_self μ 0)) (hodd 0)
  have hc : c * (P ^ i * A) * c⁻¹ = P ^ i * A := by
    rw [← hi]
    exact mul_inv_eq_iff_eq_mul.2
      (((Commute.one_right _).prod (Commute.one_left _)).map μ).eq
  have hshift : c * (P ^ i * A) * c⁻¹ = P ^ (2 * n - i - 1) * A := by
    calc c * (P ^ i * A) * c⁻¹
        = P ^ n * ((incl H g * P * (incl H g)⁻¹) ^ i * (incl H g * A * (incl H g)⁻¹)) *
            P ^ (-n) := by rw [show c = P ^ n * incl H g from hcg, conj_zpow]; group
      _ = P ^ n * (P ^ (-i) * (P ^ (-1 : ℤ) * A)) * P ^ (-n) := by
        rw [hgA, hgP, inv_zpow']
      _ = P ^ n * P ^ (-i) * P ^ (-1 : ℤ) * (A * P ^ (-n)) := by group
      _ = P ^ (2 * n - i - 1) * A := by
        rw [reflection_mul_zpow, neg_neg, ← mul_assoc, ← zpow_add, ← zpow_add, ← zpow_add]
        congr 2
        ring
  have := eq_of_reflection_mul_zpow_eq hab (mul_right_cancel (hc.symm.trans hshift))
  omega

/-- The core of an annular end has no finite order below. -/
theorem core_zpow_ne_one (hab : a ≠ b) (hall : ∀ s, s = a ∨ s = b)
    (hG : ∀ g : G, g * g = 1 → g = 1) (hinj : Function.Injective μ)
    (hev : ∀ t, parity H (μ (t, 1)) = 1) (hodd : ∀ i, parity H (μ (1, sr i)) ≠ 1) {m : ℤ}
    (hm : m ≠ 0) : toBase H (μ (Multiplicative.ofAdd 1, 1)) ^ m ≠ 1 := by
  intro hgm
  set c := μ (Multiplicative.ofAdd 1, 1) with hcdef
  set P := reflection H a * reflection H b
  obtain ⟨n, hcg⟩ := exists_eq_zpow_mul_incl hall (x := c) (hev _)
  have hgP := commute_core hab hall hG hev hodd
  have hcm : c ^ m = P ^ (n * m) := by
    rw [hcg, (hgP.symm.zpow_left n).mul_zpow, ← map_zpow, hgm, map_one, mul_one, ← zpow_mul]
  obtain ⟨i, hi⟩ := exists_eq_zpow_mul_reflection hall
    (toBase_eq_one_of_sq hG (annulusEnd_sr_mul_self μ 0)) (hodd 0)
  have hc : Commute (c ^ m) (P ^ i * reflection H a) := by
    rw [← hi]
    exact (((Commute.one_right _).prod (Commute.one_left _)).map μ).zpow_left m
  rw [hcm, commute_iff_eq, ← mul_assoc, ← zpow_add, mul_assoc (P ^ i), reflection_mul_zpow,
    ← mul_assoc, ← zpow_add] at hc
  have h0 := eq_of_reflection_mul_zpow_eq hab (mul_right_cancel hc)
  have hz : n * m = 0 := by omega
  rw [hz, zpow_zero, hcdef, ← map_zpow, ← map_one μ] at hcm
  have h1 := congrArg (fun p : AnnulusEnd => p.1.toAdd) (hinj hcm)
  exact hm (by simpa using h1)

/-- **A group below an annular end of index two is cyclic.** -/
theorem exists_generator_of_annulus (hab : a ≠ b) (hall : ∀ s, s = a ∨ s = b)
    (hG : ∀ g : G, g * g = 1 → g = 1) (hinj : Function.Injective μ)
    (hev : ∀ t, parity H (μ (t, 1)) = 1) (hodd : ∀ i, parity H (μ (1, sr i)) ≠ 1)
    (hidx : μ.range.index = 2) : ∃ v : G, ∀ x, x ∈ Subgroup.zpowers v := by
  set g := toBase H (μ (Multiplicative.ofAdd 1, 1))
  have hbase : ∀ {y}, y ∈ μ.range → toBase H y ∈ Subgroup.zpowers g := fun hy =>
    range_le_comap_of_core hG (Subgroup.mem_zpowers g) hy
  obtain ⟨w, hw, hcov⟩ := Subgroup.index_eq_two_iff_exists_notMem_and'.1 hidx
  set u := (toBase H w)⁻¹ with hu
  have hcov' : ∀ x, x ∈ Subgroup.zpowers g ∨ u⁻¹ * x ∈ Subgroup.zpowers g := fun x => by
    rcases hcov (incl H x) with hx | hx
    · have := hbase hx
      rw [map_mul, toBase_incl] at this
      exact Or.inr (by rwa [hu, inv_inv])
    · have := hbase hx
      rw [toBase_incl] at this
      exact Or.inl this
  have huu : u * u ∈ Subgroup.zpowers g := by
    have := inv_mem (hbase (Subgroup.mul_self_mem_of_index_two hidx w))
    rwa [map_mul, mul_inv_rev] at this
  have hnorm : u * g * u⁻¹ ∈ Subgroup.zpowers g := by
    have := hbase (Fibred.conj_mem_of_index_two hidx
      (x := μ (Multiplicative.ofAdd 1, 1)) ⟨_, rfl⟩ w⁻¹)
    rw [map_mul, map_mul, inv_inv, map_inv] at this
    rwa [hu, inv_inv]
  refine exists_generator_of_commute hG ?_ huu hcov'
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hnorm
  obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 huu
  rcases eq_or_ne l 0 with rfl | hl0
  · rw [zpow_zero] at hl
    rw [hG u hl.symm]
    exact Commute.one_left _
  have e : g ^ (k * l) = g ^ l := by
    rw [zpow_mul, hk, conj_zpow, hl]
    group
  have hk1 : k * l = l := by_contra fun hne' =>
    core_zpow_ne_one hab hall hG hinj hev hodd (sub_ne_zero.2 hne')
      (by rw [zpow_sub, e, mul_inv_cancel])
  obtain rfl : k = 1 := mul_right_cancel₀ hl0 (hk1.trans (one_mul l).symm)
  rw [zpow_one] at hk
  exact mul_inv_eq_iff_eq_mul.1 hk.symm

/-- **With even part not commutative the one mirror has the squares below.** -/
theorem exists_mirror_of_not_commute (hab : a ≠ b) (hall : ∀ s, s = a ∨ s = b) {v : G}
    (hv : ∀ x, x ∈ Subgroup.zpowers v)
    (hnc : ∃ x y, parity H x = 1 ∧ parity H y = 1 ∧ ¬ Commute x y) :
    ∃ j, (∀ i, i = j) ∧ (H j).index = 2 ∧ v ∉ H j ∧ H j = Subgroup.zpowers (v * v) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, ¬ Commute (incl H x) (reflection H a * reflection H b) := by
    by_contra! hcP
    obtain ⟨x, y, hx, hy, hxy⟩ := hnc
    obtain ⟨k, hk⟩ := exists_eq_zpow_mul_incl hall hx
    obtain ⟨l, hl⟩ := exists_eq_zpow_mul_incl hall hy
    have hG' : ∀ p q : G, Commute p q := fun p q => by
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hv p)
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hv q)
      exact Commute.zpow_zpow_self v i j
    rw [hk, hl] at hxy
    exact hxy (((Commute.zpow_zpow_self _ k l).mul_right ((hcP _).symm.zpow_left k)).mul_left
      (((hcP _).zpow_right l).mul_right ((hG' _ _).map (incl H))))
  obtain ⟨j, hj, hHj⟩ : ∃ j, (∀ i, i = j) ∧ (H j).index = 2 := by
    rcases card_mirrors hab hall with h | ⟨j, k, -, -, hj, -⟩
    · exact h
    · exact absurd ((commute_incl_iff_of_two_letters hab hall x₀ j).2 (hj ▸ Subgroup.mem_top _))
        hx₀
  have hvH : v ∉ H j := fun h => hx₀ ((commute_incl_iff_of_two_letters hab hall x₀ j).2
    (Subgroup.zpowers_le.2 h (hv x₀)))
  refine ⟨j, hj, hHj, hvH, le_antisymm (fun x hx => ?_)
    (Subgroup.zpowers_le.2 (Subgroup.mul_self_mem_of_index_two hHj v))⟩
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hv x)
  rcases Int.even_or_odd m with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · exact ⟨l, by rw [zpow_add, ← (Commute.refl v).mul_zpow]⟩
  · refine absurd ?_ hvH
    have h2 : v ^ (2 * l) ∈ H j := by
      rw [zpow_mul, zpow_two]
      exact zpow_mem (Subgroup.mul_self_mem_of_index_two hHj v) l
    rwa [zpow_add_one, (H j).mul_mem_cancel_left h2] at hx

/-- The parities on a Moebius vertex over a mirror. -/
theorem parity_moebius {κ : AnnulusEnd →* MirrorGroup H} {T : MirrorGroup H}
    (hκ : Fibred.IsMoebiusVertex κ T) (h1 : parity H (κ (Multiplicative.ofAdd 1, 1)) = 1)
    (h0 : parity H (κ (1, sr 0)) = Multiplicative.ofAdd 1) :
    (∀ z, parity H (κ (z, 1)) = 1) ∧
      ∀ i, parity H (κ (1, sr i)) = Multiplicative.ofAdd 1 := by
  refine ⟨fun z => ?_, fun i => ?_⟩
  · rw [show ((z, 1) : AnnulusEnd) = (Multiplicative.ofAdd 1, 1) ^ z.toAdd by
      refine Prod.ext ?_ ?_ <;> simp [← ofAdd_zsmul], map_zpow, map_zpow, h1, one_zpow]
  let f : DihedralGroup 0 →* Multiplicative (ZMod 2) :=
    (parity H).comp (κ.comp (MonoidHom.inr _ _))
  have hf0 : f (sr 0) = Multiplicative.ofAdd 1 := h0
  have hf1 : f (sr 1) = Multiplicative.ofAdd 1 := by
    have e := congrArg (parity H) (hκ.conj ((1, sr 0) : AnnulusEnd))
    rw [annulusMap_apply, map_mul, map_mul, map_inv, mul_inv_cancel_comm, h0] at e
    simpa [f, pairMap] using e.symm
  have hr : f (r 1) = 1 := by
    rw [show (r 1 : DihedralGroup 0) = sr 0 * sr 1 by simp, map_mul, hf0, hf1]
    decide
  show f (sr i) = _
  have : sr i = sr 0 * r 1 ^ (show ℤ from i) := by
    rw [r_zpow, one_mul, sr_mul_r, zero_add]
    rfl
  rw [this, map_mul, map_zpow, hr, one_zpow, mul_one, hf0]

/-- **A chamber with an annular wall of index two and even part not commutative is a Moebius
vertex over the wall.** -/
theorem exists_isMoebiusVertex_of_annulus (hinj : Function.Injective μ)
    (hev : ∀ t, parity H (μ (t, 1)) = 1) (hodd : ∀ i, parity H (μ (1, sr i)) ≠ 1)
    (hidx : μ.range.index = 2) (htf : ∀ x, parity H x = 1 → IsOfFinOrder x → x = 1)
    (hnc : ∃ x y, parity H x = 1 ∧ parity H y = 1 ∧ ¬ Commute x y) :
    ∃ (κ : AnnulusEnd →* MirrorGroup H) (t : MirrorGroup H),
      Fibred.IsMoebiusVertex κ t ∧ κ.range = μ.range ∧
      (∀ z, parity H (κ (z, 1)) = 1) ∧ ∀ i, parity H (κ (1, sr i)) = Multiplicative.ofAdd 1 := by
  have htfG : ∀ g : G, IsOfFinOrder g → g = 1 := fun g hg => injective_incl H (by
    rw [map_one]
    exact htf _ (parity_incl H g) ((incl H).isOfFinOrder hg))
  have hG : ∀ g : G, g * g = 1 → g = 1 := fun g hg =>
    htfG g (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by rw [pow_two, hg]⟩)
  -- even elements of the end commute
  have hform : ∀ x, x ∈ μ.range → parity H x = 1 → ∃ t i, x = μ (t, r i) := by
    rintro _ ⟨⟨t, i | i⟩, rfl⟩ hx
    · exact ⟨t, i, rfl⟩
    · rw [show ((t, sr i) : AnnulusEnd) = (t, 1) * (1, sr i) by simp, map_mul, map_mul, hev,
        one_mul] at hx
      exact absurd hx (hodd i)
  have hcomm : ∀ x y, parity H x = 1 → parity H y = 1 → Commute (x * x) (y * y) := by
    intro x y hx hy
    obtain ⟨t, i, hxt⟩ := hform _ (Subgroup.mul_self_mem_of_index_two hidx x)
      (by rw [map_mul, hx, one_mul])
    obtain ⟨t', i', hyt⟩ := hform _ (Subgroup.mul_self_mem_of_index_two hidx y)
      (by rw [map_mul, hy, one_mul])
    rw [hxt, hyt]
    exact (Commute.prod (Commute.all t t') (by
      rw [commute_iff_eq, r_mul_r, r_mul_r, add_comm])).map μ
  obtain ⟨a, b, hab, hall⟩ := exists_two_letters_of_commute_sq hG (annulusEnd_sr_mul_self μ 0)
    (annulusEnd_sr_mul_self μ 1) (hodd 0) (hodd 1)
    (fun h => zero_ne_one (DihedralGroup.sr.inj (congrArg Prod.snd (hinj h)))) hcomm
  obtain ⟨v, hv⟩ := exists_generator_of_annulus hab hall hG hinj hev hodd hidx
  obtain ⟨j, hj, hHj, hvH, hHeq⟩ := exists_mirror_of_not_commute hab hall hv hnc
  have hgH := (commute_incl_iff_of_two_letters hab hall _ j).1
    (commute_core hab hall hG hev hodd)
  have hinf : ∀ m : ℤ, v ^ m = 1 → m = 0 := fun m hm => by_contra fun hm0 => hvH (by
    rw [htfG v (isOfFinOrder_iff_zpow_eq_one.2 ⟨m, hm0, hm⟩)]
    exact one_mem _)
  let f : Multiplicative ℤ ≃* G := MulEquiv.ofBijective (zpowersHom G v)
    ⟨(injective_iff_map_eq_one _).2 fun m hm => Multiplicative.toAdd.injective (hinf _ hm),
      fun x => (Subgroup.mem_zpowers_iff.1 (hv x)).imp' Multiplicative.ofAdd fun _ hi => hi⟩
  have hf : f (Multiplicative.ofAdd 1) = v := zpow_one v
  obtain ⟨κ, hκ, hκ1, hκ0⟩ := exists_isMoebiusVertex (H := H)
    (fun i i' => (hj i).trans (hj i').symm) j f (by rw [hf]; exact hHeq)
  have hS : ((H j).comap (toBase H)).index = 2 := by
    rw [Subgroup.index_comap_of_surjective _ fun x => ⟨incl H x, toBase_incl H x⟩, hHj]
  refine ⟨κ, _, hκ, ?_, parity_moebius hκ (by rw [hκ1, parity_incl]) (by rw [hκ0, parity_mirror])⟩
  rw [eq_of_le_of_index_two (range_le_comap_of_core hG ?_) hκ.index_eq hS,
    eq_of_le_of_index_two (range_le_comap_of_core hG hgH) hidx hS]
  rw [hκ1, toBase_incl, hf, hHeq]
  exact Subgroup.mem_zpowers _

end LowDimensionalTopology.MirrorGroup
