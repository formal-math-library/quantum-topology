/-
Glued ends of a vertical vertex share only the fibre.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.MirrorEnds
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Shape
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Standard
import Canon.Lemmas.LowDimensionalTopology.Mirror.Meeting
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Malnormal

/-!
# The star of a vertical vertex

The glued ends of a vertical vertex are the tori at circles without reflections and the
neighbouring pairs in chains.  An even element of one end with a conjugate in another, by an
element outside the first when the two ends are one, is a power of the fibre: a boundary element
of the base fixes no letter of a chain and, as the boundary subgroups are malnormal modulo the
fibre, no letter of a mirror, and two pairs of reflections meet only when they are one pair.

## Main results

* `LowDimensionalTopology.Fibred.IsVerticalShape.malnormal`
* `LowDimensionalTopology.Fibred.mem_zpowers_of_torus_meet_torus`,
  `LowDimensionalTopology.Fibred.mem_zpowers_of_torus_meet_annulus`
* `LowDimensionalTopology.Fibred.mem_zpowers_of_annulus_meet_torus`,
  `LowDimensionalTopology.Fibred.mem_zpowers_of_annulus_meet_annulus`

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurfaces.SeifertClass LowDimensionalTopology.SeifertBordered LowDimensionalTopology.GraphSystems
open DihedralGroup
open LowDimensionalTopology.MirrorGroup (Letter smulLetter reflection wordVal word)

namespace LowDimensionalTopology.Fibred

variable {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {full : Fin n → Bool}
  {len : Fin n → ℕ}

/-- The letter of a reflection in a chain. -/
abbrev chainLetter {j : Fin n} (h : 0 < len j) (i : ℤ) :
    Letter (reflectionSubgroup ε g α β full len) :=
  ⟨⟨j, chainIndex h i⟩, QuotientGroup.mk (periph j ^ (i / (len j : ℤ)))⟩

/-- An element of the base that moves one letter of a chain to another is a power of the circle
up to the fibre. -/
theorem exists_of_smul_chainLetter_eq {j : Fin n} (h : 0 < len j) (hf : full j = false) {i l : ℤ}
    {b : BorderedGroup ε g n α β}
    (e : smulLetter b (chainLetter (full := full) h l) = chainLetter h i) :
    ∃ d : ℤ, i - l = d * len j ∧ (periph j ^ d)⁻¹ * b ∈ Subgroup.zpowers fibre := by
  simp only [smulLetter, chainLetter, MulAction.Quotient.smul_coe, smul_eq_mul] at e
  obtain ⟨h1, h2⟩ := Sigma.mk.inj e
  have hidx : chainIndex h l = chainIndex h i := eq_of_heq (Sigma.mk.inj h1).2
  rw [hidx] at h2
  have hmem := QuotientGroup.eq.1 (eq_of_heq h2)
  rw [reflectionSubgroup_of_chained hf] at hmem
  refine ⟨i / (len j : ℤ) - l / (len j : ℤ), ?_, ?_⟩
  · have hmod : l % (len j : ℤ) = i % (len j : ℤ) := by
      rw [← coe_chainIndex h, ← coe_chainIndex h, hidx]
    have e1 := Int.emod_add_mul_ediv i (len j : ℤ)
    have e2 := Int.emod_add_mul_ediv l (len j : ℤ)
    linear_combination -hmod - e1 + e2
  · have hN := normal_zpowers_fibre_bordered (ε := ε) (g := g) (n := n) (α := α) (β := β)
    set c : BorderedGroup ε g n α β := periph j ^ (i / (len j : ℤ))
    set c' : BorderedGroup ε g n α β := periph j ^ (l / (len j : ℤ))
    rw [zpow_sub, show (c * c'⁻¹)⁻¹ * b = ((b⁻¹ * c) * c'⁻¹)⁻¹ by group, inv_mem_iff]
    exact hN.mem_comm (by rwa [mul_inv_rev, mul_assoc] at hmem)

/-- The two circles of an annulus without cones generate with the fibre one boundary subgroup. -/
theorem mem_peripheralSubgroup_of_annulus {α : Fin 0 → ℕ} {β : Fin 0 → ℤ} (j : Fin 2)
    (b : BorderedGroup true 0 2 α β) : b ∈ peripheralSubgroup j := by
  have hrel : (periph 0 * periph 1 : BorderedGroup true 0 2 α β) = 1 := by
    have h := PresentedGroup.one_of_mem (rels := borderedRels true 0 2 α β)
      (Or.inr (Set.mem_insert _ _))
    simpa [baseWord_eq, surfaceWord_eq, coneGen, liftWord, List.ofFn_succ, periph,
      PresentedGroup.of] using h
  have hall : ∀ k : Fin 2, (periph k : BorderedGroup true 0 2 α β) ∈ peripheralSubgroup j := by
    have hj := periph_mem_peripheralSubgroup (ε := true) (g := 0) (α := α) (β := β) j
    have h01 := eq_inv_of_mul_eq_one_right hrel
    intro k
    fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one] at hj ⊢
    · exact hj
    · exact h01 ▸ inv_mem hj
    · rw [eq_inv_of_mul_eq_one_left hrel]
      exact inv_mem hj
    · exact hj
  have htop : peripheralSubgroup j = (⊤ : Subgroup (BorderedGroup true 0 2 α β)) := by
    rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨a, rfl⟩
    rcases a with _ | k | p
    · exact Subgroup.subset_closure (Or.inr rfl)
    · refine Fin.addCases (fun i => i.elim0) (fun k => ?_) k
      exact hall k
    · exact p.1.elim0
  rw [htop]
  exact Subgroup.mem_top b

/-- **The boundary subgroup at a circle without a chain is malnormal** among the circles without
chains, modulo the fibre. -/
theorem IsVerticalShape.malnormal (h : IsVerticalShape ε g α β full len) {j k : Fin n}
    (hj : ¬ Chained full len j) (hk : ¬ Chained full len k) {b : BorderedGroup ε g n α β}
    {p q : ℤ} (hp : p ≠ 0) (hb : b * (periph j ^ p * fibre ^ q) * b⁻¹ ∈ peripheralSubgroup k) :
    j = k ∧ b ∈ peripheralSubgroup j := by
  by_cases hL : IsLarge ε g n α
  · exact eq_and_mem_of_conj_periph hL hp hb
  obtain ⟨l, hl⟩ := h.large_or_chained.resolve_left hL
  have hn : n = 2 := by
    have hne : j ≠ l := fun e => hj (e ▸ hl)
    have h2 : ¬ 3 ≤ n := fun h3 => hL (IsVerticalShape.isLarge_of_three h.two_le h.crosscap h3)
    have := j.isLt
    have := l.isLt
    rw [Ne, Fin.ext_iff] at hne
    omega
  subst hn
  have hjk : j = k := by
    have h1 : j ≠ l := fun e => hj (e ▸ hl)
    have h2 : k ≠ l := fun e => hk (e ▸ hl)
    revert h1 h2
    clear * -
    revert j k l
    decide
  refine ⟨hjk, ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ : ε = true ∧ g = 0 ∧ r = 0 := by
    by_contra hne
    refine hL ⟨two_pos, h.two_le, h.crosscap, fun _ _ => by omega, fun hε hg => ?_,
      fun _ _ e => absurd e (by norm_num)⟩
    by_contra hr
    exact hne ⟨hε, hg, by omega⟩
  exact mem_peripheralSubgroup_of_annulus j b

/-- The value of a chain end at a translation. -/
theorem verticalAnnulusEnd_r {j : Fin n} (h : 0 < len j) (i : ℤ) (t : Multiplicative ℤ) (k : ℤ) :
    (verticalAnnulusEnd h i (t, DihedralGroup.r (Int.cast k : ZMod 0)) :
      VerticalGroup ε g α β full len) =
      vIncl fibre ^ t.toAdd * (chainRefl h i * chainRefl h (i + 1)) ^ k := by
  rw [show ((t, DihedralGroup.r (Int.cast k : ZMod 0)) : AnnulusEnd) =
      (t, 1) * ((1, sr 0) * (1, sr 1)) ^ k by
    simp, map_mul, map_zpow, map_mul (verticalAnnulusEnd h i), verticalAnnulusEnd_central,
    verticalAnnulusEnd_sr_zero, verticalAnnulusEnd_sr_one]

/-- An even element of a chain end is a translation. -/
theorem exists_eq_of_mem_range_annulus {j : Fin n} (h : 0 < len j) (i : ℤ)
    {a : VerticalGroup ε g α β full len}
    (ha : a ∈ (verticalAnnulusEnd h i : AnnulusEnd →* VerticalGroup ε g α β full len).range)
    (hev : MirrorGroup.parity _ a = 1) :
    ∃ t k : ℤ, a = vIncl fibre ^ t * (chainRefl h i * chainRefl h (i + 1)) ^ k := by
  obtain ⟨⟨t, y⟩, rfl⟩ := ha
  rcases y with k | k
  · obtain ⟨k, rfl⟩ := ZMod.intCast_surjective k
    exact ⟨t.toAdd, k, verticalAnnulusEnd_r h i t k⟩
  · exfalso
    rw [show ((t, sr k) : AnnulusEnd) = (t, 1) * (1, sr k) by simp, map_mul, map_mul] at hev
    obtain ⟨h1, h2⟩ := parity_verticalAnnulusEnd (ε := ε) (g := g) (α := α) (β := β)
      (full := full) h i t k
    rw [h1, h2, one_mul] at hev
    exact absurd hev (by decide)

/-- The retraction takes a chain end to the powers of the fibre. -/
theorem toBase_mem_zpowers_of_mem_range_annulus {j : Fin n} (h : 0 < len j) (i : ℤ)
    {a : VerticalGroup ε g α β full len}
    (ha : a ∈ (verticalAnnulusEnd h i : AnnulusEnd →* VerticalGroup ε g α β full len).range) :
    MirrorGroup.toBase _ a ∈ Subgroup.zpowers (fibre : BorderedGroup ε g n α β) := by
  have hR : ∀ l, MirrorGroup.toBase _ (chainRefl h l : VerticalGroup ε g α β full len) = 1 :=
    fun l => by simp [chainRefl]
  obtain ⟨⟨t, y⟩, rfl⟩ := ha
  rw [show ((t, y) : AnnulusEnd) = (t, 1) * (1, y) by simp, map_mul, map_mul,
    verticalAnnulusEnd_central, map_zpow, MirrorGroup.toBase_incl]
  refine mul_mem (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _) ?_
  rcases y with k | k
  · obtain ⟨k, rfl⟩ := ZMod.intCast_surjective k
    simp [verticalAnnulusEnd_r, hR]
  · rw [show ((1, sr k) : AnnulusEnd) = (1, sr 0) * (1, DihedralGroup.r k) by simp, map_mul,
      map_mul,
      verticalAnnulusEnd_sr_zero, hR, one_mul]
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective k
    simp [verticalAnnulusEnd_r, hR]

/-- **A torus and a chain share only the fibre.** -/
theorem mem_zpowers_of_torus_meet_annulus {j : Fin n} {j' : Fin n} (h' : 0 < len j') (i' : ℤ)
    {a x : VerticalGroup ε g α β full len}
    (ha : a ∈ (verticalTorusEnd j : TorusEnd →* VerticalGroup ε g α β full len).range)
    (hxa : x⁻¹ * a * x ∈
      (verticalAnnulusEnd h' i' : AnnulusEnd →* VerticalGroup ε g α β full len).range) :
    a ∈ Subgroup.zpowers (vIncl fibre : VerticalGroup ε g α β full len) := by
  obtain ⟨v, rfl⟩ := ha
  have h1 := toBase_mem_zpowers_of_mem_range_annulus h' i' hxa
  rw [map_mul, map_mul, map_inv] at h1
  set b := MirrorGroup.toBase _ x
  set u : VerticalGroup ε g α β full len := verticalTorusEnd j v with hu
  have h2 := (normal_zpowers_fibre_bordered (ε := ε) (g := g) (n := n) (α := α)
    (β := β)).conj_mem _ h1 b
  rw [show b * (b⁻¹ * MirrorGroup.toBase _ u * b) * b⁻¹ = MirrorGroup.toBase _ u by group] at h2
  have h3 : u = vIncl (MirrorGroup.toBase _ u) := by
    rw [hu, verticalTorusEnd, MonoidHom.comp_apply, MirrorGroup.toBase_incl]
  rw [h3]
  obtain ⟨m, hm⟩ := h2
  exact ⟨m, by rw [← hm]; exact (map_zpow _ _ _).symm⟩

/-- A conjugate of a power of the fibre is a power of the fibre. -/
theorem conj_mem_zpowers_vIncl_fibre {a : VerticalGroup ε g α β full len}
    (x : VerticalGroup ε g α β full len)
    (ha : a ∈ Subgroup.zpowers (vIncl fibre : VerticalGroup ε g α β full len)) :
    x * a * x⁻¹ ∈ Subgroup.zpowers (vIncl fibre : VerticalGroup ε g α β full len) := by
  obtain ⟨m, rfl⟩ := ha
  rw [← conj_zpow, conj_vIncl_fibre, ← zpow_mul]
  exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _

/-- **A chain and a torus share only the fibre.** -/
theorem mem_zpowers_of_annulus_meet_torus {j : Fin n} (h : 0 < len j) (i : ℤ) {j' : Fin n}
    {a x : VerticalGroup ε g α β full len}
    (ha : a ∈ (verticalAnnulusEnd h i : AnnulusEnd →* VerticalGroup ε g α β full len).range)
    (hxa : x⁻¹ * a * x ∈ (verticalTorusEnd j' : TorusEnd →* VerticalGroup ε g α β full len).range) :
    a ∈ Subgroup.zpowers (vIncl fibre : VerticalGroup ε g α β full len) := by
  have h1 := mem_zpowers_of_torus_meet_annulus (x := x⁻¹) h i hxa
    (by rwa [inv_inv, show x * (x⁻¹ * a * x) * x⁻¹ = a by group])
  simpa [mul_assoc] using conj_mem_zpowers_vIncl_fibre x h1

/-- **Two tori share only the fibre.** -/
theorem mem_zpowers_of_torus_meet_torus {j j' : Fin n} (hf : full j = false)
    (hj' : ¬ Chained full len j')
    (hind : ∀ p q : ℤ, (periph j : BorderedGroup ε g n α β) ^ p * fibre ^ q = 1 → p = 0 ∧ q = 0)
    (hmal : ∀ k, ¬ Chained full len k → ∀ (b : BorderedGroup ε g n α β) (p q : ℤ), p ≠ 0 →
      b * (periph j ^ p * fibre ^ q) * b⁻¹ ∈ peripheralSubgroup k →
        j = k ∧ b ∈ peripheralSubgroup j)
    {a x : VerticalGroup ε g α β full len}
    (hx : j = j' → x ∉ (verticalTorusEnd j : TorusEnd →* VerticalGroup ε g α β full len).range)
    (ha : a ∈ (verticalTorusEnd j : TorusEnd →* VerticalGroup ε g α β full len).range)
    (hxa : x⁻¹ * a * x ∈ (verticalTorusEnd j' : TorusEnd →* VerticalGroup ε g α β full len).range) :
    a ∈ Subgroup.zpowers (vIncl fibre : VerticalGroup ε g α β full len) := by
  rw [range_verticalTorusEnd] at ha hxa
  obtain ⟨c, hc, rfl⟩ := ha
  obtain ⟨c', hc', hcc⟩ := hxa
  obtain ⟨p, q, rfl⟩ := mem_peripheralSubgroup.1 hc
  by_cases hp : p = 0
  · subst hp
    rw [zpow_zero, one_mul, map_zpow]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
  exfalso
  set c := (periph j : BorderedGroup ε g n α β) ^ p * fibre ^ q with hcdef
  have hb : MirrorGroup.toBase _ x * c' * (MirrorGroup.toBase _ x)⁻¹ = c := by
    have := congrArg (MirrorGroup.toBase _) hcc
    rw [MirrorGroup.toBase_incl, map_mul, map_mul, map_inv, MirrorGroup.toBase_incl] at this
    rw [this]
    group
  set b := MirrorGroup.toBase _ x
  set l := word x
  have hxl : wordVal _ l * vIncl b = x := MirrorGroup.wordVal_word_mul_incl x
  have hconj : wordVal _ l * vIncl c * (wordVal _ l)⁻¹ =
      (vIncl c : VerticalGroup ε g α β full len) := by
    calc wordVal _ l * vIncl c * (wordVal _ l)⁻¹
        = wordVal _ l * vIncl b * vIncl c' * (wordVal _ l * vIncl b)⁻¹ := by
          rw [← hb]
          simp only [map_mul, map_inv]
          group
      _ = vIncl c := by rw [hxl, hcc]; group
  have hfix := MirrorGroup.smulLetter_eq_of_conj_mem_range (MirrorGroup.isReducedWord_word x)
    (b := c) ⟨c, hconj.symm⟩
  have hnil : l = [] := by
    by_contra hne
    obtain ⟨⟨⟨k, i⟩, Q⟩, he⟩ := List.exists_mem_of_ne_nil l hne
    have h1 := hfix _ he
    induction Q using QuotientGroup.induction_on with
    | H z =>
      simp only [smulLetter, MulAction.Quotient.smul_coe, smul_eq_mul] at h1
      have h2 := QuotientGroup.eq.1 (eq_of_heq (Sigma.mk.inj h1).2)
      rw [mul_inv_rev, mul_assoc] at h2
      have h3 : z⁻¹ * c * z ∈ reflectionSubgroup ε g α β full len ⟨k, i⟩ := by
        rw [← inv_mem_iff]
        simpa [mul_assoc] using h2
      unfold reflectionSubgroup at h3
      rcases hfk : full k with _ | _
      · simp only [hfk, Bool.false_eq_true, if_false] at h3
        have h4 := (normal_zpowers_fibre_bordered (ε := ε) (g := g) (n := n) (α := α)
          (β := β)).conj_mem _ h3 z
        rw [show z * (z⁻¹ * c * z) * z⁻¹ = c by group] at h4
        obtain ⟨m, hm⟩ := h4
        refine hp (hind p (q - m) ?_).1
        rw [zpow_sub, ← mul_assoc, ← hcdef, ← show fibre ^ m = c from hm, mul_inv_cancel]
      · simp only [hfk, if_true] at h3
        have := (hmal k (fun hk => by simp [Chained, hfk] at hk) z⁻¹ p q hp
          (by rwa [inv_inv])).1
        rw [← this, hf] at hfk
        exact Bool.noConfusion hfk
  obtain ⟨hjj, hbmem⟩ := hmal j' hj' b⁻¹ p q hp (by
    rw [inv_inv, ← hcdef, ← hb]
    simpa [mul_assoc] using hc')
  refine hx hjj ?_
  rw [range_verticalTorusEnd]
  exact ⟨b, inv_mem_iff.1 hbmem, by rw [← hxl, hnil]; simp⟩

/-- A power of the product of two elements lies in their group. -/
theorem zpow_pair_mem_closure {G : Type*} [Group G] (a b : G) (k : ℤ) :
    (a * b) ^ k ∈ Subgroup.closure ({a, b} : Set G) :=
  Subgroup.zpow_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_insert a _))
    (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton b)))) k

/-- **Two chain ends share only the fibre.** -/
theorem mem_zpowers_of_annulus_meet_annulus {j j' : Fin n} (h : 0 < len j)
    (h' : 0 < len j') (hf : full j = false) (hf' : full j' = false)
    (hper : ∀ d : ℤ, (periph j : BorderedGroup ε g n α β) ^ d ∈ Subgroup.zpowers fibre →
      d = 0 ∨ 3 ≤ |d| * len j)
    (hper' : ∀ d : ℤ, (periph j' : BorderedGroup ε g n α β) ^ d ∈ Subgroup.zpowers fibre →
      d = 0 ∨ 3 ≤ |d| * len j')
    {i i' : ℕ} (hi : i < len j) (hi' : i' < len j') {a x : VerticalGroup ε g α β full len}
    (hx : j = j' → i = i' →
      x ∉ (verticalAnnulusEnd h i : AnnulusEnd →* VerticalGroup ε g α β full len).range)
    (ha : a ∈ (verticalAnnulusEnd h i : AnnulusEnd →* VerticalGroup ε g α β full len).range)
    (hxa : x⁻¹ * a * x ∈
      (verticalAnnulusEnd h' i' : AnnulusEnd →* VerticalGroup ε g α β full len).range)
    (hev : MirrorGroup.parity _ a = 1) :
    a ∈ Subgroup.zpowers (vIncl fibre : VerticalGroup ε g α β full len) := by
  obtain ⟨T, k, rfl⟩ := exists_eq_of_mem_range_annulus h i ha hev
  obtain ⟨T', k', hk'⟩ := exists_eq_of_mem_range_annulus h' i' hxa (by
    rw [map_mul, map_mul, map_inv, hev, mul_one, inv_mul_cancel])
  by_cases hk : k = 0
  · subst hk
    rw [zpow_zero, mul_one]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
  exfalso
  set b := MirrorGroup.toBase _ x
  set R : VerticalGroup ε g α β full len := chainRefl h i * chainRefl h ((i : ℤ) + 1) with hR
  set R' : VerticalGroup ε g α β full len := chainRefl h' i' * chainRefl h' ((i' : ℤ) + 1) with hR'
  have htb : ∀ {l : Fin n} (hl : 0 < len l) (m : ℤ),
      MirrorGroup.toBase _ (chainRefl hl m : VerticalGroup ε g α β full len) = 1 :=
    fun hl m => by simp [chainRefl]
  -- the pairs of reflections alone
  have hmain : x * R' ^ k' * x⁻¹ = R ^ k := by
    have h1 : vIncl fibre ^ T * R ^ k =
        x * (vIncl fibre ^ T') * x⁻¹ * (x * R' ^ k' * x⁻¹) := by
      calc _ = x * (x⁻¹ * (vIncl fibre ^ T * R ^ k) * x) * x⁻¹ := by group
        _ = _ := by rw [hk']; group
    rw [← conj_zpow, conj_vIncl_fibre, ← zpow_mul] at h1
    have h2 := congrArg (MirrorGroup.toBase _) h1
    simp only [map_mul, map_zpow, map_inv, MirrorGroup.toBase_incl, hR, hR', htb, one_zpow,
      mul_one, mul_inv_cancel] at h2
    rw [show (vIncl fibre : VerticalGroup ε g α β full len) ^ T =
      vIncl fibre ^ (((sign (MirrorGroup.toBase _ x) : ℤˣ) : ℤ) * T') by
        rw [← map_zpow, ← map_zpow, h2]] at h1
    exact (mul_left_cancel h1).symm
  have hne : ∀ {l : Fin n} (hl : 0 < len l), full l = false →
      (∀ d : ℤ, (periph l : BorderedGroup ε g n α β) ^ d ∈ Subgroup.zpowers fibre →
        d = 0 ∨ 3 ≤ |d| * len l) → ∀ m : ℤ,
      (chainLetter hl m : Letter (reflectionSubgroup ε g α β full len)) ≠
        chainLetter hl (m + 1) :=
    fun hl hfl hp m e => chainRefl_ne hl hfl hp (i := m) (l := m + 1) (by omega) (by simp)
      (by rw [chainRefl_eq_reflection, chainRefl_eq_reflection]; exact congrArg _ e)
  have hk0 : k' ≠ 0 := fun e => by
    rw [e, zpow_zero, mul_one, mul_inv_cancel, hR, chainRefl_eq_reflection,
      chainRefl_eq_reflection] at hmain
    exact hk (MirrorGroup.reflection_mul_zpow_eq_one (hne h hf hper i) hmain.symm)
  have hxl : wordVal _ (word x) * vIncl b = x := MirrorGroup.wordVal_word_mul_incl x
  rw [hR, hR', chainRefl_eq_reflection, chainRefl_eq_reflection, chainRefl_eq_reflection,
    chainRefl_eq_reflection] at hmain
  have hin : x * (reflection _ (chainLetter (full := full) h' (i' : ℤ)) *
      reflection _ (chainLetter (full := full) h' ((i' : ℤ) + 1))) ^ k' * x⁻¹ ∈
      Subgroup.closure {reflection (reflectionSubgroup ε g α β full len) (chainLetter h (i : ℤ)),
        reflection _ (chainLetter h ((i : ℤ) + 1))} := by
    rw [hmain]
    exact zpow_pair_mem_closure _ _ k
  obtain ⟨hset, hmem⟩ := MirrorGroup.eq_and_mem_of_conj (hne h' hf' hper' i') hk0 x hin
  have hjj : j' = j := by
    rcases hset with ⟨hu, -⟩ | ⟨hu, -⟩ <;>
      exact congrArg (fun e : Letter (reflectionSubgroup ε g α β full len) => e.1.1) hu
  subst hjj
  rcases hset with ⟨hu, -⟩ | ⟨hu, hv⟩
  · obtain ⟨d, hd, hmemb⟩ := exists_of_smul_chainLetter_eq h hf hu
    have hd0 : d = 0 := by
      rcases lt_trichotomy d 0 with hlt | heq | hgt
      · have : d * (len j' : ℤ) ≤ -1 * (len j' : ℤ) :=
          mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      · exact heq
      · have : 1 * (len j' : ℤ) ≤ d * (len j' : ℤ) :=
          mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
    subst hd0
    rw [zpow_zero, inv_one, one_mul] at hmemb
    refine hx rfl (by omega) ?_
    rw [← hxl]
    refine mul_mem ?_ ?_
    · refine (Subgroup.closure_le _).2 ?_ hmem
      rintro z (rfl | rfl)
      · exact ⟨(1, sr 0), by rw [verticalAnnulusEnd_sr_zero, chainRefl_eq_reflection]⟩
      · exact ⟨(1, sr 1), by rw [verticalAnnulusEnd_sr_one, chainRefl_eq_reflection]⟩
    · obtain ⟨z, hz⟩ := hmemb
      exact ⟨(Multiplicative.ofAdd z, 1), by
        rw [verticalAnnulusEnd_central, toAdd_ofAdd, ← map_zpow]
        exact congrArg _ hz⟩
  · obtain ⟨d, hd, hmd⟩ := exists_of_smul_chainLetter_eq h hf hu
    obtain ⟨d', hd', hmd'⟩ := exists_of_smul_chainLetter_eq h hf hv
    have hmem' : (periph j' : BorderedGroup ε g n α β) ^ (d - d') ∈ Subgroup.zpowers fibre := by
      have hN := normal_zpowers_fibre_bordered (ε := ε) (g := g) (n := n) (α := α) (β := β)
      have := hN.conj_mem _ (mul_mem hmd' (inv_mem hmd)) ((periph j') ^ d')
      rw [zpow_sub]
      convert this using 1
      group
    rcases hper (d - d') hmem' with hz | h3
    · have : (d - d') * (len j' : ℤ) = 0 := by rw [hz, zero_mul]
      rw [sub_mul] at this
      omega
    · rw [show |d - d'| * (len j' : ℤ) = |(d - d') * (len j' : ℤ)| by
        rw [abs_mul, Nat.abs_cast]] at h3
      rw [sub_mul, ← hd, ← hd', show (i : ℤ) + 1 - i' - (i - (i' + 1)) = 2 by ring] at h3
      norm_num at h3

end LowDimensionalTopology.Fibred
