/-
The piece of a link complement as an octahedron without vertices.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.OctahedronPull
import Canon.Lemmas.Topology.FundamentalShadowLink.Pieces

/-!
# Blowing up the vertices of the octahedron

A point `q` of the octahedron `0 ≤ q i ≤ 1/2`, `∑ q i = 1` that is no vertex goes to
`(2 q + E) / 3`, where `E i` is proportional to `q i * ∏ (1/2 - q j)` over the other `j`.  This
is a homeomorphism onto the truncated tetrahedron without its edges: the inverse of the map which
shrinks each edge to a point.  It commutes with the permutations of the coordinates, carries
`q i = 0` to `p i = 0` and `q i = 1/2` to `p i = 2/3`.

## Main results

* `FundamentalShadowLink.blowUpHomeomorph`, `FundamentalShadowLink.pieceHomeomorph`: the piece
  as an octahedron without vertices, and as a truncated octahedron without truncations.
* `pieceHomeomorph_apply_eq_zero_iff`, `pieceHomeomorph_apply_eq_two_thirds_iff`,
  `pieceHomeomorph_perm`.
-/

noncomputable section

open Set Topology Finset

namespace FundamentalShadowLink

/-- The weight of a coordinate in the blow up. -/
def blowWeight (q : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  q i * ∏ j ∈ univ.erase i, (1 / 2 - q j)

/-- The blow up in coordinates. -/
def blowUp (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => (2 * q i + blowWeight q i / ∑ j, blowWeight q j) / 3

variable {q : Fin 4 → ℝ} {p : Fin 4 → ℝ}

/-- The weights are nonnegative. -/
theorem blowWeight_nonneg (hq : q ∈ octBelow 1) (i : Fin 4) : 0 ≤ blowWeight q i :=
  mul_nonneg (hq.1.1 i).1 (prod_nonneg fun j _ => by linarith [(hq.1.1 j).2])

/-- Only one coordinate is a half. -/
theorem eq_of_eq_half (hq : q ∈ octBelow 1) {i j : Fin 4} (hi : q i = 1 / 2) (hj : q j = 1 / 2) :
    i = j := by
  by_contra h
  linarith [hq.2 i j h]

/-- The sum of the weights is positive. -/
theorem sum_blowWeight_pos (hq : q ∈ octBelow 1) : 0 < ∑ j, blowWeight q j := by
  have key : ∀ i, 0 < q i → (∀ j, j ≠ i → q j ≠ 1 / 2) → 0 < ∑ j, blowWeight q j := by
    intro i hi hne
    refine lt_of_lt_of_le ?_ (single_le_sum (fun j _ => blowWeight_nonneg hq j) (mem_univ i))
    exact mul_pos hi (prod_pos fun j hj =>
      sub_pos.2 (lt_of_le_of_ne (hq.1.1 j).2 (hne j (ne_of_mem_erase hj))))
  by_cases h : ∃ i, q i = 1 / 2
  · obtain ⟨i, hi⟩ := h
    exact key i (by linarith) fun j hj hj' => hj (eq_of_eq_half hq hj' hi)
  · push Not at h
    obtain ⟨i, hi⟩ : ∃ i, 0 < q i := by
      by_contra hh
      push Not at hh
      have := sum_le_sum fun i (_ : i ∈ Finset.univ) => hh i
      rw [hq.1.2] at this
      norm_num at this
    exact key i hi fun j _ => h j

/-- The equations satisfied by a point and its blow up, with a parameter. -/
def IsBlowUp (q p : Fin 4 → ℝ) (μ : ℝ) : Prop :=
  0 ≤ μ ∧ μ ≤ 1 ∧ ∀ i, (1 / 2 - q i) * (3 * p i - 2 * q i) = μ * q i ∧ 0 ≤ 3 * p i - 2 * q i

/-- The blow up satisfies the equations. -/
theorem exists_isBlowUp (hq : q ∈ octBelow 1) : ∃ μ, IsBlowUp q (blowUp q) μ := by
  have hW := sum_blowWeight_pos hq
  have he : ∀ i, 3 * blowUp q i - 2 * q i = blowWeight q i / ∑ j, blowWeight q j := fun i => by
    unfold blowUp
    ring
  refine ⟨(∏ j, (1 / 2 - q j)) / ∑ j, blowWeight q j,
    div_nonneg (prod_nonneg fun j _ => by linarith [(hq.1.1 j).2]) hW.le, ?_,
    fun i => ⟨?_, (he i).symm ▸ div_nonneg (blowWeight_nonneg hq i) hW.le⟩⟩
  · have hr : ∀ i, 0 ≤ 1 / 2 - q i ∧ 1 / 2 - q i ≤ 1 / 2 := fun i =>
      ⟨by linarith [(hq.1.1 i).2], by linarith [(hq.1.1 i).1]⟩
    rw [div_le_one hW]
    have h2 : ∀ i, q i * ∏ j, (1 / 2 - q j) ≤ blowWeight q i := fun i => by
      rw [blowWeight, ← mul_prod_erase _ _ (mem_univ i)]
      have : (1 / 2 - q i) * ∏ j ∈ univ.erase i, (1 / 2 - q j) ≤
          1 * ∏ j ∈ univ.erase i, (1 / 2 - q j) :=
        mul_le_mul_of_nonneg_right (by linarith [(hr i).2]) (prod_nonneg fun j _ => (hr j).1)
      rw [one_mul] at this
      exact mul_le_mul_of_nonneg_left this (hq.1.1 i).1
    have := sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
    rwa [← sum_mul, hq.1.2, one_mul] at this
  · rw [he, blowWeight, ← mul_prod_erase _ _ (mem_univ i)]
    field_simp

/-- The blown up point lies in the piece. -/
theorem blowUp_mem (hq : q ∈ octBelow 1) : blowUp q ∈ openPiece := by
  have hW := sum_blowWeight_pos hq
  have hE : ∀ i, 0 ≤ blowWeight q i / ∑ j, blowWeight q j ∧
      blowWeight q i / ∑ j, blowWeight q j ≤ 1 := fun i =>
    ⟨div_nonneg (blowWeight_nonneg hq i) hW.le, (div_le_one hW).2
      (single_le_sum (fun j _ => blowWeight_nonneg hq j) (mem_univ i))⟩
  refine ⟨⟨fun i => ?_, ?_⟩, fun i j hi hj => ?_⟩
  · obtain ⟨h1, h2⟩ := hE i
    obtain ⟨h3, h4⟩ := hq.1.1 i
    unfold blowUp
    constructor <;> linarith
  · simp only [blowUp, ← sum_div, sum_add_distrib, ← mul_sum, hq.1.2]
    rw [div_self hW.ne']
    norm_num
  · have h0 : ∀ k, blowUp q k = 0 → q k = 0 := fun k hk => by
      unfold blowUp at hk
      linarith [(hE k).1, (hq.1.1 k).1]
    by_contra hij
    obtain ⟨a, b, hab, hne⟩ : ∃ a b, a ≠ b ∧ ∀ m : Fin 4, m ≠ a → m ≠ b → m = i ∨ m = j := by
      clear hi hj
      revert i j
      decide
    have hs := hq.1.2
    rw [← sum_subset (subset_univ {a, b}) fun m _ hm => ?_, sum_pair hab] at hs
    · linarith [hq.2 a b hab]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      rcases hne m hm.1 hm.2 with rfl | rfl
      · exact h0 _ hi
      · exact h0 _ hj

/-- A solution of the equations over a point of the piece is no vertex, and blows up to it. -/
theorem IsBlowUp.mem_and_eq {μ : ℝ} (h : IsBlowUp q p μ)
    (hq : (∀ i, 0 ≤ q i ∧ q i ≤ 1 / 2) ∧ ∑ i, q i = 1) (hp : p ∈ openPiece) :
    q ∈ octBelow 1 ∧ blowUp q = p := by
  obtain ⟨hμ0, -, h⟩ := h
  have hm : q ∈ octBelow 1 := by
    refine ⟨hq, fun a b hab => ?_⟩
    by_contra hge
    push Not at hge
    have ha : q a = 1 / 2 := by linarith [(hq.1 a).2, (hq.1 b).2]
    have hb : q b = 1 / 2 := by linarith [(hq.1 a).2, (hq.1 b).2]
    obtain ⟨i, j, hij, hi, hi', hj, hj'⟩ :
        ∃ i j, i ≠ j ∧ i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b := by
      clear hge ha hb
      revert a b
      decide
    have h0 : ∀ m, m ≠ a → m ≠ b → q m = 0 := fun m h1 h2 => by
      have := sum_le_sum_of_subset_of_nonneg (s := {a, b, m}) (subset_univ _)
        fun k _ _ => (hq.1 k).1
      rw [hq.2, sum_insert (by simp [hab, h1.symm]), sum_pair h2.symm] at this
      linarith [(hq.1 m).1]
    refine hij (hp.2 i j ?_ ?_)
    · have := (h i).1
      rw [h0 i hi hi'] at this
      linarith
    · have := (h j).1
      rw [h0 j hj hj'] at this
      linarith
  refine ⟨hm, ?_⟩
  have hsum : ∑ i, (3 * p i - 2 * q i) = 1 := by
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hp.1.2, hq.2]
    norm_num
  have hE : ∀ i, blowWeight q i = (∑ j, blowWeight q j) * (3 * p i - 2 * q i) := by
    by_cases hhalf : ∃ a, q a = 1 / 2
    · obtain ⟨a, ha⟩ := hhalf
      have hμ : μ = 0 := by
        have := (h a).1
        rw [ha] at this
        linarith
      have h0 : ∀ i, i ≠ a → 3 * p i - 2 * q i = 0 ∧ blowWeight q i = 0 := fun i hi => by
        refine ⟨?_, ?_⟩
        · have := (h i).1
          rw [hμ, zero_mul, mul_eq_zero] at this
          exact this.resolve_left fun e => hi (eq_of_eq_half hm (by linarith) ha)
        · rw [blowWeight, prod_eq_zero (mem_erase.2 ⟨Ne.symm hi, mem_univ a⟩) (by linarith),
            mul_zero]
      have e1 : 3 * p a - 2 * q a = 1 := by
        rwa [sum_eq_single a (fun i _ hi => (h0 i hi).1) (by simp)] at hsum
      have e2 : ∑ j, blowWeight q j = blowWeight q a :=
        sum_eq_single a (fun i _ hi => (h0 i hi).2) (by simp)
      intro i
      rcases eq_or_ne i a with rfl | hi
      · rw [e1, e2, mul_one]
      · rw [(h0 i hi).1, (h0 i hi).2, mul_zero]
    · push Not at hhalf
      have hr : ∀ i, 0 < 1 / 2 - q i := fun i =>
        sub_pos.2 (lt_of_le_of_ne (hq.1 i).2 (hhalf i))
      have e : ∀ i, (∏ j, (1 / 2 - q j)) * (3 * p i - 2 * q i) = μ * blowWeight q i := fun i => by
        rw [← mul_prod_erase _ _ (mem_univ i), blowWeight]
        linear_combination (∏ j ∈ univ.erase i, (1 / 2 - q j)) * (h i).1
      have e' : ∏ j, (1 / 2 - q j) = μ * ∑ j, blowWeight q j := by
        rw [mul_sum, ← sum_congr rfl fun i _ => e i, ← mul_sum, hsum, mul_one]
      have hμ : μ ≠ 0 := fun hμ => by
        rw [hμ, zero_mul] at e'
        exact (prod_pos fun j _ => hr j).ne' e'
      intro i
      have := e i
      rw [e', mul_assoc] at this
      exact (mul_left_cancel₀ hμ this).symm
  funext i
  unfold blowUp
  rw [hE i, mul_div_cancel_left₀ _ (sum_blowWeight_pos hm).ne']
  ring

/-- The blow up is injective. -/
theorem blowUp_injOn : InjOn blowUp (octBelow 1) := by
  suffices h : ∀ {q r p : Fin 4 → ℝ} {μ ν : ℝ}, q ∈ octBelow 1 → r ∈ octBelow 1 →
      IsBlowUp q p μ → IsBlowUp r p ν → μ ≤ ν → q = r by
    intro q hq r hr e
    obtain ⟨μ, hμ⟩ := exists_isBlowUp hq
    obtain ⟨ν, hν⟩ := exists_isBlowUp hr
    rw [← e] at hν
    rcases le_total μ ν with l | l
    · exact h hq hr hμ hν l
    · exact (h hr hq hν hμ l).symm
  intro q r p μ ν hq hr hμ hν hle
  have key : ∀ i, r i ≤ q i := fun i => by
    by_contra hlt
    push Not at hlt
    obtain ⟨h1, h2⟩ := hμ.2.2 i
    obtain ⟨h3, h4⟩ := hν.2.2 i
    have h5 : μ * q i ≤ ν * r i := mul_le_mul hle hlt.le (hq.1.1 i).1 hν.1
    have h6 : (1 / 2 - r i) * (3 * p i - 2 * r i) < (1 / 2 - q i) * (3 * p i - 2 * q i) :=
      mul_lt_mul' (by linarith) (by linarith) h4 (by linarith [(hr.1.1 i).2])
    linarith
  have := (sum_eq_sum_iff_of_le fun i _ => key i).1 (hr.1.2.trans hq.1.2.symm)
  exact funext fun i => (this i (mem_univ i)).symm

/-- The root of the equation of one coordinate. -/
def blowRoot (c μ : ℝ) : ℝ :=
  ((1 + μ + c) - Real.sqrt ((1 + μ + c) ^ 2 - 4 * c)) / 4

/-- The root solves the equation. -/
theorem blowRoot_spec {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 ≤ μ) :
    (1 / 2 - blowRoot c μ) * (c - 2 * blowRoot c μ) = μ * blowRoot c μ ∧
      0 ≤ blowRoot c μ ∧ blowRoot c μ ≤ 1 / 2 ∧ 0 ≤ c - 2 * blowRoot c μ := by
  have hd : 0 ≤ (1 + μ + c) ^ 2 - 4 * c := by nlinarith [sq_nonneg (1 - c)]
  set d := Real.sqrt ((1 + μ + c) ^ 2 - 4 * c) with hdef
  have h2 : d ^ 2 = (1 + μ + c) ^ 2 - 4 * c := Real.sq_sqrt hd
  have h0 : 0 ≤ d := Real.sqrt_nonneg _
  have e : blowRoot c μ = ((1 + μ + c) - d) / 4 := rfl
  refine ⟨by rw [e]; linear_combination h2 / 8, ?_, ?_, ?_⟩ <;> rw [e]
  · have : d ≤ 1 + μ + c :=
      (pow_le_pow_iff_left₀ h0 (by linarith) two_ne_zero).1 (by linarith)
    linarith
  · have : μ + c - 1 ≤ d :=
      (le_abs_self _).trans ((sq_le_sq.1 (by nlinarith)).trans (abs_of_nonneg h0).le)
    linarith
  · have : 1 + μ - c ≤ d :=
      (le_abs_self _).trans ((sq_le_sq.1 (by nlinarith)).trans (abs_of_nonneg h0).le)
    linarith

/-- Every point of the piece is blown up from one of the octahedron. -/
theorem exists_blowUp_eq (hp : p ∈ openPiece) : ∃ q ∈ octBelow 1, blowUp q = p := by
  set S : ℝ → ℝ := fun μ => ∑ i, blowRoot (3 * p i) μ with hS
  have hp0 : ∀ i, 0 ≤ 3 * p i := fun i => by linarith [(hp.1.1 i).1]
  have hcont : Continuous S := continuous_finsetSum _ fun i _ => by
    unfold blowRoot
    fun_prop
  have h1 : S 1 ≤ 1 := by
    have : ∀ i, blowRoot (3 * p i) 1 ≤ 3 * p i / 4 := fun i => by
      obtain ⟨e, e0, e1, e2⟩ := blowRoot_spec (hp0 i) zero_le_one
      nlinarith
    calc S 1 ≤ ∑ i, 3 * p i / 4 := sum_le_sum fun i _ => this i
      _ ≤ 1 := by rw [← sum_div, ← mul_sum, hp.1.2]; norm_num
  have h0 : 1 ≤ S 0 := by
    have hroot : ∀ i, blowRoot (3 * p i) 0 = min 1 (3 * p i) / 2 := fun i => by
      have : (1 + 0 + 3 * p i) ^ 2 - 4 * (3 * p i) = (1 - 3 * p i) ^ 2 := by ring
      rw [blowRoot, this, Real.sqrt_sq_eq_abs]
      rcases le_total 1 (3 * p i) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]
        ring
    simp only [hS, hroot, Fin.sum_univ_four]
    have hs := hp.1.2
    rw [Fin.sum_univ_four] at hs
    rcases le_total 1 (3 * p 0) with a | a <;> rcases le_total 1 (3 * p 1) with b | b <;>
      rcases le_total 1 (3 * p 2) with c | c <;> rcases le_total 1 (3 * p 3) with d | d <;>
      simp only [min_eq_left, min_eq_right, a, b, c, d] <;>
      linarith [(hp.1.1 0).2, (hp.1.1 1).2, (hp.1.1 2).2, (hp.1.1 3).2, hp0 0, hp0 1, hp0 2,
        hp0 3]
  obtain ⟨μ, ⟨hμ0, hμ1⟩, hμ⟩ :=
    intermediate_value_Icc' zero_le_one hcont.continuousOn (show (1 : ℝ) ∈ Icc (S 1) (S 0) from
      ⟨h1, h0⟩)
  have hb : IsBlowUp (fun i => blowRoot (3 * p i) μ) p μ :=
    ⟨hμ0, hμ1, fun i => ⟨(blowRoot_spec (hp0 i) hμ0).1, (blowRoot_spec (hp0 i) hμ0).2.2.2⟩⟩
  exact ⟨_, hb.mem_and_eq
    ⟨fun i => ⟨(blowRoot_spec (hp0 i) hμ0).2.1, (blowRoot_spec (hp0 i) hμ0).2.2.1⟩, hμ⟩ hp⟩

/-- The blow up between the spaces. -/
def blowUpEquiv : ↥(octBelow 1) ≃ OpenPiece :=
  Equiv.ofBijective (fun q => ⟨blowUp q.1, blowUp_mem q.2⟩)
    ⟨fun a b h => Subtype.ext (blowUp_injOn a.2 b.2 (congrArg Subtype.val h)), fun p =>
      let ⟨q, hq, e⟩ := exists_blowUp_eq p.2
      ⟨⟨q, hq⟩, Subtype.ext e⟩⟩

/-- The blow up is continuous. -/
theorem continuous_blowUpEquiv : Continuous blowUpEquiv := by
  have hw : ∀ i, Continuous fun q : ↥(octBelow 1) => blowWeight q.1 i := fun i =>
    ((continuous_apply i).comp continuous_subtype_val).mul (continuous_finsetProd _ fun j _ =>
      continuous_const.sub ((continuous_apply j).comp continuous_subtype_val))
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  exact (((continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))).add
    ((hw i).div (continuous_finsetSum _ fun j _ => hw j)
      fun q => (sum_blowWeight_pos q.2).ne')).div_const 3

/-- The blow up is closed: the solutions of its equations over a closed set form a compact set. -/
theorem isClosedMap_blowUpEquiv : IsClosedMap blowUpEquiv := by
  intro C hC
  obtain ⟨C', hC', rfl⟩ := isClosed_induced_iff.1 hC
  set K : Set ((Fin 4 → ℝ) × (Fin 4 → ℝ) × ℝ) :=
    {z | (∀ i, z.1 i ∈ Icc (0 : ℝ) (1 / 2)) ∧ (∀ i, z.2.1 i ∈ Icc (0 : ℝ) 1) ∧
      z.2.2 ∈ Icc (0 : ℝ) 1 ∧ ∑ i, z.1 i = 1 ∧ z.1 ∈ C' ∧
      ∀ i, (1 / 2 - z.1 i) * (3 * z.2.1 i - 2 * z.1 i) = z.2.2 * z.1 i ∧
        0 ≤ 3 * z.2.1 i - 2 * z.1 i} with hK
  have hKc : IsCompact K := by
    refine (((isCompact_univ_pi fun _ : Fin 4 => isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2))).prod
      ((isCompact_univ_pi fun _ : Fin 4 => isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).of_isClosed_subset ?_ fun z hz =>
          ⟨fun i _ => hz.1 i, fun i _ => hz.2.1 i, hz.2.2.1⟩
    simp only [hK, ofPred_and, ofPred_forall]
    refine .inter (isClosed_iInter fun i => isClosed_Icc.preimage (by fun_prop)) <| .inter
      (isClosed_iInter fun i => isClosed_Icc.preimage (by fun_prop)) <| .inter
      (isClosed_Icc.preimage (by fun_prop)) <| .inter
      (isClosed_eq (by fun_prop) continuous_const) <| .inter
      (hC'.preimage continuous_fst) <| isClosed_iInter fun i => .inter ?_ ?_
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_le continuous_const (by fun_prop)
  have himage : blowUpEquiv '' (Subtype.val ⁻¹' C') =
      Subtype.val ⁻¹' ((fun z => z.2.1) '' K) := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨μ, hμ⟩ := exists_isBlowUp q.2
      refine ⟨(q.1, blowUp q.1, μ), ⟨q.2.1.1, fun i => ⟨((blowUp_mem q.2).1.1 i).1,
        ((blowUp_mem q.2).1.1 i).2.trans (by norm_num)⟩, ⟨hμ.1, hμ.2.1⟩, q.2.1.2, hq,
        hμ.2.2⟩, rfl⟩
    · rintro ⟨⟨q, p', μ⟩, ⟨hb, -, hμ, hs, hqC, he⟩, hp'⟩
      simp only at hp'
      obtain ⟨hm, e⟩ := IsBlowUp.mem_and_eq (q := q) (p := p') (μ := μ) ⟨hμ.1, hμ.2, he⟩
        ⟨hb, hs⟩ (hp' ▸ p.2)
      exact ⟨⟨q, hm⟩, hqC, Subtype.ext (e.trans hp')⟩
  rw [himage]
  exact (hKc.image (by fun_prop)).isClosed.preimage continuous_subtype_val

/-- **The piece is the octahedron without its vertices.** -/
def blowUpHomeomorph : ↥(octBelow 1) ≃ₜ OpenPiece :=
  blowUpEquiv.toHomeomorphOfContinuousClosed continuous_blowUpEquiv isClosedMap_blowUpEquiv

/-- The blow up keeps the hexagons. -/
theorem blowUp_eq_zero_iff (hq : q ∈ octBelow 1) (i : Fin 4) : blowUp q i = 0 ↔ q i = 0 := by
  have hE := div_nonneg (blowWeight_nonneg hq i) (sum_blowWeight_pos hq).le
  constructor <;> intro h
  · unfold blowUp at h
    linarith [(hq.1.1 i).1]
  · simp [blowUp, blowWeight, h]

/-- The blow up keeps the triangles at the corners. -/
theorem blowUp_eq_two_thirds_iff (hq : q ∈ octBelow 1) (i : Fin 4) :
    blowUp q i = 2 / 3 ↔ q i = 1 / 2 := by
  have hW := sum_blowWeight_pos hq
  have hle := (div_le_one hW).2
    (single_le_sum (fun j _ => blowWeight_nonneg hq j) (mem_univ i))
  constructor <;> intro h
  · unfold blowUp at h
    linarith [(hq.1.1 i).2]
  · have h0 : ∀ j, j ≠ i → blowWeight q j = 0 := fun j hj => by
      rw [blowWeight, prod_eq_zero (mem_erase.2 ⟨Ne.symm hj, mem_univ i⟩) (by linarith), mul_zero]
    have e : ∑ j, blowWeight q j = blowWeight q i :=
      sum_eq_single i (fun j _ hj => h0 j hj) (by simp)
    rw [blowUp, e, div_self (e ▸ hW).ne', h]
    norm_num

/-- The blow up commutes with the permutations of the coordinates. -/
theorem blowUp_perm (σ : Equiv.Perm (Fin 4)) (q : Fin 4 → ℝ) (i : Fin 4) :
    blowUp (fun j => q (σ.symm j)) i = blowUp q (σ.symm i) := by
  have hw : ∀ k, blowWeight (fun j => q (σ.symm j)) k = blowWeight q (σ.symm k) := fun k => by
    unfold blowWeight
    congr 1
    refine prod_equiv σ.symm (fun j => ?_) fun j _ => rfl
    simp [σ.symm.injective.eq_iff]
  simp only [blowUp, hw, Equiv.sum_comp σ.symm (fun j => blowWeight q j)]

/-- **The piece is a truncated octahedron without its truncations.** -/
def pieceHomeomorph : ↥(octBelow (5 / 6)) ≃ₜ OpenPiece :=
  pullHomeomorph.trans blowUpHomeomorph

/-- The homeomorphism keeps the hexagons. -/
theorem pieceHomeomorph_apply_eq_zero_iff (q : ↥(octBelow (5 / 6))) (i : Fin 4) :
    (pieceHomeomorph q).1 i = 0 ↔ q.1 i = 0 :=
  (blowUp_eq_zero_iff (pullHomeomorph q).2 i).trans (pullHomeomorph_apply_eq_zero_iff q i)

/-- The homeomorphism keeps the triangles at the corners. -/
theorem pieceHomeomorph_apply_eq_two_thirds_iff (q : ↥(octBelow (5 / 6))) (i : Fin 4) :
    (pieceHomeomorph q).1 i = 2 / 3 ↔ q.1 i = 1 / 2 :=
  (blowUp_eq_two_thirds_iff (pullHomeomorph q).2 i).trans (pullHomeomorph_apply_eq_half_iff q i)

/-- The homeomorphism commutes with the permutations of the coordinates. -/
theorem pieceHomeomorph_perm (σ : Equiv.Perm (Fin 4)) {q q' : ↥(octBelow (5 / 6))}
    (h : ∀ m, q'.1 m = q.1 (σ.symm m)) :
    pieceHomeomorph q' = permPiece σ (pieceHomeomorph q) := by
  refine Subtype.ext (funext fun i => ?_)
  rw [permPiece_apply]
  show blowUp (pullHomeomorph q').1 i = blowUp (pullHomeomorph q).1 (σ.symm i)
  rw [← blowUp_perm σ]
  exact congrFun (congrArg blowUp (funext (pullHomeomorph_perm σ h))) i

end FundamentalShadowLink
