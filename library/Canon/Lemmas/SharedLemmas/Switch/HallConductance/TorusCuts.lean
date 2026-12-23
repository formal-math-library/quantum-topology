/-
Cuts of the torus and the averaged current of a uniform twist.
-/
import Canon.Lemmas.SharedLemmas.Switch.HallConductance.System
import Canon.Lemmas.SharedLemmas.Switch.HallConductance.FockAlgebra

/-!
# The cuts of a torus

Every class `c` of a coordinate gives a cut of the torus, at the signed distance from `c`.  For a
term whose sites lift to the plane the gauge generator of a uniform twist, the lifted position over
`L`, differs from the average over the cuts near the term of the charges of their positive sides
by a multiple of the charge of the term.  So the derivative of the twisted Hamiltonian is minus the
average over all cuts of the currents across their near boundaries.

* `SharedLemmas.isCut_torusCut`: the cuts.
* `SharedLemmas.ChargedTerms.commutator_lift_eq`: one term.
* `SharedLemmas.HallTorus.torusTerms`: the terms of a Hamiltonian on the torus.
* `SharedLemmas.HallTorus.lineDeriv_spreadTwistedHamiltonian_eq_cuts`: the derivative as an average.
-/

open Finset LatticeDynamics Quantum Quantum.Lattice

namespace SharedLemmas

variable {L : ℕ} [NeZero L]

/-- The signed distance from the class `c` of the coordinate `k`. -/
def torusCut (k : Fin 2) (c : ZMod L) (x : Fin 2 → ZMod L) : ℤ := (x k - c).valMinAbs

/-- The signed distances from classes of coordinates are cuts. -/
theorem isCut_torusCut (k : Fin 2) (c : ZMod L) : IsCut (torusGeometry 2 L) L (torusCut k c) := by
  have hd : ∀ x y : Fin 2 → ZMod L,
      (x k - y k).valMinAbs.natAbs ≤ (torusGeometry 2 L).dist x y :=
    fun x y => (torusDist_le_iff x y _).1 le_rfl k
  refine ⟨fun x => ?_, fun x y => ?_, fun x y hx hy => ?_⟩
  · have := ZMod.natAbs_valMinAbs_le (x k - c)
    simp only [torusCut]
    omega
  · have h1 := hd x y
    have h2 : (x k - c).valMinAbs.natAbs ≤
        ((y k - c).valMinAbs + (x k - y k).valMinAbs).natAbs := by
      rw [show x k - c = y k - c + (x k - y k) by ring]
      exact ZMod.natAbs_valMinAbs_add_le _ _
    simp only [torusCut]
    omega
  · set a := torusCut k c x with ha
    set b := torusCut k c y with hb
    set e := (y k - x k).valMinAbs with he
    have hcast : (L : ℤ) ∣ a + e - b := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [ha, hb, he, torusCut, Int.cast_sub, Int.cast_add, ZMod.coe_valMinAbs]
      ring
    have he' : e.natAbs ≤ (torusGeometry 2 L).dist x y := by
      rw [(torusGeometry 2 L).dist_comm]
      exact hd y x
    have hb' : 2 * b.natAbs ≤ L := by
      have := ZMod.natAbs_valMinAbs_le (y k - c)
      simp only [hb, torusCut]
      omega
    rcases le_or_gt a.natAbs e.natAbs with h | h
    · exact .inl (h.trans he')
    · right
      have hpos : 0 < a + e - b := by omega
      have := Int.le_of_dvd hpos hcast
      omega

/-- The number of cuts within `w` of a site that a displacement of at most `w` leaves on the
nonnegative side. -/
theorem card_filter_near_cut {w : ℕ} (hw : 2 * w < L) (a : ZMod L) {δ : ℤ} (hδ : δ.natAbs ≤ w) :
    (((univ : Finset (ZMod L)).filter fun c =>
      (a - c).valMinAbs.natAbs ≤ w ∧ 0 ≤ (a - c).valMinAbs + δ).card : ℤ) = w + 1 + δ := by
  have h : (((univ : Finset (ZMod L)).filter fun c =>
      (a - c).valMinAbs.natAbs ≤ w ∧ 0 ≤ (a - c).valMinAbs + δ)).card =
      (Icc (-δ) (w : ℤ)).card := by
    refine card_bij' (fun c _ => (a - c).valMinAbs) (fun t _ => a - (t : ZMod L)) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc
      simp only [mem_Icc]
      omega
    · intro t ht
      simp only [mem_Icc] at ht
      simp only [mem_filter, mem_univ, true_and, sub_sub_cancel]
      rw [(ZMod.valMinAbs_spec (t : ZMod L) t).2 ⟨rfl, by constructor <;> omega⟩]
      omega
    · intro c _
      simp
    · intro t ht
      simp only [mem_Icc] at ht
      rw [sub_sub_cancel]
      exact (ZMod.valMinAbs_spec (t : ZMod L) t).2 ⟨rfl, by constructor <;> omega⟩
  rw [h, Int.card_Icc]
  omega

/-- A site displaced from an anchor near a cut is at the displaced signed distance. -/
theorem torusCut_add {w : ℕ} (hw : 4 * w < L) {k : Fin 2} {c : ZMod L} {x y : Fin 2 → ZMod L}
    {δ : ℤ} (hδ : δ.natAbs ≤ w) (hy : y k = x k + (δ : ZMod L))
    (hx : (torusCut k c x).natAbs ≤ w) : torusCut k c y = torusCut k c x + δ := by
  refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, by constructor <;> omega⟩
  simp only [torusCut, Int.cast_add, ZMod.coe_valMinAbs, hy]
  ring

namespace ChargedTerms

variable {D : (Fin 2 → ZMod L) → ℕ} {A : Type*} [CStarAlgebra A]
  {emb : ∀ X : Finset (Fin 2 → ZMod L), VolumeOp D X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra D emb} {ν : ∀ x, VolumeOp D {x}} {κ : Type*}
  (d : ChargedTerms hι ν κ)

/-- The lifted position of a term as the charges of the positive sides of the cuts near it. -/
theorem commutator_lift_eq (k : Fin 2) (i : κ) {R : ℕ} (hR : d.range ≤ R) (hL : 12 * R < L)
    (l : (Fin 2 → ZMod L) → ℤ) (a : ℤ) (ha : (a : ZMod L) = d.anchor i k)
    (hl : ∀ x ∈ d.S i, (l x : ZMod L) = x k ∧ (l x - a).natAbs ≤ R) :
    Complex.I • ((∑ x ∈ d.S i, (((l x : ℝ) / L : ℝ) : ℂ) • emb {x} (ν x)) * d.op i -
        d.op i * ∑ x ∈ d.S i, (((l x : ℝ) / L : ℝ) : ℂ) • emb {x} (ν x)) =
      -((((L : ℝ)⁻¹ : ℝ) : ℂ) • ∑ c ∈ univ.filter
        (fun c => d.anchor i ∈ nearCut (torusCut k c) (3 * R)),
          boundaryCurrent hι (d.part i) ν {x | 0 ≤ torusCut k c x} univ) := by
  set C := univ.filter fun c : ZMod L => d.anchor i ∈ nearCut (torusCut k c) (3 * R) with hC
  set B := ∑ c ∈ C, regionCharge hι ν (posCut (torusCut k c) ∩ d.S i) with hB
  set T := ∑ x ∈ d.S i, (((l x : ℝ) / L : ℝ) : ℂ) • emb {x} (ν x) with hT
  -- the currents see the charge of the part of the positive side in the support
  have hcur : ∀ c, boundaryCurrent hι (d.part i) ν {x | 0 ≤ torusCut k c x} univ = Complex.I •
      (d.op i * regionCharge hι ν (posCut (torusCut k c) ∩ d.S i) -
        regionCharge hι ν (posCut (torusCut k c) ∩ d.S i) * d.op i) := by
    intro c
    have hsplit : regionCharge hι ν (posCut (torusCut k c)) =
        regionCharge hι ν (posCut (torusCut k c) ∩ d.S i) +
          regionCharge hι ν (posCut (torusCut k c) \ d.S i) :=
      (sum_inter_add_sum_sdiff _ _ _).symm
    have hc : Commute (regionCharge hι ν (posCut (torusCut k c) \ d.S i)) (d.op i) :=
      d.commute_regionCharge (d.op_mem i) (.inr disjoint_sdiff)
    rw [boundaryCurrent_part, hsplit, add_mul, mul_add, hc.eq, add_sub_add_right_eq_sub]
  -- the charges of the positive sides count the lifted positions
  have hsum : B = (L : ℂ) • T + ((3 * R + 1 - a : ℤ) : ℂ) • regionCharge hι ν (d.S i) := by
    have h1 : B = ∑ x ∈ d.S i,
        (((C.filter fun c => 0 ≤ torusCut k c x).card : ℤ) : ℂ) • emb {x} (ν x) := by
      simp only [hB, regionCharge]
      rw [sum_comm' (t' := d.S i) (s' := fun x => C.filter fun c => 0 ≤ torusCut k c x)
        (fun c x => by simp only [mem_inter, mem_posCut, mem_filter]; tauto)]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_const, Int.cast_natCast, Nat.cast_smul_eq_nsmul]
    rw [h1, hT, regionCharge, smul_sum, smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hlx, hla⟩ := hl x hx
    have hxk : x k = d.anchor i k + ((l x - a : ℤ) : ZMod L) := by
      rw [Int.cast_sub, hlx, ha]
      ring
    have hcount : ((C.filter fun c => 0 ≤ torusCut k c x).card : ℤ) =
        (3 * R : ℕ) + 1 + (l x - a) := by
      rw [← card_filter_near_cut (L := L) (w := 3 * R) (by omega) (d.anchor i k) (δ := l x - a)
        (by omega), hC, filter_filter]
      congr 2
      refine filter_congr fun c _ => ?_
      rw [mem_nearCut]
      refine and_congr_right fun hc => ?_
      rw [torusCut_add (w := 3 * R) (by omega) (δ := l x - a) (by omega) hxk hc]
      rfl
    have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    rw [smul_smul, ← add_smul, hcount]
    congr 1
    push_cast
    field_simp
    ring
  have hQ : Commute (regionCharge hι ν (d.S i)) (d.op i) :=
    d.commute_regionCharge (d.op_mem i) (.inl subset_rfl)
  have hsum' : ∑ c ∈ C, boundaryCurrent hι (d.part i) ν {x | 0 ≤ torusCut k c x} univ =
      Complex.I • (d.op i * B - B * d.op i) := by
    rw [sum_congr rfl fun c _ => hcur c, hB, ← smul_sum, mul_sum, sum_mul, sum_sub_distrib]
  rw [hsum', hsum]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hQ.eq, add_sub_add_right_eq_sub]
  rw [← smul_sub (L : ℂ), smul_comm Complex.I (L : ℂ), smul_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne L)), one_smul,
    ← smul_neg, neg_sub]

end ChargedTerms

namespace HallTorus

open Quantum.HallTorus

variable {L m : ℕ} [NeZero L]

/-- The sets of sites of diameter at most `R`. -/
abbrev ShortSet (L R : ℕ) : Type :=
  {X : Finset (Fin 2 → ZMod L) // ∀ x ∈ X, ∀ y ∈ X, torusDist x y ≤ R}

open Classical in
/-- A site of a set, the origin for the empty set. -/
noncomputable def ShortSet.anchor {R : ℕ} (X : ShortSet L R) : Fin 2 → ZMod L :=
  if h : X.1.Nonempty then h.choose else 0

omit [NeZero L] in
/-- The anchor of a nonempty set is in it. -/
theorem ShortSet.anchor_mem {R : ℕ} (X : ShortSet L R) (h : X.1.Nonempty) : X.anchor ∈ X.1 := by
  rw [ShortSet.anchor, dif_pos h]
  exact h.choose_spec

/-- A set is in the ball around its anchor. -/
theorem ShortSet.subset_ball {R : ℕ} (X : ShortSet L R) :
    X.1 ⊆ (torusGeometry 2 L).ball X.anchor R := fun y hy =>
  ((torusGeometry 2 L).mem_ball _ _ _).2 (X.2 _ (X.anchor_mem ⟨y, hy⟩) _ hy)

/-- Few sets have a given anchor. -/
theorem ShortSet.card_filter_anchor_le {R : ℕ} (x : Fin 2 → ZMod L) :
    ((univ : Finset (ShortSet L R)).filter fun X => X.anchor = x).card ≤ 2 ^ (4 * (1 + R) ^ 2) := by
  have h1 : ((torusGeometry 2 L).ball x R).card ≤ 4 * (1 + R) ^ 2 := by
    have h := (torusGeometry 2 L).card_ball_le x R
    simp only [torusGeometry] at h ⊢
    rw [show ((2 : ℝ) ^ 2) * (1 + R : ℝ) ^ 2 = ((4 * (1 + R) ^ 2 : ℕ) : ℝ) by push_cast; ring] at h
    exact Nat.cast_le.1 h
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos h1)
  rw [← card_powerset]
  refine card_le_card_of_injOn Subtype.val (fun X hX => ?_) Subtype.val_injective.injOn
  simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hX
  rw [mem_coe, mem_powerset, ← hX]
  exact X.subset_ball

variable (h : Finset (Fin 2 → ZMod L) → Observable L m) (hh : ∀ X, IsChargeConservingTerm X (h X))

/-- The terms at the sets of diameter at most `R`. -/
noncomputable def torusTerms (R : ℕ) :
    ChargedTerms (isQuasiLocalAlgebra_embed (L := L) (m := m)) siteNumber (ShortSet L R) where
  G := torusGeometry 2 L
  action := (exists_isChargeAction L m).choose
  isChargeAction := (exists_isChargeAction L m).choose_spec
  P := conservingNet L m
  isCommutingNet := isCommutingNet_conservingNet
  action_apply _ a ha φ :=
    apply_eq_of_commute_charge (exists_isChargeAction L m).choose_spec (mem_conservingNet.1 ha).2 φ
  charge_mem x := embed_siteNumber x ▸ charge_mem_conservingNet x
  S X := X.1
  anchor := ShortSet.anchor
  term X := (fockEquiv L m).symm (h X.1)
  range := R
  subset_ball := ShortSet.subset_ball
  term_mem X := by
    rw [embed_univ_symm]
    exact mem_conservingNet_of_term (hh X.1)
  isSelfAdjoint_term X := (hh X.1).1.map (fockEquiv L m).symm

/-- The elements of the terms. -/
theorem op_torusTerms {R : ℕ} (X : ShortSet L R) : (torusTerms h hh R).op X = h X.1 :=
  embed_univ_symm _

variable {R : ℕ} (hsupp : ∀ X, h X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, torusDist x y ≤ R)

include hsupp in
/-- Sums over the terms of the system are sums over all sets. -/
theorem sum_shortSet {M : Type*} [AddCommMonoid M] (f : Finset (Fin 2 → ZMod L) → M)
    (hf : ∀ X, h X = 0 → f X = 0) : ∑ X : ShortSet L R, f X.1 = ∑ X, f X := by
  classical
  rw [← sum_filter_of_ne (s := univ) (p := fun X => ∀ x ∈ X, ∀ y ∈ X, torusDist x y ≤ R)
    fun X _ hX => hsupp X fun h0 => hX (hf X h0)]
  exact (sum_subtype _ (fun X => by simp) _).symm

include hsupp in
/-- The Hamiltonian of the system is the Hamiltonian at zero flux. -/
theorem hamiltonian_torusTerms :
    embed L m univ (volumeHamiltonian (torusTerms h hh R).interaction univ) = ∑ X, h X := by
  rw [ChargedTerms.emb_volumeHamiltonian, sum_congr rfl fun X _ => op_torusTerms h hh X]
  exact sum_shortSet h hsupp h fun _ hX => hX

include hsupp in
/-- The derivative of the twisted Hamiltonian along a cycle is minus the average over the cuts of
the currents across their near boundaries. -/
theorem lineDeriv_spreadTwistedHamiltonian_eq_cuts (hL : 12 * R < L)
    (lift : Finset (Fin 2 → ZMod L) → (Fin 2 → ZMod L) → Fin 2 → ℤ)
    (hlift : ∀ X, h X ≠ 0 → IsShortLift X (lift X)) (k : Fin 2) :
    lineDeriv ℝ (spreadTwistedHamiltonian h) 0
        (Pi.single k 1) =
      -((((L : ℝ)⁻¹ : ℝ) : ℂ) • ∑ c : ZMod L, ∑ i ∈ univ.filter
        (fun i => (torusTerms h hh R).anchor i ∈ nearCut (torusCut k c) (3 * R)),
        boundaryCurrent isQuasiLocalAlgebra_embed ((torusTerms h hh R).part i) siteNumber
          {x | 0 ≤ torusCut k c x} univ) := by
  rw [lineDeriv_spreadTwistedHamiltonian h hh lift hlift,
    ← sum_shortSet h hsupp _ fun X hX => ?_]
  · rw [sum_comm' (t' := univ) (s' := fun i => univ.filter
      fun c => (torusTerms h hh R).anchor i ∈ nearCut (torusCut k c) (3 * R))
      (fun c i => by simp)]
    refine Eq.trans ?_ ((congrArg Neg.neg smul_sum).trans (sum_neg_distrib _).symm).symm
    refine sum_congr rfl fun X _ => ?_
    by_cases hX : h X.1 = 0
    · simp [hX, ChargedTerms.boundaryCurrent_part, op_torusTerms]
    have hl := hlift X.1 hX
    have h1 := (torusTerms h hh R).commutator_lift_eq k X (R := R) le_rfl hL
      (fun x => lift X.1 x k)
      (if X.1.Nonempty then lift X.1 X.anchor k else (X.anchor k).valMinAbs) ?_ fun x hx => ?_
    · simp only [embed_siteNumber, op_torusTerms] at h1
      exact h1
    · split_ifs with hne
      · exact congrFun (hl.1 _ (X.anchor_mem hne)) k
      · exact ZMod.coe_valMinAbs _
    · refine ⟨congrFun (hl.1 x hx) k, ?_⟩
      rw [if_pos ⟨x, hx⟩]
      have h3 := shortLift_abs_sub_le hl hx (X.anchor_mem ⟨x, hx⟩)
        (hsupp X.1 hX x hx _ (X.anchor_mem ⟨x, hx⟩)) k
      rw [abs_le] at h3
      omega
  · simp [hX]

end HallTorus

end SharedLemmas

