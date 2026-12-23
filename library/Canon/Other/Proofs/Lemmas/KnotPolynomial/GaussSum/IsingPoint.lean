import Canon.Other.Proofs.Lemmas.KnotPolynomial.GaussSum.EvenCable
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySmallDiagrams

/-!
# The bracket where a circle is worth a square root of two

Where the square of a circle is two, a smoothed diagram is a power of the circle times the sum
over the potentials modulo two on the shaded faces of the circle at the smoothings that join
shaded faces, zero where such potentials differ. So the bracket is a sum over these potentials
of one weight at each crossing.

## Main results

* `Canon.UnorientedDiagram.Shading.pow_mul_sum_joinWeight`
* `Canon.UnorientedDiagram.Shading.pow_mul_bracketEval_eq_sum`
-/

noncomputable section

open Finset Module

namespace Canon.UnorientedDiagram.Shading

variable [Fact (Nat.Prime 2)] {D : UnorientedDiagram} (s : D.Shading)

/-- The weight of a difference of potentials at a smoothing, for a circle worth `δ`. -/
def joinWeight (δ : ℂ) (j : Fin 3) (sh : Bool) (t : ZMod 2) : ℂ :=
  if decide (j = 0) = sh then (if t = 0 then δ else 0) else 1

open Classical in
/-- Where a circle squares to two, the sum over the potentials of the weights of a resolution
without straight crossings is a power of the circle. -/
theorem pow_mul_sum_joinWeight (hD : D.IsPlanar) {δ : ℂ} (hδ : δ ^ 2 = 2)
    {π : Fin D.numCrossings → Fin 3} (hπ : ∀ c, π c ≠ 2) :
    ∑ u : s.potentials (ZMod 2), ∏ c, joinWeight δ (π c) (s.shaded (c, 0))
        (u.1 (c, 0) - u.1 (c, 2)) =
      δ ^ (D.resolveCircles π + finrank (ZMod 2) (s.potentials (ZMod 2))) := by
  let o : Fin D.numCrossings → Bool := fun _ => false
  let J : Fin D.numCrossings → Prop := fun c => decide (π c = 0) = s.shaded (c, 0)
  set q := numClassesUnder D.edge D.turn
  let K : Submodule (ZMod 2) (s.faceDiffs (ZMod 2)) :=
    { carrier := {k | ∀ c, J c → k.1 c = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun hk hl c hc => by simp [hk c hc, hl c hc]
      smul_mem' := fun r k hk c hc => by simp [hk c hc] }
  let L : Submodule (ZMod 2) (s.swap.faceDiffs (ZMod 2)) :=
    { carrier := {l | ∀ c, ¬ J c → l.1 c = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun hk hl c hc => by simp [hk c hc, hl c hc]
      smul_mem' := fun r k hk c hc => by simp [hk c hc] }
  have hs2 : ∀ c, s.swap.sign (ZMod 2) c = 1 := fun c => by
    unfold sign; split_ifs <;> rfl
  -- the two spaces are the pairs of differences of the resolution
  have hpairs : finrank (ZMod 2) (s.stepPairs (ZMod 2) π o) =
      finrank (ZMod 2) K + finrank (ZMod 2) L := by
    have hrel : ∀ c (k l : ZMod 2), stepRelation (ZMod 2) (π c) (o c)
        (if s.shaded (c, 0) then k else l) (if s.shaded (c, 0) then l else k) = 0 ↔
        (J c → k = 0) ∧ (¬ J c → l = 0) := fun c k l => by
      rw [stepRelation_eq_zero_iff]
      simp only [ne_eq, hπ c, not_false_iff, true_and, false_imp_iff, and_true, J]
    let e : s.stepPairs (ZMod 2) π o ≃ₗ[ZMod 2] K × L :=
      { toFun := fun x => (⟨⟨x.1.1, x.2.1⟩, fun c hc => ((hrel c _ _).1 (x.2.2.2 c)).1 hc⟩,
          ⟨⟨x.1.2, x.2.2.1⟩, fun c hc => ((hrel c _ _).1 (x.2.2.2 c)).2 hc⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨(y.1.1.1, y.2.1.1), y.1.1.2, y.2.1.2,
          fun c => (hrel c _ _).2 ⟨y.1.2 c, y.2.2 c⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [e.finrank_eq, finrank_prod]
  have hcircles : D.resolveCircles π = finrank (ZMod 2) K + finrank (ZMod 2) L + q := by
    rw [← hpairs, ← s.finrank_stateColourings (ZMod 2) hD π o,
      stateColourings_eq_invariantFunctions hπ, finrank_invariantFunctions, resolveCircles]
  -- counting the pairings of the differences with tuples on the joins in two orders
  have hdual : Fintype.card {c // J c} + finrank (ZMod 2) K =
      finrank (ZMod 2) (s.faceDiffs (ZMod 2)) + finrank (ZMod 2) L := by
    have e1 : ∀ k : (s.faceDiffs (ZMod 2)), ∑ w : {c // J c} → ZMod 2, (ZMod.stdAddChar (∑ c,
        w c * k.1 c) : ℂ) =
        if k ∈ K then ((2 ^ Fintype.card {c // J c} : ℕ) : ℂ) else 0 := fun k => by
      rw [sum_congr rfl fun w _ => stdAddChar_sum univ fun c => w c * k.1 c.1,
        ← Fintype.prod_sum fun (c : {c // J c}) (t : ZMod 2) => ZMod.stdAddChar (t * k.1 c.1),
        prod_congr rfl fun c _ => AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar 2)]
      by_cases hk : k ∈ K
      · rw [if_pos hk, prod_congr rfl fun (c : {c // J c}) _ => congrArg Nat.cast
          (if_pos (hk c.1 c.2)), prod_const, card_univ, ZMod.card]
        norm_num
      · obtain ⟨c, hc, hne⟩ : ∃ c, J c ∧ k.1 c ≠ 0 := by
          by_contra h; push Not at h; exact hk h
        rw [if_neg hk, prod_eq_zero (mem_univ (⟨c, hc⟩ : {c // J c}))]
        simp [hne]
    let pad : ({c // J c} → ZMod 2) → Fin D.numCrossings → ZMod 2 := fun w c =>
      if h : J c then w ⟨c, h⟩ else 0
    have hdot : ∀ w (k : Fin D.numCrossings → ZMod 2),
        ∑ c : {c // J c}, w c * k c = ∑ c, pad w c * k c := fun w k => by
      calc ∑ c : {c // J c}, w c * k c = ∑ c : {c // J c}, pad w c * k c :=
            sum_congr rfl fun c _ => by simp [pad, c.2]
        _ = ∑ c ∈ univ.filter J, pad w c * k c :=
            (sum_subtype (univ.filter J) (by simp) fun c => pad w c * k c).symm
        _ = ∑ c, pad w c * k c :=
            sum_filter_of_ne fun c _ hne => by
              by_contra hc; exact hne (mul_eq_zero_of_left (dif_neg (show ¬ J c from hc)) _)
    have e2 : ∀ w, ∑ k : (s.faceDiffs (ZMod 2)), (ZMod.stdAddChar (∑ c : {c // J c},
        w c * k.1 c.1) : ℂ) =
        if pad w ∈ s.swap.faceDiffs (ZMod 2) then (Fintype.card (s.faceDiffs (ZMod 2)) : ℂ) else 0
            := fun w => by
      let φ : (s.faceDiffs (ZMod 2)) →+ ZMod 2 := AddMonoidHom.mk' (fun k => ∑ c, pad w c * k.1 c)
        fun k l => by simp [mul_add, sum_add_distrib]
      have hmem : pad w ∈ s.swap.faceDiffs (ZMod 2) ↔ ∀ k, φ k = 0 := by
        rw [mem_faceDiffs_iff hD, swap_swap]
        simp only [hs2, one_mul, φ, AddMonoidHom.mk'_apply, Subtype.forall]
      rw [sum_congr rfl fun k _ => show ZMod.stdAddChar (∑ c : {c // J c}, w c * k.1 c.1) =
        (ZMod.stdAddChar.compAddMonoidHom φ) k by
          rw [AddChar.compAddMonoidHom_apply, hdot]; rfl]
      by_cases hw : pad w ∈ s.swap.faceDiffs (ZMod 2)
      · simp [hw, hmem.1 hw]
      · rw [if_neg hw]
        refine AddChar.sum_eq_zero_of_ne_one (AddChar.ne_one_iff.2 ?_)
        obtain ⟨k, hk⟩ := not_forall.1 (mt hmem.2 hw)
        exact ⟨k, fun h => hk (ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one
            _).symm))⟩
    have hcL : Fintype.card {w // pad w ∈ s.swap.faceDiffs (ZMod 2)} = Fintype.card L := by
      refine Fintype.card_congr
        { toFun := fun w => ⟨⟨pad w.1, w.2⟩, fun c hc => by simp [pad, hc]⟩
          invFun := fun l => ⟨fun c => l.1.1 c.1, ?_⟩
          left_inv := fun w => Subtype.ext (funext fun c => by simp [pad, c.2])
          right_inv := fun l => Subtype.ext (Subtype.ext (funext fun c => ?_)) }
      · convert l.1.2 using 1
        funext c
        by_cases hc : J c <;> simp [pad, hc, l.2 c]
      · by_cases hc : J c <;> simp [pad, hc, l.2 c]
    have hsum := (sum_congr rfl fun k (_ : k ∈ univ) => e1 k).symm.trans
      (sum_comm.trans (sum_congr rfl fun w (_ : w ∈ univ) => e2 w))
    rw [← sum_filter, ← sum_filter, sum_const, sum_const, ← Fintype.card_subtype,
      ← Fintype.card_subtype, nsmul_eq_mul, nsmul_eq_mul, hcL] at hsum
    have hnat : 2 ^ finrank (ZMod 2) K * 2 ^ Fintype.card {c // J c} =
        2 ^ finrank (ZMod 2) L * 2 ^ finrank (ZMod 2) (s.faceDiffs (ZMod 2)) := by
      have hc : ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V],
          Fintype.card V = 2 ^ finrank (ZMod 2) V := fun V _ _ _ => by
        rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
      rw [hc L, hc (s.faceDiffs (ZMod 2)), show Fintype.card {k : (s.faceDiffs (ZMod 2)) // k ∈ K} =
          Fintype.card K from rfl, hc K] at hsum
      exact_mod_cast hsum
    rw [← pow_add, ← pow_add] at hnat
    have := Nat.pow_right_injective (le_refl 2) hnat
    omega
  -- the sum itself
  let P : s.potentials (ZMod 2) →ₗ[ZMod 2] s.faceDiffs (ZMod 2) :=
    (D.crossingDiff (ZMod 2)).restrict fun u hu => Submodule.mem_map_of_mem hu
  have hP : Function.Surjective P := fun ⟨_, u, hu, rfl⟩ => ⟨⟨u, hu⟩, rfl⟩
  have hpot : finrank (ZMod 2) (s.potentials (ZMod 2)) =
      finrank (ZMod 2) (s.faceDiffs (ZMod 2)) + q := by
    rw [show finrank (ZMod 2) (s.potentials (ZMod 2)) = _ from finrank_invariantFunctions,
      show q = _ from numClassesUnder_eq_card_quotient D.edge.injective (turn_injective _),
      s.finrank_faceDiffs_add]
  have hker : Nat.card P.toAddMonoidHom.ker = 2 ^ q := by
    rw [show Nat.card P.toAddMonoidHom.ker = Nat.card (LinearMap.ker P) from rfl,
      Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
    have hr := LinearMap.finrank_range_add_finrank_ker P
    rw [LinearMap.range_eq_top.2 hP, finrank_top, hpot] at hr
    congr 1
    omega
  have hsum := sum_comp_eq_card_ker_mul P.toAddMonoidHom hP fun k : (s.faceDiffs (ZMod 2)) =>
    ∏ c, joinWeight δ (π c) (s.shaded (c, 0)) (k.1 c)
  have hval : ∀ k : (s.faceDiffs (ZMod 2)), ∏ c, joinWeight δ (π c) (s.shaded (c, 0)) (k.1 c) =
      if k ∈ K then δ ^ Fintype.card {c // J c} else 0 := fun k => by
    by_cases hk : k ∈ K
    · rw [if_pos hk, Fintype.card_subtype, ← prod_const, prod_filter]
      refine prod_congr rfl fun c _ => ?_
      by_cases hc : J c
      · rw [if_pos hc, joinWeight, if_pos hc, if_pos (hk c hc)]
      · rw [if_neg hc, joinWeight, if_neg hc]
    · obtain ⟨c, hc, hne⟩ : ∃ c, J c ∧ k.1 c ≠ 0 := by
        by_contra h; push Not at h; exact hk h
      rw [if_neg hk, prod_eq_zero (mem_univ c)]
      rw [joinWeight, if_pos hc, if_neg hne]
  rw [show (∑ u : s.potentials (ZMod 2), ∏ c, joinWeight δ (π c) (s.shaded (c, 0))
      (u.1 (c, 0) - u.1 (c, 2))) = _ from hsum, hker, sum_congr rfl fun k _ => hval k, ← sum_filter,
    sum_const, ← Fintype.card_subtype, show Fintype.card {k : (s.faceDiffs (ZMod 2)) // k ∈ K} =
        Fintype.card K from rfl,
    ← Nat.card_eq_fintype_card (α := K), Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← hδ, ← pow_mul, ← pow_mul,
    ← pow_add, ← pow_add, hcircles, hpot]
  congr 1
  omega

open Classical in
/-- Where a circle squares to two, the bracket is a sum over the potentials modulo two. -/
theorem pow_mul_bracketEval_eq_sum {a : ℂˣ} (hδ : bracketEval a circleValue ^ 2 = 2)
    (hD : D.IsPlanar) :
    bracketEval a circleValue ^ finrank (ZMod 2) (s.potentials (ZMod 2)) *
        bracketEval a D.kauffmanBracket =
      bracketEval a circleValue ^ D.numFreeCircles * ∑ u : s.potentials (ZMod 2), ∏ c,
        ((a : ℂ) * joinWeight (bracketEval a circleValue) 0 (s.shaded (c, 0))
            (u.1 (c, 0) - u.1 (c, 2)) +
          (a : ℂ)⁻¹ * joinWeight (bracketEval a circleValue) 1 (s.shaded (c, 0))
            (u.1 (c, 0) - u.1 (c, 2))) := by
  set δ := bracketEval a circleValue
  have ha0 : (a : ℂ) ≠ 0 := a.ne_zero
  rw [sum_congr rfl fun u _ => (prod_congr rfl fun c _ => add_comm _ _).trans (prod_add _ _ univ),
    sum_comm, mul_sum, kauffmanBracket, map_sum, mul_sum]
  refine (sum_congr (by rw [powerset_univ]) fun B _ => ?_)
  let π : Fin D.numCrossings → Fin 3 := fun c => if c ∈ B then 1 else 0
  have hπ : ∀ c, π c ≠ 2 := fun c => by simp only [π]; split_ifs <;> decide
  rw [map_mul, map_pow, bracketEval_T, D.stateCircles_eq_resolveCircles,
    show ∑ u : s.potentials (ZMod 2), (∏ c ∈ B, (a : ℂ)⁻¹ * joinWeight δ 1 (s.shaded (c, 0))
        (u.1 (c, 0) - u.1 (c, 2))) * ∏ c ∈ univ \ B, (a : ℂ) * joinWeight δ 0 (s.shaded (c, 0))
          (u.1 (c, 0) - u.1 (c, 2)) =
      ((a : ℂ)⁻¹ ^ B.card * (a : ℂ) ^ (univ \ B).card) *
        ∑ u : s.potentials (ZMod 2), ∏ c, joinWeight δ (π c) (s.shaded (c, 0))
          (u.1 (c, 0) - u.1 (c, 2)) from ?_, s.pow_mul_sum_joinWeight hD hδ hπ]
  · rw [card_univ_sdiff, Fintype.card_fin,
      show D.resolveCircles π = D.resolveCircles fun c => if c ∈ B then 1 else 0 from rfl,
      show (a : ℂ)⁻¹ ^ B.card * (a : ℂ) ^ (D.numCrossings - B.card) =
        (a : ℂ) ^ ((D.numCrossings : ℤ) - 2 * B.card) by
      have := card_le_univ B
      rw [Fintype.card_fin] at this
      rw [← zpow_natCast, ← zpow_natCast, inv_zpow', ← zpow_add₀ ha0]
      congr 1
      omega]
    simp only [pow_add]
    ring
  · rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const,
      ← prod_sdiff (subset_univ B) (f := fun c => joinWeight δ (π c) (s.shaded (c, 0))
        (u.1 (c, 0) - u.1 (c, 2))),
      prod_congr rfl fun c (hc : c ∈ univ \ B) => show joinWeight δ (π c) _ _ =
        joinWeight δ 0 (s.shaded (c, 0)) (u.1 (c, 0) - u.1 (c, 2)) by
          simp [π, (mem_sdiff.1 hc).2],
      prod_congr rfl fun c (hc : c ∈ B) => show joinWeight δ (π c) _ _ =
        joinWeight δ 1 (s.shaded (c, 0)) (u.1 (c, 0) - u.1 (c, 2)) by simp [π, hc]]
    ring

end Canon.UnorientedDiagram.Shading

end
