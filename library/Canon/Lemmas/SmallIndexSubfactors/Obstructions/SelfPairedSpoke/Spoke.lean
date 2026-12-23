import Canon.Lemmas.SmallIndexSubfactors.Obstructions.SelfPairedSpoke.Block
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.SelfPairedSpoke.Levels
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.QuadrupleStable

/-!
# The self-paired spoke at index five

No standard λ-lattice of index five has both principal graphs stable at a quadruple point at depth
`4` with one univalent spoke. The weights are `3, 4, 4` on both sides, the two vertices of depth
`5` carry the parts of the branches off the ideal, so these parts agree up to order, and the block
of the click contradicts this.

## Main results

* `SmallIndexSubfactors.false_of_stable_spoke_four`: there is no such lattice.
* `SmallIndexSubfactors.false_of_stable_short_arm_pair`: nor one branching at another depth.
-/

open LambdaLattice Subfactor.Gap

namespace SmallIndexSubfactors

/-- A chain up to depth `4` followed by three simple branches of weights `3`, `4`, `4`. -/
structure IsSpokeBranch {V : Type*} (G : WGraph V) (c : ℕ → V) (B P Q : V) : Prop where
  /-- The chain. -/
  chain : G.IsChainOf 4 c
  /-- The branches differ. -/
  ne : B ≠ P ∧ B ≠ Q ∧ P ≠ Q
  /-- They are the vertices of depth `4`. -/
  level : ∀ w, G.depth w = 4 ↔ w = B ∨ w = P ∨ w = Q
  /-- Each has one edge to the chain. -/
  down : ∀ w, G.depth w = 4 → G.adj (c 3) w = 1
  /-- Their weights. -/
  weight : G.wt B = 3 ∧ G.wt P = 4 ∧ G.wt Q = 4

namespace IsSpokeBranch

variable {V : Type*} {G : WGraph V} {c : ℕ → V} {B P Q : V}

/-- The two branches of weight `4` may be exchanged. -/
theorem swap (h : IsSpokeBranch G c B P Q) : IsSpokeBranch G c B Q P :=
  ⟨h.chain, ⟨h.ne.2.1, h.ne.1, h.ne.2.2.symm⟩, fun w => (h.level w).trans (or_congr_right or_comm),
    h.down, ⟨h.weight.1, h.weight.2.2, h.weight.2.1⟩⟩

/-- The branches as a family cover the level once each. -/
theorem family (h : IsSpokeBranch G c B P Q) :
    Function.Injective ![B, P, Q] ∧ (∀ w, G.depth w = 4 ↔ ∃ i, ![B, P, Q] i = w) ∧
      ∀ i, G.adj (c 3) (![B, P, Q] i) = 1 := by
  obtain ⟨h1, h2, h3⟩ := h.ne
  refine ⟨fun i j hij => ?_, fun w => ?_, fun i => h.down _ ((h.level _).2 ?_)⟩
  · fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · rw [h.level w]
    simp [Fin.exists_fin_succ, eq_comm]
  · fin_cases i <;> simp

end IsSpokeBranch

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- The trace of a vertex of depth `4` at index five is its weight over `25`. -/
private theorem tr_out_four (hd : L.modulus = √5) {w : L.PrincipalVertex}
    (hw : L.wgraph.depth w = 4) : L.tr w.2.out.1 = (L.wgraph.wt w : ℂ) / 25 := by
  have h : w.1 = 4 := hw
  rw [L.tr_out_eq_traceWeight, h, hd, show (√5 : ℝ) ^ 4 = 25 by
    rw [show (√5 : ℝ) ^ 4 = (√5 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num]
  push_cast
  rfl

/-- The end of the chain at depth `3` has `λ` times trace `3 / 25`. -/
private theorem inv_modulus_sq_mul_tr_chain (hst : L.IsStandard) (hd : L.modulus = √5)
    {c : ℕ → L.PrincipalVertex} (hc : L.wgraph.IsChainOf 4 c) :
    (L.modulus : ℂ)⁻¹ ^ 2 * L.tr (c 3).2.out.1 = 3 / 25 := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [L.tr_out_of_isChainOf (L.isGraded_wgraph hst) hc (by omega : 3 < 4), hd,
    show (√5 : ℂ)⁻¹ ^ 2 = ((1 / 5 : ℝ) : ℂ) by rw [inv_pow]; norm_cast; rw [h5, one_div],
    GapArithmetic.cheb_add_two, GapArithmetic.cheb_two, GapArithmetic.cheb_one,
    show (√5 * (√5 ^ 2 - 1) - √5) / √5 ^ 3 = (3 / 5 : ℝ) by
      rw [pow_succ √5 2, h5]; field_simp; norm_num]
  norm_num

variable {c₁ : ℕ → L.PrincipalVertex} {c₂ : ℕ → L.dual.PrincipalVertex} {B P Q : L.PrincipalVertex}
  {B' P' Q' : L.dual.PrincipalVertex}

/-- The branches of the two graphs as families of projections, with their traces. -/
private theorem families (hd : L.modulus = √5) (s : IsSpokeBranch L.wgraph c₁ B P Q)
    (s' : IsSpokeBranch L.dual.wgraph c₂ B' P' Q') :
    IsBranchFamily (L.alg 0 4) (L.basicIdeal 4) (fun i => (![B, P, Q] i).2.out.1) ∧
      IsBranchFamily (L.alg 1 5) (L.dualIdeal 4)
        (fun j => ((![B', P', Q'] j).2.out.1 : 𝔄)) ∧
      (∀ i, L.tr (![B, P, Q] i).2.out.1 = spokeWeight i / 25) ∧
      ∀ j, L.tr ((![B', P', Q'] j).2.out.1 : 𝔄) = spokeWeight j / 25 := by
  obtain ⟨hi, hl, ha⟩ := s.family
  obtain ⟨hi', hl', ha'⟩ := s'.family
  refine ⟨isBranchFamily_out s.chain hi hl ha, isBranchFamily_coe_out s'.chain hi' hl' ha',
    fun i => ?_, fun j => ?_⟩
  · rw [tr_out_four hd ((hl _).2 ⟨i, rfl⟩)]
    fin_cases i <;> simp [spokeWeight, s.weight]
  · have h : L.tr ((![B', P', Q'] j).2.out.1 : 𝔄) = (L.dual.wgraph.wt (![B', P', Q'] j) : ℂ) / 25 :=
      tr_out_four (L := L.dual) (by rw [L.dual_modulus, hd]) ((hl' _).2 ⟨j, rfl⟩)
    rw [h]
    fin_cases j <;> simp [spokeWeight, s'.weight]

/-- The part of a branch off the ideal of the next level. -/
private theorem offPart {ν r π : 𝔄} {n : ℕ} (hr : IsStarProjection r)
    (h : L.IsWenzlCorner n ν r π) :
    IsStarProjection (r - π) ∧ r * (r - π) = r - π ∧ (r - π) * r = r - π ∧
      L.tr (r - π) = L.tr r - (L.modulus : ℂ)⁻¹ ^ 2 * L.tr ν := by
  refine ⟨h.minimal.2.1.sub_of_mul_eq_left hr h.mul_right, ?_, ?_, by rw [map_sub, h.tr_eq]⟩
  · rw [mul_sub, hr.isIdempotentElem.eq, h.mul_left]
  · rw [sub_mul, hr.isIdempotentElem.eq, h.mul_right]

/-- **The matched parts are contradictory.** -/
private theorem false_of_matched (hst : L.IsStandard) (hd : L.modulus = √5)
    (s : IsSpokeBranch L.wgraph c₁ B P Q) (s' : IsSpokeBranch L.dual.wgraph c₂ B' P' Q')
    (hB : B.2.out.1 - L.wenzl 4 (c₁ 3).2.out.1 B.2.out.1 = 0)
    (hB' : (B'.2.out.1 : 𝔄) - L.wenzl 1 (c₁ 3).2.out.1 (B'.2.out.1 : 𝔄) = 0)
    (hP : (P'.2.out.1 : 𝔄) - L.wenzl 1 (c₁ 3).2.out.1 (P'.2.out.1 : 𝔄) =
      P.2.out.1 - L.wenzl 4 (c₁ 3).2.out.1 P.2.out.1)
    (hQ : (Q'.2.out.1 : 𝔄) - L.wenzl 1 (c₁ 3).2.out.1 (Q'.2.out.1 : 𝔄) =
      Q.2.out.1 - L.wenzl 4 (c₁ 3).2.out.1 Q.2.out.1) : False := by
  obtain ⟨hPf, hQf, hPtr, hQtr⟩ := families hd s s'
  refine false_of_spoke_families hst hd s.chain s'.chain hPf hQf hPtr hQtr fun i j => ?_
  set ν := (c₁ 3).2.out.1
  have hν : L.IsChainTop 3 ν := L.isChainTop_of_isChainOf s.chain (by omega)
  have hF := IsChainTop.isDualChainTop L
    (L.dual.isChainTop_of_isChainOf s'.chain (by omega : 3 < 4))
  have hpair := IsBranchFamily.isBranchPair hν hF hPf hQf
  have hτν : (L.modulus : ℂ)⁻¹ ^ 2 * L.tr ν = 3 / 25 :=
    inv_modulus_sq_mul_tr_chain hst hd s.chain
  have hx : ∀ i, let r := (![B, P, Q] i).2.out.1
      IsStarProjection (r - L.wenzl 4 ν r) ∧ r * (r - L.wenzl 4 ν r) = r - L.wenzl 4 ν r ∧
        (r - L.wenzl 4 ν r) * r = r - L.wenzl 4 ν r ∧
        L.tr (r - L.wenzl 4 ν r) = spokeWeight i / 25 - 3 / 25 := fun i => by
    have h := offPart (hPf.minimal i).2.1 ((hpair i 0).wenzlCorner (by norm_num))
    rwa [hPtr, hτν] at h
  have hmatch : ∀ j, ((![B', P', Q'] j).2.out.1 : 𝔄) -
      L.wenzl 1 ν ((![B', P', Q'] j).2.out.1 : 𝔄) =
      (![B, P, Q] j).2.out.1 - L.wenzl 4 ν (![B, P, Q] j).2.out.1 := fun j => by
    fin_cases j
    · exact hB'.trans hB.symm
    · exact hP
    · exact hQ
  rw [hmatch]
  by_cases hij : i = j
  · subst hij
    rw [(hx i).1.isIdempotentElem.eq, (hx i).2.2.2]
    fin_cases i <;> simp [spokeWeight] <;> norm_num
  · rw [if_neg fun h => hij h.1, ← (hx i).2.2.1, ← (hx j).2.1]
    have h0 : (![B, P, Q] i).2.out.1 * (![B, P, Q] j).2.out.1 = 0 := hPf.orth i j hij
    simp only [mul_assoc]
    rw [← mul_assoc (![B, P, Q] i).2.out.1, h0, zero_mul, mul_zero, map_zero]

/-- **No self-paired spoke.** Let a standard λ-lattice have modulus `√5`, let both principal
graphs be chains up to depth `4` with three vertices of depth `4`, each joined to the chain by one
edge and one of them univalent, and let both be stable at depth `4`. This is contradictory. -/
theorem false_of_stable_spoke_four (L : LambdaLattice 𝔄) (hst : L.IsStandard)
    (hd : L.modulus = √5) {c₁ : ℕ → L.PrincipalVertex} {c₂ : ℕ → L.dual.PrincipalVertex}
    (hc₁ : L.wgraph.IsChainOf 4 c₁) (hc₂ : L.dual.wgraph.IsChainOf 4 c₂)
    {B P Q : L.PrincipalVertex} {B' P' Q' : L.dual.PrincipalVertex}
    (hBP : B ≠ P) (hBQ : B ≠ Q) (hPQ : P ≠ Q)
    (hlev : ∀ w, L.wgraph.depth w = 4 ↔ w = B ∨ w = P ∨ w = Q)
    (hdown : ∀ w, L.wgraph.depth w = 4 → L.wgraph.adj (c₁ 3) w = 1)
    (hB : ∀ y, L.wgraph.depth y = 5 → L.wgraph.adj B y = 0)
    (hBP' : B' ≠ P') (hBQ' : B' ≠ Q') (hPQ' : P' ≠ Q')
    (hlev' : ∀ w, L.dual.wgraph.depth w = 4 ↔ w = B' ∨ w = P' ∨ w = Q')
    (hdown' : ∀ w, L.dual.wgraph.depth w = 4 → L.dual.wgraph.adj (c₂ 3) w = 1)
    (hB' : ∀ y, L.dual.wgraph.depth y = 5 → L.dual.wgraph.adj B' y = 0)
    (h : IsStableDepth L.wgraph 4) (h' : IsStableDepth L.dual.wgraph 4) : False := by
  have hBd := (hlev B).2 (Or.inl rfl)
  have hBd' := (hlev' B').2 (Or.inl rfl)
  obtain ⟨g, hall, hall', N, hN, hN'⟩ := stable_pair_ends hst hd (by norm_num) hc₁ hBP hBd
    ((hlev P).2 (Or.inr (Or.inl rfl))) h h'
  have g' := L.dual.isGraded_wgraph (L.dual_isStandard hst)
  rw [L.dual_modulus, hd] at g'
  obtain ⟨wP, wQ⟩ : L.wgraph.wt P = 4 ∧ L.wgraph.wt Q = 4 := by
    rcases weights_of_stable_arms g (by norm_num) hall hN hc₁ hBP hBQ hPQ hlev hdown hB with
      ⟨-, hw⟩ | ⟨h6, -⟩
    · exact hw
    · norm_num at h6
  obtain ⟨wP', wQ'⟩ : L.dual.wgraph.wt P' = 4 ∧ L.dual.wgraph.wt Q' = 4 := by
    rcases weights_of_stable_arms g' (by norm_num) hall' hN' hc₂ hBP' hBQ' hPQ' hlev' hdown' hB'
      with ⟨-, hw⟩ | ⟨h6, -⟩
    · exact hw
    · norm_num at h6
  have s : IsSpokeBranch L.wgraph c₁ B P Q := ⟨hc₁, ⟨hBP, hBQ, hPQ⟩, hlev, hdown,
    (wt_of_leaf_at_four g hc₁ hBd (hdown B hBd) hB).2, wP, wQ⟩
  have s' : IsSpokeBranch L.dual.wgraph c₂ B' P' Q' := ⟨hc₂, ⟨hBP', hBQ', hPQ'⟩, hlev', hdown',
    (wt_of_leaf_at_four g' hc₂ hBd' (hdown' B' hBd') hB').2, wP', wQ'⟩
  obtain ⟨X, Y, -, hlev5, hPX, hQY, hPY, hQX, wX, wY⟩ :=
    exists_levels_of_spoke g hc₁ hPQ hlev hdown hB h wP wQ
  obtain ⟨hPf, hQf, hPtr, hQtr⟩ := families hd s s'
  set ν := (c₁ 3).2.out.1
  have hν : L.IsChainTop 3 ν := L.isChainTop_of_isChainOf hc₁ (by omega)
  have hpair := IsBranchFamily.isBranchPair hν (IsChainTop.isDualChainTop L
    (L.dual.isChainTop_of_isChainOf hc₂ (by omega : 3 < 4))) hPf hQf
  have hτν : (L.modulus : ℂ)⁻¹ ^ 2 * L.tr ν = 3 / 25 :=
    inv_modulus_sq_mul_tr_chain hst hd hc₁
  set x : Fin 3 → 𝔄 := fun i =>
    (![B, P, Q] i).2.out.1 - L.wenzl 4 ν (![B, P, Q] i).2.out.1 with hxdef
  set y : Fin 3 → 𝔄 := fun j => ((![B', P', Q'] j).2.out.1 : 𝔄) -
    L.wenzl 1 ν ((![B', P', Q'] j).2.out.1 : 𝔄) with hydef
  have hx := fun i => offPart (hPf.minimal i).2.1 ((hpair i 0).wenzlCorner (by norm_num))
  have hy := fun j => offPart (hQf.minimal j).2.1 ((hpair 0 j).wenzlCorner_left (by norm_num))
  simp only [hPtr, hQtr, hτν] at hx hy
  have hx0 : x 0 = 0 := L.eq_zero_of_tr_star_mul_self <| by
    rw [(hx 0).1.isSelfAdjoint.star_eq, (hx 0).1.isIdempotentElem.eq, (hx 0).2.2.2]
    simp [spokeWeight]
  have hy0 : y 0 = 0 := L.eq_zero_of_tr_star_mul_self <| by
    rw [(hy 0).1.isSelfAdjoint.star_eq, (hy 0).1.isIdempotentElem.eq, (hy 0).2.2.2]
    simp [spokeWeight]
  have hxm : ∀ i, x i ∈ L.alg 0 5 := fun i =>
    sub_mem (L.mem_alg_zero_of_le (by omega) (hPf.minimal i).1)
      ((hpair i 0).wenzlCorner (by norm_num)).minimal.1
  have hym : ∀ j, y j ∈ L.alg 0 5 := fun j =>
    sub_mem (L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl (hQf.minimal j).1)
      ((hpair 0 j).wenzlCorner_left (by norm_num)).minimal.1
  have hX5 : ∀ Z : L.PrincipalVertex, L.wgraph.depth Z = 5 → L.wgraph.wt Z = √5 →
      L.tr Z.2.out.1 = ((1 / 25 : ℝ) : ℂ) := fun Z hZ hw => by
    have hZ' : Z.1 = 5 := hZ
    rw [L.tr_out_eq_traceWeight, show L.traceWeight Z = √5 from hw, hZ', hd,
      show (√5 : ℝ) ^ 5 = 25 * √5 by
        rw [show (√5 : ℝ) ^ 5 = (√5 ^ 2) ^ 2 * √5 by ring, Real.sq_sqrt (by norm_num)]; norm_num]
    congr 1
    field_simp
  have htx : ∀ i, i ≠ 0 → L.tr (x i) = ((1 / 25 : ℝ) : ℂ) := fun i hi => by
    rw [(hx i).2.2.2]
    fin_cases i <;> simp [spokeWeight] at hi ⊢ <;> norm_num
  have hty : ∀ j, j ≠ 0 → L.tr (y j) = ((1 / 25 : ℝ) : ℂ) := fun j hj => by
    rw [(hy j).2.2.2]
    fin_cases j <;> simp [spokeWeight] at hj ⊢ <;> norm_num
  have hone := hPf.one_sub_sum_mem
  have hk4 : ∀ u, (![B, P, Q] u).1 = 4 := fun u => (s.family.2.1 _).2 ⟨u, rfl⟩
  have hxne : ∀ i, i ≠ 0 → x i ≠ 0 := fun i hi h0 => by
    have := htx i hi
    rw [h0, map_zero] at this
    norm_num at this
  have hyne : ∀ j, j ≠ 0 → y j ≠ 0 := fun j hj h0 => by
    have := hty j hj
    rw [h0, map_zero] at this
    norm_num at this
  have habs1 := exists_mul_sub_wenzl_eq_smul (i := 1) (X := X) hk4 hone hPX
    (fun u hu => by
      fin_cases u
      · exact hB X ((hlev5 X).2 (Or.inl rfl))
      · exact absurd rfl hu
      · exact hQX)
    (fun W hW hadj => by
      rcases (hlev5 W).1 hW with rfl | rfl
      · rfl
      · exact absurd hPY hadj)
    (hxm 1) (hx 1).1 (hx 1).2.1 ((hpair 1 0).r_sub_mul (by norm_num)) (hxne 1 (by decide))
    ((htx 1 (by decide)).trans (hX5 X ((hlev5 X).2 (Or.inl rfl)) wX).symm)
  have habs2 := exists_mul_sub_wenzl_eq_smul (i := 2) (X := Y) hk4 hone hQY
    (fun u hu => by
      fin_cases u
      · exact hB Y ((hlev5 Y).2 (Or.inr rfl))
      · exact hPY
      · exact absurd rfl hu)
    (fun W hW hadj => by
      rcases (hlev5 W).1 hW with rfl | rfl
      · exact absurd hQX hadj
      · rfl)
    (hxm 2) (hx 2).1 (hx 2).2.1 ((hpair 2 0).r_sub_mul (by norm_num)) (hxne 2 (by decide))
    ((htx 2 (by decide)).trans (hX5 Y ((hlev5 Y).2 (Or.inr rfl)) wY).symm)
  have hyy : y 1 * y 2 = 0 := by
    simp only [hydef]
    rw [← (hy 1).2.2.1, ← (hy 2).2.1]
    simp only [mul_assoc]
    rw [← mul_assoc ((![B', P', Q'] 1).2.out.1 : 𝔄), hQf.orth 1 2 (by decide), zero_mul, mul_zero]
  have hrest : 1 - (x 1 + x 2) ∈ L.basicIdeal 5 := by
    have hπ := fun i => ((hpair i 0).wenzlCorner (by norm_num)).mem_ideal
    have e : 1 - (x 1 + x 2) = (1 - ∑ i, (![B, P, Q] i).2.out.1) +
        ∑ i, L.wenzl 4 ν (![B, P, Q] i).2.out.1 + x 0 := by
      simp [hxdef, Fin.sum_univ_three]
      abel
    rw [e, hx0, add_zero]
    exact add_mem (L.basicIdeal_le_succ 4 hone) (sum_mem fun i _ => hπ i)
  rcases exists_perm_of_absorbing_pair (B := L.alg 0 5) (x := ![x 1, x 2])
    (y := ![y 1, y 2])
    (Fin.forall_fin_two.2 ⟨habs1, habs2⟩) (Fin.forall_fin_two.2 ⟨(hy 1).1, (hy 2).1⟩)
    (Fin.forall_fin_two.2 ⟨hym 1, hym 2⟩) hyy
    (Fin.forall_fin_two.2 ⟨(hpair 0 1).s_sub_mul (by norm_num) _ hrest,
      (hpair 0 2).s_sub_mul (by norm_num) _ hrest⟩)
    (Fin.forall_fin_two.2 ⟨hyne 1 (by decide), hyne 2 (by decide)⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact false_of_matched hst hd s s' hx0 hy0 h1 h2
  · exact false_of_matched hst hd s s'.swap hx0 hy0 h2 h1

/-- **Stable quadruple points with one short arm on both sides, all depths.** At index five no
standard λ-lattice has both principal graphs chains up to a depth `n ≥ 2`, with three vertices
there, each joined to the chain by one edge, one univalent, and both stable at `n`. -/
theorem false_of_stable_short_arm_pair (L : LambdaLattice 𝔄) (hst : L.IsStandard)
    (hd : L.modulus = √5) {n : ℕ} (hn : 2 ≤ n) {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf n c)
    (hc' : L.dual.wgraph.IsChainOf n c') {B P Q : L.PrincipalVertex}
    {B' P' Q' : L.dual.PrincipalVertex} (hBP : B ≠ P) (hBQ : B ≠ Q) (hPQ : P ≠ Q)
    (hlev : ∀ w, L.wgraph.depth w = n ↔ w = B ∨ w = P ∨ w = Q)
    (hdown : ∀ w, L.wgraph.depth w = n → L.wgraph.adj (c (n - 1)) w = 1)
    (hB : ∀ y, L.wgraph.depth y = n + 1 → L.wgraph.adj B y = 0)
    (hBP' : B' ≠ P') (hBQ' : B' ≠ Q') (hPQ' : P' ≠ Q')
    (hlev' : ∀ w, L.dual.wgraph.depth w = n ↔ w = B' ∨ w = P' ∨ w = Q')
    (hdown' : ∀ w, L.dual.wgraph.depth w = n → L.dual.wgraph.adj (c' (n - 1)) w = 1)
    (hB' : ∀ y, L.dual.wgraph.depth y = n + 1 → L.dual.wgraph.adj B' y = 0)
    (h : IsStableDepth L.wgraph n) (h' : IsStableDepth L.dual.wgraph n) : False := by
  by_cases h4 : n = 4
  · subst h4
    exact false_of_stable_spoke_four L hst hd hc hc' hBP hBQ hPQ hlev hdown hB hBP' hBQ' hPQ'
      hlev' hdown' hB' h h'
  · exact false_of_stable_quadruple_pair L hst hd hn h4 hc hc' hBP hBQ hPQ hlev hdown hB hBP'
      hBQ' hPQ' hlev' hdown' hB' h h'

end SmallIndexSubfactors
