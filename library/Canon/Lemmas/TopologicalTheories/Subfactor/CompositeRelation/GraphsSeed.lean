import Canon.Lemmas.TopologicalTheories.Subfactor.DepthTwo.Levels
import Canon.Lemmas.SmallIndexSubfactors.Duality.Matching
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.SearchFilters

/-!
# The shape of depths two and three above a single invertible vertex

At squared modulus `3 + √5` two vertices of depth `2`, one alone of weight `1`, have the weights
`1`, `1 + √5`, and those of the dual graph `(1 + √5) / 2`, `(3 + √5) / 2`. So duality fixes all
four, and exactly the vertex of weight `1` has no edge to depth `3`.

## Main definitions

* `FarTopology.Subfactor.seedFilter`: this test of a state.

## Main results

* `FarTopology.Subfactor.soundFrom_seedFilter`: soundness of the test.
-/

namespace FarTopology.Subfactor

open _root_.Subfactor.Gap LambdaLattice SmallIndexSubfactors SmallIndexSubfactors.Enumeration

/-- Some of the two vertices below the rows `rows` has no edge in them. -/
def hasBareVertex (rows : List (List ℕ)) : Bool :=
  (List.range 2).any fun j => rows.all fun r => r.getD j 0 == 0

/-- With two vertices at depth `2`, both graphs have fixed points only there, and exactly in the
first one of them has no edge upwards. -/
def seedFits : List LevelUnits → Bool
  | _ :: .even l r :: rest => (l.flatMap unitRows).length != 2 ||
      (l.all Sum.isLeft && r.all Sum.isLeft &&
        match rest with
        | .odd u :: _ => hasBareVertex (u.map Prod.fst) && !hasBareVertex (u.map Prod.snd)
        | _ => true)
  | _ => true

/-- The filters of the test above a single invertible vertex. -/
def seedFilter : StateFilters where
  paired _ _ := true
  orbitLeft _ _ := true
  orbitRight _ _ := true
  whole s := seedFits s

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {c : ℕ → L.PrincipalVertex}

/-- Above a vertex of depth `2` there is the weight `d (w - 1)`. -/
theorem up_of_depth_two (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥) (h5 : 5 < L.modulus ^ 2)
    (h21 : L.modulus ^ 2 ≤ 21 / 4) (hc : L.wgraph.IsChainOf 2 c) {v : L.PrincipalVertex}
    (hv : v.1 = 2) : L.wgraph.up v = L.modulus * (L.wgraph.wt v - 1) := by
  classical
  have h := L.isGraded_wgraph hst
  have h1 : L.wgraph.level 1 = {c 1} := Finset.ext fun w => by
    rw [h.mem_level, Finset.mem_singleton]
    exact ⟨(hc.1 1 one_lt_two).2 w, fun hw => hw ▸ (hc.1 1 one_lt_two).1⟩
  have key := h.up_add_sum_level (x := v) (k := 1) hv
  rw [h1, Finset.sum_singleton, h.adj_comm, adj_level_two_eq_one hst h01 h5 h21 hc hv,
    wt_chain_one h01 hc, Nat.cast_one, one_mul] at key
  linarith

/-- A vertex of depth `2` of an enumeration has no edge upwards exactly when it has weight `1`. -/
theorem hasBareVertex_iff (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥) (h5 : 5 < L.modulus ^ 2)
    (h21 : L.modulus ^ 2 ≤ 21 / 4) (hc : L.wgraph.IsChainOf 2 c)
    {l l' : List L.PrincipalVertex} (hl : IsLevelList L.wgraph 2 l)
    (hl' : IsLevelList L.wgraph 3 l') (h2 : l.length = 2) :
    hasBareVertex (l'.map (levelRow L.wgraph l)) = true ↔
      ∃ v : L.PrincipalVertex, v.1 = 2 ∧ L.wgraph.wt v = 1 := by
  have h := L.isGraded_wgraph hst
  have hup : ∀ v : L.PrincipalVertex, v.1 = 2 → ((∀ w ∈ l', L.wgraph.adj v w = 0) ↔
      L.wgraph.wt v = 1) := fun v hv => by
    have e : (∀ w ∈ l', L.wgraph.adj v w = 0) ↔ L.wgraph.up v = 0 := by
      rw [h.up_eq_zero_iff v]
      refine forall_congr' fun w => imp_congr ?_ Iff.rfl
      rw [hl'.2 w, show L.wgraph.depth v = 2 from hv]
    rw [e, up_of_depth_two hst h01 h5 h21 hc hv, mul_eq_zero, or_iff_right L.modulus_pos.ne',
      sub_eq_zero]
  have hmem : ∀ v, v ∈ l → v.1 = 2 := fun v => (hl.2 v).1
  simp only [hasBareVertex, List.any_eq_true, List.mem_range, List.all_map, List.all_eq_true,
    Function.comp_apply, beq_iff_eq]
  constructor
  · rintro ⟨j, hj, hj'⟩
    refine ⟨l[j], hmem _ (List.getElem_mem _), (hup _ (hmem _ (List.getElem_mem _))).1
      fun w hw => ?_⟩
    have e := hj' w hw
    rwa [levelRow, List.getD_eq_getElem _ _ (by rw [List.length_map]; omega),
      List.getElem_map] at e
  · rintro ⟨v, hv, hv1⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ((hl.2 v).2 hv)
    refine ⟨j, by omega, fun w hw => ?_⟩
    rw [levelRow, List.getD_eq_getElem _ _ (by rw [List.length_map]; omega), List.getElem_map]
    exact (hup _ hv).2 hv1 w hw

/-- An involution of depth `2` that keeps weights, when they separate its vertices, gives units
of fixed points. -/
theorem all_isLeft_of_injOn {V : Type*} {G : WGraph V}
    (τ : {v // G.depth v = 2} → {v // G.depth v = 2}) [DecidableEq {v // G.depth v = 2}]
    (hτ : ∀ v, G.wt (τ v).1 = G.wt v.1)
    (hinj : ∀ u v, G.depth u = 2 → G.depth v = 2 → G.wt u = G.wt v → u = v)
    (key : {v // G.depth v = 2} → List ℕ) (os : List {v // G.depth v = 2}) :
    (os.map (orbitUnit τ key)).all Sum.isLeft = true := by
  rw [List.all_map, List.all_eq_true]
  intro v _
  have hv : τ v = v := Subtype.ext (hinj _ _ (τ v).2 v.2 (hτ v))
  simp [orbitUnit, hv]

/-- The weights of two vertices of depth `2` of which one alone has weight `1`, and those of the
dual, separate them, and no dual one is `1`. -/
theorem weights_of_single (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (hd : L.modulus ^ 2 = 3 + √5) (hsi : HasSingleInvertible L)
    (hcard : (L.wgraph.level 2).card = 2) :
    (∀ u v : L.PrincipalVertex, u.1 = 2 → v.1 = 2 → L.wgraph.wt u = L.wgraph.wt v → u = v) ∧
      (∀ u v : L.dual.PrincipalVertex, u.1 = 2 → v.1 = 2 →
        L.dual.wgraph.wt u = L.dual.wgraph.wt v → u = v) ∧
      ∀ v : L.dual.PrincipalVertex, v.1 = 2 → L.dual.wgraph.wt v ≠ 1 := by
  classical
  have hsq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hlo : 2 < √5 := by nlinarith [Real.sqrt_nonneg 5]
  have h5 : 5 < L.modulus ^ 2 := by linarith
  have h21 : L.modulus ^ 2 ≤ 21 / 4 := by nlinarith
  have h := L.isGraded_wgraph hst
  have hst' := L.dual_isStandard hst
  have h' := L.dual.isGraded_wgraph hst'
  have h01' := alg_zero_one_dual_eq_bot h01
  have h5' : 5 < L.dual.modulus ^ 2 := by rwa [L.dual_modulus]
  have h21' : L.dual.modulus ^ 2 ≤ 21 / 4 := by rwa [L.dual_modulus]
  obtain ⟨c, hc⟩ := isChain_two_wgraph_of_alg_eq_bot hst h01
  obtain ⟨c', hc'⟩ := isChain_two_wgraph_of_alg_eq_bot hst' h01'
  have hcard' := card_dual_level_two_eq hst h01 h5 h21 hc hc'
  rw [hcard] at hcard'
  obtain ⟨R, hR, hRw⟩ := exists_dual_wt_eq_of_single hst h01 h5 h21 hc hsi
  obtain ⟨P, hP, hPw, -⟩ := hsi
  have hQ : ((L.wgraph.level 2).erase P).card = 1 := by
    rw [Finset.card_erase_of_mem (h.mem_level.2 hP), hcard]
  obtain ⟨Q, hQ⟩ := Finset.card_eq_one.1 hQ
  have hS : ((L.dual.wgraph.level 2).erase R).card = 1 := by
    rw [Finset.card_erase_of_mem (h'.mem_level.2 hR), hcard']
  obtain ⟨S, hS⟩ := Finset.card_eq_one.1 hS
  have e := sum_wt_level_two hst h01 h5 h21 hc
  rw [← Finset.add_sum_erase _ _ (h.mem_level.2 hP), hQ, Finset.sum_singleton, hPw, hd] at e
  have e' := sum_wt_level_two hst' h01' h5' h21' hc'
  rw [← Finset.add_sum_erase _ _ (h'.mem_level.2 hR), hS, Finset.sum_singleton, hRw,
    L.dual_modulus, hd] at e'
  have two : ∀ {ι : Type _} [DecidableEq ι] {s : Finset ι} {a b : ι}, s.erase a = {b} →
      ∀ v ∈ s, v = a ∨ v = b := fun {ι} _ {s a b} hab v hv => by
    rw [or_iff_not_imp_left]
    intro hva
    exact Finset.mem_singleton.1 (hab ▸ Finset.mem_erase.2 ⟨hva, hv⟩)
  refine ⟨fun u v hu hv huv => ?_, fun u v hu hv huv => ?_, fun v hv h1 => ?_⟩
  · rcases two hQ u (h.mem_level.2 hu) with rfl | rfl <;>
      rcases two hQ v (h.mem_level.2 hv) with rfl | rfl <;> first | rfl | linarith
  · rcases two hS u (h'.mem_level.2 hu) with rfl | rfl <;>
      rcases two hS v (h'.mem_level.2 hv) with rfl | rfl <;> first | rfl | linarith
  · rcases two hS v (h'.mem_level.2 hv) with rfl | rfl <;> linarith

/-- **Soundness of the test** at the base, at squared modulus `3 + √5`, above a single vertex of
weight `1`. -/
theorem soundFrom_seedFilter (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (hd : L.modulus ^ 2 = 3 + √5) (hsi : HasSingleInvertible L) :
    seedFilter.SoundFrom (depthMatching L hst) 0 where
  paired _ _ _ _ _ _ _ _ _ := rfl
  orbitLeft _ _ _ _ _ _ _ _ _ := rfl
  orbitRight _ _ _ _ _ _ _ _ _ := rfl
  whole lv lv' s hs := by
    classical
    match s, hs with
    | [], _ => rfl
    | [_], _ => rfl
    | _ :: .odd _ :: _, _ => rfl
    | a :: .even l r :: rest, hs =>
      have hdesc := hs.describes 1 (by simp)
      obtain ⟨-, os, os', hnext, hnext', hl, hr⟩ := hdesc
      have hlen : (l.flatMap unitRows).length = (lv 2).length := by
        rw [hnext, hl, flatMap_unitRows_map_orbitUnit, List.length_map, List.length_map]
      simp only [seedFilter, seedFits, Bool.or_eq_true, bne_iff_ne, ne_eq]
      rw [or_iff_not_imp_left, not_not, hlen]
      intro h2
      have hlv2 : IsLevelList L.wgraph 2 (lv 2) := by
        simpa using hs.isLevelList_left 2 (by simp)
      have hcard : (L.wgraph.level 2).card = 2 := by
        rw [show L.wgraph.level 2 = (lv 2).toFinset from Finset.ext fun v => by
          rw [(L.isGraded_wgraph hst).mem_level, List.mem_toFinset, hlv2.2],
          List.toFinset_card_of_nodup hlv2.1, h2]
      obtain ⟨hw, hw', hone⟩ := weights_of_single hst h01 hd hsi hcard
      have hsq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have h5 : 5 < L.modulus ^ 2 := by nlinarith [Real.sqrt_nonneg 5]
      have h21 : L.modulus ^ 2 ≤ 21 / 4 := by nlinarith [Real.sqrt_nonneg 5]
      have hfixl : l.all Sum.isLeft = true := hl ▸ all_isLeft_of_injOn _
        (wt_depthMatching_left hst _) hw _ os
      have hfixr : r.all Sum.isLeft = true := hr ▸ all_isLeft_of_injOn _
        (wt_depthMatching_right hst _) hw' _ os'
      rw [hfixl, hfixr, Bool.true_and, Bool.true_and]
      match rest, hs with
      | [], _ => rfl
      | .even _ _ :: _, _ => rfl
      | .odd u :: _, hs =>
        have hrows := (hs.describes 2 (by simp)).rows_eq
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, LevelUnits.leftRows,
          LevelUnits.rightRows] at hrows
        have hst' := L.dual_isStandard hst
        have h01' := alg_zero_one_dual_eq_bot h01
        have h5' : 5 < L.dual.modulus ^ 2 := by rwa [L.dual_modulus]
        have h21' : L.dual.modulus ^ 2 ≤ 21 / 4 := by rwa [L.dual_modulus]
        obtain ⟨c, hc⟩ := isChain_two_wgraph_of_alg_eq_bot hst h01
        obtain ⟨c', hc'⟩ := isChain_two_wgraph_of_alg_eq_bot hst' h01'
        have hlv3 : IsLevelList L.wgraph 3 (lv 3) := by
          simpa using hs.isLevelList_left 3 (by simp)
        have hlv2' : IsLevelList L.dual.wgraph 2 (lv' 2) := by
          simpa using hs.isLevelList_right 2 (by simp)
        have hlv3' : IsLevelList L.dual.wgraph 3 (lv' 3) := by
          simpa using hs.isLevelList_right 3 (by simp)
        have h2' : (lv' 2).length = 2 := by
          have e := card_dual_level_two_eq hst h01 h5 h21 hc hc'
          rwa [hcard, show L.dual.wgraph.level 2 = (lv' 2).toFinset from Finset.ext fun v => by
            rw [(L.dual.isGraded_wgraph hst').mem_level, List.mem_toFinset, hlv2'.2],
            List.toFinset_card_of_nodup hlv2'.1] at e
        obtain ⟨P, hP, hPw, -⟩ := hsi
        simp only [Bool.and_eq_true, Bool.not_eq_true', hrows.1, hrows.2]
        refine ⟨(hasBareVertex_iff hst h01 h5 h21 hc hlv2 hlv3 h2).2 ⟨P, hP, hPw⟩,
          Bool.eq_false_iff.2 fun hb => ?_⟩
        obtain ⟨v, hv, hv1⟩ :=
          (hasBareVertex_iff hst' h01' h5' h21' hc' hlv2' hlv3' h2').1 hb
        exact hone v hv hv1

end FarTopology.Subfactor
