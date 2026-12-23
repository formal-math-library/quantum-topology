/-
The first stage: one chain of nodes in every block.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Word.Stage
import Mathlib.Algebra.BigOperators.Fin

/-!
# The first stage of the tower of a weight

In the block of a vertex `i` the first stage has one chain of `ν i` nodes.  Its choices are the
families of distinct coordinates at the levels, and the weight of a family is the product over
the levels of the differences to all other coordinates of the block, divided by the differences
between the levels.

## Main definitions and results

* `QuantumGroup.PositivityRoute.Stage.base`, `QuantumGroup.PositivityRoute.Stage.isGood_base`
* `QuantumGroup.PositivityRoute.Stage.total_base`
-/

open Finset HodgeRiemann

namespace QuantumGroup.PositivityRoute

variable {I : Type} [Fintype I] (ν : I → ℕ)

/-- The numbering of the nodes of the first chains: in each vertex from the highest level down. -/
noncomputable def nodeIndex :
    Var ν ≃ Fin (∑ k : Fin (Fintype.card I), ν ((Fintype.equivFin I).symm k)) :=
  ((Equiv.sigmaCongrLeft' (Fintype.equivFin I)).trans
    (Equiv.sigmaCongrRight fun _ => Fin.revPerm)).trans finSigmaFinEquiv

theorem nodeIndex_lt (i : I) {r s : Fin (ν i)} (h : r < s) :
    nodeIndex ν ⟨i, s⟩ < nodeIndex ν ⟨i, r⟩ := by
  obtain ⟨k, rfl⟩ := (Fintype.equivFin I).symm.surjective i
  have key : ∀ t : Fin (ν ((Fintype.equivFin I).symm k)),
      nodeIndex ν ⟨(Fintype.equivFin I).symm k, t⟩ = finSigmaFinEquiv ⟨k, t.rev⟩ := fun t => by
    have : (Equiv.sigmaCongrLeft' (β := fun i => Fin (ν i)) (Fintype.equivFin I))
        ⟨(Fintype.equivFin I).symm k, t⟩ = ⟨k, t⟩ :=
      (Equiv.sigmaCongrLeft' (β := fun i => Fin (ν i)) (Fintype.equivFin I)).apply_symm_apply ⟨k, t⟩
    simp only [nodeIndex, Equiv.trans_apply, this]
    rfl
  rw [key, key, Fin.lt_def, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  have := Fin.lt_def.1 (Fin.rev_lt_rev.2 h)
  simp only at this ⊢
  omega

variable [DecidableEq I] (N : ℕ)

namespace Stage

/-- The chain of a block: the node of a level, none at the top. -/
noncomputable def baseChain (i : I) (r : Fin (ν i + 1)) :
    Option (Fin (∑ k : Fin (Fintype.card I), ν ((Fintype.equivFin I).symm k))) :=
  if h : (r : ℕ) < ν i then some (nodeIndex ν ⟨i, ⟨r, h⟩⟩) else none

/-- The first stage: one chain of nodes in every block. -/
@[reducible] noncomputable def base : Stage ν N where
  numNodes := ∑ k : Fin (Fintype.card I), ν ((Fintype.equivFin I).symm k)
  nodeBlock n := ((nodeIndex ν).symm n).1
  up n := baseChain ν ((nodeIndex ν).symm n).1 ((nodeIndex ν).symm n).2.succ
  low _ := none
  codim n := ν ((nodeIndex ν).symm n).1 - ((nodeIndex ν).symm n).2
  up_lt n s h := by
    obtain ⟨v, rfl⟩ := (nodeIndex ν).surjective n
    simp only [baseChain, Equiv.symm_apply_apply] at h
    split_ifs at h with h'
    obtain rfl := Option.some_inj.1 h
    refine (nodeIndex_lt ν ((nodeIndex ν).symm (nodeIndex ν v)).1
      (r := ((nodeIndex ν).symm (nodeIndex ν v)).2) (Fin.lt_def.2 (by simp))).trans_eq ?_
    simp
  low_lt n s h := by simp at h
  first := baseChain ν
  chain := baseChain ν
  start pick v := (pick (nodeIndex ν v)).2
  pos pick v := (pick (nodeIndex ν v)).2

/-- The choice with given coordinates at the levels. -/
noncomputable def basePick (β : Var ν → Fin N) : Fin (base ν N).numNodes → I × Fin N :=
  fun n => (((nodeIndex ν).symm n).1, β ((nodeIndex ν).symm n))

variable {ν N}

theorem nodeBlock_base (v : Var ν) : (base ν N).config.nodeBlock (nodeIndex ν v) = v.1 :=
  congrArg Sigma.fst ((nodeIndex ν).symm_apply_apply v)

theorem up_base (v : Var ν) :
    (base ν N).config.up (nodeIndex ν v) = baseChain ν v.1 v.2.succ :=
  congrArg (fun w : Var ν => baseChain ν w.1 w.2.succ) ((nodeIndex ν).symm_apply_apply v)

theorem codim_base (v : Var ν) : (base ν N).config.codim (nodeIndex ν v) = ν v.1 - v.2 :=
  congrArg (fun w : Var ν => ν w.1 - w.2) ((nodeIndex ν).symm_apply_apply v)

omit [DecidableEq I] in
theorem baseChain_castSucc (i : I) (r : Fin (ν i)) :
    baseChain ν i r.castSucc = some (nodeIndex ν ⟨i, r⟩) := by
  simp [baseChain]

omit [DecidableEq I] in
theorem baseChain_last (i : I) : baseChain ν i (Fin.last _) = none := by
  simp [baseChain]

theorem kernel_base_subset (pick : Fin (base ν N).numNodes → I × Fin N) :
    ∀ n, (base ν N).config.kernel pick n ⊆
      (base ν N).config.blockSet ((base ν N).config.nodeBlock n) := by
  intro n
  induction n using WellFoundedLT.induction with
  | _ n ih =>
    rw [Configuration.kernel_eq]
    refine (erase_subset _ _).trans ?_
    rcases h : (base ν N).config.up n with _ | s
    · exact subset_rfl
    · refine (ih s ((base ν N).up_lt n s h)).trans_eq (congrArg _ ?_)
      obtain ⟨v, rfl⟩ := (nodeIndex ν).surjective n
      simp only [baseChain, Equiv.symm_apply_apply] at h
      split_ifs at h with h'
      obtain rfl := Option.some_inj.1 h
      simp

theorem fst_of_isPick {pick : Fin (base ν N).numNodes → I × Fin N}
    (hp : (base ν N).config.IsPick pick) (v : Var ν) : (pick (nodeIndex ν v)).1 = v.1 := by
  have h := (mem_sdiff.1 (hp (nodeIndex ν v))).1
  have hsub : (base ν N).config.upSet pick ((base ν N).config.nodeBlock (nodeIndex ν v))
      ((base ν N).config.up (nodeIndex ν v)) ⊆
        (base ν N).config.blockSet ((base ν N).config.nodeBlock (nodeIndex ν v)) := by
    rcases hu : (base ν N).config.up (nodeIndex ν v) with _ | s
    · exact subset_rfl
    · refine (kernel_base_subset pick s).trans_eq (congrArg _ ?_)
      simp only [baseChain, Equiv.symm_apply_apply] at hu
      split_ifs at hu with h'
      obtain rfl := Option.some_inj.1 hu
      simp
  have := (Configuration.mem_blockSet _).1 (hsub h)
  simpa using this

/-- The kernel sets of the first chains. -/
theorem upSet_baseChain (pick : Fin (base ν N).numNodes → I × Fin N)
    (hfst : ∀ v : Var ν, (pick (nodeIndex ν v)).1 = v.1) (i : I) (r : Fin (ν i + 1)) :
    (base ν N).config.upSet pick i (baseChain ν i r) =
      levelSet (fun v => (pick (nodeIndex ν v)).2) i r := by
  induction r using Fin.reverseInduction with
  | last =>
    rw [baseChain_last, Fin.val_last, levelSet_top (S := base ν N)]
    rfl
  | cast r ih =>
    rw [baseChain_castSucc]
    show (base ν N).config.kernel pick (nodeIndex ν ⟨i, r⟩) = _
    rw [Configuration.kernel_eq, nodeBlock_base, up_base, ih]
    ext ⟨j, x⟩
    simp only [mem_erase, mem_levelSet, Fin.val_succ, Fin.val_castSucc]
    have hr := hfst ⟨i, r⟩
    constructor
    · rintro ⟨hx, rfl, h⟩
      refine ⟨rfl, fun s hs => ?_⟩
      rcases Nat.lt_or_eq_of_le hs with hlt | he
      · exact h s hlt
      · obtain rfl : r = s := Fin.ext he
        exact fun e => hx (Prod.ext hr.symm e.symm)
    · rintro ⟨rfl, h⟩
      exact ⟨fun e => h r le_rfl (by rw [← e]), rfl, fun s hs => h s (by omega)⟩

/-- The choices of the first stage are the distinct coordinates at the levels. -/
theorem isPick_base_iff (pick : Fin (base ν N).numNodes → I × Fin N) :
    (base ν N).config.IsPick pick ↔ (∀ v : Var ν, (pick (nodeIndex ν v)).1 = v.1) ∧
      ∀ i, Function.Injective fun r => (pick (nodeIndex ν ⟨i, r⟩)).2 := by
  have hstep : ∀ v : Var ν, (∀ w : Var ν, (pick (nodeIndex ν w)).1 = w.1) →
      (pick (nodeIndex ν v) ∈ (base ν N).config.upSet pick
          ((base ν N).config.nodeBlock (nodeIndex ν v)) ((base ν N).config.up (nodeIndex ν v)) \
          (base ν N).config.lowSet pick ((base ν N).config.low (nodeIndex ν v)) ↔
        ∀ s : Fin (ν v.1), v.2 < s →
          (pick (nodeIndex ν ⟨v.1, s⟩)).2 ≠ (pick (nodeIndex ν v)).2) := by
    intro v hfst
    rw [nodeBlock_base, up_base, upSet_baseChain pick hfst]
    simp only [Configuration.lowSet, sdiff_empty, mem_levelSet, hfst v, true_and, Fin.val_succ,
      Fin.lt_def, Nat.add_one_le_iff]
  constructor
  · intro hp
    have hfst := fst_of_isPick hp
    refine ⟨hfst, fun i r s hrs => ?_⟩
    rcases lt_trichotomy r s with h | h | h
    · exact absurd hrs.symm ((hstep ⟨i, r⟩ hfst).1 (hp _) s h)
    · exact h
    · exact absurd hrs ((hstep ⟨i, s⟩ hfst).1 (hp _) r h)
  · rintro ⟨hfst, hinj⟩ n
    obtain ⟨v, rfl⟩ := (nodeIndex ν).surjective n
    exact (hstep v hfst).2 fun s hs h => hs.ne' (hinj v.1 h)

theorem card_levelSet {z : Var ν → Fin N} {i : I}
    (hz : Function.Injective fun r => z ⟨i, r⟩) (r : ℕ) :
    #(levelSet z i r) + (ν i - r) = N := by
  have hsub : levelSet z i r = ((univ : Finset (Fin N)) \
      (univ.filter fun s : Fin (ν i) => r ≤ s).image fun s => z ⟨i, s⟩).image fun x => (i, x) := by
    ext ⟨j, x⟩
    simp [mem_levelSet]
    aesop
  have hcard : #(univ.filter fun s : Fin (ν i) => r ≤ (s : ℕ)) = ν i - r := by
    rcases Nat.lt_or_ge r (ν i) with h | h
    · rw [show (univ.filter fun s : Fin (ν i) => r ≤ (s : ℕ)) = Ici ⟨r, h⟩ by
        ext s; simp [Fin.le_def], Fin.card_Ici]
    · rw [Nat.sub_eq_zero_of_le h, card_eq_zero]
      ext s
      simp
      omega
  rw [hsub, card_image_of_injective _ fun x y h => (Prod.ext_iff.1 h).2,
    card_sdiff_of_subset (subset_univ _), card_image_of_injective _ hz, hcard, card_univ,
    Fintype.card_fin]
  have : ν i - r ≤ N := by
    rw [← hcard, ← card_image_of_injective _ hz]
    exact (card_le_univ _).trans_eq (Fintype.card_fin N)
  omega

theorem card_blockSet_base (i : I) : #((base ν N).config.blockSet i) = N := by
  have : (base ν N).config.blockSet i = (univ : Finset (Fin N)).image fun x => (i, x) := by
    ext ⟨j, x⟩
    simp [Configuration.mem_blockSet, eq_comm]
  rw [this, card_image_of_injective _ fun x y h => (Prod.ext_iff.1 h).2,
    card_univ, Fintype.card_fin]

theorem isValid_base : (base ν N).config.IsValid where
  span_nonempty g := g.elim0
  span_disjoint g := g.elim0
  span_block g := g.elim0
  pinRest_eq_none g := g.elim0
  codim_low r s h := by simp at h
  low_block r s h := by simp at h
  up_block n s h := by
    obtain ⟨v, rfl⟩ := (nodeIndex ν).surjective n
    simp only [baseChain, Equiv.symm_apply_apply] at h
    split_ifs at h with h'
    obtain rfl := Option.some_inj.1 h
    simp
  codim_up n := by
    obtain ⟨v, rfl⟩ := (nodeIndex ν).surjective n
    have := v.2.2
    rw [codim_base, up_base, baseChain]
    split_ifs with h'
    · simp only [Option.map_some, Option.getD_some]
      refine Eq.trans ?_ (congrArg (· + 1) (codim_base (N := N) ⟨v.1, ⟨v.2.succ, h'⟩⟩).symm)
      simp only [Fin.val_succ] at h' ⊢
      omega
    · simp only [Option.map_none, Option.getD_none, Fin.val_succ] at h' ⊢
      omega
  low_eq_none _ _ _ _ := rfl
  eq_of_low_eq_none n n' _ _ hb hu := by
    obtain ⟨⟨i, r⟩, rfl⟩ := (nodeIndex ν).surjective n
    obtain ⟨⟨j, s⟩, rfl⟩ := (nodeIndex ν).surjective n'
    rw [nodeBlock_base, nodeBlock_base] at hb
    rw [up_base, up_base] at hu
    obtain rfl : i = j := hb
    have hr := r.2
    have hs := s.2
    simp only [baseChain] at hu
    split_ifs at hu with h1 h2 <;> simp at *
    · rw [show r = s from Fin.ext (by omega)]
    · rw [show r = s from Fin.ext (by omega)]
  low_subset_up pick r _ := by simp [Configuration.lowSet]
  card_kernel pick n hp := by
    obtain ⟨⟨i, r⟩, rfl⟩ := (nodeIndex ν).surjective n
    obtain ⟨hfst, hinj⟩ := (isPick_base_iff pick).1 hp
    have h := upSet_baseChain pick hfst i r.castSucc
    rw [baseChain_castSucc] at h
    change (base ν N).config.kernel pick _ = _ at h
    rw [h, codim_base, nodeBlock_base, card_blockSet_base]
    exact card_levelSet (z := fun v => (pick (nodeIndex ν v)).2) (hinj i) r

theorem isGood_base : (base ν N).IsGood where
  valid := isValid_base
  first_last := baseChain_last
  chain_last := baseChain_last
  first_block i r s h := by
    simp only [baseChain] at h
    split_ifs at h
    obtain rfl := Option.some_inj.1 h
    simp
  chain_block i r s h := by
    simp only [baseChain] at h
    split_ifs at h
    obtain rfl := Option.some_inj.1 h
    simp
  chain_codim i r := by
    have := r.2
    simp only [baseChain]
    split_ifs with h
    · simp only [Option.map_some, Option.getD_some]
      exact codim_base (N := N) ⟨i, ⟨r, h⟩⟩
    · simp only [Option.map_none, Option.getD_none]
      omega
  chain_ne_none i r := by simp [baseChain_castSucc]
  upSet_first pick hp i r := upSet_baseChain pick ((isPick_base_iff pick).1 hp).1 i r
  upSet_chain pick hp i r := upSet_baseChain pick ((isPick_base_iff pick).1 hp).1 i r
  start_injective pick hp := ((isPick_base_iff pick).1 hp).2
  pos_injective pick hp := ((isPick_base_iff pick).1 hp).2

variable {K : Type*}

/-- The product of the differences to the other coordinates of the block, at every level. -/
def blockWeight [CommRing K] (u : I × Fin N → K) (β : Var ν → Fin N) : K :=
  ∏ v, ∏ x ∈ univ.erase (β v), (u (v.1, β v) - u (v.1, x))

/-- The product of the differences between the levels of each vertex. -/
def levelDelta [CommRing K] (u : I × Fin N → K) (β : Var ν → Fin N) : K :=
  ∏ v : Var ν, ∏ s ∈ Ioi v.2, (u (v.1, β v) - u (v.1, β ⟨v.1, s⟩))

omit [DecidableEq I] in
theorem levelDelta_ne_zero [CommRing K] [IsDomain K] {u : I × Fin N → K}
    (hu : Function.Injective u) {β : Var ν → Fin N}
    (hβ : ∀ i, Function.Injective fun r => β ⟨i, r⟩) : levelDelta u β ≠ 0 :=
  prod_ne_zero_iff.2 fun v _ => prod_ne_zero_iff.2 fun _ hs => sub_ne_zero.2 fun h =>
    (mem_Ioi.1 hs).ne (hβ v.1 (Prod.ext_iff.1 (hu h)).2)

theorem weight_basePick [CommRing K] (u : I × Fin N → K) {β : Var ν → Fin N}
    (hβ : ∀ i, Function.Injective fun r => β ⟨i, r⟩) :
    (∏ n, (base ν N).weight u (basePick ν N β) n) * levelDelta u β = blockWeight u β := by
  rw [← (nodeIndex ν).prod_comp fun n => (base ν N).weight u (basePick ν N β) n, levelDelta,
    ← prod_mul_distrib]
  refine prod_congr rfl fun ⟨i, r⟩ _ => ?_
  have hp : (base ν N).config.IsPick (basePick ν N β) := (isPick_base_iff _).2
    ⟨fun v => by simp [basePick], fun j => by simpa [basePick] using hβ j⟩
  have hker := upSet_baseChain (basePick ν N β) ((isPick_base_iff _).1 hp).1 i r.castSucc
  rw [baseChain_castSucc] at hker
  change (base ν N).config.kernel _ _ = _ at hker
  simp only [Stage.weight, Configuration.lowSet, sdiff_empty]
  rw [hker]
  have hz : (fun v : Var ν => (basePick ν N β (nodeIndex ν v)).2) = β := by
    funext v; simp [basePick]
  rw [hz, show basePick ν N β (nodeIndex ν ⟨i, r⟩) = (i, β ⟨i, r⟩) by simp [basePick]]
  have hset : levelSet β i r.castSucc =
      ((univ.erase (β ⟨i, r⟩)) \ (Ioi r).image fun s => β ⟨i, s⟩).image fun x => (i, x) := by
    ext ⟨j, x⟩
    simp only [mem_levelSet, Fin.val_castSucc, mem_image, mem_sdiff, mem_erase, mem_univ, and_true,
      Prod.mk.injEq, mem_Ioi, exists_eq_right_right]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨⟨(h r le_rfl).symm, fun ⟨s, hs, e⟩ => h s (Fin.lt_def.1 hs).le e⟩, rfl⟩
    · rintro ⟨⟨hx, hx'⟩, rfl⟩
      refine ⟨rfl, fun s hs e => ?_⟩
      rcases Nat.lt_or_eq_of_le hs with h | h
      · exact hx' ⟨s, Fin.lt_def.2 h, e⟩
      · exact hx (by rw [← e, show r = s from Fin.ext h])
  have hsub : ((Ioi r).image fun s => β ⟨i, s⟩) ⊆ univ.erase (β ⟨i, r⟩) := fun x hx => by
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
    exact mem_erase.2 ⟨fun h => (mem_Ioi.1 hs).ne' (hβ i h), mem_univ _⟩
  rw [hset, prod_image fun x _ y _ h => (Prod.ext_iff.1 h).2, ← prod_sdiff hsub,
    prod_image fun x _ y _ h => hβ i h]

open Classical in
/-- The weighted sum over the choices of the first stage. -/
theorem total_base [Field K] (u : I × Fin N → K) (hu : Function.Injective u)
    (G : (Fin (base ν N).numNodes → I × Fin N) → K) :
    (base ν N).total u G =
      ∑ β ∈ univ.filter fun β : Var ν → Fin N => ∀ i, Function.Injective fun r => β ⟨i, r⟩,
        G (basePick ν N β) * levelDelta u β / blockWeight u β := by
  rw [Stage.total]
  refine sum_bij' (fun pick _ v => (pick (nodeIndex ν v)).2) (fun β _ => basePick ν N β)
    ?_ ?_ ?_ ?_ ?_
  · intro pick hp
    exact mem_filter.2 ⟨mem_univ _, ((isPick_base_iff pick).1 (mem_filter.1 hp).2).2⟩
  · intro β hβ
    exact mem_filter.2 ⟨mem_univ _, (isPick_base_iff _).2
      ⟨fun v => by simp [basePick], fun j => by simpa [basePick] using (mem_filter.1 hβ).2 j⟩⟩
  · intro pick hp
    funext n
    obtain ⟨v, rfl⟩ := (nodeIndex ν).surjective n
    exact Prod.ext (by simpa [basePick] using (fst_of_isPick (mem_filter.1 hp).2 v).symm)
      (by simp [basePick])
  · intro β _
    funext v
    simp [basePick]
  · intro pick hp
    have hinj := ((isPick_base_iff pick).1 (mem_filter.1 hp).2).2
    have heq : basePick ν N (fun v => (pick (nodeIndex ν v)).2) = pick := by
      funext n
      obtain ⟨v, rfl⟩ := (nodeIndex ν).surjective n
      exact Prod.ext (by simpa [basePick] using (fst_of_isPick (mem_filter.1 hp).2 v).symm)
        (by simp [basePick])
    rw [heq]
    have hw := weight_basePick u (β := fun v => (pick (nodeIndex ν v)).2) hinj
    rw [heq] at hw
    rw [← hw, mul_div_mul_right _ _ (levelDelta_ne_zero hu hinj)]

end Stage

end QuantumGroup.PositivityRoute
