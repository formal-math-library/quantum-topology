/-
Forgetting the last marked point and stabilising: existence and uniqueness.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.Gluing
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Construct

/-!
# Stabilisation

For `2 < 2 g + n` a stable curve with `n + 1` marked points has a stabilisation after the last one
is forgotten, and it is unique up to isomorphism: either the curve stays stable, or the component
of that point is a sphere with exactly three special points and is contracted.

## Main definitions

* `IsStabilisationMap`: a map exhibits a curve as the stabilisation of another.
* `forgetClass`: forgetting the last marked point on isomorphism classes.

## Main results

* `exists_isStabilisation`, `isomorphic_of_isStabilisation`, `forgetClass_eq`.
* `IsStabilisationMap.exists_isNodalIso`: an isomorphism of curves descends to their stabilisations.
-/

open Function Set Topology Filter
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ}

/-- A continuous two-valued function that agrees on the branches of every node is constant. -/
theorem constant_of_eq_on_nodePairs (C : StableNodalCurve g n) {F : C.carrier → Bool}
    (hF : Continuous F) (h : ∀ z ∈ C.nodePairs, ∀ x ∈ z, ∀ y ∈ z, F x = F y) (x y : C.carrier) :
    F x = F y := by
  have := C.connected
  exact PreconnectedSpace.constant (α := C.Glued) inferInstance
    (f := liftGlued C ⟨F, hF⟩ fun k =>
      h _ ⟨k, rfl⟩ _ (Sym2.mem_mk_left _ _) _ (Sym2.mem_mk_right _ _))
    (ContinuousMap.continuous _) (x := C.toGlued x) (y := C.toGlued y)

/-- The components of a stable curve are open. -/
theorem isClopen_component (C : StableNodalCurve g n) (x : C.carrier) :
    IsClopen (connectedComponent x) :=
  haveI := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩

/-- A clopen set that holds with each branch its partner holds everything or nothing. -/
theorem eq_univ_of_nodePairs_subset (C : StableNodalCurve g n) {P : Set C.carrier}
    (hP : IsClopen P) (hne : P.Nonempty)
    (h : ∀ z ∈ C.nodePairs, ∀ x ∈ z, x ∈ P → ∀ y ∈ z, y ∈ P) : P = univ := by
  classical
  have hF : Continuous P.boolIndicator := (continuous_boolIndicator_iff_isClopen P).2 hP
  obtain ⟨x, hx⟩ := hne
  refine eq_univ_of_forall fun y => (Set.mem_iff_boolIndicator _ _).2 ?_
  rw [constant_of_eq_on_nodePairs C hF (fun z hz a ha b hb => ?_) y x,
    ← Set.mem_iff_boolIndicator]
  · exact hx
  · by_cases haP : a ∈ P
    · rw [(Set.mem_iff_boolIndicator _ _).1 haP,
        (Set.mem_iff_boolIndicator _ _).1 (h z hz a ha haP b hb)]
    · rw [(Set.notMem_iff_boolIndicator _ _).1 haP, (Set.notMem_iff_boolIndicator _ _).1
        fun hbP => haP (h z hz b hb hbP a ha)]

/-- On a connected space the genus sum is the genus and there is one component. -/
theorem sum_genus_of_connected {X : Type*} [TopologicalSpace X] [ConnectedSpace X] :
    (∑ᶠ K : ConnectedComponents X, Surface.genus {x // ConnectedComponents.mk x = K}) =
        Surface.genus X ∧ Nat.card (ConnectedComponents X) = 1 := by
  obtain ⟨x⟩ := ‹ConnectedSpace X›.toNonempty
  have : Subsingleton (ConnectedComponents X) := inferInstance
  have : Nonempty (ConnectedComponents X) := ⟨ConnectedComponents.mk x⟩
  refine ⟨?_, Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩⟩
  rw [finsum_eq_single _ (ConnectedComponents.mk x) fun K hK => absurd (Subsingleton.elim _ _) hK]
  exact genus_eq_of_homeomorph ((Homeomorph.setCongr (s := {y | ConnectedComponents.mk y = _})
    (t := univ) (eq_univ_of_forall fun y => Subsingleton.elim _ _)).trans (Homeomorph.Set.univ _))

/-- A component without a branch whose partner lies outside is the whole curve, which then has
the genus of that component plus the number of its nodes. -/
theorem genus_eq_of_component_closed (C : StableNodalCurve g n) {x : C.carrier}
    (h : ∀ z ∈ C.nodePairs, ∀ a ∈ z, a ∈ connectedComponent x → ∀ b ∈ z,
      b ∈ connectedComponent x) :
    g = Surface.genus (connectedComponent x) + C.nodes ∧ connectedComponent x = univ := by
  have hu := eq_univ_of_nodePairs_subset C (isClopen_component C x) connectedComponent_nonempty h
  have : ConnectedSpace C.carrier :=
    connectedSpace_iff_univ.2 (hu ▸ isConnected_connectedComponent)
  obtain ⟨hs, hc⟩ := sum_genus_of_connected (X := C.carrier)
  have hg := C.genus_eq
  rw [hs, hc] at hg
  rw [genus_eq_of_homeomorph ((Homeomorph.setCongr hu).trans (Homeomorph.Set.univ _))]
  exact ⟨by omega, hu⟩

variable (C' : StableNodalCurve g (n + 1))

/-- The branches and marked points of the component of the last marked point, besides it. -/
abbrev otherSpecial : Set C'.carrier :=
  ((range (C'.mark ∘ Fin.castSucc)) ∪ C'.branchSet) ∩ connectedComponent (C'.mark (Fin.last n))

/-- The special points of that component are the others and the last marked point. -/
theorem special_inter_eq_insert :
    (range C'.mark ∪ C'.branchSet) ∩ connectedComponent (C'.mark (Fin.last n)) =
      insert (C'.mark (Fin.last n)) (otherSpecial C') := by
  ext x
  constructor
  · rintro ⟨⟨i, rfl⟩ | hx, hx'⟩
    · induction i using Fin.lastCases with
      | last => exact mem_insert _ _
      | cast i => exact mem_insert_of_mem _ ⟨Or.inl ⟨i, rfl⟩, hx'⟩
    · exact mem_insert_of_mem _ ⟨Or.inr hx, hx'⟩
  · rintro (rfl | ⟨⟨i, rfl⟩ | hx, hx'⟩)
    exacts [⟨Or.inl ⟨_, rfl⟩, mem_connectedComponent⟩, ⟨Or.inl ⟨_, rfl⟩, hx'⟩, ⟨Or.inr hx, hx'⟩]

/-- The last marked point is not among the others. -/
theorem mark_last_notMem_otherSpecial : C'.mark (Fin.last n) ∉ otherSpecial C' := by
  rintro ⟨⟨i, hi⟩ | h, -⟩
  exacts [(Fin.castSucc_lt_last i).ne (C'.injective_mark hi), mark_notMem_branchSet _ _ h]

/-- Their number is one less. -/
theorem ncard_special_eq :
    ((range C'.mark ∪ C'.branchSet) ∩ connectedComponent (C'.mark (Fin.last n))).ncard =
      (otherSpecial C').ncard + 1 := by
  rw [special_inter_eq_insert, ncard_insert_of_notMem (mark_last_notMem_otherSpecial C')
    (((finite_range _).union (finite_branchSet _)).inter_of_left _)]

/-- The curve stays stable when the last point is forgotten, or the component of that point is a
sphere with exactly three special points. -/
theorem stable_or_contracted (h : 2 < 2 * g + n) :
    (∀ x, 3 ≤ 2 * Surface.genus (connectedComponent x) +
      ((range (C'.mark ∘ Fin.castSucc) ∪ C'.branchSet) ∩ connectedComponent x).ncard) ∨
    (Surface.genus (connectedComponent (C'.mark (Fin.last n))) = 0 ∧
      (otherSpecial C').ncard = 2) := by
  by_cases hP : 3 ≤ 2 * Surface.genus (connectedComponent (C'.mark (Fin.last n))) +
      (otherSpecial C').ncard
  · refine Or.inl fun x => ?_
    by_cases hx : C'.mark (Fin.last n) ∈ connectedComponent x
    · rw [connectedComponent_eq hx]
      exact hP
    · refine (three_le_genus_add_ncard C' x).trans (le_of_eq ?_)
      congr 2
      ext y
      refine ⟨?_, fun hy => ⟨hy.1.imp_left fun ⟨i, hi⟩ => ⟨_, hi⟩, hy.2⟩⟩
      rintro ⟨⟨i, rfl⟩ | hy, hy'⟩
      · induction i using Fin.lastCases with
        | last => exact absurd hy' hx
        | cast i => exact ⟨Or.inl ⟨i, rfl⟩, hy'⟩
      · exact ⟨Or.inr hy, hy'⟩
  · refine Or.inr ?_
    have h3 := three_le_genus_add_ncard C' (C'.mark (Fin.last n))
    rw [ncard_special_eq] at h3
    by_cases hg : Surface.genus (connectedComponent (C'.mark (Fin.last n))) = 0
    · omega
    exfalso
    have hn0 : (otherSpecial C').ncard = 0 := by omega
    have h0 : otherSpecial C' = ∅ :=
      (ncard_eq_zero (((finite_range _).union (finite_branchSet _)).inter_of_left _)).1 hn0
    obtain ⟨hgen, hu⟩ := genus_eq_of_component_closed C' (x := C'.mark (Fin.last n))
      fun z hz a ha haP => absurd (h0.subset ⟨Or.inr (mem_branchSet_iff.2 ⟨z, hz, ha⟩), haP⟩)
        (notMem_empty a)
    have hn : n = 0 := by
      by_contra hn
      exact notMem_empty (C'.mark (Fin.castSucc ⟨0, by omega⟩))
        (h0.subset ⟨Or.inl ⟨_, rfl⟩, hu.symm.subset (mem_univ _)⟩)
    have hN : C'.nodes = 0 := by
      by_contra hN
      exact notMem_empty (C'.node ⟨0, by omega⟩).1
        (h0.subset ⟨Or.inr (Or.inl ⟨_, rfl⟩), hu.symm.subset (mem_univ _)⟩)
    omega

/-- The node pairs left after contracting a component, with the ones it joins. -/
abbrev stabilisedPairs (P : Set C'.carrier) : Set (Sym2 C'.carrier) :=
  {z ∈ C'.nodePairs | ∀ p ∈ z, p ∉ P} ∪
    {z | ∃ a b p q, p ∈ P ∧ q ∈ P ∧ p ≠ q ∧ a ∉ P ∧ b ∉ P ∧
      s(a, p) ∈ C'.nodePairs ∧ s(b, q) ∈ C'.nodePairs ∧ z = s(a, b)}

variable {C'}

/-- The partner of a branch is unique. -/
theorem eq_of_pairs {a a' p : C'.carrier} (h : s(a, p) ∈ C'.nodePairs)
    (h' : s(a', p) ∈ C'.nodePairs) : a = a' :=
  Sym2.congr_left.1 (eq_of_mem_nodePairs h h' (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _))

/-- A branch has a partner. -/
theorem exists_partner {p : C'.carrier} (h : p ∈ C'.branchSet) :
    ∃ a, s(a, p) ∈ C'.nodePairs := by
  obtain ⟨z, hz, hp⟩ := mem_branchSet_iff.1 h
  exact ⟨Sym2.Mem.other hp, by rwa [Sym2.eq_swap, Sym2.other_spec hp]⟩

/-- When the component of the last point is to be contracted, its two other special points are
two branches, or a branch and a marked point, with partners outside. -/
theorem exists_pair_data (h : 2 < 2 * g + n)
    (hg : Surface.genus (connectedComponent (C'.mark (Fin.last n))) = 0)
    (hcard : (otherSpecial C').ncard = 2) :
    ∃ a r, r ∈ otherSpecial C' ∧ r ∈ C'.branchSet ∧ s(a, r) ∈ C'.nodePairs ∧
      a ∉ connectedComponent (C'.mark (Fin.last n)) ∧
      ∃ q, q ≠ r ∧ otherSpecial C' = {r, q} ∧
        ((∃ j, q = C'.mark (Fin.castSucc j)) ∨
          (q ∈ C'.branchSet ∧ ∃ b, s(b, q) ∈ C'.nodePairs ∧ b ≠ a ∧
            b ∉ connectedComponent (C'.mark (Fin.last n)))) := by
  obtain ⟨q, r, hqr, hS⟩ := ncard_eq_two.1 hcard
  have hmemP : ∀ {z}, z ∈ otherSpecial C' → z ∈ connectedComponent (C'.mark (Fin.last n)) :=
    fun hz => hz.2
  have hbr : ∀ z, z ∈ connectedComponent (C'.mark (Fin.last n)) → z ∈ C'.branchSet →
      z = q ∨ z = r := fun z hzP hzb => by
    simpa using hS.subset ⟨Or.inr hzb, hzP⟩
  -- the component is left through a node
  obtain ⟨z, hz, a, haz, haP, w, hwz, hwP⟩ : ∃ z ∈ C'.nodePairs, ∃ a ∈ z,
      a ∈ connectedComponent (C'.mark (Fin.last n)) ∧ ∃ b ∈ z,
        b ∉ connectedComponent (C'.mark (Fin.last n)) := by
    by_contra! hno
    obtain ⟨hgen, hu⟩ := genus_eq_of_component_closed C' fun z hz a ha haP b hb =>
      hno z hz a ha haP b hb
    have hall : otherSpecial C' = range (C'.mark ∘ Fin.castSucc) ∪ C'.branchSet := by
      rw [otherSpecial, hu, inter_univ]
    have hd : Disjoint (range (C'.mark ∘ Fin.castSucc)) C'.branchSet :=
      disjoint_left.2 fun y ⟨i, hi⟩ hy => mark_notMem_branchSet C' _ (hi ▸ hy)
    rw [hall, ncard_union_eq hd (finite_range _) (finite_branchSet _), ← Nat.card_coe_set_eq,
      Nat.card_range_of_injective (C'.injective_mark.comp (Fin.castSucc_injective n)),
      Nat.card_fin] at hcard
    have hb2 : C'.branchSet.ncard = 2 * C'.nodes := by
      rw [← range_branch_eq C', ← Nat.card_coe_set_eq,
        Nat.card_range_of_injective C'.injective_branch, Nat.card_prod, Nat.card_fin]
      simp [mul_comm]
    omega
  have hz' : z = s(w, a) :=
    ((Sym2.mem_and_mem_iff (ne_of_mem_of_not_mem haP hwP).symm).1 ⟨hwz, haz⟩)
  subst hz'
  have hab : a ∈ C'.branchSet := mem_branchSet_iff.2 ⟨_, hz, haz⟩
  have haS : a ∈ otherSpecial C' := ⟨Or.inr hab, haP⟩
  obtain ⟨q', hq', hS'⟩ : ∃ q', q' ≠ a ∧ otherSpecial C' = {a, q'} := by
    rcases hbr a haP hab with rfl | rfl
    exacts [⟨r, hqr.symm, hS⟩, ⟨q, hqr, hS.trans (pair_comm _ _)⟩]
  refine ⟨w, a, haS, hab, hz, hwP, q', hq', hS', ?_⟩
  have hqS : q' ∈ otherSpecial C' := by simp [hS']
  rcases hqS.1 with ⟨j, hj⟩ | hqb
  · exact Or.inl ⟨j, hj.symm⟩
  obtain ⟨b, hb⟩ := exists_partner hqb
  refine Or.inr ⟨hqb, b, hb, fun hbw => ?_, fun hbP => ?_⟩
  · subst hbw
    rw [Sym2.eq_swap] at hz hb
    exact hq' (eq_of_pairs hb hz)
  · have hbb : b ∈ C'.branchSet := mem_branchSet_iff.2 ⟨_, hb, Sym2.mem_mk_left _ _⟩
    have hbS : b ∈ ({a, q'} : Set C'.carrier) := hS' ▸ (⟨Or.inr hbb, hbP⟩ : b ∈ otherSpecial C')
    rcases hbS with rfl | rfl
    · exact hwP ((eq_of_pairs (Sym2.eq_swap ▸ hb) hz) ▸ hmemP hqS)
    · exact not_isDiag_of_mem_nodePairs hb (Sym2.mk_isDiag_iff.2 rfl)

/-- **Every stable curve has a stabilisation.** -/
theorem exists_isStabilisation (h : 2 < 2 * g + n) (C' : StableNodalCurve g (n + 1)) :
    ∃ C : StableNodalCurve g n, C'.IsStabilisation C := by
  have := C'.compactSpace
  have hbr : {y | ∃ z ∈ C'.nodePairs, y ∈ z} = C'.branchSet :=
    ext fun y => mem_branchSet_iff.symm
  have hneC : Nonempty C'.carrier := ⟨C'.mark (Fin.last n)⟩
  rcases stable_or_contracted C' h with hst | ⟨hg, hcard⟩
  · obtain ⟨C, e, hP, hm⟩ := exists_stableNodalCurve g C'.nodePairs (finite_range _)
      (fun z => not_isDiag_of_mem_nodePairs) (fun z hz z' hz' x => eq_of_mem_nodePairs hz hz')
      (C'.mark ∘ Fin.castSucc) (C'.injective_mark.comp (Fin.castSucc_injective n))
      (fun i z hz hi => mark_notMem_branchSet C' _ (mem_branchSet_iff.2 ⟨z, hz, hi⟩))
      (fun F hF hFP => constant_of_eq_on_nodePairs C' hF hFP)
      (by rw [ncard_nodePairs]; exact C'.genus_eq) (fun x => hbr.symm ▸ hst x)
    refine ⟨C, e.toEquiv.symm, e.mdifferentiable_invFun,
      (biholHomeomorph e).symm.isOpenEmbedding, Or.inl ⟨e.toEquiv.symm.surjective, ?_, fun j => ?_⟩⟩
    · rw [← hP, ← image_comp]
      simp [Sym2.map_map]
    · rw [hm]
      exact (e.toEquiv.symm_apply_apply _).symm
  obtain ⟨a, r, hrS, hrb, har, haP, q, hqr, hS, hq⟩ := exists_pair_data h hg hcard
  set P := connectedComponent (C'.mark (Fin.last n)) with hPdef
  have hqS : q ∈ otherSpecial C' := by simp [hS]
  have hPo : IsClopen P := isClopen_component C' _
  let U : Bool → TopologicalSpace.Opens C'.carrier := fun v =>
    cond v ⟨P, hPo.isOpen⟩ ⟨Pᶜ, hPo.compl.isOpen⟩
  have : ∀ v, CompactSpace (U v) := fun v => by
    cases v
    · exact isCompact_iff_compactSpace.1 hPo.compl.isClosed.isCompact
    · exact isCompact_iff_compactSpace.1 hPo.isClosed.isCompact
  have : ∀ v, LocallyConnectedSpace (U v) := fun v => ChartedSpace.locallyConnectedSpace ℂ (U v)
  let X := U false
  have hval : ∀ x : X, (x : C'.carrier) ∉ P := fun x => x.2
  have : Nonempty X := ⟨⟨a, haP⟩⟩
  set i : ∀ v, U v → C'.carrier := fun v => Subtype.val with hi
  have he : ∀ v, IsOpenEmbedding (i v) := fun v => (U v).isOpen.isOpenEmbedding_subtypeVal
  have hb : Bijective fun p : Σ v, U v => i p.1 p.2 := by
    refine ⟨?_, fun y => ?_⟩
    · rintro ⟨_ | _, x, hx⟩ ⟨_ | _, y, hy⟩ hxy
      all_goals obtain rfl : x = y := hxy
      exacts [rfl, absurd hy hx, absurd hx hy, rfl]
    · by_cases hy : y ∈ P
      exacts [⟨⟨true, y, hy⟩, rfl⟩, ⟨⟨false, y, hy⟩, rfl⟩]
  obtain ⟨hsum, hcc⟩ := sum_genus_and_card_of_partition he hb
  rw [Fintype.sum_bool] at hsum hcc
  have : ConnectedSpace (U true) := Subtype.connectedSpace isConnected_connectedComponent
  obtain ⟨hsP, hcP⟩ := sum_genus_of_connected (X := U true)
  rw [hsP, show Surface.genus (U true) = 0 from hg, zero_add] at hsum
  rw [hcP] at hcc
  -- the pairs and marked points of the stabilised curve, seen in `C'`
  let new : Set (Sym2 X) := Sym2.map Subtype.val ⁻¹' stabilisedPairs C' P
  have hnew : Sym2.map Subtype.val '' new = stabilisedPairs C' P := by
    refine image_preimage_eq_of_subset fun z hz => ?_
    induction z using Sym2.ind with
    | h x y =>
      suffices x ∉ P ∧ y ∉ P from ⟨s(⟨x, this.1⟩, ⟨y, this.2⟩), rfl⟩
      rcases hz with ⟨-, hz⟩ | ⟨a', b', p, q', -, -, -, ha', hb', -, -, hz⟩
      · exact ⟨hz x (Sym2.mem_mk_left _ _), hz y (Sym2.mem_mk_right _ _)⟩
      · rcases Sym2.eq_iff.1 hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨ha', hb'⟩, ⟨hb', ha'⟩]
  -- branches in `P` are `r` and, if it is one, `q`
  have hPbr : ∀ p ∈ P, p ∈ C'.branchSet → p = r ∨ p = q := fun p hp hpb => by
    simpa using hS.subset ⟨Or.inr hpb, hp⟩
  classical
  let mk : Fin n → X := fun j => if hj : C'.mark j.castSucc ∈ P then ⟨a, haP⟩ else ⟨_, hj⟩
  have hmkP : ∀ j : Fin n, C'.mark j.castSucc ∈ P → C'.mark j.castSucc = q := fun j hj => by
    have : C'.mark j.castSucc ∈ ({r, q} : Set C'.carrier) :=
      hS ▸ (⟨Or.inl ⟨j, rfl⟩, hj⟩ : _ ∈ otherSpecial C')
    exact this.resolve_left fun hr => mark_notMem_branchSet C' _ (hr ▸ hrb)
  have hqP : q ∈ P := hqS.2
  have hrP : r ∈ P := hrS.2
  have hab : a ∈ C'.branchSet := mem_branchSet_iff.2 ⟨_, har, Sym2.mem_mk_left _ _⟩
  -- the pairs are those avoiding `P`, and one more when `q` is a branch
  have hsplit : (stabilisedPairs C' P = {z ∈ C'.nodePairs | ∀ p ∈ z, p ∉ P} ∧
        C'.nodePairs = insert s(a, r) {z ∈ C'.nodePairs | ∀ p ∈ z, p ∉ P} ∧
        ∃ j, q = C'.mark (Fin.castSucc j)) ∨
      (∃ b, b ≠ a ∧ b ∉ P ∧ s(b, q) ∈ C'.nodePairs ∧
        stabilisedPairs C' P = insert s(a, b) {z ∈ C'.nodePairs | ∀ p ∈ z, p ∉ P} ∧
        C'.nodePairs = insert s(a, r) (insert s(b, q) {z ∈ C'.nodePairs | ∀ p ∈ z, p ∉ P})) := by
    rcases hq with ⟨j, hj⟩ | ⟨hqb, b, hb', hba, hbP⟩
    · have honly : ∀ p ∈ P, p ∈ C'.branchSet → p = r := fun p hp hpb =>
        (hPbr p hp hpb).resolve_right fun hpq => mark_notMem_branchSet C' _ (hj ▸ hpq ▸ hpb)
      refine Or.inl ⟨union_eq_left.2 ?_, ?_, j, hj⟩
      · rintro z ⟨a', b', p, q', hp, hq', hpq, -, -, hap, hbq, -⟩
        exact absurd ((honly p hp (mem_branchSet_iff.2 ⟨_, hap, Sym2.mem_mk_right _ _⟩)).trans
          (honly q' hq' (mem_branchSet_iff.2 ⟨_, hbq, Sym2.mem_mk_right _ _⟩)).symm) hpq
      · refine Subset.antisymm (fun z hz => ?_) (insert_subset har fun z hz => hz.1)
        by_cases hzP : ∀ p ∈ z, p ∉ P
        · exact mem_insert_of_mem _ ⟨hz, hzP⟩
        push Not at hzP
        obtain ⟨p, hpz, hpP⟩ := hzP
        obtain rfl := honly p hpP (mem_branchSet_iff.2 ⟨z, hz, hpz⟩)
        exact mem_insert_iff.2 (Or.inl (eq_of_mem_nodePairs hz har hpz (Sym2.mem_mk_right _ _)))
    · refine Or.inr ⟨b, hba, hbP, hb', ?_, ?_⟩
      · rw [← union_singleton]
        refine congrArg ({z ∈ C'.nodePairs | ∀ p ∈ z, p ∉ P} ∪ ·)
          (Subset.antisymm ?_ (singleton_subset_iff.2
          ⟨a, b, r, q, hrP, hqP, hqr.symm, haP, hbP, har, hb', rfl⟩))
        rintro z ⟨a', b', p, q', hp, hq', hpq, -, -, hap, hbq, rfl⟩
        rcases hPbr p hp (mem_branchSet_iff.2 ⟨_, hap, Sym2.mem_mk_right _ _⟩) with rfl | rfl <;>
          rcases hPbr q' hq' (mem_branchSet_iff.2 ⟨_, hbq, Sym2.mem_mk_right _ _⟩) with rfl | rfl
        · exact absurd rfl hpq
        · rw [eq_of_pairs hap har, eq_of_pairs hbq hb', mem_singleton_iff]
        · rw [eq_of_pairs hap hb', eq_of_pairs hbq har, mem_singleton_iff, Sym2.eq_swap]
        · exact absurd rfl hpq
      · refine Subset.antisymm (fun z hz => ?_)
          (insert_subset har (insert_subset hb' fun z hz => hz.1))
        by_cases hzP : ∀ p ∈ z, p ∉ P
        · exact mem_insert_of_mem _ (mem_insert_of_mem _ ⟨hz, hzP⟩)
        push Not at hzP
        obtain ⟨p, hpz, hpP⟩ := hzP
        rcases hPbr p hpP (mem_branchSet_iff.2 ⟨z, hz, hpz⟩) with rfl | rfl
        · exact mem_insert_iff.2 (Or.inl (eq_of_mem_nodePairs hz har hpz (Sym2.mem_mk_right _ _)))
        · exact mem_insert_of_mem _
            (mem_insert_iff.2 (Or.inl (eq_of_mem_nodePairs hz hb' hpz (Sym2.mem_mk_right _ _))))
  set keep := {z ∈ C'.nodePairs | ∀ p ∈ z, p ∉ P} with hkeep
  have hkf : keep.Finite := (finite_range _).subset fun z hz => hz.1
  have hnr : ∀ x, s(x, r) ∉ keep := fun x hx => hx.2 r (Sym2.mem_mk_right _ _) hrP
  have hnq : ∀ x, s(x, q) ∉ keep := fun x hx => hx.2 q (Sym2.mem_mk_right _ _) hqP
  have hcount : (stabilisedPairs C' P).ncard + 1 = C'.nodes := by
    rw [← ncard_nodePairs C']
    rcases hsplit with ⟨hs, hN, -⟩ | ⟨b, hba, hbP, hb', hs, hN⟩
    · rw [hs, hN, ncard_insert_of_notMem (hnr a) hkf]
    · have h1 : s(a, b) ∉ keep := fun hab' => by
        have := eq_of_mem_nodePairs har hab'.1 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
        exact hnr a (this ▸ hab')
      have h2 : s(a, r) ∉ insert s(b, q) keep := fun hh => by
        rcases mem_insert_iff.1 hh with hh | hh
        · rcases Sym2.eq_iff.1 hh with ⟨-, hrq⟩ | ⟨haq, -⟩
          exacts [hqr hrq.symm, haP (haq ▸ hqP)]
        · exact hnr a hh
      rw [hs, hN, ncard_insert_of_notMem h1 hkf, ncard_insert_of_notMem h2 (hkf.insert _),
        ncard_insert_of_notMem (hnq b) hkf]
  have hpairs : ∀ z ∈ stabilisedPairs C' P,
      ¬ z.IsDiag ∧ ∀ x ∈ z, x ∈ C'.branchSet ∧ ∀ z' ∈ stabilisedPairs C' P, x ∈ z' → z = z' := by
    have hk : ∀ z ∈ keep, ∀ x ∈ z, x ∈ C'.branchSet := fun z hz x hx =>
      mem_branchSet_iff.2 ⟨z, hz.1, hx⟩
    have hkd : ∀ z ∈ keep, ∀ z' ∈ keep, ∀ x ∈ z, x ∈ z' → z = z' := fun z hz z' hz' x =>
      eq_of_mem_nodePairs hz.1 hz'.1
    rcases hsplit with ⟨hs, -, -⟩ | ⟨b, hba, hbP, hb', hs, -⟩
    · rw [hs]
      exact fun z hz => ⟨not_isDiag_of_mem_nodePairs hz.1, fun x hx =>
        ⟨hk z hz x hx, fun z' hz' => hkd z hz z' hz' x hx⟩⟩
    · have hout : ∀ x ∈ s(a, b), ∀ z ∈ keep, x ∉ z := by
        intro x hx z hz hxz
        rcases Sym2.mem_iff.1 hx with rfl | rfl
        · exact hnr _ (eq_of_mem_nodePairs hz.1 har hxz (Sym2.mem_mk_left _ _) ▸ hz)
        · exact hnq _ (eq_of_mem_nodePairs hz.1 hb' hxz (Sym2.mem_mk_left _ _) ▸ hz)
      rw [hs]
      rintro z (rfl | hz)
      · refine ⟨fun hd => hba (Sym2.mk_isDiag_iff.1 hd).symm, fun x hx => ⟨?_, ?_⟩⟩
        · rcases Sym2.mem_iff.1 hx with rfl | rfl
          exacts [hab, mem_branchSet_iff.2 ⟨_, hb', Sym2.mem_mk_left _ _⟩]
        · rintro z' (rfl | hz') hx'
          exacts [rfl, absurd hx' (hout x hx z' hz')]
      · refine ⟨not_isDiag_of_mem_nodePairs hz.1, fun x hx => ⟨hk z hz x hx, ?_⟩⟩
        rintro z' (rfl | hz') hx'
        exacts [absurd hx (hout x hx' z hz), hkd z hz z' hz' x hx hx']
  have hspec : Subtype.val '' (range mk ∪ {y | ∃ z ∈ new, y ∈ z}) =
      (range C'.mark ∪ C'.branchSet) ∩ Pᶜ := by
    ext y
    constructor
    · rintro ⟨x, ⟨j, rfl⟩ | ⟨z, hz, hxz⟩, rfl⟩
      · refine ⟨?_, hval _⟩
        by_cases hj : C'.mark j.castSucc ∈ P
        · exact Or.inr (by simpa [mk, hj] using hab)
        · exact Or.inl ⟨j.castSucc, by simp [mk, hj]⟩
      · exact ⟨Or.inr ((hpairs _ hz).2 _ (Sym2.mem_map.2 ⟨x, hxz, rfl⟩)).1, hval x⟩
    · rintro ⟨hy, hyP⟩
      refine ⟨⟨y, hyP⟩, ?_, rfl⟩
      rcases hy with ⟨i, rfl⟩ | hy
      · induction i using Fin.lastCases with
        | last => exact absurd mem_connectedComponent hyP
        | cast i =>
          exact Or.inl ⟨i, by simp only [mk]; rw [dif_neg hyP]⟩
      · obtain ⟨z, hz, hyz⟩ := mem_branchSet_iff.1 hy
        have hlift : ∀ w ∈ stabilisedPairs C' P, y ∈ w →
            ∃ z ∈ new, (⟨y, hyP⟩ : X) ∈ z := fun w hw hyw => by
          obtain ⟨z, hz, rfl⟩ := hnew.ge hw
          obtain ⟨x, hx, hxy⟩ := Sym2.mem_map.1 hyw
          exact ⟨z, hz, (Subtype.ext hxy : x = (⟨y, hyP⟩ : X)) ▸ hx⟩
        have hya : ∀ {c p}, s(c, p) ∈ C'.nodePairs → z = s(c, p) → p ∈ P → y = c :=
          fun {c p} _ he hp => (Sym2.mem_iff.1 (he ▸ hyz)).resolve_right fun e => hyP (e ▸ hp)
        rcases hsplit with ⟨hs, hN, j, hj⟩ | ⟨b, hba, hbP, hb', hs, hN⟩
        · rcases mem_insert_iff.1 (hN ▸ hz) with he | hzk
          · refine Or.inl ⟨j, Subtype.ext ?_⟩
            simp [mk, ← hj, hqP, hya har he hrP]
          · exact Or.inr (hlift z (hs ▸ hzk) hyz)
        · rcases mem_insert_iff.1 (hN ▸ hz) with he | hz'
          · exact Or.inr (hlift s(a, b) (by rw [hs]; exact mem_insert _ _)
              (by rw [hya har he hrP]; exact Sym2.mem_mk_left _ _))
          rcases mem_insert_iff.1 hz' with he | hzk
          · exact Or.inr (hlift s(a, b) (by rw [hs]; exact mem_insert _ _)
              (by rw [hya hb' he hqP]; exact Sym2.mem_mk_right _ _))
          · exact Or.inr (hlift z (by rw [hs]; exact mem_insert_of_mem _ hzk) hyz)
  obtain ⟨C, e, hPC, hmC⟩ := exists_stableNodalCurve g (X := X) new
    (Finite.preimage (Sym2.map.injective Subtype.val_injective).injOn
      (hsplit.elim (fun hs => hs.1 ▸ hkf) fun ⟨b, _, _, _, hs, _⟩ => hs ▸ hkf.insert _))
    (fun z hz => fun hd => (hpairs _ hz).1 (Sym2.IsDiag.map hd))
    (fun z hz z' hz' x hx hx' => Sym2.map.injective Subtype.val_injective
      (((hpairs _ hz).2 _ (Sym2.mem_map.2 ⟨x, hx, rfl⟩)).2 _ hz' (Sym2.mem_map.2 ⟨x, hx', rfl⟩)))
    mk
    (fun i j hij => by
      have hnot : ∀ j : Fin n, C'.mark j.castSucc ≠ a := fun j hj =>
        mark_notMem_branchSet C' _ (hj ▸ hab)
      by_cases h1 : C'.mark i.castSucc ∈ P <;> by_cases h2 : C'.mark j.castSucc ∈ P <;>
        simp only [mk, h1, h2, ↓reduceDIte, Subtype.mk.injEq] at hij
      · exact Fin.castSucc_injective n (C'.injective_mark ((hmkP i h1).trans (hmkP j h2).symm))
      · exact absurd hij.symm (hnot j)
      · exact absurd hij (hnot i)
      · exact Fin.castSucc_injective n (C'.injective_mark hij))
    (fun j z hz hjz => by
      by_cases hj : C'.mark j.castSucc ∈ P
      · rcases hsplit with ⟨hs, -, -⟩ | ⟨b, -, -, hb', -, -⟩
        · have hw : Sym2.map Subtype.val z ∈ keep := hs ▸ hz
          have haz : a ∈ Sym2.map Subtype.val z :=
            Sym2.mem_map.2 ⟨_, hjz, by simp [mk, hj]⟩
          exact hnr a (eq_of_mem_nodePairs hw.1 har haz (Sym2.mem_mk_left _ _) ▸ hw)
        · exact mark_notMem_branchSet C' j.castSucc
            ((hmkP j hj).symm ▸ mem_branchSet_iff.2 ⟨_, hb', Sym2.mem_mk_right _ _⟩)
      · exact mark_notMem_branchSet C' j.castSucc
          (((hpairs _ hz).2 _ (Sym2.mem_map.2 ⟨_, hjz, rfl⟩)).1 |> fun hh => by
            simpa [mk, hj] using hh))
    (fun F hF hFP => by
      let G : C'.carrier → Bool := fun y => if hy : y ∈ P then F ⟨a, haP⟩ else F ⟨y, hy⟩
      have hG : Continuous G := by
        refine continuous_iff_continuousAt.2 fun y => ?_
        by_cases hy : y ∈ P
        · exact (continuousAt_const (y := F ⟨a, haP⟩)).congr (mem_of_superset
            (hPo.isOpen.mem_nhds hy) fun w hw => by simp [G, show w ∈ P from hw])
        · refine ContinuousWithinAt.continuousAt ?_ (hPo.compl.isOpen.mem_nhds hy)
          refine (continuousWithinAt_iff_continuousAt_domRestrict _ (show y ∈ Pᶜ from hy)).2 ?_
          exact hF.continuousAt.congr (Eventually.of_forall fun w => by
            simp [G, show (w : C'.carrier) ∉ P from w.2])
      have hGX : ∀ x : X, G x = F x := fun x => by simp [G, hval x]
      have hGP : ∀ p ∈ P, G p = F ⟨a, haP⟩ := fun p hp => by simp [G, hp]
      have hkeepG : ∀ z ∈ keep, ∀ x ∈ z, ∀ y ∈ z, G x = G y := fun z hz x hx y hy => by
        obtain ⟨w, hw, rfl⟩ := hnew.ge (show z ∈ stabilisedPairs C' P from Or.inl hz)
        obtain ⟨x', hx', rfl⟩ := Sym2.mem_map.1 hx
        obtain ⟨y', hy', rfl⟩ := Sym2.mem_map.1 hy
        rw [hGX, hGX]
        exact hFP w hw x' hx' y' hy'
      have hGa : ∀ p ∈ s(a, r), G p = F ⟨a, haP⟩ := fun p hp => by
        rcases Sym2.mem_iff.1 hp with rfl | rfl
        exacts [hGX ⟨p, haP⟩, hGP p hrP]
      have hconst := constant_of_eq_on_nodePairs C' hG fun z hz x hx y hy => by
        rcases hsplit with ⟨-, hN, -⟩ | ⟨b, hba, hbP, hb', hs, hN⟩
        · rcases mem_insert_iff.1 (hN ▸ hz) with rfl | hz'
          · rw [hGa x hx, hGa y hy]
          · exact hkeepG z hz' x hx y hy
        · rcases mem_insert_iff.1 (hN ▸ hz) with rfl | hz'
          · rw [hGa x hx, hGa y hy]
          rcases mem_insert_iff.1 hz' with rfl | hz''
          · have hb2 : ∀ p ∈ s(b, q), G p = F ⟨a, haP⟩ := fun p hp => by
              rcases Sym2.mem_iff.1 hp with rfl | rfl
              · exact (hGX ⟨p, hbP⟩).trans (hFP s(⟨p, hbP⟩, ⟨a, haP⟩)
                  (show Sym2.map _ _ ∈ stabilisedPairs C' P by
                    rw [hs, Sym2.map_mk, Sym2.eq_swap]; exact mem_insert _ _)
                  _ (Sym2.mem_mk_left _ _) _ (Sym2.mem_mk_right _ _))
              · exact hGP p hqP
            rw [hb2 x hx, hb2 y hy]
          · exact hkeepG z hz'' x hx y hy
      intro x y
      rw [← hGX x, ← hGX y]
      exact hconst _ _)
    (by
      have hn' : new.ncard = (stabilisedPairs C' P).ncard := by
        rw [← hnew, ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
      have := C'.genus_eq
      rw [hsum, hcc] at this
      rw [hn']
      have key : (∑ᶠ K : ConnectedComponents (U false),
          Surface.genus {x // ConnectedComponents.mk x = K}) + (stabilisedPairs C' P).ncard + 1 =
          g + Nat.card (ConnectedComponents (U false)) := by omega
      exact key)
    (fun x => by
      have hcomp := connectedComponent_apply he hb false x
      have hgx := genus_connectedComponent_apply he hb false x
      refine (three_le_genus_add_ncard C' (x : C'.carrier)).trans ?_
      rw [hgx]
      refine Nat.add_le_add_left (le_of_eq ?_) _
      refine Eq.trans ?_ (ncard_image_of_injective _ Subtype.val_injective)
      rw [image_inter Subtype.val_injective, hspec, ← hcomp, inter_assoc]
      congr 2
      refine (inter_eq_right.2 (show connectedComponent (x : C'.carrier) ⊆ Pᶜ from
        fun y hy hyP => ?_)).symm
      refine x.2 ?_
      rw [hPdef, connectedComponent_eq hyP, ← connectedComponent_eq hy]
      exact mem_connectedComponent)
  have hie : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun c => (e.toEquiv.symm c : C'.carrier)) :=
    ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero).comp e.mdifferentiable_invFun
  refine ⟨C, _, hie, (he false).comp (biholHomeomorph e).symm.isOpenEmbedding,
    Or.inr ⟨P, rfl, hg, by rw [ncard_special_eq, hcard], ?_, ?_, fun j => ?_⟩⟩
  · exact (range_comp _ _).trans ((congrArg _ e.toEquiv.symm.range_eq_univ).trans
      (image_univ.trans Subtype.range_coe))
  · rw [← hPC, ← image_comp]
    refine Eq.trans (image_congr' fun z => ?_) hnew
    simp [Sym2.map_map]
  · rw [hmC, e.toEquiv.symm_apply_apply]
    by_cases hj : C'.mark j.castSucc ∈ P
    · exact Or.inr ⟨hj, r, hrP, by simpa [mk, hj] using har⟩
    · exact Or.inl ⟨hj, by simp [mk, hj]⟩

/-- Two holomorphic open embeddings with the same range differ by a biholomorphism. -/
theorem exists_biholomorph_of_range_eq {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] [RiemannSurface Z] {i : X → Z} {k : Y → Z}
    (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) (hi' : IsOpenEmbedding i)
    (hk : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k) (hk' : IsOpenEmbedding k) (h : range i = range k)
    [Nonempty Y] :
    ∃ φ : RiemannSurface.Biholomorph X Y, ∀ x, k (φ.toEquiv x) = i x := by
  have hki : ∀ x, k (invFun k (i x)) = i x := fun x => invFun_eq (h.subset (mem_range_self x))
  have he : IsOpenEmbedding fun x => invFun k (i x) :=
    IsOpenEmbedding.of_comp _ hk' (by simpa only [comp_def, hki] using hi')
  obtain ⟨φ, hφ⟩ := exists_biholomorph_of_bijective
    (f := fun x => invFun k (i x))
    (fun x => (((mdifferentiableOn_invFun hk hk') _ (h.subset (mem_range_self x))).mdifferentiableAt
      (hk'.isOpen_range.mem_nhds (h.subset (mem_range_self x)))).comp x (hi x)) he
    ⟨fun x y hxy => hi'.injective (by rw [← hki x, ← hki y]; exact congrArg k hxy),
      fun y => by
        obtain ⟨x, hx⟩ := h.superset (mem_range_self y)
        exact ⟨x, by simp only [hx]; exact leftInverse_invFun hk'.injective y⟩⟩
  exact ⟨φ, fun x => by rw [hφ]; exact hki x⟩

/-- A map that carries the node pairs onto those of a curve carries the branches onto its own. -/
theorem branchSet_eq_image {g' n' : ℕ} {C : StableNodalCurve g n} {D : StableNodalCurve g' n'}
    {f : C.carrier → D.carrier} (h : D.nodePairs = Sym2.map f '' C.nodePairs) :
    D.branchSet = f '' C.branchSet := Set.ext fun y => by
  rw [mem_branchSet_iff, h]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, hy⟩
    obtain ⟨b, hb, rfl⟩ := Sym2.mem_map.1 hy
    exact ⟨b, mem_branchSet_iff.2 ⟨z, hz, hb⟩, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨z, hz, hbz⟩ := mem_branchSet_iff.1 hb
    exact ⟨_, mem_image_of_mem _ hz, Sym2.mem_map.2 ⟨b, hbz, rfl⟩⟩

/-- The map `i` **exhibits the stable curve `C` as the stabilisation** of `C'` after its last marked
point is forgotten: it is a holomorphic open embedding of the normalisations that either is onto and
carries nodes and marked points to nodes and marked points, or omits exactly the contracted
component `P`, whose two other special points it replaces by a node or by a marked point. -/
def IsStabilisationMap (C' : StableNodalCurve g (n + 1)) (C : StableNodalCurve g n)
    (i : C.carrier → C'.carrier) : Prop :=
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i ∧ IsOpenEmbedding i ∧
    ((Surjective i ∧ C'.nodePairs = Sym2.map i '' C.nodePairs ∧
        ∀ j, C'.mark (Fin.castSucc j) = i (C.mark j)) ∨
      ∃ P : Set C'.carrier, P = connectedComponent (C'.mark (Fin.last n)) ∧
        Surface.genus (connectedComponent (C'.mark (Fin.last n))) = 0 ∧
        ((range C'.mark ∪ C'.branchSet) ∩ P).ncard = 3 ∧ range i = Pᶜ ∧
        Sym2.map i '' C.nodePairs = {z ∈ C'.nodePairs | ∀ p ∈ z, p ∉ P} ∪
          {z | ∃ a b p q, p ∈ P ∧ q ∈ P ∧ p ≠ q ∧ a ∉ P ∧ b ∉ P ∧
            s(a, p) ∈ C'.nodePairs ∧ s(b, q) ∈ C'.nodePairs ∧ z = s(a, b)} ∧
        ∀ j, (C'.mark (Fin.castSucc j) ∉ P ∧ i (C.mark j) = C'.mark (Fin.castSucc j)) ∨
          (C'.mark (Fin.castSucc j) ∈ P ∧ ∃ p ∈ P, s(i (C.mark j), p) ∈ C'.nodePairs))

/-- A curve is the stabilisation of another when some map exhibits it as such. -/
theorem isStabilisation_iff {C' : StableNodalCurve g (n + 1)} {C : StableNodalCurve g n} :
    C'.IsStabilisation C ↔ ∃ i, IsStabilisationMap C' C i :=
  Iff.rfl

/-- A stabilisation map followed by an isomorphism is a stabilisation map. -/
theorem IsStabilisationMap.comp {C' D' : StableNodalCurve g (n + 1)} {C : StableNodalCurve g n}
    {i : C.carrier → C'.carrier} (hC : IsStabilisationMap C' C i)
    {e : RiemannSurface.Biholomorph C'.carrier D'.carrier} (he : IsNodalIso C' D' e) :
    IsStabilisationMap D' C (e.toEquiv ∘ i) := by
  obtain ⟨hi, hi', hC⟩ := hC
  have hinj := e.toEquiv.injective
  have hmem : ∀ z, Sym2.map e.toEquiv z ∈ D'.nodePairs ↔ z ∈ C'.nodePairs := fun z => by
    rw [← he.1, (Sym2.map.injective hinj).mem_set_image]
  refine ⟨e.mdifferentiable_toFun.comp hi, (biholHomeomorph e).isOpenEmbedding.comp hi', ?_⟩
  rcases hC with ⟨hs, hn, hm⟩ | ⟨P, hP, hg, hc, hr, hn, hm⟩
  · refine Or.inl ⟨e.toEquiv.surjective.comp hs, ?_, fun j => by rw [he.2, hm]; rfl⟩
    rw [← he.1, hn, ← image_comp]
    exact image_congr' fun z => Sym2.map_map _
  have hP' : connectedComponent (D'.mark (Fin.last n)) = e.toEquiv '' P := by
    rw [he.2, hP]
    exact (image_connectedComponent_eq (biholHomeomorph e).isOpenEmbedding
      (biholHomeomorph e).isClosedEmbedding.isClosed_range _).symm
  refine Or.inr ⟨_, hP'.symm, ?_, ?_, ?_, ?_, fun j => ?_⟩
  · rw [hP', ← hg, hP]
    exact genus_eq_of_homeomorph ((biholHomeomorph e).isEmbedding.homeomorphImage _).symm
  · have hbr : D'.branchSet = e.toEquiv '' C'.branchSet := branchSet_eq_image he.1.symm
    rw [show D'.mark = e.toEquiv ∘ C'.mark from funext he.2, range_comp, hbr, ← image_union,
      ← image_inter hinj, ncard_image_of_injective _ hinj, hc]
  · rw [range_comp, hr, image_compl_eq e.toEquiv.bijective]
  · rw [show Sym2.map (e.toEquiv ∘ i) '' C.nodePairs =
      Sym2.map e.toEquiv '' (Sym2.map i '' C.nodePairs) from by
        rw [← image_comp]; exact image_congr' fun z => (Sym2.map_map _).symm, hn]
    ext z
    obtain ⟨z, rfl⟩ : ∃ w, Sym2.map e.toEquiv w = z := by
      induction z using Sym2.ind with
      | h a b => exact ⟨s(e.toEquiv.symm a, e.toEquiv.symm b), by simp⟩
    rw [(Sym2.map.injective hinj).mem_set_image]
    simp only [mem_union, mem_ofPred_eq, hmem, Sym2.mem_map, e.toEquiv.surjective.exists,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hinj.mem_set_image, hinj.ne_iff,
      ← Sym2.map_mk, (Sym2.map.injective hinj).eq_iff]
  · rw [he.2, hinj.mem_set_image]
    refine (hm j).imp (fun h => ⟨h.1, congrArg e.toEquiv h.2⟩) fun ⟨h, p, hp, hz⟩ =>
      ⟨h, _, mem_image_of_mem _ hp, ?_⟩
    exact (hmem s(i (C.mark j), p)).2 hz

/-- Stabilisations of isomorphic curves: the relation is transported along an isomorphism. -/
theorem isStabilisation_of_isNodalIso {C' D' : StableNodalCurve g (n + 1)}
    {C : StableNodalCurve g n} {e : RiemannSurface.Biholomorph C'.carrier D'.carrier}
    (he : IsNodalIso C' D' e) (hC : C'.IsStabilisation C) : D'.IsStabilisation C :=
  let ⟨_, hi⟩ := hC
  ⟨_, IsStabilisationMap.comp hi he⟩

/-- A curve that stays stable has no contracted component. -/
theorem not_contracted_of_surjective {C' : StableNodalCurve g (n + 1)} {C : StableNodalCurve g n}
    {i : C.carrier → C'.carrier} (hi : IsOpenEmbedding i) (hs : Surjective i)
    (hn : C'.nodePairs = Sym2.map i '' C.nodePairs)
    (hm : ∀ j, C'.mark (Fin.castSucc j) = i (C.mark j))
    (hg : Surface.genus (connectedComponent (C'.mark (Fin.last n))) = 0) :
    ((range C'.mark ∪ C'.branchSet) ∩ connectedComponent (C'.mark (Fin.last n))).ncard ≠ 3 := by
  rw [ncard_special_eq, otherSpecial]
  obtain ⟨x, hx⟩ := hs (C'.mark (Fin.last n))
  have h3 := three_le_genus_add_ncard C x
  rw [genus_eq_of_homeomorph (hi.isEmbedding.homeomorphImage _),
    image_connectedComponent_eq hi (hs.range_eq ▸ isClosed_univ), hx, hg] at h3
  rw [branchSet_eq_image hn, show C'.mark ∘ Fin.castSucc = i ∘ C.mark from funext hm,
    range_comp, ← image_union,
    ← hx, ← image_connectedComponent_eq hi (hs.range_eq ▸ isClosed_univ),
    ← image_inter hi.injective,
    ncard_image_of_injective _ hi.injective]
  omega

/-- **An isomorphism of curves descends to their stabilisations**, compatibly with the maps that
exhibit them. -/
theorem IsStabilisationMap.exists_isNodalIso {C' D' : StableNodalCurve g (n + 1)}
    {C D : StableNodalCurve g n} {j : C.carrier → C'.carrier} {k : D.carrier → D'.carrier}
    (hC : IsStabilisationMap C' C j) (hD : IsStabilisationMap D' D k)
    {f : RiemannSurface.Biholomorph C'.carrier D'.carrier} (hf : IsNodalIso C' D' f) :
    ∃ e : RiemannSurface.Biholomorph C.carrier D.carrier, IsNodalIso C D e ∧
      ∀ x, k (e.toEquiv x) = f.toEquiv (j x) := by
  suffices ∀ i : C.carrier → D'.carrier, IsStabilisationMap D' C i →
      ∃ e : RiemannSurface.Biholomorph C.carrier D.carrier, IsNodalIso C D e ∧
        ∀ x, k (e.toEquiv x) = i x from this _ (hC.comp hf)
  rintro i ⟨hi, hi', hC⟩
  obtain ⟨hk, hk', hD⟩ := hD
  have : Nonempty D.carrier :=
    let ⟨q⟩ := D.connected.toNonempty
    ⟨q.out⟩
  have hinj := Sym2.map.injective hk'.injective
  suffices key : range i = range k ∧ Sym2.map i '' C.nodePairs = Sym2.map k '' D.nodePairs ∧
      ∀ j, i (C.mark j) = k (D.mark j) by
    obtain ⟨φ, hφ⟩ := exists_biholomorph_of_range_eq hi hi' hk hk' key.1
    refine ⟨φ, ⟨hinj.image_injective ?_, fun j => hk'.injective ?_⟩, hφ⟩
    · rw [← key.2.1, ← image_comp]
      exact image_congr' fun z => (Sym2.map_map _).trans (by simp only [comp_def, hφ])
    · rw [hφ, key.2.2]
  rcases hC with ⟨hs, hn, hm⟩ | ⟨P, rfl, hg, hc, hr, hn, hm⟩ <;>
    rcases hD with ⟨hs', hn', hm'⟩ | ⟨Q, rfl, hg', hc', hr', hn', hm'⟩
  · exact ⟨hs.range_eq.trans hs'.range_eq.symm, hn.symm.trans hn',
      fun j => (hm j).symm.trans (hm' j)⟩
  · exact absurd hc' (not_contracted_of_surjective hi' hs hn hm hg')
  · exact absurd hc (not_contracted_of_surjective hk' hs' hn' hm' hg)
  refine ⟨hr.trans hr'.symm, hn.trans hn'.symm, fun j => ?_⟩
  rcases hm j with ⟨hP, hj⟩ | ⟨hP, p, hp, hjp⟩ <;>
    rcases hm' j with ⟨hP', hj'⟩ | ⟨hP', p', hp', hjp'⟩
  · rw [hj, hj']
  · exact absurd hP' hP
  · exact absurd hP hP'
  suffices hpp : p = p' from eq_of_pairs hjp (hpp ▸ hjp')
  have hb : ∀ {a b : D'.carrier}, s(a, b) ∈ D'.nodePairs → b ∈ D'.branchSet := fun hab =>
    mem_branchSet_iff.2 ⟨_, hab, Sym2.mem_mk_right _ _⟩
  rw [ncard_special_eq] at hc
  obtain ⟨u, v, -, hS⟩ := ncard_eq_two.1 (show (otherSpecial D').ncard = 2 by omega)
  have hjS : D'.mark j.castSucc ∈ ({u, v} : Set D'.carrier) := hS ▸ ⟨Or.inl ⟨j, rfl⟩, hP⟩
  have hpS : p ∈ ({u, v} : Set D'.carrier) := hS ▸ ⟨Or.inr (hb hjp), hp⟩
  have hpS' : p' ∈ ({u, v} : Set D'.carrier) := hS ▸ ⟨Or.inr (hb hjp'), hp'⟩
  have hne : D'.mark j.castSucc ≠ p := fun hh => mark_notMem_branchSet D' _ (hh ▸ hb hjp)
  have hne' : D'.mark j.castSucc ≠ p' := fun hh => mark_notMem_branchSet D' _ (hh ▸ hb hjp')
  simp only [mem_insert_iff, mem_singleton_iff] at hjS hpS hpS'
  grind

/-- **The stabilisation is unique**: stabilisations of isomorphic curves are isomorphic. -/
theorem isomorphic_of_isStabilisation {C' D' : StableNodalCurve g (n + 1)}
    {C D : StableNodalCurve g n} (h : StableNodalCurve.Moduli.mk C' = StableNodalCurve.Moduli.mk D')
    (hC : C'.IsStabilisation C) (hD : D'.IsStabilisation D) : Isomorphic C D :=
  let ⟨_, he⟩ := mk_eq_mk_iff.1 h
  let ⟨_, hi⟩ := hC
  let ⟨_, hk⟩ := hD
  let ⟨e, he, _⟩ := IsStabilisationMap.exists_isNodalIso hi hk he
  ⟨e, he⟩

/-- **Forgetting the last marked point and stabilising**, on isomorphism classes. -/
def forgetClass (h : 2 < 2 * g + n) :
    StableNodalCurve.Moduli g (n + 1) → StableNodalCurve.Moduli g n := fun x =>
  .mk (exists_isStabilisation h (exists_mk_eq x).choose).choose

/-- It sends the class of a curve to the class of any stabilisation of it. -/
theorem forgetClass_eq (h : 2 < 2 * g + n) {C' : StableNodalCurve g (n + 1)}
    {C : StableNodalCurve g n} (hC : C'.IsStabilisation C) :
    forgetClass h (.mk C') = .mk C :=
  mk_eq_mk_iff.2 (isomorphic_of_isStabilisation (exists_mk_eq _).choose_spec
    (exists_isStabilisation h _).choose_spec hC)

end StableMappingClass.Moduli
