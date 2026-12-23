/-
Nodal curves that are stable curves with marked spheres attached.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Stable

/-!
# Stable curves with marked spheres attached

A connected nodal curve of genus `g` with `n` marks, `2 < 2 g + n`, whose unstable components have a
mark is a stable curve with spheres attached at some of its marks.  Each sphere has one mark and one
branch of a node.

## Main definitions

* `StableMappingClass.Moduli.NodalCurve.IsTailed`: a stable curve with spheres attached.

## Main results

* `StableMappingClass.Moduli.NodalCurve.exists_isTailed`
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ}

namespace NodalCurve

variable (C : NodalCurve n)

/-- The special points are two for every node and one for every mark. -/
theorem ncard_specialSet : C.specialSet.ncard = 2 * C.nodes + n := by
  have : C.specialSet = range (Sum.elim C.branch C.mark) := by
    rw [Sum.elim_range]
    rfl
  rw [this, ncard_range_of_injective C.injective_special, Nat.card_sum, Nat.card_prod,
    Nat.card_fin, Nat.card_fin]
  simp [mul_comm]

/-- The branches at the two ends of a node are a pair. -/
theorem pair_mem_nodePairs (k : Fin C.nodes) (b : Bool) :
    s(C.branch (k, !b), C.branch (k, b)) ∈ C.nodePairs := by
  refine ⟨k, ?_⟩
  cases b
  exacts [Sym2.eq_swap, rfl]

/-- Different nodes have no branch in common. -/
theorem eq_of_mem_nodePairs {z z' : Sym2 C.carrier} (hz : z ∈ C.nodePairs)
    (hz' : z' ∈ C.nodePairs) {x : C.carrier} (hx : x ∈ z) (hx' : x ∈ z') : z = z' := by
  obtain ⟨k, rfl⟩ := hz
  obtain ⟨l, rfl⟩ := hz'
  have key {k : Fin C.nodes} (h : x ∈ s((C.node k).1, (C.node k).2)) :
      ∃ b : Bool, C.branch (k, b) = x := by
    rcases Sym2.mem_iff.1 h with h | h
    exacts [⟨false, h.symm⟩, ⟨true, h.symm⟩]
  obtain ⟨b, hb⟩ := key hx
  obtain ⟨b', hb'⟩ := key hx'
  obtain rfl : k = l := congrArg Prod.fst (C.injective_branch (hb.trans hb'.symm))
  rfl

/-- Some component is stable. -/
theorem exists_stable_component (h2 : 2 < 2 * g + n)
    (hgenus : (∑ᶠ K : ConnectedComponents C.carrier,
      Surface.genus {x // ConnectedComponents.mk x = K}) + C.nodes + 1 =
        g + Nat.card (ConnectedComponents C.carrier)) :
    ∃ x, 2 < 2 * Surface.genus (connectedComponent x) +
      (C.specialSet ∩ connectedComponent x).ncard := by
  classical
  by_contra! h
  have : LocallyConnectedSpace C.carrier := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  let := Fintype.ofFinite (ConnectedComponents C.carrier)
  have hS := C.finite_specialSet
  have hK : ∀ K : ConnectedComponents C.carrier,
      2 * Surface.genus {x // ConnectedComponents.mk x = K} +
        (hS.toFinset.filter fun x => ConnectedComponents.mk x = K).card ≤ 2 := by
    intro K
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    refine (le_of_eq ?_).trans (h x)
    congr 1
    · exact congrArg (2 * ·) (genus_component x)
    · rw [← ncard_coe_finset, Finset.coe_filter]
      exact congrArg ncard (Set.ext fun y => by
        simp only [Finite.mem_toFinset, mem_inter_iff, mem_ofPred_eq]
        exact and_congr_right fun _ => ConnectedComponents.coe_eq_coe')
  have hle := Finset.sum_le_sum fun K (_ : K ∈ Finset.univ) => hK K
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_eq_sum_card_fiberwise
    (f := fun x : C.carrier => ConnectedComponents.mk x)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)), ← ncard_eq_toFinset_card _ hS,
    C.ncard_specialSet, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at hgenus
  omega

/-- A clopen set that holds with each branch its partner holds everything or nothing. -/
theorem eq_univ_of_branch_mem [ConnectedSpace C.Glued] {S : Set C.carrier} (hS : IsClopen S)
    (hne : S.Nonempty) (h : ∀ k b, C.branch (k, b) ∈ S → C.branch (k, !b) ∈ S) : S = univ := by
  classical
  have hF : Continuous S.boolIndicator := (continuous_boolIndicator_iff_isClopen S).2 hS
  obtain ⟨x, hx⟩ := hne
  refine eq_univ_of_forall fun y => (Set.mem_iff_boolIndicator _ _).2 ?_
  rw [C.constant_of_eq_on_nodes hF (fun k => ?_) y x, ← Set.mem_iff_boolIndicator]
  · exact hx
  · by_cases h1 : (C.node k).1 ∈ S
    · rw [(Set.mem_iff_boolIndicator _ _).1 h1,
        (Set.mem_iff_boolIndicator _ _).1 (show (C.node k).2 ∈ S from h k false h1)]
    · rw [(Set.notMem_iff_boolIndicator _ _).1 h1, (Set.notMem_iff_boolIndicator _ _).1
        fun (h2 : (C.node k).2 ∈ S) => h1 (show (C.node k).1 ∈ S from h k true h2)]

/-- The nodal curve `C` is the stable curve `D`, embedded by `c`, **with spheres attached** at the
marks in `T`.  The sphere at the mark `i` has the mark `i` of `C`, and it meets `D` at its point
`b i`. -/
structure IsTailed (D : StableNodalCurve g n) (c : D.carrier → C.carrier) (T : Set (Fin n))
    (b : Fin n → C.carrier) : Prop where
  mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c
  isOpenEmbedding : IsOpenEmbedding c
  compl_range_eq : (range c)ᶜ = ⋃ i ∈ T, connectedComponent (C.mark i)
  genus_eq_zero : ∀ i ∈ T, Surface.genus (connectedComponent (C.mark i)) = 0
  special_eq : ∀ i ∈ T, C.specialSet ∩ connectedComponent (C.mark i) = {b i, C.mark i}
  mark_eq : ∀ i ∉ T, C.mark i = c (D.mark i)
  nodePairs_eq : C.nodePairs = Sym2.map c '' D.nodePairs ∪ (fun i => s(c (D.mark i), b i)) '' T

/-- **Unstable components with marks are attached spheres**, if the type is stable. -/
theorem exists_isTailed [ConnectedSpace C.Glued] (h2 : 2 < 2 * g + n)
    (hgenus : (∑ᶠ K : ConnectedComponents C.carrier,
      Surface.genus {x // ConnectedComponents.mk x = K}) + C.nodes + 1 =
        g + Nat.card (ConnectedComponents C.carrier))
    (hm : ∀ x, 2 * Surface.genus (connectedComponent x) +
      (C.specialSet ∩ connectedComponent x).ncard ≤ 2 → ∃ i, C.mark i ∈ connectedComponent x) :
    ∃ (D : StableNodalCurve g n) (c : D.carrier → C.carrier) (T : Set (Fin n))
      (b : Fin n → C.carrier), C.IsTailed D c T b := by
  classical
  have : LocallyConnectedSpace C.carrier := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  let K : Fin n → Set C.carrier := fun i => connectedComponent (C.mark i)
  have hKc : ∀ i, IsClopen (K i) := fun i =>
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  let T : Set (Fin n) := {i | 2 * Surface.genus (K i) + (C.specialSet ∩ K i).ncard ≤ 2}
  obtain ⟨x₀, hx₀⟩ := C.exists_stable_component h2 hgenus
  have hx₀T : ∀ i ∈ T, x₀ ∉ K i := fun i hi hx => by
    rw [← connectedComponent_eq hx] at hx₀
    exact absurd (show _ ≤ 2 from hi) (not_le.2 hx₀)
  have hmK : ∀ i, C.mark i ∈ C.specialSet ∩ K i := fun i =>
    ⟨.inr (mem_range_self i), mem_connectedComponent⟩
  have hfin : ∀ i, (C.specialSet ∩ K i).Finite := fun i => C.finite_specialSet.inter_of_left _
  -- a tail is left through one node
  have key : ∀ i ∈ T, ∃ a b : C.carrier, s(a, b) ∈ C.nodePairs ∧ b ∈ C.branchSet ∧ a ∉ K i ∧
      Surface.genus (K i) = 0 ∧ C.specialSet ∩ K i = {b, C.mark i} := fun i hi => by
    obtain ⟨k, b, hb, hb'⟩ : ∃ k b, C.branch (k, b) ∈ K i ∧ C.branch (k, !b) ∉ K i := by
      by_contra! hin
      exact hx₀T i hi ((C.eq_univ_of_branch_mem (hKc i) ⟨_, (hmK i).2⟩ hin).symm.subset
        (mem_univ x₀))
    have hne : C.branch (k, b) ≠ C.mark i := fun h => C.mark_ne_branch i (k, b) h.symm
    have hsub : {C.branch (k, b), C.mark i} ⊆ C.specialSet ∩ K i :=
      insert_subset ⟨.inl (mem_range_self _), hb⟩ (singleton_subset_iff.2 (hmK i))
    have hcard := ncard_le_ncard hsub (hfin i)
    rw [ncard_pair hne] at hcard
    have hi' : 2 * Surface.genus (K i) + (C.specialSet ∩ K i).ncard ≤ 2 := hi
    refine ⟨_, _, C.pair_mem_nodePairs k b, mem_range_self _, hb', by omega,
      (eq_of_subset_of_ncard_le hsub ?_ (hfin i)).symm⟩
    rw [ncard_pair hne]
    omega
  have : Nonempty C.carrier := ⟨x₀⟩
  choose! a b hab hbr haK hgen hsp using key
  -- branches and marks in the tails
  have hbT : ∀ i ∈ T, ∀ y ∈ K i, y ∈ C.branchSet → y = b i := fun i hi y hy hyb => by
    have h : y ∈ ({b i, C.mark i} : Set C.carrier) := hsp i hi ▸ ⟨.inl hyb, hy⟩
    refine h.resolve_right fun h => ?_
    obtain ⟨p, hp⟩ := hyb
    exact C.mark_ne_branch i p (h.symm.trans hp.symm)
  have hmT : ∀ i ∈ T, ∀ j, C.mark j ∈ K i → j = i := fun i hi j hj => by
    have h : C.mark j ∈ ({b i, C.mark i} : Set C.carrier) :=
      hsp i hi ▸ ⟨.inr (mem_range_self j), hj⟩
    refine C.injective_mark (h.resolve_left fun h => ?_)
    obtain ⟨p, hp⟩ := hbr i hi
    exact C.mark_ne_branch j p (h.trans hp.symm)
  have hbK : ∀ i ∈ T, b i ∈ K i := fun i hi =>
    (show b i ∈ C.specialSet ∩ K i from hsp i hi ▸ mem_insert _ _).2
  have hpart : ∀ i ∈ T, ∀ y, s(y, b i) ∈ C.nodePairs → y = a i := fun i hi y hy =>
    Sym2.congr_left.1 (C.eq_of_mem_nodePairs hy (hab i hi) (Sym2.mem_mk_right _ _)
      (Sym2.mem_mk_right _ _))
  have haT : ∀ i ∈ T, ∀ j ∈ T, a i ∉ K j := fun i hi j hj h => by
    have hij : a i = b j := hbT j hj _ h
      (C.mem_branchSet_iff_exists_pair.2 ⟨_, hab i hi, Sym2.mem_mk_left _ _⟩)
    have hji : b i = a j := hpart j hj _ (by rw [← hij, Sym2.eq_swap]; exact hab i hi)
    have hu := C.eq_univ_of_branch_mem ((hKc i).union (hKc j)) ⟨_, .inl (hmK i).2⟩ fun k β hk => by
      rcases hk with hk | hk
      · have h1 := hbT i hi _ hk (mem_range_self _)
        have h2 := C.pair_mem_nodePairs k β
        rw [h1] at h2
        rw [hpart i hi _ h2]
        exact .inr h
      · have h1 := hbT j hj _ hk (mem_range_self _)
        have h2 := C.pair_mem_nodePairs k β
        rw [h1] at h2
        rw [hpart j hj _ h2, ← hji]
        exact .inl (hbK i hi)
    exact (hu.symm.subset (mem_univ x₀)).elim (hx₀T i hi) (hx₀T j hj)
  -- the curve without the tails
  have hKU : IsClopen (⋃ i ∈ T, K i) := (toFinite T).isClopen_biUnion fun i _ => hKc i
  let V : Option T → TopologicalSpace.Opens C.carrier := fun v =>
    v.elim ⟨(⋃ i ∈ T, K i)ᶜ, hKU.compl.isOpen⟩ fun i => ⟨K i, (hKc i).isOpen⟩
  let X := V none
  have hX : ∀ y, y ∈ X ↔ ∀ i ∈ T, y ∉ K i := fun y => by
    change y ∈ (⋃ i ∈ T, K i)ᶜ ↔ _
    simp
  have : ∀ v, CompactSpace (V v) := fun v => by
    cases v
    · exact isCompact_iff_compactSpace.1 hKU.compl.isClosed.isCompact
    · exact isCompact_iff_compactSpace.1 (hKc _).isClosed.isCompact
  have : ∀ v, LocallyConnectedSpace (V v) := fun v => ChartedSpace.locallyConnectedSpace ℂ (V v)
  have : Nonempty X := ⟨⟨x₀, (hX _).2 hx₀T⟩⟩
  let P : Set (Sym2 X) := Sym2.map Subtype.val ⁻¹' C.nodePairs
  let mk : Fin n → X := fun i => if hi : i ∈ T then ⟨a i, (hX _).2 fun j hj => haT i hi j hj⟩ else
    ⟨C.mark i, (hX _).2 fun j hj h => hi (hmT j hj i h ▸ hj)⟩
  have hmkT : ∀ i ∈ T, (mk i : C.carrier) = a i := fun i hi => by simp only [mk, dif_pos hi]
  have hmk : ∀ i ∉ T, (mk i : C.carrier) = C.mark i := fun i hi => by simp only [mk, dif_neg hi]
  have hamark : ∀ i ∈ T, ∀ j, a i ≠ C.mark j := fun i hi j h => by
    obtain ⟨p, hp⟩ := C.mem_branchSet_iff_exists_pair.2 ⟨_, hab i hi, Sym2.mem_mk_left _ _⟩
    exact C.mark_ne_branch j p (h.symm.trans hp.symm)
  have hainj : ∀ i ∈ T, ∀ j ∈ T, a i = a j → i = j := fun i hi j hj h => by
    have h1 := C.eq_of_mem_nodePairs (hab i hi) (hab j hj) (Sym2.mem_mk_left _ _)
      (h ▸ Sym2.mem_mk_left _ _)
    rw [h, Sym2.congr_right] at h1
    have h2 : b i ∈ C.specialSet ∩ K j := ⟨.inl (hbr i hi), h1 ▸ hbK j hj⟩
    have h3 : K i = K j :=
      (connectedComponent_eq (hbK i hi)).trans (connectedComponent_eq h2.2).symm
    exact hmT j hj i (h3 ▸ (hmK i).2)
  have hpairs : C.nodePairs = Sym2.map Subtype.val '' P ∪ (fun i => s(a i, b i)) '' T := by
    have h : ∀ {x y}, s(x, y) ∈ C.nodePairs → y ∉ X → ∃ i ∈ T, s(a i, b i) = s(x, y) := by
      intro x y hxy hy
      obtain ⟨i, hi, hyi⟩ : ∃ i ∈ T, y ∈ K i := by simpa [hX] using hy
      obtain rfl := hbT i hi y hyi
        (C.mem_branchSet_iff_exists_pair.2 ⟨_, hxy, Sym2.mem_mk_right _ _⟩)
      exact ⟨i, hi, by rw [hpart i hi x hxy]⟩
    refine Subset.antisymm (fun z hz => ?_) (union_subset ?_ ?_)
    · induction z using Sym2.ind with
      | h x y =>
        by_cases hy : y ∈ X
        · by_cases hx : x ∈ X
          · exact .inl ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hz, rfl⟩
          · rw [Sym2.eq_swap] at hz ⊢
            exact .inr (h hz hx)
        · exact .inr (h hz hy)
    · rintro _ ⟨z, hz, rfl⟩
      exact hz
    · rintro _ ⟨i, hi, rfl⟩
      exact hab i hi
  have hmkP : ∀ i, ∀ z ∈ P, mk i ∉ z := fun i z hz hi => by
    have hi' : (mk i : C.carrier) ∈ Sym2.map Subtype.val z := Sym2.mem_map.2 ⟨_, hi, rfl⟩
    by_cases hT : i ∈ T
    · rw [hmkT i hT] at hi'
      have h1 := C.eq_of_mem_nodePairs hz (hab i hT) hi' (Sym2.mem_mk_left _ _)
      obtain ⟨y, -, hy⟩ := Sym2.mem_map.1 (h1.symm ▸ Sym2.mem_mk_right _ _ : b i ∈ _)
      exact (hX _).1 y.2 i hT (hy ▸ hbK i hT)
    · rw [hmk i hT] at hi'
      obtain ⟨p, hp⟩ := C.mem_branchSet_iff_exists_pair.2 ⟨_, hz, hi'⟩
      exact C.mark_ne_branch i p hp.symm
  obtain ⟨D, e, hP, hD⟩ := exists_stableNodalCurve g P
    ((finite_range _).preimage (Sym2.map.injective Subtype.val_injective).injOn)
    (fun z hz => by
      obtain ⟨k, hk⟩ := hz
      rw [← Sym2.isDiag_map Subtype.val_injective, ← hk, Sym2.mk_isDiag_iff]
      exact C.node_fst_ne_snd k)
    (fun z hz z' hz' x hx hx' => Sym2.map.injective Subtype.val_injective
      (C.eq_of_mem_nodePairs hz hz' (Sym2.mem_map.2 ⟨x, hx, rfl⟩) (Sym2.mem_map.2 ⟨x, hx', rfl⟩)))
    mk (fun i j h => by
      have h' := congrArg Subtype.val h
      by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
      · exact hainj i hi j hj (by rwa [hmkT i hi, hmkT j hj] at h')
      · exact absurd (by rwa [hmkT i hi, hmk j hj] at h') (hamark i hi j)
      · exact absurd (by rwa [hmk i hi, hmkT j hj, eq_comm] at h') (hamark j hj i)
      · exact C.injective_mark (by rwa [hmk i hi, hmk j hj] at h')) hmkP
    (fun F hF hFP => by
      have hex : ∀ y : C.carrier, y ∉ X → ∃ i ∈ T, y ∈ K i := fun y hy => by simpa [hX] using hy
      let r : C.carrier → X := fun y => if h : y ∈ X then ⟨y, h⟩ else mk (hex y h).choose
      have hr : ∀ i ∈ T, ∀ y ∈ K i, r y = mk i := fun i hi y hy => by
        have h : y ∉ X := fun h => (hX y).1 h i hi hy
        obtain ⟨h1, h2⟩ := (hex y h).choose_spec
        have h3 : K i = K (hex y h).choose :=
          (connectedComponent_eq hy).trans (connectedComponent_eq h2).symm
        simp only [r, dif_neg h]
        rw [hmT i hi (hex y h).choose (h3 ▸ (hmK _).2)]
      have hrX : ∀ y : X, r y = y := fun y => dif_pos y.2
      have hG : Continuous (F ∘ r) := by
        refine continuous_iff_continuousAt.2 fun y => ?_
        by_cases hy : y ∈ X
        · refine ContinuousWithinAt.continuousAt ?_ (X.isOpen.mem_nhds hy)
          refine (continuousWithinAt_iff_continuousAt_domRestrict _ hy).2 ?_
          exact hF.continuousAt.congr (Filter.Eventually.of_forall fun v => by
            rw [domRestrict_apply, comp_apply, hrX])
        · obtain ⟨i, hi, hyi⟩ := hex y hy
          exact (continuousAt_const (y := F (mk i))).congr (Filter.mem_of_superset
            ((hKc i).isOpen.mem_nhds hyi) fun v hv => congrArg F (hr i hi v hv).symm)
      have h := C.constant_of_eq_on_nodes hG fun k => by
        have hk : s((C.node k).1, (C.node k).2) ∈ C.nodePairs := ⟨k, rfl⟩
        rcases hpairs.subset hk with ⟨z, hz, hzk⟩ | ⟨i, hi, hik⟩
        · induction z using Sym2.ind with
          | h x y =>
            have hxy := hFP _ hz x (Sym2.mem_mk_left _ _) y (Sym2.mem_mk_right _ _)
            rcases Sym2.eq_iff.1 hzk with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [← h1, ← h2, comp_apply, comp_apply, hrX, hrX, hxy]
            · rw [← h1, ← h2, comp_apply, comp_apply, hrX, hrX, hxy]
        · have h1 : r (a i) = mk i := by rw [← hmkT i hi, hrX]
          have h2 : r (b i) = mk i := hr i hi _ (hbK i hi)
          rcases Sym2.eq_iff.1 hik with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · rw [← h3, ← h4, comp_apply, comp_apply, h1, h2]
          · rw [← h3, ← h4, comp_apply, comp_apply, h1, h2]
      intro x y
      have := h x y
      rwa [comp_apply, comp_apply, hrX, hrX] at this)
    (by
      have hb : Bijective fun p : Σ v, V v => (p.2 : C.carrier) := by
        refine ⟨?_, fun y => ?_⟩
        · rintro ⟨_ | i, x, hx⟩ ⟨_ | j, y, hy⟩ hxy
          all_goals obtain rfl : x = y := hxy
          · rfl
          · exact absurd hy ((hX x).1 hx j j.2)
          · exact absurd hx ((hX x).1 hy i i.2)
          · have h : K i = K j := (connectedComponent_eq hx).trans (connectedComponent_eq hy).symm
            obtain rfl : i = j := Subtype.ext (hmT j j.2 i (h ▸ (hmK i).2))
            rfl
        · by_cases hy : y ∈ X
          · exact ⟨⟨none, y, hy⟩, rfl⟩
          · obtain ⟨i, hi, hyi⟩ : ∃ i ∈ T, y ∈ K i := by simpa [hX] using hy
            exact ⟨⟨some ⟨i, hi⟩, y, hyi⟩, rfl⟩
      obtain ⟨hsum, hcc⟩ := sum_genus_and_card_of_partition
        (fun v => (V v).isOpen.isOpenEmbedding_subtypeVal) hb
      have hV : ∀ i : T, (∑ᶠ L : ConnectedComponents (V (some i)),
          Surface.genus {x // ConnectedComponents.mk x = L}) = 0 ∧
            Nat.card (ConnectedComponents (V (some i))) = 1 := fun i =>
        haveI : ConnectedSpace (V (some i)) := Subtype.connectedSpace isConnected_connectedComponent
        ⟨sum_genus_of_connected.1.trans (hgen i i.2), sum_genus_of_connected.2⟩
      have hsum' : (∑ᶠ L : ConnectedComponents C.carrier,
          Surface.genus {x // ConnectedComponents.mk x = L}) =
            (∑ᶠ L : ConnectedComponents X, Surface.genus {x // ConnectedComponents.mk x = L}) + 0 :=
        hsum.trans ((Fintype.sum_option _).trans (congrArg₂ (· + ·) rfl
          (Finset.sum_eq_zero fun i _ => (hV i).1)))
      have hcc' : Nat.card (ConnectedComponents C.carrier) =
          Nat.card (ConnectedComponents X) + ∑ _ : T, 1 :=
        hcc.trans ((Fintype.sum_option _).trans (congrArg₂ (· + ·) rfl
          (Finset.sum_congr rfl fun i _ => (hV i).2)))
      have hn : C.nodes = P.ncard + Fintype.card T := by
        rw [← C.ncard_nodePairs_eq, hpairs, ncard_union_eq ?_ ((finite_range _).subset
          (hpairs ▸ subset_union_left)) (toFinite _), ncard_image_of_injective _
            (Sym2.map.injective Subtype.val_injective), InjOn.ncard_image, ← Nat.card_coe_set_eq T,
          Nat.card_eq_fintype_card]
        · intro i hi j hj hij
          rcases Sym2.eq_iff.1 hij with ⟨h, -⟩ | ⟨h, -⟩
          exacts [hainj i hi j hj h, absurd (h ▸ hbK j hj) (haT i hi j hj)]
        · refine disjoint_left.2 ?_
          rintro _ ⟨z, hz, rfl⟩ ⟨i, hi, h⟩
          have hbz : b i ∈ Sym2.map Subtype.val z := h ▸ Sym2.mem_mk_right (a i) (b i)
          obtain ⟨y, -, hy⟩ := Sym2.mem_map.1 hbz
          exact (hX _).1 y.2 i hi (hy ▸ hbK i hi)
      rw [hsum', hcc', hn] at hgenus
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hgenus
      omega)
    (fun x => by
      have hXe := X.isOpen.isOpenEmbedding_subtypeVal
      have hx : 2 < 2 * Surface.genus (connectedComponent x.1) +
          (C.specialSet ∩ connectedComponent x.1).ncard := by
        by_contra! h
        obtain ⟨i, hi⟩ := hm _ h
        have hi' : K i = connectedComponent x.1 := (connectedComponent_eq hi).symm
        refine (hX _).1 x.2 i ?_ (hi' ▸ mem_connectedComponent)
        change 2 * Surface.genus (K i) + (C.specialSet ∩ K i).ncard ≤ 2
        rwa [hi']
      have hrange : IsClosed (range (Subtype.val : X → C.carrier)) := by
        rw [Subtype.range_val]
        exact hKU.compl.isClosed
      rw [← image_connectedComponent_eq hXe hrange,
        genus_eq_of_homeomorph (hXe.isEmbedding.homeomorphImage _).symm] at hx
      refine Nat.lt_of_lt_of_le hx (Nat.add_le_add_left ?_ _)
      rw [← ncard_image_of_injective _ (Subtype.val_injective (p := (· ∈ X)))]
      have hPfin : {y | ∃ z ∈ P, y ∈ z}.Finite := by
        refine (C.finite_specialSet.preimage Subtype.val_injective.injOn).subset ?_
        rintro y ⟨z, hz, hy⟩
        exact .inl (C.mem_branchSet_iff_exists_pair.2 ⟨_, hz, Sym2.mem_map.2 ⟨y, hy, rfl⟩⟩)
      refine ncard_le_ncard ?_ ((((finite_range mk).union hPfin).inter_of_left _).image _)
      rintro _ ⟨hy, y, hyx, rfl⟩
      refine ⟨y, ⟨?_, hyx⟩, rfl⟩
      rcases hy with hy | ⟨j, hj⟩
      · obtain ⟨z, hz, hyz⟩ := C.mem_branchSet_iff_exists_pair.1 hy
        rcases hpairs.subset hz with ⟨w, hw, rfl⟩ | ⟨i, hi, rfl⟩
        · obtain ⟨y', hy', h⟩ := Sym2.mem_map.1 hyz
          exact .inr ⟨w, hw, Subtype.ext h ▸ hy'⟩
        · rcases Sym2.mem_iff.1 hyz with h | h
          · exact .inl ⟨i, Subtype.ext ((hmkT i hi).trans h.symm)⟩
          · exact absurd (h ▸ hbK i hi) ((hX _).1 y.2 i hi)
      · have hjT : j ∉ T := fun hjT => (hX _).1 y.2 j hjT (hj ▸ (hmK j).2)
        exact .inl ⟨j, Subtype.ext ((hmk j hjT).trans hj)⟩)
  refine ⟨D, Subtype.val ∘ e.toEquiv.symm, T, b, ?_⟩
  have hc : ∀ i, (Subtype.val ∘ e.toEquiv.symm) (D.mark i) = (mk i : C.carrier) := fun i => by
    rw [hD, comp_apply, e.toEquiv.symm_apply_apply]
  refine ⟨?_, ?_, ?_, fun i hi => hgen i hi, fun i hi => hsp i hi, fun i hi => by rw [hc, hmk i hi],
    ?_⟩
  · exact ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero).comp
      e.mdifferentiable_invFun
  · exact X.isOpen.isOpenEmbedding_subtypeVal.comp (biholHomeomorph e).symm.isOpenEmbedding
  · rw [range_comp, e.toEquiv.symm.surjective.range_eq, image_univ, Subtype.range_val]
    exact compl_compl _
  · rw [hpairs, ← hP, ← image_comp]
    congr 1
    · refine image_congr' fun z => ?_
      rw [comp_apply, Sym2.map_map]
      simp [comp_def]
    · exact image_congr fun i hi => by rw [hc, hmkT i hi]

end NodalCurve

end StableMappingClass.Moduli
