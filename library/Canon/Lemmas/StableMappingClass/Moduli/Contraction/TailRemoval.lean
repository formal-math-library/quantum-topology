/-
Removing attached spheres from nodal curves.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.MarkedTails

/-!
# Removing attached spheres

A stable curve with marked spheres attached stays one when some of the spheres are removed and their
marks are moved to the curve.  This happens when further marks are forgotten one after the other.

## Main results

* `StableMappingClass.Moduli.NodalCurve.IsTailed.exists_mem_connectedComponent`: the unstable
  components are the attached spheres.
* `StableMappingClass.Moduli.NodalCurve.IsTailed.exists_restrict`: some spheres are removed.
* `StableMappingClass.Moduli.NodalCurve.IsTailed.exists_of_isStabilisationMap`: forgetting a mark.
-/

open Set Function Topology
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli.NodalCurve

variable {g n : ℕ} {B : NodalCurve n} {C : StableNodalCurve g n} {c : C.carrier → B.carrier}
  {T : Set (Fin n)} {b : Fin n → B.carrier}

/-- A biholomorphism that carries nodes to nodes carries branches to branches. -/
theorem apply_mem_branchSet_iff {m : ℕ} {E : StableNodalCurve g m}
    {e : RiemannSurface.Biholomorph B.carrier E.carrier}
    (he : Sym2.map e.toEquiv '' B.nodePairs = E.nodePairs) {y : B.carrier} :
    e.toEquiv y ∈ E.branchSet ↔ y ∈ B.branchSet := by
  rw [mem_branchSet_iff, B.mem_branchSet_iff_exists_pair, ← he]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, hy⟩
    obtain ⟨y', hy', h⟩ := Sym2.mem_map.1 hy
    exact ⟨z, hz, e.toEquiv.injective h ▸ hy'⟩
  · rintro ⟨z, hz, hy⟩
    exact ⟨_, mem_image_of_mem _ hz, Sym2.mem_map.2 ⟨y, hy, rfl⟩⟩

namespace IsTailed

/-- A sphere is attached at a node. -/
theorem pair_mem (h : B.IsTailed C c T b) {k : Fin n} (hk : k ∈ T) :
    s(c (C.mark k), b k) ∈ B.nodePairs :=
  h.nodePairs_eq.superset (.inr (mem_image_of_mem _ hk))

/-- The nodes of the stable curve are nodes. -/
theorem map_mem (h : B.IsTailed C c T b) {z : Sym2 C.carrier} (hz : z ∈ C.nodePairs) :
    Sym2.map c z ∈ B.nodePairs :=
  h.nodePairs_eq.superset (.inl (mem_image_of_mem _ hz))

/-- A sphere is attached at a branch of a node. -/
theorem mem_branchSet (h : B.IsTailed C c T b) {k : Fin n} (hk : k ∈ T) : b k ∈ B.branchSet :=
  B.mem_branchSet_iff_exists_pair.2 ⟨_, h.pair_mem hk, Sym2.mem_mk_right _ _⟩

/-- The attached spheres have only their own marks. -/
theorem eq_of_mark_mem (h : B.IsTailed C c T b) {k l : Fin n} (hk : k ∈ T)
    (hl : B.mark l ∈ connectedComponent (B.mark k)) : l = k := by
  have h1 : B.mark l ∈ ({b k, B.mark k} : Set B.carrier) :=
    h.special_eq k hk ▸ ⟨.inr (mem_range_self l), hl⟩
  refine B.injective_mark (h1.resolve_left fun h2 => ?_)
  obtain ⟨p, hp⟩ := h.mem_branchSet hk
  exact B.mark_ne_branch l p (h2.trans hp.symm)

/-- The attached spheres have only one branch. -/
theorem eq_of_mem_branchSet (h : B.IsTailed C c T b) {k : Fin n} (hk : k ∈ T) {y : B.carrier}
    (hy : y ∈ B.branchSet) (hyk : y ∈ connectedComponent (B.mark k)) : y = b k := by
  have h1 : y ∈ ({b k, B.mark k} : Set B.carrier) := h.special_eq k hk ▸ ⟨.inl hy, hyk⟩
  refine h1.resolve_right fun h2 => ?_
  obtain ⟨p, hp⟩ := hy
  exact B.mark_ne_branch k p (h2.symm.trans hp.symm)

/-- The curve and the attached spheres are disjoint. -/
theorem apply_notMem (h : B.IsTailed C c T b) {k : Fin n} (hk : k ∈ T) (y : C.carrier) :
    c y ∉ connectedComponent (B.mark k) := fun hy =>
  h.compl_range_eq.superset (mem_iUnion₂.2 ⟨k, hk, hy⟩) (mem_range_self y)

/-- **Unstable components are attached spheres.** -/
theorem exists_mem_connectedComponent (h : B.IsTailed C c T b) {x : B.carrier}
    (hx : 2 * Surface.genus (connectedComponent x) +
      (B.specialSet ∩ connectedComponent x).ncard ≤ 2) :
    ∃ k ∈ T, x ∈ connectedComponent (B.mark k) := by
  by_contra! hT
  obtain ⟨y, rfl⟩ : x ∈ range c := by
    by_contra hc
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (h.compl_range_eq.subset hc)
    exact hT k hk hxk
  have hr : IsClosed (range c) := by
    rw [← isOpen_compl_iff, h.compl_range_eq]
    have := ChartedSpace.locallyConnectedSpace ℂ B.carrier
    exact isOpen_biUnion fun _ _ => isOpen_connectedComponent
  rw [← image_connectedComponent_eq h.isOpenEmbedding hr, genus_eq_of_homeomorph
    (h.isOpenEmbedding.isEmbedding.homeomorphImage _).symm] at hx
  have h1 := three_le_genus_add_ncard C y
  have h2 : ((range C.mark ∪ C.branchSet) ∩ connectedComponent y).ncard ≤
      (B.specialSet ∩ c '' connectedComponent y).ncard := by
    rw [← ncard_image_of_injective _ h.isOpenEmbedding.injective]
    refine ncard_le_ncard ?_ (B.finite_specialSet.inter_of_left _)
    rintro _ ⟨z, ⟨⟨k, rfl⟩ | hz, hzy⟩, rfl⟩
    · refine ⟨?_, mem_image_of_mem _ hzy⟩
      by_cases hk : k ∈ T
      · exact .inl (B.mem_branchSet_iff_exists_pair.2 ⟨_, h.pair_mem hk, Sym2.mem_mk_left _ _⟩)
      · exact .inr ⟨k, h.mark_eq k hk⟩
    · obtain ⟨w, hw, hzw⟩ := mem_branchSet_iff.1 hz
      exact ⟨.inl (B.mem_branchSet_iff_exists_pair.2 ⟨_, h.map_mem hw, Sym2.mem_map.2
        ⟨z, hzw, rfl⟩⟩), mem_image_of_mem _ hzy⟩
  omega

/-- **A stable curve has no attached spheres.** -/
theorem exists_isNodalIso (h : B.IsTailed C c T b) {E : StableNodalCurve g n}
    {e : RiemannSurface.Biholomorph B.carrier E.carrier}
    (he : Sym2.map e.toEquiv '' B.nodePairs = E.nodePairs)
    (hem : ∀ k, e.toEquiv (B.mark k) = E.mark k) :
    T = ∅ ∧ ∃ f, IsNodalIso C E f ∧ f.toEquiv = e.toEquiv ∘ c := by
  obtain rfl : T = ∅ := eq_empty_of_forall_notMem fun k hk => by
    have h1 := three_le_genus_add_ncard E (e.toEquiv (B.mark k))
    have h2 : e.toEquiv '' connectedComponent (B.mark k) =
        connectedComponent (e.toEquiv (B.mark k)) :=
      image_connectedComponent_eq (biholHomeomorph e).isOpenEmbedding
        (biholHomeomorph e).isClosedEmbedding.isClosed_range _
    have h3 : Surface.genus (e.toEquiv '' connectedComponent (B.mark k)) = 0 :=
      (genus_eq_of_homeomorph ((biholHomeomorph e).isEmbedding.homeomorphImage _).symm).trans
        (h.genus_eq_zero k hk)
    have h4 : (range E.mark ∪ E.branchSet) ∩ e.toEquiv '' connectedComponent (B.mark k) ⊆
        e.toEquiv '' {b k, B.mark k} := by
      rintro _ ⟨hy, y, hyk, rfl⟩
      rw [← h.special_eq k hk]
      refine mem_image_of_mem _ ⟨hy.symm.imp (apply_mem_branchSet_iff he).1 ?_, hyk⟩
      exact fun ⟨l, hl⟩ => ⟨l, e.toEquiv.injective ((hem l).trans hl)⟩
    have h5 := (ncard_le_ncard h4 (toFinite _)).trans ((ncard_image_le (toFinite _)).trans
      (ncard_insert_le _ _))
    rw [ncard_singleton] at h5
    rw [← h2, h3] at h1
    omega
  have hs : Surjective c := range_eq_univ.1 (by simpa using h.compl_range_eq)
  obtain ⟨f, hf⟩ := exists_biholomorph_of_bijective (e.mdifferentiable_toFun.comp h.mdifferentiable)
    ((biholHomeomorph e).isOpenEmbedding.comp h.isOpenEmbedding)
    ⟨e.toEquiv.injective.comp h.isOpenEmbedding.injective, e.toEquiv.surjective.comp hs⟩
  refine ⟨rfl, f, ⟨?_, fun k => ?_⟩, hf⟩
  · rw [← he, h.nodePairs_eq, image_empty, union_empty, ← image_comp, hf]
    exact image_congr' fun z => (Sym2.map_map _).symm
  · rw [hf, ← hem, h.mark_eq k (notMem_empty k)]
    rfl

variable {B' : NodalCurve n} {u : B'.carrier → B.carrier} {S : Set (Fin n)}

/-- **Some attached spheres can be removed.** -/
theorem exists_restrict (h : B.IsTailed C c T b) (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u)
    (hu' : IsOpenEmbedding u) (hS : S ⊆ T)
    (hr : (range u)ᶜ = ⋃ k ∈ S, connectedComponent (B.mark k))
    (hn : Sym2.map u '' B'.nodePairs = {z ∈ B.nodePairs | ∀ p ∈ z, p ∈ range u})
    (hm : ∀ k ∉ S, u (B'.mark k) = B.mark k) (hmS : ∀ k ∈ S, u (B'.mark k) = c (C.mark k)) :
    ∃ c' b', B'.IsTailed C c' (T \ S) b' ∧ u ∘ c' = c := by
  have hcu : ∀ y, c y ∈ range u := fun y => by
    by_contra hy
    obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 (hr.subset hy)
    exact h.apply_notMem (hS hk) y hyk
  have hK : ∀ k ∈ T \ S, connectedComponent (B.mark k) ⊆ range u := fun k hk y hy => by
    by_contra hyu
    obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 (hr.subset hyu)
    have h1 := (connectedComponent_eq hy).trans (connectedComponent_eq hyl).symm
    exact hk.2 (h.eq_of_mark_mem (hS hl) (h1 ▸ mem_connectedComponent) ▸ hl)
  obtain ⟨y₀⟩ := nonempty_carrier C
  have : Nonempty B'.carrier := ⟨(hcu y₀).choose⟩
  have huc : ∀ y, u (invFun u (c y)) = c y := fun y => invFun_eq (hcu y)
  have hbK : ∀ k ∈ T, b k ∈ connectedComponent (B.mark k) := fun k hk =>
    (h.special_eq k hk ▸ mem_insert _ _ : b k ∈ B.specialSet ∩ _).2
  have hub : ∀ k ∈ T \ S, u (invFun u (b k)) = b k := fun k hk =>
    invFun_eq (hK k hk (hbK k hk.1))
  have hrc : IsClosed (range u) := by
    rw [← isOpen_compl_iff, hr]
    have := ChartedSpace.locallyConnectedSpace ℂ B.carrier
    exact isOpen_biUnion fun _ _ => isOpen_connectedComponent
  have hcomp : ∀ k ∈ T \ S, u '' connectedComponent (B'.mark k) = connectedComponent (B.mark k) :=
    fun k hk => by rw [image_connectedComponent_eq hu' hrc, hm k hk.2]
  have hnode : ∀ z, z ∈ B'.nodePairs ↔ Sym2.map u z ∈ B.nodePairs := fun z => by
    rw [← (Sym2.map.injective hu'.injective).mem_set_image, hn]
    exact and_iff_left fun p hp => by
      obtain ⟨q, -, rfl⟩ := Sym2.mem_map.1 hp
      exact mem_range_self q
  refine ⟨invFun u ∘ c, invFun u ∘ b, ⟨fun y => ?_, ?_, ?_, fun k hk => ?_, fun k hk => ?_,
    fun k hk => ?_, ?_⟩, funext huc⟩
  · exact ((mdifferentiableOn_invFun hu hu' _ (hcu y)).mdifferentiableAt
      (hu'.isOpen_range.mem_nhds (hcu y))).comp y (h.mdifferentiable y)
  · refine .of_comp _ hu' ?_
    rw [show u ∘ invFun u ∘ c = c from funext huc]
    exact h.isOpenEmbedding
  · ext x
    rw [mem_iUnion₂, ← not_iff_not, mem_compl_iff, not_not]
    constructor
    · rintro ⟨y, rfl⟩ ⟨k, hk, hy⟩
      exact h.apply_notMem hk.1 y (hcomp k hk ▸ ⟨_, hy, huc y⟩)
    · intro hx
      by_contra hxc
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (h.compl_range_eq.subset
        (fun ⟨y, hy⟩ => hxc ⟨y, hu'.injective ((huc y).trans hy)⟩ : u x ∈ (range c)ᶜ))
      have hkS : k ∉ S := fun hkS =>
        hr.superset (mem_iUnion₂.2 ⟨k, hkS, hxk⟩) (mem_range_self x)
      rw [← hcomp k ⟨hk, hkS⟩, hu'.injective.mem_set_image] at hxk
      exact hx ⟨k, ⟨hk, hkS⟩, hxk⟩
  · rw [← h.genus_eq_zero k hk.1, ← hcomp k hk]
    exact genus_eq_of_homeomorph (hu'.isEmbedding.homeomorphImage _)
  · refine hu'.injective.image_injective ?_
    rw [image_inter hu'.injective, hcomp k hk, image_pair, comp_apply, hub k hk, hm k hk.2,
      ← h.special_eq k hk.1]
    ext y
    refine and_congr_left fun hy => ⟨?_, ?_⟩
    · rintro ⟨x, hx | ⟨l, rfl⟩, rfl⟩
      · obtain ⟨z, hz, hxz⟩ := B'.mem_branchSet_iff_exists_pair.1 hx
        exact .inl (B.mem_branchSet_iff_exists_pair.2
          ⟨_, (hnode z).1 hz, Sym2.mem_map.2 ⟨x, hxz, rfl⟩⟩)
      · by_cases hl : l ∈ S
        · exact absurd (hmS l hl ▸ hy) (h.apply_notMem hk.1 _)
        · exact .inr ⟨l, (hm l hl).symm⟩
    · rintro (hyb | ⟨l, rfl⟩)
      · obtain rfl := h.eq_of_mem_branchSet hk.1 hyb hy
        refine ⟨_, .inl (B'.mem_branchSet_iff_exists_pair.2 ⟨s(invFun u (c (C.mark k)),
          invFun u (b k)), (hnode _).2 ?_, Sym2.mem_mk_right _ _⟩), hub k hk⟩
        rw [Sym2.map_mk, huc, hub k hk]
        exact h.pair_mem hk.1
      · obtain rfl := h.eq_of_mark_mem hk.1 hy
        exact ⟨_, .inr (mem_range_self l), hm l hk.2⟩
  · refine hu'.injective (Eq.trans ?_ (huc _).symm)
    by_cases hkS : k ∈ S
    · exact hmS k hkS
    · exact (hm k hkS).trans (h.mark_eq k fun hkT => hk ⟨hkT, hkS⟩)
  · have hmap : ∀ w, Sym2.map u (Sym2.map (invFun u ∘ c) w) = Sym2.map c w := fun w => by
      rw [Sym2.map_map, (funext huc : u ∘ invFun u ∘ c = c)]
    refine Subset.antisymm (fun z hz => ?_) (union_subset ?_ ?_)
    · rcases h.nodePairs_eq.subset ((hnode z).1 hz) with ⟨w, hw, hwz⟩ | ⟨k, hk, hkz⟩
      · exact .inl ⟨w, hw, Sym2.map.injective hu'.injective ((hmap w).trans hwz)⟩
      · have hkS : k ∉ S := fun hkS => by
          obtain ⟨x, -, hx⟩ := Sym2.mem_map.1 (hkz ▸ Sym2.mem_mk_right _ _ : b k ∈ Sym2.map u z)
          exact hr.superset (mem_iUnion₂.2 ⟨k, hkS, hbK k hk⟩) ⟨x, hx⟩
        refine .inr ⟨k, ⟨hk, hkS⟩, Sym2.map.injective hu'.injective (Eq.trans ?_ hkz)⟩
        simp only [Sym2.map_mk, comp_apply, huc, hub k ⟨hk, hkS⟩]
    · rintro _ ⟨w, hw, rfl⟩
      exact (hnode _).2 ((hmap w).symm ▸ h.map_mem hw)
    · rintro _ ⟨k, hk, rfl⟩
      refine (hnode _).2 ?_
      simp only [Sym2.map_mk, comp_apply, huc, hub k hk]
      exact h.pair_mem hk.1

/-- **Forgetting the last mark.**  Let a stable curve be, with its first marks only, the curve `C`
with spheres attached.  Then so is its stabilisation without the last mark, with fewer spheres. -/
theorem exists_of_isStabilisationMap {m : ℕ} (h : B.IsTailed C c T b) (hnm : n ≤ m)
    {E : StableNodalCurve g (m + 1)} {E' : StableNodalCurve g m} {i : E'.carrier → E.carrier}
    (hi : IsStabilisationMap E E' i) {e : RiemannSurface.Biholomorph B.carrier E.carrier}
    (he : Sym2.map e.toEquiv '' B.nodePairs = E.nodePairs)
    (hem : ∀ k, e.toEquiv (B.mark k) = E.mark (Fin.castLE hnm k).castSucc) :
    ∃ (B' : NodalCurve n) (e' : RiemannSurface.Biholomorph B'.carrier E'.carrier) (S : Set (Fin n))
      (c' : C.carrier → B'.carrier) (b' : Fin n → B'.carrier),
      Sym2.map e'.toEquiv '' B'.nodePairs = E'.nodePairs ∧
        (∀ k, e'.toEquiv (B'.mark k) = E'.mark (Fin.castLE hnm k)) ∧ B'.IsTailed C c' (T \ S) b' ∧
          i ∘ e'.toEquiv ∘ c' = e.toEquiv ∘ c := by
  let B' : NodalCurve n :=
    { toNodalCurve E' with
      mark := fun k => E'.mark (Fin.castLE hnm k)
      injective_mark := E'.injective_mark.comp (Fin.castLE_injective hnm)
      mark_ne_branch := fun k => E'.mark_ne_branch _ }
  let u : B'.carrier → B.carrier := e.toEquiv.symm ∘ i
  have hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u := e.mdifferentiable_invFun.comp hi.1
  have hu' : IsOpenEmbedding u := (biholHomeomorph e).symm.isOpenEmbedding.comp hi.2.1
  have hE : B.nodePairs = Sym2.map e.toEquiv.symm '' E.nodePairs := by
    rw [← he, ← image_comp]
    exact (image_id _).symm.trans (image_congr' fun z => by induction z; simp)
  suffices ∃ S ⊆ T, (range u)ᶜ = ⋃ k ∈ S, connectedComponent (B.mark k) ∧
      Sym2.map u '' B'.nodePairs = {z ∈ B.nodePairs | ∀ p ∈ z, p ∈ range u} ∧
        (∀ k ∉ S, u (B'.mark k) = B.mark k) ∧ ∀ k ∈ S, u (B'.mark k) = c (C.mark k) by
    obtain ⟨S, hS, hr, hn, hm, hmS⟩ := this
    obtain ⟨c', b', h', hc⟩ := h.exists_restrict hu hu' hS hr hn hm hmS
    exact ⟨B', biholRefl _, S, c', b', (congrArg (· '' _) Sym2.map_id).trans (image_id _),
      fun k => rfl, h', funext fun y => e.toEquiv.symm_apply_eq.1 (congrFun hc y)⟩
  have hup : Sym2.map u '' B'.nodePairs =
      Sym2.map e.toEquiv.symm '' (Sym2.map i '' E'.nodePairs) := by
    rw [← image_comp]
    exact image_congr' fun z => (Sym2.map_map _).symm
  obtain ⟨-, -, ⟨hs, hn, hm⟩ | ⟨P, hP, hg, hc, hr, hn, hm⟩⟩ := hi
  · have hs' : Surjective u := e.toEquiv.symm.surjective.comp hs
    refine ⟨∅, empty_subset _, ?_, ?_, fun k _ => ?_, fun k hk => hk.elim⟩
    · simp [hs'.range_eq]
    · rw [hup, ← hn, ← hE]
      simp [hs'.range_eq]
    · exact e.toEquiv.symm_apply_eq.2 ((hm _).symm.trans (hem k).symm)
  -- the contracted component is an attached sphere
  obtain ⟨x₀, hx₀⟩ := e.toEquiv.surjective (E.mark (Fin.last m))
  have hcomp : e.toEquiv '' connectedComponent x₀ = P := by
    rw [hP, ← hx₀]
    exact image_connectedComponent_eq (biholHomeomorph e).isOpenEmbedding
      (biholHomeomorph e).isClosedEmbedding.isClosed_range _
  obtain ⟨k₀, hk₀, hxk⟩ := h.exists_mem_connectedComponent (x := x₀) <| by
    have h1 : Surface.genus (connectedComponent x₀) = 0 := by
      rw [← hg, ← hP, ← hcomp]
      exact genus_eq_of_homeomorph ((biholHomeomorph e).isEmbedding.homeomorphImage _)
    have h2 : (B.specialSet ∩ connectedComponent x₀).ncard ≤
        (((range E.mark ∪ E.branchSet) ∩ P) \ {E.mark (Fin.last m)}).ncard := by
      rw [← ncard_image_of_injective _ e.toEquiv.injective]
      refine ncard_le_ncard ?_ (finite_of_ncard_ne_zero (by omega)).sdiff
      rintro _ ⟨y, ⟨hy | ⟨k, rfl⟩, hyx⟩, rfl⟩
      · have hy' := (apply_mem_branchSet_iff he).2 hy
        exact ⟨⟨.inr hy', hcomp ▸ mem_image_of_mem _ hyx⟩,
          fun h => mark_notMem_branchSet E _ (h ▸ hy')⟩
      · refine ⟨⟨.inl ⟨_, (hem k).symm⟩, hcomp ▸ mem_image_of_mem _ hyx⟩, fun h => ?_⟩
        exact (Fin.castSucc_lt_last _).ne (E.injective_mark ((hem k).symm.trans h))
    have h3 : E.mark (Fin.last m) ∈ (range E.mark ∪ E.branchSet) ∩ P :=
      ⟨.inl (mem_range_self _), hP ▸ mem_connectedComponent⟩
    rw [ncard_sdiff_singleton_of_mem h3, hc] at h2
    omega
  have hK : ∀ y, e.toEquiv y ∈ P ↔ y ∈ connectedComponent (B.mark k₀) := fun y => by
    rw [← hcomp, e.toEquiv.injective.mem_set_image, connectedComponent_eq hxk]
  have hur : ∀ y, y ∈ range u ↔ y ∉ connectedComponent (B.mark k₀) := fun y => by
    rw [← hK, ← mem_compl_iff, ← hr, range_comp]
    exact e.toEquiv.symm.image_eq_preimage_symm _ ▸ Iff.rfl
  have h0 : ∀ a p, p ∈ P → s(a, p) ∈ E.nodePairs → p = e.toEquiv (b k₀) := fun a p hp hap => by
    obtain ⟨y, rfl⟩ := e.toEquiv.surjective p
    rw [h.eq_of_mem_branchSet hk₀ ((apply_mem_branchSet_iff he).1
      (mem_branchSet_iff.2 ⟨_, hap, Sym2.mem_mk_right _ _⟩)) ((hK y).1 hp)]
  refine ⟨{k₀}, singleton_subset_iff.2 hk₀, ?_, ?_, fun k hk => ?_, fun k hk => ?_⟩
  · ext y
    rw [mem_compl_iff, hur, not_not, biUnion_singleton]
  · rw [hup, hn]
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨w, ⟨hw, hwP⟩ | ⟨a, a', p, q, hp, hq, hpq, -, -, hap, haq, -⟩, rfl⟩
      · refine ⟨hE ▸ mem_image_of_mem _ hw, fun p hp => ?_⟩
        obtain ⟨q, hq, rfl⟩ := Sym2.mem_map.1 hp
        rw [hur, ← hK, e.toEquiv.apply_symm_apply]
        exact hwP q hq
      · exact absurd ((h0 a p hp hap).trans (h0 a' q hq haq).symm) hpq
    · obtain ⟨w, hw, rfl⟩ := hE.subset hz.1
      refine ⟨w, .inl ⟨hw, fun p hp hpP => ?_⟩, rfl⟩
      refine (hur _).1 (hz.2 _ (Sym2.mem_map.2 ⟨p, hp, rfl⟩)) ((hK _).1 ?_)
      rwa [e.toEquiv.apply_symm_apply]
  · rcases hm (Fin.castLE hnm k) with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact e.toEquiv.symm_apply_eq.2 (h1.trans (hem k).symm)
    · rw [← hem, hK] at h1
      exact absurd (h.eq_of_mark_mem hk₀ h1) hk
  · obtain rfl := mem_singleton_iff.1 hk
    rcases hm (Fin.castLE hnm k) with ⟨h1, -⟩ | ⟨-, p, hp, h1⟩
    · rw [← hem, hK] at h1
      exact absurd mem_connectedComponent h1
    · rw [h0 _ p hp h1] at h1
      have h2 : s(u (B'.mark k), b k) ∈ B.nodePairs := hE ▸ ⟨_, h1, by simp [u, B']⟩
      exact Sym2.congr_left.1 (B.eq_of_mem_nodePairs h2 (h.pair_mem hk₀) (Sym2.mem_mk_right _ _)
        (Sym2.mem_mk_right _ _))

end IsTailed

end StableMappingClass.Moduli.NodalCurve
