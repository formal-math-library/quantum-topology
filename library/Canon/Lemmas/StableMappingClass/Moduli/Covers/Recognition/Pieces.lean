/-
The regions of a following curve over the discs of a cover.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Recognition.Sites

/-!
# The regions over the discs

A curve following a cover has one region for each critical point, node and mark.  The region of a
node is a connected piece or two pieces meeting in a node of the curve.  The regions are disjoint,
a lift lands in a region only from the disc of that region, and every point is in a region over
the disc of values or is a lift from outside the discs of radius `3/2`.

## Main definitions

* `StableMappingClass.Moduli.CoverDiscs.siteRegion`,
  `StableMappingClass.Moduli.CoverDiscs.siteDiscs`,
  `StableMappingClass.Moduli.CoverDiscs.sitePart`: the regions, their discs, and their parts over
  the discs of values.

## Main results

* `StableMappingClass.Moduli.CoverDiscs.Follows.neck_cases`,
  `StableMappingClass.Moduli.CoverDiscs.Follows.isPiece_cap`.
* `StableMappingClass.Moduli.CoverDiscs.Follows.disjoint_siteRegion`,
  `StableMappingClass.Moduli.CoverDiscs.Follows.mem_siteDiscs_of_mem_siteRegion`,
  `StableMappingClass.Moduli.CoverDiscs.Follows.mem_sitePart_or_lift`.
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)

/-- The two sites of a node. -/
def nodeSites (k : Fin C.nodes) : Set ((Fin C.nodes × Bool) ⊕ Fin n) :=
  range fun b => .inl (k, b)

/-- The value at the centre of a critical point, node or mark. -/
def siteValue (f : C.carrier → ℂ) : Fin F.crit ⊕ Fin C.nodes ⊕ Fin n → ℂ
  | .inl j => f (F.center (.inl (.inl j)))
  | .inr (.inl k) => f (F.center (.inl (.inr (k, false))))
  | .inr (.inr i) => f (F.center (.inr i))

/-- The radius of the disc of values of a critical point, node or mark. -/
def siteScale (r : ℂ) : Fin F.crit ⊕ Fin C.nodes ⊕ Fin n → ℝ
  | .inl _ => 4 * ‖r‖ ^ 2
  | .inr _ => 2 * ‖r‖

/-- The discs of a critical point, node or mark. -/
def siteDiscs : Fin F.crit ⊕ Fin C.nodes ⊕ Fin n → Set (Cut F.crit C.nodes ⊕ Fin n)
  | .inl j => {.inl (.inl j)}
  | .inr (.inl k) => Sum.map Sum.inr id '' nodeSites k
  | .inr (.inr i) => {.inr i}

/-- The region of a critical point, node or mark. -/
def siteRegion (R η : ℝ) {D : StableNodalCurve g n} (h : C.carrier → D.carrier)
    (neck : Fin C.nodes → Set D.carrier) (cap : Fin n → Set D.carrier) :
    Fin F.crit ⊕ Fin C.nodes ⊕ Fin n → Set D.carrier
  | .inl j => h '' F.disc (.inl (.inl j)) ((2 + R) / 2)
  | .inr (.inl k) => F.region R η h (nodeSites k) (neck k)
  | .inr (.inr i) => F.region R η h {.inr i} (cap i)

/-- The part of a region over the disc of values. -/
def sitePart (f : C.carrier → ℂ) (r : ℂ) (R η : ℝ) {D : StableNodalCurve g n}
    (h : C.carrier → D.carrier) (G : D.carrier → ℂ) (neck : Fin C.nodes → Set D.carrier)
    (cap : Fin n → Set D.carrier) (i : Fin F.crit ⊕ Fin C.nodes ⊕ Fin n) : Set D.carrier :=
  F.siteRegion R η h neck cap i ∩ G ⁻¹' ball (F.siteValue f i) (F.siteScale r i)

variable {F} {f : C.carrier → ℂ} {P : Finset C.carrier} {r : ℂ} {R η : ℝ}
  {D : StableNodalCurve g n} {h : C.carrier → D.carrier} {G : D.carrier → ℂ} {q : P → D.carrier}
  {neck : Fin C.nodes → Set D.carrier} {cap : Fin n → Set D.carrier} {U : Set C.carrier}
  {Φ : C.carrier → D.carrier}

namespace Follows

variable (hF : F.Follows f P r R η D h G q neck cap U Φ)
include hF

/-- The centres of the two sites of a node have the same value. -/
theorem node_centre_eq (k : Fin C.nodes) (b : Bool) :
    f (F.siteCentre (.inl (k, b))) = F.siteValue f (.inr (.inl k)) := by
  change f ((F.coord (.inl (.inr (k, b)))).symm 0) = f ((F.coord (.inl (.inr (k, false)))).symm 0)
  rw [F.coord_branch, F.coord_branch]
  cases b
  · rfl
  · exact (hF.node_eq k).symm

/-- The necks are closed. -/
theorem isClosed_neck (k : Fin C.nodes) : IsClosed (neck k) := by
  rcases hF.isNeck k with ⟨c, -, he, -⟩ |
    ⟨p₁, p₂, A₁, A₂, -, -, he, ⟨c₁, -, he₁, -⟩, ⟨c₂, -, he₂, -⟩⟩
  · exact he ▸ (isCompact_range c.continuous).isClosed
  · have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    exact he ▸ (he₁ ▸ (isCompact_range c₁.continuous).isClosed).union
      (he₂ ▸ (isCompact_range c₂.continuous).isClosed)

/-- The caps are compact and preconnected. -/
theorem isCompact_cap (i : Fin n) : IsCompact (cap i) ∧ IsPreconnected (cap i) := by
  obtain ⟨c, -, he, -⟩ := hF.isCap i
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  exact ⟨he ▸ isCompact_range c.continuous, he ▸ isPreconnected_range c.continuous⟩

/-- The pieces other than a neck, and what they share with the core. -/
theorem other_neck (k : Fin C.nodes) :
    IsClosed ((⋃ j ∈ ({k}ᶜ : Set (Fin C.nodes)), neck j) ∪ ⋃ i, cap i) ∧
      Disjoint (neck k) ((⋃ j ∈ ({k}ᶜ : Set (Fin C.nodes)), neck j) ∪ ⋃ i, cap i) ∧
      ((⋃ j ∈ ({k}ᶜ : Set (Fin C.nodes)), neck j) ∪ ⋃ i, cap i) ∩
          h '' Moduli.core F.siteCoord η ⊆
        (⋃ s ∈ (nodeSites k)ᶜ, h '' rim (F.siteCoord s) η) ∧
      h '' Moduli.core F.siteCoord η ∪ neck k ∪
        ((⋃ j ∈ ({k}ᶜ : Set (Fin C.nodes)), neck j) ∪ ⋃ i, cap i) = univ := by
  refine ⟨((Set.toFinite _).isClosed_biUnion fun j _ => hF.isClosed_neck j).union
    (isClosed_iUnion_of_finite fun i => (hF.isCompact_cap i).1.isClosed), ?_, ?_, ?_⟩
  · refine Disjoint.union_right (disjoint_iUnion₂_right.2 fun j hj => ?_)
      (disjoint_iUnion_right.2 fun i => ?_)
    · exact hF.disjoint (i := .inl k) (j := .inl j) fun he => hj (Sum.inl_injective he).symm
    · exact hF.disjoint (i := .inl k) (j := .inr i) Sum.inl_ne_inr
  · rintro y ⟨hy | hy, hyc⟩
    · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy
      rcases (hF.neck_inter j).subset ⟨hyj, hyc⟩ with h' | h'
      exacts [mem_iUnion₂.2 ⟨.inl (j, false), fun ⟨b, hb⟩ => hj (by simp_all), h'⟩,
        mem_iUnion₂.2 ⟨.inl (j, true), fun ⟨b, hb⟩ => hj (by simp_all), h'⟩]
    · obtain ⟨i, hyi⟩ := mem_iUnion.1 hy
      exact mem_iUnion₂.2 ⟨.inr i, fun ⟨b, hb⟩ => Sum.inl_ne_inr hb,
        (hF.cap_inter i).subset ⟨hyi, hyc⟩⟩
  · refine eq_univ_of_forall fun y => ?_
    rcases hF.cover.symm.subset (mem_univ y) with (hy | hy) | hy
    · exact Or.inl (Or.inl hy)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      by_cases hjk : j = k
      · exact Or.inl (Or.inr (hjk ▸ hj))
      · exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨j, hjk, hj⟩))
    · exact Or.inr (Or.inr hy)

/-- **A neck is one piece without special points, or two pieces meeting in a node.** -/
theorem neck_cases (k : Fin C.nodes) :
    (Disjoint (neck k) (D.branchSet ∪ range D.mark) ∧
      ∃ O, F.IsPiece f η D h (nodeSites k) (F.siteValue f (.inr (.inl k))) (neck k) O) ∨
    ∃ (p : Bool → D.carrier) (M : Bool → Set D.carrier), s(p false, p true) ∈ D.nodePairs ∧
      Disjoint (M false) (M true) ∧ M false ∪ M true = neck k ∧
      ∀ b, IsMarkedDisc D (h '' rim (F.siteCoord (.inl (k, b))) η) (p b) (M b) ∧
        ∃ O, F.IsPiece f η D h {.inl (k, b)} (F.siteValue f (.inr (.inl k))) (M b) O := by
  obtain ⟨hOc, hOd, hOi, hOu⟩ := hF.other_neck k
  rcases hF.isNeck k with ⟨c, -, he, hA, hB, hfree⟩ |
    ⟨p₁, p₂, A₁, A₂, hpair, hdisj, he, hd₁, hd₂⟩
  · refine Or.inl ⟨hfree, (⋃ j ∈ ({k}ᶜ : Set (Fin C.nodes)), neck j) ∪ ⋃ i, cap i,
      ⟨range_nonempty _, ?_, he ▸ isCompact_range c.continuous,
        he ▸ isPreconnected_range c.continuous, ?_, ?_, hOc, hOd, hOi, hOu⟩⟩
    · rintro _ ⟨b, rfl⟩
      exact hF.node_centre_eq k b
    · rintro _ ⟨b, rfl⟩
      have := (hF.neck_inter k).symm.subset
      cases b
      exacts [fun y hy => (this (Or.inl hy)).1, fun y hy => (this (Or.inr hy)).1]
    · rintro y hy
      rcases (hF.neck_inter k).subset hy with h' | h'
      exacts [mem_iUnion₂.2 ⟨_, ⟨false, rfl⟩, h'⟩, mem_iUnion₂.2 ⟨_, ⟨true, rfl⟩, h'⟩]
  · set p : Bool → D.carrier := fun b => bif b then p₂ else p₁
    set M : Bool → Set D.carrier := fun b => bif b then A₂ else A₁
    have hM : ∀ b, IsMarkedDisc D (h '' rim (F.siteCoord (.inl (k, b))) η) (p b) (M b) := by
      rintro (_ | _)
      exacts [hd₁, hd₂]
    refine Or.inr ⟨p, M, hpair, hdisj, he, fun b => ⟨hM b, M (!b) ∪ ((⋃ j ∈
      ({k}ᶜ : Set (Fin C.nodes)), neck j) ∪ ⋃ i, cap i), ?_⟩⟩
    have hc : ∀ b, IsCompact (M b) ∧ IsPreconnected (M b) ∧
        h '' rim (F.siteCoord (.inl (k, b))) η ⊆ M b := fun b => by
      obtain ⟨a, -, hr, hA, -⟩ := hM b
      have : CompactSpace (closedBall (0 : ℂ) 1) :=
        isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
      have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
        isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
      exact ⟨hr ▸ isCompact_range a.continuous, hr ▸ isPreconnected_range a.continuous,
        hA ▸ hr ▸ image_subset_range _ _⟩
    have hd : ∀ b, Disjoint (M b) (M (!b)) := by
      rintro (_ | _)
      exacts [hdisj, hdisj.symm]
    have hsub : ∀ b, M b ⊆ neck k := by
      rintro (_ | _)
      exacts [he ▸ subset_union_left, he ▸ subset_union_right]
    -- the core meets a half only in its own rim
    have hown : ∀ b, M b ∩ h '' Moduli.core F.siteCoord η ⊆
        h '' rim (F.siteCoord (.inl (k, b))) η := fun b y hy => by
      have h1 := (hF.neck_inter k).subset ⟨hsub b hy.1, hy.2⟩
      cases b
      · exact h1.resolve_right fun h2 => Set.disjoint_left.1 hdisj hy.1 ((hc true).2.2 h2)
      · exact h1.resolve_left fun h2 => Set.disjoint_left.1 hdisj ((hc false).2.2 h2) hy.1
    refine ⟨singleton_nonempty _, ?_, (hc b).1, (hc b).2.1, ?_, ?_,
      (hc (!b)).1.isClosed.union hOc, (hd b).union_right (hOd.mono_left (hsub b)), ?_, ?_⟩
    · rintro _ rfl
      exact hF.node_centre_eq k b
    · rintro _ rfl
      exact (hc b).2.2
    · exact fun y hy => mem_iUnion₂.2 ⟨_, rfl, hown b hy⟩
    · rintro y ⟨hy | hy, hyc⟩
      · exact mem_iUnion₂.2 ⟨_, by cases b <;> simp, hown (!b) ⟨hy, hyc⟩⟩
      · obtain ⟨s, hs, hy'⟩ := mem_iUnion₂.1 (hOi ⟨hy, hyc⟩)
        exact mem_iUnion₂.2 ⟨s, fun h' => hs ⟨b, (mem_singleton_iff.1 h').symm⟩, hy'⟩
    · refine eq_univ_of_forall fun y => ?_
      rcases hOu.symm.subset (mem_univ y) with (hy | hy) | hy
      · exact Or.inl (Or.inl hy)
      · rw [← he] at hy
        cases b
        exacts [hy.elim (fun h' => Or.inl (Or.inr h')) fun h' => Or.inr (Or.inl h'),
          hy.elim (fun h' => Or.inr (Or.inl h')) fun h' => Or.inl (Or.inr h')]
      · exact Or.inr (Or.inr hy)

/-- A cap is a piece. -/
theorem isPiece_cap (i : Fin n) :
    ∃ O, F.IsPiece f η D h {.inr i} (F.siteValue f (.inr (.inr i))) (cap i) O := by
  refine ⟨(⋃ k, neck k) ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin n)), cap j, ⟨singleton_nonempty _, ?_,
    (hF.isCompact_cap i).1, (hF.isCompact_cap i).2, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro _ rfl
    rfl
  · rintro _ rfl
    exact fun y hy => ((hF.cap_inter i).symm.subset hy).1
  · exact fun y hy => mem_iUnion₂.2 ⟨_, rfl, (hF.cap_inter i).subset hy⟩
  · exact (isClosed_iUnion_of_finite hF.isClosed_neck).union
      ((Set.toFinite _).isClosed_biUnion fun j _ => (hF.isCompact_cap j).1.isClosed)
  · refine Disjoint.union_right (disjoint_iUnion_right.2 fun k => ?_)
      (disjoint_iUnion₂_right.2 fun j hj => ?_)
    · exact hF.disjoint (i := .inr i) (j := .inl k) Sum.inr_ne_inl
    · exact hF.disjoint (i := .inr i) (j := .inr j) fun he => hj (Sum.inr_injective he).symm
  · rintro y ⟨hy | hy, hyc⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      rcases (hF.neck_inter k).subset ⟨hk, hyc⟩ with h' | h'
      exacts [mem_iUnion₂.2 ⟨.inl (k, false), by simp, h'⟩,
        mem_iUnion₂.2 ⟨.inl (k, true), by simp, h'⟩]
    · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy
      exact mem_iUnion₂.2 ⟨.inr j, fun he => hj (Sum.inr_injective he),
        (hF.cap_inter j).subset ⟨hyj, hyc⟩⟩
  · refine eq_univ_of_forall fun y => ?_
    rcases hF.cover.symm.subset (mem_univ y) with (hy | hy) | hy
    · exact Or.inl (Or.inl hy)
    · exact Or.inr (Or.inl hy)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      by_cases hji : j = i
      · exact Or.inl (Or.inr (hji ▸ hj))
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩))

/-- A point of a site's piece which follows a point of the core follows one of its rim. -/
theorem exists_of_mem_piece {k : Fin C.nodes ⊕ Fin n} {x : C.carrier}
    (hx : x ∈ Moduli.core F.siteCoord η) (hy : h x ∈ Sum.elim neck cap k) :
    ∃ s ∈ F.siteDiscs (.inr k), ∃ z : ℂ, ‖z‖ = η ∧ x = (F.coord s).symm z := by
  have hmono := core_antitone (z := F.siteCoord) (show η / 8 ≤ η by linarith [hF.pos])
  have hkey : ∀ s, h x ∈ h '' rim (F.siteCoord s) η →
      ∃ z : ℂ, ‖z‖ = η ∧ x = (F.coord (Sum.map Sum.inr id s)).symm z := by
    rintro s ⟨_, ⟨z, hz, rfl⟩, he⟩
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨z, hz, (hF.injOn_core (hmono (hF.symm_mem_core
      (by linarith [hF.radii.1, hF.radii.2.1]) le_rfl fun _ _ => hz.ge)) (hmono hx) he).symm⟩
  rcases k with k | i
  · rcases (hF.neck_inter k).subset ⟨hy, x, hx, rfl⟩ with h' | h' <;>
      obtain ⟨z, hz, hxz⟩ := hkey _ h'
    exacts [⟨_, ⟨_, ⟨false, rfl⟩, rfl⟩, z, hz, hxz⟩, ⟨_, ⟨_, ⟨true, rfl⟩, rfl⟩, z, hz, hxz⟩]
  · obtain ⟨z, hz, hxz⟩ := hkey _ ((hF.cap_inter i).subset ⟨hy, x, hx, rfl⟩)
    exact ⟨_, rfl, z, hz, hxz⟩

/-- A point of a region is in the piece or follows a point of the discs in the core. -/
theorem siteRegion_cases {i : Fin F.crit ⊕ Fin C.nodes ⊕ Fin n} {y : D.carrier}
    (hy : y ∈ F.siteRegion R η h neck cap i) :
    (∃ k, i = .inr k ∧ y ∈ Sum.elim neck cap k) ∨
      ∃ s ∈ F.siteDiscs i, ∃ z : ℂ, ‖z‖ ≤ (2 + R) / 2 ∧
        (F.coord s).symm z ∈ Moduli.core F.siteCoord η ∧ y = h ((F.coord s).symm z) := by
  rcases i with j | k | i
  · obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hy
    exact Or.inr ⟨_, rfl, z, mem_closedBall_zero_iff.1 hz,
      hF.crit_disc_subset_core j ⟨z, hz, rfl⟩, rfl⟩
  · rcases hy with hy | hy
    · exact Or.inl ⟨.inl k, rfl, hy⟩
    · obtain ⟨s, hs, _, ⟨z, hz, rfl⟩, rfl⟩ := mem_iUnion₂.1 hy
      exact Or.inr ⟨_, mem_image_of_mem _ hs, z, mem_closedBall_zero_iff.1 hz.1,
        IsPiece.collar_subset_core hF s (mem_image_of_mem _ hz), rfl⟩
  · rcases hy with hy | hy
    · exact Or.inl ⟨.inr i, rfl, hy⟩
    · obtain ⟨s, hs, _, ⟨z, hz, rfl⟩, rfl⟩ := mem_iUnion₂.1 hy
      rw [mem_singleton_iff] at hs
      subst hs
      exact Or.inr ⟨_, rfl, z, mem_closedBall_zero_iff.1 hz.1,
        IsPiece.collar_subset_core hF (.inr i) (mem_image_of_mem _ hz), rfl⟩

omit hF in
/-- A disc belongs to one critical point, node or mark. -/
theorem siteDiscs_unique {i i' : Fin F.crit ⊕ Fin C.nodes ⊕ Fin n}
    {s : Cut F.crit C.nodes ⊕ Fin n} (hs : s ∈ F.siteDiscs i) (hs' : s ∈ F.siteDiscs i') :
    i = i' := by
  rcases i with j | k | m <;> rcases i' with j' | k' | m' <;>
    simp only [siteDiscs, nodeSites, mem_singleton_iff, mem_image, mem_range] at hs hs' <;>
    aesop

/-- **The regions are disjoint.** -/
theorem disjoint_siteRegion {i i' : Fin F.crit ⊕ Fin C.nodes ⊕ Fin n} (hne : i ≠ i') :
    Disjoint (F.siteRegion R η h neck cap i) (F.siteRegion R η h neck cap i') := by
  have hmono := core_antitone (z := F.siteCoord) (show η / 8 ≤ η by linarith [hF.pos])
  have hR := hF.radii
  rw [Set.disjoint_left]
  intro y hy hy'
  rcases hF.siteRegion_cases hy with ⟨k, rfl, hk⟩ | ⟨s, hs, z, hz, hzc, rfl⟩ <;>
    rcases hF.siteRegion_cases hy' with ⟨k', rfl, hk'⟩ | ⟨s', hs', z', hz', hzc', he'⟩
  · exact Set.disjoint_left.1 (hF.disjoint fun he => hne (congrArg Sum.inr he)) hk hk'
  · obtain ⟨t, ht, v, hv, hx⟩ := hF.exists_of_mem_piece hzc' (he' ▸ hk)
    obtain ⟨rfl, -⟩ := hF.forms.eq_of_symm_eq (hz'.trans hR.2.1.le) (by linarith) hx
    exact hne (siteDiscs_unique ht hs')
  · obtain ⟨t, ht, v, hv, hx⟩ := hF.exists_of_mem_piece hzc hk'
    obtain ⟨rfl, -⟩ := hF.forms.eq_of_symm_eq (hz.trans hR.2.1.le) (by linarith) hx
    exact hne (siteDiscs_unique hs ht)
  · obtain ⟨rfl, -⟩ := hF.forms.eq_of_symm_eq (hz.trans hR.2.1.le) (hz'.trans hR.2.1.le)
      (hF.injOn_core (hmono hzc) (hmono hzc') he')
    exact hne (siteDiscs_unique hs hs')

/-- **A lift is in a region only from its discs.** -/
theorem mem_siteDiscs_of_mem_siteRegion {i : Fin F.crit ⊕ Fin C.nodes ⊕ Fin n} {x : C.carrier}
    (hx : x ∈ U) (hout : ∀ s, x ∉ F.openDisc (Sum.map Sum.inr id s) (2 * η))
    (hy : Φ x ∈ F.siteRegion R η h neck cap i) :
    ∃ s ∈ F.siteDiscs i, x ∈ F.openDisc s R := by
  obtain ⟨hR1, hR2, hη2⟩ := hF.radii
  have hη := hF.pos
  have hmono := core_antitone (z := F.siteCoord) (show η / 8 ≤ η by linarith)
  obtain ⟨x', hx'c, hnear, hx'⟩ := hF.near x hx
  -- the point followed is in the core
  have hcore : x' ∈ Moduli.core F.siteCoord η := fun s => by
    rintro ⟨v, hv, rfl⟩
    rw [mem_ball_zero_iff] at hv
    obtain ⟨⟨u, hu, rfl⟩, -, hd⟩ := hnear (Sum.map Sum.inr id s)
      (Or.inr ⟨v, mem_closedBall_zero_iff.2 (by linarith), rfl⟩)
    rw [mem_ball_zero_iff] at hu
    rw [(hF.forms.coord_symm hu.le).2, show F.coord (Sum.map Sum.inr id s)
      ((F.siteCoord s).symm v) = v from (hF.forms.coord_symm (by linarith)).2] at hd
    have := norm_sub_norm_le u v
    exact hout s ⟨u, mem_ball_zero_iff.2 (by linarith), rfl⟩
  rw [← hx'] at hy
  rcases hF.siteRegion_cases hy with ⟨k, rfl, hk⟩ | ⟨s, hs, z, hz, hzc, he⟩
  · obtain ⟨s, hs, v, hv, rfl⟩ := hF.exists_of_mem_piece hcore hk
    exact ⟨s, hs, (hnear s (Or.inr ⟨v, mem_closedBall_zero_iff.2 (by linarith), rfl⟩)).1⟩
  · obtain rfl := hF.injOn_core (hmono hcore) (hmono hzc) he
    exact ⟨s, hs, (hnear s (Or.inr ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩)).1⟩

/-- **Every point is over a disc of values or is a lift from outside the discs.** -/
theorem mem_sitePart_or_lift (y : D.carrier) :
    (∃ i, y ∈ F.sitePart f r R η h G neck cap i) ∨
      ∃ x ∈ U, (∀ s, x ∉ F.disc s (3 / 2)) ∧ y = Φ x := by
  obtain ⟨hR1, hR2, hη2⟩ := hF.radii
  have hη := hF.pos
  have hr := norm_pos_iff.2 hF.scale_ne_zero
  have hsmall := hF.small
  have hη32 : 2 * ‖r‖ * η < 2 * ‖r‖ := by nlinarith
  rcases hF.cover.symm.subset (mem_univ y) with (⟨x', hx', rfl⟩ | hy) | hy
  · by_cases ho : x' ∈ F.outside η
    · obtain ⟨x, hx, hxy⟩ := hF.onto (mem_image_of_mem h ho)
      by_cases hd : ∀ s, x ∉ F.disc s (3 / 2)
      · exact Or.inr ⟨x, hx, hd, hxy.symm⟩
      rw [not_forall] at hd
      obtain ⟨s, hs⟩ := hd
      obtain ⟨u, hu, rfl⟩ := not_not.1 hs
      rw [mem_closedBall_zero_iff] at hu
      obtain ⟨x'', hx''c, hnear, hx''⟩ := hF.near _ hx
      obtain rfl := hF.injOn_core hx''c (core_antitone (z := F.siteCoord) (by linarith) hx')
        (hx''.trans hxy)
      obtain ⟨-, ⟨v, hv, rfl⟩, hd⟩ := hnear s
        (Or.inl ⟨u, mem_closedBall_zero_iff.2 (by linarith), rfl⟩)
      rw [mem_ball_zero_iff] at hv
      rw [(hF.forms.coord_symm hv.le).2, (hF.forms.coord_symm (by linarith)).2, norm_sub_rev]
        at hd
      have hv1 := norm_sub_norm_le v u
      have hvη : η ≤ ‖v‖ := not_lt.1 fun hlt => ho s ⟨v, mem_ball_zero_iff.2 hlt, rfl⟩
      have hvR : v ∈ closedBall (0 : ℂ) ((2 + R) / 2) \ ball 0 η :=
        ⟨mem_closedBall_zero_iff.2 (by linarith), by simpa using hvη⟩
      have hG := hF.apply_symm (by linarith : ‖u‖ ≤ R) hx
      rw [hxy] at hG
      refine Or.inl ?_
      rcases s with (j | ⟨k, b⟩) | i
      · refine ⟨.inl j, mem_image_of_mem h ⟨v, hvR.1, rfl⟩, ?_⟩
        rw [mem_preimage, hG, mem_ball_iff_norm]
        change ‖f (F.center (.inl (.inl j))) + r ^ 2 * u ^ 2 - f (F.center (.inl (.inl j)))‖ < _
        rw [add_sub_cancel_left, norm_mul, norm_pow, norm_pow]
        have h4 : ‖u‖ ^ 2 < 4 := by nlinarith [norm_nonneg u]
        change _ < 4 * ‖r‖ ^ 2
        nlinarith [mul_lt_mul_of_pos_left h4 (pow_pos hr 2)]
      · refine ⟨.inr (.inl k), Or.inr (mem_iUnion₂.2 ⟨.inl (k, b), ⟨b, rfl⟩, _,
          ⟨v, hvR, rfl⟩, rfl⟩), ?_⟩
        rw [mem_preimage, hG, mem_ball_iff_norm]
        change ‖f (F.siteCentre (.inl (k, b))) + r * u - _‖ < 2 * ‖r‖
        rw [hF.node_centre_eq, add_sub_cancel_left, norm_mul]
        nlinarith
      · refine ⟨.inr (.inr i), Or.inr (mem_iUnion₂.2 ⟨.inr i, rfl, _, ⟨v, hvR, rfl⟩, rfl⟩), ?_⟩
        rw [mem_preimage, hG, mem_ball_iff_norm]
        change ‖f (F.center (.inr i)) + r * u - f (F.center (.inr i))‖ < 2 * ‖r‖
        rw [add_sub_cancel_left, norm_mul]
        nlinarith
    · simp only [outside, mem_ofPred_eq, not_forall, not_not] at ho
      obtain ⟨s, v, hv, rfl⟩ := ho
      rw [mem_ball_zero_iff] at hv
      rcases s with (j | p) | i
      · refine Or.inl ⟨.inl j, mem_image_of_mem h ⟨v, mem_closedBall_zero_iff.2 (by linarith),
          rfl⟩, ?_⟩
        rw [mem_preimage, mem_ball_iff_norm]
        refine (hF.crit_close j v hv.le).trans_le ?_
        change _ ≤ 4 * ‖r‖ ^ 2
        have h1 : η ^ 2 ≤ 1 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖r‖)]
      · exact absurd ⟨v, mem_ball_zero_iff.2 hv, rfl⟩ (hx' (.inl p))
      · exact absurd ⟨v, mem_ball_zero_iff.2 hv, rfl⟩ (hx' (.inr i))
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
    refine Or.inl ⟨.inr (.inl k), Or.inl hk, ?_⟩
    rw [mem_preimage, mem_ball_iff_norm]
    refine lt_of_le_of_lt ?_ hη32
    rcases hF.neck_cases k with ⟨-, O, hO⟩ | ⟨p, M, -, -, he, hM⟩
    · exact hO.norm_sub_le hF hk
    · rw [← he] at hk
      rcases hk with hk | hk
      exacts [(hM false).2.choose_spec.norm_sub_le hF hk, (hM true).2.choose_spec.norm_sub_le hF hk]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    obtain ⟨O, hO⟩ := hF.isPiece_cap i
    refine Or.inl ⟨.inr (.inr i), Or.inl hi, ?_⟩
    rw [mem_preimage, mem_ball_iff_norm]
    exact lt_of_le_of_lt (hO.norm_sub_le hF hi) hη32

end Follows

end StableMappingClass.Moduli.CoverDiscs
