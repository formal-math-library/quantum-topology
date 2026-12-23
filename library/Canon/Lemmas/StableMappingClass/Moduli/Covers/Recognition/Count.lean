/-
The critical points of a curve that follows a branched cover.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Recognition.Orders
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Recognition.Pieces
import Canon.Lemmas.StableMappingClass.Moduli.Necks.Count

/-!
# Counting the critical points of a following curve

On a curve following a cover each critical disc has at least one critical point and each neck
without a node at least two.  The nodes of the curve are those of the necks with a node, and the
degree formula on the two curves then makes both bounds equalities.

## Main results

* `StableMappingClass.Moduli.CoverDiscs.Follows.order_apply_sub`,
  `StableMappingClass.Moduli.CoverDiscs.Follows.range_eq_image`.
* `StableMappingClass.Moduli.CoverDiscs.Follows.exists_node_bijective`.
* `StableMappingClass.Moduli.CoverDiscs.Follows.exists_branch_points`
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- A double cover is simply ramified at its critical points and nowhere else. -/
theorem Necks.IsFiniteCover.order_sub_eq {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {F : X → ℂ} {S : Set X} {U : Set ℂ} {P : Finset X}
    (hF : Necks.IsFiniteCover F S U P 2) (hU : IsOpen U) (hUc : Convex ℝ U) {y : X} (hy : y ∈ S) :
    (y ∈ P → RiemannSurface.order (fun z => F z - F y) y = ((2 : ℤ) : WithTop ℤ)) ∧
      (y ∉ P → RiemannSurface.order (fun z => F z - F y) y = ((1 : ℤ) : WithTop ℤ)) := by
  refine ⟨fun hP => ?_, fun hP => ?_⟩
  · obtain ⟨-, V, ζ, hV, hyV, -, hζ, hinj, hζ0, hpow⟩ := hF.exists_square hU hUc le_rfl hP
    exact order_sub_eq_two_of_square hV hζ hinj hyV hζ0 hpow
  · obtain ⟨V, hV, hinj⟩ := hF.exists_injOn y hy hP
    obtain ⟨W, hWV, hW, hyW⟩ := mem_nhds_iff.1 (inter_mem hV (hF.isOpen.mem_nhds hy))
    exact order_sub_eq_one_of_injOn hW (hF.mdifferentiableOn.mono (hWV.trans inter_subset_right))
      (hinj.mono (hWV.trans inter_subset_left)) hyW

namespace CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C} {f : C.carrier → ℂ}
  {P : Finset C.carrier} {r : ℂ} {R η : ℝ} {D : StableNodalCurve g n}
  {h : C.carrier → D.carrier} {G : D.carrier → ℂ} {q : P → D.carrier}
  {neck : Fin C.nodes → Set D.carrier} {cap : Fin n → Set D.carrier} {U : Set C.carrier}
  {Φ : C.carrier → D.carrier}

/-- A coordinate chart equal to the function makes it unramified. -/
theorem order_sub_eq_one_of_chart {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] {G : Y → ℂ} {e : OpenPartialHomeomorph Y ℂ}
    (hG : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G e.source) (he : ∀ y, e y = G y) {y : Y}
    (hy : y ∈ e.source) :
    RiemannSurface.order (fun z => G z - G y) y = ((1 : ℤ) : WithTop ℤ) :=
  order_sub_eq_one_of_injOn e.open_source hG
    (fun a ha b hb h => e.injOn ha hb (by rw [he, he, h])) hy

namespace Follows

variable (hF : F.Follows f P r R η D h G q neck cap U Φ)
include hF

/-- The order of the increment of `G` at a lift is that of `f`. -/
theorem order_apply_sub {x : C.carrier} (hx : x ∈ U) :
    RiemannSurface.order (fun z => G z - G (Φ x)) (Φ x) =
      RiemannSurface.order (fun z => f z - f x) x :=
  order_apply_eq_of_comp_eqOn hF.isOpen hF.mdifferentiableOn hF.injOn
    (G := fun z => G z - G (Φ x)) (f := fun z => f z - f x)
    (fun z hz => by rw [hF.apply_eq z hz, hF.apply_eq x hx]) hx

/-- A pole lies outside the small discs. -/
theorem pole_mem {p : C.carrier} (hp : p ∈ P) : p ∈ U :=
  hF.subset fun s hs => hF.forms.pole_notMem p hp s
    (image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by linarith [hF.radii.1, hF.radii.2.1]))) hs)

open scoped Classical in
/-- **The poles are the lifts of the poles.** -/
theorem range_eq_image (hpole : ∀ p ∈ P, RiemannSurface.order f p = ((-1 : ℤ) : WithTop ℤ)) :
    range q = Φ '' (P : Set C.carrier) ∧
      ∀ p ∈ P, RiemannSurface.order G (Φ p) = ((-1 : ℤ) : WithTop ℤ) := by
  have hord : ∀ p ∈ P, RiemannSurface.order G (Φ p) = ((-1 : ℤ) : WithTop ℤ) := fun p hp => by
    rw [order_apply_eq_of_comp_eqOn hF.isOpen hF.mdifferentiableOn hF.injOn hF.apply_eq
      (hF.pole_mem hp), hpole p hp]
  have hsub : Φ '' (P : Set C.carrier) ⊆ range q := by
    rintro _ ⟨p, hp, rfl⟩
    by_contra hne
    have ha : AnalyticAt ℂ (G ∘ (chartAt ℂ (Φ p)).symm) (chartAt ℂ (Φ p) (Φ p)) :=
      analyticAt_chart (mem_chart_source ℂ _) (eventually_of_mem
        (isOpen_compl_range.mem_nhds hne) fun z hz =>
          hF.polar.1.mdifferentiableAt (isOpen_compl_range.mem_nhds hz))
    have h0 := ha.meromorphicOrderAt_nonneg
    rw [show meromorphicOrderAt (G ∘ (chartAt ℂ (Φ p)).symm) (chartAt ℂ (Φ p) (Φ p)) =
      ((-1 : ℤ) : WithTop ℤ) from hord p hp] at h0
    exact absurd h0 (not_le.2 (by exact_mod_cast (by norm_num : (-1 : ℤ) < 0)))
  refine ⟨(eq_of_subset_of_ncard_le hsub ?_ (finite_range q)).symm, hord⟩
  rw [InjOn.ncard_image (fun a ha b hb => hF.injOn (hF.pole_mem ha) (hF.pole_mem hb)),
    ncard_coe_finset, ← image_univ]
  exact (ncard_image_le finite_univ).trans (by rw [ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_coe])

/-- The regions contain no pole. -/
theorem disjoint_siteRegion_range (i : Fin F.crit ⊕ Fin C.nodes ⊕ Fin n) :
    Disjoint (F.siteRegion R η h neck cap i) (range q) := by
  rw [Set.disjoint_left]
  intro y hy hyq
  rcases hF.siteRegion_cases hy with ⟨k | m, rfl, hk⟩ | ⟨s, -, z, hz, hzc, rfl⟩
  · rcases hF.neck_cases k with ⟨-, O, hO⟩ | ⟨p, M, -, -, he, hM⟩
    · exact Set.disjoint_left.1 (hO.piece_disjoint_range hF) hk hyq
    · rw [show Sum.elim neck cap (.inl k) = neck k from rfl, ← he] at hk
      rcases hk with hk | hk
      exacts [Set.disjoint_left.1 ((hM false).2.choose_spec.piece_disjoint_range hF) hk hyq,
        Set.disjoint_left.1 ((hM true).2.choose_spec.piece_disjoint_range hF) hk hyq]
  · obtain ⟨O, hO⟩ := hF.isPiece_cap m
    exact Set.disjoint_left.1 (hO.piece_disjoint_range hF) hk hyq
  · exact hF.notMem_range (hz.trans hF.radii.2.1.le) hzc hyq

/-- **The nodes of the curve are those in necks**: one for each neck that meets a special
point. -/
theorem exists_node_bijective :
    ∃ ν : {k : Fin C.nodes // ¬Disjoint (neck k) (D.branchSet ∪ range D.mark)} → Fin D.nodes,
      Bijective ν ∧ ∀ k : {k : Fin C.nodes // ¬Disjoint (neck k) (D.branchSet ∪ range D.mark)},
        (D.node (ν k)).1 ∈ neck k.1 ∧ (D.node (ν k)).2 ∈ neck k.1 := by
  have hnode : ∀ k : {k : Fin C.nodes // ¬Disjoint (neck k) (D.branchSet ∪ range D.mark)},
      ∃ (m : Fin D.nodes), (D.node m).1 ∈ neck k ∧ (D.node m).2 ∈ neck k ∧
        neck k ∩ (D.branchSet ∪ range D.mark) ⊆ {(D.node m).1, (D.node m).2} := by
    rintro ⟨k, hk⟩
    obtain ⟨p, M, ⟨m, hm⟩, -, he, hM⟩ := (hF.neck_cases k).resolve_left fun h' => hk h'.1
    have hsp : ∀ b, M b ∩ (D.branchSet ∪ range D.mark) = {p b} := fun b => by
      obtain ⟨a, -, -, -, -, h'⟩ := (hM b).1
      exact h'
    have hp : ∀ b, p b ∈ neck k := fun b => by
      rw [← he]
      cases b
      exacts [Or.inl ((hsp false).symm.subset rfl).1, Or.inr ((hsp true).symm.subset rfl).1]
    refine ⟨m, ?_⟩
    have hall : neck k ∩ (D.branchSet ∪ range D.mark) ⊆ {p false, p true} := by
      rintro y ⟨hy, hys⟩
      rw [← he] at hy
      rcases hy with hy | hy
      exacts [Or.inl ((hsp false).subset ⟨hy, hys⟩), Or.inr ((hsp true).subset ⟨hy, hys⟩)]
    rcases Sym2.eq_iff.1 hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact ⟨hp false, hp true, hall⟩
    · exact ⟨hp true, hp false, hall.trans (pair_comm _ _).subset⟩
  choose ν h1 h2 hall using hnode
  refine ⟨ν, ⟨fun k k' he => Subtype.ext ?_, fun m => ?_⟩, fun k => ⟨h1 k, h2 k⟩⟩
  · by_contra hne
    exact Set.disjoint_left.1 (hF.disjoint (i := .inl k.1) (j := .inl k'.1)
      (fun h' => hne (Sum.inl_injective h'))) (h1 k) (he ▸ h1 k')
  · have hbr : (D.node m).1 ∈ D.branchSet := Or.inl ⟨m, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k, (D.node m).1 ∈ neck k := by
      rcases hF.cover.symm.subset (mem_univ (D.node m).1) with (hy | hy) | hy
      · exact absurd (Or.inl hbr) (Set.disjoint_left.1 hF.free hy)
      · exact mem_iUnion.1 hy
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        obtain ⟨a, -, -, -, -, h'⟩ := hF.isCap i
        have := h'.subset ⟨hi, Or.inl hbr⟩
        exact absurd this.symm (D.mark_ne_branch i (m, false))
    refine ⟨⟨k, fun hd => Set.disjoint_left.1 hd hk (Or.inl hbr)⟩, ?_⟩
    set K : {k : Fin C.nodes // ¬Disjoint (neck k) (D.branchSet ∪ range D.mark)} :=
      ⟨k, fun hd => Set.disjoint_left.1 hd hk (Or.inl hbr)⟩
    rcases hall K ⟨hk, Or.inl hbr⟩ with h' | h'
    · exact (congrArg Prod.fst (D.injective_branch (a₁ := (m, false)) (a₂ := (ν K, false)) h')).symm
    · exact (congrArg Prod.fst (D.injective_branch (a₁ := (m, false)) (a₂ := (ν K, true)) h')).symm

/-- **The branch points of a following curve**: one in each critical disc and two in each neck
without a node. -/
theorem exists_branch_points (hN : F.Normalises f P r) :
    (∀ j, ∃ p, Necks.IsFiniteCover G (F.sitePart f r R η h G neck cap (.inl j))
        (ball (F.siteValue f (.inl j)) (F.siteScale r (.inl j))) {p} 2 ∧
        ‖G p - F.siteValue f (.inl j)‖ < 2 * ‖r‖ ^ 2 * η ^ 2) ∧
    ∀ k, Disjoint (neck k) (D.branchSet ∪ range D.mark) → ∃ p₁ p₂, p₁ ≠ p₂ ∧
      (open scoped Classical in
        Necks.IsFiniteCover G (F.sitePart f r R η h G neck cap (.inr (.inl k)))
          (ball (F.siteValue f (.inr (.inl k))) (F.siteScale r (.inr (.inl k)))) {p₁, p₂} 2) ∧
      ‖G p₁ - F.siteValue f (.inr (.inl k))‖ < 3 * η * ‖r‖ ∧
      ‖G p₂ - F.siteValue f (.inr (.inl k))‖ < 3 * η * ‖r‖ := by
  classical
  have := C.compactSpace
  have := D.compactSpace
  choose Qc hQc hQcval hQcne using hF.exists_crit_cover
  let low : Fin C.nodes → ℕ := fun k =>
    if Disjoint (neck k) (D.branchSet ∪ range D.mark) then 2 else 0
  have hnodeQ : ∀ k, ∃ Q : Finset D.carrier,
      (∀ y ∈ Q, y ∈ F.sitePart f r R η h G neck cap (.inr (.inl k))) ∧
      (∀ y ∈ F.sitePart f r R η h G neck cap (.inr (.inl k)),
        (y ∈ Q → RiemannSurface.order (fun z => G z - G y) y = ((2 : ℤ) : WithTop ℤ)) ∧
        (y ∉ Q → RiemannSurface.order (fun z => G z - G y) y = ((1 : ℤ) : WithTop ℤ))) ∧
      low k ≤ Q.card ∧ (Disjoint (neck k) (D.branchSet ∪ range D.mark) →
        Necks.IsFiniteCover G (F.sitePart f r R η h G neck cap (.inr (.inl k)))
          (ball (F.siteValue f (.inr (.inl k))) (F.siteScale r (.inr (.inl k)))) Q 2 ∧
        ∀ y ∈ Q, ‖G y - F.siteValue f (.inr (.inl k))‖ < 3 * η * ‖r‖) := by
    intro k
    rcases hF.neck_cases k with ⟨hd, O, hO⟩ | ⟨p, M, hp, -, he, hM⟩
    · obtain ⟨Q, hQ, heven, hval, hne⟩ := hO.exists_pair_cover hF (s := fun b => .inl (k, b))
        (fun b b' h' => by simpa using h') rfl
      refine ⟨Q, fun y hy => hQ.subset hy,
        fun y hy => hQ.order_sub_eq isOpen_ball (convex_ball _ _) hy, ?_, fun _ => ⟨hQ, hval⟩⟩
      simp only [low, if_pos hd]
      obtain ⟨c, hc⟩ := heven
      have := Finset.card_pos.2 hne
      omega
    · have hnd : ¬Disjoint (neck k) (D.branchSet ∪ range D.mark) := fun hd => by
        obtain ⟨a, -, -, -, -, h'⟩ := (hM false).1
        exact Set.disjoint_left.1 hd (he ▸ Or.inl (h'.symm.subset rfl).1) (h'.symm.subset rfl).2
      refine ⟨∅, fun y hy => absurd hy (Finset.notMem_empty y), fun y hy =>
        ⟨fun h' => absurd h' (Finset.notMem_empty y), fun _ => ?_⟩,
        le_of_eq_of_le (if_neg hnd) (Nat.zero_le _),
        fun h' => absurd h' hnd⟩
      obtain ⟨b, hb⟩ : ∃ b, y ∈ F.region R η h {.inl (k, b)} (M b) := by
        rcases hy.1 with hy' | hy'
        · rw [← he] at hy'
          exact hy'.elim (fun h' => ⟨false, Or.inl h'⟩) fun h' => ⟨true, Or.inl h'⟩
        · obtain ⟨s, ⟨b, rfl⟩, hys⟩ := mem_iUnion₂.1 hy'
          exact ⟨b, Or.inr (mem_iUnion₂.2 ⟨_, rfl, hys⟩)⟩
      obtain ⟨O, hO⟩ := (hM b).2
      obtain ⟨e, -, hsrc, -, hev⟩ := hO.exists_chart hF rfl
      exact order_sub_eq_one_of_chart (hF.polar.1.mono
        (hsrc ▸ inter_subset_left.trans (hO.region_subset hF))) hev (hsrc.symm ▸ ⟨hb, hy.2⟩)
  choose Qn hQnsub hQnord hQnlow hQncov using hnodeQ
  have hQcsub : ∀ j, ∀ y ∈ Qc j, y ∈ F.sitePart f r R η h G neck cap (.inl j) :=
    fun j y hy => (hQc j).subset hy
  set Q : Finset D.carrier := Finset.univ.biUnion Qc ∪ Finset.univ.biUnion Qn with hQdef
  set PD : Finset D.carrier := P.image Φ with hPD
  obtain ⟨hrange, hordP⟩ := hF.range_eq_image hN.order_pole
  have hPDset : (PD : Set D.carrier) = range q := by rw [hPD, Finset.coe_image, hrange]
  have hQreg : ∀ y ∈ Q, ∃ i, y ∈ F.sitePart f r R η h G neck cap i := fun y hy => by
    rcases Finset.mem_union.1 hy with h' | h' <;> obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 h'
    exacts [⟨_, hQcsub j y hj⟩, ⟨_, hQnsub j y hj⟩]
  have hQP : Disjoint Q PD := Finset.disjoint_left.2 fun y hy hyP => by
    obtain ⟨i, hi⟩ := hQreg y hy
    exact Set.disjoint_left.1 (hF.disjoint_siteRegion_range i) hi.1
      (hPDset.subset (Finset.mem_coe.2 hyP))
  have huniq : ∀ {y i i'}, y ∈ F.sitePart f r R η h G neck cap i →
      y ∈ F.sitePart f r R η h G neck cap i' → i = i' := fun {y i i'} hy hy' => by
    by_contra hne
    exact Set.disjoint_left.1 (hF.disjoint_siteRegion hne) hy.1 hy'.1
  have hord : ∀ i, ∀ y ∈ F.sitePart f r R η h G neck cap i,
      (y ∈ Q → RiemannSurface.order (fun z => G z - G y) y = ((2 : ℤ) : WithTop ℤ)) ∧
      (y ∉ Q → RiemannSurface.order (fun z => G z - G y) y = ((1 : ℤ) : WithTop ℤ)) := by
    intro i y hy
    rcases i with j | k | m
    · have hiff : y ∈ Q ↔ y ∈ Qc j := by
        refine ⟨fun h' => ?_, fun h' => Finset.mem_union_left _
          (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, h'⟩)⟩
        rcases Finset.mem_union.1 h' with h'' | h'' <;>
          obtain ⟨j', -, hj'⟩ := Finset.mem_biUnion.1 h''
        · exact Sum.inl_injective (huniq (hQcsub j' y hj') hy) ▸ hj'
        · exact absurd (huniq hy (hQnsub j' y hj')) (by simp)
      rw [hiff]
      exact (hQc j).order_sub_eq isOpen_ball (convex_ball _ _) hy
    · have hiff : y ∈ Q ↔ y ∈ Qn k := by
        refine ⟨fun h' => ?_, fun h' => Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, h'⟩)⟩
        rcases Finset.mem_union.1 h' with h'' | h'' <;>
          obtain ⟨j', -, hj'⟩ := Finset.mem_biUnion.1 h''
        · exact absurd (huniq hy (hQcsub j' y hj')) (by simp)
        · exact Sum.inl_injective (Sum.inr_injective (huniq (hQnsub j' y hj') hy)) ▸ hj'
      rw [hiff]
      exact hQnord k y hy
    · refine ⟨fun h' => ?_, fun _ => ?_⟩
      · rcases Finset.mem_union.1 h' with h'' | h'' <;>
          obtain ⟨j', -, hj'⟩ := Finset.mem_biUnion.1 h''
        · exact absurd (huniq hy (hQcsub j' y hj')) (by simp)
        · exact absurd (huniq hy (hQnsub j' y hj')) (by simp)
      · obtain ⟨O, hO⟩ := hF.isPiece_cap m
        obtain ⟨e, -, hsrc, -, hev⟩ := hO.exists_chart hF rfl
        exact order_sub_eq_one_of_chart (hF.polar.1.mono
          (hsrc ▸ inter_subset_left.trans (hO.region_subset hF))) hev (hsrc.symm ▸ hy)
  have hcount := card_critical_of_stableNodalCurve D (f := G) (P := PD) (Q := Q)
    (fun y hy => hF.polar.1.mdifferentiableAt (isOpen_compl_range.mem_nhds
      (fun hr => hy (Finset.mem_coe.1 (hPDset.symm.subset hr)))))
    (fun y hy => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
      exact hordP p hp) hQP
    (fun y hy => by
      obtain ⟨i, hi⟩ := hQreg y hy
      exact (hord i y hi).1 hy)
    (fun y hyP hyQ => by
      rcases hF.mem_sitePart_or_lift y with ⟨i, hi⟩ | ⟨x, hx, hxd, rfl⟩
      · exact (hord i y hi).2 hyQ
      · rw [hF.order_apply_sub hx]
        refine hN.regular x (fun hxP => hyP (Finset.mem_image_of_mem Φ hxP)) fun j he => ?_
        exact hxd (.inl (.inl j)) ⟨0, mem_closedBall_self (by norm_num), he.symm⟩)
  -- the cover itself
  have hCc := card_critical_of_stableNodalCurve C (f := f) (P := P)
    (Q := Finset.univ.image fun j => F.center (.inl (.inl j))) hN.mdifferentiableAt hN.order_pole
    (Finset.disjoint_left.2 fun x hx hxP => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      exact hN.pole_notMem _ hxP _ ⟨0, by simp, rfl⟩)
    (fun x hx => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      refine order_sub_eq_two_of_square (ζ := fun y => r * F.coord (.inl (.inl j)) y)
        (F.isOpen_image_symm (.inl (.inl j)) (isOpen_ball (x := (0 : ℂ)) (ε := 1))
          (ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two))) ?_ ?_
        ⟨0, mem_ball_self one_pos, rfl⟩ ?_ ?_
      · refine ((differentiable_id.const_mul r).mdifferentiable.comp_mdifferentiableOn
          ((contMDiffOn_of_mem_maximalAtlas (F.coord_mem _)).mdifferentiableOn
            (n := ω) (by simp))).mono ?_
        rintro _ ⟨z, hz, rfl⟩
        exact (F.coord_symm ((mem_ball_zero_iff.1 hz).le.trans one_le_two)).1
      · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ he
        have := mul_left_cancel₀ hN.scale_ne_zero he
        rw [(F.coord_symm ((mem_ball_zero_iff.1 hz).le.trans one_le_two)).2,
          (F.coord_symm ((mem_ball_zero_iff.1 hz').le.trans one_le_two)).2] at this
        rw [this]
      · change r * F.coord _ ((F.coord _).symm 0) = 0
        rw [(F.coord_symm (by simp)).2, mul_zero]
      · rintro _ ⟨z, hz, rfl⟩
        have hz2 := (mem_ball_zero_iff.1 hz).le.trans one_le_two
        change f ((F.coord _).symm z) = _
        rw [hN.crit_eq j z hz2, (F.coord_symm hz2).2, mul_pow])
    (fun x hxP hxQ => hN.regular x hxP fun j he => hxQ (Finset.mem_image.2 ⟨j, Finset.mem_univ _,
      he.symm⟩))
  rw [Finset.card_image_of_injective _ (fun a b hab =>
    Sum.inl_injective (Sum.inl_injective (F.center_injective hab))), Finset.card_univ,
    Fintype.card_fin] at hCc
  have hPcard : PD.card = P.card := Finset.card_image_of_injOn fun a ha b hb =>
    hF.injOn (hF.pole_mem ha) (hF.pole_mem hb)
  have hQcard : Q.card = ∑ j, (Qc j).card + ∑ k, (Qn k).card := by
    rw [hQdef, Finset.card_union_of_disjoint, Finset.card_biUnion, Finset.card_biUnion]
    · exact fun k _ k' _ hne => Finset.disjoint_left.2 fun y hy hy' =>
        hne (Sum.inl_injective (Sum.inr_injective (huniq (hQnsub k y hy) (hQnsub k' y hy'))))
    · exact fun j _ j' _ hne => Finset.disjoint_left.2 fun y hy hy' =>
        hne (Sum.inl_injective (huniq (hQcsub j y hy) (hQcsub j' y hy')))
    · refine Finset.disjoint_left.2 fun y hy hy' => ?_
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hy
      obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hy'
      exact absurd (huniq (hQcsub j y hj) (hQnsub k y hk)) (by simp)
  obtain ⟨ν, hν, -⟩ := hF.exists_node_bijective
  have hK : D.nodes =
      (Finset.univ.filter fun k => ¬Disjoint (neck k) (D.branchSet ∪ range D.mark)).card := by
    rw [← Fintype.card_subtype, Fintype.card_of_bijective hν, Fintype.card_fin]
  have hlow : ∑ k, low k =
      2 * (Finset.univ.filter fun k => Disjoint (neck k) (D.branchSet ∪ range D.mark)).card := by
    simp [low, Finset.sum_ite, mul_comm]
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin C.nodes)))
    (fun k => Disjoint (neck k) (D.branchSet ∪ range D.mark))
  rw [Finset.card_univ, Fintype.card_fin] at hsplit
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin F.crit)), 1 ≤ (Qc j).card := fun j _ =>
    Finset.card_pos.2 (hQcne j)
  have h2 : ∀ k ∈ (Finset.univ : Finset (Fin C.nodes)), low k ≤ (Qn k).card := fun k _ => hQnlow k
  have hs1 := Finset.sum_le_sum h1
  have hs2 := Finset.sum_le_sum h2
  rw [hPcard, hQcard] at hcount
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hs1
  push_cast at hcount
  have e1 : ∑ j, (Qc j).card = F.crit ∧ ∑ k, (Qn k).card = ∑ k, low k := by
    constructor <;> zify <;> zify at hs1 hs2 hsplit hlow hK <;> linarith
  refine ⟨fun j => ?_, fun k hk => ?_⟩
  · have := (Finset.sum_eq_sum_iff_of_le h1).1 (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      exact e1.1.symm) j (Finset.mem_univ _)
    obtain ⟨p, hp⟩ := Finset.card_eq_one.1 this.symm
    exact ⟨p, hp ▸ hQc j, hQcval j p (hp ▸ Finset.mem_singleton_self p)⟩
  · have := (Finset.sum_eq_sum_iff_of_le h2).1 e1.2.symm k (Finset.mem_univ _)
    rw [show low k = 2 from if_pos hk] at this
    obtain ⟨p₁, p₂, hne, hp⟩ := Finset.card_eq_two.1 this.symm
    obtain ⟨hcov, hval⟩ := hQncov k hk
    exact ⟨p₁, p₂, hne, hp ▸ hcov, hval p₁ (hp ▸ Finset.mem_insert_self _ _),
      hval p₂ (hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

end Follows

end CoverDiscs

end StableMappingClass.Moduli
