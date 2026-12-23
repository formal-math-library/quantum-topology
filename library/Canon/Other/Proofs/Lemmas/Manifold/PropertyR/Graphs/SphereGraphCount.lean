import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialMap
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.SphereGraphRegions
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Other.Proofs.Lemmas.Topology.SphereArcs.Count

/-!
# Euler's formula for fat-vertex graphs in the sphere

The regions of a fat-vertex graph in the sphere have Euler characteristics at most one that obey
Euler's formula, and those of characteristic one have a single boundary walk: such a region is at
one connected part only, and the map of that part has genus at least zero, so no room is left for
two walks.

## Main definitions

* `Canon.PropertyR.SphereGraph.toArcSystem`: the discs with some of the arcs.
* `Canon.PropertyR.SphereGraph.restrict`: the graph on some of the vertices.

## Main results

* `Canon.PropertyR.SphereGraph.exists_eulerChar`
-/

noncomputable section

open Set Filter Metric Function
open scoped Topology

namespace Canon.PropertyR.SphereGraph

variable {V D : Type} (G : SphereGraph V D)

theorem disjoint_disc {v w : V} (h : v ≠ w) :
    Disjoint (G.chart v '' closedBall 0 1) (G.chart w '' closedBall 0 1) :=
  (G.disjoint_chart h).mono (image_mono closedBall_subset_ball) (image_mono closedBall_subset_ball)

/-- The discs do not separate the sphere. -/
theorem isPreconnected_compl_discs [Finite V] :
    IsPreconnected (⋃ v, G.chart v '' closedBall 0 1)ᶜ :=
  Canon.isPreconnected_compl_discs (fun v => ⟨(G.continuousOn_chart v).mono closedBall_subset_ball,
    (G.injOn_chart v).mono closedBall_subset_ball⟩) fun _ _ h => G.disjoint_disc h

theorem compl_discs_nonempty : (⋃ v, G.chart v '' closedBall 0 1)ᶜ.Nonempty := by
  rcases isEmpty_or_nonempty V with h | ⟨⟨v⟩⟩
  · exact ⟨Classical.arbitrary _, by simp⟩
  have hw : ((3 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 2 := by simp; norm_num
  refine ⟨G.chart v (3 / 2 : ℝ), fun h => ?_⟩
  obtain ⟨u, z, hz, hzw⟩ := mem_iUnion.1 h
  obtain rfl : u = v := (G.disjoint_chart.eq fun hd => hd.ne_of_mem
    (mem_image_of_mem _ (closedBall_subset_ball hz)) (mem_image_of_mem _ hw) hzw)
  rw [G.injOn_chart u (closedBall_subset_ball hz) hw hzw] at hz
  norm_num at hz

/-- The discs with the arcs from the darts of a set without both ends of an arc. -/
def toArcSystem [Finite V] (A : Set D) (hA : ∀ d ∈ A, G.flip d ∉ A) : Sphere2.ArcSystem V A where
  piece v := G.chart v '' closedBall 0 1
  arc e := G.arc e
  first e := G.base e
  last e := G.base (G.flip e)
  isClosed_piece v := ((isCompact_closedBall _ _).image_of_continuousOn
    ((G.continuousOn_chart v).mono closedBall_subset_ball)).isClosed
  isPreconnected_piece v := (convex_closedBall (0 : ℂ) 1).isPreconnected.image _
    ((G.continuousOn_chart v).mono closedBall_subset_ball)
  piece_nonempty v := (nonempty_closedBall.2 zero_le_one).image _
  piece_disjoint _ _ h := G.disjoint_disc h
  isPreconnected_compl := G.isPreconnected_compl_discs
  compl_nonempty := G.compl_discs_nonempty
  continuousOn_arc e := G.continuousOn_arc e
  injOn_arc e := G.injOn_arc e
  arc_zero e := ⟨G.point e, by simp [G.norm_point], (G.arc_zero e).symm⟩
  arc_one e := ⟨G.point (G.flip e), by simp [G.norm_point], (G.arc_one e).symm⟩
  arc_notMem e v _ ht := (G.eq_of_arc_mem ht).1 v
  arc_ne e e' hne t ht s hs h := by
    rcases (G.eq_of_arc_mem ht).2 e' s hs h.symm with ⟨h', -⟩ | ⟨h', -⟩
    · exact hne (Subtype.ext h'.symm)
    · exact hA e e.2 (h' ▸ e'.2)

theorem carrier_toArcSystem [Finite V] {A : Set D} [Fintype A] (hA : ∀ d ∈ A, G.flip d ∉ A)
    (hall : ∀ d, d ∈ A ∨ G.flip d ∈ A) :
    (G.toArcSystem A hA).carrier Finset.univ = G.carrier := by
  refine congrArg ((⋃ v, G.chart v '' closedBall 0 1) ∪ ·) (Subset.antisymm ?_ ?_)
  · exact iUnion₂_subset fun e _ => subset_iUnion (fun d => G.arc d '' Icc 0 1) e.1
  · refine iUnion_subset fun d x hx => ?_
    rcases hall d with h | h
    · exact mem_biUnion (x := (⟨d, h⟩ : A)) (Finset.mem_univ _) hx
    · exact mem_biUnion (x := ⟨_, h⟩) (Finset.mem_univ _) (G.image_arc_flip d ▸ hx)

/-- A choice of one end of each arc. -/
theorem exists_half [Fintype D] :
    ∃ A : Set D, (∀ d, G.flip d ∈ A ↔ d ∉ A) ∧ 2 * Nat.card A = Fintype.card D := by
  let o := Fintype.equivFin D
  set A := {d | o d < o (G.flip d)} with hAdef
  have hA : ∀ d, G.flip d ∈ A ↔ d ∉ A := fun d => by
    have hne : o (G.flip d) ≠ o d := fun h => G.flip_ne d (o.injective h)
    simp only [hAdef, Set.mem_ofPred_eq, G.flip_flip, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne⟩
  refine ⟨A, hA, ?_⟩
  classical
  have e : Nat.card A = Nat.card (Aᶜ : Set D) := Nat.card_congr
    { toFun := fun d => ⟨G.flip d, fun h => (hA d).1 h d.2⟩
      invFun := fun d => ⟨G.flip d, (hA d).2 d.2⟩
      left_inv := fun d => Subtype.ext (G.flip_flip d)
      right_inv := fun d => Subtype.ext (G.flip_flip d) }
  have := A.ncard_add_ncard_compl
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := D)] at this
  omega

/-- The regions of the discs with all the arcs are those of the sectors. -/
theorem regions_toArcSystem [Finite V] [Nonempty V] [Finite D] (hbase : Surjective G.base)
    {A : Set D} [Fintype A] (hA : ∀ d ∈ A, G.flip d ∉ A) (hall : ∀ d, d ∈ A ∨ G.flip d ∈ A) :
    (G.toArcSystem A hA).regions Finset.univ = range G.sector := by
  rw [Sphere2.ArcSystem.regions, G.carrier_toArcSystem hA hall]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (G.exists_sector_eq hbase hx).imp fun _ => Eq.symm
  · rintro _ ⟨d, rfl⟩
    exact ⟨_, G.sectorPoint_notMem d, rfl⟩

theorem sector_eq_of_sameCycle [Finite V] [Finite D] {d d' : D}
    (h : G.sideStep.SameCycle d d') : G.sector d = G.sector d' := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, G.sector_sideStep]
    exact ih ⟨n, by simp⟩

/-- In a connected graph each region has one boundary walk. -/
theorem sameCycle_of_connected [Fintype V] [Nonempty V] [Fintype D] (hbase : Surjective G.base)
    (hconn : ∀ d e, ∃ g ∈ Subgroup.closure ({G.rotation.symm, G.flip} : Set (Equiv.Perm D)),
      g d = e) {d d' : D} (h : G.sector d = G.sector d') : G.sideStep.SameCycle d d' := by
  classical
  let m : CombinatorialMap :=
    { Dart := D, rotation := G.rotation.symm, edgeFlip := G.flip,
      edgeFlip_edgeFlip := G.flip_flip, edgeFlip_ne := G.flip_ne, connected := hconn }
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨d₀, -⟩ := hbase v₀
  have : IsEmpty (PLift (IsEmpty D)) := ⟨fun h => h.down.false d₀⟩
  have hV : Nat.card m.Vertex = Fintype.card V := by
    have hb : Bijective (Quotient.lift G.base fun a b hab => by
        obtain ⟨n, rfl⟩ := (Equiv.Perm.SameCycle.inv hab).exists_nat_pow_eq
        clear hab
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact ih.trans (G.base_rotation _).symm :
        Quotient (Equiv.Perm.SameCycle.setoid G.rotation.symm) → V) := by
      refine ⟨fun x y => ?_, fun v => (hbase v).elim fun d hd => ⟨Quotient.mk _ d, hd⟩⟩
      induction x, y using Quotient.inductionOn₂ with
      | _ a b => exact fun h => Quotient.sound (G.sameCycle_of_base_eq h).inv
    show Nat.card (Quotient (Equiv.Perm.SameCycle.setoid G.rotation.symm) ⊕ PLift (IsEmpty D)) = _
    rw [Nat.card_congr (Equiv.sumEmpty _ _), Nat.card_eq_of_bijective _ hb,
      Nat.card_eq_fintype_card]
  obtain ⟨A, hA, hcardA⟩ := G.exists_half
  have hA' : ∀ d ∈ A, G.flip d ∉ A := fun d hd h => (hA d).1 h hd
  have hall : ∀ d, d ∈ A ∨ G.flip d ∈ A := fun d => (em _).imp_right (hA d).2
  obtain ⟨f, S, hS, -, -, hcount, -⟩ := (G.toArcSystem A hA').exists_count Finset.univ
  rw [G.regions_toArcSystem hbase hA' hall] at hS
  have hC : 1 ≤ (Finset.univ.image f).card :=
    Finset.card_pos.2 (Finset.univ_nonempty.image f)
  let φ : Quotient (Equiv.Perm.SameCycle.setoid G.sideStep) → range G.sector :=
    Quotient.lift (fun d => ⟨G.sector d, d, rfl⟩) fun a b hab =>
      Subtype.ext (G.sector_eq_of_sameCycle hab)
  have hφ : Surjective φ := fun ⟨_, d, hd⟩ => ⟨Quotient.mk _ d, Subtype.ext hd⟩
  have hF : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid G.sideStep)) ≤ Nat.card m.Face :=
    Nat.card_le_card_of_injective (Sum.inl : _ → m.Face) Sum.inl_injective
  have hE := m.card_dart
  have hle := m.eulerChar_le_two
  have hD : Fintype.card m.Dart = Fintype.card D := Fintype.card_congr (Equiv.refl _)
  have hSc : S.card = Nat.card (range G.sector) := by
    rw [← Set.ncard_coe_finset, hS, Nat.card_coe_set_eq]
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card (α := A)] at hcount
  simp only [CombinatorialMap.eulerChar, hV] at hle
  have := Nat.card_le_card_of_surjective φ hφ
  have hb := (Nat.bijective_iff_surjective_and_card φ).2 ⟨hφ, by omega⟩
  exact Quotient.exact (hb.1 (Subtype.ext h : φ (Quotient.mk _ d) = φ (Quotient.mk _ d')))

theorem chart_ray_mem_arc [Finite D] (e : D) {r : ℝ} (hr : r ∈ Ico (1 : ℝ) 2) :
    G.chart (G.base e) (r * G.point e) ∈ G.arc e '' Icc 0 1 := by
  set g : ℝ → Sphere2 := fun s => G.chart (G.base e) (s * G.point e)
  have hball : ∀ s ∈ Ico (1 : ℝ) 2, (s : ℂ) * G.point e ∈ ball (0 : ℂ) 2 := fun s hs => by
    simp [G.norm_point, abs_of_nonneg (zero_le_one.trans hs.1), hs.2]
  set F := ⋃ d ∈ {d | d ≠ e ∧ d ≠ G.flip e}, G.arc d '' Icc 0 1
  have hL : IsClosed (G.arc e '' Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn (G.continuousOn_arc e)).isClosed
  have hF : IsClosed F := (Set.toFinite _).isClosed_biUnion fun d _ =>
    (isCompact_Icc.image_of_continuousOn (G.continuousOn_arc d)).isClosed
  have hsub : g '' Ico 1 2 ⊆ G.arc e '' Icc 0 1 ∪ F := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨d, hd⟩ := mem_iUnion.1 ((G.chart_mem_arcs _ _ (hball s hs)).2 ⟨e, s, rfl, hs, rfl⟩)
    by_cases h1 : d = e
    · exact Or.inl (h1 ▸ hd)
    by_cases h2 : d = G.flip e
    · exact Or.inl (G.image_arc_flip e ▸ h2 ▸ hd)
    exact Or.inr (mem_biUnion (x := d) ⟨h1, h2⟩ hd)
  by_contra hno
  obtain ⟨x, -, ⟨t, ht, rfl⟩, hxF⟩ := isPreconnected_closed_iff.1
    (isPreconnected_Ico.image g ((G.continuousOn_chart _).comp (by fun_prop) hball)) _ _ hL hF hsub
    ⟨_, ⟨1, by norm_num, rfl⟩, 0, by simp, by simp [g, G.arc_zero]⟩
    ⟨_, ⟨r, hr, rfl⟩, (hsub ⟨r, hr, rfl⟩).resolve_left hno⟩
  obtain ⟨d, ⟨hd1, hd2⟩, u, hu, hud⟩ := mem_iUnion₂.1 hxF
  exact (G.eq_of_arc_eq ht hu hud.symm).elim hd1 hd2

/-- The graph on a set of vertices that no arc leaves. -/
def restrict [Finite D] (P : V → Prop) (hP : ∀ d, P (G.base d) → P (G.base (G.flip d))) :
    SphereGraph {v // P v} {d // P (G.base d)} where
  chart v := G.chart v
  contDiffOn_chart v := G.contDiffOn_chart v
  injOn_chart v := G.injOn_chart v
  chartDet_pos v := G.chartDet_pos v
  disjoint_chart _ _ h := G.disjoint_chart (Subtype.coe_ne_coe.2 h)
  base d := ⟨G.base d, d.2⟩
  point d := G.point d
  norm_point d := G.norm_point d
  eq_of_point_eq h h' := Subtype.ext (G.eq_of_point_eq (congrArg Subtype.val h) h')
  flip := G.flip.subtypePerm fun d => ⟨fun h => G.flip_flip d ▸ hP _ h, hP d⟩
  flip_flip d := Subtype.ext (G.flip_flip d)
  flip_ne d h := G.flip_ne d (congrArg Subtype.val h)
  rotation := G.rotation.subtypePerm fun d => by rw [G.base_rotation]
  base_rotation d := Subtype.ext (G.base_rotation d)
  rotation_next d := (G.rotation_next d).imp fun _ h =>
    ⟨h.1, h.2.1, fun e he => h.2.2 e (congrArg Subtype.val he)⟩
  arc d := G.arc d
  continuousOn_arc d := G.continuousOn_arc d
  contDiffOn_arc d := G.contDiffOn_arc d
  deriv_arc_ne d := G.deriv_arc_ne d
  injOn_arc d := G.injOn_arc d
  arc_zero d := G.arc_zero d
  arc_flip d := G.arc_flip d
  eq_of_arc_eq hs ht h := (G.eq_of_arc_eq hs ht h).imp Subtype.ext Subtype.ext
  chart_mem_arcs v w hw := by
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨d, hd⟩ := mem_iUnion.1 h
      obtain ⟨e, r, he, hr, hwr⟩ := (G.chart_mem_arcs v w hw).1 (mem_iUnion.2 ⟨d, hd⟩)
      exact ⟨⟨e, he ▸ v.2⟩, r, Subtype.ext he, hr, hwr⟩
    · rintro ⟨e, r, he, hr, hwr⟩
      obtain rfl := he
      exact mem_iUnion.2 ⟨e, hwr ▸ G.chart_ray_mem_arc e.1 hr⟩

theorem carrier_restrict_subset [Finite D] (P : V → Prop)
    (hP : ∀ d, P (G.base d) → P (G.base (G.flip d))) :
    (G.restrict P hP).carrier ⊆ G.carrier :=
  union_subset_union
    (iUnion_subset fun v => subset_iUnion (fun v => G.chart v '' closedBall 0 1) v.1)
    (iUnion_subset fun d => subset_iUnion (fun d => G.arc d '' Icc 0 1) d.1)

/-- The region of a sector lies in the region of that sector in a smaller graph. -/
theorem sector_subset_restrict [Finite D] {P : V → Prop}
    {hP : ∀ d, P (G.base d) → P (G.base (G.flip d))} (d : {d // P (G.base d)}) :
    G.sector d ⊆ (G.restrict P hP).sector d := by
  set H := G.restrict P hP
  have hm : 0 < min (G.gap d) (H.gap d) := lt_min (G.gap_mem _).1 (H.gap_mem _).1
  set φ := min (G.gap d) (H.gap d) / 2 with hφ
  have h1 : φ ∈ Ioo 0 (G.gap d) ∧ φ ∈ Ioo 0 (H.gap d) := by
    have := min_le_left (G.gap d) (H.gap d); have := min_le_right (G.gap d) (H.gap d)
    exact ⟨⟨by positivity, by linarith⟩, ⟨by positivity, by linarith⟩⟩
  set w : ℂ := ((3 / 2 : ℝ) : ℂ) * (Complex.exp ((φ : ℝ) * Complex.I) * G.point d)
  have hG : G.chart (G.base d) w ∈ G.sector d := G.chart_wedge_subset_sector _
    (mem_image_of_mem _ ⟨(3 / 2, φ), ⟨by norm_num, h1.1⟩, rfl⟩)
  have hH : G.chart (G.base d) w ∈ H.sector d := H.chart_wedge_subset_sector d
    (mem_image_of_mem _ ⟨(3 / 2, φ), ⟨by norm_num, h1.2⟩, rfl⟩)
  rw [sector, connectedComponentIn_eq hG, sector, connectedComponentIn_eq hH]
  exact connectedComponentIn_mono _ (compl_subset_compl.2 (G.carrier_restrict_subset P hP))

/-- **Euler's formula**: the regions of the sectors have characteristics at most one with the sum
of the sphere, and a region of characteristic one has connected complement and one boundary
walk. -/
theorem exists_eulerChar [Fintype V] [Nonempty V] [Fintype D] [Fintype (range G.sector)]
    (hbase : Surjective G.base) :
    ∃ e : range G.sector → ℤ, (∀ R, e R ≤ 1) ∧
      2 * (Fintype.card V : ℤ) - Fintype.card D + 2 * ∑ R, e R = 4 ∧
      (∀ R, e R = 1 → IsPreconnected (R : Set Sphere2)ᶜ) ∧
      ∀ d d', e ⟨G.sector d, mem_range_self d⟩ = 1 → G.sector d = G.sector d' →
        G.sideStep.SameCycle d d' := by
  classical
  obtain ⟨A, hA, hcardA⟩ := G.exists_half
  have hA' : ∀ d ∈ A, G.flip d ∉ A := fun d hd h => (hA d).1 h hd
  have hall : ∀ d, d ∈ A ∨ G.flip d ∈ A := fun d => (em _).imp_right (hA d).2
  set T := G.toArcSystem A hA'
  obtain ⟨f, S, hS, hf, hpre, hcount, hsum⟩ := T.exists_count Finset.univ
  rw [G.regions_toArcSystem hbase hA' hall] at hS
  set C := (Finset.univ.image f).card
  -- the part at a dart
  have hflip : ∀ d, f (G.base (G.flip d)) = f (G.base d) := fun d => by
    rcases hall d with h | h
    · exact (hf ⟨d, h⟩ (Finset.mem_univ _)).symm
    · have := hf ⟨_, h⟩ (Finset.mem_univ _)
      simp only [T, toArcSystem, G.flip_flip] at this
      exact this
  have hpart : ∀ d, f (G.base d) ∈ T.touched f Finset.univ (G.sector d) := fun d => by
    refine T.mem_touched (G.arc_mem_closure (t := 1 / 2) (by norm_num)).1 (Or.inr ?_)
    rcases hall d with h | h
    · exact mem_biUnion (x := (⟨d, h⟩ : A)) ⟨Finset.mem_univ _, rfl⟩ ⟨1 / 2, by norm_num, rfl⟩
    · exact mem_biUnion (x := (⟨_, h⟩ : A)) ⟨Finset.mem_univ _, hflip d⟩
        ⟨1 / 2, by norm_num, by simp [T, toArcSystem, G.arc_flip]; norm_num⟩
  let e₀ : Set Sphere2 → ℤ := fun R => min 1 (2 - (T.touched f Finset.univ R).card)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨d₀, -⟩ := hbase v₀
  set k : ℤ := (C : ℤ) - 1 - ∑ R : range G.sector, ((T.touched f Finset.univ R.1).card - 1 : ℤ)
  have hsumS : ∀ g : Set Sphere2 → ℤ, ∑ R : range G.sector, g R = ∑ R ∈ S, g R := fun g =>
    (Finset.sum_subtype S (fun x => by rw [← Finset.mem_coe, hS]) g).symm
  have hpos : ∀ R : range G.sector, 1 ≤ (T.touched f Finset.univ R.1).card := by
    rintro ⟨_, d, rfl⟩
    exact Finset.card_pos.2 ⟨_, hpart d⟩
  have hk : 0 ≤ k := by
    simp only [k, hsumS fun R => ((T.touched f Finset.univ R).card : ℤ) - 1]
    linarith
  refine ⟨fun R => e₀ R - if R = ⟨_, mem_range_self d₀⟩ then k else 0,
    fun R => ?_, ?_, ?_, fun d d' h hdd' => ?_⟩
  · have := min_le_left (1 : ℤ) (2 - (T.touched f Finset.univ R.1).card)
    show min _ _ - _ ≤ (1 : ℤ)
    split_ifs <;> linarith
  · have h0 : ∀ R : range G.sector, e₀ R = 1 - ((T.touched f Finset.univ R.1).card - 1 : ℤ) :=
      fun R => by have := hpos R; simp only [e₀]; omega
    have hSc : S.card = Fintype.card (range G.sector) :=
      (Fintype.card_of_subtype S fun x => by rw [← Finset.mem_coe, hS]).symm
    simp only [Finset.sum_sub_distrib, h0, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, k]
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card (α := A), hSc] at hcount
    omega
  · rintro ⟨_, d, rfl⟩ h
    have hone : (T.touched f Finset.univ (G.sector d)).card ≤ 1 := by
      have := min_le_right (1 : ℤ) (2 - (T.touched f Finset.univ (G.sector d)).card)
      simp only [e₀] at h
      split_ifs at h <;> omega
    have hcar := G.carrier_toArcSystem hA' hall
    have := T.isPreconnected_frontier_of_subset (hpre (f (G.base d))) (x := G.sectorPoint d)
      fun z hz => by
        obtain ⟨v, hv⟩ := T.exists_mem_part f hz.2
        have hzR : z ∈ closure (G.sector d) := by rw [sector, ← hcar]; exact hz.1
        exact Finset.card_le_one.1 hone _ (T.mem_touched hzR hv) _ (hpart d) ▸ hv
    rw [hcar] at this
    exact this.1
  · have hone : (T.touched f Finset.univ (G.sector d)).card ≤ 1 := by
      have := min_le_right (1 : ℤ) (2 - (T.touched f Finset.univ (G.sector d)).card)
      simp only [e₀] at h
      split_ifs at h <;> omega
    have hq : f (G.base d') = f (G.base d) :=
      Finset.card_le_one.1 hone _ (hdd' ▸ hpart d') _ (hpart d)
    -- the darts joined to this one
    let Step : D → D → Prop := fun a b => b = G.rotation.symm a ∨ b = G.flip a
    let Linked := Relation.ReflTransGen Step d
    let P : V → Prop := fun v => ∃ a, G.base a = v ∧ Linked a
    have hback : ∀ {a b}, G.base a = G.base b → Linked a → Linked b := fun {a b} hab ha => by
      obtain ⟨n, rfl⟩ := (G.sameCycle_of_base_eq hab).inv.exists_nat_pow_eq
      clear hab
      induction n with
      | zero => exact ha
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ih.tail (Or.inl rfl)
    have hlink : ∀ {a}, P (G.base a) → Linked a := fun ⟨_, hb, hb'⟩ => hback hb hb'
    have hP : ∀ a, P (G.base a) → P (G.base (G.flip a)) := fun a ha =>
      ⟨_, rfl, (hlink ha).tail (Or.inr rfl)⟩
    have hPd : P (G.base d) := ⟨d, rfl, Relation.ReflTransGen.refl⟩
    have hPd' : P (G.base d') := by
      by_contra hno
      let f' : V → V := fun v => if P v then G.base d else G.base d'
      have hf' : ∀ a ∈ (Finset.univ : Finset A), f' (T.first a) = f' (T.last a) := fun a _ => by
        have hiff : P (G.base a) ↔ P (G.base (G.flip a)) :=
          ⟨hP _, fun h => G.flip_flip (a : D) ▸ hP _ h⟩
        simp only [f', T, toArcSystem, hiff]
      have hne : G.base d ≠ G.base d' := fun h => hno (h ▸ hPd)
      have hval : ∀ v, f' v = G.base d ∨ f' v = G.base d' := fun v => by
        by_cases hv : P v <;> simp [f', hv]
      have hpiece : ∀ a, G.chart (G.base a) (G.point a) ∈
          T.part f Finset.univ (f (G.base a)) := fun a => Or.inl (mem_biUnion
        (show G.base a ∈ {w | f w = f (G.base a)} from rfl) ⟨_, by simp [G.norm_point], rfl⟩)
      have hpiece' : ∀ a, G.chart (G.base a) (G.point a) ∈
          T.part f' Finset.univ (f' (G.base a)) := fun a => Or.inl (mem_biUnion
        (show G.base a ∈ {w | f' w = f' (G.base a)} from rfl) ⟨_, by simp [G.norm_point], rfl⟩)
      obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 (hpre (f (G.base d))) _ _
        (T.isClosed_part f' Finset.univ (G.base d)) (T.isClosed_part f' Finset.univ (G.base d'))
        (fun x hx => by
          obtain ⟨v, hv⟩ := T.exists_mem_part f' (T.part_subset_carrier _ _ _ hx)
          rcases hval v with e | e <;> rw [e] at hv
          exacts [Or.inl hv, Or.inr hv])
        ⟨_, hpiece d, by simpa [f', hPd] using hpiece' d⟩
        ⟨_, hq ▸ hpiece d', by simpa [f', hno] using hpiece' d'⟩
      exact (T.disjoint_part hf' hne).ne_of_mem hx hx' rfl
    set H := G.restrict P hP
    have : Fintype {v // P v} := Fintype.ofFinite _
    have : Nonempty {v // P v} := ⟨⟨_, hPd⟩⟩
    have : Fintype {a // P (G.base a)} := Fintype.ofFinite _
    have hconn : ∀ a : {a // P (G.base a)}, ∃ g ∈ Subgroup.closure
        ({H.rotation.symm, H.flip} : Set (Equiv.Perm _)), g ⟨d, hPd⟩ = a := by
      rintro ⟨a, ha⟩
      have hla := hlink ha
      induction hla with
      | refl => exact ⟨1, one_mem _, rfl⟩
      | @tail b c hb hs ih =>
        obtain ⟨g, hg, hgb⟩ := ih ⟨b, rfl, hb⟩
        rcases hs with rfl | rfl
        · refine ⟨H.rotation.symm * g, mul_mem (Subgroup.subset_closure (by simp)) hg, ?_⟩
          rw [Equiv.Perm.mul_apply, hgb, Equiv.symm_apply_eq]
          exact Subtype.ext (G.rotation.apply_symm_apply b).symm
        · exact ⟨H.flip * g, mul_mem (Subgroup.subset_closure (by simp)) hg,
            by rw [Equiv.Perm.mul_apply, hgb]; rfl⟩
    have hsec : H.sector ⟨d, hPd⟩ = H.sector ⟨d', hPd'⟩ := by
      have h1 := G.sector_subset_restrict (hP := hP) ⟨d, hPd⟩ (G.sectorPoint_mem_sector d)
      have h2 := G.sector_subset_restrict (hP := hP) ⟨d', hPd'⟩
        (hdd' ▸ G.sectorPoint_mem_sector d)
      rw [sector, connectedComponentIn_eq h1, sector, connectedComponentIn_eq h2]
    obtain ⟨n, hn⟩ := (H.sameCycle_of_connected
      (fun ⟨v, a, hav, ha⟩ => ⟨⟨a, a, rfl, ha⟩, Subtype.ext hav⟩)
      (fun a b => by
        obtain ⟨g, hg, hga⟩ := hconn a
        obtain ⟨g', hg', hgb⟩ := hconn b
        exact ⟨g' * g⁻¹, mul_mem hg' (inv_mem hg), by
          rw [Equiv.Perm.mul_apply, ← hga, Equiv.Perm.inv_def, Equiv.symm_apply_apply, hgb]⟩)
      hsec).exists_nat_pow_eq
    refine ⟨n, ?_⟩
    rw [zpow_natCast]
    have hval : ∀ (k : ℕ) (a : {a // P (G.base a)}),
        ((H.sideStep ^ k) a : D) = (G.sideStep ^ k) a := fun k a => by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]
        rfl
    rw [← hval n ⟨d, hPd⟩, hn]

end Canon.PropertyR.SphereGraph

end
