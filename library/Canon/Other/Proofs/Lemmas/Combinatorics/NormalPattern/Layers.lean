import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Lift
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Good
import Mathlib.Data.Int.Order.Basic

/-!
# Two layers over a pattern

A lifted flow of least support has two lifts, the chosen sides and the other sides, and a region of
the surface for each. Parallel copies of the two regions, pushed apart along the coorientation, lie
in two layers over the pattern; at every gap the copy of the chosen point in the first layer and
that of the other point in the second are then neighbours.

## Main definitions

* `Canon.TetraComplex.Pattern.pushFlow`: weighted strips moved to chosen sides.
* `Canon.TetraComplex.Pattern.Layering`: a flow with regions on both lifts, ready for gluing.
* `Canon.TetraComplex.Pattern.Layering.pos`: the places of the points of the two layers.
-/

namespace Canon.TetraComplex.Pattern

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}
  {z : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2}
  {u : (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2} {t : Finset V × ℤ → ZMod 2}

open Classical in
/-- The gaps through which a flow runs. -/
noncomputable def nodes (P : K.Pattern)
    (z : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2) :
    Finset ((Finset V × ℤ) × (Finset V × ℤ)) :=
  {g ∈ P.gaps | ∃ F, z F g ≠ 0}

/-- The chosen side or, for `c = 1`, the other side at a gap. -/
def liftPoint (u : (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2) (c : ZMod 2)
    (g : (Finset V × ℤ) × (Finset V × ℤ)) : Finset V × ℤ :=
  chosen (u g + c) g

/-- Weighted strips moved to one of the lifts. -/
noncomputable def pushFlow (P : K.Pattern) (u : (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2)
    (c : ZMod 2) (z : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2) :
    Finset V → Finset V × ℤ → ZMod 2 :=
  fun F x => ∑ g ∈ P.gaps with liftPoint u c g = x, z F g

/-- The side of the gap on which the coorientation puts it, seen from a lift. -/
def facing (t : Finset V × ℤ → ZMod 2) (u : (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2) (c : ZMod 2)
    (g : (Finset V × ℤ) × (Finset V × ℤ)) : ZMod 2 :=
  t (liftPoint u c g) + (u g + c)

/-- A lift point is one of the two sides of its gap. -/
theorem liftPoint_spec {g : (Finset V × ℤ) × (Finset V × ℤ)} (hg : g ∈ P.gaps) (c : ZMod 2) :
    liftPoint u c g ∈ P.pts ∧ (liftPoint u c g).1 = g.1.1 := by
  obtain ⟨h₁, h₂, he, -, -⟩ := gap_spec hg
  unfold liftPoint chosen
  split_ifs
  exacts [⟨h₁, rfl⟩, ⟨h₂, he.symm⟩]

/-- The gaps of a flow are where it is non-zero. -/
theorem mem_nodes (hz : z ∈ P.flows) {g : (Finset V × ℤ) × (Finset V × ℤ)} :
    g ∈ P.nodes z ↔ ∃ F, z F g ≠ 0 := by
  classical
  simp only [nodes, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨let ⟨F, hF⟩ := h; (isStrip_of_ne_zero hz hF).1.1, h⟩⟩

/-- A flow of least support runs through some gap. -/
theorem IsMinimalFlow.nodes_nonempty (hz : P.IsMinimalFlow z) : (P.nodes z).Nonempty := by
  by_contra h
  refine hz.2.1 (funext fun F => funext fun g => by_contra fun hne => h ?_)
  exact ⟨g, (mem_nodes hz.1).2 ⟨F, hne⟩⟩

/-- At every gap of a flow each lift faces the same side. -/
theorem facing_eq (hz : P.IsMinimalFlow z) (hR : P.IsReduced) (ht : P.IsCoorientation t)
    (hu : P.IsLift z u) (c : ZMod 2) {g h : (Finset V × ℤ) × (Finset V × ℤ)}
    (hg : g ∈ P.nodes z) (hh : h ∈ P.nodes z) : facing t u c g = facing t u c h := by
  obtain ⟨F, hF⟩ := (mem_nodes hz.1).1 hg
  obtain ⟨G, hG⟩ := (mem_nodes hz.1).1 hh
  refine hz.eq_of_constant (φ := fun _ g => facing t u c g) (fun F g hne => ?_)
    (fun _ _ _ _ _ _ => rfl) hF hG
  have hs := (isStrip_of_ne_zero hz.1 hne).1
  obtain ⟨h₁, h₂⟩ := ht.partner hR hs
  simp only [facing, liftPoint]
  rw [← hu.partner_chosen hne c, hu F g hne]
  have e : t (P.partner F (chosen (u g + c) g)) = t (chosen (u g + c) g) + P.twist F g := by
    unfold chosen
    split_ifs <;> assumption
  rw [e]
  exact (by decide : ∀ a b c r : ZMod 2, a + r + (b + r + c) = a + (b + c)) _ _ _ _

/-- No point is the lift of two gaps of a flow on the same side. -/
theorem liftPoint_inj (hz : P.IsMinimalFlow z) (hR : P.IsReduced) (ht : P.IsCoorientation t)
    (hu : P.IsLift z u) {c : ZMod 2} {g h : (Finset V × ℤ) × (Finset V × ℤ)}
    (hg : g ∈ P.nodes z) (hh : h ∈ P.nodes z) (he : liftPoint u c g = liftPoint u c h) : g = h := by
  classical
  have hf := facing_eq hz hR ht hu c hg hh
  simp only [facing, he] at hf
  have huc : u g + c = u h + c := add_left_cancel hf
  simp only [liftPoint, huc] at he
  refine gap_ext (Finset.mem_filter.1 hg).1 (Finset.mem_filter.1 hh).1 ?_
  unfold chosen at he
  split_ifs at he
  exacts [Or.inl he, Or.inr he]

/-- Weights on the strips of a flow move to the lift gap by gap. -/
theorem pushFlow_apply (hz : P.IsMinimalFlow z) (hR : P.IsReduced) (ht : P.IsCoorientation t)
    (hu : P.IsLift z u) {w : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2}
    (hw : ∀ F g, z F g = 0 → w F g = 0) {c : ZMod 2} {g : (Finset V × ℤ) × (Finset V × ℤ)}
    (hg : g ∈ P.nodes z) (F : Finset V) : P.pushFlow u c w F (liftPoint u c g) = w F g := by
  classical
  refine Finset.sum_eq_single_of_mem g
    (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hg).1, rfl⟩) fun h hh hne => by_contra fun hw0 => ?_
  exact hne (liftPoint_inj hz hR ht hu ((mem_nodes hz.1).2 ⟨F, fun e => hw0 (hw F h e)⟩) hg
    (Finset.mem_filter.1 hh).2)

/-- Away from the lift the moved weights vanish. -/
theorem pushFlow_eq_zero (hz : P.IsMinimalFlow z)
    {w : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2} (hw : ∀ F g, z F g = 0 → w F g = 0)
    {c : ZMod 2} {x : Finset V × ℤ} (hx : ∀ g ∈ P.nodes z, liftPoint u c g ≠ x) (F : Finset V) :
    P.pushFlow u c w F x = 0 :=
  Finset.sum_eq_zero fun h hh => hw F h <| by_contra fun hne =>
    hx h ((mem_nodes hz.1).2 ⟨F, hne⟩) (Finset.mem_filter.1 hh).2

/-- Weights that agree at both ends of each strip move to a chain. -/
theorem pushFlow_mem_chains (hz : P.IsMinimalFlow z) (hR : P.IsReduced) (hu : P.IsLift z u)
    {w : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2} (hw : ∀ F g, z F g = 0 → w F g = 0)
    (hwm : ∀ F g, z F g ≠ 0 → w F (P.mate F g) = w F g) (c : ZMod 2) :
    P.pushFlow u c w ∈ P.chains := by
  classical
  refine ⟨fun F x hn => Finset.sum_eq_zero fun g hg => hw F g <| by_contra fun hne => hn ?_,
    fun F x hi => ?_⟩
  · obtain ⟨hg, rfl⟩ := Finset.mem_filter.1 hg
    have hs := (isStrip_of_ne_zero hz.1 hne).1
    unfold liftPoint chosen
    split_ifs
    exacts [hs.2.1, hs.incidence_snd]
  · have e : ∀ y, P.pushFlow u c w F y =
        ∑ g ∈ P.gaps with liftPoint u c g = y ∧ z F g ≠ 0, w F g := fun y => by
      refine (Finset.sum_subset (fun g hg => ?_) fun g hg hn => hw F g ?_).symm
      · simp only [Finset.mem_filter] at hg ⊢
        exact ⟨hg.1, hg.2.1⟩
      · simp only [Finset.mem_filter] at hg hn
        exact not_not.1 fun h => hn ⟨hg.1, hg.2, h⟩
    rw [e, e]
    have key : ∀ y, P.IsIncidence F y →
        ∀ g ∈ {g ∈ P.gaps | liftPoint u c g = y ∧ z F g ≠ 0},
          P.mate F g ∈ {g ∈ P.gaps | liftPoint u c g = P.partner F y ∧ z F g ≠ 0} ∧
            P.mate F (P.mate F g) = g := by
      intro y _ g hg
      obtain ⟨-, hgy, hne⟩ := Finset.mem_filter.1 hg
      have hs := (isStrip_of_ne_zero hz.1 hne).1
      obtain ⟨hm, hmm⟩ := hs.mate_spec hR
      refine ⟨Finset.mem_filter.2 ⟨hm.1, ?_, by rwa [hz.1.2.1 F g hs]⟩, hmm⟩
      rw [← hgy]
      exact (hu.partner_chosen hne c).symm
    refine Finset.sum_bij' (fun g _ => P.mate F g) (fun g _ => P.mate F g) ?_ ?_ ?_ ?_ ?_
    · intro g hg
      have := (key _ hi.partner g hg).1
      rwa [hi.partner_partner] at this
    · exact fun g hg => (key x hi g hg).1
    · exact fun g hg => (key _ hi.partner g hg).2
    · exact fun g hg => (key x hi g hg).2
    · exact fun g hg => (hwm F g (Finset.mem_filter.1 hg).2.2).symm

/-- The boundary of moved weights is their total at each gap, moved. -/
theorem boundary_pushFlow {w : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2} {c : ZMod 2}
    (x : Finset V × ℤ) : boundary (K := K) (P.pushFlow u c w) x =
      ∑ g ∈ P.gaps with liftPoint u c g = x, ∑ F ∈ K.trianglesAt g.1.1, w F g := by
  simp only [boundary, pushFlow, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g hg => ?_
  obtain ⟨hg, e⟩ := Finset.mem_filter.1 hg
  rw [← e, (liftPoint_spec hg c).2]

/-- The two lifts together are the sides of the strips. -/
theorem sides_eq_add (F : Finset V) (x : Finset V × ℤ) :
    P.sides z F x = P.pushFlow u 0 z F x + P.pushFlow u 1 z F x := by
  classical
  simp only [sides, LinearMap.coe_mk, AddHom.coe_mk, pushFlow, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hne := (isAdjacent_gap hg).ne
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  simp only [liftPoint, chosen, add_zero]
  rcases h01 (u g) with e | e
  · simp only [e, zero_add, one_ne_zero, if_true, if_false]
    split_ifs <;> simp_all
  · simp only [e, one_ne_zero, if_false, (show (1 : ZMod 2) + 1 = 0 from rfl), if_true]
    split_ifs <;> simp_all

/-- A flow with regions on both lifts, and a direction in which the first layer is pushed such that
at every gap the two copies to be joined are neighbours. -/
structure Layering (P : K.Pattern) where
  /-- The weights of the strips. -/
  flow : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2
  /-- The chosen sides. -/
  lift : (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2
  /-- The transverse orientation. -/
  coor : Finset V × ℤ → ZMod 2
  /-- The region on the chosen lift. -/
  fst : Finset V → Finset V × ℤ → ZMod 2
  /-- The region on the other lift. -/
  snd : Finset V → Finset V × ℤ → ZMod 2
  /-- The side to which the first layer is pushed. -/
  push : ZMod 2
  isPseudoManifold : K.IsPseudoManifold
  isReduced : P.IsReduced
  isMinimalFlow : P.IsMinimalFlow flow
  isLift : P.IsLift flow lift
  isCoorientation : P.IsCoorientation coor
  fst_mem : fst ∈ P.regions
  snd_mem : snd ∈ P.regions
  frontier_fst : ∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
    P.frontier fst F x = P.pushFlow lift 0 flow F x
  frontier_snd : ∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
    P.frontier snd F x = P.pushFlow lift 1 flow F x
  nearest_fst : ∀ g ∈ P.nodes flow, facing coor lift 0 g = push ∨
    ∀ s, snd s (liftPoint lift 0 g) = 0
  nearest_snd : ∀ g ∈ P.nodes flow, facing coor lift 1 g = push + 1 ∨
    ∀ s, fst s (liftPoint lift 1 g) = 0

namespace Layering

variable (L : P.Layering) {F : Finset V} {x y : Finset V × ℤ}
  {g h : (Finset V × ℤ) × (Finset V × ℤ)} {c : ZMod 2}

/-- The region of a layer: `0` for the first one. -/
def region (c : ZMod 2) : Finset V → Finset V × ℤ → ZMod 2 := if c = 0 then L.fst else L.snd

/-- The lift of a gap in a layer. -/
abbrev node (c : ZMod 2) (g : (Finset V × ℤ) × (Finset V × ℤ)) : Finset V × ℤ :=
  liftPoint L.lift c g

open Classical in
/-- The points of a layer: those on some curve of its region. -/
noncomputable def supp (c : ZMod 2) : Finset (Finset V × ℤ) :=
  {x ∈ P.pts | ∃ s ∈ K.tetsAt x.1, L.region c s x ≠ 0}

/-- An arc belongs to a layer when the region contains a curve through it. -/
def IsIn (c : ZMod 2) (F : Finset V) (x : Finset V × ℤ) : Prop :=
  ∃ s ∈ K.tetsAt F, L.region c s x ≠ 0

/-- Whether the copy of a point in a layer is pushed up along its edge. -/
def goesUp (c : ZMod 2) (x : Finset V × ℤ) : ZMod 2 := L.coor x + L.push + 1 + c

/-- The place of the copy of a point in a layer. -/
def pos (c : ZMod 2) (x : Finset V × ℤ) : Finset V × ℤ :=
  (x.1, 4 * x.2 + if L.goesUp c x = 1 then 1 else -1)

/-- The point below the copies. -/
def base (q : Finset V × ℤ) : Finset V × ℤ := (q.1, (q.2 + 1) / 4)

/-- A region is one of the regions of the pattern. -/
theorem region_mem : L.region c ∈ P.regions := by
  unfold region
  split_ifs
  exacts [L.fst_mem, L.snd_mem]

/-- The frontier of a layer in the interior is its lift. -/
theorem frontier_region (hi : P.IsIncidence F x) (hb : ¬ K.IsBoundaryTriangle F) :
    P.frontier (L.region c) F x = P.pushFlow L.lift c L.flow F x := by
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h01 c with rfl | rfl
  · exact L.frontier_fst F x hi hb
  · exact L.frontier_snd F x hi hb

/-- A node's lift in a layer determines the node. -/
theorem node_inj (hg : g ∈ P.nodes L.flow) (hh : h ∈ P.nodes L.flow)
    (he : L.node c g = L.node c h) : g = h :=
  liftPoint_inj L.isMinimalFlow L.isReduced L.isCoorientation L.isLift hg hh he

/-- The two sides of a strip of the flow lead to the two sides of the next. -/
theorem partner_node (hne : L.flow F g ≠ 0) :
    P.partner F (L.node c g) = L.node c (P.mate F g) :=
  L.isLift.partner_chosen hne c

/-- The far end of a strip of the flow is one too. -/
theorem flow_mate (hne : L.flow F g ≠ 0) :
    L.flow F (P.mate F g) ≠ 0 ∧ P.mate F (P.mate F g) = g := by
  have hs := (isStrip_of_ne_zero L.isMinimalFlow.1 hne).1
  exact ⟨by rwa [L.isMinimalFlow.1.2.1 F g hs], (hs.mate_spec L.isReduced).2⟩

/-- A triangle at a point has incidences of that point. -/
theorem incidence_node (hg : g ∈ P.nodes L.flow) (hF : F ∈ K.trianglesAt g.1.1) :
    P.IsIncidence F (L.node c g) := by
  classical
  obtain ⟨hp, he⟩ := liftPoint_spec (u := L.lift) (Finset.mem_filter.1 hg).1 c
  exact isIncidence_of_mem_trianglesAt hp (he.symm ▸ hF)

/-- The values of a region differ across a triangle exactly at its lift. -/
theorem region_add_region (hi : P.IsIncidence F x) {s v : Finset V} (hs : s ∈ K.tetsAt F)
    (hv : v ∈ K.tetsAt F) (hne : s ≠ v) :
    L.region c s x + L.region c v x = P.pushFlow L.lift c L.flow F x ∧
      ¬ K.IsBoundaryTriangle F := by
  have hpair : ({s, v} : Finset (Finset V)) ⊆ K.tetsAt F := by
    simp [Finset.insert_subset_iff, hs, hv]
  have hb : ¬ K.IsBoundaryTriangle F := fun hb => by
    have := Finset.card_le_card hpair
    rw [Finset.card_pair hne, hb.2] at this
    omega
  refine ⟨?_, hb⟩
  rw [← L.frontier_region hi hb, frontier_apply hi, ← Finset.eq_of_subset_of_card_le hpair
    (by rw [L.isPseudoManifold.card_tetsAt_eq hi.1 hb, Finset.card_pair hne]),
    Finset.sum_pair hne]

/-- At a triangle where the lift does not pass, all tetrahedra give a point one value. -/
theorem region_eq_of_tetsAt (hi : P.IsIncidence F x)
    (h0 : P.pushFlow L.lift c L.flow F x = 0) {s v : Finset V} (hs : s ∈ K.tetsAt F)
    (hv : v ∈ K.tetsAt F) : L.region c s x = L.region c v x := by
  rcases eq_or_ne s v with rfl | hne
  · rfl
  · exact CharTwo.add_eq_zero.1 ((L.region_add_region hi hs hv hne).1.trans h0)

/-- A point off the lift has one value from all tetrahedra at its edge. -/
theorem region_eq_of_not_node (hx : x ∈ P.pts) (hn : ∀ g ∈ P.nodes L.flow, L.node c g ≠ x)
    {s v : Finset V} (hs : s ∈ K.tetsAt x.1) (hv : v ∈ K.tetsAt x.1) :
    L.region c s x = L.region c v x :=
  L.isPseudoManifold.star_connected x.1 (P.mem_edges x hx) (L.region c · x)
    (fun _ hF _ hs' _ hv' => L.region_eq_of_tetsAt (isIncidence_of_mem_trianglesAt hx hF)
      (pushFlow_eq_zero L.isMinimalFlow (fun _ _ h => h) hn _) hs' hv') s hs v hv

/-- An arc in a layer has both ends in it. -/
theorem isIn_partner (hi : P.IsIncidence F x) :
    L.IsIn c F (P.partner F x) ↔ L.IsIn c F x := by
  refine exists_congr fun s => and_congr_right fun hs => ?_
  obtain ⟨hst, hFs⟩ := Finset.mem_filter.1 hs
  rw [L.region_mem.2 s F x hst hi hFs]

/-- An arc in a layer starts at a point of the layer. -/
theorem mem_supp_of_isIn (hi : P.IsIncidence F x) (h : L.IsIn c F x) : x ∈ L.supp c := by
  obtain ⟨s, hs, hne⟩ := h
  obtain ⟨hst, hFs⟩ := Finset.mem_filter.1 hs
  exact Finset.mem_filter.2 ⟨hi.2.1, s, Finset.mem_filter.2 ⟨hst, hi.2.2.trans hFs⟩, hne⟩

/-- Both sides of a strip of the flow are in their layers. -/
theorem isIn_node (hne : L.flow F g ≠ 0) : L.IsIn c F (L.node c g) := by
  obtain ⟨hs, hb⟩ := isStrip_of_ne_zero L.isMinimalFlow.1 hne
  have hg : g ∈ P.nodes L.flow := (mem_nodes L.isMinimalFlow.1).2 ⟨F, hne⟩
  have hi : P.IsIncidence F (L.node c g) :=
    L.incidence_node hg (mem_trianglesAt_of_ne_zero L.isMinimalFlow.1 hne)
  obtain ⟨s, v, hsv, hpair⟩ := Finset.card_eq_two.1 (L.isPseudoManifold.card_tetsAt_eq hi.1 hb)
  have hsF : s ∈ K.tetsAt F := by simp [hpair]
  have hvF : v ∈ K.tetsAt F := by simp [hpair]
  have := (L.region_add_region (c := c) hi hsF hvF hsv).1
  rw [pushFlow_apply L.isMinimalFlow L.isReduced L.isCoorientation L.isLift (fun _ _ h => h) hg]
    at this
  by_cases h0 : L.region c s (L.node c g) = 0
  · exact ⟨v, hvF, fun h => hne (by rw [← this, h0, h, add_zero])⟩
  · exact ⟨s, hsF, h0⟩

/-- A lift point is in its layer. -/
theorem node_mem_supp (hg : g ∈ P.nodes L.flow) : L.node c g ∈ L.supp c := by
  obtain ⟨F, hne⟩ := (mem_nodes L.isMinimalFlow.1).1 hg
  exact L.mem_supp_of_isIn
    (L.incidence_node hg (mem_trianglesAt_of_ne_zero L.isMinimalFlow.1 hne)) (L.isIn_node hne)

/-- A point of a layer off the lift has all its arcs in the layer. -/
theorem isIn_of_mem_supp (hx : x ∈ L.supp c) (hn : ∀ g ∈ P.nodes L.flow, L.node c g ≠ x)
    (hi : P.IsIncidence F x) : L.IsIn c F x := by
  obtain ⟨hxp, s, hs, hne⟩ := Finset.mem_filter.1 hx
  obtain ⟨v, hv⟩ := tetsAt_nonempty hi.1
  obtain ⟨hvt, hFv⟩ := Finset.mem_filter.1 hv
  exact ⟨v, hv, by rwa [L.region_eq_of_not_node hxp hn
    (Finset.mem_filter.2 ⟨hvt, hi.2.2.trans hFv⟩) hs]⟩

/-- The base of a copy is the point. -/
theorem base_pos : base (L.pos c x) = x := by
  unfold base pos
  refine Prod.ext rfl ?_
  split_ifs <;> simp only <;> omega

/-- Copies are told apart by point and layer. -/
theorem pos_inj {d : ZMod 2} (h : L.pos c x = L.pos d y) : c = d ∧ x = y := by
  have hxy : x = y := by
    rw [← L.base_pos (c := c) (x := x), h, L.base_pos]
  refine ⟨?_, hxy⟩
  subst hxy
  have h2 := congrArg Prod.snd h
  simp only [pos, goesUp] at h2
  have h4 := add_left_cancel h2
  by_cases h₁ : L.coor x + L.push + 1 + c = 1 <;> by_cases h₂ : L.coor x + L.push + 1 + d = 1
  · exact add_left_cancel (h₁.trans h₂.symm)
  · simp [h₁, h₂] at h4
  · simp [h₁, h₂] at h4
  · exact (by decide : ∀ a c d : ZMod 2, ¬ a + c = 1 → ¬ a + d = 1 → c = d)
      (L.coor x + L.push + 1) _ _ h₁ h₂

/-- The copy of a point lies on its edge. -/
theorem pos_fst : (L.pos c x).1 = x.1 := rfl

/-- The copy of an incidence lies on the rim. -/
theorem pos_subset (hi : P.IsIncidence F x) :
    (L.pos c x).1 ⊆ F ∧ (L.pos c x).1.card = 2 :=
  ⟨hi.2.2, (P.card_fst hi.2.1 :)⟩

/-- Copies of different points lie in the order of the points. -/
theorem before_pos (hix : P.IsIncidence F x) (hiy : P.IsIncidence F y) (hne : x ≠ y)
    (c d : ZMod 2) :
    before F (L.pos c x) (L.pos d y) = before F x y := by
  have hF := card_of_mem_triangles hix.1
  by_cases he : x.1 = y.1
  · have hne2 : x.2 ≠ y.2 := fun h => hne (Prod.ext he h)
    have hlt : (L.pos c x).2 < (L.pos d y).2 ↔ x.2 < y.2 := by
      simp only [pos]
      split_ifs <;> omega
    have hne' : (L.pos c x).2 ≠ (L.pos d y).2 := by
      simp only [pos]
      split_ifs <;> omega
    have e₁ := before_same_edge hF hix.2.2 (P.card_fst hix.2.1) hne'
    have e₂ := before_same_edge hF hix.2.2 (P.card_fst hix.2.1) hne2
    rw [show (x.1, (L.pos c x).2) = L.pos c x from rfl,
      show (x.1, (L.pos d y).2) = L.pos d y from Prod.ext he rfl] at e₁
    rw [show (x.1, x.2) = x from rfl, show (x.1, y.2) = y from Prod.ext he rfl] at e₂
    rw [e₁, e₂, if_congr hlt rfl rfl]
  · exact before_congr hF hix.2.2 (P.card_fst hix.2.1 :) hiy.2.2 (P.card_fst hiy.2.1 :) he rfl rfl

/-- The two copies of one point lie in the order of the pushing. -/
theorem before_pos_self (hi : P.IsIncidence F x) {c d : ZMod 2} (hcd : c ≠ d) :
    before F (L.pos c x) (L.pos d x) = L.goesUp d x + descent F x.1 := by
  have hne : (L.pos c x).2 ≠ (L.pos d x).2 := fun h =>
    hcd (L.pos_inj (c := c) (d := d) (x := x) (y := x) (Prod.ext rfl h)).1
  have e := before_same_edge (card_of_mem_triangles hi.1) hi.2.2 (P.card_fst hi.2.1) hne
  rw [show (x.1, (L.pos c x).2) = L.pos c x from rfl,
    show (x.1, (L.pos d x).2) = L.pos d x from rfl] at e
  rw [e]
  congr 1
  have hup : L.goesUp c x = L.goesUp d x + 1 := by
    simp only [goesUp]
    exact (by decide : ∀ a c d : ZMod 2, c ≠ d → a + c = a + d + 1) _ _ _ hcd
  simp only [pos, hup]
  generalize L.goesUp d x = a
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h01 a with rfl | rfl
  · simp
    omega
  · simp [(show (1 : ZMod 2) + 1 = 0 from rfl)]

/-- Copies of two arcs in different places do not interleave. -/
theorem noncrossing_pos (hix : P.IsIncidence F x) (hiy : P.IsIncidence F y) {c d : ZMod 2}
    (h₁ : c = d → x ≠ y) (h₂ : c = d → P.partner F x ≠ y) :
    before F (L.pos c x) (L.pos d y) + before F (L.pos c (P.partner F x)) (L.pos d y) +
      before F (L.pos c x) (L.pos d (P.partner F y)) +
      before F (L.pos c (P.partner F x)) (L.pos d (P.partner F y)) = 0 := by
  have hF := card_of_mem_triangles hix.1
  have self : ∀ {v}, P.IsIncidence F v → c ≠ d →
      before F (L.pos c v) (L.pos d v) + before F (L.pos c (P.partner F v)) (L.pos d v) +
        before F (L.pos c v) (L.pos d (P.partner F v)) +
        before F (L.pos c (P.partner F v)) (L.pos d (P.partner F v)) = 0 := by
    intro v hv hcd
    rw [L.before_pos_self hv hcd, L.before_pos_self hv.partner hcd,
      L.before_pos hv.partner hv hv.partner_ne c d,
        L.before_pos hv hv.partner hv.partner_ne.symm c d]
    have hb := before_add_before hF hv.2.2 (P.card_fst hv.2.1) hv.partner.2.2
      (P.card_fst hv.partner.2.1) hv.partner_ne.symm
    have ht := L.isCoorientation F v hv
    simp only [goesUp]
    exact (by decide : ∀ t dv t' dv' k e p q : ZMod 2, p + q = 1 → t + dv + (t' + dv') = 1 →
      t + k + 1 + e + dv + q + p + (t' + k + 1 + e + dv') = 0) _ _ _ _ _ _ _ _ hb ht
  by_cases hy : y = x
  · subst hy
    exact self hiy fun h => h₁ h rfl
  by_cases hy' : y = P.partner F x
  · have hcd : c ≠ d := fun h => h₂ h hy'.symm
    rw [hy', hix.partner_partner]
    have := self hix hcd
    revert this
    generalize before F (L.pos c x) (L.pos d x) = a,
      before F (L.pos c (P.partner F x)) (L.pos d x) = b,
      before F (L.pos c x) (L.pos d (P.partner F x)) = e,
      before F (L.pos c (P.partner F x)) (L.pos d (P.partner F x)) = f
    revert a b e f
    decide
  have n₁ : P.partner F y ≠ x := fun h => hy' (by rw [← h, hiy.partner_partner])
  have n₂ : P.partner F y ≠ P.partner F x := fun h => hy (hiy.partner_inj hix h)
  rw [L.before_pos hix hiy (Ne.symm hy), L.before_pos hix.partner hiy (Ne.symm hy'),
    L.before_pos hix hiy.partner n₁.symm, L.before_pos hix.partner hiy.partner n₂.symm]
  exact P.noncrossing F hix.1 x hix.2.1 hix.2.2 y hiy.2.1 hiy.2.2 hy hy'

/-- At a gap of the flow no copy of a point of a layer lies between the copies that are joined. -/
theorem outside_node (hg : g ∈ P.nodes L.flow) {d : ZMod 2} (hy : y ∈ L.supp d)
    (he : y.1 = g.1.1) (h₁ : L.pos d y ≠ L.pos 0 (L.node 0 g))
    (h₂ : L.pos d y ≠ L.pos 1 (L.node 1 g)) :
    (L.pos d y).2 < (L.pos 0 (L.node 0 g)).2 ↔ (L.pos d y).2 < (L.pos 1 (L.node 1 g)).2 := by
  classical
  obtain ⟨hp₁, hp₂, hge, hlt, hout⟩ := gap_spec (Finset.mem_filter.1 hg).1
  obtain ⟨hyp, s, hs, hne⟩ := Finset.mem_filter.1 hy
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hA : L.node 0 g = if L.lift g = 0 then g.1 else g.2 := by
    simp [node, liftPoint, chosen]
  have hB : L.node 1 g = if L.lift g = 0 then g.2 else g.1 := by
    simp only [node, liftPoint, chosen]
    rcases h01 (L.lift g) with e | e <;> simp [e, (show (1 : ZMod 2) + 1 = 0 from rfl)]
  by_cases hyA : y = L.node 0 g
  · -- the second copy of the chosen point
    have hd : d = 1 := (h01 d).resolve_left fun e => h₁ (by rw [e, hyA])
    subst hd
    rcases L.nearest_fst g hg with hf | hf
    swap
    · exact absurd (by rw [hyA]; exact hf s) hne
    have hup : L.goesUp 0 (L.node 0 g) = L.lift g + 1 := by
      simp only [goesUp, facing, add_zero] at hf ⊢
      exact (by decide : ∀ t u k : ZMod 2, t + u = k → t + k + 1 = u + 1) _ _ _ hf
    have hup' : L.goesUp 1 (L.node 0 g) = L.lift g := by
      simp only [goesUp] at hup ⊢
      exact (by decide : ∀ k u : ZMod 2, k + 0 = u + 1 → k + 1 = u) _ _ hup
    subst hyA
    rcases h01 (L.lift g) with e | e
    · rw [e] at hup hup'
      simp only [pos, hup, hup']
      simp only [hA, hB, e, if_true, zero_add, zero_ne_one, if_false]
      split_ifs <;> constructor <;> intro <;> omega
    · rw [e] at hup hup'
      simp only [pos, hup, hup']
      simp only [hA, hB, e, if_true, one_ne_zero, if_false,
        (show (1 : ZMod 2) + 1 = 0 from rfl), zero_ne_one]
      split_ifs <;> constructor <;> intro <;> omega
  by_cases hyB : y = L.node 1 g
  · -- the first copy of the other point
    have hd : d = 0 := (h01 d).resolve_right fun e => h₂ (by rw [e, hyB])
    subst hd
    rcases L.nearest_snd g hg with hf | hf
    swap
    · exact absurd (by rw [hyB]; exact hf s) hne
    have hup : L.goesUp 1 (L.node 1 g) = L.lift g := by
      simp only [goesUp, facing] at hf ⊢
      exact (by decide : ∀ t u k : ZMod 2, t + (u + 1) = k + 1 → t + k + 1 + 1 = u) _ _ _ hf
    have hup' : L.goesUp 0 (L.node 1 g) = L.lift g + 1 := by
      simp only [goesUp] at hup ⊢
      exact (by decide : ∀ k u : ZMod 2, k + 1 = u → k + 0 = u + 1) _ _ hup
    subst hyB
    rcases h01 (L.lift g) with e | e
    · rw [e] at hup hup'
      simp only [pos, hup, hup']
      simp only [hA, hB, e, if_true, zero_add, zero_ne_one, if_false]
      split_ifs <;> constructor <;> intro <;> omega
    · rw [e] at hup hup'
      simp only [pos, hup, hup']
      simp only [hA, hB, e, if_true, one_ne_zero, if_false,
        (show (1 : ZMod 2) + 1 = 0 from rfl), zero_ne_one]
      split_ifs <;> constructor <;> intro <;> omega
  have n₁ : y ≠ g.1 ∧ y ≠ g.2 := by
    rw [hA] at hyA
    rw [hB] at hyB
    split_ifs at hyA hyB <;> exact ⟨by assumption, by assumption⟩
  have m₁ : y.2 ≠ g.1.2 := fun e => n₁.1 (Prod.ext he e)
  have m₂ : y.2 ≠ g.2.2 := fun e => n₁.2 (Prod.ext (he.trans hge) e)
  simp only [pos, hA, hB]
  rcases hout y hyp he with h | h <;> split_ifs <;> constructor <;> intro <;> omega

/-- Along every rim the two copies joined at a gap are on one side of any other copy of a point of
a layer. -/
theorem before_node (hg : g ∈ P.nodes L.flow) (hF : F ∈ K.trianglesAt g.1.1) {d : ZMod 2}
    (hy : y ∈ L.supp d) (hyF : y.1 ⊆ F) (h₁ : L.pos d y ≠ L.pos 0 (L.node 0 g))
    (h₂ : L.pos d y ≠ L.pos 1 (L.node 1 g)) :
    before F (L.pos 0 (L.node 0 g)) (L.pos d y) = before F (L.pos 1 (L.node 1 g)) (L.pos d y) := by
  classical
  obtain ⟨hF, heF⟩ := Finset.mem_filter.1 hF
  have hgp := (Finset.mem_filter.1 hg).1
  have hyp := (Finset.mem_filter.1 hy).1
  have e : ∀ c, L.pos c (L.node c g) = (g.1.1, (L.pos c (L.node c g)).2) := fun c =>
    Prod.ext (liftPoint_spec (u := L.lift) hgp c).2 rfl
  rw [e 0, e 1]
  exact before_eq_of_adjacent (card_of_mem_triangles hF) heF (P.card_fst (gap_spec hgp).1) hyF
    (P.card_fst hyp :) (fun h => h₁ (h.trans (e 0).symm)) (fun h => h₂ (h.trans (e 1).symm))
    fun he => L.outside_node hg hy he h₁ h₂

open Classical in
/-- The number of points of a layer on an edge, counted from one tetrahedron at it. -/
theorem card_supp (c : ZMod 2) {e : Finset V} {s : Finset V} (hs : s ∈ K.tetsAt e) :
    {x ∈ L.supp c | x.1 = e}.card = {x ∈ P.pts | x.1 = e ∧ L.region c s x ≠ 0}.card +
      {g ∈ P.nodes L.flow | g.1.1 = e ∧ L.region c s (L.node c g) = 0}.card := by
  rw [← Finset.card_filter_add_card_filter_not (s := {x ∈ L.supp c | x.1 = e})
    (fun x => L.region c s x ≠ 0)]
  congr 1
  · refine congrArg Finset.card (Finset.ext fun x => ?_)
    simp only [Finset.mem_filter, supp]
    exact ⟨fun h => ⟨h.1.1.1, h.1.2, h.2⟩,
      fun h => ⟨⟨⟨h.1, s, h.2.1.symm ▸ hs, h.2.2⟩, h.2.1⟩, h.2.2⟩⟩
  · symm
    refine Finset.card_bij (fun g _ => L.node c g) ?_ ?_ ?_
    · intro g hg
      obtain ⟨hg, hge, h0⟩ := Finset.mem_filter.1 hg
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨L.node_mem_supp hg,
        (liftPoint_spec (Finset.mem_filter.1 hg).1 c).2.trans hge⟩, not_not.2 h0⟩
    · exact fun g hg h hh he => L.node_inj (Finset.mem_filter.1 hg).1 (Finset.mem_filter.1 hh).1 he
    · intro x hx
      obtain ⟨hx, h0⟩ := Finset.mem_filter.1 hx
      obtain ⟨hx, hxe⟩ := Finset.mem_filter.1 hx
      by_cases hn : ∀ g ∈ P.nodes L.flow, L.node c g ≠ x
      · obtain ⟨hxp, v, hv, hne⟩ := Finset.mem_filter.1 hx
        exact absurd (fun h => hne ((L.region_eq_of_not_node hxp hn hv (hxe.symm ▸ hs)).trans h)) h0
      · push Not at hn
        obtain ⟨g, hg, rfl⟩ := hn
        refine ⟨g, Finset.mem_filter.2 ⟨hg, ?_, not_not.1 h0⟩, rfl⟩
        exact (liftPoint_spec (Finset.mem_filter.1 hg).1 c).2.symm.trans hxe

/-- The sum of the two regions at the two sides of a gap of the flow is one value for all gaps and
tetrahedra. -/
theorem kind_eq (hg : g ∈ P.nodes L.flow) (hh : h ∈ P.nodes L.flow) {s v : Finset V}
    (hs : s ∈ K.tetsAt g.1.1) (hv : v ∈ K.tetsAt h.1.1) :
    L.region 0 s (L.node 0 g) + L.region 1 s (L.node 1 g) =
      L.region 0 v (L.node 0 h) + L.region 1 v (L.node 1 h) := by
  classical
  let d : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2 := fun s g =>
    L.region 0 s (L.node 0 g) + L.region 1 s (L.node 1 g)
  have star : ∀ g ∈ P.nodes L.flow, ∀ s ∈ K.tetsAt g.1.1, ∀ v ∈ K.tetsAt g.1.1, d s g = d v g := by
    intro g hg s hs v hv
    refine L.isPseudoManifold.star_connected g.1.1
      (P.mem_edges _ (gap_spec (Finset.mem_filter.1 hg).1).1) (d · g) (fun F hF p hp q hq => ?_)
      s hs v hv
    rcases eq_or_ne p q with rfl | hne
    · rfl
    have e : ∀ c, L.region c p (L.node c g) + L.region c q (L.node c g) = L.flow F g := fun c => by
      rw [(L.region_add_region (L.incidence_node hg hF) hp hq hne).1,
        pushFlow_apply L.isMinimalFlow L.isReduced L.isCoorientation L.isLift (fun _ _ h => h) hg]
    exact (by decide : ∀ a b a' b' k : ZMod 2, a + b = k → a' + b' = k → a + a' = b + b')
      _ _ _ _ _ (e 0) (e 1)
  let φ : (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2 := fun g =>
    if h : (K.tetsAt g.1.1).Nonempty then d h.choose g else 0
  have hφ : ∀ g ∈ P.nodes L.flow, ∀ s ∈ K.tetsAt g.1.1, φ g = d s g := fun g hg s hs => by
    simp only [φ]
    split_ifs with h
    · exact star g hg _ h.choose_spec _ hs
    · exact absurd ⟨s, hs⟩ h
  show d s g = d v h
  rw [← hφ g hg s hs, ← hφ h hh v hv]
  obtain ⟨F, hF⟩ := (mem_nodes L.isMinimalFlow.1).1 hg
  obtain ⟨G, hG⟩ := (mem_nodes L.isMinimalFlow.1).1 hh
  refine L.isMinimalFlow.eq_of_constant (φ := fun _ g => φ g) (fun F g hne => ?_)
    (fun _ _ _ _ _ _ => rfl) hF hG
  obtain ⟨hne', -⟩ := L.flow_mate hne
  have hg : g ∈ P.nodes L.flow := (mem_nodes L.isMinimalFlow.1).2 ⟨F, hne⟩
  have hg' : P.mate F g ∈ P.nodes L.flow := (mem_nodes L.isMinimalFlow.1).2 ⟨F, hne'⟩
  obtain ⟨hs', hsb⟩ := isStrip_of_ne_zero L.isMinimalFlow.1 hne
  obtain ⟨s, hs⟩ := tetsAt_nonempty hs'.2.1.1
  obtain ⟨hst, hFs⟩ := Finset.mem_filter.1 hs
  have at_edge : ∀ k, L.flow F k ≠ 0 → s ∈ K.tetsAt k.1.1 := fun k hk => Finset.mem_filter.2
    ⟨hst, ((isStrip_of_ne_zero L.isMinimalFlow.1 hk).1.2.1.2.2).trans hFs⟩
  show φ (P.mate F g) = φ g
  rw [hφ g hg s (at_edge g hne), hφ _ hg' s (at_edge _ hne')]
  simp only [d]
  rw [← L.partner_node (c := 0) hne, ← L.partner_node (c := 1) hne,
    L.region_mem.2 s F _ hst
      (L.incidence_node hg (mem_trianglesAt_of_ne_zero L.isMinimalFlow.1 hne)) hFs,
    L.region_mem.2 s F _ hst
      (L.incidence_node hg (mem_trianglesAt_of_ne_zero L.isMinimalFlow.1 hne)) hFs]

end Layering

end Canon.TetraComplex.Pattern
