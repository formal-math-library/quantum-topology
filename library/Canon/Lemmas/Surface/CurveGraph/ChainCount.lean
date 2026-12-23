/-
Counting the triangles of a triangulation inside regions with a centre.
-/
import Canon.Lemmas.Surface.CurveGraph.ChainOrbit
import Canon.Lemmas.FareySet.CornerInduction

/-!
# Counting triangles in regions with centres

If all regions cut out by a family of edges of a triangulation have centres, every triangle lies
in one of them, and a region has at most one triangle for each of its sides: the one whose middle
corner, seen from the centre, starts that side. So the oriented edges are at most three times the
oriented arcs.

* `FareySet.IdealTriangulation.OrientedEdges`, `card_orientedEdges`.
* `FareySet.IdealTriangulation.card_orientedEdges_le`: the count.
-/

namespace FareySet

namespace IdealTriangulation

variable {S Ec G C ι : Type*} [TopologicalSpace S] [TopologicalSpace Ec] [Group G] [CircularOrder C]
  [MulAction G C] [MulAction G Ec] [SimplyConnectedSpace Ec] {p : Ec → S} {cusp : C → Filter Ec}
  (T : IdealTriangulation G p cusp ι)

/-- The oriented lifted edges. -/
def edgeEnds : SubMulAction G (C × C) where
  carrier := {e | T.IsEdge s(e.1, e.2)}
  smul_mem' g _ h := (T.isEdge_smul_iff g).2 h

/-- The oriented edges: the orbits of oriented lifted edges. -/
abbrev OrientedEdges : Type _ :=
  MulAction.orbitRel.Quotient G T.edgeEnds

/-- Each index gives two oriented edges. -/
theorem card_orientedEdges [Finite ι] : Nat.card T.OrientedEdges = 2 * Nat.card ι := by
  have := T.isFareyAction
  choose s hs using T.exists_label_eq
  have hx : ∀ i, ∃ e : C × C, s i = s(e.1, e.2) := fun i => by
    induction s i using Sym2.ind with
    | _ a b => exact ⟨(a, b), rfl⟩
  choose e he using hx
  have hed : ∀ i, T.IsEdge s((e i).1, (e i).2) := fun i =>
    he i ▸ T.isEdge_of_label_eq_some (hs i)
  let f : ι × Bool → T.OrientedEdges := fun p =>
    if p.2 then Quotient.mk _ ⟨e p.1, hed p.1⟩
    else Quotient.mk _ ⟨(e p.1).swap, T.isEdge_comm.1 (hed p.1)⟩
  have hinj : Function.Injective f := by
    have key : ∀ (i j : ι) (g : G), g • e i = e j ∨ g • e i = (e j).swap → i = j ∧ g = 1 := by
      intro i j g h
      have hm : Sym2.map (fun c => g • c) (s i) = s j := by
        rw [he i, he j]
        rcases h with h | h <;>
          simp [Sym2.map_mk, ← Prod.smul_fst, ← Prod.smul_snd, h, Sym2.eq_swap]
      obtain rfl : i = j := by
        have := T.label_smul g (s i)
        rw [hm, hs, hs, Option.some.injEq] at this
        exact this.symm
      exact ⟨rfl, eq_one_of_map_smul_eq (T.isSimplePair_of_isEdge
        (T.isEdge_of_label_eq_some (hs i))).1 hm⟩
    rintro ⟨i, b⟩ ⟨j, b'⟩ h
    have h' : ∀ i, (e i).swap ≠ e i := fun i h' => (hed i).ne (congrArg Prod.snd h')
    cases b <;> cases b' <;> simp only [f, if_true, if_false, Bool.false_eq_true] at h <;>
      obtain ⟨g, hg⟩ := Quotient.exact h <;> replace hg := congrArg Subtype.val hg <;>
      simp only [SubMulAction.val_smul] at hg
    · obtain ⟨rfl, -⟩ := key j i g (Or.inl (Prod.swap_injective hg))
      rfl
    · obtain ⟨rfl, rfl⟩ := key j i g (Or.inr hg)
      exact absurd (hg.symm.trans (one_smul _ _)) (h' j)
    · obtain ⟨rfl, rfl⟩ := key j i g (Or.inr (congrArg Prod.swap hg))
      exact absurd ((one_smul _ _).symm.trans hg) (h' j)
    · obtain ⟨rfl, -⟩ := key j i g (Or.inl hg)
      rfl
  have hsurj : Function.Surjective f := fun x => by
    induction x using Quotient.inductionOn with
    | _ t =>
      obtain ⟨⟨a, b⟩, ht⟩ := t
      obtain ⟨i, hi⟩ := T.isEdge_iff_exists.1 ht
      obtain ⟨g, hg⟩ := T.exists_smul_eq _ _ _ (hs i) hi
      rw [he, Sym2.map_mk] at hg
      rcases Sym2.eq_iff.1 hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨(i, true), (Quotient.sound (s := MulAction.orbitRel G T.edgeEnds)
          (MulAction.mem_orbit_iff.2 ⟨g, Subtype.ext (Prod.ext h1 h2)⟩)).symm⟩
      · exact ⟨(i, false), (Quotient.sound (s := MulAction.orbitRel G T.edgeEnds)
          (MulAction.mem_orbit_iff.2 ⟨g, Subtype.ext (Prod.ext h2 h1)⟩)).symm⟩
  rw [← Nat.card_eq_of_bijective f ⟨hinj, hsurj⟩, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]

variable [IsFareyAction G C] {A : Set (ArcOrbit C G)} (hA : A.Pairwise ArcOrbit.Compatible)
  (hAT : ∀ s, IsFamilyLift A s → T.IsEdge s(s.1, s.2))
  (hinner : ∀ a b : C, a ≠ b → ∃ c, SBtw.sbtw a c b)
  (E : Equiv.Perm (familyLifts A)) (hE : ∀ s : familyLifts A, IsNext A (s : C × C) (E s : C × C))
  (hsmul : ∀ (g : G) (s : familyLifts A), E (g • s) = g • E s)
  (rep : OrientedArcs A → familyLifts A) (ctr : familyLifts A → C)
  (hrep : ∀ o (i : ℤ), rep ((orbitPerm E hsmul ^ i) o) = rep o)
  (hcyc : ∀ o, (orbitPerm E hsmul).SameCycle (Quotient.mk _ (rep o)) o)
  (hctr : ∀ o, IsCentre (chainOf E (rep o)) (ctr (rep o)))
  (hper : ∀ o (i : ℤ),
    (orbitPerm E hsmul ^ i) (Quotient.mk _ (rep o)) = Quotient.mk _ (rep o) →
      ∃ h : G, h • ctr (rep o) = ctr (rep o) ∧
        ∀ l, chainOf E (rep o) (l + i) = h • chainOf E (rep o) l)

/-- Some translate of the triangle lies in a region. -/
def InSomeRegion (v x y : C) : Prop :=
  ∃ (o : OrientedArcs A) (g : G), InRegion (chainOf E (rep o)) (ctr (rep o)) (g • v) ∧
    InRegion (chainOf E (rep o)) (ctr (rep o)) (g • x) ∧
    InRegion (chainOf E (rep o)) (ctr (rep o)) (g • y)

include hA hAT hE hctr in
/-- A cusp joined by edges to two points of a region lies in it unless they bound a side. -/
theorem inRegion_of_isEdge (o : OrientedArcs A) {v x w : C}
    (hv : InRegion (chainOf E (rep o)) (ctr (rep o)) v)
    (hx : InRegion (chainOf E (rep o)) (ctr (rep o)) x) (hne : v ≠ x)
    (h1 : T.IsEdge s(v, w)) (h2 : T.IsEdge s(x, w)) :
    InRegion (chainOf E (rep o)) (ctr (rep o)) w ∨
      ∃ j, SBtw.sbtw (chainOf E (rep o) (j + 1)) w (chainOf E (rep o) j) ∧
        ((v = chainOf E (rep o) j ∧ x = chainOf E (rep o) (j + 1)) ∨
          (v = chainOf E (rep o) (j + 1) ∧ x = chainOf E (rep o) j)) :=
  (hctr o).inRegion hA (isBoundaryChain_chainOf E hE _) hv hx hne
    (fun j => (hAT _ ((isBoundaryChain_chainOf E hE _).isLift j)).not_crosses h1)
    (fun j => (hAT _ ((isBoundaryChain_chainOf E hE _).isLift j)).not_crosses h2)

include hA hAT hE hcyc hctr in
/-- The triangle on the left of a lift lies in its region. -/
theorem inSomeRegion_of_isLift {v x y : C} (h : IsCorner T.label v x y)
    (hl : IsFamilyLift A (x, v)) : InSomeRegion E rep ctr v x y := by
  set o : OrientedArcs A := Quotient.mk _ ⟨(x, v), hl⟩ with ho
  obtain ⟨i, hi⟩ := hcyc o
  rw [orbitPerm_zpow_mk, ho] at hi
  obtain ⟨g, hg⟩ := Quotient.exact hi
  replace hg := congrArg Subtype.val hg
  simp only [SubMulAction.val_smul, coe_zpow_eq E hE, Prod.smul_mk] at hg
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hg
  simp only [← ho] at e1 e2
  have hz := isBoundaryChain_chainOf E hE (rep o)
  refine ⟨o, g, Or.inr ⟨i + 1, e2⟩, Or.inr ⟨i, e1⟩, ?_⟩
  have hne : g • v ≠ g • x := by
    rw [e1, e2]
    exact (hz.ne_succ i).symm
  rcases T.inRegion_of_isEdge hA hAT E hE rep ctr hctr o (Or.inr ⟨i + 1, e2⟩) (Or.inr ⟨i, e1⟩) hne
    (T.isEdge_comm.1 ((T.isEdge_smul_iff g).2 h.2.2.2)) ((T.isEdge_smul_iff g).2 h.2.2.1) with k |
    ⟨j, hj, ⟨k1, k2⟩ | ⟨k1, k2⟩⟩
  · exact k
  · exact absurd ⟨e1.symm.trans k2, e2.symm.trans k1⟩ (hz.not_reverse hA i j)
  · have hb := (sbtw_smul_iff g).2 h.1
    rw [k1, k2] at hb
    exact absurd hj (sbtw_asymm (sbtw_cyclic_left hb))

include hA hAT hinner hE hcyc hctr in
/-- Every triangle lies in some region. -/
theorem inSomeRegion_of_isCorner (hne : ∃ s, IsFamilyLift A s) {v x y : C}
    (h : IsCorner T.label v x y) : InSomeRegion E rep ctr v x y := by
  obtain ⟨⟨a, b⟩, hl⟩ := hne
  have hab : a ≠ b := (hAT _ hl).ne
  obtain ⟨c, hc⟩ := hinner a b hab
  obtain ⟨z, hz, hz1, hz2⟩ := T.exists_face (hAT _ hl) hc
  have h0 : IsCorner T.label b a z :=
    ⟨sbtw_cyclic_left (sbtw_cyclic_left hz), T.isEdge_comm.1 (hAT _ hl), hz1, hz2⟩
  refine T.forall_isCorner h0 (T.inSomeRegion_of_isLift hA hAT E hE hsmul rep ctr hcyc hctr h0 hl)
    (fun v x y _ ⟨o, g, k1, k2, k3⟩ => ⟨o, g, k2, k3, k1⟩) ?_ h
  intro v x y z hcor hnew ⟨o, g, k1, k2, _⟩
  by_cases hl' : IsFamilyLift A (v, x)
  · exact T.inSomeRegion_of_isLift hA hAT E hE hsmul rep ctr hcyc hctr hnew hl'
  have hvx : g • v ≠ g • x :=
    ((T.isEdge_smul_iff g).2 (T.isEdge_comm.1 hnew.2.1)).ne
  rcases T.inRegion_of_isEdge hA hAT E hE rep ctr hctr o k1 k2 hvx
    ((T.isEdge_smul_iff g).2 hnew.2.2.1) (T.isEdge_comm.1 ((T.isEdge_smul_iff g).2 hnew.2.2.2))
    with k | ⟨j, -, k⟩
  · exact ⟨o, g, k2, k1, k⟩
  refine absurd ?_ hl'
  have hj : IsFamilyLift A (g • v, g • x) := by
    rcases k with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact (isBoundaryChain_chainOf E hE _).isLift j
    · exact ((isBoundaryChain_chainOf E hE _).isLift j).swap
  simpa using hj.smul g⁻¹

include hA hAT hinner hE hrep hcyc hctr hper in
/-- **The count of triangles.** -/
theorem card_orientedEdges_le (hfin : A.Finite) (hne : ∃ s, IsFamilyLift A s) :
    Nat.card T.OrientedEdges ≤ 3 * Nat.card {o : OrientedArcs A //
      o = Quotient.mk _ (rep o) → ctr (rep o) ≠ chainOf E (rep o) 0} := by
  have : Finite (OrientedArcs A) := finite_orientedArcs hfin
  let side : Fin 3 → C × C × C → C × C := fun i t => ![(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] i
  have hex : ∀ q : T.OrientedEdges, ∃ oi : {o : OrientedArcs A //
      o = Quotient.mk _ (rep o) → ctr (rep o) ≠ chainOf E (rep o) 0} × Fin 3,
      ∃ (e : T.edgeEnds) (j : ℤ) (d a : C), Quotient.mk _ e = q ∧
        IsMiddle (ctr (rep oi.1.1)) (chainOf E (rep oi.1.1) j) d a ∧
        IsCorner T.label (chainOf E (rep oi.1.1) j) d a ∧
        (orbitPerm E hsmul ^ j) (Quotient.mk _ (rep oi.1.1)) = oi.1.1 ∧
        (e : C × C) = side oi.2 (chainOf E (rep oi.1.1) j, d, a) := by
    intro q
    induction q using Quotient.inductionOn with
    | _ e =>
      obtain ⟨⟨v, x⟩, he⟩ := e
      obtain ⟨c, hc⟩ := hinner x v (Ne.symm (T.isEdge_comm.1 he).ne.symm)
      obtain ⟨y, hy, hy1, hy2⟩ := T.exists_face (T.isEdge_comm.1 he) hc
      have hcor : IsCorner T.label v x y :=
        ⟨sbtw_cyclic_right hy, he, hy1, hy2⟩
      obtain ⟨o, g, k1, k2, k3⟩ :=
        T.inSomeRegion_of_isCorner hA hAT hinner E hE hsmul rep ctr hcyc hctr hne hcor
      have he' : T.IsEdge s(g • v, g • x) := (T.isEdge_smul_iff g).2 he
      have hcls : Quotient.mk (MulAction.orbitRel G T.edgeEnds) ⟨(g • v, g • x), he'⟩ =
          Quotient.mk _ ⟨(v, x), he⟩ := Quotient.sound ⟨g, rfl⟩
      have hg : IsCorner T.label (g • v) (g • x) (g • y) := ⟨(sbtw_smul_iff g).2 hcor.1, he',
        (T.isEdge_smul_iff g).2 hcor.2.2.1, (T.isEdge_smul_iff g).2 hcor.2.2.2⟩
      have hg1 : IsCorner T.label (g • x) (g • y) (g • v) :=
        ⟨sbtw_cyclic_left hg.1, hg.2.2.1, hg.2.2.2, hg.2.1⟩
      have hg2 : IsCorner T.label (g • y) (g • v) (g • x) :=
        ⟨sbtw_cyclic_right hg.1, hg.2.2.2, hg.2.1, hg.2.2.1⟩
      obtain ⟨b, d, a, r, hb, hm, hk, hs⟩ : ∃ (b d a : C) (r : Fin 3),
          InRegion (chainOf E (rep o)) (ctr (rep o)) b ∧ IsMiddle (ctr (rep o)) b d a ∧
            IsCorner T.label b d a ∧ (g • v, g • x) = side r (b, d, a) := by
        rcases exists_isMiddle (ctr (rep o)) hg.1 with hm | hm | hm
        · exact ⟨_, _, _, 0, k1, hm, hg, rfl⟩
        · exact ⟨_, _, _, 2, k2, hm, hg1, rfl⟩
        · exact ⟨_, _, _, 1, k3, hm, hg2, rfl⟩
      obtain ⟨j, rfl⟩ := hb.resolve_left hm.ne
      have hrr : rep (Quotient.mk _ (rep o)) = rep o := by
        obtain ⟨l, hl⟩ := hcyc o
        conv_rhs => rw [← hl, hrep]
      have hr : rep ((orbitPerm E hsmul ^ j) (Quotient.mk _ (rep o))) = rep o := by
        rw [hrep, hrr]
      refine ⟨(⟨(orbitPerm E hsmul ^ j) (Quotient.mk _ (rep o)), fun heq => ?_⟩, r),
        ⟨(g • v, g • x), he'⟩, j, d, a, hcls, ?_⟩
      · rw [hr] at heq ⊢
        obtain ⟨h, hh, hsh⟩ := hper o j heq
        intro e
        refine hm.ne ?_
        rw [← zero_add j, hsh, ← e, hh]
      · dsimp only
        rw [hr]
        exact ⟨hm, hk, rfl, hs⟩
  choose f hf using hex
  refine (Nat.card_le_card_of_injective f fun q q' hqq => ?_).trans (le_of_eq ?_)
  · obtain ⟨e, j, d, a, rfl, hm, hc, hj, he⟩ := hf q
    obtain ⟨e', j', d', a', rfl, hm', hc', hj', he'⟩ := hf q'
    rw [← hqq] at hm' hc' hj' he'
    generalize (f (Quotient.mk _ e)) = oi at hm hc hj he hm' hc' hj' he'
    have hd : (orbitPerm E hsmul ^ (j' - j)) (Quotient.mk _ (rep oi.1.1)) =
        Quotient.mk _ (rep oi.1.1) := by
      refine (orbitPerm E hsmul ^ j).injective ?_
      rw [← Equiv.Perm.mul_apply, ← zpow_add, add_sub_cancel, hj, hj']
    obtain ⟨h, hh, hsh⟩ := hper _ _ hd
    have hb : h • chainOf E (rep oi.1.1) j = chainOf E (rep oi.1.1) j' := by
      rw [← hsh, add_sub_cancel]
    have hmh : IsMiddle (ctr (rep oi.1.1)) (chainOf E (rep oi.1.1) j') (h • d) (h • a) := by
      obtain ⟨m1, m2⟩ := hm
      rw [← hb, ← hh]
      exact ⟨(sbtw_smul_iff h).2 m1, m2.imp (congrArg (h • ·)) (sbtw_smul_iff h).2⟩
    have hd1 := (T.isEdge_smul_iff h).2 hc.2.1
    have hd2 := T.isEdge_comm.1 ((T.isEdge_smul_iff h).2 hc.2.2.2)
    have hd3 := (T.isEdge_smul_iff h).2 hc.2.2.1
    rw [hb] at hd1 hd2
    obtain ⟨rfl, rfl⟩ := hmh.unique hm' (hd3.not_crosses hc'.2.1)
      (hd3.not_crosses (T.isEdge_comm.1 hc'.2.2.2))
      (IsEdge.not_crosses hc'.2.2.1 hd1) (IsEdge.not_crosses hc'.2.2.1 hd2)
      (hd3.not_crosses hc'.2.2.1)
    refine (Quotient.sound (s := MulAction.orbitRel G T.edgeEnds)
      (MulAction.mem_orbit_iff.2 ⟨h, Subtype.ext ?_⟩)).symm
    rw [SubMulAction.val_smul, he, he', ← hb]
    generalize oi.2 = r
    fin_cases r <;> rfl
  · rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin, mul_comm]

end IdealTriangulation

end FareySet
