import Canon.WFoam.SKTGStructure

/-!
# Nets: trivalent graphs up to orientation switches

A net records a graph without crossings by the list of the pairs of ends that its edges join and
by the family of each vertex. The two families are what the orientation switches keep: a vertex
is in the family `true` when it is positive with its legs `1` and `2` in the same sense, or
negative with these legs in opposite senses. A net is drawn with every edge directed from the
first to the second end of its pair. A property of skeleta that the orientation switches keep
then depends only on the unordered pairs of a net.

## Main definitions

* `WFoamB.SKTG.Net`, `WFoamB.SKTG.Net.draw`, `WFoamB.SKTG.Net.WF`.
* `WFoamB.SKTG.Closed`: a property of skeleta that is stable under the operations.
* `WFoamB.SKTG.Net.Holds`: the drawn net has the property.

## Main results

* `WFoamB.SKTG.Net.Holds.congr`: the property depends only on the unordered pairs.
* `WFoamB.SKTG.exists_net`: a graph without caps and wens is a drawn net.
-/

namespace WFoamB

namespace SKTG

open Diagram

/-- A graph without crossings up to orientation switches: the number of tangle ends, the family
of each vertex, the pairs of ends joined by edges and the number of closed components. -/
structure Net where
  /-- The number of tangle ends. -/
  ends : ℕ
  /-- The families of the vertices. -/
  fams : List Bool
  /-- The pairs of ends joined by the edges. -/
  pairs : List (End × End)
  /-- The number of closed components. -/
  loops : ℕ
  deriving DecidableEq

namespace Net

/-- The edge at the end `e` points towards it, in the drawn net. -/
def into (L : List (End × End)) (e : End) : Bool :=
  decide (e ∈ L.map Prod.snd)

/-- The signs of the vertices of the drawn net. -/
def signs (U : Net) : List Bool :=
  (List.range U.fams.length).map fun v =>
    U.fams.getD v true == (into U.pairs (End.leg v 1) == into U.pairs (End.leg v 2))

/-- The graph that a net stands for, with each edge directed from the first end of its pair to
the second. -/
def draw (U : Net) : Diagram Unit :=
  Diagram.mk U.ends U.signs 0 (U.pairs.map fun p => (p.1, [], p.2))
    (List.replicate U.loops []) []

/-- The unordered pair of ends of an edge. -/
def edge (p : End × End) : Sym2 End :=
  s(p.1, p.2)

/-- All ends of the pairs. -/
def ports (L : List (End × End)) : List End :=
  L.flatMap fun p => [p.1, p.2]

/-- A net is well formed when its pairs join every end of the skeleton exactly once. -/
def WF (U : Net) : Prop :=
  (ports U.pairs).Perm (skelEnds U.ends U.fams.length 0)

instance (U : Net) : Decidable U.WF := by
  unfold WF
  infer_instance

@[simp] theorem ports_cons (p : End × End) (L : List (End × End)) :
    ports (p :: L) = p.1 :: p.2 :: ports L :=
  rfl

@[simp] theorem ports_nil : ports [] = [] :=
  rfl

theorem ports_append (L M : List (End × End)) : ports (L ++ M) = ports L ++ ports M :=
  List.flatMap_append

theorem ports_perm {L M : List (End × End)} (h : L.Perm M) : (ports L).Perm (ports M) :=
  h.flatMap_right _

theorem mem_ports_fst {L : List (End × End)} {p : End × End} (h : p ∈ L) : p.1 ∈ ports L :=
  List.mem_flatMap.2 ⟨p, h, List.mem_cons_self⟩

theorem mem_ports_snd {L : List (End × End)} {p : End × End} (h : p ∈ L) : p.2 ∈ ports L :=
  List.mem_flatMap.2 ⟨p, h, List.mem_cons_of_mem _ List.mem_cons_self⟩

/-- Nets with the same unordered pairs have the same ends. -/
theorem ports_perm_edge {A B : List (End × End)} (h : (A.map edge).Perm (B.map edge)) :
    (ports A).Perm (ports B) := by
  induction A generalizing B with
  | nil => rw [List.map_eq_nil_iff.1 (List.nil_perm.1 h)]
  | cons x A ih =>
    obtain ⟨y, hy, hxy⟩ := List.mem_map.1 (h.mem_iff.1 List.mem_cons_self)
    have hA : (A.map edge).Perm ((B.erase y).map edge) := by
      have := h.trans ((List.perm_cons_erase hy).map edge)
      rw [List.map_cons, List.map_cons, hxy] at this
      exact this.cons_inv
    refine List.Perm.trans ?_ (ports_perm (List.perm_cons_erase hy)).symm
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    rcases Sym2.eq_iff.1 (show s(a, b) = s(c, d) from hxy.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ((ih hA).cons _).cons _
    · exact (((ih hA).cons _).cons _).trans (List.Perm.swap _ _ _)

theorem length_signs (U : Net) : U.signs.length = U.fams.length := by
  simp [signs]

theorem skeletonEnds_draw (U : Net) :
    U.draw.skeletonEnds = skelEnds U.ends U.fams.length 0 := by
  simp [skeletonEnds_eq, draw, length_signs]

theorem strandEnds_draw (U : Net) : U.draw.strandEnds = ports U.pairs := by
  simp [Diagram.strandEnds, draw, ports, List.flatMap_map]

theorem marks_draw (U : Net) : U.draw.marks = [] := by
  simp [Diagram.marks, Diagram.words, draw, List.flatten_eq_nil_iff]

/-- A well formed net is drawn as a graph. -/
theorem WF.isGraph {U : Net} (h : U.WF) : IsGraph U.draw := by
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · rw [strandEnds_draw, skeletonEnds_draw]
    exact h
  · rw [marks_draw]
    rfl

theorem WF.hasSkeleton {U : Net} (h : U.WF) : U.draw.HasSkeleton :=
  h.isGraph.1.1

theorem WF.nodup {U : Net} (h : U.WF) : (ports U.pairs).Nodup := by
  rw [← strandEnds_draw]
  exact h.hasSkeleton.nodup_strandEnds

/-- The ends of a well formed net are tangle ends and legs of its vertices. -/
theorem WF.bound {U : Net} (h : U.WF) {e : End} (he : e ∈ ports U.pairs) :
    (∃ i < U.ends, e = End.tangle i) ∨ ∃ v < U.fams.length, ∃ l, e = End.leg v l := by
  have := h.subset he
  simp only [skelEnds, List.range_zero, List.map_nil, List.append_nil, List.mem_append,
    List.mem_map, List.mem_range, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at this
  rcases this with ⟨i, hi, rfl⟩ | ⟨v, hv, rfl | rfl | rfl⟩
  · exact Or.inl ⟨i, hi, rfl⟩
  all_goals exact Or.inr ⟨v, hv, _, rfl⟩

theorem WF.of_perm {U V : Net} (h : U.WF) (he : V.ends = U.ends)
    (hf : V.fams.length = U.fams.length) (hp : (ports V.pairs).Perm (ports U.pairs)) : V.WF := by
  rw [WF, he, hf]
  exact hp.trans h

end Net

/-- A property of skeleta is closed when it is stable under the operations with one input and,
for skeleta that fit, under those with two. -/
structure Closed (P : Skeleton → Prop) : Prop where
  /-- Stability under the switches and the unzips. -/
  unary : ∀ i s, P s → P (Skeleton.unary i s)
  /-- Stability under the insertions, the union and the stick-ons. -/
  binary : ∀ j g f, IsGraph g → IsGraph f → Fits j g f → P (Quot.mk _ g) → P (Quot.mk _ f) →
    P (Skeleton.binary j (Quot.mk _ g) (Quot.mk _ f))

variable {P : Skeleton → Prop}

/-- A closed property of a graph passes to the result of an operation with one input. -/
theorem Closed.of_unary (hP : Closed P) {g g' : Diagram Unit} (i : Op₁) (hg : IsGraph g)
    (e : Relisted (graphUnary i g) g') (hg' : IsGraph g') (h : P (Quot.mk _ g)) :
    P (Quot.mk _ g') := by
  have h' := hP.unary i _ h
  have hv : (graphUnary i g).Valid := valid_of_relisted (relisted_symm' e) hg'.1
  have e1 : properOp (graphUnary i) g = graphUnary i g := by
    rw [properOp, proper_eq hg.1, if_pos hv]
  have e2 : Skeleton.unary i (Quot.mk _ g) = Quot.mk _ g' := by
    show Quot.mk _ (properOp (graphUnary i) g) = _
    rw [e1]
    exact Quot.sound ⟨⟨hv, chords_graphUnary i hg.2⟩, e⟩
  rw [← e2]
  exact h'

/-- A closed property of two graphs passes to the result of an operation with two inputs. -/
theorem Closed.of_binary (hP : Closed P) {g f g' : Diagram Unit} (j : Op₂) (hg : IsGraph g)
    (hf : IsGraph f) (hfit : Fits j g f) (e : Relisted (glue j g f) g') (hg' : IsGraph g')
    (h₁ : P (Quot.mk _ g)) (h₂ : P (Quot.mk _ f)) : P (Quot.mk _ g') := by
  have h' := hP.binary j g f hg hf hfit h₁ h₂
  have hv : (glue j g f).Valid := valid_of_relisted (relisted_symm' e) hg'.1
  have e2 : Skeleton.binary j (Quot.mk _ g) (Quot.mk _ f) = Quot.mk _ g' := by
    show graphBin j g f = _
    rw [graphBin, if_pos ⟨hg, hf⟩, properBin, proper_eq hg.1, proper_eq hf.1, if_pos hv]
    exact Quot.sound ⟨⟨hv, chords_glue_graph j hg hf⟩, e⟩
  rw [← e2]
  exact h'

namespace Net

/-- The drawn net has the property. -/
def Holds (P : Skeleton → Prop) (U : Net) : Prop :=
  P (Quot.mk _ U.draw)

theorem into_perm {L M : List (End × End)} (h : L.Perm M) (e : End) : into L e = into M e := by
  simp [into, (h.map Prod.snd).mem_iff]

theorem relisted_draw_perm {k n : ℕ} {fs : List Bool} {L M : List (End × End)} (h : L.Perm M) :
    Relisted (draw ⟨k, fs, L, n⟩) (draw ⟨k, fs, M, n⟩) := by
  refine ⟨rfl, ?_, rfl, rfl, (h.map _).symm, rfl⟩
  simp only [draw, vertices_mk, signs]
  exact List.map_congr_left fun v _ => by rw [into_perm h, into_perm h]

/-- The order of the pairs does not matter. -/
theorem Holds.perm {k n : ℕ} {fs : List Bool} {L M : List (End × End)} (h : L.Perm M)
    (hw : WF ⟨k, fs, L, n⟩) (hL : Holds P ⟨k, fs, L, n⟩) : Holds P ⟨k, fs, M, n⟩ := by
  have e : (Quot.mk _ (draw ⟨k, fs, L, n⟩) : Skeleton) = Quot.mk _ (draw ⟨k, fs, M, n⟩) :=
    Quot.sound ⟨hw.isGraph, relisted_draw_perm h⟩
  unfold Holds at hL ⊢
  exact e ▸ hL

theorem length_flipAt (e : End) (vs : List Bool) : (flipAt e vs).length = vs.length := by
  rcases e with i | ⟨v, l⟩ | c
  · rfl
  · show (if l = 0 then vs else vs.modify v not).length = _
    split <;> simp
  · rfl

theorem getD_flipAt (e : End) (vs : List Bool) {v : ℕ} (hv : v < vs.length) :
    (flipAt e vs).getD v true =
      (vs.getD v true ^^ (decide (e = End.leg v 1) || decide (e = End.leg v 2))) := by
  rcases e with i | ⟨u, l⟩ | c
  · have h : ∀ l : Leg, (End.tangle i = End.leg v l) = False := fun l =>
      eq_false fun h => Sum.inl_ne_inr h
    change vs.getD v true = (vs.getD v true ^^
      (decide (End.tangle i = End.leg v 1) || decide (End.tangle i = End.leg v 2)))
    simp [h]
  · change ((if l = 0 then vs else vs.modify u not)).getD v true =
      (vs.getD v true ^^ (decide (End.leg u l = End.leg v 1) || decide (End.leg u l = End.leg v 2)))
    by_cases hu : u = v
    · subst hu
      fin_cases l <;> simp [leg_inj, List.getD_eq_getElem?_getD, hv]
    · split <;> simp [leg_inj, hu, List.getD_eq_getElem?_getD]
  · change vs.getD v true = (vs.getD v true ^^
      (decide (End.cap c = End.leg v 1) || decide (End.cap c = End.leg v 2)))
    simp [(leg_ne_cap v _ c).symm]

/-- Switching the edge of the first pair. -/
theorem relisted_switch {k n : ℕ} {fs : List Bool} {a b : End} {L : List (End × End)}
    (hw : WF ⟨k, fs, (a, b) :: L, n⟩) :
    Relisted (switchWith id a (draw ⟨k, fs, (a, b) :: L, n⟩)) (draw ⟨k, fs, (b, a) :: L, n⟩) := by
  have hn := hw.nodup
  simp only [ports_cons, List.nodup_cons, List.mem_cons, not_or] at hn
  obtain ⟨⟨hab, ha⟩, hb, -⟩ := hn
  have hL : ∀ p ∈ L, p ≠ (a, b) := fun p hp e => by
    subst e
    exact ha (mem_ports_fst hp)
  have hf : (draw ⟨k, fs, (a, b) :: L, n⟩).strandAt a = some (a, [], b) := by
    simp [Diagram.strandAt, draw]
  have hmap : (L.map fun p => ((p.1, [], p.2) : Strand)).map
      (fun t => if t = (a, [], b) then (b, [], a) else t) = L.map fun p => (p.1, [], p.2) := by
    rw [List.map_map]
    refine List.map_congr_left fun p hp => if_neg fun e => hL p hp ?_
    exact Prod.ext (congrArg Prod.fst e :) (congrArg (fun t : Strand => t.2.2) e :)
  unfold switchWith
  rw [hf]
  simp only [Diagram.switch, hf]
  refine ⟨rfl, ?_, rfl, rfl, List.Perm.of_eq ?_, rfl⟩
  · simp only [draw, vertices_mk, setVertices, setStrands, setChords]
    refine List.ext_getElem (by simp [length_flipAt, length_signs]) fun v h1 h2 => ?_
    have hv : v < fs.length := by simpa [length_signs] using h1
    have hs : v < (flipAt a (signs ⟨k, fs, (a, b) :: L, n⟩)).length := by
      simpa [length_flipAt, length_signs] using hv
    rw [← List.getD_eq_getElem _ true h1, ← List.getD_eq_getElem _ true h2, getD_flipAt _ _ hs,
      getD_flipAt _ _ (by simpa [length_signs] using hv)]
    have key : ∀ (l : Leg) (c : End), c = End.leg v l → (a = c → into L c = false) ∧
        (b = c → into L c = false) := fun l c _ => by
      constructor <;> rintro rfl <;> simp only [into, decide_eq_false_iff_not, List.mem_map,
        not_exists, not_and] <;> intro p hp e
      · exact ha (e ▸ mem_ports_snd hp)
      · exact hb (e ▸ mem_ports_snd hp)
    obtain ⟨k1, k1'⟩ := key 1 _ rfl
    obtain ⟨k2, k2'⟩ := key 2 _ rfl
    have h12 : End.leg v 1 ≠ End.leg v 2 := fun e => absurd (leg_inj.1 e).2 (by decide)
    have hi : ∀ (x y : End) (c : End),
        into ((x, y) :: L) c = (decide (y = c) || into L c) := fun x y c => by
      simp only [into, List.map_cons, List.mem_cons, Bool.decide_or]
      simp [eq_comm]
    simp only [signs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv,
      Option.map_some, Option.getD_some, hi]
    have h1' : a = End.leg v 1 → ¬b = End.leg v 1 := fun e e' => hab (e.trans e'.symm)
    have h2' : a = End.leg v 2 → ¬b = End.leg v 2 := fun e e' => hab (e.trans e'.symm)
    have bool : ∀ A B C D J J' F : Bool, (A → B = false) → (C → D = false) → (A → C = false) →
        (B → D = false) → (A → J = false) → (B → J = false) → (C → J' = false) →
        (D → J' = false) →
        (F == ((A || J) == (C || J'))) =
          (((F == ((B || J) == (D || J'))) ^^ (A || C)) ^^ (B || D)) := by
      intro A B C D J J' F
      cases A <;> cases B <;> cases C <;> cases D <;> cases J <;> cases J' <;> cases F <;> simp
    exact bool (decide (a = End.leg v 1)) (decide (b = End.leg v 1)) (decide (a = End.leg v 2))
      (decide (b = End.leg v 2)) _ _ _ (by simpa using h1') (by simpa using h2')
      (by simpa using fun e e' => h12 (e.symm.trans e'))
      (by simpa using fun e e' => h12 (e.symm.trans e'))
      (by simpa using k1) (by simpa using k1') (by simpa using k2) (by simpa using k2')
  · simp [draw, hmap]

/-- The direction of the first pair does not matter. -/
theorem Holds.flip (hP : Closed P) {k n : ℕ} {fs : List Bool} {a b : End}
    {L : List (End × End)} (hw : WF ⟨k, fs, (a, b) :: L, n⟩)
    (h : Holds P ⟨k, fs, (a, b) :: L, n⟩) : Holds P ⟨k, fs, (b, a) :: L, n⟩ :=
  hP.of_unary (Sum.inl (Sum.inl a)) hw.isGraph (relisted_switch hw)
    (hw.of_perm rfl rfl (List.Perm.swap _ _ _) : WF ⟨k, fs, (b, a) :: L, n⟩).isGraph h

/-- A net does not depend on the order of its pairs nor on their directions. -/
theorem Holds.congr (hP : Closed P) {k n : ℕ} {fs : List Bool} {L M : List (End × End)}
    (h : (L.map edge).Perm (M.map edge)) (hw : WF ⟨k, fs, L, n⟩)
    (hL : Holds P ⟨k, fs, L, n⟩) : Holds P ⟨k, fs, M, n⟩ := by
  suffices H : ∀ pre L M : List (End × End), (L.map edge).Perm (M.map edge) →
      WF ⟨k, fs, L ++ pre, n⟩ → Holds P ⟨k, fs, L ++ pre, n⟩ → Holds P ⟨k, fs, M ++ pre, n⟩ by
    simpa using H [] L M h (by simpa using hw) (by simpa using hL)
  intro pre L M
  induction M generalizing pre L with
  | nil =>
    intro h _ hL
    rw [List.map_eq_nil_iff.1 (List.perm_nil.1 h)] at hL
    exact hL
  | cons q M ih =>
    intro h hw hL
    obtain ⟨p, hp, hpq⟩ := List.mem_map.1 (h.mem_iff.2 List.mem_cons_self)
    have e : (L ++ pre).Perm (p :: (L.erase p ++ pre)) :=
      ((List.perm_cons_erase hp).append_right pre).trans (List.Perm.refl _)
    have hw1 : WF ⟨k, fs, p :: (L.erase p ++ pre), n⟩ := hw.of_perm rfl rfl (ports_perm e.symm)
    have h1 := hL.perm e hw
    have h2 : Holds P ⟨k, fs, q :: (L.erase p ++ pre), n⟩ ∧
        WF ⟨k, fs, q :: (L.erase p ++ pre), n⟩ := by
      obtain ⟨a, b⟩ := p
      obtain ⟨c, d⟩ := q
      rcases Sym2.eq_iff.1 (show s(a, b) = s(c, d) from hpq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h1, hw1⟩
      · exact ⟨h1.flip hP hw1, hw1.of_perm rfl rfl (List.Perm.swap _ _ _)⟩
    have hM : ((L.erase p).map edge).Perm (M.map edge) := by
      have := ((List.perm_cons_erase hp).map edge).symm.trans h
      rw [List.map_cons, List.map_cons, hpq] at this
      exact this.cons_inv
    have hw2 : WF ⟨k, fs, L.erase p ++ q :: pre, n⟩ :=
      h2.2.of_perm rfl rfl (ports_perm List.perm_middle)
    have h3 := ih (q :: pre) (L.erase p) hM hw2 (h2.1.perm List.perm_middle.symm h2.2)
    exact h3.perm List.perm_middle (hw2.of_perm rfl rfl (by
      simpa [ports_append] using (ports_perm_edge hM.symm).append_right (ports (q :: pre))))

end Net

/-- A graph without caps and wens is a drawn net. -/
theorem exists_net {g : Diagram Unit} (hg : IsGraph g) (hc : g.caps = 0)
    (hw : Mark.wen ∉ g.marks) : ∃ U : Net, U.WF ∧ U.draw = g := by
  have hm : g.marks = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
    have : x ∈ g.marks.filter fun x => x ≠ Mark.wen :=
      List.mem_filter.2 ⟨hx, decide_eq_true fun e => hw (e ▸ hx)⟩
    simpa [hg.2] using hg.1.2.subset this
  have hwords : ∀ w ∈ g.words, w = [] := List.flatten_eq_nil_iff.1 hm
  let L : List (End × End) := g.strands.map fun s => (s.1, s.2.2)
  let fs : List Bool := (List.range g.vertices.length).map fun v =>
    g.vertices.getD v true == (Net.into L (End.leg v 1) == Net.into L (End.leg v 2))
  have hlen : fs.length = g.vertices.length := by simp [fs]
  refine ⟨⟨g.ends, fs, L, g.loops.length⟩, ?_, ?_⟩
  · show (Net.ports L).Perm (skelEnds g.ends fs.length 0)
    rw [hlen, ← hc, ← skeletonEnds_eq]
    refine (List.Perm.of_eq ?_).trans hg.1.1
    simp [Net.ports, L, Diagram.strandEnds, List.flatMap_map]
  · conv_rhs => rw [← mk_eta g]
    simp only [Net.draw, hc, hg.2]
    congr 1
    · refine List.ext_getElem (by simp [Net.signs, hlen]) fun v h1 h2 => ?_
      have hv : v < g.vertices.length := h2
      simp [Net.signs, fs, List.getD_eq_getElem?_getD, hv]
    · rw [List.map_map]
      refine (List.map_congr_left fun s hs => ?_).trans (List.map_id' _)
      have : s.2.1 = [] := hwords _ (List.mem_append_left _ (List.mem_map_of_mem hs))
      exact Prod.ext rfl (Prod.ext this.symm rfl)
    · exact (List.eq_replicate_of_mem fun w hw => hwords w (List.mem_append_right _ hw)).symm

end SKTG

end WFoamB
