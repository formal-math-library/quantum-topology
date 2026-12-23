import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.Matching

/-!
# Matchings of the pieces give matchings of cut diagrams

Two diagrams cut along one arc diagram, with markings filled from markings of their pieces, are
matched by matchings of the pieces: the arcs of the arc diagram, its points at the holes and its
closed arcs are matched with themselves. So what is inside is what is inside the pieces, and
matching less in a piece puts more inside.

## Main definitions

* `FilledMarking.lift`: the matching of the diagrams.

## Main results

* `FilledMarking.hasDistinctBoundary_lift`, `FilledMarking.lift_mono`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open ArcCode BarNatan CutMarking MvPolynomial

section PartialBijections

variable {α α' β β' : Type*}

/-- Partial bijections on two summands. -/
def sumPEquiv (f : α ≃. α') (g : β ≃. β') : α ⊕ β ≃. α' ⊕ β' where
  toFun := Sum.elim (fun a => (f a).map .inl) fun b => (g b).map .inr
  invFun := Sum.elim (fun a => (f.symm a).map .inl) fun b => (g.symm b).map .inr
  inv x y := by
    rcases x with a | b <;> rcases y with a' | b' <;>
      simp [Option.map_eq_some_iff, f.eq_some_iff, g.eq_some_iff]

/-- A family of partial bijections on a sum over indices. -/
def sigmaPEquiv {ι : Type*} {α α' : ι → Type*} (f : ∀ i, α i ≃. α' i) :
    (Σ i, α i) ≃. Σ i, α' i where
  toFun p := (f p.1 p.2).map (Sigma.mk p.1)
  invFun p := ((f p.1).symm p.2).map (Sigma.mk p.1)
  inv x y := by
    obtain ⟨i, a⟩ := x
    obtain ⟨i', a'⟩ := y
    simp only [Option.map_eq_some_iff, Sigma.mk.injEq]
    constructor <;> rintro ⟨z, hz, rfl, h⟩ <;> obtain rfl := eq_of_heq h
    · exact ⟨a', (f i').eq_some_iff.1 hz, rfl, .rfl⟩
    · exact ⟨a, (f i).eq_some_iff.2 hz, rfl, .rfl⟩

lemma sumPEquiv_mono {f f' : α ≃. α'} {g g' : β ≃. β'} (hf : f ≤ f') (hg : g ≤ g') :
    sumPEquiv f g ≤ sumPEquiv f' g' := by
  rintro (a | b) y hy
  · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact Option.map_eq_some_iff.2 ⟨a', hf a a' ha, rfl⟩
  · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact Option.map_eq_some_iff.2 ⟨b', hg b b' hb, rfl⟩

lemma sigmaPEquiv_mono {ι : Type*} {α α' : ι → Type*} {f f' : ∀ i, α i ≃. α' i}
    (h : ∀ i, f i ≤ f' i) : sigmaPEquiv f ≤ sigmaPEquiv f' := by
  rintro ⟨i, a⟩ y hy
  obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.1 hy
  exact Option.map_eq_some_iff.2 ⟨a', h i a a' ha, rfl⟩

lemma trans_mono {γ : Type*} {f f' : α ≃. β} {g g' : β ≃. γ} (hf : f ≤ f') (hg : g ≤ g') :
    f.trans g ≤ f'.trans g' := fun a c h => by
  obtain ⟨b, hb, hc⟩ := (PEquiv.mem_trans _ _ _ _).1 h
  exact (PEquiv.mem_trans _ _ _ _).2 ⟨b, hf a b hb, hg b c hc⟩

/-- A partial bijection carried along two bijections. -/
def congrPEquiv (e : α ≃ α') (e' : β ≃ β') (f : α ≃. β) : α' ≃. β' :=
  e.symm.toPEquiv.trans (f.trans e'.toPEquiv)

lemma congrPEquiv_apply (e : α ≃ α') (e' : β ≃ β') (f : α ≃. β) (a : α) :
    congrPEquiv e e' f (e a) = (f a).map e' := by
  show ((e.symm.toPEquiv (e a)).bind fun x => (f x).bind fun y => e'.toPEquiv y) = _
  rw [Equiv.toPEquiv_apply, Equiv.symm_apply_apply, Option.bind_some]
  cases f a <;> simp

lemma congrPEquiv_mono (e : α ≃ α') (e' : β ≃ β') {f f' : α ≃. β} (h : f ≤ f') :
    congrPEquiv e e' f ≤ congrPEquiv e e' f' :=
  trans_mono le_rfl (trans_mono h le_rfl)

end PartialBijections

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {A : ArcCode k l}
  {T T' : ∀ i, VirtualTangleDiagram (k i)} {D D' : VirtualTangleDiagram l}
  {c : Cut A T D} {c' : Cut A T' D'}
  {hdir : A.IsDirected (fun i => (T i).isInward) D.isInward}
  {hdir' : A.IsDirected (fun i => (T' i).isInward) D'.isInward}
  {ν : ∀ i, Marking (T i)} {ν' : ∀ i, Marking (T' i)}

namespace FilledMarking

variable (F : FilledMarking c hdir ν) (F' : FilledMarking c' hdir' ν')

lemma piecePoint_inj {i i' : Fin d} {v : (ν i).Ring} {v' : (ν i').Ring} (hv : (ν i).IsPoint v)
    (hv' : (ν i').IsPoint v') (h : F.piecePoint i v = F.piecePoint i' v') :
    (⟨i, v⟩ : Σ i, (ν i).Ring) = ⟨i', v'⟩ := by
  rcases hv with ⟨m, rfl⟩ | ⟨j, rfl⟩ <;> rcases hv' with ⟨m', rfl⟩ | ⟨j', rfl⟩ <;>
    simp only [piecePoint_X, piecePoint_C_X] at h <;>
    have h := F.mark.injective (X_injective h)
  · obtain ⟨rfl, hm⟩ := Sigma.mk.inj_iff.1 (Sum.inr_injective (Sum.inr_injective h))
    rw [eq_of_heq hm]
  · exact absurd h Sum.inr_ne_inl
  · exact absurd h Sum.inl_ne_inr
  · obtain ⟨rfl, hm⟩ := Sigma.mk.inj_iff.1 (Sum.inl_injective h)
    rw [eq_of_heq hm]

/-- The matched names: all points at holes and closed arcs, and the matched marks of the pieces. -/
def namesPEquiv (M : ∀ i, MarkingMatching (ν i) (ν' i)) : Name A ν ≃. Name A ν' :=
  sumPEquiv (.refl _) (sumPEquiv (.refl _) (sigmaPEquiv fun i => (M i).marks))

lemma namesPEquiv_piece {M : ∀ i, MarkingMatching (ν i) (ν' i)} (i : Fin d)
    (m : (ν i).InternalMark) (n : Name A ν') :
    n ∈ namesPEquiv M (.inr (.inr ⟨i, m⟩)) ↔
      ∃ m', m' ∈ (M i).marks m ∧ n = .inr (.inr ⟨i, m'⟩) := by
  constructor
  · intro h
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hu
    obtain ⟨m', hm, rfl⟩ := Option.map_eq_some_iff.1 hw
    exact ⟨m', hm, rfl⟩
  · rintro ⟨m', hm, rfl⟩
    exact Option.map_eq_some_iff.2 ⟨_, Option.map_eq_some_iff.2
      ⟨_, Option.map_eq_some_iff.2 ⟨m', hm, rfl⟩, rfl⟩, rfl⟩

lemma pointsMatch_piecePoint {M : ∀ i, MarkingMatching (ν i) (ν' i)} {i : Fin d}
    {v : (ν i).Ring} {v' : (ν' i).Ring} (h : PointsMatch (M i).marks v v') :
    PointsMatch (congrPEquiv F.mark F'.mark (namesPEquiv M)) (F.piecePoint i v)
      (F'.piecePoint i v') := by
  rcases h with ⟨m, m', hm, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
  · refine .inl ⟨_, _, ?_, F.piecePoint_X i m, F'.piecePoint_X i m'⟩
    rw [Option.mem_def, congrPEquiv_apply,
      Option.mem_def.1 ((namesPEquiv_piece i m _).2 ⟨m', hm, rfl⟩)]
    rfl
  · refine .inl ⟨_, _, ?_, F.piecePoint_C_X i j, F'.piecePoint_C_X i j⟩
    rw [Option.mem_def, congrPEquiv_apply]
    rfl

lemma pointsMatch_codePoint {M : ∀ i, MarkingMatching (ν i) (ν' i)} (z : Point k l) :
    PointsMatch (congrPEquiv F.mark F'.mark (namesPEquiv M)) (F.codePoint z)
      (F'.codePoint z) := by
  rcases z with y | o
  · refine .inl ⟨_, _, ?_, rfl, rfl⟩
    rw [Option.mem_def, congrPEquiv_apply]
    rfl
  · exact .inr ⟨o, rfl, rfl⟩

variable (hin : ∀ i, (T' i).isInward = (T i).isInward) (hl : D'.isInward = D.isInward)

include hin hl in
lemma leaves_code_eq (z : Point k l) :
    leaves (T := T) D (.inr z) = leaves (T := T') D' (.inr z) := by
  rcases z with y | o
  · show (!(T y.1).isInward y.2) = !(T' y.1).isInward y.2
    rw [hin]
  · show D.isInward o = D'.isInward o
    rw [hl]

/-- The matched arcs: all of the arc diagram and the matched arcs of the pieces. -/
def arcNamesPEquiv (M : ∀ i, MarkingMatching (ν i) (ν' i)) :
    ArcName A D ν ≃. ArcName A D' ν' :=
  sumPEquiv (sigmaPEquiv fun i => (M i).arcs)
    (sumPEquiv (Equiv.subtypeEquivRight fun z => by rw [leaves_code_eq hin hl z]).toPEquiv
      (.refl _))

/-- The matching of two cut diagrams given by matchings of their pieces. -/
def lift (M : ∀ i, MarkingMatching (ν i) (ν' i)) :
    MarkingMatching F.marking F'.marking where
  crossings := congrPEquiv c.crossing c'.crossing (sigmaPEquiv fun i => (M i).crossings)
  marks := congrPEquiv F.mark F'.mark (namesPEquiv M)
  arcs := congrPEquiv F.arcEquiv F'.arcEquiv (arcNamesPEquiv hin hl M)
  isPositive_eq x x' h := by
    obtain ⟨⟨i, a⟩, rfl⟩ := c.crossing.surjective x
    rw [Option.mem_def, congrPEquiv_apply, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.1 hp
    rw [c.isPositive_eq, c'.isPositive_eq]
    exact (M i).isPositive_eq a a' ha
  slot_eq x x' h s := by
    obtain ⟨⟨i, a⟩, rfl⟩ := c.crossing.surjective x
    rw [Option.mem_def, congrPEquiv_apply, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.1 hp
    rw [F.slotVariable_crossing, F'.slotVariable_crossing]
    exact F.pointsMatch_piecePoint F' ((M i).slot_eq a a' ha s)
  arc_eq j j' h := by
    obtain ⟨r, rfl⟩ := F.arcEquiv.surjective j
    rw [Option.mem_def, congrPEquiv_apply, Option.map_eq_some_iff] at h
    obtain ⟨r', hr, rfl⟩ := h
    rw [F.get_arcEquiv, F'.get_arcEquiv]
    rcases r with ⟨i, a⟩ | z | o
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hr
      obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.1 hp
      exact ⟨F.pointsMatch_piecePoint F' ((M i).arc_eq a a' ha).1,
        F.pointsMatch_piecePoint F' ((M i).arc_eq a a' ha).2⟩
    · obtain rfl := Option.some_injective _ hr
      exact ⟨F.pointsMatch_codePoint F' _, F.pointsMatch_codePoint F' _⟩
    · obtain rfl := Option.some_injective _ hr
      constructor <;> refine .inl ⟨_, _, ?_, rfl, rfl⟩ <;>
        · rw [Option.mem_def, congrPEquiv_apply]
          rfl

/-- Matching less in the pieces matches less of the diagrams. -/
theorem lift_mono {M N : ∀ i, MarkingMatching (ν i) (ν' i)} (h : ∀ i, M i ≤ N i) :
    F.lift F' hin hl M ≤ F.lift F' hin hl N :=
  ⟨congrPEquiv_mono _ _ (sigmaPEquiv_mono fun i => (h i).1),
    congrPEquiv_mono _ _ (sumPEquiv_mono le_rfl (sumPEquiv_mono le_rfl
      (sigmaPEquiv_mono fun i => (h i).2.1))),
    congrPEquiv_mono _ _ (sumPEquiv_mono (sigmaPEquiv_mono fun i => (h i).2.2) le_rfl)⟩

/-- Matchings of the pieces with distinct boundaries give one with a distinct boundary. -/
theorem hasDistinctBoundary_lift {M : ∀ i, MarkingMatching (ν i) (ν' i)}
    (hM : ∀ i, (M i).HasDistinctBoundary) :
    (F.lift F' hin hl M).HasDistinctBoundary := by
  intro e e' hm he
  -- an end of what is inside is one of what is inside a piece
  have key : ∀ e, ∃ (i : Fin d) (u : _),
      (F.lift F' hin hl M).innerEnd e = F.piecePoint i ((M i).innerEnd u) ∧
        e = Sum.map (fun y => ⟨(c.crossing ⟨i, y.1.1⟩, y.1.2), by
            show congrPEquiv c.crossing c'.crossing _ _ = none
            rw [congrPEquiv_apply]
            exact Option.map_eq_none_iff.2 (Option.map_eq_none_iff.2 y.2)⟩)
          (fun j => (⟨F.arcEquiv (.inl ⟨i, j.1.1⟩), by
            show congrPEquiv F.arcEquiv F'.arcEquiv _ _ = none
            rw [congrPEquiv_apply]
            exact Option.map_eq_none_iff.2
              (Option.map_eq_none_iff.2 (Option.map_eq_none_iff.2 j.1.2))⟩, j.2)) u := by
    rintro (⟨⟨x, s⟩, hx⟩ | ⟨⟨j, hj⟩, v⟩)
    · obtain ⟨⟨i, a⟩, rfl⟩ := c.crossing.surjective x
      have ha : (M i).crossings a = none := by
        change congrPEquiv c.crossing c'.crossing _ _ = none at hx
        rw [congrPEquiv_apply] at hx
        exact Option.map_eq_none_iff.1 (Option.map_eq_none_iff.1 hx)
      exact ⟨i, .inl ⟨(a, s), ha⟩, F.slotVariable_crossing i a s, rfl⟩
    · obtain ⟨r, rfl⟩ := F.arcEquiv.surjective j
      change congrPEquiv F.arcEquiv F'.arcEquiv _ _ = none at hj
      rw [congrPEquiv_apply, Option.map_eq_none_iff] at hj
      rcases r with ⟨i, a⟩ | z | o
      · refine ⟨i, .inr (⟨a, Option.map_eq_none_iff.1 (Option.map_eq_none_iff.1 hj)⟩, v),
          ?_, rfl⟩
        show (if v = true then _ else _) = F.piecePoint i (if v = true then _ else _)
        rw [F.get_arcEquiv]
        cases v <;> rfl
      · exact absurd hj (Option.some_ne_none _)
      · exact absurd hj (Option.some_ne_none _)
  obtain ⟨i, u, hu, rfl⟩ := key e
  obtain ⟨i', u', hu', rfl⟩ := key e'
  have hpoint : ∀ i (u : _), (ν i).IsPoint ((M i).innerEnd u) := by
    rintro i (y | ⟨j, _ | _⟩)
    exacts [(ν i).isPoint_slotVariable y.1, ((ν i).isPoint_arc j.1).2, ((ν i).isPoint_arc j.1).1]
  have hv := F.piecePoint_inj (hpoint i u) (hpoint i' u') (hu.symm.trans (he.trans hu'))
  obtain ⟨rfl, hv⟩ := Sigma.mk.inj_iff.1 hv
  rw [hM i u u' ?_ (eq_of_heq hv)]
  rw [hu] at hm
  rcases hpoint i u with ⟨m, hq⟩ | ⟨j, hq⟩
  · rw [hq, piecePoint_X] at hm
    obtain ⟨n, n', hn, hn'⟩ | ⟨o, ho⟩ := hm
    · obtain rfl := X_injective hn'
      change n' ∈ congrPEquiv F.mark F'.mark (namesPEquiv M) _ at hn
      rw [Option.mem_def, congrPEquiv_apply, Option.map_eq_some_iff] at hn
      obtain ⟨p, hp, -⟩ := hn
      obtain ⟨m', hm', -⟩ := (namesPEquiv_piece i m p).1 hp
      exact .inl ⟨m, m', hm', hq⟩
    · have h := congrArg (coeff (Finsupp.single (F.mark (.inr (.inr ⟨i, m⟩))) 1)) ho
      rw [coeff_X, coeff_C, if_pos rfl, if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm] at h
      exact absurd h one_ne_zero
  · exact .inr ⟨j, hq⟩

end FilledMarking

end Canon.LinkHomology.KhovanovRozansky
