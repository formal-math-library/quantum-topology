import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.MadeBy
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Pairing

/-!
# Two replacements with one second marking

When two replacements agree on the second diagram up to a renaming of marks, their matchings carry
this renaming over to the first diagram, where the marks inside correspond by their edges and
circles. So one is the other renamed, provided the slots inside, the arcs inside and one mark on
each circle agree; and up to two arcs inside that join marks outside always do.

## Main definitions

* `DiagramMatching.RightComparison`: the renaming on the second diagram;
* `DiagramMatching.RightComparison.Carries`: the renaming that it gives on the first.

## Main results

* `DiagramMatching.RightComparison.exists_carries`;
* `DiagramMatching.RightComparison.Carries.nonempty_renamed`;
* `DiagramMatching.RightComparison.Carries.arc_mem_of_card_le`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

variable {D D' : LinkDiagram}

namespace LinkMarking

variable {μ ν : LinkMarking D} {σ : μ.InternalMark → ν.InternalMark}
  (hslot : ∀ y, ν.slotVariable y = rename σ (μ.slotVariable y))
  (harc : ∀ a ∈ μ.arcs, Prod.map (rename σ) (rename σ) a ∈ ν.arcs)
include harc

/-- A map of marks that keeps slots and arcs keeps marks of one edge or circle together. -/
lemma toMark_map_neighbour {m : μ.InternalMark} (hm : μ.HasArc m) :
    ν.toMark (σ (μ.neighbour m)) = ν.toMark (σ m) := by
  obtain ⟨j, hj⟩ := List.mem_iff_get.1 (harc _ (μ.mem_arcs.2 ⟨m, hm, rfl⟩))
  obtain ⟨a, b, e, hab⟩ := ν.exists_arc_eq j
  rw [hj] at e
  rcases m with p | p <;>
    simp only [arcOfMark, Prod.map_apply, rename_X, Prod.mk.injEq, X_inj] at e <;>
    obtain ⟨rfl, rfl⟩ := e
  exacts [hab.symm, hab]

include hslot

/-- Such a map keeps edges, and keeps circles if it does so at one mark of each. -/
theorem toMark_map (hμ : ∀ k, 0 < μ.circleMarks k)
    (hcircle : ∀ f, ∃ m, μ.toMark m = .inr f ∧ ν.toMark (σ m) = .inr f)
    (m : μ.InternalMark) :
    ν.toMark (σ m) = μ.toMark m := by
  have hedge : ∀ y (hy : isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl y) = true) k hk,
      ν.toMark (σ (.inl ⟨⟨.inl y, hy⟩, ⟨k, hk⟩⟩)) = .inl ⟨y, hy⟩ := by
    intro y hy k
    induction k with
    | zero =>
      intro _
      have h := hslot y
      rw [ν.slotVariable_of_isSource hy, μ.slotVariable_of_isSource hy, rename_X] at h
      rw [← X_injective h]
      rfl
    | succ k ih =>
      intro hk
      exact (toMark_map_neighbour harc (m := .inl ⟨⟨.inl y, hy⟩, ⟨k + 1, hk⟩⟩)
        (Nat.succ_ne_zero k)).symm.trans (ih (Nat.lt_of_succ_lt hk))
  have hcirc : ∀ f k hk, ν.toMark (σ (.inr ⟨f, ⟨k, hk⟩⟩)) =
      ν.toMark (σ (.inr ⟨f, ⟨0, hμ f⟩⟩)) := by
    intro f k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      have h := toMark_map_neighbour harc (m := .inr ⟨f, ⟨k, Nat.lt_of_succ_lt hk⟩⟩) trivial
      refine (Eq.trans ?_ h).trans (ih _)
      exact congrArg (fun i => ν.toMark (σ (Sum.inr (Sigma.mk f i))))
        (Fin.ext (Nat.mod_eq_of_lt hk).symm)
  rcases m with ⟨⟨y | i, hy⟩, k, hk⟩ | ⟨f, k, hk⟩
  · exact hedge y hy k hk
  · exact i.elim0
  · obtain ⟨l, hl, hσl⟩ := hcircle f
    rcases l with ⟨⟨y | i, hy⟩, l⟩ | ⟨g, l, hl'⟩
    · exact absurd hl Sum.inl_ne_inr
    · exact i.elim0
    · obtain rfl : g = f := Sum.inr.inj hl
      exact (hcirc g k hk).trans ((hcirc g l hl').symm.trans hσl)

end LinkMarking

namespace DiagramMatching

/-- The replacements `L` and `M` have the same crossings outside, and the marks of the second
diagram of `L` renamed are those of `M`, the same of them being inside. -/
structure RightComparison (L M : DiagramMatching D D') where
  /-- The renaming. -/
  right : Marking.Relabelling L.marking' M.marking'
  follows : LinkMarking.Follows right D'.identityRelabelling
  crossings_eq : M.crossings = L.crossings
  marks_eq_none_iff : ∀ m', M.marks.symm (right.mark m') = none ↔ L.marks.symm m' = none
  arcs_eq_none_iff : ∀ j', M.arcs.symm (right.arc j') = none ↔ L.arcs.symm j' = none

namespace RightComparison

variable {L M : DiagramMatching D D'} (C : L.RightComparison M)

/-- The bijection of the marks of the first diagrams carries the matching of `L` to that of `M`
and marks inside to marks inside on the same edge or circle. -/
structure Carries (σ : L.marking.InternalMark ≃ M.marking.InternalMark) : Prop where
  mem : ∀ m m', m' ∈ L.marks m → C.right.mark m' ∈ M.marks (σ m)
  inner : ∀ m, L.marks m = none →
    M.marks (σ m) = none ∧ M.marking.toMark (σ m) = L.marking.toMark m

/-- Where each mark inside is determined by its edge or circle, there is such a bijection. -/
theorem exists_carries
    (hex : ∀ m, L.marks m = none →
      ∃ x, M.marks x = none ∧ M.marking.toMark x = L.marking.toMark m)
    (hex' : ∀ x, M.marks x = none →
      ∃ m, L.marks m = none ∧ M.marking.toMark x = L.marking.toMark m)
    (hone : ∀ m l, L.marks m = none → L.marks l = none →
      L.marking.toMark m = L.marking.toMark l → m = l)
    (hone' : ∀ x y, M.marks x = none → M.marks y = none →
      M.marking.toMark x = M.marking.toMark y → x = y) :
    ∃ σ, C.Carries σ := by
  let Rel : L.marking.InternalMark → M.marking.InternalMark → Prop := fun m x =>
    (∃ m', m' ∈ L.marks m ∧ C.right.mark m' ∈ M.marks x) ∨
      L.marks m = none ∧ M.marks x = none ∧ M.marking.toMark x = L.marking.toMark m
  have hr : ∀ {m x x'}, Rel m x → Rel m x' → x = x' := by
    rintro m x x' (⟨a, ha, hx⟩ | ⟨ha, hx, he⟩) (⟨b, hb, hx'⟩ | ⟨hb, hx', he'⟩)
    · obtain rfl : a = b := Option.some.inj (ha.symm.trans hb)
      exact PEquiv.inj M.marks hx hx'
    · rw [hb] at ha; cases ha
    · rw [ha] at hb; cases hb
    · exact hone' x x' hx hx' (he.trans he'.symm)
  have hl : ∀ {m l x}, Rel m x → Rel l x → m = l := by
    rintro m l x (⟨a, ha, hx⟩ | ⟨ha, hx, he⟩) (⟨b, hb, hx'⟩ | ⟨hb, hx', he'⟩)
    · obtain rfl := C.right.mark.injective (Option.some.inj (hx.symm.trans hx'))
      exact PEquiv.inj L.marks ha hb
    · rw [hx'] at hx; cases hx
    · rw [hx] at hx'; cases hx'
    · exact hone m l ha hb (he.symm.trans he')
  have hsome : ∀ m, ∃ x, Rel m x := fun m => by
    cases hm : L.marks m with
    | none => exact (hex m hm).imp fun x hx => .inr ⟨hm, hx⟩
    | some m' =>
      have h : M.marks.symm (C.right.mark m') ≠ none := fun h => by
        rw [C.marks_eq_none_iff, (PEquiv.eq_some_iff _).2 hm] at h
        cases h
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h
      exact ⟨x, .inl ⟨m', hm, (PEquiv.eq_some_iff _).1 hx⟩⟩
  have hsome' : ∀ x, ∃ m, Rel m x := fun x => by
    cases hx : M.marks x with
    | none => exact (hex' x hx).imp fun m hm => .inr ⟨hm.1, hx, hm.2⟩
    | some x' =>
      obtain ⟨m', rfl⟩ := C.right.mark.surjective x'
      have h : L.marks.symm m' ≠ none := fun h => by
        rw [← C.marks_eq_none_iff, (PEquiv.eq_some_iff _).2 hx] at h
        cases h
      obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 h
      exact ⟨m, .inl ⟨m', (PEquiv.eq_some_iff _).1 hm, hx⟩⟩
  choose f hf using hsome
  refine ⟨Equiv.ofBijective f ⟨fun m l h => hl (hf m) (h ▸ hf l), fun x =>
    (hsome' x).imp fun m hm => hr (hf m) hm⟩, fun m m' hm => ?_, fun m hm => ?_⟩
  · rcases hf m with ⟨a, ha, hx⟩ | ⟨ha, -⟩
    · obtain rfl : m' = a := Option.some.inj (hm.symm.trans ha)
      exact hx
    · rw [ha] at hm; cases hm
  · rcases hf m with ⟨a, ha, -⟩ | ⟨-, hx⟩
    · rw [hm] at ha; cases ha
    · exact hx

/-- The mark at a slot of the second diagram of `M` is the renamed one. -/
lemma slotVariable_right (y : Fin D'.numCrossings × Fin 4) :
    M.marking'.slotVariable y = rename C.right.mark (L.marking'.slotVariable y) := by
  obtain ⟨a, a', ha, ea, ea'⟩ := (LinkMarking.replacementOf L.circleMarks_pos'
    M.circleMarks_pos' C.right).slot_eq y.1 y.1 (congrArg some
      (Equiv.congr_fun C.follows.crossing y.1)) y.2
  obtain rfl : C.right.mark a = a' := Option.some.inj ha
  rw [show L.marking'.slotVariable y = X a from ea, rename_X]
  exact ea'

/-- The renamed mark is on the same edge or circle. -/
lemma toMark_right (m : L.marking'.InternalMark) :
    M.marking'.toMark (C.right.mark m) = L.marking'.toMark m :=
  (C.follows.toMark m).trans (by rcases L.marking'.toMark m with ⟨y, hy⟩ | f <;> rfl)

/-- The renamed mark has its ends inside on the same sides. -/
lemma isInnerAt_right {m' : L.marking'.InternalMark} {q : Bool}
    (h : L.symm.IsInnerAt m' q) : M.symm.IsInnerAt (C.right.mark m') q := by
  obtain ⟨e, he, hv, hin⟩ := h
  refine ⟨e.map id (Prod.map C.right.arc id), ?_, ?_, ?_⟩
  · rcases e with y | ⟨j, b⟩
    · show M.crossings.symm y.1 = none
      rw [C.crossings_eq]
      exact he
    · exact (C.arcs_eq_none_iff j).2 he
  · rcases e with y | ⟨j, b⟩
    · exact (C.slotVariable_right y).trans
        ((congrArg (rename C.right.mark) hv).trans (rename_X _ _))
    · show (if b then (M.marking'.arcs.get (C.right.arc j)).1
        else (M.marking'.arcs.get (C.right.arc j)).2) = _
      change (if b then (L.marking'.arcs.get j).1 else (L.marking'.arcs.get j).2) = _ at hv
      rw [show M.marking'.arcs.get (C.right.arc j) = _ from C.right.get_arc j]
      cases b <;> exact (congrArg (rename C.right.mark) hv).trans (rename_X _ _)
  · rcases e with y | ⟨j, b⟩ <;> exact hin

variable {C} {σ : L.marking.InternalMark ≃ M.marking.InternalMark} (hσ : C.Carries σ)
include hσ

lemma Carries.eq_of_mem {m : L.marking.InternalMark} {m' : L.marking'.InternalMark}
    {x : M.marking.InternalMark} (hm : m' ∈ L.marks m) (hx : C.right.mark m' ∈ M.marks x) :
    x = σ m :=
  PEquiv.inj M.marks hx (hσ.mem m m' hm)

lemma Carries.slotVariable {c : Fin D.numCrossings} (hc : L.crossings c ≠ none) (k : Fin 4) :
    M.marking.slotVariable (c, k) = rename σ (L.marking.slotVariable (c, k)) := by
  obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.1 hc
  obtain ⟨m, m', hm, e, e'⟩ := L.slot_eq c c' hc' k
  obtain ⟨x, x', hx, f, f'⟩ := M.slot_eq c c' (C.crossings_eq ▸ hc') k
  have h : x' = C.right.mark m' :=
    X_injective ((f'.symm :).trans ((C.slotVariable_right (c', k)).trans
      ((congrArg (rename C.right.mark) e').trans (rename_X _ _))))
  have hx' : C.right.mark m' ∈ M.marks x := h ▸ hx
  rw [f, e, rename_X, hσ.eq_of_mem hm hx']

/-- The arc in place of an arc outside is outside, between the carried marks. -/
lemma Carries.exists_arc {j : Fin L.marking.arcs.length} {j' : Fin L.marking'.arcs.length}
    (hj : j' ∈ L.arcs j) : ∃ i, C.right.arc j' ∈ M.arcs i ∧
      M.marking.arcs.get i = Prod.map (rename σ) (rename σ) (L.marking.arcs.get j) := by
  have h : M.arcs.symm (C.right.arc j') ≠ none := fun h => by
    rw [C.arcs_eq_none_iff, (PEquiv.eq_some_iff _).2 hj] at h
    cases h
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h
  have hi' : C.right.arc j' ∈ M.arcs i := (PEquiv.eq_some_iff _).1 hi
  refine ⟨i, hi', ?_⟩
  obtain ⟨m, m', l, l', hm, hl, e, e'⟩ := L.arc_eq j j' hj
  obtain ⟨x, x', y, y', hx, hy, f, f'⟩ := M.arc_eq i _ hi'
  rw [C.right.get_arc, e', Prod.map_apply, rename_X, rename_X] at f'
  obtain rfl : C.right.mark m' = x' := X_injective (congrArg Prod.fst f')
  obtain rfl : C.right.mark l' = y' := X_injective (congrArg Prod.snd f')
  rw [f, e, Prod.map_apply, rename_X, rename_X, hσ.eq_of_mem hm hx, hσ.eq_of_mem hl hy]

/-- A carried arc is among the arcs, if it is so for the arcs inside. -/
lemma Carries.map_arc_mem
    (harc : ∀ j, L.arcs j = none →
      Prod.map (rename σ) (rename σ) (L.marking.arcs.get j) ∈ M.marking.arcs)
    (a : L.marking.Ring × L.marking.Ring) (ha : a ∈ L.marking.arcs) :
    Prod.map (rename σ) (rename σ) a ∈ M.marking.arcs := by
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ha
  cases hj : L.arcs j with
  | none => exact harc j hj
  | some j' =>
    obtain ⟨i, -, hi⟩ := hσ.exists_arc hj
    exact hi ▸ List.get_mem _ i

/-- The replacements differ by renaming marks. -/
theorem Carries.nonempty_renamed
    (hslot : ∀ c k, L.crossings c = none →
      M.marking.slotVariable (c, k) = rename σ (L.marking.slotVariable (c, k)))
    (harc : ∀ j, L.arcs j = none →
      Prod.map (rename σ) (rename σ) (L.marking.arcs.get j) ∈ M.marking.arcs)
    (hcard : Nat.card {j // L.arcs j = none} = Nat.card {j // M.arcs j = none})
    (hcircle : ∀ f, ∃ m, L.marking.toMark m = .inr f ∧ M.marking.toMark (σ m) = .inr f) :
    Nonempty (L.Renamed M) := by
  have hs : ∀ y, M.marking.slotVariable y = rename σ (L.marking.slotVariable y) := fun y => by
    by_cases hc : L.crossings y.1 = none
    · exact hslot y.1 y.2 hc
    · exact hσ.slotVariable hc y.2
  have hmap := hσ.map_arc_mem harc
  let F : Fin L.marking.arcs.length → Fin M.marking.arcs.length := fun j =>
    (List.mem_iff_get.1 (hmap _ (List.get_mem _ j))).choose
  have hF : ∀ j, M.marking.arcs.get (F j) =
      Prod.map (rename σ) (rename σ) (L.marking.arcs.get j) := fun j =>
    (List.mem_iff_get.1 (hmap _ (List.get_mem _ j))).choose_spec
  have hFinj : Function.Injective F := fun j i h => L.marking.nodup_arcs.injective_get
    (((rename_injective _ σ.injective).prodMap (rename_injective _ σ.injective))
      ((hF j).symm.trans ((congrArg _ h).trans (hF i))))
  have hmem : ∀ {j j'}, j' ∈ L.arcs j → C.right.arc j' ∈ M.arcs (F j) := fun {j j'} hj => by
    obtain ⟨i, hi, e⟩ := hσ.exists_arc hj
    rwa [M.marking.nodup_arcs.injective_get ((hF j).trans e.symm)]
  have hnone : ∀ j, L.arcs j = none → M.arcs (F j) = none := fun j hj => by
    by_contra h
    obtain ⟨i', hi'⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨j', rfl⟩ := C.right.arc.surjective i'
    have h' : L.arcs.symm j' ≠ none := fun h' => by
      rw [← C.arcs_eq_none_iff, (PEquiv.eq_some_iff _).2 hi'] at h'
      cases h'
    obtain ⟨j₀, hj₀⟩ := Option.ne_none_iff_exists'.1 h'
    have hj₀' : j' ∈ L.arcs j₀ := (PEquiv.eq_some_iff _).1 hj₀
    obtain rfl := hFinj (PEquiv.inj M.arcs (hmem hj₀') hi')
    rw [hj] at hj₀'
    cases hj₀'
  have hsurj : Function.Surjective F := fun i => by
    cases hi : M.arcs i with
    | none =>
      have hb : Function.Bijective fun j : {j // L.arcs j = none} =>
          (⟨F j, hnone j.1 j.2⟩ : {i // M.arcs i = none}) := by
        refine (Fintype.bijective_iff_injective_and_card _).2
          ⟨fun a b h => Subtype.ext (hFinj (congrArg Subtype.val h)), ?_⟩
        rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      obtain ⟨⟨j, _⟩, hF'⟩ := hb.2 ⟨i, hi⟩
      exact ⟨j, congrArg Subtype.val hF'⟩
    | some i' =>
      obtain ⟨j', rfl⟩ := C.right.arc.surjective i'
      have h' : L.arcs.symm j' ≠ none := fun h' => by
        rw [← C.arcs_eq_none_iff, (PEquiv.eq_some_iff _).2 hi] at h'
        cases h'
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 h'
      exact ⟨j, PEquiv.inj M.arcs (hmem ((PEquiv.eq_some_iff _).1 hj)) hi⟩
  let R := LinkMarking.relabellingOfMarks L.circleMarks_pos M.circleMarks_pos σ hs fun a => by
    simp only [List.mem_map]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact hmap b hb
    · intro ha
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 ha
      obtain ⟨j, rfl⟩ := hsurj i
      exact ⟨_, List.get_mem _ j, (hF j).symm⟩
  have hR : ∀ j, R.arc j = F j := fun j =>
    M.marking.nodup_arcs.injective_get ((R.get_arc j).trans (hF j).symm)
  refine ⟨⟨R, C.right, LinkMarking.follows_relabellingOfMarks
    (LinkMarking.toMark_map hs hmap L.circleMarks_pos hcircle), C.follows, C.crossings_eq,
    fun m m' => ⟨fun h => ?_, hσ.mem m m'⟩,
    fun j j' => ⟨fun h => ?_, fun h => hR j ▸ hmem h⟩⟩⟩
  · cases hm : L.marks m with
    | none =>
      rw [show M.marks (R.mark m) = none from (hσ.inner m hm).1] at h
      cases h
    | some l =>
      exact congrArg some (C.right.mark.injective (Option.some.inj ((hσ.mem m l hm).symm.trans h)))
  · cases hj : L.arcs j with
    | none =>
      rw [hR, hnone j hj] at h
      cases h
    | some l =>
      rw [hR] at h
      exact congrArg some (C.right.arc.injective (Option.some.inj ((hmem hj).symm.trans h)))

lemma Carries.isInnerAt {m : L.marking.InternalMark} {m' : L.marking'.InternalMark}
    (hm : m' ∈ L.marks m) {q : Bool} (h : L.IsInnerAt m q) : M.IsInnerAt (σ m) q :=
  (M.isInnerAt_iff (hσ.mem m m' hm) q).1 (C.isInnerAt_right ((L.isInnerAt_iff hm q).2 h))

/-- With no crossing and no mark inside the first diagram, up to two arcs inside go to arcs
inside. -/
theorem Carries.arc_mem_of_card_le (hcr : ∀ c, L.crossings c ≠ none)
    (hmarks : ∀ m, L.marks m ≠ none)
    (htwo : Nat.card {j // L.arcs j = none} ≤ 2)
    (hcard : Nat.card {j // L.arcs j = none} = Nat.card {j // M.arcs j = none})
    {j : Fin L.marking.arcs.length} (hj : L.arcs j = none) :
    Prod.map (rename σ) (rename σ) (L.marking.arcs.get j) ∈ M.marking.arcs := by
  classical
  have key : ∀ (j : {j // L.arcs j = none}) (q : Bool) (m : L.marking.InternalMark),
      L.marking.endVariable (.inr (j.1, q)) = X m →
        ∃ i : {i // M.arcs i = none}, M.marking.endVariable (.inr (i.1, q)) = X (σ m) := by
    intro j q m hm
    obtain ⟨m', hm'⟩ := Option.ne_none_iff_exists'.1 (hmarks m)
    obtain ⟨(y | ⟨i, b⟩), hi, hv, hin⟩ :=
      hσ.isInnerAt hm' (q := q) ⟨.inr (j.1, q), j.2, hm, rfl⟩
    · exact absurd (C.crossings_eq ▸ hi : L.crossings y.1 = none) (hcr y.1)
    · obtain rfl : b = q := hin
      exact ⟨⟨i, hi⟩, hv⟩
  have hends : ∀ j : {j // L.arcs j = none},
      ∃ (a b : L.marking.InternalMark) (it ih : {i // M.arcs i = none}),
      L.marking.arcs.get j.1 = (X b, X a) ∧ (M.marking.arcs.get it.1).2 = X (σ a) ∧
        (M.marking.arcs.get ih.1).1 = X (σ b) := fun j => by
    obtain ⟨b, a, e, -⟩ := L.marking.exists_arc_eq j.1
    obtain ⟨it, hit⟩ := key j false a (congrArg Prod.snd e)
    obtain ⟨ih, hih⟩ := key j true b (congrArg Prod.fst e)
    exact ⟨a, b, it, ih, e, hit, hih⟩
  choose a b it ih e ht hh using hends
  have htinj : Function.Injective it := fun u v h => by
    have h' : σ (a u) = σ (a v) := X_injective ((ht u).symm.trans (h ▸ ht v))
    refine Subtype.ext (L.marking.arc_ext ?_)
    rw [congrArg Prod.snd (e u), congrArg Prod.snd (e v), σ.injective h']
  have hhinj : Function.Injective ih := fun u v h => by
    have h' : σ (b u) = σ (b v) := X_injective ((hh u).symm.trans (h ▸ hh v))
    have hu : L.marking.endVariable (.inr (u.1, true)) = X (b u) := congrArg Prod.fst (e u)
    have hv : L.marking.endVariable (.inr (v.1, true)) = X (b u) :=
      (congrArg Prod.fst (e v)).trans (congrArg X (σ.injective h').symm)
    exact Subtype.ext (congrArg Prod.fst (Sum.inr.inj
      ((L.marking.existsUnique_end L.circleMarks_pos (b u) true).unique
        ⟨hu, rfl⟩ ⟨hv, rfl⟩)))
  have hmem : ∀ u v, it u = ih v → (X (σ (b v)), X (σ (a u))) ∈ M.marking.arcs :=
    fun u v h =>
    List.mem_iff_get.2 ⟨(ih v).1, Prod.ext (hh v) (h ▸ ht u)⟩
  let u : {j // L.arcs j = none} := ⟨j, hj⟩
  show Prod.map (rename σ) (rename σ) (L.marking.arcs.get u.1) ∈ M.marking.arcs
  by_cases heq : it u = ih u
  · rw [e, Prod.map_apply, rename_X, rename_X]
    exact hmem u u heq
  exfalso
  have hb : ∀ f : {j // L.arcs j = none} → {i // M.arcs i = none}, Function.Injective f →
      Function.Surjective f := fun f hf =>
    ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by
      rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]⟩).2
  obtain ⟨v, hv⟩ := hb ih hhinj (it u)
  obtain ⟨w, hw⟩ := hb it htinj (ih u)
  have hvu : v ≠ u := fun h => heq (h ▸ hv).symm
  have hwu : w ≠ u := fun h => heq (h ▸ hw)
  have hall : ∀ x : {j // L.arcs j = none}, x = u ∨ x = v := by
    intro x
    by_contra hx
    obtain ⟨hxu, hxv⟩ := not_or.1 hx
    have h3 : ({u, v, x} : Finset {j // L.arcs j = none}).card ≤ 2 :=
      (Finset.card_le_univ _).trans
        (Nat.card_eq_fintype_card (α := {j // L.arcs j = none}) ▸ htwo)
    rw [Finset.card_insert_of_notMem (by simp [hvu.symm, Ne.symm hxu]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hxv]), Finset.card_singleton] at h3
    omega
  obtain rfl : w = v := (hall w).resolve_left hwu
  refine LinkMarking.false_of_exchanged L.circleMarks_pos M.circleMarks_pos σ
    (fun y => hσ.slotVariable (hcr y.1) y.2) (e u) (e w) (fun h => hvu (htinj (Subtype.ext
      (M.marking.arc_ext
        ((ht w).trans ((congrArg (fun a => X (σ a)) h.symm).trans (ht u).symm))))))
    (fun i hiu hiw => ?_) (hmem u w hv.symm) (hmem w u hw)
  cases hi : L.arcs i with
  | none =>
    rcases hall ⟨i, hi⟩ with h | h
    exacts [absurd (congrArg Subtype.val h) hiu, absurd (congrArg Subtype.val h) hiw]
  | some i' =>
    obtain ⟨l, -, hl⟩ := hσ.exists_arc hi
    exact hl ▸ List.get_mem _ l

end RightComparison

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky

end
