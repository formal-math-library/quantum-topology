import Canon.Lemmas.WFoam.GroupLikeOps
import Canon.Lemmas.WFoam.ArrowSplit

/-!
# Arrow diagrams of degree zero on a foam skeleton

The space of arrow diagrams on a foam skeleton is, in degree zero, spanned by the classes of the
valid diagrams without arrows that lie on that skeleton
(`WFoamB.ArrowSpace.exists_mk_eq_of_mem_part_zero`): the generators of degree zero are the
vertices, the cap and the wen on their skeleta, a wiring diagram whose output has no arrow has
inputs without arrows, and every operation sends a valid diagram without arrows to one valid
diagram without arrows, whose skeleton is the image of the skeleton under the operation.

## Main statements

* `WFoamB.ArrowSpace.combOn_zero_le_bareSpan`: the formal combinations of arrow diagrams of
  degree zero on a presented skeleton are combinations of valid diagrams without arrows on it.
* `WFoamB.ArrowSpace.exists_mk_eq_of_mem_part_zero`: the same for the classes, on the skeleta of
  the w-tangled foams and of the orientable w-tangled foams.
* `WFoamB.ArrowSpace.IsOnSkeleton.eq`: a diagram lies on at most one foam skeleton.
-/

namespace WFoamB

open Diagram

section Skeleta

variable {κ : Type} {M : Diagram Bool → Diagram Bool → Prop}
  {u : κ → Diagram Bool → Diagram Bool}

/-- The skeleton of the action of a wiring diagram on a valid diagram without arrows is the
action of the wiring diagram on its skeleton. -/
theorem Skeleton.rewire_mk_skeleton {ins : List (List Bool)} {out : List Bool}
    (W : WiringDiagram ins out) {d : Diagram Unit} (hd : d.Valid) (h0 : d.chords = []) :
    Skeleton.rewire W (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton M u) =
      Quot.mk _ (Diagram.rewire W d).skeleton := by
  have hb : d.Bare := hd.bare_iff.2 h0
  change (Quot.mk _ (properOp (Diagram.rewire W) d.skeleton) : Skeleton M u) = _
  have hr : Diagram.rewire W (d.skeleton : Diagram Bool) = (Diagram.rewire W d).skeleton := by
    rw [skeleton_of_bare hb, skeleton_of_bare ((bare_rewire W _).2 hb),
      rewire_reword id [] rfl (fun _ _ => rfl)]
  unfold properOp proper
  rw [if_pos hd.skeleton, hr, if_pos (hd.rewire W).skeleton]

/-- The skeleton of the disjoint union of two valid diagrams is the disjoint union of their
skeleta. -/
theorem Skeleton.juxt_mk_skeleton {a b : Diagram Unit} (ha : a.Valid) (hb : b.Valid) :
    Skeleton.juxt (Quot.mk _ (a.skeleton : Diagram Bool) : Skeleton M u)
      (Quot.mk _ (b.skeleton : Diagram Bool)) = Quot.mk _ (Diagram.juxt a b).skeleton := by
  change (Quot.mk _ (properJuxt a.skeleton b.skeleton) : Skeleton M u) = _
  unfold properJuxt proper
  rw [if_pos ha.skeleton, if_pos hb.skeleton, ← skeleton_juxt]

end Skeleta

namespace ArrowSpace

variable (K : Type*) [Field K] {κ : Type} (M : Diagram Bool → Diagram Bool → Prop)
  (u : κ → Diagram Bool → Diagram Bool)

/-- The formal combinations of the valid diagrams without arrows whose skeleton is of the
class `c`. -/
def bareSpan (c : Skeleton M u) : Submodule K (Diagram Unit →₀ K) :=
  Finsupp.supported K K {d | d.Valid ∧ d.chords = [] ∧
    (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton M u) = c}

variable {K M u}

/-- A formal combination lies in `bareSpan` exactly when every diagram that occurs in it is
valid, has no arrows and has its skeleton in the class. -/
theorem mem_bareSpan {c : Skeleton M u} {x : Diagram Unit →₀ K} :
    x ∈ bareSpan K M u c ↔ ∀ d ∈ x.support, d.Valid ∧ d.chords = [] ∧
      (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton M u) = c := by
  unfold bareSpan
  rw [Finsupp.mem_supported]
  exact Iff.rfl

/-- A multiple of a valid diagram without arrows on the skeleton lies in `bareSpan`. -/
theorem single_mem_bareSpan {c : Skeleton M u} {d : Diagram Unit} (hd : d.Valid)
    (h0 : d.chords = []) (hc : (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton M u) = c)
    (r : K) : Finsupp.single d r ∈ bareSpan K M u c :=
  Finsupp.single_mem_supported K r ⟨hd, h0, hc⟩

/-- A signed sum of valid diagrams without arrows on the skeleton lies in `bareSpan`. -/
theorem formalSum_mem_bareSpan {c : Skeleton M u} {ts : List (ℤ × Diagram Unit)}
    (h : ∀ t ∈ ts, t.2.Valid ∧ t.2.chords = [] ∧
      (Quot.mk _ (t.2.skeleton : Diagram Bool) : Skeleton M u) = c) :
    ArrowRel.formalSum K ts ∈ bareSpan K M u c := by
  induction ts with
  | nil =>
    rw [ArrowFlow.formalSum_nil]
    exact Submodule.zero_mem _
  | cons t ts ih =>
    rw [formalSum_cons]
    obtain ⟨h1, h2, h3⟩ := h t List.mem_cons_self
    exact Submodule.add_mem _ (single_mem_bareSpan h1 h2 h3 _)
      (ih fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))

/-- A linear combination lies in `bareSpan` when the image of every diagram that occurs in
the coefficients does. -/
theorem linearCombination_mem_bareSpan {c : Skeleton M u}
    {v : Diagram Unit → Diagram Unit →₀ K} {x : Diagram Unit →₀ K}
    (hv : ∀ d ∈ x.support, v d ∈ bareSpan K M u c) :
    Finsupp.linearCombination K v x ∈ bareSpan K M u c := by
  rw [Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ (hv d hd)

/-- An auxiliary operation sends the combinations of valid diagrams without arrows on a
skeleton to such combinations on the image of the skeleton under the operation. -/
theorem auxLin_mem_bareSpan (i : (End ⊕ End ⊕ End) ⊕ Unit) (j : κ)
    (hu : ∀ e : Diagram Bool, ofoamAux i e = u j e) {c : Skeleton M u} {x : Diagram Unit →₀ K}
    (hx : x ∈ bareSpan K M u c) : auxLin K i x ∈ bareSpan K M u (Skeleton.aux j c) := by
  refine linearCombination_mem_bareSpan fun d hd => formalSum_mem_bareSpan fun t ht => ?_
  obtain ⟨hv, h0, hc⟩ := mem_bareSpan.1 hx d hd
  obtain ⟨d', hd', h0', h1, h2⟩ := ArrowOp.aux_of_bare i hv h0
  unfold guard at ht
  rw [if_pos hv, if_pos fun t ht => ArrowOp.valid_of_mem_aux hv i ht, h1,
    List.mem_singleton] at ht
  rw [ht]
  refine ⟨hd', h0', ?_⟩
  rw [← hc, Skeleton.aux_mk_skeleton M u j hv hd' (h2.trans (hu _))]

/-- The action of a wiring diagram sends the combinations of valid diagrams without arrows on
a skeleton to such combinations on the image of the skeleton. -/
theorem rewireLin_mem_bareSpan {ins : List (List Bool)} {out : List Bool}
    (W : WiringDiagram ins out) {c : Skeleton M u} {x : Diagram Unit →₀ K}
    (hx : x ∈ bareSpan K M u c) : rewireLin K W x ∈ bareSpan K M u (Skeleton.rewire W c) := by
  refine linearCombination_mem_bareSpan fun d hd => formalSum_mem_bareSpan fun t ht => ?_
  obtain ⟨hv, h0, hc⟩ := mem_bareSpan.1 hx d hd
  unfold guard at ht
  rw [if_pos hv, if_pos fun t ht => by rw [List.mem_singleton.1 ht]; exact hv.rewire W,
    List.mem_singleton] at ht
  rw [ht]
  refine ⟨hv.rewire W, by rw [chords_rewire]; exact h0, ?_⟩
  rw [← hc, Skeleton.rewire_mk_skeleton W hv h0]

/-- The disjoint union of combinations of valid diagrams without arrows on two skeleta is
such a combination on the disjoint union of the skeleta. -/
theorem juxtLin_mem_bareSpan {c c' : Skeleton M u} {x y : Diagram Unit →₀ K}
    (hx : x ∈ bareSpan K M u c) (hy : y ∈ bareSpan K M u c') :
    juxtLin K x y ∈ bareSpan K M u (Skeleton.juxt c c') := by
  unfold juxtLin
  rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ (linearCombination_mem_bareSpan fun b hb =>
    formalSum_mem_bareSpan fun t ht => ?_)
  obtain ⟨hva, ha0, hca⟩ := mem_bareSpan.1 hx a ha
  obtain ⟨hvb, hb0, hcb⟩ := mem_bareSpan.1 hy b hb
  unfold juxtTerms at ht
  rw [if_pos ⟨hva, hvb⟩, List.mem_singleton] at ht
  rw [ht]
  refine ⟨(valid_juxt_iff_right hva _).2 hvb, by rw [chords_juxt, ha0, hb0]; rfl, ?_⟩
  rw [← hca, ← hcb, Skeleton.juxt_mk_skeleton hva hvb]

/-- The disjoint union of a list of combinations of valid diagrams without arrows, each on a
skeleton, is such a combination on the disjoint union of the skeleta. -/
theorem foldr_juxtLin_mem_bareSpan (l : List ((Diagram Unit →₀ K) × Skeleton M u))
    (h : ∀ p ∈ l, p.1 ∈ bareSpan K M u p.2) :
    (l.map Prod.fst).foldr (fun x z => juxtLin K x z) (Finsupp.single Diagram.empty 1) ∈
      bareSpan K M u (Skeleton.juxtAll (l.map Prod.snd)) := by
  induction l with
  | nil => exact single_mem_bareSpan valid_empty rfl rfl 1
  | cons p l ih =>
    rw [List.map_cons, List.map_cons, List.foldr_cons]
    exact juxtLin_mem_bareSpan (h p List.mem_cons_self)
      (ih fun p' hp' => h p' (List.mem_cons_of_mem _ hp'))

variable (K M u)

/-- **Degree zero on a presented skeleton.**  In a circuit algebra with skeleta presented by
the generators `G`, whose auxiliary operation `j` acts on diagrams without arrows as the
operation `a j` of the arrow diagrams, let every generator without crossings be a valid diagram
without arrows on its own skeleton.  Then every formal combination of arrow diagrams of degree
zero on a skeleton is a combination of valid diagrams without arrows on that skeleton. -/
theorem combOn_zero_le_bareSpan {γ : Type} (G : γ → Diagram Bool)
    (a : κ → (End ⊕ End ⊕ End) ⊕ Unit) (hu : ∀ (j : κ) (e : Diagram Bool), ofoamAux (a j) e = u j e)
    (hG : ∀ g, (G g).chords.length = 0 → ((G g).mapChords fun _ => ()).Valid ∧
      ((G g).mapChords fun _ => ()).chords = [] ∧
      (Quot.mk _ (((G g).mapChords fun _ => ()).skeleton : Diagram Bool) : Skeleton M u) =
        Quot.mk _ (G g))
    (s : (presentedSig M u G).Kind) :
    combOn K (fun g => (presentedGen M u G g).1) G
      (fun D l => (presentedSig M u G).cod (Sum.inl (D, l)))
      (fun i s => (presentedSig M u G).cod (Sum.inr (i, s))) a s 0 ≤ bareSpan K M u s.1 := by
  intro x hx
  have h := mem_combOn_iff.1 hx (fun s m => if m = 0 then bareSpan K M u s.1 else ⊤) ?_ ?_ ?_
  · simpa using h
  · intro g
    split_ifs with h0
    · obtain ⟨h1, h2, h3⟩ := hG g h0
      exact single_mem_bareSpan h1 h2 h3 1
    · exact Submodule.mem_top
  · intro D l t y hy
    split_ifs with h0
    · have ht : ∀ i, t i = 0 := fun i => Finset.sum_eq_zero_iff.1 h0 i (Finset.mem_univ i)
      have h := foldr_juxtLin_mem_bareSpan (K := K) (M := M) (u := u)
        (List.ofFn fun i => (y i, (l.get i).1)) fun p hp => by
          obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp
          have hi := hy i
          rw [ht i, if_pos rfl] at hi
          exact hi
      rw [List.map_ofFn, List.map_ofFn] at h
      have h2 : l.map Subtype.val = List.ofFn fun j => (l.get j).1 := by
        conv_lhs => rw [← List.ofFn_get (l := l)]
        exact List.map_ofFn (f := l.get) (g := Subtype.val)
      have h3 := rewireLin_mem_bareSpan D.2.2 h
      change _ ∈ bareSpan K M u (Skeleton.rewire D.2.2 (Skeleton.juxtAll (l.map Subtype.val)))
      rw [h2]
      exact h3
    · exact Submodule.mem_top
  · intro i s m y hy
    split_ifs with h0
    · rw [if_pos h0] at hy
      exact auxLin_mem_bareSpan (a i) i (hu i) hy
    · exact Submodule.mem_top

variable {K}

/-- The generators of the foams without crossings, the vertices, the cap and the wen, are
valid diagrams without arrows on their own skeleta, for the skeleta under any relation. -/
theorem foamGen_bare (g : (Bool ⊕ (Bool × Bool × Bool × Bool) ⊕ Unit) ⊕ Unit)
    (h0 : (foamGen g).chords.length = 0) :
    ((foamGen g).mapChords fun _ => ()).Valid ∧ ((foamGen g).mapChords fun _ => ()).chords = [] ∧
      (Quot.mk _ (((foamGen g).mapChords fun _ => ()).skeleton : Diagram Bool) : Skeleton M u) =
        Quot.mk _ (foamGen g) := by
  refine ⟨ArrowFlow.valid_foamGen g, ?_, ?_⟩
  · exact List.eq_nil_of_length_eq_zero ((List.length_map _).trans h0)
  · rcases g with (s | ⟨t, a, b, c⟩ | ⟨⟩) | ⟨⟩
    · cases s <;> exact absurd h0 (by decide)
    · cases t <;> cases a <;> cases b <;> cases c <;> rfl
    · rfl
    · rfl

/-- **The arrow diagrams of degree zero on a foam skeleton have no arrows**: every element of
the space of arrow diagrams of degree zero on a foam skeleton is the class of a formal
combination of valid diagrams without arrows that lie on that skeleton. -/
theorem exists_mk_eq_of_mem_part_zero (o : Bool) (s : (foamSig o).Kind) {x : Raw K o}
    (h : x ∈ part K o s 0) :
    ∃ y : Diagram Unit →₀ K, mk K o y = x ∧
      ∀ d ∈ y.support, d.Valid ∧ d.chords = [] ∧ IsOnSkeleton o s d := by
  cases o
  · obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 h
    exact ⟨y, rfl, mem_bareSpan.1 (combOn_zero_le_bareSpan K WRel foamAux foamGen Sum.inl
      (fun _ _ => rfl) (foamGen_bare WRel foamAux) s hy)⟩
  · obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 h
    exact ⟨y, rfl, mem_bareSpan.1 (combOn_zero_le_bareSpan K ORel ofoamAux
      (fun g => foamGen (Sum.inl g)) id (fun _ _ => rfl)
      (fun g => foamGen_bare ORel ofoamAux (Sum.inl g)) s hy)⟩

/-- A diagram lies on at most one foam skeleton. -/
theorem IsOnSkeleton.eq {o : Bool} {s s' : (foamSig o).Kind} {d : Diagram Unit}
    (h : IsOnSkeleton o s d) (h' : IsOnSkeleton o s' d) : s = s' := by
  cases o
  · exact Subtype.ext (h.symm.trans h')
  · exact Subtype.ext (h.symm.trans h')

end ArrowSpace

end WFoamB
