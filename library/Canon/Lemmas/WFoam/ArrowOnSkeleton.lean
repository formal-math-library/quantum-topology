import Canon.Lemmas.WFoam.ArrowDegree
import Canon.Lemmas.WFoam.ArrowFlowRel
import Canon.Lemmas.WFoam.CongParity
import Canon.Lemmas.WFoam.SkeletonDegreeZero

/-!
# The arrow diagrams on a foam skeleton lie on that skeleton

Every element of the space of arrow diagrams of degree `m` on a foam skeleton `s` is the class
of a formal combination of valid diagrams with `m` arrows whose skeleton is `s`
(`WFoamB.ArrowSpace.exists_mk_eq_of_mem_part_false` for the w-tangled foams and
`WFoamB.ArrowSpace.exists_mk_eq_of_mem_part_true` for the orientable ones): the generators lie
on their skeleta, and the disjoint union, the wiring diagrams and the auxiliary operations act
on the skeleton of an arrow diagram as they act on skeleta. For the auxiliary operations this
is `WFoamB.ArrowOp.skeleton_of_mem_aux`: every term of an operation on a valid arrow diagram
has the skeleton that the operation of the foams gives on the skeleton of the diagram.

It follows that the spaces of arrow diagrams depend on the skeleton: over a field in which `2`
is not zero, the class of a diagram that a weight of `WFoamB.ArrowFlow.V` detects lies in the
spaces of arrow diagrams on those skeleta only that have its numbers of tangle ends, of
vertices and of caps (`WFoamB.ArrowSpace.counts_eq_of_of_mem_part_false`,
`WFoamB.ArrowSpace.counts_eq_of_of_mem_part_true`).
-/

namespace WFoamB

open Diagram

namespace Mark

/-- The wens of a word from which arrow ends are removed are the wens of the word. -/
theorem filter_wen_restrict (cs : List ℕ) (f : ℕ → ℕ) (w : List Mark) :
    (Mark.restrict cs f w).filter (fun x => decide (x = Mark.wen)) =
      w.filter fun x => decide (x = Mark.wen) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases hx : x = Mark.wen
    · subst hx
      rw [restrict_cons_wen, List.filter_cons_of_pos (by simp),
        List.filter_cons_of_pos (by simp), ih]
    · by_cases hs : Mark.survives cs x = true
      · rw [restrict_cons_of_survives cs f hs,
          List.filter_cons_of_neg (by simpa [map_eq_wen_iff] using hx),
          List.filter_cons_of_neg (by simpa using hx), ih]
      · rw [restrict_cons_of_not_survives cs f hs,
          List.filter_cons_of_neg (by simpa using hx), ih]

end Mark

namespace Diagram

/-- Removing arrow ends from the words of a diagram does not change its skeleton. -/
theorem skeleton_reword_restrict {σ τ ρ : Type} (cs : List ℕ) (f : ℕ → ℕ) (cs' : List τ)
    (d : Diagram σ) :
    ((d.reword (Mark.restrict cs f) cs').skeleton : Diagram ρ) = d.skeleton := by
  unfold skeleton reword
  simp only [ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk, List.map_map,
    Function.comp_def, Mark.filter_wen_restrict]

end Diagram

namespace ArrowOp

/-- **The auxiliary operations act on the skeleton of an arrow diagram as on skeleta**: every
term of an auxiliary operation on a valid arrow diagram has the skeleton that the
corresponding auxiliary operation of the orientable foams gives on the skeleton of the
diagram. -/
theorem skeleton_of_mem_aux (i : (End ⊕ End ⊕ End) ⊕ Unit) {d : Diagram Unit} (hd : d.Valid)
    {t : ℤ × Diagram Unit} (ht : t ∈ aux i d) :
    (t.2.skeleton : Diagram Bool) = ofoamAux i d.skeleton := by
  obtain ⟨f, hf⟩ := removeChords_eq (List.range d.chords.length) d
  rw [← reword_eq] at hf
  have hv := ArrowFlow.valid_removeChords hd (List.range d.chords.length)
  rw [hf] at hv
  have hb : (d.reword (Mark.restrict (List.range d.chords.length) f)
      (removeChords (List.range d.chords.length) d).chords).Bare := by
    intro x hx
    rw [marks_reword_restrict] at hx
    unfold Mark.restrict at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hy1, hy2⟩ := List.mem_filter.1 hy
    rcases y with (c | c) | u
    · have hc := hd.chord_lt hy1 (c := c) rfl
      have hy3 : Mark.survives (List.range d.chords.length) (Mark.over c) = true := hy2
      rw [Mark.survives_over] at hy3
      exact absurd (List.mem_range.2 hc) (of_decide_eq_true hy3)
    · have hc := hd.chord_lt hy1 (c := c) rfl
      have hy3 : Mark.survives (List.range d.chords.length) (Mark.under c) = true := hy2
      rw [Mark.survives_under] at hy3
      exact absurd (List.mem_range.2 hc) (of_decide_eq_true hy3)
    · rfl
  obtain ⟨d', -, -, h1, h2⟩ := aux_of_bare i hv (hv.bare_iff.1 hb)
  rw [skeleton_reword_restrict] at h2
  rw [← h2]
  have hd0 : d.reword (Mark.restrict [] id) d.chords = d := reword_restrict_nil_id d
  rcases natural_aux i hd with ⟨x, hx, hxw, hz⟩ | ⟨w, u, q, U, hw, hu, hq, hqm, hsh⟩
  · have h := hz [] id d.chords (decide_eq_true fun c hc => absurd hc List.not_mem_nil)
    rw [hd0] at h
    rw [h] at ht
    exact absurd ht List.not_mem_nil
  · have hA := (hsh [] id d.chords (by rw [hd0]; exact hd)).1
    simp only [hd0, Mark.restrict_nil_id] at hA
    have hB := hsh (List.range d.chords.length) f
      (removeChords (List.range d.chords.length) d).chords hv
    rw [hA] at ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
    have hmem : ((-1 : ℤ) ^ (Mark.restrict (List.range d.chords.length) f u).countP q,
        U (Mark.restrict (List.range d.chords.length) f p.1)
          (Mark.restrict (List.range d.chords.length) f p.2)
          (d.reword (Mark.restrict (List.range d.chords.length) f)
            (removeChords (List.range d.chords.length) d).chords)) ∈
        aux i (d.reword (Mark.restrict (List.range d.chords.length) f)
          (removeChords (List.range d.chords.length) d).chords) := by
      rw [hB.1]
      exact List.mem_map.2
        ⟨_, mem_splitWord_restrict (List.range d.chords.length) f hp, rfl⟩
    rw [h1, List.mem_singleton] at hmem
    have hU := (Prod.mk.inj hmem).2
    change ((U p.1 p.2 d).skeleton : Diagram Bool) = d'.skeleton
    rw [← hU, ← hB.2 p.1 p.2, skeleton_reword_restrict]

end ArrowOp

/-! ### The skeleton of the action of a wiring diagram -/

/-- The skeleton of the action of a wiring diagram on a valid arrow diagram, with any number
of arrows, is the action of the wiring diagram on its skeleton. -/
theorem Skeleton.rewire_mk_skeleton_of_valid {κ : Type} {M : Diagram Bool → Diagram Bool → Prop}
    {u : κ → Diagram Bool → Diagram Bool} {ins : List (List Bool)} {out : List Bool}
    (W : WiringDiagram ins out) {d : Diagram Unit} (hd : d.Valid) :
    Skeleton.rewire W (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton M u) =
      Quot.mk _ (Diagram.rewire W d).skeleton := by
  change (Quot.mk _ (properOp (Diagram.rewire W) d.skeleton) : Skeleton M u) = _
  have hr : Diagram.rewire W (d.skeleton : Diagram Bool) = (Diagram.rewire W d).skeleton :=
    rewire_reword (fun w => w.filter fun x => decide (x = Mark.wen)) [] rfl
      (fun a b => List.filter_append a b) W d
  unfold properOp proper
  rw [if_pos hd.skeleton, hr, if_pos (hd.rewire W).skeleton]

namespace ArrowSpace

variable (K : Type*) [Field K] {κ : Type} (M : Diagram Bool → Diagram Bool → Prop)
  (u : κ → Diagram Bool → Diagram Bool)

/-- The formal combinations of the valid arrow diagrams whose skeleton is `s`. -/
def skeletonSpan (s : Skeleton M u) : Submodule K (Diagram Unit →₀ K) :=
  Finsupp.supported K K
    {d | d.Valid ∧ (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton M u) = s}

variable {K M u}

/-- A formal combination lies on a skeleton when every diagram that occurs in it is valid and
has that skeleton. -/
theorem mem_skeletonSpan {s : Skeleton M u} {x : Diagram Unit →₀ K} :
    x ∈ skeletonSpan K M u s ↔
      ∀ d ∈ x.support, d.Valid ∧ (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton M u) = s := by
  unfold skeletonSpan
  rw [Finsupp.mem_supported]
  exact Iff.rfl

/-- A multiple of a valid diagram lies on the skeleton of the diagram. -/
theorem single_mem_skeletonSpan {s : Skeleton M u} {d : Diagram Unit} (hd : d.Valid)
    (hs : (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton M u) = s) (c : K) :
    Finsupp.single d c ∈ skeletonSpan K M u s :=
  Finsupp.single_mem_supported K c ⟨hd, hs⟩

/-- A sum of terms with signs lies on a skeleton when each of its diagrams does. -/
theorem formalSum_mem_skeletonSpan {s : Skeleton M u} {ts : List (ℤ × Diagram Unit)}
    (h : ∀ t ∈ ts, t.2.Valid ∧ (Quot.mk _ (t.2.skeleton : Diagram Bool) : Skeleton M u) = s) :
    ArrowRel.formalSum K ts ∈ skeletonSpan K M u s := by
  induction ts with
  | nil =>
    rw [ArrowFlow.formalSum_nil]
    exact Submodule.zero_mem _
  | cons t ts ih =>
    rw [formalSum_cons]
    exact Submodule.add_mem _
      (single_mem_skeletonSpan (h t List.mem_cons_self).1 (h t List.mem_cons_self).2 _)
      (ih fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))

/-- A combination of formal combinations on a skeleton lies on that skeleton. -/
theorem linearCombination_mem_skeletonSpan {s : Skeleton M u}
    {v : Diagram Unit → Diagram Unit →₀ K} {x : Diagram Unit →₀ K}
    (hv : ∀ d ∈ x.support, v d ∈ skeletonSpan K M u s) :
    Finsupp.linearCombination K v x ∈ skeletonSpan K M u s := by
  rw [Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ (hv d hd)

/-- The disjoint union of arrow diagrams on two skeleta lies on the disjoint union of the
skeleta. -/
theorem juxtLin_mem_skeletonSpan {s s' : Skeleton M u} {x y : Diagram Unit →₀ K}
    (hx : x ∈ skeletonSpan K M u s) (hy : y ∈ skeletonSpan K M u s') :
    juxtLin K x y ∈ skeletonSpan K M u (Skeleton.juxt s s') := by
  unfold juxtLin
  rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ (linearCombination_mem_skeletonSpan fun b hb =>
    formalSum_mem_skeletonSpan fun t ht => ?_)
  obtain ⟨ha1, ha2⟩ := mem_skeletonSpan.1 hx a ha
  obtain ⟨hb1, hb2⟩ := mem_skeletonSpan.1 hy b hb
  unfold juxtTerms at ht
  split_ifs at ht
  · rw [List.mem_singleton] at ht
    rw [ht]
    exact ⟨(valid_juxt_iff_right ha1 _).2 hb1,
      by rw [← Skeleton.juxt_mk_skeleton ha1 hb1, ha2, hb2]⟩
  · cases ht

/-- The disjoint union of a list of combinations of arrow diagrams on skeleta lies on the
disjoint union of the skeleta. -/
theorem foldr_juxtLin_mem_skeletonSpan (l : List ((Diagram Unit →₀ K) × Skeleton M u))
    (h : ∀ p ∈ l, p.1 ∈ skeletonSpan K M u p.2) :
    (l.map Prod.fst).foldr (fun x z => juxtLin K x z) (Finsupp.single Diagram.empty 1) ∈
      skeletonSpan K M u (Skeleton.juxtAll (l.map Prod.snd)) := by
  induction l with
  | nil => exact single_mem_skeletonSpan valid_empty rfl 1
  | cons p l ih =>
    rw [List.map_cons, List.map_cons, List.foldr_cons]
    exact juxtLin_mem_skeletonSpan (h p List.mem_cons_self)
      (ih fun p' hp' => h p' (List.mem_cons_of_mem _ hp'))

/-- The action of a wiring diagram on arrow diagrams on a skeleton lies on the skeleton on
which the wiring diagram sends it. -/
theorem rewireLin_mem_skeletonSpan {ins : List (List Bool)} {out : List Bool}
    (W : WiringDiagram ins out) {s : Skeleton M u} {x : Diagram Unit →₀ K}
    (hx : x ∈ skeletonSpan K M u s) :
    rewireLin K W x ∈ skeletonSpan K M u (Skeleton.rewire W s) := by
  refine linearCombination_mem_skeletonSpan fun d hd => formalSum_mem_skeletonSpan fun t ht => ?_
  obtain ⟨hd1, hd2⟩ := mem_skeletonSpan.1 hx d hd
  have hv : ∀ t ∈ [((1 : ℤ), Diagram.rewire W d)], t.2.Valid := fun t ht => by
    rw [List.mem_singleton] at ht
    rw [ht]
    exact hd1.rewire W
  unfold guard at ht
  rw [if_pos hd1, if_pos hv, List.mem_singleton] at ht
  rw [ht]
  exact ⟨hd1.rewire W, by rw [← Skeleton.rewire_mk_skeleton_of_valid W hd1, hd2]⟩

/-- An auxiliary operation on arrow diagrams on a skeleton lies on the skeleton on which the
corresponding auxiliary operation of the foams sends it. -/
theorem auxLin_mem_skeletonSpan (i : (End ⊕ End ⊕ End) ⊕ Unit) (j : κ)
    (hu : ∀ d, u j d = ofoamAux i d) {s : Skeleton M u} {x : Diagram Unit →₀ K}
    (hx : x ∈ skeletonSpan K M u s) :
    auxLin K i x ∈ skeletonSpan K M u (Skeleton.aux j s) := by
  refine linearCombination_mem_skeletonSpan fun d hd => formalSum_mem_skeletonSpan fun t ht => ?_
  obtain ⟨hd1, hd2⟩ := mem_skeletonSpan.1 hx d hd
  unfold guard at ht
  rw [if_pos hd1, if_pos fun t ht => ArrowOp.valid_of_mem_aux hd1 i ht] at ht
  have hv := ArrowOp.valid_of_mem_aux hd1 i ht
  exact ⟨hv, by
    rw [← hd2, Skeleton.aux_mk_skeleton M u j hd1 hv
      ((ArrowOp.skeleton_of_mem_aux i hd1 ht).trans (hu _).symm)]⟩

/-- **The arrow diagrams on a skeleton lie on the skeleton**, for families of subspaces
indexed by the skeleta of a presented circuit algebra: when the generators lie on their
skeleta and the skeleta of the outputs of the operations are their actions on skeleta,
every formal combination of arrow diagrams on a skeleton is a combination of valid diagrams
with that skeleton. -/
theorem combOn_le_skeletonSpan {S γ ι : Type} (k : γ → S) (G : γ → Diagram Bool)
    (W : (Σ (ins : List (List Bool)) (out : List Bool), WiringDiagram ins out) → List S → S)
    (U : ι → S → S) (a : ι → (End ⊕ End ⊕ End) ⊕ Unit) (sk : S → Skeleton M u) (j : ι → κ)
    (hG : ∀ g, (G g).Valid ∧ ((G g).mapChords fun _ => ()).Valid ∧
      (Quot.mk _ (G g) : Skeleton M u) = sk (k g))
    (hF : ∀ d : Diagram Bool, d.Valid → (Quot.mk _ d.skeleton : Skeleton M u) = Quot.mk _ d)
    (hW : ∀ D l, sk (W D l) = Skeleton.rewire D.2.2 (Skeleton.juxtAll (l.map sk)))
    (hU : ∀ i s, sk (U i s) = Skeleton.aux (j i) (sk s))
    (hu : ∀ i d, u (j i) d = ofoamAux (a i) d) (s : S) (m : ℕ) :
    combOn K k G W U a s m ≤ skeletonSpan K M u (sk s) := fun _ hx =>
  mem_combOn_iff.1 hx (fun s _ => skeletonSpan K M u (sk s))
    (fun g => single_mem_skeletonSpan (hG g).2.1
      (show (Quot.mk _ (((G g).mapChords fun _ => ()).skeleton : Diagram Bool) :
          Skeleton M u) = sk (k g) from (hF _ (hG g).1).trans (hG g).2.2) 1)
    (fun D l t y hy => by
      have h := foldr_juxtLin_mem_skeletonSpan (List.ofFn fun i => (y i, sk (l.get i)))
        fun p hp => by
          obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp
          exact hy i
      rw [List.map_ofFn, List.map_ofFn] at h
      have h2 : (List.ofFn (Prod.snd ∘ fun i => (y i, sk (l.get i)))) = l.map sk := by
        conv_rhs => rw [← List.ofFn_get (l := l)]
        exact (List.map_ofFn (f := l.get) (g := sk)).symm
      rw [h2] at h
      rw [hW]
      exact rewireLin_mem_skeletonSpan D.2.2 h)
    (fun i s _ _ hy => by
      rw [hU]
      exact auxLin_mem_skeletonSpan (a i) (j i) (hu i) hy)

/-- A valid diagram of foams and its skeleton have the same class among the skeleta. -/
theorem mk_skeleton_eq_mk (d : Diagram Bool) (hd : d.Valid) :
    (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton M u) = Quot.mk _ d :=
  (Quot.sound (Cong.of _ u (Or.inr ⟨hd, rfl⟩))).symm

/-- The generators of the foams are valid diagrams. -/
theorem foamGen_valid (g : (Bool ⊕ (Bool × Bool × Bool × Bool) ⊕ Unit) ⊕ Unit) :
    (foamGen g).Valid := by
  revert g
  decide

variable (K)

/-- **Every arrow diagram on a skeleton of w-tangled foams is a combination of diagrams on
that skeleton**: every element of the space of arrow diagrams of degree `m` on the skeleton
`s` is the class of a formal combination of valid diagrams with exactly `m` arrows whose
skeleton, the diagram without its arrows, has the class `s`. -/
theorem exists_mk_eq_of_mem_part_false (s : skeletonSig.Kind) (m : ℕ) {x : Raw K false}
    (h : x ∈ part K false s m) :
    ∃ y : Diagram Unit →₀ K, mk K false y = x ∧ ∀ d ∈ y.support, d.Valid ∧
      d.chords.length = m ∧
      (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton WRel foamAux) = s.1 := by
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 h
  have h1 := mem_degreeSpan.1 (combOn_le_degreeSpan _ _ _ _ _ s m hy)
  have h2 := mem_skeletonSpan.1 (combOn_le_skeletonSpan (M := WRel) (u := foamAux) _ _ _ _ _
    Subtype.val id (fun g => ⟨foamGen_valid g, ArrowFlow.valid_foamGen g, rfl⟩)
    mk_skeleton_eq_mk (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) s m hy)
  exact ⟨y, rfl, fun d hd => ⟨(h2 d hd).1, h1 d hd, (h2 d hd).2⟩⟩

/-- **Every arrow diagram on a skeleton of orientable w-tangled foams is a combination of
diagrams on that skeleton**: every element of the space of arrow diagrams of degree `m` on
the skeleton `s` is the class of a formal combination of valid diagrams with exactly `m`
arrows whose skeleton, the diagram without its arrows, has the class `s`. -/
theorem exists_mk_eq_of_mem_part_true (s : oSkeletonSig.Kind) (m : ℕ) {x : Raw K true}
    (h : x ∈ part K true s m) :
    ∃ y : Diagram Unit →₀ K, mk K true y = x ∧ ∀ d ∈ y.support, d.Valid ∧
      d.chords.length = m ∧
      (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton ORel ofoamAux) = s.1 := by
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 h
  have h1 := mem_degreeSpan.1 (combOn_le_degreeSpan _ _ _ _ _ s m hy)
  have h2 := mem_skeletonSpan.1 (combOn_le_skeletonSpan (M := ORel) (u := ofoamAux) _ _ _ _ _
    Subtype.val id
    (fun g => ⟨foamGen_valid (Sum.inl g), ArrowFlow.valid_foamGen (Sum.inl g), rfl⟩)
    mk_skeleton_eq_mk (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) s m hy)
  exact ⟨y, rfl, fun d hd => ⟨(h2 d hd).1, h1 d hd, (h2 d hd).2⟩⟩

/-! ### Linear functionals and the skeleton -/

/-- The value of a linear functional on the class of a formal combination of diagrams is the
combination of its values on the classes of the diagrams. -/
theorem map_mk_eq_sum {V : Type*} [AddCommGroup V] [Module K V] (o : Bool)
    (φ : Raw K o →ₗ[K] V) (y : Diagram Unit →₀ K) :
    φ (mk K o y) = y.sum fun d c => c • φ (of K o d) := by
  conv_lhs => rw [← Finsupp.sum_single y]
  rw [map_finsuppSum, map_finsuppSum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have e : Finsupp.single d (y d) = y d • Finsupp.single d (1 : K) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  change φ (mk K o (Finsupp.single d (y d))) = y d • φ (mk K o (Finsupp.single d 1))
  rw [e, map_smul, map_smul]

/-- A linear map that vanishes on the classes of the valid diagrams with `m` arrows on a
skeleton of w-tangled foams vanishes on the space of arrow diagrams of degree `m` on that
skeleton. -/
theorem map_eq_zero_of_mem_part_false {V : Type*} [AddCommGroup V] [Module K V]
    (φ : Raw K false →ₗ[K] V) (s : skeletonSig.Kind) (m : ℕ)
    (hφ : ∀ d : Diagram Unit, d.Valid → d.chords.length = m →
      (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton WRel foamAux) = s.1 →
        φ (of K false d) = 0)
    {x : Raw K false} (hx : x ∈ part K false s m) : φ x = 0 := by
  obtain ⟨y, rfl, hy⟩ := exists_mk_eq_of_mem_part_false K s m hx
  rw [map_mk_eq_sum]
  exact Finset.sum_eq_zero fun d hd =>
    (congrArg (y d • ·) (hφ d (hy d hd).1 (hy d hd).2.1 (hy d hd).2.2)).trans (smul_zero _)

/-- A linear map that vanishes on the classes of the valid diagrams with `m` arrows on a
skeleton of orientable w-tangled foams vanishes on the space of arrow diagrams of degree `m`
on that skeleton. -/
theorem map_eq_zero_of_mem_part_true {V : Type*} [AddCommGroup V] [Module K V]
    (φ : Raw K true →ₗ[K] V) (s : oSkeletonSig.Kind) (m : ℕ)
    (hφ : ∀ d : Diagram Unit, d.Valid → d.chords.length = m →
      (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton ORel ofoamAux) = s.1 →
        φ (of K true d) = 0)
    {x : Raw K true} (hx : x ∈ part K true s m) : φ x = 0 := by
  obtain ⟨y, rfl, hy⟩ := exists_mk_eq_of_mem_part_true K s m hx
  rw [map_mk_eq_sum]
  exact Finset.sum_eq_zero fun d hd =>
    (congrArg (y d • ·) (hφ d (hy d hd).1 (hy d hd).2.1 (hy d hd).2.2)).trans (smul_zero _)

end ArrowSpace

/-! ### The numbers of ends, of vertices and of caps of a skeleton -/

/-- Foam diagrams with the same skeleton of w-tangled foams have the same numbers of tangle
ends, of vertices and of caps and the same edges with the same reduced wen parities. -/
theorem Skeleton.parityEq_of_mk_eq {a b : Diagram Bool}
    (h : (Quot.mk _ a : Skeleton WRel foamAux) = Quot.mk _ b) : ParityEq a b := by
  rcases Cong.parityEq_of (fun a b hab => hab.elim
    (fun hab => ⟨(valid_of_wRel hab).1, (valid_of_wRel hab).2, hab.parityEq⟩)
    (fun hab => ⟨hab.1, hab.2 ▸ hab.1.skeleton, hab.parityEq⟩))
    (fun i a ha => valid_foamAux ha i)
    (fun i a b ha hb hab => parityEq_foamAux ha hb hab i)
    ((Cong.equivalence _ foamAux).eqvGen_iff.1 (Quot.eqvGen_exact h)) with rfl | ⟨-, -, hp⟩
  · exact ParityEq.refl _
  · exact hp

/-- Foam diagrams with the same skeleton of orientable w-tangled foams have the same numbers
of tangle ends, of vertices and of caps and the same edges with the same reduced wen
parities. -/
theorem Skeleton.parityEq_of_mk_eq_orientable {a b : Diagram Bool}
    (h : (Quot.mk _ a : Skeleton ORel ofoamAux) = Quot.mk _ b) : ParityEq a b :=
  Cong.parityEq_orientable
    (Or.inr ((Cong.equivalence _ ofoamAux).eqvGen_iff.1 (Quot.eqvGen_exact h)))

namespace ArrowSpace

variable {K : Type*} [Field K]

open ArrowFlow in
/-- **The space of arrow diagrams on a skeleton of w-tangled foams depends on the skeleton**:
over a field in which `2` is not zero, if the class of a diagram with a nonzero weight, for
some pair of functions on the ends, lies in the space of arrow diagrams on the skeleton `s`,
in any degree, then every foam diagram with skeleton `s` has as many tangle ends, vertices
and caps as the diagram. -/
theorem counts_eq_of_of_mem_part_false (h2 : (2 : K) ≠ 0) {d₀ : Diagram Unit}
    (θ : End → K × K) (hV : V θ d₀ ≠ 0) (s : skeletonSig.Kind) (m : ℕ)
    (h : of K false d₀ ∈ part K false s m) {e : Diagram Bool}
    (he : (Quot.mk _ e : Skeleton WRel foamAux) = s.1) :
    e.ends = d₀.ends ∧ e.vertices.length = d₀.vertices.length ∧ e.caps = d₀.caps := by
  classical
  obtain ⟨φ, hφ⟩ := exists_weight h2 false θ (cls K d₀)
  by_contra hne
  have h0 := map_eq_zero_of_mem_part_false K φ s m (fun d _ _ hs => by
    rw [hφ, if_neg]
    intro hc
    have hp := Skeleton.parityEq_of_mk_eq (hs.trans he.symm)
    exact hne ⟨hp.1.symm.trans (congrArg Prod.fst hc),
      hp.2.1.symm.trans (congrArg (fun c => c.2.1) hc),
      hp.2.2.1.symm.trans (congrArg (fun c => c.2.2.1) hc)⟩) h
  rw [hφ, if_pos rfl] at h0
  exact hV h0

open ArrowFlow in
/-- **The space of arrow diagrams on a skeleton of orientable w-tangled foams depends on the
skeleton**: over a field in which `2` is not zero, if the class of a diagram with a nonzero
weight, for some pair of functions on the ends, lies in the space of arrow diagrams on the
skeleton `s`, in any degree, then every foam diagram with skeleton `s` has as many tangle
ends, vertices and caps as the diagram. -/
theorem counts_eq_of_of_mem_part_true (h2 : (2 : K) ≠ 0) {d₀ : Diagram Unit}
    (θ : End → K × K) (hV : V θ d₀ ≠ 0) (s : oSkeletonSig.Kind) (m : ℕ)
    (h : of K true d₀ ∈ part K true s m) {e : Diagram Bool}
    (he : (Quot.mk _ e : Skeleton ORel ofoamAux) = s.1) :
    e.ends = d₀.ends ∧ e.vertices.length = d₀.vertices.length ∧ e.caps = d₀.caps := by
  classical
  obtain ⟨φ, hφ⟩ := exists_weight h2 true θ (cls K d₀)
  by_contra hne
  have h0 := map_eq_zero_of_mem_part_true K φ s m (fun d _ _ hs => by
    rw [hφ, if_neg]
    intro hc
    have hp := Skeleton.parityEq_of_mk_eq_orientable (hs.trans he.symm)
    exact hne ⟨hp.1.symm.trans (congrArg Prod.fst hc),
      hp.2.1.symm.trans (congrArg (fun c => c.2.1) hc),
      hp.2.2.1.symm.trans (congrArg (fun c => c.2.2.1) hc)⟩) h
  rw [hφ, if_pos rfl] at h0
  exact hV h0

end ArrowSpace

end WFoamB
