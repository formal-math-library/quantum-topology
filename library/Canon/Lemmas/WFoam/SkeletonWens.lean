import Canon.Lemmas.WFoam.CongParity
import Canon.Lemmas.WFoam.SkeletonLoops
import Canon.Lemmas.WFoam.WenCancel

/-!
# The skeleta of w-tangled foams by the wen relations alone

The skeleton circuit algebra of w-tangled foams is presented by vertices, caps and wens and the
relations W², CW and TV. The kinds of `wTF` are defined as classes under the larger congruence
that also allows forgetting crossings and is respected by the auxiliary operations. For valid
diagrams the two equivalences agree (`WFoamB.Skeleton.mk_eq_iff`): the congruence keeps the
reduced wen parities of the edges and the parities of the numbers of wens on the closed
components, and these determine a diagram without crossings up to W², CW and TV, since twisting
the negative vertices and suitable caps leaves at most one wen on each edge.
-/

namespace WFoamB

open Diagram

/-- The relations of skeleta of w-tangled foams between valid diagrams: equality on a skeleton,
W², CW and TV. -/
def SkeletonMove (a b : Diagram Bool) : Prop :=
  a.Valid ∧ b.Valid ∧ (Same a b ∨ MoveW2 a b ∨ MoveCW a b ∨ MoveTV a b)

theorem SkeletonMove.wRel {a b : Diagram Bool} (h : SkeletonMove a b) : WRel a b := by
  obtain ⟨ha, hb, h | h | h | h⟩ := h
  · exact Or.inl ⟨ha, hb, Or.inl h⟩
  · exact Or.inr ⟨ha, hb, Or.inr (Or.inl h)⟩
  · exact Or.inr ⟨ha, hb, Or.inr (Or.inr (Or.inl h))⟩
  · exact Or.inr ⟨ha, hb, Or.inr (Or.inr (Or.inr h))⟩

namespace Diagram

/-- A wen relation between diagrams without chords is a relation of skeleta. -/
theorem skeletonMove_of_wenRel {a b : Diagram Bool} (h : WenRel a b) (hc : a.chords = []) :
    SkeletonMove a b ∧ b.chords = [] := by
  obtain ⟨ha, hb, ⟨c, hm, -⟩ | h | h | h⟩ := h
  · rw [crossings, hc] at hm
    simp at hm
  · exact ⟨⟨ha, hb, Or.inr (Or.inl h)⟩, by rw [show b = a.mapWords dropWens from h]; exact hc⟩
  · refine ⟨⟨ha, hb, Or.inr (Or.inr (Or.inl h))⟩, ?_⟩
    obtain ⟨k, -, -, rfl⟩ := h
    exact hc
  · refine ⟨⟨ha, hb, Or.inr (Or.inr (Or.inr h))⟩, ?_⟩
    obtain ⟨v, -, -, -, -, rfl⟩ := h
    exact hc

/-- A chain of wen relations between diagrams without chords is a chain of relations of
skeleta. -/
theorem eqvGen_skeletonMove_of_reflTransGen {a b : Diagram Bool}
    (h : Relation.ReflTransGen WenRel a b) (hc : a.chords = []) :
    Relation.EqvGen SkeletonMove a b ∧ b.chords = [] := by
  induction h with
  | refl => exact ⟨Relation.EqvGen.refl _, hc⟩
  | tail _ hxy ih =>
    obtain ⟨hm, hy⟩ := skeletonMove_of_wenRel hxy ih.2
    exact ⟨Relation.EqvGen.trans _ _ _ ih.1 (Relation.EqvGen.rel _ _ hm), hy⟩

/-- A word of as many wens as the parity of the number of wens of a word. -/
def wenNormal (w : List Mark) : List Mark :=
  List.replicate (wenCount w % 2) Mark.wen

/-- A valid diagram without chords is turned by W² into the one with at most one wen on each
word. -/
theorem eqvGen_wenNormal : ∀ (n : ℕ) {d : Diagram Bool}, d.wenWeight ≤ n → d.Valid →
    d.chords = [] → Relation.EqvGen SkeletonMove d (d.mapWords wenNormal) := by
  intro n
  induction n with
  | zero =>
    intro d hn hd hc
    exact eqvGen_wenNormal_aux hd hc fun w hw hlt => absurd hlt (by omega)
  | succ n ih =>
    intro d hn hd hc
    refine eqvGen_wenNormal_aux hd hc fun w hw hlt => ?_
    exact ih (by omega) (hd.mapWords fun u => by rw [filter_dropWens]) hc
where
  eqvGen_wenNormal_aux {d : Diagram Bool} (hd : d.Valid) (hc : d.chords = [])
      (step : ∀ w ∈ d.words, (d.mapWords dropWens).wenWeight < d.wenWeight →
        Relation.EqvGen SkeletonMove (d.mapWords dropWens)
          ((d.mapWords dropWens).mapWords wenNormal)) :
      Relation.EqvGen SkeletonMove d (d.mapWords wenNormal) := by
    have hall : ∀ w ∈ d.words, ∀ x ∈ w, x = Mark.wen := by
      intro w hw x hx
      by_contra hne
      have h2 := hd.2
      rw [hc] at h2
      have hmem : x ∈ d.marks.filter fun x => x ≠ Mark.wen :=
        List.mem_filter.2 ⟨List.mem_flatten.2 ⟨w, hw, hx⟩, by simpa using hne⟩
      simpa using h2.subset hmem
    by_cases h : ∃ w ∈ d.words, 2 ≤ w.length
    · obtain ⟨w, hw, hl⟩ := h
      obtain ⟨a, b, t, rfl⟩ : ∃ a b t, w = a :: b :: t := by
        match w, hl with
        | a :: b :: t, _ => exact ⟨a, b, t, rfl⟩
      have hinf : [Mark.wen, Mark.wen] <:+: a :: b :: t := by
        rw [hall _ hw a (by simp), hall _ hw b (by simp)]
        exact ⟨[], t, rfl⟩
      have hlt := wenWeight_mapWords_lt WFoamB.wenWeight_dropWens_le hw
        (WFoamB.wenWeight_dropWens_lt _ hinf)
      have h' := step _ hw hlt
      rw [mapWords_mapWords] at h'
      have he : wenNormal ∘ dropWens = wenNormal := funext fun u => by
        simp [wenNormal, wenCount_dropWens]
      rw [he] at h'
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _
        ⟨hd, hd.mapWords fun u => by rw [filter_dropWens], Or.inr (Or.inl rfl)⟩) h'
    · have he : d.mapWords wenNormal = d := by
        refine mapWords_eq_of_forall fun w hw => ?_
        have hl : w.length ≤ 1 := Nat.le_of_not_lt fun hl => h ⟨w, hw, hl⟩
        have := hall w hw
        match w, hl, this with
        | [], _, _ => rfl
        | [a], _, hw1 => rw [hw1 a (by simp)]; rfl
      rw [he]
      exact Relation.EqvGen.refl _
  mapWords_eq_of_forall {f : List Mark → List Mark} {d : Diagram Bool}
      (h : ∀ w ∈ d.words, f w = w) : d.mapWords f = d := by
    have h1 : d.strands.map (fun s => (s.1, f s.2.1, s.2.2)) = d.strands :=
      (List.map_congr_left fun s hs => by
        rw [h _ (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩))]; rfl).trans
        (List.map_id d.strands)
    have h2 : d.loops.map f = d.loops :=
      (List.map_congr_left fun w hw => h w (List.mem_append_right _ hw)).trans (List.map_id d.loops)
    unfold mapWords setStrands setLoops
    simp only [ends_mk, vertices_mk, caps_mk, strands_mk, chords_mk, h1, h2]
    rfl

/-- The ends that are twisted to bring a skeleton to normal form: the legs of the negative
vertices, and the caps of the edges whose wen parity is then odd. -/
def normalTwist (d : Diagram Bool) : End → Bool
  | End.cap k =>
    match d.strandAt (End.cap k) with
    | some s =>
      if s.1 = End.cap k then decide (wenCount s.2.1 % 2 = 1) != End.twist d.vertices s.2.2
      else if s.1.isCap then false
      else decide (wenCount s.2.1 % 2 = 1) != End.twist d.vertices s.1
    | none => false
  | ε => End.twist d.vertices ε

theorem normalTwist_cap (d : Diagram Bool) (k : ℕ) :
    normalTwist d (End.cap k) =
      match d.strandAt (End.cap k) with
      | some s =>
        if s.1 = End.cap k then decide (wenCount s.2.1 % 2 = 1) != End.twist d.vertices s.2.2
        else if s.1.isCap then false
        else decide (wenCount s.2.1 % 2 = 1) != End.twist d.vertices s.1
      | none => false :=
  rfl

theorem normalTwist_eq_twist (d : Diagram Bool) {ε : End} (h : ε.isCap = false) :
    normalTwist d ε = End.twist d.vertices ε := by
  rcases ε with i | ⟨v, l⟩ | k
  · rfl
  · rfl
  · cases h

/-- After the normalising twist every edge has as many wens modulo two as its reduced wen
parity says. -/
theorem parity_normalTwist {d : Diagram Bool} (hd : d.Valid) {s : Strand} (hs : s ∈ d.strands) :
    ((decide (wenCount s.2.1 % 2 = 1) != normalTwist d s.1) != normalTwist d s.2.2) =
      edgeParity (End.twist d.vertices) s.1 (wenCount s.2.1) s.2.2 := by
  have hne : s.1 ≠ s.2.2 := ends_ne_of_nodup (HasSkeleton.nodup_strandEnds hd.1) hs
  have hat : ∀ ε, s.1 = ε ∨ s.2.2 = ε → d.strandAt ε = some s := by
    intro ε hε
    cases hf : d.strandAt ε with
    | none => simpa [hε] using List.find?_eq_none.1 hf s hs
    | some y =>
      have hp : y.1 = ε ∨ y.2.2 = ε := by simpa using List.find?_some hf
      rw [eq_of_common_end (HasSkeleton.nodup_strandEnds hd.1) (List.mem_of_find?_eq_some hf) hs
        hp hε]
  obtain ⟨a, w, b⟩ := s
  have hcap : ∀ {ε : End}, ε.isCap = true → (∃ k, ε = End.cap k) ∧
      End.twist d.vertices ε = false := by
    intro ε hε
    induction ε using End.cases' with
    | tangle i => cases hε
    | leg v l => cases hε
    | cap k => exact ⟨⟨k, rfl⟩, rfl⟩
  have h1 : a.isCap = true →
      normalTwist d a = (decide (wenCount w % 2 = 1) != End.twist d.vertices b) := by
    intro h
    obtain ⟨k, rfl⟩ := (hcap h).1
    rw [normalTwist_cap, hat (End.cap k) (Or.inl rfl)]
    exact if_pos rfl
  have h2 : b.isCap = true → normalTwist d b = if a.isCap then false
      else decide (wenCount w % 2 = 1) != End.twist d.vertices a := by
    intro h
    obtain ⟨k, rfl⟩ := (hcap h).1
    rw [normalTwist_cap, hat (End.cap k) (Or.inr rfl)]
    exact if_neg hne
  unfold edgeParity
  simp only at *
  cases ha : a.isCap <;> cases hb : b.isCap
  · rw [normalTwist_eq_twist d ha, normalTwist_eq_twist d hb]
    simp
  · rw [normalTwist_eq_twist d ha, h2 hb, ha]
    simp
  · rw [normalTwist_eq_twist d hb, h1 ha]
    simp
  · rw [h2 hb, h1 ha, ha, (hcap hb).2]
    simp

/-- A valid diagram without chords is related by the relations of skeleta to the one whose
vertices are all positive and whose edges carry their reduced wen parities. -/
theorem eqvGen_normalForm {d : Diagram Bool} (hd : d.Valid) (hc : d.chords = []) :
    Relation.EqvGen SkeletonMove d ((twist (normalTwist d) d).mapWords wenNormal) := by
  have hpot : twist (normalTwist d) d = twist (potOf false
      ((List.range d.vertices.length).filter fun v => normalTwist d (End.leg v 0))
      ((List.range d.caps).filter fun k => normalTwist d (End.cap k))) d := by
    refine twist_congr hd fun ε hε => ?_
    induction ε using End.cases' with
    | tangle i => rw [potOf_tangle]; rfl
    | leg v l =>
      have hv : v < d.vertices.length := lt_of_leg_mem_skeletonEnds hε
      have hl : normalTwist d (End.leg v l) = normalTwist d (End.leg v 0) := rfl
      rw [potOf_leg, hl]
      simp [hv]
    | cap k =>
      have hk : k < d.caps := lt_of_cap_mem_skeletonEnds hε
      rw [potOf_cap]
      simp [hk]
  have h := reflTransGen_twist_potOf hd false
      ((List.range d.caps).filter fun k => normalTwist d (End.cap k)) (List.nodup_range.filter _)
      (fun k hk => List.mem_range.1 (List.mem_filter.1 hk).1)
      ((List.range d.vertices.length).filter fun v => normalTwist d (End.leg v 0))
      (List.nodup_range.filter _) (fun v hv => List.mem_range.1 (List.mem_filter.1 hv).1)
  rw [← hpot, twist_potOf_false] at h
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (eqvGen_skeletonMove_of_reflTransGen h hc).1)
    (eqvGen_wenNormal _ le_rfl (hd.twist _) hc)

/-- The normal form of a diagram without chords depends only on the numbers of ends, vertices and
caps, the edges with parities and the closed components with parities. -/
theorem same_normalForm {a b : Diagram Bool} (ha : a.Valid) (hb : b.Valid)
    (hca : a.chords = []) (hcb : b.chords = []) (h : ParityEq a b)
    (hl : a.loopParities.Perm b.loopParities) :
    Same ((twist (normalTwist a) a).mapWords wenNormal)
      ((twist (normalTwist b) b).mapWords wenNormal) := by
  have strands_eq : ∀ {d : Diagram Bool}, d.Valid →
      ((twist (normalTwist d) d).mapWords wenNormal).strands =
        d.edgeParities.map fun e => (e.1, if e.2.1 then [Mark.wen] else [], e.2.2) := by
    intro d hd
    change ((twistEnds (normalTwist d) d).strands.map fun s => (s.1, wenNormal s.2.1, s.2.2)) = _
    unfold twistEnds Diagram.edgeParities edgeParitiesOf
    simp only [strands_mk, setStrands, List.map_map]
    refine List.map_congr_left fun s hs => ?_
    simp only [Function.comp_apply]
    rw [← parity_normalTwist hd hs]
    have hn : ∀ u v : Bool, wenCount ((if u then [Mark.wen] else []) ++ s.2.1 ++
        (if v then [Mark.wen] else [])) =
        (if u then 1 else 0) + wenCount s.2.1 + (if v then 1 else 0) := by
      intro u v
      unfold wenCount
      rw [List.count_append, List.count_append]
      cases u <;> cases v <;> rfl
    unfold wenNormal
    rw [hn]
    rcases Nat.mod_two_eq_zero_or_one (wenCount s.2.1) with h0 | h0 <;>
      cases normalTwist d s.1 <;> cases normalTwist d s.2.2 <;>
        simp [Nat.add_mod, h0]
  have types_eq : ∀ {d : Diagram Bool},
      ((twist (normalTwist d) d).mapWords wenNormal).vertices =
        List.replicate d.vertices.length true := by
    intro d
    change twistTypes (normalTwist d) d.vertices = _
    refine List.ext_getElem (by simp [length_twistTypes]) fun i h1 h2 => ?_
    rw [length_twistTypes] at h1
    rw [getElem_twistTypes _ _ h1, List.getElem_replicate]
    change (d.vertices[i] != !d.vertices.getD i true) = true
    rw [getD_eq_getElem_of_lt _ _ h1]
    cases d.vertices[i] <;> rfl
  refine ⟨h.1.symm, ?_, h.2.2.1.symm, ?_, ?_, ?_⟩
  · rw [types_eq, types_eq, h.2.1]
  · change b.chords = a.chords
    rw [hca, hcb]
  · rw [strands_eq ha, strands_eq hb]
    exact (h.2.2.2.map _).symm
  · have hn : ∀ d : Diagram Bool, ((twist (normalTwist d) d).mapWords wenNormal).loops =
        d.loopParities.map fun p => if p then [Mark.wen] else [] := by
      intro d
      change d.loops.map wenNormal = (d.loops.map _).map _
      rw [List.map_map]
      refine List.map_congr_left fun w _ => ?_
      unfold wenNormal
      rcases Nat.mod_two_eq_zero_or_one (wenCount w) with h0 | h0 <;> simp [h0]
    rw [hn, hn]
    exact ((hl.symm.map _).flatMap_right _).map _

end Diagram

/-- Valid diagrams have the same skeleton of w-tangled foams exactly when their crossing-free
diagrams are joined by W², CW and TV. -/
theorem Skeleton.mk_eq_iff {a b : Diagram Bool} (ha : a.Valid) (hb : b.Valid) :
    (Quot.mk _ a : Skeleton WRel foamAux) = Quot.mk _ b ↔
      Relation.EqvGen SkeletonMove a.skeleton b.skeleton := by
  constructor
  · intro h
    have hp : ParityEq (a.skeleton : Diagram Bool) b.skeleton := by
      have hf : ∀ {d : Diagram Bool}, d.Valid → ParityEq d (d.skeleton : Diagram Bool) :=
        fun hd => Forget.parityEq ⟨hd, rfl⟩
      refine (hf ha).symm.trans (ParityEq.trans ?_ (hf hb))
      rcases Cong.parityEq_of (fun x y hxy => hxy.elim
        (fun hxy => ⟨(valid_of_wRel hxy).1, (valid_of_wRel hxy).2, hxy.parityEq⟩)
        (fun hxy => ⟨hxy.1, hxy.2 ▸ hxy.1.skeleton, hxy.parityEq⟩))
        (fun i x hx => valid_foamAux hx i)
        (fun i x y hx hy hxy => parityEq_foamAux hx hy hxy i)
        ((Cong.equivalence _ foamAux).eqvGen_iff.1 (Quot.eqvGen_exact h)) with rfl | ⟨-, -, hp⟩
      · exact ParityEq.refl _
      · exact hp
    have hl : (a.skeleton : Diagram Bool).loopParities.Perm
        (b.skeleton : Diagram Bool).loopParities := by
      rw [loopParities_skeleton, loopParities_skeleton]
      exact Skeleton.loopParities_perm_of_mk_eq h
    have hna := eqvGen_normalForm ha.skeleton (d := a.skeleton) rfl
    have hnb := eqvGen_normalForm hb.skeleton (d := b.skeleton) rfl
    have hv : ∀ {x y : Diagram Bool}, Relation.EqvGen SkeletonMove x y → (x.Valid ↔ y.Valid) := by
      intro x y hxy
      induction hxy with
      | rel _ _ h => exact iff_of_true h.1 h.2.1
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact Relation.EqvGen.trans _ _ _ hna (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _
      ⟨(hv hna).1 ha.skeleton, (hv hnb).1 hb.skeleton, Or.inl (same_normalForm ha.skeleton hb.skeleton rfl rfl
        hp hl)⟩) (Relation.EqvGen.symm _ _ hnb))
  · intro h
    have hforget : ∀ {d : Diagram Bool}, d.Valid →
        (Quot.mk _ d : Skeleton WRel foamAux) = Quot.mk _ d.skeleton :=
      fun hd => Quot.sound (Cong.of _ _ (Or.inr ⟨hd, rfl⟩))
    rw [hforget ha, hforget hb]
    clear hforget ha hb
    generalize (a.skeleton : Diagram Bool) = x, (b.skeleton : Diagram Bool) = y at h ⊢
    induction h with
    | rel x y hxy => exact Quot.sound (Cong.of _ _ (Or.inl hxy.wRel))
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end WFoamB
