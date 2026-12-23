import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.RenamingColumn
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MarkedDiagram
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.StepMap
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The arcs of a marked link diagram

On an edge each mark but the first ends an arc from the mark before it, and on a circle each mark
starts one to the next. Excluding all marks but the first on each edge and circle, along the arcs
other than the first on each circle, is excluding a regular column whose ideal is the kernel of
setting the marks on one edge or circle equal.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.LinkMarking

variable {D : LinkDiagram} (μ : LinkMarking D)

lemma edgeMarks_pos_of_link (x : DiagramEdge (VirtualTangleDiagram.ofLinkDiagram D)) :
    0 < μ.edgeMarks x := by
  obtain ⟨y | i, h⟩ := x
  · cases hz : (VirtualTangleDiagram.ofLinkDiagram D).edge (.inl y) with
    | inl z => exact μ.edgeMarks_pos _ y z rfl hz
    | inr i => exact i.elim0
  · exact i.elim0

/-- The mark next to a mark: the one before it on an edge, the one after it on a circle. -/
def neighbour : μ.InternalMark → μ.InternalMark
  | .inl ⟨x, k⟩ => .inl ⟨x, ⟨k - 1, (Nat.sub_le _ _).trans_lt k.2⟩⟩
  | .inr ⟨f, k⟩ => .inr ⟨f, ⟨(k + 1) % μ.circleMarks f, Nat.mod_lt _ k.pos⟩⟩

/-- The arc that ends at a mark of an edge or starts at one of a circle. -/
def arcOfMark : μ.InternalMark → μ.Ring × μ.Ring
  | .inl m => (X (.inl m), X (μ.neighbour (.inl m)))
  | .inr m => (X (μ.neighbour (.inr m)), X (.inr m))

/-- The mark has an arc of its own: it is not the first of an edge. -/
def HasArc : μ.InternalMark → Prop :=
  Sum.elim (fun m => (m.2 : ℕ) ≠ 0) fun _ => True

lemma edgePoints_ofLink (x : DiagramEdge (VirtualTangleDiagram.ofLinkDiagram D)) :
    μ.edgePoints x = List.ofFn fun k => X (.inl ⟨x, k⟩) := by
  have h : ∀ z, μ.endPoint z = [] := fun z => by
    rcases z with y | i
    · rfl
    · exact i.elim0
  simp [Marking.edgePoints, h]

lemma edgeArcs_eq (x : DiagramEdge (VirtualTangleDiagram.ofLinkDiagram D)) :
    μ.edgeArcs x = List.ofFn fun i : Fin (μ.edgeMarks x - 1) =>
      μ.arcOfMark (.inl ⟨x, ⟨i + 1, by omega⟩⟩) := by
  refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
  · simp [Marking.edgeArcs, μ.edgePoints_ofLink]
  · simp [Marking.edgeArcs, μ.edgePoints_ofLink, arcOfMark, neighbour]

lemma circleArcs_eq (f : Fin (VirtualTangleDiagram.ofLinkDiagram D).numFreeCircles) :
    μ.circleArcs f = List.ofFn fun k => μ.arcOfMark (.inr ⟨f, k⟩) := by
  refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
  · simp [Marking.circleArcs, Marking.circlePoints]
  · simp [Marking.circleArcs, Marking.circlePoints, List.getElem_rotate, arcOfMark, neighbour]

lemma arcOfMark_injective : Function.Injective μ.arcOfMark := by
  rintro (m | m) (m' | m') h <;> simp only [arcOfMark, Prod.ext_iff, X_inj] at h
  · exact h.1
  · exact absurd h.2 (by simp [neighbour])
  · exact absurd h.2 (by simp [neighbour])
  · exact h.2

lemma mem_arcs {a : μ.Ring × μ.Ring} :
    a ∈ μ.arcs ↔ ∃ m, μ.HasArc m ∧ a = μ.arcOfMark m := by
  simp only [Marking.arcs, List.mem_append, List.mem_flatMap, Marking.mem_edgeList,
    List.mem_finRange, true_and, μ.edgeArcs_eq, μ.circleArcs_eq, List.mem_ofFn]
  constructor
  · rintro (⟨x, i, rfl⟩ | ⟨f, k, rfl⟩)
    · exact ⟨.inl ⟨x, ⟨i + 1, by omega⟩⟩, Nat.succ_ne_zero i, rfl⟩
    · exact ⟨.inr ⟨f, k⟩, trivial, rfl⟩
  · rintro ⟨⟨x, k⟩ | ⟨f, k⟩, hm, rfl⟩
    · have hk : (k : ℕ) ≠ 0 := hm
      refine .inl ⟨x, ⟨k - 1, by omega⟩, ?_⟩
      congr
      simp only
      omega
    · exact .inr ⟨f, k, rfl⟩

lemma nodup_arcs : μ.arcs.Nodup := by
  have hinj := μ.arcOfMark_injective
  refine List.nodup_append.2 ⟨List.nodup_flatMap.2 ⟨fun x _ => ?_, ?_⟩,
    List.nodup_flatMap.2 ⟨fun f _ => ?_, ?_⟩, ?_⟩
  · rw [μ.edgeArcs_eq]
    exact List.nodup_ofFn.2 fun i j h => Fin.ext (by
      simpa [Sum.inl.injEq, Fin.ext_iff] using hinj h)
  · refine (Marking.nodup_edgeList).imp fun {x y} hxy => ?_
    simp only [Function.onFun, List.disjoint_left, μ.edgeArcs_eq, List.mem_ofFn]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact hxy (congrArg Sigma.fst (Sum.inl.inj (hinj hj))).symm
  · rw [μ.circleArcs_eq]
    exact List.nodup_ofFn.2 fun i j h => by simpa using hinj h
  · refine (List.nodup_finRange _).imp fun {f g} hfg => ?_
    simp only [Function.onFun, List.disjoint_left, μ.circleArcs_eq, List.mem_ofFn]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact hfg (congrArg Sigma.fst (Sum.inr.inj (hinj hj))).symm
  · simp only [List.mem_flatMap, μ.edgeArcs_eq, μ.circleArcs_eq, List.mem_ofFn]
    rintro _ ⟨x, -, i, rfl⟩ _ ⟨f, -, k, rfl⟩ h
    exact absurd (hinj h) Sum.inl_ne_inr

variable (hμ : ∀ k, 0 < μ.circleMarks k)

/-- The arcs before those of a circle, and those of the circle and after. -/
lemma arcs_split (f : Fin (VirtualTangleDiagram.ofLinkDiagram D).numFreeCircles) :
    μ.arcs = ((Marking.edgeList _).flatMap μ.edgeArcs ++
        ((List.finRange _).take f).flatMap μ.circleArcs) ++
      (μ.circleArcs f ++ ((List.finRange _).drop (f + 1)).flatMap μ.circleArcs) := by
  rw [List.append_assoc, ← List.flatMap_cons, ← List.flatMap_append]
  show _ ++ _ = _
  congr 2
  conv_lhs => rw [← List.take_append_drop f (List.finRange _)]
  rw [List.drop_eq_getElem_cons (by simp), List.getElem_finRange]
  simp

/-- The row kept on a circle comes after the arcs of the edges and of the earlier circles. -/
lemma circleRow_val (f : Fin (VirtualTangleDiagram.ofLinkDiagram D).numFreeCircles) :
    (μ.circleRow hμ f : ℕ) = ((Marking.edgeList _).flatMap μ.edgeArcs ++
      ((List.finRange _).take f).flatMap μ.circleArcs).length := by
  classical
  show μ.arcs.findIdx _ = _
  conv_lhs => rw [μ.arcs_split f]
  set pre := (Marking.edgeList _).flatMap μ.edgeArcs ++
    ((List.finRange _).take f).flatMap μ.circleArcs
  have hpre : ∀ a ∈ pre, a ∉ μ.circleArcs f := by
    intro a ha ha'
    have h := μ.nodup_arcs
    rw [μ.arcs_split f] at h
    exact (List.nodup_append.1 h).2.2 a ha a (List.mem_append_left _ ha') rfl
  rw [List.findIdx_append, if_neg (by
    rw [List.findIdx_eq_length_of_false fun a ha => by simpa using hpre a ha]
    exact lt_irrefl _)]
  have hpos := hμ f
  have hc : μ.circleArcs f ≠ [] := by
    simp [μ.circleArcs_eq]
    omega
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hc
  rw [hal, List.cons_append, List.findIdx_cons]
  simp

lemma circleRow_get (f : Fin (VirtualTangleDiagram.ofLinkDiagram D).numFreeCircles) :
    μ.arcs.get (μ.circleRow hμ f) = μ.arcOfMark (.inr ⟨f, ⟨0, hμ f⟩⟩) := by
  have h := μ.circleRow_val hμ f
  rw [List.get_eq_getElem]
  simp only [h, μ.arcs_split f]
  rw [List.getElem_append_right le_rfl]
  simp only [Nat.sub_self]
  rw [List.getElem_append_left (by simp [μ.circleArcs_eq]; exact hμ f)]
  simp [μ.circleArcs_eq]

lemma circleRow_strictMono : StrictMono (μ.circleRow hμ) := by
  intro f g hfg
  rw [Fin.lt_def]
  erw [μ.circleRow_val hμ f, μ.circleRow_val hμ g]
  simp only [List.length_append, List.length_flatMap]
  refine Nat.add_lt_add_left ?_ _
  have hle : (f : ℕ) + 1 ≤ g := hfg
  calc _ < (((List.finRange (VirtualTangleDiagram.ofLinkDiagram D).numFreeCircles).take (f + 1)).map
        fun k => (μ.circleArcs k).length).sum := by
        rw [List.take_succ_eq_append_getElem (List.length_finRange.symm ▸ f.2)]
        simp [μ.circleArcs_eq]
        exact hμ f
    _ ≤ _ := List.Sublist.sum_le_sum
        ((List.take_sublist_take_left hle).map _) (fun _ _ => Nat.zero_le _)

lemma keptRow_castAdd (a : Fin (D.numCrossings * 2)) :
    (μ.keptRow hμ (Fin.castAdd _ a) : ℕ) = a :=
  congrArg Fin.val (Fin.append_left _ _ a)

lemma keptRow_natAdd (f : Fin D.numFreeCircles) :
    μ.keptRow hμ (Fin.natAdd _ f) = Fin.natAdd _ (μ.circleRow hμ f) :=
  Fin.append_right _ _ f

lemma keptRow_strictMono : StrictMono (μ.keptRow hμ) := by
  intro a b hab
  rw [Fin.lt_def] at hab ⊢
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b => rw [μ.keptRow_castAdd hμ, μ.keptRow_castAdd hμ]; exact hab
    | right g =>
      rw [μ.keptRow_castAdd hμ, μ.keptRow_natAdd hμ]
      exact lt_of_lt_of_le a.2 (Nat.le_add_right _ _)
  | right f =>
    induction b using Fin.addCases with
    | left b =>
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hab
      omega
    | right g =>
      have h := μ.circleRow_strictMono hμ (show f < g by
        simp only [Fin.lt_def, Fin.val_natAdd] at hab ⊢
        omega)
      rw [μ.keptRow_natAdd hμ, μ.keptRow_natAdd hμ]
      exact Nat.add_lt_add_left h _

/-- The first mark on each edge and circle. -/
def firstMark : Mark D → μ.InternalMark
  | .inl ⟨y, hy⟩ => .inl ⟨⟨.inl y, hy⟩, ⟨0, μ.edgeMarks_pos_of_link _⟩⟩
  | .inr f => .inr ⟨f, ⟨0, hμ f⟩⟩

lemma toMark_firstMark (m : Mark D) : μ.toMark (μ.firstMark hμ m) = m := by
  rcases m with ⟨y, hy⟩ | f <;> rfl

lemma mem_range_firstMark (m : μ.InternalMark) :
    m ∈ Set.range (μ.firstMark hμ) ↔
      Sum.elim (fun p => (p.2 : ℕ) = 0) (fun p => (p.2 : ℕ) = 0) m := by
  constructor
  · rintro ⟨⟨y, hy⟩ | f, rfl⟩ <;> rfl
  · rcases m with ⟨⟨y | i, hy⟩, k⟩ | ⟨f, k⟩ <;> intro h
    · exact ⟨.inl ⟨y, hy⟩, congrArg (fun j => Sum.inl (Sigma.mk _ j)) (Fin.ext h.symm)⟩
    · exact i.elim0
    · exact ⟨.inr f, congrArg (fun j => Sum.inr (Sigma.mk _ j)) (Fin.ext h.symm)⟩

/-- The number of steps from a mark to the first on its edge or circle, along neighbours. -/
def markRank : μ.InternalMark → ℕ :=
  Sum.elim (fun p => p.2) fun p => μ.circleMarks p.1 - p.2

/-- The arcs not kept, in an order in which each sets one new mark equal to an earlier or a first
one, form a regular column, whose ideal consists of what becomes zero when the marks on one edge
or circle are set equal. -/
lemma exists_excludedRows :
    ∃ (p : ℕ) (e : Fin p → Fin μ.numRows), Function.Injective e ∧
      (∀ r, r ∈ Set.range e ↔ r ∉ Set.range (μ.keptRow hμ)) ∧
      ∀ s, IsRegularColumn (μ.second s ∘ e) ∧
        ∀ f : μ.Ring, rename μ.toMark f = 0 ↔ f ∈ Ideal.span (Set.range (μ.second s ∘ e)) := by
  classical
  let E := {m : μ.InternalMark // m ∉ Set.range (μ.firstMark hμ)}
  let a := (Fintype.equivFin E).symm
  let rank : Fin (Fintype.card E) → ℕ := fun r => μ.markRank (a r).1
  let e' : Fin (Fintype.card E) → μ.InternalMark := fun r => (a (Tuple.sort rank r)).1
  have hmono : Monotone fun r => μ.markRank (e' r) := Tuple.monotone_sort rank
  have he' : Function.Injective e' :=
    Subtype.val_injective.comp (a.injective.comp (Tuple.sort rank).injective)
  have hout : ∀ i, i ∈ Set.range e' ↔ i ∉ Set.range (μ.firstMark hμ) := fun i =>
    ⟨fun ⟨r, hr⟩ => hr ▸ (a _).2, fun hi =>
      ⟨(Tuple.sort rank).symm (a.symm ⟨i, hi⟩), by simp [e']⟩⟩
  have harc : ∀ r, μ.HasArc (e' r) := by
    intro r
    have h := (hout _).1 ⟨r, rfl⟩
    rw [μ.mem_range_firstMark hμ] at h
    generalize e' r = m at h
    rcases m with m | m
    · exact h
    · trivial
  have hidx : ∀ r, ∃ j, μ.arcs.get j = μ.arcOfMark (e' r) := fun r =>
    List.mem_iff_get.1 (μ.mem_arcs.2 ⟨_, harc r, rfl⟩)
  choose j hj using hidx
  refine ⟨_, fun r => Fin.natAdd _ (j r), fun r r' h => he' (μ.arcOfMark_injective ?_),
    fun r => ?_, fun s => ?_⟩
  · rw [← hj, ← hj, Fin.natAdd_inj _ |>.1 h]
  · constructor
    · rintro ⟨r, rfl⟩ ⟨x, hx⟩
      induction x using Fin.addCases with
      | left x =>
        have h := congrArg Fin.val hx
        rw [μ.keptRow_castAdd hμ] at h
        exact absurd (h ▸ x.2) (Nat.not_lt.2 (Nat.le_add_right _ _))
      | right f =>
        rw [μ.keptRow_natAdd hμ] at hx
        have h := μ.circleRow_get hμ f
        have e : μ.circleRow hμ f = j r := Fin.natAdd_injective _ _ hx
        rw [e, hj] at h
        exact (hout _).1 ⟨r, rfl⟩ ⟨.inr f, (μ.arcOfMark_injective h).symm⟩
    · intro hr
      induction r using Fin.addCases with
      | left x => exact absurd ⟨Fin.castAdd _ x, Fin.append_left _ _ x⟩ hr
      | right i =>
        obtain ⟨m, hm, hi⟩ := μ.mem_arcs.1 (List.get_mem μ.arcs i)
        have hm' : m ∉ Set.range (μ.firstMark hμ) := by
          rintro ⟨⟨y, hy⟩ | f, rfl⟩
          · exact hm rfl
          · refine hr ⟨Fin.natAdd _ f, (Fin.append_right _ _ f).trans (congrArg _ ?_)⟩
            exact μ.nodup_arcs.injective_get (hi.trans (μ.circleRow_get hμ f).symm).symm
        obtain ⟨r, hr'⟩ := (hout m).2 hm'
        exact ⟨r, congrArg _ (μ.nodup_arcs.injective_get ((hj r).trans (hr' ▸ hi.symm)))⟩
  · refine regular_and_ker_of_identifications (π := μ.toMark) (μ.firstMark hμ)
      (μ.toMark_firstMark hμ) he' hout (q := fun r => μ.neighbour (e' r)) (fun r => ?_) fun r => ?_
    · simp only [Function.comp_apply, Marking.second, Fin.append_right, hj]
      rcases e' r with m | m
      · exact .inl rfl
      · exact .inr rfl
    · by_cases hq : μ.neighbour (e' r) ∈ Set.range (μ.firstMark hμ)
      · refine .inl ?_
        obtain ⟨k, hk⟩ := hq
        have hπ : μ.toMark (μ.neighbour (e' r)) = μ.toMark (e' r) := by
          rcases e' r with ⟨⟨y | i, hy⟩, k⟩ | ⟨f, k⟩
          · rfl
          · exact i.elim0
          · rfl
        rw [← hπ, ← hk, μ.toMark_firstMark hμ]
      · obtain ⟨l, hl⟩ := (hout _).2 hq
        refine .inr ⟨l, lt_of_not_ge fun hle => ?_, hl.symm, ?_⟩
        · have h : μ.markRank (e' r) ≤ μ.markRank (e' l) := hmono hle
          rw [hl] at h
          have h₀ := (hout _).1 ⟨r, rfl⟩
          rw [μ.mem_range_firstMark hμ] at h₀
          rw [μ.mem_range_firstMark hμ] at hq
          generalize e' r = m at h h₀ hq
          rcases m with ⟨x, k⟩ | ⟨f, k⟩ <;>
            simp only [markRank, neighbour, Sum.elim_inl, Sum.elim_inr] at h h₀ hq
          · omega
          · have hk := k.2
            rcases lt_or_eq_of_le (show (k : ℕ) + 1 ≤ μ.circleMarks f from hk) with hlt | heq
            · rw [Nat.mod_eq_of_lt hlt] at h
              omega
            · exact hq (by rw [heq, Nat.mod_self])
        · rw [hl]
          rcases e' r with ⟨⟨y | i, hy⟩, k⟩ | ⟨f, k⟩
          · rfl
          · exact i.elim0
          · rfl

end Canon.LinkHomology.KhovanovRozansky.LinkMarking

end
