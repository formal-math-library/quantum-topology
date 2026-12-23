import Canon.Lemmas.SurfaceSubgroups.Pocset.Complex
import Canon.Topology.SpecialCubeComplex

/-!
# The dual complex of a pocset is nonpositively curved

An end of an edge is determined by its vertex, its wall and its side of that wall, and the ends
at a vertex whose walls cross pairwise are the ends of a cube at that vertex. So the links are
flag simplicial complexes.

## Main results

* `SurfaceSubgroups.Pocset.isNonpositivelyCurved`: the link condition for the dual complex.
-/

universe u

open Set CubeComplex

namespace SurfaceSubgroups.Pocset

variable {P : Type u} [PartialOrder P] [Compl P] [IsPocset P] {o : Base P} {n : ℕ}

/-- The point at a corner of a cube. -/
noncomputable def Cell.vertex (e : Cell o n) (c : Fin n → Bool) : Point o :=
  e.point (corner c)

/-- The side of a free wall named by a corner of a cube. -/
noncomputable def Cell.side (e : Cell o n) (c : Fin n → Bool) (i : Fin n) : P :=
  if c i then (e.label i : P) else (e.label i : P)ᶜ

/-- The value of a free wall at a corner. -/
theorem Cell.vertex_label (e : Cell o n) (c : Fin n → Bool) (i : Fin n) :
    (e.vertex c).toFun (e.label i) = if c i then 1 else 0 := by
  show e.coord _ _ = _
  rw [e.coord_label]
  cases h : c i <;> simp [corner, endPoint, h]

/-- The halfspaces of value `1` at a corner of a cube. -/
theorem Cell.setOf_vertex_eq_one (e : Cell o n) (c : Fin n → Bool) :
    {a | (e.vertex c).toFun a = 1} = e.carrier ∪ Set.range (e.side c) := by
  show {a | e.coord (corner c) a = 1} = _
  rw [e.setOf_coord_eq_one]
  congr 1
  ext a
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> refine ⟨i, ?_⟩ <;>
      cases h : c i <;> simp [corner, endPoint, h] at hi <;> simp [Cell.side, h]
  · rintro ⟨i, rfl⟩
    cases h : c i
    · exact Or.inr ⟨i, by simp [corner, endPoint, h], by simp [Cell.side, h]⟩
    · exact Or.inl ⟨i, by simp [corner, endPoint, h], by simp [Cell.side, h]⟩

/-- The halfspaces of a cube are those of value `1` at a corner that are on neither side of a
free wall. -/
theorem Cell.carrier_eq (e : Cell o n) (c : Fin n → Bool) :
    e.carrier = {a | (e.vertex c).toFun a = 1 ∧ ∀ i, a ≠ e.label i ∧ a ≠ (e.label i : P)ᶜ} := by
  ext a
  constructor
  · refine fun ha => ⟨e.coord_of_mem _ ha, fun i => ⟨?_, ?_⟩⟩ <;> rintro rfl
    · exact (e.label i).2.2.1 ha
    · exact (e.label i).2.2.2 ha
  · rintro ⟨ha, hne⟩
    have : a ∈ e.carrier ∪ Set.range (e.side c) := e.setOf_vertex_eq_one c ▸ ha
    rcases this with h | ⟨i, rfl⟩
    · exact h
    · cases h : c i
      · exact absurd (by simp [Cell.side, h]) (hne i).2
      · exact absurd (by simp [Cell.side, h]) (hne i).1

/-- Corners of two cubes with the same point and the same free walls are the same corner of the
same cube. -/
theorem Cell.eq_of_vertex_eq {e e' : Cell o n} {c c' : Fin n → Bool}
    (hv : e.vertex c = e'.vertex c')
    (hl : Set.range (fun i => (e.label i : P)) = Set.range fun i => (e'.label i : P)) :
    e = e' ∧ c = c' := by
  have hcar : e.carrier = e'.carrier := by
    rw [e.carrier_eq c, e'.carrier_eq c', hv]
    ext a
    refine and_congr_right fun _ => ⟨fun h i => ?_, fun h i => ?_⟩
    · obtain ⟨j, hj⟩ : (e'.label i : P) ∈ Set.range fun j => (e.label j : P) := hl ▸ ⟨i, rfl⟩
      simp only at hj
      exact hj ▸ h j
    · obtain ⟨j, hj⟩ : (e.label i : P) ∈ Set.range fun j => (e'.label j : P) := hl ▸ ⟨i, rfl⟩
      simp only at hj
      exact hj ▸ h j
  obtain rfl := Cell.ext hcar
  refine ⟨rfl, funext fun i => ?_⟩
  have := congrArg (fun q : Point o => q.toFun (e.label i : P)) hv
  simp only [Cell.vertex_label] at this
  revert this
  cases c i <;> cases c' i <;> simp

variable (hb : Bounded o)

/-- The wall of an end of an edge, named by its base side. -/
noncomputable def endWall (a : (complex o hb).End) : P :=
  (Cell.label a.1 (0 : Fin 1) : P)

/-- The wall of an end is the only free wall of its edge. -/
theorem range_label_end (a : (complex o hb).End) :
    Set.range (fun i => (Cell.label a.1 i : P)) = {endWall hb a} := by
  ext x
  simp [endWall, Fin.exists_fin_one, eq_comm]

/-- The vertex of an end of an edge. -/
theorem origin_eq (a : (complex o hb).End) :
    (End.origin (K := complex o hb) a) = Cell.vertex a.1 fun _ => a.2 :=
  rfl

/-- An end is at a corner of a cube in a direction exactly when it has that wall, that side and
that vertex. -/
theorem isEdgeAt_iff (e : Cell o n) (c : Fin n → Bool) (i : Fin n) (a : (complex o hb).End) :
    (complex o hb).IsEdgeAt e c i a ↔
      endWall hb a = e.label i ∧ a.2 = c i ∧ End.origin (K := complex o hb) a = e.vertex c := by
  obtain ⟨E, b⟩ := a
  let y : unitInterval → Cube 1 := fun t _ => if b then unitInterval.symm t else t
  let x : unitInterval → Cube n := fun t =>
    Function.update (corner c) i (if c i then unitInterval.symm t else t)
  have hiff : (complex o hb).IsEdgeAt e c i (E, b) ↔
      ∀ t, e.point (x t) = Cell.point E (y t) := Iff.rfl
  rw [hiff, origin_eq]
  constructor
  · intro h
    have h0 := h 0
    have hx0 : x 0 = corner c := funext fun j => by
      simp only [x, corner, Function.update_apply]
      split_ifs with hj hc <;> simp [endPoint, *]
    have hy0 : y 0 = corner fun _ => b := funext fun j => by
      cases b <;> simp [y, corner, endPoint]
    rw [hx0, hy0] at h0
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have hxi : ((x half) i : ℝ) = 1 / 2 := by
      cases hc : c i <;> norm_num [x, hc, half, Function.update_self]
    have hyi : ((y half) 0 : ℝ) = 1 / 2 := by
      cases b <;> norm_num [y, half]
    have hwall : endWall hb (E, b) = e.label i := by
      have h1 : Cell.coord E (y half) (e.label i : P) = 1 / 2 := by
        rw [← hxi, ← e.coord_label (x half) i]
        exact (congrArg (fun q : Point o => q.toFun (e.label i : P)) (h half)).symm
      rcases Cell.cases E (e.label i : P) with hm | hm | ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [Cell.coord_of_mem E _ hm] at h1; norm_num at h1
      · have := Cell.coord_of_mem E (y half) hm
        have h2 : 1 - Cell.coord E (y half) (e.label i : P) = 1 :=
          (Cell.coord_compl E (y half) _).symm.trans this
        linarith
      · rw [← hj, endWall, Subsingleton.elim j 0]
      · exact absurd (hj ▸ (Cell.label E j).2.1)
          ((o.isOrientation.mem_iff _).1 (e.label i).2.1)
    refine ⟨hwall, ?_, h0.symm⟩
    have h1 := congrArg (fun q : Point o => q.toFun (e.label i : P)) h0
    have h2 := e.vertex_label c i
    have h3 : (Cell.vertex E fun _ => b).toFun (e.label i : P) = if b then 1 else 0 := by
      rw [← hwall]; exact Cell.vertex_label E (fun _ => b) 0
    change (e.vertex c).toFun _ = (Cell.vertex E fun _ => b).toFun _ at h1
    rw [h2, h3] at h1
    cases b <;> cases hc : c i <;> simp [hc] at h1 ⊢
  · rintro ⟨hwall, hside, hv⟩ t
    change Cell.vertex E (fun _ => b) = e.vertex c at hv
    refine (Cell.eq_point E (y t) (e.point (x t)) (fun a ha => ?_) fun j => ?_).trans rfl
    · show e.coord (x t) a = 1
      have hv1 : e.coord (corner c) a = 1 := by
        show (e.vertex c).toFun a = 1
        rw [← hv]; exact Cell.coord_of_mem E _ ha
      have hne1 : a ≠ e.label i := fun h => (Cell.label E 0).2.2.1 (by
        rw [show (Cell.label E 0 : P) = e.label i from hwall]; exact h ▸ ha)
      have hne2 : a ≠ (e.label i : P)ᶜ := fun h => (Cell.label E 0).2.2.2 (by
        rw [show (Cell.label E 0 : P) = e.label i from hwall]; exact h ▸ ha)
      rcases e.cases a with hm | hm | ⟨j, rfl⟩ | ⟨j, hj⟩
      · exact e.coord_of_mem _ hm
      · have := e.coord_of_mem (corner c) hm
        rw [e.coord_compl, hv1] at this; norm_num at this
      · rw [e.coord_label] at hv1 ⊢
        have hji : j ≠ i := fun h => hne1 (by rw [h])
        simpa [x, Function.update_of_ne hji] using hv1
      · have hji : j ≠ i := fun h => hne2 (by rw [← h, hj, compl_compl'])
        have e1 := e.coord_label (corner c) j
        have e2 := e.coord_label (x t) j
        rw [hj, e.coord_compl] at e1 e2
        rw [hv1] at e1
        simp only [x, Function.update_of_ne hji] at e2
        linarith
    · show e.coord (x t) _ = _
      rw [Subsingleton.elim j 0, show (Cell.label E 0 : P) = e.label i from hwall, e.coord_label]
      simp [x, y, Function.update_self, show b = c i from hside]

/-- An end is determined by its wall, its side and its vertex. -/
theorem end_ext {a a' : (complex o hb).End} (h₁ : endWall hb a = endWall hb a')
    (h₂ : End.origin (K := complex o hb) a = End.origin (K := complex o hb) a') : a = a' := by
  obtain ⟨E, b⟩ := a
  obtain ⟨E', b'⟩ := a'
  rw [origin_eq, origin_eq] at h₂
  obtain ⟨hE, hc⟩ := Cell.eq_of_vertex_eq h₂ (by rw [range_label_end hb (E, b),
    range_label_end hb (E', b'), h₁])
  exact Prod.ext hE (congrFun hc 0)

/-- Every corner of a cube has an end in each direction. -/
theorem exists_isEdgeAt (e : Cell o n) (c : Fin n → Bool) (i : Fin n) :
    ∃ a : (complex o hb).End, (complex o hb).IsEdgeAt e c i a := by
  have hfin : (e.side c '' {j | j ≠ i}).Finite := Set.toFinite _
  have hside : ∀ j, e.side c j ∉ e.carrier ∧ (e.side c j)ᶜ ∉ e.carrier := fun j => by
    cases h : c j <;> simp [Cell.side, h, compl_compl', (e.label j).2.2.1, (e.label j).2.2.2]
  have hlabel : ∀ {j k}, (e.label j : P) = (e.label k : P)ᶜ → False := fun {j k} h =>
    (o.isOrientation.mem_iff _).1 (e.label k).2.1 (h ▸ (e.label j).2.1)
  have hcube := e.isCube.isCube_resolve hfin (by rintro _ ⟨j, -, rfl⟩; exact hside j) (by
    rintro _ ⟨j, -, rfl⟩ ⟨k, -, h⟩
    by_cases hjk : j = k
    · subst hjk
      exact compl_ne _ h.symm
    · cases hj : c j <;> cases hk : c k <;>
        simp only [Cell.side, hj, hk, Bool.false_eq_true, if_false, if_true, compl_compl'] at h
      · exact hlabel h.symm
      · exact hjk (e.label.injective (Subtype.ext h)).symm
      · exact hjk (e.label.injective (Subtype.ext (compl_injective' h))).symm
      · exact hlabel h)
  have hfree : free o (e.carrier ∪ e.side c '' {j | j ≠ i}) = {(e.label i : P)} := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ free o e.carrier :=
        ⟨hx.1, fun h => hx.2.1 (Or.inl h), fun h => hx.2.2 (Or.inl h)⟩
      by_contra hne
      have hj : e.label.symm ⟨x, hx'⟩ ≠ i := fun h => hne (by simp [← h])
      cases hc : c (e.label.symm ⟨x, hx'⟩)
      · exact hx.2.2 (Or.inr ⟨_, hj, by simp [Cell.side, hc]⟩)
      · exact hx.2.1 (Or.inr ⟨_, hj, by simp [Cell.side, hc]⟩)
    · rintro rfl
      refine ⟨(e.label i).2.1, ?_, ?_⟩ <;> rintro (h | ⟨j, hj, h⟩)
      · exact (e.label i).2.2.1 h
      · cases hc : c j <;> simp only [Cell.side, hc, Bool.false_eq_true, if_false, if_true] at h
        · exact hlabel h.symm
        · exact hj (e.label.injective (Subtype.ext h))
      · exact (e.label i).2.2.2 h
      · cases hc : c j <;> simp only [Cell.side, hc, Bool.false_eq_true, if_false, if_true] at h
        · exact hj (e.label.injective (Subtype.ext (compl_injective' h)))
        · exact hlabel h
  let E : Cell o 1 := ⟨_, hcube, by rw [hfree, Set.ncard_singleton]⟩
  have hwall : (E.label 0 : P) = e.label i := by
    have := (E.label 0).2
    simpa [E, hfree] using (hfree ▸ this : (E.label 0 : P) ∈ ({(e.label i : P)} : Set P))
  refine ⟨(E, c i), (isEdgeAt_iff hb e c i _).2 ⟨hwall, rfl, ?_⟩⟩
  rw [origin_eq]
  refine Cell.eq_point e (corner c) _ (fun a ha => E.coord_of_mem _ (Or.inl ha)) fun j => ?_
  rw [← e.coord_label (corner c) j]
  show (E.vertex fun _ => c i).toFun _ = (e.vertex c).toFun _
  rw [e.vertex_label]
  by_cases hji : j = i
  · rw [hji, ← hwall, E.vertex_label]
  · have := E.coord_of_mem (corner fun _ => c i)
      (Or.inr ⟨j, hji, rfl⟩ : e.side c j ∈ E.carrier)
    cases hc : c j
    · simp only [Cell.side, hc, Bool.false_eq_true, if_false, E.coord_compl] at this
      simpa [Cell.vertex, Cell.point] using (by linarith :
        E.coord (corner fun _ => c i) (e.label j : P) = 0)
    · simpa [Cell.side, hc, Cell.vertex, Cell.point] using this

/-- Two adjacent ends start at one vertex and their walls are different and cross. -/
theorem crosses_of_adjacent {a a' : (complex o hb).End} (h : (complex o hb).Adjacent a a') :
    endWall hb a ≠ endWall hb a' ∧ Crosses (endWall hb a) (endWall hb a') ∧
      End.origin (K := complex o hb) a = End.origin (K := complex o hb) a' := by
  obtain ⟨hne, e, c, hs⟩ := h
  obtain ⟨i, hi⟩ : a ∈ (complex o hb).endsAt e c := hs ▸ Set.mem_insert a _
  obtain ⟨j, hj⟩ : a' ∈ (complex o hb).endsAt e c :=
    hs ▸ Set.mem_insert_of_mem a (Set.mem_singleton a')
  obtain ⟨hi₁, -, hi₃⟩ := (isEdgeAt_iff hb e c i a).1 hi
  obtain ⟨hj₁, -, hj₃⟩ := (isEdgeAt_iff hb e c j a').1 hj
  have hw : endWall hb a ≠ endWall hb a' := fun h =>
    hne (end_ext hb h (hi₃.trans hj₃.symm))
  refine ⟨hw, ?_, hi₃.trans hj₃.symm⟩
  rw [hi₁, hj₁] at hw ⊢
  exact (Cell.isCube e).crosses (Cell.label e i).2 (Cell.label e j).2 hw

/-- The dual complex of a pocset is nonpositively curved. -/
theorem isNonpositivelyCurved : (complex o hb).IsNonpositivelyCurved := by
  classical
  refine ⟨fun n e c i j a hi hj => ?_, fun n e e' c c' h => ?_, fun s hne hs => ?_⟩
  · exact (Cell.label e).injective (Subtype.ext
      (((isEdgeAt_iff hb e c i a).1 hi).1.symm.trans ((isEdgeAt_iff hb e c j a).1 hj).1))
  · have hsub : ∀ {e e' : Cell o (n + 1)} {c c' : Fin (n + 1) → Bool},
        (complex o hb).endsAt e c = (complex o hb).endsAt e' c' →
        e.vertex c = e'.vertex c' ∧
          Set.range (fun i => (e.label i : P)) ⊆ Set.range fun i => (e'.label i : P) := by
      intro e e' c c' h
      have key : ∀ i, ∃ j, (e'.label j : P) = e.label i ∧ e.vertex c = e'.vertex c' := fun i => by
        obtain ⟨a, ha⟩ := exists_isEdgeAt hb e c i
        obtain ⟨j, hj⟩ : a ∈ (complex o hb).endsAt e' c' := h ▸ ⟨i, ha⟩
        obtain ⟨h₁, -, h₃⟩ := (isEdgeAt_iff hb e c i a).1 ha
        obtain ⟨h₁', -, h₃'⟩ := (isEdgeAt_iff hb e' c' j a).1 hj
        exact ⟨j, h₁'.symm.trans h₁, h₃.symm.trans h₃'⟩
      obtain ⟨-, -, hv⟩ := key 0
      refine ⟨hv, ?_⟩
      rintro _ ⟨i, rfl⟩
      obtain ⟨j, hj, -⟩ := key i
      exact ⟨j, hj⟩
    exact Cell.eq_of_vertex_eq (hsub h).1 (Set.Subset.antisymm (hsub h).2 (hsub h.symm).2)
  · obtain ⟨a₀, ha₀⟩ := hne
    let p := End.origin (K := complex o hb) a₀
    have horigin : ∀ a ∈ s, End.origin (K := complex o hb) a = p := fun a ha => by
      rcases eq_or_ne a a₀ with rfl | h
      · rfl
      · exact (crosses_of_adjacent hb (hs ha ha₀ h)).2.2
    let V : Set P := {x | p.toFun x = 1}
    have hval : ∀ a ∈ s, p.toFun (endWall hb a) = if a.2 then 1 else 0 := fun a ha => by
      rw [← horigin a ha, origin_eq]
      exact Cell.vertex_label a.1 (fun _ => a.2) 0
    have hV : ∀ x, x ∈ V ∨ xᶜ ∈ V := fun x => by
      show p.toFun x = 1 ∨ p.toFun xᶜ = 1
      rcases Cell.cases a₀.1 x with h | h | ⟨j, rfl⟩ | ⟨j, hj⟩
      · exact Or.inl (Cell.coord_of_mem a₀.1 (corner fun _ => a₀.2) h :
          (Cell.vertex a₀.1 fun _ => a₀.2).toFun x = 1)
      · exact Or.inr (Cell.coord_of_mem a₀.1 (corner fun _ => a₀.2) h :
          (Cell.vertex a₀.1 fun _ => a₀.2).toFun xᶜ = 1)
      all_goals have hp := hval a₀ ha₀
      · rw [Subsingleton.elim j 0]
        cases hb' : a₀.2 <;> simp [hb'] at hp
        · exact Or.inr (by rw [p.compl_eq]; simpa [endWall] using hp)
        · exact Or.inl hp
      · rw [endWall, ← Subsingleton.elim j 0, hj] at hp
        cases hb' : a₀.2 <;> simp [hb'] at hp
        · exact Or.inl (by rw [p.compl_eq] at hp; linarith)
        · exact Or.inr hp
    let σ : Set P := {x | x ∈ V ∧ ∀ a ∈ s, x ≠ endWall hb a ∧ x ≠ (endWall hb a)ᶜ}
    have hfree : free o σ = endWall hb '' (s : Set (complex o hb).End) := by
      ext x
      constructor
      · intro hx
        rcases hV x with h | h
        · by_contra hn
          refine hx.2.1 ⟨h, fun a ha => ⟨fun e => hn ⟨a, ha, e.symm⟩, ?_⟩⟩
          rintro rfl
          exact (o.isOrientation.mem_iff _).1 (Cell.label a.1 0).2.1 hx.1
        · by_contra hn
          refine hx.2.2 ⟨h, fun a ha => ⟨?_, fun e => hn ⟨a, ha, compl_injective' e.symm⟩⟩⟩
          intro e
          exact (o.isOrientation.mem_iff _).1 hx.1 (e ▸ (Cell.label a.1 0).2.1)
      · rintro ⟨a, ha, rfl⟩
        exact ⟨(Cell.label a.1 0).2.1, fun h => (h.2 a ha).1 rfl, fun h => (h.2 a ha).2 rfl⟩
    have hσ : IsCube o σ := by
      refine ⟨fun x hx hx' => p.isCube.compl_notMem hx.1 hx'.1, fun x y hx hxy => ?_,
        hfree ▸ s.finite_toSet.image _, p.isCube.finite_diff.subset fun x hx => ⟨hx.1.1, hx.2⟩,
        ?_⟩
      · refine ⟨p.isCube.up hx.1 hxy, fun a ha => ?_⟩
        have hxa : x ∈ (a.1 : Cell o 1).carrier := by
          rw [Cell.carrier_eq a.1 fun _ => a.2]
          refine ⟨?_, fun j => by rw [Subsingleton.elim j 0]; exact hx.2 a ha⟩
          rw [← origin_eq hb a, horigin a ha]
          exact hx.1
        have hya := (Cell.isCube a.1).up hxa hxy
        exact ⟨fun e => (Cell.label a.1 0).2.2.1 (e ▸ hya : endWall hb a ∈ _),
          fun e => (Cell.label a.1 0).2.2.2 (e ▸ hya : (endWall hb a)ᶜ ∈ _)⟩
      · rw [hfree]
        rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ hne'
        exact (crosses_of_adjacent hb (hs ha ha' fun e => hne' (e ▸ rfl))).2.1
    let e : Cell o (free o σ).ncard := ⟨σ, hσ, rfl⟩
    let c : Fin (free o σ).ncard → Bool := fun i => decide (p.toFun (e.label i) = 1)
    have hv : e.vertex c = p := by
      refine (e.eq_point _ p (fun x hx => hx.1) fun i => ?_).symm
      rcases hV (e.label i) with (h : p.toFun _ = 1) | (h : p.toFun _ = 1)
      · simp [c, corner, endPoint, h]
      · rw [p.compl_eq] at h
        have h' : p.toFun (e.label i : P) = 0 := by linarith
        simp [c, corner, endPoint, h']
    refine ⟨_, e, c, ?_⟩
    ext a
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨h₁, -, h₃⟩ := (isEdgeAt_iff hb e c i a).1 hi
      obtain ⟨a', ha', h'⟩ : (e.label i : P) ∈ endWall hb '' (s : Set (complex o hb).End) :=
        hfree ▸ (e.label i).2
      rw [end_ext hb (h₁.trans h'.symm) (h₃.trans (hv.trans (horigin a' ha').symm))]
      exact ha'
    · intro ha
      have hm : endWall hb a ∈ free o σ := hfree ▸ ⟨a, ha, rfl⟩
      refine ⟨e.label.symm ⟨_, hm⟩, (isEdgeAt_iff hb e c _ a).2
        ⟨by simp, ?_, (horigin a ha).trans hv.symm⟩⟩
      simp only [c, Equiv.apply_symm_apply, hval a ha]
      cases a.2 <;> simp

end SurfaceSubgroups.Pocset
