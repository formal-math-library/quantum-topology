import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CurveDiscs

/-!
# Dotted discs factor through a crossingless tangle

A cobordism of dotted discs caps the circles of its source, which leaves the arcs, and is then a
cobordism of discs out of that crossingless tangle.
-/

set_option synthInstance.maxSize 1024

namespace Canon.BarNatan

open ComponentData Sum Cobordism

variable {n : ℕ}

/-- The smoothing without circles with given arcs. -/
abbrev Smoothing.bare (M : PlanarMatching 0 n) : Smoothing n where
  Circle := Fin 0
  matching := M

variable {S T : Smoothing n}

theorem mem_closureUnder_self_pair {i j : Fin n}
    (h : closureUnder S.arc S.arc j = closureUnder S.arc S.arc i) : j = i ∨ j = S.arc i := by
  have hj : j ∈ closureUnder S.arc S.arc i := by
    rw [← h, mem_closureUnder_iff S.arc.injective S.arc.injective]
  rw [mem_closureUnder_iff S.arc.injective S.arc.injective] at hj
  have key : ∀ a b, Relation.EqvGen (fun a b => S.arc a = b ∨ S.arc a = b) a b →
      b = a ∨ b = S.arc a := by
    intro a b hab
    induction hab with
    | rel a b h => exact .inr (h.elim Eq.symm Eq.symm)
    | refl => exact .inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | rfl
      exacts [.inl rfl, .inr (S.arc_arc a).symm]
    | trans a b c _ _ ih ih' =>
      rcases ih with rfl | rfl
      · exact ih'
      · rcases ih' with rfl | rfl
        exacts [.inr rfl, .inl (S.arc_arc a)]
  exact key i j hj

theorem closureUnder_congr_of_same_arc {i j : Fin n}
    (h : closureUnder S.arc S.arc j = closureUnder S.arc S.arc i) :
    closureUnder S.arc T.arc j = closureUnder S.arc T.arc i := by
  rcases mem_closureUnder_self_pair h with rfl | rfl
  · rfl
  · rw [← orbitSet_pair]
    exact (orbitSet_eq_iff).2 (.symm _ _ (.rel _ _ ⟨S.arc, by simp, rfl⟩))

theorem curveAtoms_inl (s : S.Circle) :
    curveAtoms (S := S) (T := T) (inl s) = {inl s} := by
  ext a
  rcases a with a | a | a <;> simp [curveAtoms, curveLabel]

theorem curveDisc_inl (s : S.Circle) (d : ℕ) :
    curveDisc (S := S) (T := T) (inl s) d = ⟨{inl s}, 1, d⟩ := by
  refine ComponentData.ext (curveAtoms_inl s) ?_ rfl
  have hw : walls (⟨curveAtoms (S := S) (T := T) (inl s), 0, 0⟩ : ComponentData
      (Atom S T)) = ∅ := by
    ext i
    simp [mem_walls, curveAtoms_inl]
  simp [curveDisc, hw]

theorem components_curveDiscs (d : BoundaryCurve S T → ℕ) :
    (curveDiscs d).components =
      (Finset.univ : Finset S.Circle).val.map (fun s => curveDisc (inl s) (d (inl s))) +
        ((Finset.univ : Finset T.Circle).val.map
            (fun t => curveDisc (inr (inl t)) (d (inr (inl t)))) +
          (Finset.univ : Finset {c : Finset (Fin n) //
              c ∈ Finset.univ.image (closureUnder S.arc T.arc)}).val.map
            (fun c => curveDisc (inr (inr c)) (d (inr (inr c))))) := by
  show (Finset.univ : Finset (BoundaryCurve S T)).val.map _ = _
  rw [show (Finset.univ : Finset (BoundaryCurve S T)) = (Finset.univ : Finset S.Circle).disjSum
      ((Finset.univ : Finset T.Circle).disjSum (Finset.univ : Finset {c : Finset (Fin n) //
        c ∈ Finset.univ.image (closureUnder S.arc T.arc)})) from
    Finset.ext fun x => by rcases x with x | x | x <;> simp]
  simp only [Finset.val_disjSum, Multiset.disjSum, Multiset.map_add, Multiset.map_map]
  rfl

/-- The disc on an arc of a smoothing against itself is a curtain without degree. -/
theorem degree_curveDisc_self
    (c : {c : Finset (Fin n) // c ∈ Finset.univ.image (closureUnder S.arc S.arc)})
    {T : Smoothing n} (c' : BoundaryCurve S T)
    (hc : ∀ i, curveLabel (inr (inr i) : Atom S T) = inl c' ↔ closureUnder S.arc S.arc i = c.1)
    (d : ℕ) : (curveDisc c' d).degree = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 c.2
  have hw : walls (⟨curveAtoms c', 0, 0⟩ : ComponentData (Atom S T)) = {i, S.arc i} := by
    ext j
    simp only [mem_walls, curveAtoms, Finset.mem_filter, Finset.mem_univ, true_and, hc,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h => mem_closureUnder_self_pair (h.trans hi.symm), ?_⟩
    rintro (rfl | rfl)
    · exact hi
    · rw [← hi, ← orbitSet_pair]
      exact (orbitSet_eq_iff).2 (.symm _ _ (.rel _ _ ⟨S.arc, by simp, rfl⟩))
  simp [curveDisc, hw, Finset.card_pair (S.arc_ne i).symm]

namespace Cobordism

/-- Dotted discs are the caps of the circles of the source followed by discs out of its arcs. -/
theorem curveDiscs_eq_comp (d : BoundaryCurve S T → ℕ) :
    (curveDiscs (S := S) (T := Smoothing.bare S.matching)
        (Sum.elim (fun s => d (inl s)) fun _ => 0)).comp
      (curveDiscs (S := Smoothing.bare S.matching) (T := T)
        (Sum.elim Fin.elim0 fun c => d (inr c))) = curveDiscs d := by
  refine Cobordism.ext ?_
  set M := Smoothing.bare S.matching
  rw [comp_components, compComponents]
  let outer : Atom S T → S.Circle ⊕ (M.Circle ⊕ (T.Circle ⊕ Fin n)) := outerIncl
  have houter : Function.Injective outer := Function.injective_id.sumMap Sum.inr_injective
  have hA : ∀ (s : S.Circle) (e : ℕ),
      (curveDisc (S := S) (T := M) (inl s) e).map (lowerIncl (U := T)) =
        (curveDisc (S := S) (T := T) (inl s) e).map outer := by
    intro s e
    rw [curveDisc_inl, curveDisc_inl]
    refine ComponentData.ext ?_ rfl rfl
    simp [outer, lowerIncl, outerIncl]
  have hB : ∀
      (c : T.Circle ⊕ {c : Finset (Fin n) // c ∈ Finset.univ.image (closureUnder S.arc T.arc)})
      (e : ℕ), (curveDisc (S := M) (T := T) (inr c) e).map (upperIncl (S := S)) =
        (curveDisc (S := S) (T := T) (inr c) e).map outer := by
    intro c e
    have hw : walls (⟨curveAtoms (S := M) (T := T) (inr c), 0, 0⟩ : ComponentData (Atom M T)) =
        walls (⟨curveAtoms (S := S) (T := T) (inr c), 0, 0⟩ : ComponentData (Atom S T)) := by
      ext i
      simp only [mem_walls, curveAtoms, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [curveLabel, Sum.map_inr, inl.injEq, inr.injEq]
      exact Sum.inr_injective.eq_iff
    refine ComponentData.ext ?_ ?_ rfl
    · ext a
      simp only [map_boundary, Finset.mem_image, curveDisc, curveAtoms, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨b | b | b, hb, rfl⟩
        · exact b.elim0
        · refine ⟨inr (inl b), ?_, rfl⟩
          simp only [curveLabel, Sum.map_inr, Sum.map_inl, inl.injEq, inr.injEq, id_eq] at hb ⊢
          exact Sum.inr_injective hb
        · refine ⟨inr (inr b), ?_, rfl⟩
          simp only [curveLabel, Sum.map_inr, inl.injEq, inr.injEq] at hb ⊢
          exact Sum.inr_injective hb
      · rintro ⟨b | b | b, hb, rfl⟩
        · simp [curveLabel] at hb
        · refine ⟨inr (inl b), ?_, rfl⟩
          simp only [curveLabel, Sum.map_inr, Sum.map_inl, inl.injEq, inr.injEq, id_eq] at hb ⊢
          exact congrArg inr hb
        · refine ⟨inr (inr b), ?_, rfl⟩
          simp only [curveLabel, Sum.map_inr, inl.injEq, inr.injEq] at hb ⊢
          exact congrArg inr hb
    · simp only [map_degree, curveDisc, hw]
  set C := (curveDiscs d).components.map (ComponentData.map outer) with hC
  let P := (Finset.univ : Finset {c : Finset (Fin n) //
    c ∈ Finset.univ.image (closureUnder S.arc M.arc)}).val.map fun c =>
      (curveDisc (S := S) (T := M) (inr (inr c)) 0).map (lowerIncl (U := T))
  have hsum :
      (curveDiscs (S := S) (T := M) (Sum.elim (fun s => d (inl s)) fun _ => 0)).components.map
        (ComponentData.map (lowerIncl (U := T))) +
      (curveDiscs (S := M) (T := T) (Sum.elim Fin.elim0 fun c => d (inr c))).components.map
        (ComponentData.map (upperIncl (S := S))) = P + C := by
    simp only [hC, components_curveDiscs, Multiset.map_add, Multiset.map_map]
    rw [show (Finset.univ : Finset M.Circle) = ∅ from Finset.univ_eq_empty]
    simp only [Finset.empty_val, Multiset.map_zero, zero_add]
    rw [add_comm (Multiset.map _ _) (Multiset.map _ _), add_assoc]
    refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_))
    · exact Multiset.map_congr rfl fun s _ => hA s _
    · exact Multiset.map_congr rfl fun c _ => hB (inl c) _
    · exact Multiset.map_congr rfl fun c _ => hB (inr c) _
  rw [hsum, amalgamate_add_of_forall_subset, hC, amalgamate_map houter,
    (curveDiscs d).isSeparated.amalgamate_eq, Multiset.map_map]
  · exact (Multiset.map_congr rfl fun p _ => ComponentData.comap_map outer houter).trans
      (Multiset.map_id' _)
  · intro q hq
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hq
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 c.2
    have hlabel : ∀ j, curveLabel (inr (inr j) : Atom S M) = inl (inr (inr c)) ↔
        closureUnder S.arc S.arc j = c.1 := fun j => by
      simp [curveLabel, Subtype.ext_iff]; rfl
    have hmem : (inr (inr i) : Atom S M) ∈ (curveDisc (S := S) (T := M) (inr (inr c)) 0).boundary :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (hlabel i).2 hi⟩
    refine ⟨degree_curveDisc_self c _ hlabel 0, rfl, ⟨_, Finset.mem_image_of_mem _ hmem⟩, ?_⟩
    let c₀ : BoundaryCurve S T := inr (inr ⟨closureUnder S.arc T.arc i,
      Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    have hpC : (curveDisc c₀ (d c₀)).map outer ∈ C :=
      Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ (Finset.mem_univ c₀))
    obtain ⟨Q, hQ, hsub⟩ := exists_subset_of_mem hpC
      ⟨outer (inr (inr i)), Finset.mem_image_of_mem _
          (by simp [curveDisc, curveAtoms, curveLabel, c₀])⟩
    refine ⟨Q, hQ, fun a ha => hsub ?_⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    rcases b with b | b | b
    · simp [curveDisc, curveAtoms, curveLabel] at hb
    · exact b.elim0
    · refine Finset.mem_image.2 ⟨inr (inr b), ?_, rfl⟩
      have hb' := (hlabel b).1 (Finset.mem_filter.1 hb).2
      simp only [curveDisc, curveAtoms, curveLabel, c₀, Finset.mem_filter,
          Finset.mem_univ, true_and,
        Sum.map_inr, inl.injEq, inr.injEq, Subtype.mk.injEq]
      exact closureUnder_congr_of_same_arc (hb'.trans hi.symm)

end Cobordism

end Canon.BarNatan
