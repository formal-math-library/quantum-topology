import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Replace
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.StarPolygon

/-!
# Exchanging the diagonal between two faces

The quadrilateral of two different faces with a common edge, started at the corner opposite that
edge, is a polygon whose fan has the other diagonal.

## Main results

* `Canon.IdealTriangulation.exists_exchange`
-/

noncomputable section

open Set Function

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} {V : Finset S.carrier}

/-- Two different faces with a common edge give a triangulation with that edge replaced by one
between the two opposite corners. -/
theorem exists_exchange (T : IdealTriangulation (S.withMarked V)) {p q : Fin T.numFaces × Fin 3}
    (hne : p.1 ≠ q.1) (hside : T.side p.1 p.2 = T.side q.1 q.2) :
    ∃ T' : IdealTriangulation (S.withMarked V),
      ∃ e : {i // i ≠ T.side p.1 p.2} ⊕ Unit ≃ Fin T'.numEdges,
        (∀ i, (T'.edge (e (.inl i))).toFun = (T.edge i.1).toFun) ∧
          T'.edge (e (.inr ())) 0 = T.face p.1 (stdTriangleVertex (p.2 + 2)) ∧
            T'.edge (e (.inr ())) 1 = T.face q.1 (stdTriangleVertex (q.2 + 2)) := by
  classical
  set a := T.side p.1 p.2
  have hpq : p ≠ q := fun e => hne (congrArg Prod.fst e)
  let c : ℕ → Fin T.numFaces × Fin 3 := fun j => if j = 0 then p else (q.1, q.2 + 2)
  have h12 : ∀ n : Fin 3, n + 2 + 1 = n ∧ n + 2 + 2 = n + 1 := by decide
  have hnext : T.gluing.NextCorner (c 0) (c 1) := by
    refine ⟨?_, ?_⟩
    · show T.side q.1 (q.2 + 2 + 1) = T.side p.1 p.2
      rw [(h12 _).1]; exact hside.symm
    · show (q.1, q.2 + 2 + 1) ≠ p
      rw [(h12 _).1]; exact hpq.symm
  obtain ⟨G, hG⟩ := T.exists_fanMap (k := 2) two_pos (c := c)
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      exact hnext)
    (fun i hi j hj h => by
      interval_cases i <;> interval_cases j
      exacts [rfl, absurd h hne, absurd h hne.symm, rfl])
  -- the only sides on the exchanged edge
  have honly : ∀ x : Fin T.numFaces × Fin 3, T.side x.1 x.2 = a → x = p ∨ x = q := fun x hx => by
    refine or_iff_not_imp_left.2 fun h => ?_
    exact T.gluing.eq_of_side_eq (a := p) hx hside.symm h hpq.symm
  let r : Fin 4 → Fin T.numFaces × Fin 3 :=
    ![(p.1, p.2 + 1), (p.1, p.2 + 2), (q.1, q.2 + 1), (q.1, q.2 + 2)]
  have hr : ∀ j, T.side (r j).1 (r j).2 ≠ a := fun j h => by
    fin_cases j <;> rcases honly _ h with e | e <;> simp [r, Prod.ext_iff] at e <;>
      first
        | exact hne e.1
        | exact hne e.1.symm
  have hri : Injective r := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp [r, Prod.ext_iff, hne, hne.symm] at h ⊢
  have hcases : ∀ j < 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := fun j hj => by omega
  obtain ⟨H, hHc, hHi, hHim, hHmark, hHpiece⟩ := exists_polygon_shift (k := 2) two_pos
    (isRimLoop_polygonRim (N := ((2 : ℕ) : ℝ) + 2) (by norm_num)) hG.continuousOn
    (fun j => (T.edge (T.side (r (Fin.ofNat 4 j)).1 (r (Fin.ofNat 4 j)).2)).inner)
    (fun j hj => by
      rcases hcases j hj with rfl | rfl | rfl | rfl
      · simpa [r, c, Fin.ofNat] using hG.first
      · have := hG.middle 0 two_pos
        norm_num [r, c, Fin.ofNat] at this ⊢
        exact this
      · have := hG.middle 1 one_lt_two
        simp only [c, one_ne_zero, if_false, (h12 _).2] at this
        norm_num [r, Fin.ofNat] at this ⊢
        exact this
      · have := hG.last
        norm_num [r, c, Fin.ofNat] at this ⊢
        exact this)
    (s := 1) (by norm_num)
  let rim : Fin 4 → {i // i ∉ ({a} : Set (Fin T.numEdges))} ⊕ Empty := fun j =>
    .inl ⟨T.side (r (j + 1)).1 (r (j + 1)).2, hr _⟩
  have hmark : ∀ j ≤ 4, H (polygonRim (((2 : ℕ) : ℝ) + 2) (j : ℕ)) ∈ V := fun j hj => by
    rw [hHmark j hj]
    rcases hcases ((j + 1) % (2 + 2)) (Nat.mod_lt _ (by norm_num)) with h | h | h | h <;> rw [h]
    · rw [Nat.cast_zero, polygonRim_zero, hG.zero]
      exact T.face_vertex_mem_marked _ _
    · have := hG.mark 0 two_pos
      norm_num at this ⊢
      rw [this]
      exact T.face_vertex_mem_marked _ _
    · have := hG.mark 1 one_lt_two
      norm_num at this ⊢
      rw [this]
      exact T.face_vertex_mem_marked _ _
    · have := hG.mark_last
      norm_num at this ⊢
      rw [this]
      exact T.face_vertex_mem_marked _ _
  have hGimg : G '' stdTriangleInterior =
      (⋃ f ∈ ({p.1, q.1} : Set (Fin T.numFaces)), T.face f '' stdTriangleInterior) ∪
        (T.edge a).inner := by
    rw [hG.image_interior]
    congr 1
    · ext y
      simp only [mem_iUnion, exists_prop, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨j, hj, hy⟩
        interval_cases j
        exacts [⟨p.1, .inl rfl, hy⟩, ⟨q.1, .inr rfl, hy⟩]
      · rintro ⟨f, rfl | rfl, hy⟩
        exacts [⟨0, two_pos, hy⟩, ⟨1, one_lt_two, hy⟩]
    · ext y
      simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
      exact ⟨fun ⟨j, hj, hy⟩ => by obtain rfl : j = 0 := (by omega); exact hy,
        fun hy => ⟨0, one_lt_two, hy⟩⟩
  have haI : (T.edge a).IsInterior := (T.edge a).isInterior_or_isBoundary.resolve_right fun h => by
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.1 (T.ncard_boundary a h)
    exact hpq ((hx.subset (show p ∈ {y : Fin T.numFaces × Fin 3 | T.side y.1 y.2 = a} from rfl)).trans
      (hx.subset (show q ∈ {y : Fin T.numFaces × Fin 3 | T.side y.1 y.2 = a} from hside.symm)).symm)
  obtain ⟨T', e, he, -, hchord⟩ := T.exists_replace_region (subset_refl V) (κ := Empty) isEmptyElim
    (fun x => x.elim) {p.1, q.1} {a} (fun i _ => ⟨(T.edge i).zero_mem, (T.edge i).one_mem⟩)
    (fun f hf n h => hf ((honly (f, n) h).imp (congrArg Prod.fst) (congrArg Prod.fst)))
    two_pos rim hHc (hHi hG.injOn)
    (fun z hz => by
      have := hHim.subset (mem_image_of_mem H hz)
      rw [hGimg] at this
      rcases this with h | h
      · obtain ⟨f, -, w, hw, he⟩ := mem_iUnion₂.1 h
        exact he ▸ T.face_mem_interior f hw
      · exact haI h)
    (by simp)
    (by simp [hHim, hGimg])
    hmark
    (fun j => by
      have := hHpiece j j.2
      convert this using 3
      simp [rim, Fin.ofNat]
      rfl)
    (fun i => by
      have key : {x : Fin T.numFaces × Fin 3 | x.1 ∈ ({p.1, q.1} : Set _) ∧ T.side x.1 x.2 = i} =
          (fun j => r (j + 1)) '' {j | rim j = .inl i} := by
        refine subset_antisymm ?_ ?_
        · rintro ⟨f, n⟩ ⟨hf, hi⟩
          have hcov : ∀ m n : Fin 3, n = m ∨ n = m + 1 ∨ n = m + 2 := by decide
          have hna : T.side f n ≠ a := fun h => i.2 (hi ▸ h)
          have hin : ∀ j : Fin 4, r j = (f, n) →
              (f, n) ∈ (fun j => r (j + 1)) '' {j | rim j = .inl i} := fun j hj =>
            ⟨j - 1, congrArg Sum.inl (Subtype.ext (by simp only [sub_add_cancel, hj, hi])),
              by simp only [sub_add_cancel, hj]⟩
          rcases hf with rfl | rfl
          · rcases hcov p.2 n with rfl | rfl | rfl
            exacts [absurd rfl hna, hin 0 rfl, hin 1 rfl]
          · rcases hcov q.2 n with rfl | rfl | rfl
            exacts [absurd hside.symm hna, hin 2 rfl, hin 3 rfl]
        · rintro _ ⟨j, hj, rfl⟩
          refine ⟨?_, congrArg Subtype.val (Sum.inl.inj hj)⟩
          show (r (j + 1)).1 ∈ _
          generalize j + 1 = l
          fin_cases l <;> simp [r]
      rw [key, InjOn.ncard_image fun x _ y _ h => add_right_cancel (hri h)])
    (fun x => x.elim)
  let ψ : {i // i ≠ a} ⊕ Unit ≃ ({i // i ∉ ({a} : Set (Fin T.numEdges))} ⊕ Empty) ⊕ Fin (2 - 1) :=
    Equiv.sumCongr ((Equiv.sumEmpty _ _).symm) (Equiv.ofUnique Unit (Fin 1))
  refine ⟨T', ψ.trans e, fun i => he i, ?_, ?_⟩
  · refine (hchord ⟨0, Nat.one_pos⟩).1.trans ?_
    have h0 := hHmark 0 (by norm_num)
    rw [Nat.cast_zero] at h0
    rw [h0]
    have := hG.mark 0 two_pos
    norm_num at this ⊢
    exact this
  · refine (hchord ⟨0, Nat.one_pos⟩).2.trans ?_
    rw [hHmark _ (by norm_num)]
    have := hG.mark_last
    norm_num [c] at this ⊢
    exact this

end Canon.IdealTriangulation

end
