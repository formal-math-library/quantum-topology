import Canon.Lemmas.WFoam.SKTG.Plane.Glue

/-!
# Disjoint unions of planar diagrams

The disjoint union of two planar diagrams with one end each is a planar diagram with two ends.

## Main results

* `WFoamB.SKTG.IsDiagram.union`.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram Function

variable {T S : Diagram Bool}

/-- **The disjoint union of two planar diagrams is planar.** -/
theorem IsDiagram.union (hT : IsDiagram T) (hS : IsDiagram S) : IsDiagram (union T S) := by
  have hp : IsPlain (SKTG.union T S) := hT.isPlain.glue hS.isPlain (Sum.inr (Sum.inl ()))
  refine hp.isDiagram ?_
  unfold SKTG.union at hp ⊢
  by_cases h : T.ends = 1 ∧ S.ends = 1
  · rw [if_pos h] at hp ⊢
    rw [planar_iff_exists_isLift hp.valid hp.caps hp.wen hp.ends]
    intro F E hF
    obtain ⟨hT', hS'⟩ := follows_juxt.1 hF.follows
    obtain ⟨FT, ET, hLT⟩ := (planar_iff_exists_isLift hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1).1
      hT.2.2.2.2 F E (hF.left rfl rfl hT')
    obtain ⟨FS, ES, hLS⟩ := (planar_iff_exists_isLift hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1).1
      hS.2.2.2.2 _ _ (hF.right rfl rfl (fun _ _ => rfl) hS')
    have h1 : E (End.tangle 0) = 0 := by
      simpa [h.1] using (hF.left rfl rfl hT').sum_ends hT.1 hT.2.1 hT.2.2.1
    have hsh : End.map (· + T.ends) (· + T.vertices.length) (· + T.caps) (End.tangle 0) =
        End.tangle 1 := congrArg End.tangle (by rw [h.1])
    have h2 : E (End.tangle 1) = 0 := by
      have := (hF.right rfl rfl (fun _ _ => rfl) hS').sum_ends hS.1 hS.2.1 hS.2.2.1
      rw [h.2] at this
      simpa [hsh] using this
    have h3 := hLT.tangle 0 (by omega)
    have h4 := hLS.tangle 0 (by omega)
    rw [h1, sub_eq_zero] at h3
    rw [hsh, h2, sub_eq_zero] at h4
    -- the constant that makes the heights at the two ends agree
    set k := (ET (End.tangle 0)).1 - (ES (End.tangle 0)).1 with hk
    have hST : ES (End.tangle 0) + (k, k) = ET (End.tangle 0) :=
      Prod.ext (by simp [hk]) (by simp [hk, ← h3, ← h4])
    have hne := ne_tangle_of_mem hT.1.1 0
    rw [h.1] at hne
    have hkT := joinEnd_eq_left (A := ET) (B := fun e => ES e + (k, k)) hT.1.1 rfl
    have hSe : ∀ e ∈ S.strandEnds, ES e + (k, k) = if e.map (· + T.ends) (· + T.vertices.length)
        (· + T.caps) = End.tangle 1 then ET (End.tangle 0) else joinEnd T.vertices.length ET
          (fun e => ES e + (k, k)) (e.map (· + T.ends) (· + T.vertices.length) (· + T.caps)) := by
      intro e he
      rcases mem_skeletonEnds_cases (hS.1.1.subset he) with ⟨i, hi, rfl⟩ |
        ⟨v, -, l, rfl⟩ | ⟨c, hc, rfl⟩
      · obtain rfl : i = 0 := by omega
        rw [if_pos hsh, hST]
      · rw [if_neg (by exact Sum.inr_ne_inl)]
        exact (joinEnd_leg (A := ET) (B := fun e => ES e + (k, k)) v l).symm
      · rw [hS.2.1] at hc
        omega
    refine ⟨_, fun e => if e = End.tangle 1 then ET (End.tangle 0) else
      joinEnd T.vertices.length ET (fun e => ES e + (k, k)) e, hLT.join (hLS.add_const k) rfl rfl
        (fun _ _ => rfl) (fun v hv l => (if_neg Sum.inr_ne_inl).trans (if_pos hv))
        (fun v l => (if_neg Sum.inr_ne_inl).trans (joinEnd_leg v l)) (follows_juxt.2
          ⟨(follows_congr (fun m hm => (joinMark_eq_left hT.1 rfl m hm).symm) (fun e he => ?_)
            fun e he => ?_).1 hLT.follows, (follows_congr
              (fun m hm => (joinMark_eq_right hS.2.2.1 m hm).symm) (fun e he => ?_)
              fun e he => ?_).1 (hLS.add_const k).follows⟩) (fun i hi => ?_) fun _ => ?_⟩
    · have he' := mem_strandEnds_of_mem_starts he
      rw [if_neg (hne e he'), hkT e he']
    · have he' := mem_strandEnds_of_mem_stops he
      rw [if_neg (hne e he'), hkT e he']
    · exact hSe e (mem_strandEnds_of_mem_starts he)
    · exact hSe e (mem_strandEnds_of_mem_stops he)
    · have hi : i < 2 := by
        change i < T.ends + S.ends at hi
        omega
      interval_cases i
      · rw [if_neg (by decide), h1]
        exact sub_eq_zero.2 h3
      · rw [if_pos rfl, h2]
        exact sub_eq_zero.2 h3
    · rw [if_pos rfl, if_neg (by decide)]
      exact Prod.ext h3 h3.symm
  · rw [if_neg h]
    exact hT.2.2.2.2

end WFoamB.SKTG
