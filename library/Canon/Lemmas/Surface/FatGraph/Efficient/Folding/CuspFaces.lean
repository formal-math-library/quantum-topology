/-
The permutation of the boundary cycles by gluing data.
-/
import Canon.Lemmas.Surface.FatGraph.ChainCount
import Canon.Lemmas.Surface.FatGraph.Efficient.Folding.LongMap

/-!
# The boundary cycles under gluing data

The images of cusps permute the boundary cycles.  In the image of a boundary cycle the folded
strands cancel and the others run once round the image cycle, so the map of chains permutes the
chains of the boundary cycles in the same way, and the zero of a cycle goes to the zero of its
image by strands along the boundary.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.FatGraph.FatMap.GluingData.exists_facePerm`: the permutation.
* `Surface.FatGraph.FatMap.GluingData.permutesFaces`: the chains of the boundary cycles.
* `Surface.FatGraph.FatMap.GluingData.exists_image_zero`: the zeros.
-/

noncomputable section

open Classical Finset
open Surface.Contour (IsAt)

namespace Surface

namespace FatGraph

variable {G : FatGraph}

/-- The next dart of a boundary cycle has the same cycle. -/
theorem face_next (d : G.Dart) : G.face (G.next d) = G.face d :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl G.nextPerm d))

theorem face_iterate_next (d : G.Dart) : ∀ k, G.face (G.next^[k] d) = G.face d
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply', face_next, face_iterate_next d k]

/-- A combination of boundary cycles is the sum of its darts. -/
theorem faceChain_eq_sum (a : G.Face → ℚ) :
    G.faceChain a = ∑ d, a (G.face d) • flow [d] := by
  ext e
  have h : ∀ d, e = G.τ d ↔ d = G.τ e := fun d => by constructor <;> (intro h; rw [h, G.τ_τ])
  simp [faceChain, flow_singleton, Pi.single_apply, Finset.sum_apply, mul_sub,
    Finset.sum_sub_distrib, h]

/-- The flow of a list is the sum over its places. -/
theorem flow_map_range (f : ℕ → G.Dart) :
    ∀ n, flow ((List.range n).map f) = ∑ i : Fin n, flow [f i]
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, flow_append, flow_map_range f n, Fin.sum_univ_castSucc]
    rfl

namespace FatMap.GluingData

variable {g : FatMap G G} (D : g.GluingData)

/-- Cusps on one boundary cycle have images on one boundary cycle. -/
theorem face_cuspMap_eq {c c' : G.Dart} (hc : c ∈ D.cusps) (hc' : c' ∈ D.cusps)
    (h : G.face c = G.face c') : G.face (D.cuspMap c) = G.face (D.cuspMap c') := by
  obtain ⟨k, hk⟩ := (show G.nextPerm.SameCycle c c' from Quotient.exact h).exists_nat_pow_eq
  rw [nextPerm_pow_apply] at hk
  clear h
  induction k using Nat.strong_induction_on generalizing c with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [show c = c' from hk]
    obtain ⟨hn, hnc, hno⟩ := D.segLen_spec c hc
    have hle : D.segLen c ≤ k := by
      by_contra hlt
      exact hno k hk0 (not_le.1 hlt) (by rwa [hk])
    refine Eq.trans ?_ (ih (k - D.segLen c) (Nat.sub_lt hk0 hn) hnc ?_)
    · rw [D.cuspMap_next c hc, face_iterate_next]
    · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hk]

/-- **The permutation of the boundary cycles.** -/
theorem exists_facePerm :
    ∃ π : Equiv.Perm G.Face, ∀ c ∈ D.cusps, π (G.face c) = G.face (D.cuspMap c) := by
  have h : ∀ O : G.Face, ∃ c ∈ D.cusps, G.face c = O := fun O => by
    obtain ⟨d, rfl⟩ := Quotient.exists_rep O
    obtain ⟨i, hi⟩ := D.exists_cusp d
    exact ⟨_, hi, face_iterate_next d _⟩
  choose cusp hcusp hface using h
  have hspec : ∀ c ∈ D.cusps,
      G.face (D.cuspMap (cusp (G.face c))) = G.face (D.cuspMap c) := fun c hc =>
    D.face_cuspMap_eq (hcusp _) hc (hface _)
  have hsurj : Function.Surjective fun O => G.face (D.cuspMap (cusp O)) := fun O => by
    obtain ⟨c, hc, he⟩ := D.bijOn_cuspMap.surjOn (hcusp O)
    exact ⟨G.face c, by rw [← hface O, ← he]; exact hspec c hc⟩
  exact ⟨Equiv.ofBijective _ ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩, hspec⟩

variable {π : Equiv.Perm G.Face}
  (hπ : ∀ c ∈ D.cusps, π (G.face c) = G.face (D.cuspMap c))

/-- A place in a piece of a boundary cycle after a cusp. -/
abbrev Place : Type :=
  Σ c : {c // c ∈ D.cusps}, Fin (D.segLen c.1)

/-- Every dart is at one place. -/
theorem bijective_place :
    Function.Bijective fun p : D.Place => G.next^[(p.2 : ℕ) + 1] p.1.1 := by
  refine ⟨fun p q h => ?_, fun d => ?_⟩
  · have key : ∀ p q : D.Place, (p.2 : ℕ) ≤ q.2 →
        G.next^[(p.2 : ℕ) + 1] p.1.1 = G.next^[(q.2 : ℕ) + 1] q.1.1 → p = q := by
      rintro ⟨⟨c, hc⟩, i⟩ ⟨⟨c', hc'⟩, j⟩ hij h
      simp only at hij h
      have hinj : Function.Injective (G.next^[(i : ℕ) + 1]) :=
        Function.Injective.iterate G.nextPerm.injective _
      have hc₀ := hinj (h.trans ((congrArg (fun n => G.next^[n] c')
        (show (j : ℕ) + 1 = (i + 1) + (j - i) by omega)).trans
          (Function.iterate_add_apply G.next ((i : ℕ) + 1) _ c')))
      rcases Nat.eq_zero_or_pos ((j : ℕ) - i) with e | e
      · rw [e, Function.iterate_zero_apply] at hc₀
        subst hc₀
        obtain rfl : i = j := Fin.ext (by omega)
        rfl
      · exact absurd (hc₀ ▸ hc)
          ((D.segLen_spec c' hc').2.2 _ e (lt_of_le_of_lt (Nat.sub_le _ _) j.2))
    rcases le_total (p.2 : ℕ) q.2 with hle | hle
    exacts [key p q hle h, (key q p hle h.symm).symm]
  · obtain ⟨c, hc, k, hk, hk', rfl⟩ := D.exists_cusp_before d
    exact ⟨⟨⟨c, hc⟩, ⟨k - 1, by simp only; omega⟩⟩, congrArg (fun n => G.next^[n] c)
        (Nat.sub_add_cancel hk)⟩

/-- A combination of boundary cycles, cut at the cusps. -/
theorem faceChain_eq_sum_cusps (a : G.Face → ℚ) : G.faceChain a =
    ∑ c : {c // c ∈ D.cusps}, a (G.face c.1) • flow (G.boundarySegment c.1 (D.segLen c.1)) := by
  rw [faceChain_eq_sum, ← D.bijective_place.sum_comp fun d => a (G.face d) • flow [d],
    Fintype.sum_sigma]
  refine sum_congr rfl fun c _ => ?_
  simp only [face_iterate_next, ← Finset.smul_sum, boundarySegment, flow_map_range]

/-- Folded strands cancel. -/
theorem flow_back {c : G.Dart} (hc : c ∈ D.cusps) :
    flow ((D.back c).map Strand.over) = -flow ((D.forth c).map Strand.over) := by
  have h : ∀ {L M : List g.Strands},
      List.Forall₂ (fun b f => ∃ u, b.IsRev u ∧ g.IsLtSucc u f) L M →
      L.map Strand.over = (M.map Strand.over).map G.τ := by
    intro L M hLM
    induction hLM with
    | nil => rfl
    | @cons b f _ _ hbf _ ih =>
      obtain ⟨u, hu, hsucc⟩ := hbf
      rw [List.map_cons, ih, List.map_cons, List.map_cons, ← g.lt_over _ _ hsucc.1,
        g.toWalkMap.over_of_isRev hu, G.τ_τ]
  rw [← flow_revWalk, revWalk, List.map_reverse, ← h (D.fold c hc), List.map_reverse,
    List.reverse_reverse]

include hπ in
/-- **The boundary cycles are permuted** by the map of chains. -/
theorem permutesFaces : g.PermutesFaces π := by
  intro a
  let next : {c // c ∈ D.cusps} → {c // c ∈ D.cusps} := fun c =>
    ⟨G.next^[D.segLen c.1] c.1, (D.segLen_spec c.1 c.2).2.1⟩
  let image : {c // c ∈ D.cusps} → {c // c ∈ D.cusps} := fun c =>
    ⟨D.cuspMap c.1, D.bijOn_cuspMap.mapsTo c.2⟩
  have hnext : Function.Bijective next := by
    have hs : Function.Surjective next := fun c => by
      obtain ⟨c', hc', he⟩ := exists_segment_before (D := D) c.2
      exact ⟨⟨c', hc'⟩, Subtype.ext he⟩
    exact ⟨Finite.injective_iff_surjective.2 hs, hs⟩
  have himage : Function.Bijective image :=
    ⟨fun c c' h => Subtype.ext (D.bijOn_cuspMap.injOn c.2 c'.2 (congrArg Subtype.val h)),
      fun c => let ⟨c', hc', he⟩ := D.bijOn_cuspMap.surjOn c.2; ⟨⟨c', hc'⟩, Subtype.ext he⟩⟩
  have hword : ∀ l : List G.Dart,
      (l.flatMap g.strandList).map Strand.over = g.toWalkMap.wordImage l := fun l => by
    simp [List.map_flatMap, map_over_strandList, WalkMap.wordImage]
  conv_lhs => rw [D.faceChain_eq_sum_cusps a, map_sum]
  rw [D.faceChain_eq_sum_cusps (FunOnFinite.linearMap ℚ ℚ π a)]
  set f : {c // c ∈ D.cusps} → G.Dart → ℚ := fun c =>
    a (G.face c.1) • flow ((D.forth c.1).map Strand.over)
  have hparts : ∀ c : {c // c ∈ D.cusps},
      g.chainMap (a (G.face c.1) • flow (G.boundarySegment c.1 (D.segLen c.1))) =
        f c + a (G.face c.1) • flow (G.boundarySegment (D.cuspMap c.1)
          (D.segLen (D.cuspMap c.1))) - f (next c) := by
    intro c
    rw [map_smul, g.toWalkMap.chainMap_flow, ← hword, D.segment_eq c.1 c.2, List.map_append,
      List.map_append, flow_append, flow_append, (D.rest_outer c.1 c.2).2,
      D.flow_back (next c).2, smul_add, smul_add, smul_neg, ← sub_eq_add_neg]
    simp [f, next, face_iterate_next]
  simp only [hparts, Finset.sum_sub_distrib, Finset.sum_add_distrib, hnext.sum_comp f,
    add_sub_cancel_left]
  rw [← himage.sum_comp fun c => (FunOnFinite.linearMap ℚ ℚ π a) (G.face c.1) •
    flow (G.boundarySegment c.1 (D.segLen c.1))]
  refine sum_congr rfl fun c _ => ?_
  simp [image, ← hπ c.1 c.2, FunOnFinite.linearMap_apply_apply, π.injective.eq_iff,
    Finset.filter_eq']

include hπ in
/-- **The zero of a boundary cycle goes to that of its image.** -/
theorem exists_image_zero {d : G.Dart} {t : ℝ} (ht : t ∈ Set.Icc 0 (D.w d))
    (h0 : D.along.height d t = 0) : ∃ d' t', D.rectangles.IsImage (d, t, 0) (d', t', 0) ∧
      D.along.height d' t' = 0 ∧ G.face d' = π (G.face d) := by
  obtain ⟨c, hc, hat⟩ := exists_cusp_of_along_eq_zero ht h0
  have hface : ∀ {e c : G.Dart}, cycleBase G.nextPerm e = cycleBase G.nextPerm (G.next c) →
      G.face e = G.face c := fun {e c} h => by
    rw [← face_next c]
    exact Quotient.sound <| (sameCycle_cycleBase e).symm.trans (h ▸ sameCycle_cycleBase _)
  have hπc := D.bijOn_cuspMap.mapsTo hc
  have hh := D.h_pos _ hπc
  obtain ⟨-, -, hrest⟩ := sum_parts hc
  have hh' := D.h_pos _ (D.bijOn_cuspMap.mapsTo (D.segLen_spec c hc).2.1)
  have hne : D.rest c ≠ [] := fun h => by
    rw [h] at hrest
    simp only [List.map_nil, List.sum_nil] at hrest
    linarith
  obtain ⟨A, s, B, hsplit, hA, hB⟩ := exists_split_of_mem_sum (fun u : g.Strands => D.w u.over)
    hne (S := D.h (D.cuspMap c)) hh.le (by rw [hrest]; linarith)
  -- a strand whose part of the segment has the image of the zero gives it
  have fin : ∀ A u B, D.rest c = A ++ u :: B → ∀ x ∈ Set.Icc 0 (D.w u.over),
      (A.map fun v => D.w v.over).sum + x = D.h (D.cuspMap c) →
      IsAt G.nextPerm D.w (cycleBase G.nextPerm (G.next c)) (D.cuspPos c + D.h c)
          (u.1, (g.before D.w u + x) / g.growth) ∧
        ((u.1, (g.before D.w u + x) / g.growth) = (d, t) →
          ∃ d' t', D.rectangles.IsImage (d, t, 0) (d', t', 0) ∧
            D.along.height d' t' = 0 ∧ G.face d' = π (G.face d)) := by
    intro A u B hu x hx hsum
    obtain ⟨hp, hq, himg⟩ := exists_image_rest_split hc hu hx
    rw [hsum, sub_add_cancel, mul_div_cancel_left₀ _ D.growth_pos.ne'] at hp
    rw [hsum] at hq
    refine ⟨hp, fun e => ⟨u.over, x, ?_, ?_, ?_⟩⟩
    · simp only [Prod.mk.injEq] at e
      rwa [e.1, e.2] at himg
    · rw [along_height_of_isAt (p := (u.over, x)) hπc (abs_of_pos hh).le hq, abs_of_pos hh,
        sub_self]
    · rw [hface hat.1, hπ c hc, hface hq.1]
  have hr := D.growth_pos
  obtain ⟨x, hx, hsum⟩ : ∃ x ∈ Set.Icc 0 (D.w s.over),
      (A.map fun v => D.w v.over).sum + x = D.h (D.cuspMap c) :=
    ⟨_, ⟨sub_nonneg.2 hA, by linarith⟩, add_sub_cancel _ _⟩
  obtain ⟨hp, hfin⟩ := fin A s B hsplit x hx hsum
  rcases Contour.eq_or_corner_of_isAt D.isLength_w.1 hat hp with e | ⟨e, e'⟩ | ⟨e, e'⟩
  · exact hfin e.symm
  · -- the zero ends its dart, and the strand starts the next one
    simp only [Prod.mk.injEq] at e
    change t = D.w d at e'
    have hb : g.before D.w s + x = 0 :=
      (div_eq_zero_iff.1 e.2).resolve_right hr.ne'
    have hx0 : x = 0 := by linarith [hx.1, (before_mem (D := D) s).1]
    obtain ⟨A', u, rfl⟩ : ∃ A' u, A = A' ++ [u] := by
      rcases List.eq_nil_or_concat A with rfl | ⟨A', u, h⟩
      · simp [hx0] at hsum
        linarith
      · exact ⟨A', u, h.trans List.concat_eq_append⟩
    obtain ⟨hp', hfin'⟩ := fin A' u (s :: B) (by simp [hsplit]) (D.w u.over)
      ⟨(D.isLength_w.1 _).le, le_rfl⟩ (by rw [← hsum, hx0]; simp)
    refine hfin' ?_
    have hpos : 0 < (g.before D.w u + D.w u.over) / g.growth :=
      div_pos (by linarith [(before_mem (D := D) u).1, D.isLength_w.1 u.over]) hr
    rcases Contour.eq_or_corner_of_isAt D.isLength_w.1 hat hp' with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact h.symm
    · exact absurd (congrArg Prod.snd h) hpos.ne'
    · exact absurd (congrArg Prod.snd h) (e' ▸ (D.isLength_w.1 d).ne')
  · -- the zero starts its dart, and the strand ends the one before
    simp only [Prod.mk.injEq] at e
    change (g.before D.w s + x) / g.growth = D.w s.1 at e'
    rw [div_eq_iff hr.ne', mul_comm (D.w s.1)] at e'
    have hx1 : x = D.w s.over := by linarith [hx.2, (before_mem (D := D) s).2]
    obtain ⟨u, B', rfl⟩ : ∃ u B', B = u :: B' := by
      rcases B with - | ⟨u, B'⟩
      · rw [hsplit] at hrest
        simp [← hx1] at hrest
        linarith
      · exact ⟨u, B', rfl⟩
    obtain ⟨hp', hfin'⟩ := fin (A ++ [s]) u B' (by simp [hsplit]) 0
      ⟨le_rfl, (D.isLength_w.1 _).le⟩ (by rw [← hsum, hx1]; simp)
    refine hfin' ?_
    have hlt : g.before D.w u / g.growth < D.w u.1 := by
      rw [div_lt_iff₀ hr]
      linarith [(before_mem (D := D) u).2, D.isLength_w.1 u.over]
    rcases Contour.eq_or_corner_of_isAt D.isLength_w.1 hat hp' with h | ⟨-, h⟩ | ⟨-, h⟩
    · exact h.symm
    · exact absurd (e.2.symm.trans h) (D.isLength_w.1 d).ne
    · exact absurd h (by rw [add_zero]; exact hlt.ne)

end FatMap.GluingData

end FatGraph

end Surface

end
