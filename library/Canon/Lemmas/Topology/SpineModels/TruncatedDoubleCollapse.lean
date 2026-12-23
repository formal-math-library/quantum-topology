/-
The boundary of the truncated double of a tetrahedron and its collapse.
-/
import Canon.Lemmas.Topology.SpineModels.ToggleCollapse
import Canon.Lemmas.Topology.SpineModels.TruncatedDouble

/-!
# The truncated double collapses onto its dual

The boundary of the truncated double is the subcomplex on the points near the corners.  A simplex
with such points is paired with the one that has the barycentre of the largest of their cells in
addition, so the truncated double collapses onto the subcomplex on the barycentres.

## Main results

* `SpineModels.TruncatedDouble.boundary_whole`
* `SpineModels.TruncatedDouble.polyhedronCollapses_whole`
-/

noncomputable section

open Set Geometry

namespace SpineModels.TruncatedDouble

/-- The free part of the truncated double is the subcomplex on the points near the corners. -/
theorem freePart_whole : freePart whole 3 = cut := by
  classical
  refine PreAbstractSimplicialComplex.ext (Set.ext fun a => ⟨?_, ?_⟩)
  · rintro ⟨ha, u, hu, hau, hcard, w, -, huniq⟩
    refine ⟨ha.1, ha.2.1, fun v hv => ?_⟩
    by_contra hsome
    obtain ⟨S, rfl⟩ : ∃ S, v = (S, none) := ⟨v.1, Prod.ext rfl (by simpa using hsome)⟩
    obtain ⟨y, z, hyz, he⟩ := Finset.card_eq_two.1
      (show (u.erase (S, none)).card = 2 by rw [Finset.card_erase_of_mem (hau hv), hcard])
    obtain ⟨hyS, hyu⟩ := Finset.mem_erase.1 (show y ∈ u.erase (S, none) by simp [he])
    obtain ⟨hzS, hzu⟩ := Finset.mem_erase.1 (show z ∈ u.erase (S, none) by simp [he])
    have hu' : u = {(S, none), y, z} := by rw [← Finset.insert_erase (hau hv), he]
    have hc := hu.2.1
    obtain ⟨p, p1, p2, p3, p4, q1, q2, q3, q, hqp, r1, r2, r3, r4, s1, s2, s3⟩ :=
      exists_two_extensions S y (hc _ (hau hv) _ hyu) hyS z (hc _ (hau hv) _ hzu)
        (hc _ hyu _ hzu) hzS hyz.symm (hc _ hyu _ hyu) (hc _ hzu _ hzu)
    have hext : ∀ e, compatible (S, none) e → compatible y e → compatible z e →
        compatible e e → e ≠ (S, none) → e ≠ y → e ≠ z → insert e u = w := by
      intro e e1 e2 e3 e4 n1 n2 n3
      have hmem : ∀ m ∈ u, compatible m e = true := by
        intro m hm
        rw [hu'] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> assumption
      refine huniq _ ⟨⟨Finset.insert_nonempty _ _, ?_, fun _ _ => trivial⟩,
        Finset.subset_insert _ _, ?_⟩
      · intro m hm n hn
        rcases Finset.mem_insert.1 hm with hme | hm' <;>
          rcases Finset.mem_insert.1 hn with hne | hn'
        · rw [hme, hne]; exact e4
        · rw [hme, compatible_comm]; exact hmem n hn'
        · rw [hne]; exact hmem m hm'
        · exact hc m hm' n hn'
      · rw [Finset.card_insert_of_notMem, hcard]
        rw [hu']
        simp [n1, n2, n3]
    have hp := hext p p1 p2 p3 p4 q1 q2 q3
    have hmem : q ∈ insert p u := by
      rw [hp, ← hext q r1 r2 r3 r4 s1 s2 s3]
      exact Finset.mem_insert_self q u
    rw [hu'] at hmem
    simp [hqp, s1, s2, s3] at hmem
  · rintro ⟨hne, hc, hsome⟩
    obtain ⟨⟨S₀, o⟩, hv₀⟩ := hne
    obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.1 (hsome _ hv₀)
    have hform : ∀ v ∈ a, v.2 = some i := fun v hv => by
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hsome v hv)
      have := hc _ hv _ hv₀
      rw [show v = (v.1, some j) from Prod.ext rfl hj, compatible_some_iff] at this
      rw [hj, this.1]
    have hch : ∀ v ∈ a, ∀ w ∈ a, corners v.1 i ∧ (below v.1 w.1 ∨ below w.1 v.1) := by
      intro v hv w hw
      have := hc v hv w hw
      rw [show v = (v.1, some i) from Prod.ext rfl (hform v hv),
        show w = (w.1, some i) from Prod.ext rfl (hform w hw), compatible_some_iff] at this
      exact ⟨this.2.1, this.2.2.2⟩
    obtain ⟨v, hv, hmin⟩ := a.exists_min_image (fun v => rank v.1) ⟨_, hv₀⟩
    obtain ⟨m, hm, hmax⟩ := a.exists_max_image (fun v => rank v.1) ⟨_, hv₀⟩
    have hvm : below v.1 m.1 := by
      rcases (hch v hv m hm).2 with h | h
      · exact h
      · have heq := rank_injective_of_below m.1 v.1 (.inl h)
          (le_antisymm (below_spec _ _ h).2.1 (hmin m hm))
        rw [heq] at h ⊢
        exact h
    have hfill : ∀ x y : Fin 12, below x y → rank x = rank y → x = y := fun x y h =>
      rank_injective_of_below x y (.inl h)
    by_cases hmid : ∃ t ∈ a, rank v.1 < rank t.1 ∧ rank t.1 < rank m.1
    · obtain ⟨t, ht, hvt, htm⟩ := hmid
      have h1 : below v.1 t.1 := by
        rcases (hch v hv t ht).2 with h | h
        · exact h
        · exact absurd (below_spec _ _ h).2.1 hvt.not_ge
      have h2 : below t.1 m.1 := by
        rcases (hch t ht m hm).2 with h | h
        · exact h
        · exact absurd (below_spec _ _ h).2.1 htm.not_ge
      have ne1 : v.1 ≠ t.1 := fun h => hvt.ne (congrArg rank h)
      have ne2 : t.1 ≠ m.1 := fun h => htm.ne (congrArg rank h)
      exact free i v.1 t.1 m.1 (hch v hv v hv).1 h1 h2 ne1 ne2 ⟨⟨_, hv₀⟩, hc, hsome⟩ fun w hw => by
        have hr : rank w.1 = rank v.1 ∨ rank w.1 = rank t.1 ∨ rank w.1 = rank m.1 := by
          have := hmin w hw; have := hmax w hw
          omega
        refine ⟨hform w hw, ?_⟩
        rcases hr with h | h | h
        · exact .inl (rank_injective_of_below _ _ (hch w hw v hv).2 h)
        · exact .inr (.inl (rank_injective_of_below _ _ (hch w hw t ht).2 h))
        · exact .inr (.inr (rank_injective_of_below _ _ (hch w hw m hm).2 h))
    · obtain ⟨A, hA, B, hAB, neAB, C, hBC, neBC, hvA, hmA⟩ :=
        exists_chain i v.1 m.1 (hch v hv v hv).1 hvm
      exact free i A B C hA hAB hBC neAB neBC ⟨⟨_, hv₀⟩, hc, hsome⟩ fun w hw => by
        push Not at hmid
        refine ⟨hform w hw, ?_⟩
        have hr : rank w.1 = rank v.1 ∨ rank w.1 = rank m.1 := by
          have := hmin w hw; have := hmax w hw; have := hmid w hw
          omega
        rcases hr with h | h
        · rw [rank_injective_of_below _ _ (hch w hw v hv).2 h]; exact hvA
        · rw [rank_injective_of_below _ _ (hch w hw m hm).2 h]; exact hmA
where
  /-- Points near one corner of cells in a full chain form free simplices. -/
  free (i : Fin 4) (A B C : Fin 12) (hA : corners A i) (hAB : below A B) (hBC : below B C)
      (neAB : A ≠ B) (neBC : B ≠ C) {a : Finset (Fin 12 × Option (Fin 4))}
      (ha : a ∈ cut.faces) (hsub : ∀ w ∈ a, w.2 = some i ∧ (w.1 = A ∨ w.1 = B ∨ w.1 = C)) :
      a ∈ (freePart whole 3).faces := by
    obtain ⟨c1, c2, c3, c4⟩ := extension_top i A B C hA hAB hBC neAB neBC
    have hAC : below A C ∧ A ≠ C := by
      have h1 := below_spec A B hAB
      have h2 := below_spec B C hBC
      have hlt : rank A < rank C := (h1.2.2 neAB).trans (h2.2.2 neBC)
      refine ⟨?_, fun h => hlt.ne (congrArg rank h)⟩
      simp only [below, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact .inr ⟨hlt, fun j hj => h2.1 j (h1.1 j hj)⟩
    have hB : corners B i = true := (below_spec A B hAB).1 i hA
    have hC : corners C i = true := (below_spec B C hBC).1 i hB
    have hrefl : ∀ S, below S S = true := fun S => by simp [below]
    have hu : ({(A, some i), (B, some i), (C, some i)} : Finset (Fin 12 × Option (Fin 4))) ∈
        whole.faces := by
      refine ⟨by simp, fun x hx y hy => ?_, fun _ _ => trivial⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        simp [compatible_some_iff, hA, hB, hC, hAB, hBC, hAC.1, hrefl]
    refine ⟨⟨ha.1, ha.2.1, fun _ _ => trivial⟩, _, hu, fun w hw => ?_, ?_,
      insert (C, none) {(A, some i), (B, some i), (C, some i)}, ⟨?_, Finset.subset_insert _ _, ?_⟩,
      ?_⟩
    · obtain ⟨h2, h1⟩ := hsub w hw
      rw [show w = (w.1, some i) from Prod.ext rfl h2]
      rcases h1 with h | h | h <;> simp [h]
    · simp [neAB, neBC, hAC.2]
    · refine ⟨Finset.insert_nonempty _ _, fun x hx y hy => ?_, fun _ _ => trivial⟩
      rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
      · exact c4
      · rw [compatible_comm]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · exact hu.2.1 x hx y hy
    · simp [neAB, neBC, hAC.2]
    · rintro w ⟨hw, huw, hcard⟩
      obtain ⟨e, he⟩ := Finset.card_eq_one.1
        (show (w \ {(A, some i), (B, some i), (C, some i)}).card = 1 by
          rw [Finset.card_sdiff_of_subset huw, hcard]
          simp [neAB, neBC, hAC.2])
      obtain ⟨hew, heu⟩ := Finset.mem_sdiff.1 (he ▸ Finset.mem_singleton_self e)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at heu
      have hcomp : ∀ x ∈ ({(A, some i), (B, some i), (C, some i)} :
          Finset (Fin 12 × Option (Fin 4))), compatible x e = true :=
        fun x hx => hw.2.1 x (huw hx) e hew
      have := unique_extension i A B C hA hAB hBC neAB neBC e (hcomp _ (by simp))
        (hcomp _ (by simp)) (hcomp _ (by simp)) heu.1 heu.2.1 heu.2.2
      subst this
      rw [← Finset.union_sdiff_of_subset huw, he, Finset.union_comm, ← Finset.insert_eq]

/-- The boundary of the truncated double. -/
theorem boundary_whole : (realise whole).boundary 3 = realise cut := by
  rw [boundary_realise, freePart_whole]

/-- Weights on compatible labels that satisfy `p` form a point of the subcomplex of `p`. -/
theorem mem_space_of_spec {x : Fin 12 × Option (Fin 4) → ℝ}
    {p : Fin 12 × Option (Fin 4) → Prop} (h0 : ∀ v, 0 ≤ x v)
    (h1 : ∑ v, x v = 1) (hc : ∀ v w, x v ≠ 0 → x w ≠ 0 → compatible v w = true)
    (hp : ∀ v, x v ≠ 0 → p v) : x ∈ (realise (cliques p)).space := by
  refine mem_space_realise_iff.2 ⟨h0, h1, ?_, fun v hv w hw => hc v w (Finset.mem_filter.1 hv).2
    (Finset.mem_filter.1 hw).2, fun v hv => hp v (Finset.mem_filter.1 hv).2⟩
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
  have : ∀ v, x v = 0 := fun v => not_not.1 (h (Finset.mem_univ v))
  simp [this] at h1

/-- The barycentre of a cell is compatible with the points near corners of the cells below it, and
with the barycentres that are. -/
theorem compatible_barycentre : ∀ (S T : Fin 12) (i : Fin 4), corners S i → below S T →
    compatible (S, some i) (T, none) ∧ ∀ U, compatible (T, some i) (U, none) →
      compatible (T, none) (U, none) := by
  decide +kernel

/-- **The truncated double collapses onto its dual.** -/
theorem polyhedronCollapses_whole :
    SimplicialComplex.PolyhedronCollapses (realise whole).space (realise dual).space := by
  classical
  let near (s : Finset (Fin 12 × Option (Fin 4))) : Finset (Fin 12 × Option (Fin 4)) :=
    s.filter (·.2.isSome)
  let level (s : Finset (Fin 12 × Option (Fin 4))) : ℕ := (near s).sup fun v => rank v.1
  let e (s : Finset (Fin 12 × Option (Fin 4))) : Fin 12 × Option (Fin 4) :=
    if h : ∃ v ∈ near s, (rank v.1 : ℕ) = level s then (h.choose.1, none) else (0, none)
  have hnear : ∀ s ∈ whole.faces, s ∉ dual.faces → (near s).Nonempty := fun s hs hd => by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hd ⟨hs.1, hs.2.1, fun v hv => by simpa using h hv⟩
  have hpair : ∀ s ∈ whole.faces, ∀ v ∈ near s, ∀ w ∈ near s,
      (below v.1 w.1 ∨ below w.1 v.1) ∧ v.2 = w.2 := fun s hs v hv w hw => by
    obtain ⟨hv, hvs⟩ := Finset.mem_filter.1 hv
    obtain ⟨hw, hws⟩ := Finset.mem_filter.1 hw
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hvs
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hws
    have := hs.2.1 v hv w hw
    rw [show v = (v.1, some i) from Prod.ext rfl hi, show w = (w.1, some j) from Prod.ext rfl hj,
      compatible_some_iff] at this
    exact ⟨this.2.2.2, by rw [hi, hj, this.1]⟩
  -- the toggled label is the barycentre of the largest cell with a point near a corner
  have hsame : ∀ s t, near s = near t → e s = e t ∧ level s = level t := fun s t h => by
    simp only [e, level, h, and_self]
  have hspec : ∀ s ∈ whole.faces, ∀ v ∈ near s, (rank v.1 : ℕ) = level s → e s = (v.1, none) :=
    fun s hs v hv hr => by
      have h : ∃ v ∈ near s, (rank v.1 : ℕ) = level s := ⟨v, hv, hr⟩
      have h' := h.choose_spec
      simp only [e, dif_pos h, Prod.mk.injEq, and_true]
      exact rank_injective_of_below _ _ (hpair s hs _ h'.1 _ hv).1 (Fin.ext (h'.2.trans hr.symm))
  have htop : ∀ s ∈ whole.faces, s ∉ dual.faces → ∃ v ∈ near s, (rank v.1 : ℕ) = level s :=
    fun s hs hd => (Finset.exists_mem_eq_sup _ (hnear s hs hd) _).imp fun v hv => ⟨hv.1, hv.2.symm⟩
  have hnone : ∀ s, e s ∉ near s ∧ (e s).2 = none := fun s => by
    have h : (e s).2 = none := by
      simp only [e]
      split_ifs <;> rfl
    exact ⟨fun hs => by simpa [h] using (Finset.mem_filter.1 hs).2, h⟩
  have hinsert : ∀ s, near (insert (e s) s) = near s := fun s => by
    simp [near, Finset.filter_insert, (hnone s).2]
  have herase : ∀ s, near (s.erase (e s)) = near s := fun s => by
    simp only [near, Finset.filter_erase]
    exact Finset.erase_eq_of_notMem (hnone s).1
  refine ⟨realise whole, realise dual, finite_faces_realise _, rfl, rfl,
    reflTransGen_collapse_realise (fun s hs => ⟨hs.1, hs.2.1, fun _ _ => trivial⟩) e level
      (fun s hs hd => ⟨?_, hsame _ _ (hinsert s)⟩)
      (fun s hs hd _ => ⟨?_, ?_, hsame _ _ (herase s)⟩) fun s hs t ht hd hd' hst => ⟨?_, ?_⟩⟩
  · obtain ⟨v, hv, hr⟩ := htop s hs hd
    rw [hspec s hs v hv hr]
    obtain ⟨hvs, hvi⟩ := Finset.mem_filter.1 hv
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hvi
    have hvv : v = (v.1, some i) := Prod.ext rfl hi
    have hrefl : ∀ S, below S S = true := fun S => by simp [below]
    have hcv : corners v.1 i := by
      have := hs.2.1 v hvs v hvs
      rw [hvv, compatible_some_iff] at this
      exact this.2.1
    have key : ∀ x ∈ s, compatible x (v.1, none) := by
      rintro ⟨S, _ | j⟩ hx
      · rw [compatible_comm]
        exact (compatible_barycentre v.1 v.1 i hcv (hrefl _)).2 S (hvv ▸ hs.2.1 v hvs _ hx)
      · have hx' : (S, some j) ∈ near s := Finset.mem_filter.2 ⟨hx, rfl⟩
        obtain ⟨hb, hj⟩ := hpair s hs _ hx' v hv
        obtain rfl : j = i := by simpa [hi] using hj
        have hcS : corners S j := ((compatible_some_iff S S j j).1 (hs.2.1 _ hx _ hx)).2.1
        refine (compatible_barycentre S v.1 j hcS (hb.elim id fun h => ?_)).1
        have hle : (rank S : ℕ) ≤ rank v.1 :=
          hr ▸ Finset.le_sup (f := fun v : Fin 12 × Option (Fin 4) => (rank v.1 : ℕ)) hx'
        rw [rank_injective_of_below S v.1 (.inr h) (le_antisymm hle (below_spec _ _ h).2.1)]
        exact hrefl _
    refine ⟨Finset.insert_nonempty _ _, fun x hx y hy => ?_, fun _ _ => trivial⟩
    rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
    · exact (compatible_barycentre v.1 v.1 i hcv (hrefl _)).2 _
        (compatible_barycentre v.1 v.1 i hcv (hrefl _)).1
    · rw [compatible_comm]
      exact key y hy
    · exact key x hx
    · exact hs.2.1 x hx y hy
  · exact (whole.isRelLowerSet_faces hs).2 (Finset.erase_subset _ _)
      ((herase s ▸ hnear s hs hd).mono (Finset.filter_subset _ _))
  · intro h
    obtain ⟨v, hv⟩ := herase s ▸ hnear s hs hd
    obtain ⟨hv, hvi⟩ := Finset.mem_filter.1 hv
    exact absurd (h.2.2 v hv) (by simpa [Option.isSome_iff_ne_none] using hvi)
  · exact Finset.sup_mono (Finset.filter_subset_filter _ hst)
  · intro h
    obtain ⟨v, hv, hr⟩ := htop s hs hd
    rw [hspec s hs v hv hr, hspec t ht v (Finset.filter_subset_filter _ hst hv) (hr.trans h)]

end SpineModels.TruncatedDouble

end
