/-
The Euler number of a finite complex is unchanged by renamings and by stellar subdivisions.
-/
import Canon.Lemmas.SimplicialComplex.PLHomeomorphic
import Mathlib.Data.Nat.Choose.Sum

/-!
# The Euler number is a piecewise-linear invariant

The Euler number of a finite complex, the number of its faces with an odd number of vertices
minus the number of its faces with an even number of vertices, does not change under a renaming
of the vertices that is injective on them (`finsum_faces_map_of_injOn`) nor under a stellar
subdivision on a face with a new vertex (`finsum_faces_stellarSubdivision`): the faces of the
subdivision that contain the new vertex `a` are the sets `insert a ((w \ s) ∪ p)` for a face
`w` containing `s` and a proper subset `p` of `s`, and the signed count of the proper subsets of
`s` is the opposite of the sign of `s`.  Hence the Euler number is a piecewise-linear invariant
of oriented singular 3-manifolds (`isPLInvariant_finsum_faces`).
-/

namespace PreAbstractSimplicialComplex

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {K : PreAbstractSimplicialComplex V}

omit [DecidableEq V] in
/-- A renaming of the vertices that is injective on them does not change the Euler number. -/
theorem finsum_faces_map_of_injOn {f : V → W} (hf : Set.InjOn f K.vertices) :
    ∑ᶠ t ∈ (K.map f).faces, (-1 : ℤ) ^ (t.card + 1) =
      ∑ᶠ t ∈ K.faces, (-1 : ℤ) ^ (t.card + 1) := by
  have himg : (K.map f).faces = (fun s : Finset V => s.image f) '' K.faces := by
    ext t
    rw [mem_faces_map]
    rfl
  have hinj : Set.InjOn (fun s : Finset V => s.image f) K.faces := fun t ht u hu h =>
    Finset.Subset.antisymm
      (subset_of_image_subset_image hf (subset_vertices_of_mem ht) (subset_vertices_of_mem hu)
        (Finset.subset_of_eq h))
      (subset_of_image_subset_image hf (subset_vertices_of_mem hu) (subset_vertices_of_mem ht)
        (Finset.subset_of_eq h.symm))
  rw [himg, finsum_mem_image hinj]
  refine finsum_mem_congr rfl fun t ht => ?_
  rw [Finset.card_image_of_injOn fun x hx y hy hxy =>
    hf (subset_vertices_of_mem ht hx) (subset_vertices_of_mem ht hy) hxy]

/-- The signed count of the proper subsets of a nonempty finite set is the opposite of the sign
of the set. -/
theorem sum_ssubsets_neg_one_pow_card {s : Finset V} (hs : s.Nonempty) :
    ∑ p ∈ s.ssubsets, (-1 : ℤ) ^ p.card = -(-1) ^ s.card := by
  rw [Finset.ssubsets, Finset.sum_erase_eq_sub (Finset.mem_powerset_self s),
    Finset.sum_powerset_neg_one_pow_card_of_nonempty hs, zero_sub]

/-- A stellar subdivision of a finite complex on a face, with a new vertex, does not change the
Euler number. -/
theorem finsum_faces_stellarSubdivision (hfin : K.faces.Finite) {s : Finset V}
    (hs : s ∈ K.faces) {a : V} (ha : a ∉ K.vertices) :
    ∑ᶠ t ∈ (K.stellarSubdivisionB s a).faces, (-1 : ℤ) ^ (t.card + 1) =
      ∑ᶠ t ∈ K.faces, (-1 : ℤ) ^ (t.card + 1) := by
  classical
  have hmemF : ∀ t, t ∈ hfin.toFinset ↔ t ∈ K.faces := fun t => hfin.mem_toFinset
  have hsne : s.Nonempty := (K.isRelLowerSet_faces hs).1
  have haK : ∀ t ∈ K.faces, a ∉ t := fun t ht hat =>
    ha (subset_vertices_of_mem ht (Finset.mem_coe.2 hat))
  have has : a ∉ s := haK s hs
  set g : Finset V × Finset V → Finset V := fun x => insert a ((x.1 \ s) ∪ x.2) with hg
  set S := hfin.toFinset.filter (fun t => s ⊆ t) with hS
  set N := hfin.toFinset.filter (fun t => ¬ s ⊆ t) with hN
  -- the points of `(w \ s) ∪ p` are not the new vertex
  have hanot : ∀ w ∈ S, ∀ p ∈ s.ssubsets, a ∉ (w \ s) ∪ p := fun w hw p hp h => by
    rcases Finset.mem_union.1 h with h | h
    · exact haK w ((hmemF w).1 (Finset.mem_filter.1 hw).1) (Finset.mem_sdiff.1 h).1
    · exact has ((Finset.mem_ssubsets.1 hp).subset h)
  have hfaces : (K.stellarSubdivisionB s a).faces = ↑(N ∪ (S ×ˢ s.ssubsets).image g) := by
    ext t
    rw [Finset.mem_coe, Finset.mem_union]
    constructor
    · rintro (⟨ht, hst⟩ | ⟨hat, hst, ht⟩)
      · exact Or.inl (Finset.mem_filter.2 ⟨(hmemF t).2 ht, hst⟩)
      · refine Or.inr (Finset.mem_image.2 ⟨(t.erase a ∪ s, t.erase a ∩ s),
          Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨(hmemF _).2 ht, Finset.subset_union_right⟩,
            Finset.mem_ssubsets.2 ⟨Finset.inter_subset_right,
              fun h => hst fun x hx => (Finset.mem_inter.1 (h hx)).1⟩⟩, ?_⟩)
        have h1 : ((t.erase a ∪ s) \ s) ∪ (t.erase a ∩ s) = t.erase a := by
          ext x
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
          tauto
        rw [hg]
        change insert a (((t.erase a ∪ s) \ s) ∪ (t.erase a ∩ s)) = t
        rw [h1, Finset.insert_erase hat]
    · rintro (ht | ht)
      · obtain ⟨htF, hst⟩ := Finset.mem_filter.1 ht
        exact Or.inl ⟨(hmemF t).1 htF, hst⟩
      · obtain ⟨⟨w, p⟩, hwp, rfl⟩ := Finset.mem_image.1 ht
        obtain ⟨hw, hp⟩ := Finset.mem_product.1 hwp
        obtain ⟨hwF, hsw⟩ := Finset.mem_filter.1 hw
        have hps : p ⊂ s := Finset.mem_ssubsets.1 hp
        have herase : (insert a ((w \ s) ∪ p)).erase a = (w \ s) ∪ p :=
          Finset.erase_insert (hanot w hw p hp)
        refine Or.inr ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
        · rw [herase]
          intro h
          refine hps.2 fun x hx => ?_
          rcases Finset.mem_union.1 (h hx) with h' | h'
          · exact absurd hx (Finset.mem_sdiff.1 h').2
          · exact h'
        · rw [herase]
          have h2 : (w \ s) ∪ p ∪ s = w := by
            ext x
            simp only [Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro ((⟨hx, -⟩ | hx) | hx)
              · exact hx
              · exact hsw (hps.subset hx)
              · exact hsw hx
            · intro hx
              by_cases hxs : x ∈ s
              · exact Or.inr hxs
              · exact Or.inl (Or.inl ⟨hx, hxs⟩)
          rw [h2]
          exact (hmemF w).1 hwF
  have hdisj : Disjoint N ((S ×ˢ s.ssubsets).image g) := by
    rw [Finset.disjoint_left]
    intro t htN htD
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 htD
    exact haK _ ((hmemF _).1 (Finset.mem_filter.1 htN).1) (Finset.mem_insert_self _ _)
  have hginj : Set.InjOn g ↑(S ×ˢ s.ssubsets) := by
    rintro ⟨w, p⟩ hwp ⟨w', p'⟩ hwp' h
    obtain ⟨hw, hp⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hwp)
    obtain ⟨hw', hp'⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hwp')
    have hsw := (Finset.mem_filter.1 hw).2
    have hsw' := (Finset.mem_filter.1 hw').2
    have hps := (Finset.mem_ssubsets.1 hp).subset
    have hps' := (Finset.mem_ssubsets.1 hp').subset
    have h' : (w \ s) ∪ p = (w' \ s) ∪ p' := by
      have := congrArg (fun t => t.erase a) h
      simpa only [hg, Finset.erase_insert (hanot w hw p hp),
        Finset.erase_insert (hanot w' hw' p' hp')] using this
    have hpp : p = p' := by
      ext x
      constructor
      · intro hx
        have : x ∈ (w' \ s) ∪ p' := h' ▸ Finset.mem_union_right _ hx
        rcases Finset.mem_union.1 this with h1 | h1
        · exact absurd (hps hx) (Finset.mem_sdiff.1 h1).2
        · exact h1
      · intro hx
        have : x ∈ (w \ s) ∪ p := h' ▸ Finset.mem_union_right _ hx
        rcases Finset.mem_union.1 this with h1 | h1
        · exact absurd (hps' hx) (Finset.mem_sdiff.1 h1).2
        · exact h1
    have hww : w = w' := by
      ext x
      by_cases hxs : x ∈ s
      · exact ⟨fun _ => hsw' hxs, fun _ => hsw hxs⟩
      · constructor
        · intro hx
          have : x ∈ (w' \ s) ∪ p' := h' ▸ Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hxs⟩)
          rcases Finset.mem_union.1 this with h1 | h1
          · exact (Finset.mem_sdiff.1 h1).1
          · exact absurd (hps' h1) hxs
        · intro hx
          have : x ∈ (w \ s) ∪ p := h' ▸ Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hxs⟩)
          rcases Finset.mem_union.1 this with h1 | h1
          · exact (Finset.mem_sdiff.1 h1).1
          · exact absurd (hps h1) hxs
    rw [hpp, hww]
  rw [hfaces, finsum_mem_coe_finset, Finset.sum_union hdisj, Finset.sum_image hginj,
    finsum_mem_eq_finite_toFinset_sum _ hfin,
    ← Finset.sum_filter_add_sum_filter_not hfin.toFinset (fun t => s ⊆ t), add_comm]
  congr 1
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hsw := (Finset.mem_filter.1 hw).2
  have hcard : ∀ p ∈ s.ssubsets, (-1 : ℤ) ^ ((g (w, p)).card + 1) =
      (-1) ^ (w \ s).card * (-1) ^ p.card := fun p hp => by
    have hd : Disjoint (w \ s) p :=
      Finset.disjoint_left.2 fun x hx hxp =>
        (Finset.mem_sdiff.1 hx).2 ((Finset.mem_ssubsets.1 hp).subset hxp)
    rw [hg]
    change (-1 : ℤ) ^ ((insert a ((w \ s) ∪ p)).card + 1) = _
    rw [Finset.card_insert_of_notMem (hanot w hw p hp), Finset.card_union_of_disjoint hd]
    ring
  rw [Finset.sum_congr rfl hcard, ← Finset.mul_sum, sum_ssubsets_neg_one_pow_card hsne,
    ← Finset.card_sdiff_add_card_eq_card hsw]
  ring

universe u

/-- The Euler number is a piecewise-linear invariant of oriented singular 3-manifolds. -/
theorem isPLInvariant_finsum_faces :
    IsPLInvariant (fun (V : Type u) (_ : LinearOrder V) (K : PreAbstractSimplicialComplex V)
      (_ : Set (Fin 4 → V)) => ∑ᶠ t ∈ K.faces, (-1 : ℤ) ^ (t.card + 1)) :=
  isPLInvariant_iff.mpr ⟨fun _ _ _ _ _ _ _ _ _ hf => finsum_faces_map_of_injOn hf,
    fun _ _ _ _ _ _ hK _ hs ha => finsum_faces_stellarSubdivision hK.1 hs ha⟩

end PreAbstractSimplicialComplex
