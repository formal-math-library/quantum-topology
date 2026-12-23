/-
The free triangles of a triangulation that is closed up by one vertex.
-/
import Canon.Lemmas.TuraevViro.CellMoves.OrientedComplex
import Canon.Lemmas.TuraevViro.CylinderCells.Proofs.PositiveDarts

/-!
# The free triangles of a triangulation

A triangulated 3-manifold with boundary is closed up by one more vertex `none`, which spans a
tetrahedron with every free triangle.  An orientation of the closed complex gives every free
triangle the orientation of its tetrahedron.

## Main results

* `TuraevViro.CombinatorialThreeManifold.IsTriangulation.vec_none_mem`,
  `TuraevViro.CombinatorialThreeManifold.IsTriangulation.exists_glue_eq`: the free triangles are the
  triangles next to `none`.
-/

open Function Equiv

namespace TuraevViro

theorem vec_some_eq {n : ℕ} (t : Fin 4 → Fin n) :
    ![some (t 0), some (t 1), some (t 2), some (t 3)] = some ∘ t := by
  funext i
  fin_cases i <;> rfl

/-- The orientation of a complex without a vertex. -/
theorem isOrientation_comp_some {n : ℕ} {L : PreAbstractSimplicialComplex (Option (Fin n))}
    {K : AbstractSimplicialComplex (Fin n)}
    (hLK : ∀ s : Finset (Fin n), s.image some ∈ L.faces ↔ s ∈ K.faces)
    {P : Set (Fin 4 → Option (Fin n))} (hP : L.IsOrientation P) :
    K.toPreAbstractSimplicialComplex.IsOrientation {r | some ∘ r ∈ P} := by
  have hi := Option.some_injective (Fin n)
  have hf : ∀ r : Fin 4 → Fin n, Finset.univ.image (some ∘ r) ∈ L.faces ↔
      Finset.univ.image r ∈ K.faces := fun r => by rw [← hLK, Finset.image_image]
  refine ⟨fun r hr => ⟨(hP.1 _ hr).1.of_comp, (hf r).1 (hP.1 _ hr).2⟩,
    fun r hr hr' => hP.2.1 _ (hi.comp hr) ((hf r).2 hr'), fun r r' hr hr' hs hs' h0 h => ?_,
    Set.toFinite _, fun s hs => ?_⟩
  · exact hP.2.2.1 _ _ (hi.comp hr) ((hf r).2 hr') (hi.comp hs) ((hf r').2 hs') (hi.ne h0)
      fun i hi => congrArg some (h i hi)
  · rw [← Finset.card_image_of_injective s hi]
    exact hP.2.2.2.2 _ ((hLK s).2 hs)

namespace CombinatorialThreeManifold.IsTriangulation

variable {M : CombinatorialThreeManifold} {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
  {v : (Σ p, M.Dart p) → Fin 4 → Fin T.numVertices} (h : M.IsTriangulation T v)
include h

/-- Up to its first two vertices, every order of a tetrahedron is that of a dart. -/
theorem exists_eq_or_eq {r : Fin 4 → Fin T.numVertices} (hr : Injective r)
    (hr' : Finset.univ.image r ∈ T.faces) : ∃ d, v d = r ∨ v d = r ∘ swap 0 1 := by
  obtain ⟨d, hd⟩ := h.exists_image_eq _ hr' (by rw [Finset.card_image_of_injective _ hr]; rfl)
  have hmem : ∀ i, ∃ j, v d j = r i := fun i => by
    have : r i ∈ Finset.univ.image (v d) := hd ▸ Finset.mem_image_of_mem r (Finset.mem_univ i)
    simpa using this
  choose π hπ using hmem
  have hπi : Injective π := fun i j e => hr (by rw [← hπ, ← hπ, e])
  obtain ⟨ρ, rfl⟩ : ∃ ρ : Perm (Fin 4), ⇑ρ = π :=
    ⟨.ofBijective π (Finite.injective_iff_bijective.1 hπi), rfl⟩
  rcases Int.units_eq_one_or ρ.sign with hs | hs
  · obtain ⟨g, hg⟩ := h.exists_perm hs
    exact ⟨g d, .inl ((hg d).trans (funext hπ))⟩
  · obtain ⟨g, hg⟩ := h.exists_perm (π := ρ * swap 0 1) (by rw [map_mul, hs]; rfl)
    refine ⟨g d, .inr ((hg d).trans (funext fun i => hπ _))⟩

/-- A free triangle lies in one tetrahedron. -/
theorem eq_three_of_glue_eq {d : Σ p, M.Dart p} (hd : M.glue d = d) {w : Fin T.numVertices}
    (hw : Injective ![v d 0, v d 1, v d 2, w])
    (hw' : Finset.univ.image ![v d 0, v d 1, v d 2, w] ∈ T.faces) : w = v d 3 := by
  obtain ⟨d', e | e⟩ := h.exists_eq_or_eq hw hw'
  · have := h.eq_of_side_eq d d' (congrFun e 0).symm (congrFun e 1).symm (congrFun e 2).symm
    exact this ▸ (congrFun e 3).symm
  · have hne : d ≠ d' := fun e' => (h.injective_apply d).ne (a₁ := 0) (a₂ := 1) (by decide)
      (by rw [e'] at e ⊢; exact congrFun e 0)
    exact absurd (hd.symm.trans ((h.glue_eq_iff d d' hne).2
      ⟨congrFun e 0, congrFun e 1, congrFun e 2⟩)) hne

variable {L : PreAbstractSimplicialComplex (Option (Fin T.numVertices))} (hL : L.IsSingularManifold)
  (hLT : ∀ s : Finset (Fin T.numVertices), s.image some ∈ L.faces ↔ s ∈ T.faces)
  {P : Set (Fin 4 → Option (Fin T.numVertices))} (hP : L.IsOrientation P)
include hL hLT hP

/-- Behind a free triangle is the vertex outside. -/
theorem vec_none_mem {d : Σ p, M.Dart p} (hd : M.glue d = d) {a b : Fin T.numVertices}
    (hab : a = v d 0 ∧ b = v d 1 ∨ a = v d 1 ∧ b = v d 0)
    (hm : ![some a, some b, some (v d 2), some (v d 3)] ∈ P) :
    ![some b, some a, some (v d 2), none] ∈ P := by
  obtain ⟨e, he, hm'⟩ := (hP.isPositiveOrder hL).exists_glue hm
  cases e with
  | none => exact hm'
  | some w =>
    obtain ⟨hi, hf⟩ := hP.1 _ hm'
    refine absurd (congrArg some (h.eq_three_of_glue_eq hd (w := w) ?_ ?_)) he
    · rw [PreAbstractSimplicialComplex.injective_vec_iff] at hi ⊢
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        Option.some.injEq] at hi ⊢
      grind
    · rw [← hLT]
      rw [PreAbstractSimplicialComplex.image_vec] at hf ⊢
      convert hf using 1
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      grind

/-- A free triangle. -/
theorem exists_glue_eq {a b c : Fin T.numVertices} (hm : ![some a, some b, some c, none] ∈ P) :
    ∃ d, M.glue d = d ∧ v d 2 = c ∧ (v d 0 = b ∧ v d 1 = a ∨ v d 0 = a ∧ v d 1 = b) := by
  have hpos := hP.isPositiveOrder hL
  have hP' := isOrientation_comp_some (K := T.complex) hLT hP
  obtain ⟨e, he, hm'⟩ := hpos.exists_glue hm
  obtain ⟨w, rfl⟩ := Option.ne_none_iff_exists'.1 he
  have hr : some ∘ ![b, a, c, w] ∈ P := by
    convert hm' using 1
    funext i
    fin_cases i <;> rfl
  obtain ⟨hi, hf⟩ := hP'.1 _ hr
  obtain ⟨d, hd⟩ := h.exists_eq_or_eq hi hf
  refine ⟨d, by_contra fun hg => ?_, ?_, ?_⟩
  · obtain ⟨h0, h1, h2⟩ := (h.glue_eq_iff d _ (Ne.symm hg)).1 rfl
    have key {t : Fin 4 → Fin T.numVertices} (ht : some ∘ t ∈ P) (ht0 : t 0 = a) (ht1 : t 1 = b)
        (ht2 : t 2 = c) : False := by
      refine Option.some_ne_none (t 3) (hpos.eq (a := some a) (b := some b) (c := some c) ?_ hm)
      convert ht using 1
      funext i
      fin_cases i
      exacts [congrArg some ht0.symm, congrArg some ht1.symm, congrArg some ht2.symm, rfl]
    rcases hd with hd | hd
    · refine key ((h.glue_mem_iff hP' d).2 ?_) ?_ ?_ ?_
      · rwa [hd]
      · rw [h0, hd]; rfl
      · rw [h1, hd]; rfl
      · rw [h2, hd]; rfl
    · refine key (t := v (M.glue d) ∘ swap 0 1) ((hP'.comp_swap_mem_iff (h.injective_apply _)
        (h.mem_faces _) (by decide)).2 fun hg => ?_) ?_ ?_ ?_
      · have := (h.glue_mem_iff hP' d).1 hg
        rw [hd] at this
        exact (hP'.comp_swap_mem_iff hi hf (by decide)).1 this hr
      · exact h1.trans (by rw [hd]; rfl)
      · exact h0.trans (by rw [hd]; rfl)
      · exact h2.trans (by rw [hd]; rfl)
  · rcases hd with hd | hd <;> rw [hd] <;> rfl
  · rcases hd with hd | hd <;> rw [hd]
    exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩]

end CombinatorialThreeManifold.IsTriangulation

end TuraevViro
