/-
The complex of a surface with a diagonal exchanged, on the same space.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.StepSurface.Shift

/-!
# The exchanged complex on the same space

A complex without the diagonal `cd`, in which the diagonal `ab` lies in the triangles `abc` and
`abd` only, has the realisation of the complex with the two diagonals exchanged, by the move of
the common weight.

## Main results

* `exists_flipHomeomorph`: the complex and the homeomorphism.
-/

open Set Function AbstractSimplicialComplex
open scoped Topology

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {n : ℕ} {a b c d : Fin n}

/-- **The exchanged complex and its realisation.** -/
theorem exists_flipHomeomorph (K : AbstractSimplicialComplex (Fin n))
    (hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) (habc : {a, b, c} ∈ K.faces)
    (habd : {a, b, d} ∈ K.faces) (hcd : {c, d} ∉ K.faces)
    (hedge : ∀ f ∈ K.faces, {a, b} ⊆ f → f ⊆ {a, b, c} ∨ f ⊆ {a, b, d}) :
    ∃ (K' : AbstractSimplicialComplex (Fin n)) (Ψ : K'.stdRealization ≃ₜ K.stdRealization),
      (∀ s, s ∈ K'.faces ↔ (s ∈ K.faces ∧ ¬{a, b} ⊆ s) ∨
        s.Nonempty ∧ (s ⊆ {a, c, d} ∨ s ⊆ {b, c, d})) ∧
      ∀ x, (Ψ x : Fin n → ℝ) = diagonalShift a b c d x := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id hne
  let K' : AbstractSimplicialComplex (Fin n) :=
    { faces := {s | (s ∈ K.faces ∧ ¬{a, b} ⊆ s) ∨
        s.Nonempty ∧ (s ⊆ {a, c, d} ∨ s ⊆ {b, c, d})}
      isRelLowerSet_faces := fun s hs =>
        ⟨hs.elim (fun h => (K.isRelLowerSet_faces h.1).1) (·.1), fun t hts ht => hs.imp
          (fun h => ⟨(K.isRelLowerSet_faces h.1).2 hts ht, fun h' => h.2 (h'.trans hts)⟩)
          fun h => ⟨ht, h.2.imp hts.trans hts.trans⟩⟩
      singleton_mem := fun x => Or.inl ⟨K.singleton_mem x, fun h => h1 (by
        have ha := h (Finset.mem_insert_self a {b})
        have hb := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        rw [Finset.mem_singleton] at ha hb
        exact ha.trans hb.symm)⟩ }
  have hcdab : c ≠ d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ a ≠ b :=
    ⟨h6, h2.symm, h4.symm, h3.symm, h5.symm, h1⟩
  have e1 : ({a, c, d} : Finset (Fin n)) = {c, d, a} := by ext; simp; tauto
  have e2 : ({b, c, d} : Finset (Fin n)) = {c, d, b} := by ext; simp; tauto
  -- a point of a kept simplex rests; the others lie on the four vertices
  have hnew : ∀ x : K'.stdRealization,
      ((x : Fin n → ℝ) ∈ K.stdRealization ∧ ((x : Fin n → ℝ) c = 0 ∨ (x : Fin n → ℝ) d = 0)) ∨
      ((x : Fin n → ℝ) ∈ closedFace {a, b, c, d} ∧
        min ((x : Fin n → ℝ) a) ((x : Fin n → ℝ) b) = 0) := fun x => by
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 x.2
    rcases hs with ⟨hs, -⟩ | ⟨-, h | h⟩
    · refine Or.inl ⟨closedFace_subset_realization K hs hxs, ?_⟩
      by_contra! h
      exact hcd ((K.isRelLowerSet_faces hs).2 (Finset.insert_subset
        (by_contra fun hc => h.1 (hxs.2 c hc))
        (Finset.singleton_subset_iff.2 (by_contra fun hd => h.2 (hxs.2 d hd))))
        (Finset.insert_nonempty _ _))
    · exact Or.inr ⟨closedFace_mono (h.trans (by simp [Finset.subset_iff])) hxs,
        by rw [hxs.2 b fun hb => by simpa [h1.symm, h4, h5] using h hb]
           exact min_eq_right (hxs.1.1 a)⟩
    · exact Or.inr ⟨closedFace_mono (h.trans (Finset.subset_insert _ _)) hxs,
        by rw [hxs.2 a fun ha => by simpa [h1, h2, h3] using h ha]
           exact min_eq_left (hxs.1.1 b)⟩
  have hto : ∀ x : K'.stdRealization, diagonalShift a b c d x ∈ K.stdRealization := fun x => by
    rcases hnew x with ⟨hx, h⟩ | ⟨hx, -⟩
    · rwa [diagonalShift_eq_self (realization_subset_stdSimplex K hx).1 h]
    · rcases diagonalShift_mem hne hx with h | h
      exacts [closedFace_subset_realization K habc h, closedFace_subset_realization K habd h]
  have hold : ∀ y : K.stdRealization,
      ((y : Fin n → ℝ) ∈ K'.stdRealization ∧ ((y : Fin n → ℝ) a = 0 ∨ (y : Fin n → ℝ) b = 0)) ∨
      ((y : Fin n → ℝ) ∈ closedFace {c, d, a, b} ∧
        min ((y : Fin n → ℝ) c) ((y : Fin n → ℝ) d) = 0) := fun y => by
    obtain ⟨f, hf, hyf⟩ := mem_iUnion₂.1 y.2
    by_cases h0 : (y : Fin n → ℝ) a = 0 ∨ (y : Fin n → ℝ) b = 0
    · refine Or.inl ⟨mem_iUnion₂.2 ?_, h0⟩
      have hsupp : (y : Fin n → ℝ) ∈
          closedFace (f.filter fun u => (y : Fin n → ℝ) u ≠ 0) := ⟨hyf.1, fun u hu => by
        by_contra hu0
        exact hu (Finset.mem_filter.2 ⟨by_contra fun h => hu0 (hyf.2 u h), hu0⟩)⟩
      refine ⟨_, Or.inl ⟨(K.isRelLowerSet_faces hf).2 (Finset.filter_subset _ _) ?_, fun h => ?_⟩,
        hsupp⟩
      · by_contra he
        rw [Finset.not_nonempty_iff_eq_empty] at he
        have := hsupp.1.2
        rw [Finset.sum_eq_zero fun u _ => hsupp.2 u (by simp [he])] at this
        exact zero_ne_one this
      · rcases h0 with h0 | h0
        · exact (Finset.mem_filter.1 (h (Finset.mem_insert_self a {b}))).2 h0
        · exact (Finset.mem_filter.1
            (h (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))).2 h0
    · simp only [not_or] at h0
      refine Or.inr ?_
      rcases hedge f hf (Finset.insert_subset (by_contra fun h => h0.1 (hyf.2 a h))
        (Finset.singleton_subset_iff.2 (by_contra fun h => h0.2 (hyf.2 b h)))) with h | h
      · refine ⟨closedFace_mono (h.trans (by simp [Finset.subset_iff])) hyf, ?_⟩
        rw [hyf.2 d fun hd => by simpa [h3.symm, h5.symm, h6.symm] using h hd]
        exact min_eq_right (hyf.1.1 c)
      · refine ⟨closedFace_mono (h.trans (by simp [Finset.subset_iff])) hyf, ?_⟩
        rw [hyf.2 c fun hc => by simpa [h2.symm, h4.symm, h6] using h hc]
        exact min_eq_left (hyf.1.1 d)
  have hback : ∀ y : K.stdRealization, diagonalShift c d a b y ∈ K'.stdRealization := fun y => by
    rcases hold y with ⟨hy, h⟩ | ⟨hy, -⟩
    · rwa [diagonalShift_eq_self (realization_subset_stdSimplex K' hy).1 h]
    · rcases diagonalShift_mem hcdab hy with h | h
      · exact closedFace_subset_realization K' (Or.inr ⟨Finset.insert_nonempty _ _,
          Or.inl e1.ge⟩) h
      · exact closedFace_subset_realization K' (Or.inr ⟨Finset.insert_nonempty _ _,
          Or.inr e2.ge⟩) h
  let Ψ : K'.stdRealization ≃ₜ K.stdRealization :=
    { toFun := fun x => ⟨_, hto x⟩
      invFun := fun y => ⟨_, hback y⟩
      left_inv := fun x => Subtype.ext (by
        rcases hnew x with ⟨hx, h⟩ | ⟨-, h⟩
        · show diagonalShift c d a b (diagonalShift a b c d (x : Fin n → ℝ)) = x
          have hnn := (realization_subset_stdSimplex K hx).1
          rw [diagonalShift_eq_self hnn h]
          refine diagonalShift_eq_self hnn ?_
          by_contra! hab
          obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.1 x.2
          rcases hf with ⟨-, hf⟩ | ⟨-, hf | hf⟩
          · exact hf (Finset.insert_subset (by_contra fun h => hab.1 (hxf.2 a h))
              (Finset.singleton_subset_iff.2 (by_contra fun h => hab.2 (hxf.2 b h))))
          · exact hab.2 (hxf.2 b fun hb => by simpa [h1.symm, h4, h5] using hf hb)
          · exact hab.1 (hxf.2 a fun ha => by simpa [h1, h2, h3] using hf ha)
        · exact diagonalShift_diagonalShift hne h)
      right_inv := fun y => Subtype.ext (by
        rcases hold y with ⟨-, h⟩ | ⟨-, h⟩
        · show diagonalShift a b c d (diagonalShift c d a b (y : Fin n → ℝ)) = y
          have hnn := (realization_subset_stdSimplex K y.2).1
          rw [diagonalShift_eq_self hnn h]
          refine diagonalShift_eq_self hnn ?_
          by_contra! hcd0
          obtain ⟨f, hf, hyf⟩ := mem_iUnion₂.1 y.2
          exact hcd ((K.isRelLowerSet_faces hf).2 (Finset.insert_subset
            (by_contra fun h => hcd0.1 (hyf.2 c h))
            (Finset.singleton_subset_iff.2 (by_contra fun h => hcd0.2 (hyf.2 d h))))
            (Finset.insert_nonempty _ _))
        · exact diagonalShift_diagonalShift hcdab h)
      continuous_toFun := ((continuous_diagonalShift a b c d).comp
        continuous_subtype_val).subtype_mk _
      continuous_invFun := ((continuous_diagonalShift c d a b).comp
        continuous_subtype_val).subtype_mk _ }
  exact ⟨K', Ψ, fun _ => Iff.rfl, fun _ => rfl⟩

end ShortProofs.TuraevViroExtended
