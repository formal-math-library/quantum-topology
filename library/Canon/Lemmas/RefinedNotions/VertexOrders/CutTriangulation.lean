import Canon.Lemmas.RefinedNotions.VertexOrders.TetrahedronSymmetry
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.SplitConstraint
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Gluing
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.ThreeTwo.Faces
import Canon.Lemmas.WittenVolume.SliceSplit

/-!
# Triangulations cut into their tetrahedra

When a closed triangulation is glued from separate tetrahedra, every side is one of the two sides
of a seam, and the seams are the faces.  The constraint measure of the separate tetrahedra is
Lebesgue measure of three of the four variables of each tetrahedron.

## Main results

* `RefinedNotions.VertexOrders.exists_constraintMeasure_eq_map`
-/

noncomputable section

open MeasureTheory QuantumTeichmuller OrderedTriangulation QuantisationTheory.FiveTwo

namespace RefinedNotions.VertexOrders

variable {X Y : OrderedTriangulation} {α : X.Shape} {β : Y.Shape} {e : X.Tet ≃ Y.Tet}

/-- The two sides of the seams are all sides. -/
def seamSides (h : α.IsGluing β e) (hX : ∀ s, X.partner s = s) (hY : Y.IsClosed) :
    h.Seam ⊕ h.Seam ≃ X.Tet × Fin 4 :=
  Equiv.ofBijective (Sum.elim (fun d => d.1) fun d => h.mate d.1) <| by
    refine ⟨?_, fun s => ?_⟩
    · rintro (d | d) (d' | d') hd
      · exact congrArg Sum.inl (Subtype.ext hd)
      · exact (h.not_isOutgoingSeam_mate d'.2 ((show d.1 = h.mate d'.1 from hd) ▸ d.2)).elim
      · exact (h.not_isOutgoingSeam_mate d.2 ((show h.mate d.1 = d'.1 from hd) ▸ d'.2)).elim
      · refine congrArg Sum.inr (Subtype.ext ?_)
        rw [← h.mate_mate d.1, ← h.mate_mate d'.1]
        exact congrArg h.mate hd
    · rcases Int.units_eq_one_or (X.sideSign s) with h1 | h1
      · exact ⟨.inl ⟨s, hX s, h1, hY _⟩, rfl⟩
      · refine ⟨.inr ⟨h.mate s, hX _, ?_, hY _⟩, h.mate_mate s⟩
        rw [h.sideSign_mate (hY _), h1, neg_neg]

/-- The seams are the faces of the gluing. -/
def seamFace (h : α.IsGluing β e) (hX : ∀ s, X.partner s = s) (hY : Y.IsClosed) :
    h.Seam ≃ Y.Face :=
  Equiv.ofBijective (fun d => Y.face (e d.1.1) d.1.2) <| by
    refine ⟨fun d d' hd => ?_, fun f => ?_⟩
    · rcases eq_or_eq_partner_of_face_eq (s := (e d.1.1, d.1.2)) (t := (e d'.1.1, d'.1.2)) hd with
        h1 | h1
      · exact (Subtype.ext (Prod.ext (e.injective (congrArg Prod.fst h1))
          (congrArg Prod.snd h1 :))).symm
      · rw [← h.e_mate] at h1
        have h2 : d'.1 = h.mate d.1 :=
          Prod.ext (e.injective (congrArg Prod.fst h1)) (congrArg Prod.snd h1 :)
        exact (h.not_isOutgoingSeam_mate d.2 (h2 ▸ d'.2)).elim
    · induction f using Quot.ind with
      | mk s =>
        obtain ⟨d | d, hd⟩ := (seamSides h hX hY).surjective (e.symm s.1, s.2)
        · exact ⟨d, by simp [show d.1 = (e.symm s.1, s.2) from hd]; rfl⟩
        · refine ⟨d, ?_⟩
          have h1 := h.e_mate d.1
          rw [show h.mate d.1 = (e.symm s.1, s.2) from hd, e.apply_symm_apply] at h1
          exact (Quot.sound h1.symm)

/-- The sides of separate tetrahedra are the faces. -/
theorem bijective_face (hX : ∀ s, X.partner s = s) :
    Function.Bijective fun s : X.Tet × Fin 4 => X.face s.1 s.2 := by
  refine ⟨fun s s' hs => ?_, fun f => ?_⟩
  · rcases eq_or_eq_partner_of_face_eq hs with h1 | h1
    exacts [h1.symm, (h1.trans (hX _)).symm]
  · induction f using Quot.ind with
    | mk s => exact ⟨s, rfl⟩

/-- A sum over the faces of separate tetrahedra as one over the seams of a gluing. -/
theorem sum_face (h : α.IsGluing β e) (hX : ∀ s, X.partner s = s) (hY : Y.IsClosed)
    (F : X.Face → ℝ) : ∑ f, F f = ∑ d : h.Seam, (F (X.face d.1.1 d.1.2) +
      F (X.face (h.mate d.1).1 (h.mate d.1).2)) := by
  rw [← (bijective_face hX).sum_comp, ← (seamSides h hX hY).sum_comp, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  rfl

/-- The constraint measure of separate tetrahedra. -/
theorem exists_constraintMeasure_eq_map (hX : ∀ s, X.partner s = s) :
    Function.Surjective X.faceForms ∧ ∃ P : (X.Tet → Fin 3 → ℝ) → X.Face → ℝ,
      MeasurableEmbedding P ∧ X.constraintMeasure = volume.map P ∧
        ∀ y t i, P y (X.face t i) = sideValues (y t) i := by
  have hinj : ∀ {t t' : X.Tet} {i i' : Fin 4}, X.face t i = X.face t' i' → t = t' ∧ i = i' :=
    fun {t t' i i'} h => Prod.ext_iff.1 ((bijective_face hX).1 (a₁ := (t, i)) (a₂ := (t', i')) h)
  let E : (X.Tet × Fin 3) ⊕ X.Tet ≃ X.Face := Equiv.ofBijective
    (Sum.elim (fun p => X.face p.1 (![0, 2, 3] p.2)) fun t => X.face t 1) <| by
      refine ⟨?_, fun f => ?_⟩
      · rintro (⟨t, k⟩ | t) (⟨t', k'⟩ | t') h
        · obtain ⟨rfl, h2⟩ := hinj h
          have : ∀ k k' : Fin 3, (![0, 2, 3] k : Fin 4) = ![0, 2, 3] k' → k = k' := by decide
          rw [this k k' h2]
        · have : ∀ k : Fin 3, (![0, 2, 3] k : Fin 4) ≠ 1 := by decide
          exact (this k (hinj h).2).elim
        · have : ∀ k : Fin 3, (![0, 2, 3] k : Fin 4) ≠ 1 := by decide
          exact (this k' (hinj h).2.symm).elim
        · rw [(hinj h).1]
      · induction f using Quot.ind with
        | mk s =>
          obtain ⟨t, i⟩ := s
          fin_cases i
          exacts [⟨.inl (t, 0), rfl⟩, ⟨.inr t, rfl⟩, ⟨.inl (t, 1), rfl⟩, ⟨.inl (t, 2), rfl⟩]
  let G : (X.Tet × Fin 3 → ℝ) →ₗ[ℝ] X.Tet → ℝ := LinearMap.pi fun t =>
    (LinearMap.proj (t, 0) : (X.Tet × Fin 3 → ℝ) →ₗ[ℝ] ℝ) + LinearMap.proj (t, 1)
  have hE : ∀ t, E.symm (X.face t 0) = .inl (t, 0) ∧ E.symm (X.face t 1) = .inr t ∧
      E.symm (X.face t 2) = .inl (t, 1) ∧ E.symm (X.face t 3) = .inl (t, 2) := fun t => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact E.symm_apply_eq.2 rfl
  obtain ⟨h1, h2, h3⟩ := constraintMeasure_eq_map_freePoint E (Equiv.refl X.Tet) G
    ((-1 : ℝ) • LinearMap.id) (by rw [LinearMap.det_smul]; simp) fun p ℓ t => by
      change Sum.elim p _ (E.symm (X.face t 0)) - Sum.elim p _ (E.symm (X.face t 1)) +
        Sum.elim p _ (E.symm (X.face t 2)) = ℓ t
      rw [(hE t).1, (hE t).2.1, (hE t).2.2.1]
      simp [G]
      ring
  refine ⟨h1, fun y => freePoint X E G (Function.uncurry y), h3.comp
    (MeasurableEquiv.curry X.Tet (Fin 3) ℝ).symm.measurableEmbedding, ?_, fun y t i => ?_⟩
  · rw [h2, ← (WittenVolume.measurePreserving_uncurry (I := X.Tet) (ν := Fin 3)).map_eq,
      Measure.map_map h3.measurable (MeasurableEquiv.measurable _)]
    rfl
  · fin_cases i
    · change Sum.elim _ _ (E.symm (X.face t 0)) = _
      rw [(hE t).1]; rfl
    · change Sum.elim _ _ (E.symm (X.face t 1)) = _
      rw [(hE t).2.1]; rfl
    · change Sum.elim _ _ (E.symm (X.face t 2)) = _
      rw [(hE t).2.2.1]; rfl
    · change Sum.elim _ _ (E.symm (X.face t 3)) = _
      rw [(hE t).2.2.2]; rfl

end RefinedNotions.VertexOrders

end
