/-
The seams of a gluing along given pairs of faces.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Gluing

/-!
# Gluing along given pairs of faces

A gluing identifies pairs of boundary faces of what is glued, one outgoing and the other incoming.
If the pairs are given in some order, the differences of the values of a function at the two faces
of each pair are its differences at the seams up to order and signs.

## Main definitions

* `QuantumTeichmuller.OrderedTriangulation.Shape.IsGluing.IsSeamPairing`

## Main results

* `QuantumTeichmuller.OrderedTriangulation.Shape.IsGluing.IsSeamPairing.exists_measurePreserving`
-/

noncomputable section

open MeasureTheory

namespace QuantumTeichmuller.OrderedTriangulation.Shape.IsGluing

variable {X Y : OrderedTriangulation} {α : X.Shape} {β : Y.Shape} {e : X.Tet ≃ Y.Tet}
  (h : α.IsGluing β e) {m : Type}

/-- The pairs of faces `p i`, `q i` are those that the gluing identifies, each of them once. -/
structure IsSeamPairing (p q : m → X.BoundaryFace) : Prop where
  mate_eq (i : m) : h.mate (p i).1 = (q i).1
  injective : Function.Injective p
  ne (i j : m) : p i ≠ q j
  cases (s : X.BoundaryFace) : (∃ r, h.boundaryFace r = s) ∨ (∃ i, p i = s) ∨ ∃ i, q i = s

namespace IsSeamPairing

variable {h} {p q : m → X.BoundaryFace} (hpq : h.IsSeamPairing p q)
include hpq

theorem partner_ne (i : m) : Y.partner (e (p i).1.1, (p i).1.2) ≠ (e (p i).1.1, (p i).1.2) :=
  fun hi => hpq.ne i i (Subtype.ext ((Prod.ext (by simp [mate, hi]) (by simp [mate, hi]) :
    h.mate (p i).1 = (p i).1).symm.trans (hpq.mate_eq i)))

/-- The outgoing face of each pair. -/
theorem exists_seam (i : m) : ∃ d : h.Seam,
    (X.sideSign (p i).1 = 1 ∧ h.seamSource d = p i ∧ h.seamTarget d = q i) ∨
      (X.sideSign (p i).1 = -1 ∧ h.seamSource d = q i ∧ h.seamTarget d = p i) := by
  have hne := hpq.partner_ne i
  rcases Int.units_eq_one_or (X.sideSign (p i).1) with h1 | h1
  · exact ⟨⟨(p i).1, (p i).2, h1, hne⟩, .inl ⟨h1, rfl, Subtype.ext (hpq.mate_eq i)⟩⟩
  · refine ⟨⟨(q i).1, (q i).2, ?_, ?_⟩, .inr ⟨h1, rfl, Subtype.ext ?_⟩⟩
    · rw [← hpq.mate_eq, h.sideSign_mate hne, h1, neg_neg]
    · rw [← hpq.mate_eq, h.e_mate, Y.partner_involutive]
      exact hne.symm
    · exact (congrArg h.mate (hpq.mate_eq i).symm).trans (h.mate_mate _)

/-- **The differences at the pairs** of faces are those at the seams, up to order and signs. -/
theorem exists_measurePreserving [Fintype m] : ∃ M : (m → ℝ) →L[ℝ] h.Seam → ℝ,
    MeasurePreserving M ∧ ∀ (x : X.BoundaryFace → ℝ) (v : m → ℝ),
      (∀ d, x (h.seamSource d) - x (h.seamTarget d) = M v d) → ∀ i, x (p i) - x (q i) = v i := by
  choose σ hσ using hpq.exists_seam
  have hinj : Function.Injective σ := fun i j hij => by
    have h1 := congrArg h.seamSource hij
    rcases hσ i with ⟨-, h2, h2'⟩ | ⟨-, h2, h2'⟩ <;> rcases hσ j with ⟨-, h3, h3'⟩ | ⟨-, h3, h3'⟩
    · exact hpq.injective (h2.symm.trans (h1.trans h3))
    · exact absurd (h2.symm.trans (h1.trans h3)) (hpq.ne i j)
    · exact absurd (h3.symm.trans (h1.symm.trans h2)) (hpq.ne j i)
    · exact hpq.injective (h2'.symm.trans ((congrArg h.seamTarget hij).trans h3'))
  have hsource : ∀ d d' : h.Seam, h.seamSource d = h.seamSource d' → d = d' := fun d d' hd =>
    Subtype.ext (congrArg Subtype.val hd :)
  have hsurj : Function.Surjective σ := fun d => by
    rcases hpq.cases (h.seamSource d) with ⟨r, hr⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
    · refine absurd ?_ d.2.2.2
      have h1 : d.1 = (e.symm r.1.1, r.1.2) := (congrArg Subtype.val hr).symm
      rw [h1]
      simp [r.2]
    · refine ⟨i, hsource _ _ ?_⟩
      rcases hσ i with ⟨-, h2, -⟩ | ⟨h2, -, -⟩
      · exact h2.trans hi
      · rw [hi] at h2
        exact absurd (h2.symm.trans d.2.2.1) (by decide)
    · refine ⟨i, hsource _ _ ?_⟩
      rcases hσ i with ⟨h2, -, -⟩ | ⟨-, h2, -⟩
      · have h3 := h.sideSign_mate (hpq.partner_ne i)
        rw [hpq.mate_eq, hi, h2] at h3
        exact absurd (h3.symm.trans d.2.2.1) (by decide)
      · exact h2.trans hi
  let E : m ≃ h.Seam := Equiv.ofBijective σ ⟨hinj, hsurj⟩
  let ε : m → ℝ := fun i => ((X.sideSign (p i).1 : ℤ) : ℝ)
  let M : (m → ℝ) →L[ℝ] h.Seam → ℝ := ContinuousLinearMap.pi fun d =>
    ε (E.symm d) • ContinuousLinearMap.proj (R := ℝ) (E.symm d)
  have hM : ∀ v i, M v (σ i) = ε i * v i := fun v i => by
    change ε (E.symm (E i)) * v (E.symm (E i)) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨M, ?_, fun x v hx i => ?_⟩
  · have h1 : ∀ i, MeasurePreserving (fun t : ℝ => ε i * t) volume volume := fun i => by
      rcases Int.units_eq_one_or (X.sideSign (p i).1) with h1 | h1
      · simpa [ε, h1, Function.id_def] using MeasurePreserving.id (volume : Measure ℝ)
      · simpa [ε, h1] using Measure.measurePreserving_neg (volume : Measure ℝ)
    have h2 := (volume_measurePreserving_piCongrLeft (fun _ : h.Seam => ℝ) E).comp
      (volume_preserving_pi h1)
    have h3 : ⇑M = MeasurableEquiv.piCongrLeft (fun _ => ℝ) E ∘ fun v i => ε i * v i := by
      funext v d
      obtain ⟨i, rfl⟩ := E.surjective d
      rw [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
      exact hM v i
    rw [h3]
    exact h2
  · have h1 := hx (σ i)
    rw [hM] at h1
    rcases hσ i with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ <;> rw [h3, h4] at h1 <;>
      simp only [ε, h2, Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg,
        neg_mul] at h1
    · exact h1
    · linarith

end IsSeamPairing

end QuantumTeichmuller.OrderedTriangulation.Shape.IsGluing

end
