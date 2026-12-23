/-
Disjoint arcs for finitely many pairs of points of the plane.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.Orientation.Descent
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Disjoint arcs in the plane

Finitely many pairs of points of the plane, all distinct, are the ends of disjoint arcs which miss
a given finite set inside: a diffeomorphism of the plane carries disjoint segments of the real
axis to them.

## Main results

* `SimplyConnectedFour.exists_disjoint_arcs`: the arcs, as segments in coordinates of the whole
  plane with positive Jacobian.
-/

open Set Function Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- A translation of the plane. -/
private def translate (a : ℂ) : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ where
  toEquiv := Equiv.addLeft a
  contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff

/-- A diffeomorphism of the plane preserving an orientation has positive Jacobian. -/
private theorem det_fderiv_pos {Φ : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ}
    (hΦ : ∀ o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ, o.Preserves o Φ) (w : ℂ) :
    0 < (fderiv ℝ Φ w).det := by
  let o : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ)) := (finBasis ℝ ℂ).orientation
  obtain ⟨A, hA, h⟩ := hΦ (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) o) w
  let A' : ℂ ≃ₗ[ℝ] ℂ := A
  have hd := (Manifold.Orientation.PreservesAt.reindex_map_eq_self_iff A' A'.finrank_eq o).1 h
  refine hd.trans_eq ?_
  refine congrArg LinearMap.det (LinearMap.ext fun v => ?_)
  rw [← mfderiv_eq_fderiv]
  exact hA v

/-- **Disjoint arcs.** -/
theorem exists_disjoint_arcs {P : Set ℂ} (hP : P.Finite) {ι : Type*} [Finite ι] {a b : ι → ℂ}
    (hab : Injective (Sum.elim a b)) :
    ∃ ψ : ι → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ,
      (∀ i, ψ i (-1) = a i) ∧ (∀ i, ψ i 1 = b i) ∧ (∀ i w, 0 < (fderiv ℝ (ψ i) w).det) ∧
      (∀ i (t : ℝ), t ∈ Icc (-1) 1 → ψ i t ∈ P → t = -1 ∨ t = 1) ∧
      ∀ i j (s t : ℝ), s ∈ Icc (-1) 1 → t ∈ Icc (-1) 1 → ψ i s = ψ j t → i = j := by
  classical
  cases nonempty_fintype ι
  let n : ι → ℤ := fun i => (Fintype.equivFin ι i : ℕ)
  have hn : Injective n := fun i j h =>
    (Fintype.equivFin ι).injective (Fin.ext (Int.ofNat.inj h))
  let c : ι → ℂ := fun i => ((4 * n i : ℤ) : ℂ)
  let P' := P \ range (Sum.elim a b)
  have : Finite P' := (hP.sdiff).to_subtype
  obtain ⟨k, e⟩ := Finite.exists_equiv_fin P'
  let e := e.some
  let y : ι ⊕ ι ⊕ P' → ℂ := Sum.elim a (Sum.elim b Subtype.val)
  let x : ι ⊕ ι ⊕ P' → ℂ := Sum.elim (fun i => c i + -1)
    (Sum.elim (fun i => c i + 1) fun p => ((e p : ℕ) + 1 : ℝ) * Complex.I)
  -- points of the segments
  have hseg : ∀ i j (s t : ℝ), s ∈ Icc (-1) 1 → t ∈ Icc (-1) 1 → c i + s = c j + t →
      i = j ∧ s = t := by
    intro i j s t hs ht h
    have h' : ((4 * n i : ℤ) : ℝ) + s = ((4 * n j : ℤ) : ℝ) + t := by
      simpa [c] using congrArg Complex.re h
    have hij : n i = n j := by
      have h1 : ((4 * (n i - n j) : ℤ) : ℝ) = t - s := by push_cast at h' ⊢; linarith
      have h2 : |((4 * (n i - n j) : ℤ) : ℝ)| < 3 := by
        rw [h1, abs_lt]
        constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      rw [← Int.cast_abs] at h2
      have h3 : |4 * (n i - n j)| < 3 := by exact_mod_cast h2
      rw [abs_lt] at h3
      omega
    exact ⟨hn hij, by rw [hij] at h'; linarith⟩
  have hoff : ∀ i (s : ℝ) (p : P'), c i + s ≠ ((e p : ℕ) + 1 : ℝ) * Complex.I := fun i s p h => by
    have h' := congrArg Complex.im h
    simp [c] at h'
    linarith [Nat.cast_nonneg (α := ℝ) (e p : ℕ)]
  have e1 : ((-1 : ℝ) : ℂ) = -1 := by simp
  have e2 : ((1 : ℝ) : ℂ) = 1 := by simp
  have hy : Injective y := by
    refine Injective.sumElim (fun i j h => ?_) (Injective.sumElim (fun i j h => ?_)
      Subtype.val_injective fun i p h => p.2.2 ⟨Sum.inr i, h⟩) fun i q h => ?_
    · exact Sum.inl_injective (hab (a₁ := Sum.inl i) (a₂ := Sum.inl j) h)
    · exact Sum.inr_injective (hab (a₁ := Sum.inr i) (a₂ := Sum.inr j) h)
    · rcases q with j | p
      · exact Sum.inl_ne_inr (hab (a₁ := Sum.inl i) (a₂ := Sum.inr j) h)
      · exact p.2.2 ⟨Sum.inl i, h⟩
  have hx : Injective x := by
    have hm : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    refine Injective.sumElim (fun i j h => ?_) (Injective.sumElim (fun i j h => ?_)
      (fun p q h => ?_) fun i p h => hoff i 1 p (by rw [e2]; exact h)) fun i q h => ?_
    · exact (hseg i j _ _ hm hm (by rw [e1]; exact h)).1
    · exact (hseg i j _ _ h1 h1 (by rw [e2]; exact h)).1
    · have h' := congrArg Complex.im h
      simp at h'
      exact e.injective (Fin.ext (by exact_mod_cast h'))
    · rcases q with j | p
      · exact absurd (hseg i j _ _ hm h1 (by rw [e1, e2]; exact h)).2 (by norm_num)
      · exact hoff i (-1) p (by rw [e1]; exact h)
  obtain ⟨Φ, hΦ, hΦo, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq (I := 𝓘(ℝ, ℂ)) (M := ℂ)
    (by rw [Complex.finrank_real_complex]; norm_num)
    (fun _ => BoundarylessManifold.isInteriorPoint) hx hy
  refine ⟨fun i => (translate (c i)).trans Φ, fun i => hΦ (Sum.inl i),
    fun i => hΦ (Sum.inr (Sum.inl i)), fun i w => ?_, fun i t ht h => ?_,
    fun i j s t hs ht h => (hseg i j s t hs ht (Φ.injective h)).1⟩
  · show 0 < (fderiv ℝ (fun v => Φ (c i + v)) w).det
    rw [fderiv_comp_add_left]
    exact det_fderiv_pos hΦo _
  · have h' : Φ (c i + t) ∈ P := h
    by_cases hr : Φ (c i + t) ∈ range (Sum.elim a b)
    · obtain ⟨j | j, hj⟩ := hr
      · exact Or.inl (hseg i j t (-1) ht ⟨le_rfl, by norm_num⟩ (by
          rw [e1]
          exact Φ.injective (hj.symm.trans (hΦ (Sum.inl j)).symm))).2
      · exact Or.inr (hseg i j t 1 ht ⟨by norm_num, le_rfl⟩ (by
          rw [e2]
          exact Φ.injective (hj.symm.trans (hΦ (Sum.inr (Sum.inl j))).symm))).2
    · exact absurd (Φ.injective (hΦ (Sum.inr (Sum.inr ⟨_, h', hr⟩))).symm) (hoff i t _)

end SimplyConnectedFour
