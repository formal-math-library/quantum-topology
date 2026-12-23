import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.Transport

/-!
# A closed surface with chosen points as the standard one

A closed oriented surface of genus `g` is diffeomorphic to the standard one with its orientation,
and on a connected surface any finite set of points is carried onto any other of the same size.

## Main results

* `Canon.exists_diffeomorph_standardSurface_image_eq`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open HandlebodyProfile

/-- A closed surface of genus `g` with finitely many chosen points is diffeomorphic, with its
orientation, to the standard surface with as many given points. -/
theorem exists_diffeomorph_standardSurface_image_eq {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    (o : ManifoldOrientation (𝓡 2) M) {g : ℕ} (hM : IsSurfaceOfType g 0 M) {P : Finset M}
    {Q : Finset (Surface g)} (h : P.card = Q.card) :
    ∃ Θ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ M, IsOrientationPreserving (StandardCollar.orientation g) o Θ ∧
      Θ '' (Q : Set (Surface g)) = P := by
  have := hM.connectedSpace
  obtain ⟨e, he⟩ := QuantumRep.exists_diffeomorph_standardSurface_of_isSurfaceOfType o hM
  let p : Fin Q.card → M := fun i => e.symm (Q.equivFin.symm i : Surface g)
  let q : Fin Q.card → M := fun i => (P.equivFin.symm (i.cast h.symm) : M)
  obtain ⟨f, hf, hfo, hpq⟩ := exists_diffeomorph_apply_eq o (P := p) (Q := q)
    (fun i j hij => Q.equivFin.symm.injective (Subtype.ext (e.symm.injective hij)))
    (fun i j hij => Fin.cast_injective _ (P.equivFin.symm.injective (Subtype.ext hij)))
  obtain ⟨φ, rfl⟩ := hf.exists_diffeomorph
  refine ⟨e.symm.trans φ, hfo.comp (he.of_inverse e.contMDiff e.symm.contMDiff e.apply_symm_apply)
    (φ.mdifferentiable (by simp)) (e.symm.mdifferentiable (by simp)), ?_⟩
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    have := hpq (Q.equivFin ⟨x, hx⟩)
    simp only [p, q, Equiv.symm_apply_apply] at this
    rw [Diffeomorph.coe_trans, comp_apply, this]
    exact Finset.mem_coe.2 (Subtype.prop _)
  · refine ⟨(Q.equivFin.symm ((P.equivFin ⟨y, hy⟩).cast h) : Surface g),
      Finset.mem_coe.2 (Subtype.prop _), ?_⟩
    have := hpq ((P.equivFin ⟨y, hy⟩).cast h)
    simp only [p, q, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply] at this
    exact this

end Canon

end
