/-
Shear-bend parameters of an equivariant cusp map along all triangulations of a Farey set.
-/
import Canon.Hyperbolic.EnhancedHom
import Canon.Lemmas.QuantumTeichmuller.Shadow.ShearFlip

/-!
# Shear-bend parameters of an equivariant cusp map

An injective map `z` of the cusps to `ℂ ∪ {∞}` with cross-ratios invariant under the group, in
particular one equivariant for a homomorphism to `PSL(2, ℂ)`, gives every ideal triangulation on
the Farey set one parameter for each inner edge.  These parameters do not vanish, follow
re-indexings and change by the coordinate change at `q = 1` along diagonal exchanges: they are
the numbers needed by a representation of the polynomial core.

## Main results

* `Hyperbolic.shearBendRatio_pslBoundary`: invariance of the cross-ratio.
* `FareySet.IdealTriangulation.exists_squareRatio_family`: the parameters along every
  triangulation.
-/

open Hyperbolic Matrix
open scoped MatrixGroups

namespace Hyperbolic

/-- The cross-ratio is invariant under `PSL(2, ℂ)` acting on `ℂ ∪ {∞}`. -/
theorem shearBendRatio_pslBoundary (γ : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (zm zp zl zr : OnePoint ℂ) :
    shearBendRatio (pslBoundary γ zm) (pslBoundary γ zp) (pslBoundary γ zl) (pslBoundary γ zr) =
      shearBendRatio zm zp zl zr := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective γ
  exact crossRatio_smul g zm zp zl zr

/-- A cusp map equivariant for a homomorphism to `PSL(2, ℂ)` has invariant cross-ratios. -/
theorem shearBendRatio_smul_of_equivariant {G C : Type*} [Group G] [MulAction G C]
    {r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} {z : C → OnePoint ℂ}
    (hz : ∀ g c, z (g • c) = pslBoundary (r g) (z c)) (g : G) (a b c d : C) :
    shearBendRatio (z (g • a)) (z (g • b)) (z (g • c)) (z (g • d)) =
      shearBendRatio (z a) (z b) (z c) (z d) := by
  rw [hz, hz, hz, hz, shearBendRatio_pslBoundary]

end Hyperbolic

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- Re-indexing does not change the lifted squares. -/
theorem isLiftedSquare_reindex_iff (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι)
    (v₁ v₂ v₃ v₄ : C) :
    (T.reindex α).IsLiftedSquare v₁ v₂ v₃ v₄ ↔ T.IsLiftedSquare v₁ v₂ v₃ v₄ := by
  have he : ∀ a b : C, (T.reindex α).IsEdge s(a, b) ↔ T.IsEdge s(a, b) := fun a b => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 h
      exact T.isEdge_of_label_eq_some ((label_reindex_eq_some_iff T α _ _).1 hj)
    · obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 h
      exact (T.reindex α).isEdge_of_label_eq_some
        ((label_reindex_eq_some_iff T α _ (α.symm j)).2 (by rwa [Equiv.apply_symm_apply]))
  simp only [IsLiftedSquare, he]

variable {z : C → OnePoint ℂ}

/-- **The parameters of a cusp map along every triangulation.** -/
theorem exists_squareRatio_family
    (hinv : ∀ (g : G) (a b c d : C),
      shearBendRatio (z (g • a)) (z (g • b)) (z (g • c)) (z (g • d)) =
        shearBendRatio (z a) (z b) (z c) (z d))
    (hz : Function.Injective z) :
    ∃ X : IdealTriangulation G p cusp ι → ι → ℂ,
      (∀ (T : IdealTriangulation G p cusp ι) (h : ι) (v₁ v₂ v₃ v₄ : C),
        T.IsLiftedSquare v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some h →
          X T h = shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃)) ∧
      (∀ (T : IdealTriangulation G p cusp ι) (h : ι), T.IsInnerEdge h → X T h ≠ 0) ∧
      (∀ (T T' : IdealTriangulation G p cusp ι) (i : ι), T.IsFlip T' i →
        1 + X T i ≠ 0 ∧ X T' i = (X T i)⁻¹ ∧ ∀ h, T.IsInnerEdge h → h ≠ i →
          X T' h * (1 + (X T i)⁻¹) ^ T.cornerCount i h =
            X T h * (1 + X T i) ^ T.cornerCount h i) ∧
      ∀ (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (h : ι),
        (T.reindex α).IsInnerEdge h → X (T.reindex α) h = X T (α h) := by
  classical
  let X : IdealTriangulation G p cusp ι → ι → ℂ := fun T h =>
    if hh : T.IsInnerEdge h then (T.existsUnique_squareRatio hinv hh).exists.choose else 0
  have hX : ∀ (T : IdealTriangulation G p cusp ι) (h : ι) (v₁ v₂ v₃ v₄ : C),
      T.IsLiftedSquare v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some h →
        X T h = shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃) := by
    intro T h v₁ v₂ v₃ v₄ hq hl
    have := T.isFareyAction
    have hh : T.IsInnerEdge h := by
      intro a b hab
      obtain ⟨f1, f2⟩ := hq.sbtw_faces
      obtain ⟨g, ⟨g1, g2⟩ | ⟨g1, g2⟩⟩ := T.exists_smul_eq_mk hl hab
      · rw [← g1, ← g2]
        exact ⟨g • v₃, (sbtw_smul_iff g).2 f1⟩
      · rw [← g1, ← g2]
        exact ⟨g • v₁, (sbtw_smul_iff g).2 f2⟩
    simp only [X, dif_pos hh]
    exact (T.existsUnique_squareRatio hinv hh).exists.choose_spec v₁ v₂ v₃ v₄ hq hl
  have hz' : ∀ (T : IdealTriangulation G p cusp ι) (a b : C), T.IsEdge s(a, b) → z a ≠ z b :=
    fun _ _ _ h e => h.ne (hz e)
  refine ⟨X, hX, fun T h hh => ?_, fun T T' i hf => ?_, fun T α h hh => ?_⟩
  · obtain ⟨s, hs⟩ := T.exists_label_eq h
    induction s using Sym2.ind with
    | _ a c =>
      obtain ⟨d, b, hq⟩ := hh.exists_isLiftedSquare hs
      obtain ⟨-, -, e12, e23, e34, e41, -⟩ := id hq
      rw [hX T h _ _ _ _ hq hs]
      exact crossRatio_ne_zero (hz' T _ _ e41).symm (hz' T _ _ e12) (hz' T _ _ e34)
        (hz' T _ _ e23).symm
  · exact ⟨hf.one_add_squareRatio_ne_zero (hz' T) (hz' T') (hX T),
      hf.squareRatio_self (hX T) (hX T'),
      fun h hh hne => hf.squareRatio_of_ne (hz' T) (hz' T') (hX T) (hX T') hne hh⟩
  · obtain ⟨s, hs⟩ := T.exists_label_eq (α h)
    induction s using Sym2.ind with
    | _ a c =>
      obtain ⟨d, b, hq⟩ := ((isInnerEdge_reindex_iff T α h).1 hh).exists_isLiftedSquare hs
      rw [hX _ h _ _ _ _ ((isLiftedSquare_reindex_iff T α _ _ _ _).2 hq)
        ((label_reindex_eq_some_iff T α _ h).2 hs), hX T (α h) _ _ _ _ hq hs]

end IdealTriangulation

end FareySet
