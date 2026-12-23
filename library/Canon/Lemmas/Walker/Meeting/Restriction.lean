/-
The differential of a restriction of SU(2)-representations, in the frame of a free basis.
-/
import Canon.Lemmas.Walker.Meeting.Differential

/-!
# Restriction of representations of a free group

A homomorphism of groups induces a map of classes of `SU(2)`-representations, the restriction.  If
the group that is restricted from is free, a basis gives a frame of crossed homomorphisms, and in
this frame the differential of the restriction is composition with the homomorphism.

## Main results

* `ComparisonTheorems.Walker.exists_basisFrame`: the frame of a free basis.
* `ComparisonTheorems.Walker.isFramePair_comp`: the differential of the restriction.
-/

open Matrix Casson Casson.HeegaardSign SU2Rep Casson.IsCassonOrientation
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {g k n : ℕ} {Γ G : Type*} [Group Γ] [Group G]

/-- Crossed homomorphisms of a free group with prescribed coordinates on a basis. -/
theorem exists_basisFrame (c : FreeGroupBasis (Fin g) G) (σ : G →* specialUnitaryGroup (Fin 2) ℂ) :
    ∃ f : Fin g × Fin 3 → G → Matrix (Fin 2) (Fin 2) ℂ, (∀ p, f p ∈ cocycles σ) ∧
      ∀ p i, f p (c i) = su2Family (Fin g) (Pi.single p 1) i := by
  refine ⟨fun p => freeCocycle (σ.comp c.repr.symm.toMonoidHom) (su2Family _ (Pi.single p 1)) ∘
    c.repr, fun p => ⟨fun γ => freeCocycle_mem_su2 _ (su2Family_mem _) _, fun γ δ => ?_⟩,
    fun p i => ?_⟩
  · simp [freeCocycle_mul]
  · simp [freeCocycle_of]

/-- The differential of the restriction along a homomorphism `j`, in the frame of a free basis. -/
theorem isFramePair_comp [HasTraceCharts G k] [HasTraceCharts Γ n] (hG : HasTangentCharts G k)
    (hΓ : HasTangentCharts Γ n) (c : FreeGroupBasis (Fin g) G) (j : Γ →* G)
    {r : irreducibleLocus G → irreducibleLocus Γ}
    (hr : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G), (r ⟨_, hσ⟩).1 = RepSpace.mk (σ.comp j))
    {σ : G →* specialUnitaryGroup (Fin 2) ℂ} (hσ : RepSpace.mk σ ∈ irreducibleLocus G)
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ)
    (hσρ : σ.comp j = ρ) {f : Fin g × Fin 3 → G → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : ∀ p, f p ∈ cocycles σ) (hfc : ∀ p i, f p (c i) = su2Family (Fin g) (Pi.single p 1) i) :
    IsFramePair (k := k) (n := n) c r hσ hρ f (fun p => f p ∘ j)
      (Matrix.of fun p l => sideCoords c (orbitCocycle σ l) p) := by
  subst hσρ
  have h1 : (Matrix.of fun s p => sideCoords c (f p) s) = 1 := by
    ext s p
    refine (congrArg (su2CoordLin s.2) (hfc p s.1)).trans ((su2CoordLin_su2Family _ _ _).trans ?_)
    rw [Matrix.one_apply, Pi.single_apply]
  obtain ⟨L, hL, h⟩ := exists_isFramePair hG hΓ c (φ := fun σ => σ.comp j)
    (fun γ => ⟨1, fun _ => j γ, fun x => x 0, contDiff_apply _ _ _, fun _ => rfl⟩)
    (fun _ _ => rfl) hr hσ hρ
  have hLf : ∀ p, L (f p) = f p ∘ j := fun p => by
    obtain ⟨τ, h0, -, hτ⟩ := exists_curve_hasVelocity c (hf p)
    rw [← (hL τ _ h0 hτ).familyVelocity_eq]
    exact HasVelocity.familyVelocity_eq fun γ => hτ (j γ)
  have h2 := h f (Matrix.of fun p l => sideCoords c (orbitCocycle σ l) p) hf (fun l => ?_)
    (by rw [h1, det_one]; exact one_pos)
  · simpa only [hLf] using h2
  have ho : orbitCocycle σ l ∈ cocycles σ := by
    simpa using coboundaries_le_cocycles σ (sum_smul_orbitCocycle_mem σ (Pi.single l 1))
  obtain ⟨ξ, hξ⟩ := exists_eq_sum_smul c hf (by rw [h1, det_one]; exact one_ne_zero) ho
  have h3 : sideCoords c (orbitCocycle σ l) = ξ := by
    refine Eq.trans ?_ (one_mulVec ξ)
    rw [hξ, map_sum, ← h1]
    funext s
    simp [mulVec, dotProduct, mul_comm]
  simp only [of_apply, h3]
  exact hξ.symm

end ComparisonTheorems.Walker

end
