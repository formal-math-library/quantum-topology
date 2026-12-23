/-
Frames of crossed homomorphisms from the letters of a free group.
-/
import Canon.Lemmas.Walker.Meeting.Differential

/-!
# The frame of the letters

Representations of a free group in `SU(2)` near a given one have the coordinates of their letters in
a chart of `SU(2)` as parameters.  The derivatives in these parameters are a positive frame of
crossed homomorphisms, and a map of representations that commutes with conjugation sends them to the
derivatives of the moved representations.

## Main results

* `ComparisonTheorems.Walker.hasVelocity_line`: the velocity of a family along a line of parameters.
* `ComparisonTheorems.Walker.eventually_exists_orbitCocycle`: the derivatives in the parameters are a
  positive frame, which contains the velocities of conjugation.
* `ComparisonTheorems.Walker.sum_smul_familyVelocity_map`: a map of representations that commutes with
  conjugation keeps the coordinates of the velocities of conjugation.
* `ComparisonTheorems.Walker.isFramePair_familyVelocity`: the differential of the map of classes in this
  frame.
-/

open Filter Matrix Casson.IsCassonOrientation SU2Rep Topology
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

variable {g k n : ℕ} {Γ G : Type*} [Group Γ] [Group G]
  {φ : (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}

/-- The velocity of a family of representations along a line of parameters. -/
theorem hasVelocity_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : E → Γ →* specialUnitaryGroup (Fin 2) ℂ} {y : E}
    (hσ : ∀ δ p q, DifferentiableAt ℝ (fun z => (σ z δ).1 p q) y) (v : E) :
    HasVelocity (fun t : ℝ => σ (y + t • v)) (familyVelocity σ y v) := by
  have h1 : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have h0 : y + (0 : ℝ) • v = y := by simp
  have h2 := hasVelocity_of_hasDerivAt (ρ := fun t : ℝ => σ (y + t • v))
    (D := fun δ => Matrix.of fun p q => fderiv ℝ (fun z => (σ z δ).1 p q) y v) fun δ p q => by
      have h3 : HasFDerivAt (fun z => (σ z δ).1 p q) (fderiv ℝ (fun z => (σ z δ).1 p q) y)
          ((fun t : ℝ => y + t • v) 0) := by
        simpa only [h0] using (hσ δ p q).hasFDerivAt
      exact h3.comp_hasDerivAt (0 : ℝ) h1
  simp only [h0] at h2
  exact h2

/-- The entries of the representations of a free group depend smoothly on the parameters of the
letters. -/
theorem contDiff_lift_genFamily (x : FreeGroupBasis (Fin g) G)
    (u : Fin g → specialUnitaryGroup (Fin 2) ℂ) (δ : G) (p q : Fin 2) :
    ContDiff ℝ ∞ fun ξ => (x.lift (genFamily u ξ) δ).1 p q :=
  contDiff_wordFamily u (x.repr δ) p q

/-- At the given representation the parameters are the coordinates of the velocities of the
letters. -/
theorem sideCoords_familyVelocity_zero (x : FreeGroupBasis (Fin g) G)
    (u : Fin g → specialUnitaryGroup (Fin 2) ℂ) (v : Fin g × Fin 3 → ℝ) :
    sideCoords x (familyVelocity (fun ξ => x.lift (genFamily u ξ)) 0 v) = v := by
  have h1 := hasVelocity_line (σ := fun ξ => x.lift (genFamily u ξ)) (y := 0)
    (fun δ p q => (contDiff_lift_genFamily x u δ p q).contDiffAt.differentiableAt (by simp)) v
  have h2 : ∀ i, familyVelocity (fun ξ => x.lift (genFamily u ξ)) 0 v (x i) =
      su2Mat (v (i, 0)) (v (i, 1)) (v (i, 2)) := by
    intro i
    have h3 : ∀ t : ℝ, (x.lift (genFamily u (0 + t • v)) (x i)).1 *
        (x.lift (genFamily u (0 + (0 : ℝ) • v)) (x i))⁻¹.1 =
          (su2Curve (fun l => v (i, l)) t).1 := by
      intro t
      have h4 : (fun l => (t • v) (i, l)) = t • fun l => v (i, l) := rfl
      have h5 : ∀ w : Fin g → specialUnitaryGroup (Fin 2) ℂ, x.lift w (x i) = w i := fun w =>
        congrFun (x.lift.symm_apply_apply w) i
      rw [zero_add, zero_smul, zero_add, h5, h5, genFamily_zero]
      exact congrArg Subtype.val (by rw [genFamily, h4, su2Curve_smul, mul_inv_cancel_right] :
        genFamily u (t • v) i * (u i)⁻¹ = su2Curve (fun l => v (i, l)) t)
    ext p q
    exact (h1 (x i) p q).unique
      ((hasDerivAt_su2Curve (fun l => v (i, l)) p q).congr_of_eventuallyEq
        (Eventually.of_forall fun t => congrFun (congrFun (h3 t) p) q))
  funext ⟨i, l⟩
  exact (congrArg (su2CoordLin l) (h2 i)).trans (su2CoordLin_su2Mat (fun l => v (i, l)) l)

/-- The velocities of conjugation are crossed homomorphisms. -/
theorem orbitCocycle_mem_cocycles (σ : G →* specialUnitaryGroup (Fin 2) ℂ) (l : Fin 3) :
    orbitCocycle σ l ∈ cocycles σ := by
  simpa [Pi.single_apply] using
    coboundaries_le_cocycles σ (Casson.sum_smul_orbitCocycle_mem σ (Pi.single l 1))

/-- **The frame of the letters.**  Near the given representation the derivatives in the parameters
of the letters are a positive frame, and the velocities of conjugation are combinations of them. -/
theorem eventually_exists_orbitCocycle (x : FreeGroupBasis (Fin g) G)
    (u : Fin g → specialUnitaryGroup (Fin 2) ℂ) :
    ∀ᶠ ξ in 𝓝 (0 : Fin g × Fin 3 → ℝ),
      0 < (Matrix.of fun s p => sideCoords x
        (familyVelocity (fun ξ => x.lift (genFamily u ξ)) ξ (Pi.single p 1)) s).det ∧
      ∃ K : Matrix (Fin g × Fin 3) (Fin 3) ℝ, ∀ l,
        ∑ p, K p l • familyVelocity (fun ξ => x.lift (genFamily u ξ)) ξ (Pi.single p 1) =
          orbitCocycle (x.lift (genFamily u ξ)) l := by
  have hs := contDiff_lift_genFamily x u
  have hc : Continuous fun ξ => (Matrix.of fun s p => sideCoords x
      (familyVelocity (fun ξ => x.lift (genFamily u ξ)) ξ (Pi.single p 1)) s).det := by
    refine Continuous.matrix_det (continuous_matrix fun s p => ?_)
    refine (su2CoordLin s.2).continuous_of_finiteDimensional.comp (Continuous.mul
      (continuous_matrix fun i j => ((hs (x s.1) i j).continuous_fderiv (by simp)).clm_apply
        continuous_const) (continuous_matrix fun i j => ?_))
    simp only [← map_inv]
    exact (hs (x s.1)⁻¹ i j).continuous
  have h0 : (Matrix.of fun s p => sideCoords x
      (familyVelocity (fun ξ => x.lift (genFamily u ξ)) 0 (Pi.single p 1)) s) = 1 := by
    ext s p
    rw [of_apply, sideCoords_familyVelocity_zero, Pi.single_apply, Matrix.one_apply]
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (a := 0)
    (by simp only [h0, det_one, one_pos]))] with ξ hξ
  refine ⟨hξ, ?_⟩
  choose K hK using fun l => exists_eq_sum_smul x (fun p => familyVelocity_mem_cocycles
    (fun δ i j => (hs δ i j).contDiffAt.differentiableAt (by simp)) (Pi.single p 1)) hξ.ne'
    (orbitCocycle_mem_cocycles (x.lift (genFamily u ξ)) l)
  exact ⟨Matrix.of fun p l => K l p, fun l => (hK l).symm⟩

/-- A map of representations that is smooth in the matrix entries sends the family of the letters to
a smooth family. -/
theorem contDiff_map_lift_genFamily
    (hφ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G) (F : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ σ, F (fun i p q => (σ (δ i)).1 p q) = fun p q => (φ σ γ).1 p q)
    (x : FreeGroupBasis (Fin g) G) (u : Fin g → specialUnitaryGroup (Fin 2) ℂ) (γ : Γ)
    (p q : Fin 2) : ContDiff ℝ ∞ fun ξ => (φ (x.lift (genFamily u ξ)) γ).1 p q := by
  obtain ⟨k, δ, F, hF, h⟩ := hφ γ
  have h1 : ContDiff ℝ ∞ fun ξ => F fun i p q => (x.lift (genFamily u ξ) (δ i)).1 p q :=
    hF.comp (contDiff_pi.2 fun i => contDiff_pi.2 fun p => contDiff_pi.2 fun q =>
      contDiff_lift_genFamily x u (δ i) p q)
  simp only [h] at h1
  exact contDiff_pi.1 (contDiff_pi.1 h1 p) q

/-- The derivative of a map of representations sends the frame of the letters to the derivatives of
the moved representations. -/
theorem map_familyVelocity
    (hφ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G) (F : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ σ, F (fun i p q => (σ (δ i)).1 p q) = fun p q => (φ σ γ).1 p q)
    (x : FreeGroupBasis (Fin g) G) (u : Fin g → specialUnitaryGroup (Fin 2) ℂ)
    (ξ v : Fin g × Fin 3 → ℝ)
    {L : (G → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hL : ∀ τ X, τ 0 = x.lift (genFamily u ξ) → HasVelocity τ X →
      HasVelocity (fun t => φ (τ t)) (L X)) :
    L (familyVelocity (fun ξ => x.lift (genFamily u ξ)) ξ v) =
      familyVelocity (fun ξ => φ (x.lift (genFamily u ξ))) ξ v := by
  have h1 := hL (fun t : ℝ => x.lift (genFamily u (ξ + t • v))) _ (by simp)
    (hasVelocity_line (σ := fun ξ => x.lift (genFamily u ξ)) (fun δ p q =>
      (contDiff_lift_genFamily x u δ p q).contDiffAt.differentiableAt (by simp)) v)
  have h2 := hasVelocity_line (σ := fun ξ => φ (x.lift (genFamily u ξ))) (y := ξ) (fun δ p q =>
    (contDiff_map_lift_genFamily hφ x u δ p q).contDiffAt.differentiableAt (by simp)) v
  exact h1.familyVelocity_eq.symm.trans h2.familyVelocity_eq

/-- A map of representations that commutes with conjugation keeps the coordinates of the velocities
of conjugation. -/
theorem sum_smul_familyVelocity_map
    (hφ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G) (F : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ σ, F (fun i p q => (σ (δ i)).1 p q) = fun p q => (φ σ γ).1 p q)
    (hconj : ∀ u σ, φ (SU2Rep.conj u σ) = SU2Rep.conj u (φ σ))
    (x : FreeGroupBasis (Fin g) G) (u : Fin g → specialUnitaryGroup (Fin 2) ℂ)
    {ξ : Fin g × Fin 3 → ℝ} {K : Matrix (Fin g × Fin 3) (Fin 3) ℝ} {l : Fin 3}
    (hK : ∑ p, K p l • familyVelocity (fun ξ => x.lift (genFamily u ξ)) ξ (Pi.single p 1) =
      orbitCocycle (x.lift (genFamily u ξ)) l) :
    ∑ p, K p l • familyVelocity (fun ξ => φ (x.lift (genFamily u ξ))) ξ (Pi.single p 1) =
      orbitCocycle (φ (x.lift (genFamily u ξ))) l := by
  obtain ⟨L, hL⟩ := exists_velocityMap hφ (x.lift (genFamily u ξ))
  have h0 : SU2Rep.conj (su2Curve (Pi.single l 1) 0) (x.lift (genFamily u ξ)) =
      x.lift (genFamily u ξ) := by
    ext1 γ
    simp [SU2Rep.conj, su2Curve_zero]
  have h1 := hL _ _ h0 (hasVelocity_conj_su2Curve _ l)
  simp only [hconj] at h1
  rw [← (hasVelocity_conj_su2Curve (φ _) l).familyVelocity_eq, h1.familyVelocity_eq, ← hK, map_sum]
  simp only [map_smul, map_familyVelocity hφ x u ξ _ hL]

/-- **The differential of a map of classes in the frame of the letters.** -/
theorem isFramePair_familyVelocity [HasTraceCharts G k] [HasTraceCharts Γ n]
    (hG : HasTangentCharts G k) (hΓ : HasTangentCharts Γ n)
    (hφ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G) (F : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ σ, F (fun i p q => (σ (δ i)).1 p q) = fun p q => (φ σ γ).1 p q)
    (hconj : ∀ u σ, φ (SU2Rep.conj u σ) = SU2Rep.conj u (φ σ))
    {r : irreducibleLocus G → irreducibleLocus Γ}
    (hr : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G), (r ⟨_, hσ⟩).1 = RepSpace.mk (φ σ))
    (x : FreeGroupBasis (Fin g) G) (u : Fin g → specialUnitaryGroup (Fin 2) ℂ)
    {ξ : Fin g × Fin 3 → ℝ} {K : Matrix (Fin g × Fin 3) (Fin 3) ℝ}
    (hpos : 0 < (Matrix.of fun s p => sideCoords x
        (familyVelocity (fun ξ => x.lift (genFamily u ξ)) ξ (Pi.single p 1)) s).det)
    (hK : ∀ l, ∑ p, K p l • familyVelocity (fun ξ => x.lift (genFamily u ξ)) ξ (Pi.single p 1) =
      orbitCocycle (x.lift (genFamily u ξ)) l)
    (hσ : RepSpace.mk (x.lift (genFamily u ξ)) ∈ irreducibleLocus G)
    (hρ : RepSpace.mk (φ (x.lift (genFamily u ξ))) ∈ irreducibleLocus Γ) :
    IsFramePair (k := k) (n := n) x r hσ hρ
      (fun p => familyVelocity (fun ξ => x.lift (genFamily u ξ)) ξ (Pi.single p 1))
      (fun p => familyVelocity (fun ξ => φ (x.lift (genFamily u ξ))) ξ (Pi.single p 1)) K := by
  obtain ⟨L, hL, h⟩ := exists_isFramePair hG hΓ x hφ hconj hr hσ hρ
  simpa only [map_familyVelocity hφ x u ξ _ hL] using h _ K (fun p => familyVelocity_mem_cocycles
    (fun δ i j => (contDiff_lift_genFamily x u δ i j).contDiffAt.differentiableAt (by simp))
    (Pi.single p 1)) hK hpos

end ComparisonTheorems.Walker
