/-
First lemmas: the value of differential forms at a point of the odd tangent bundle.
-/
import Canon.Lemmas.Manifold.SuperPoint.Coordinates
import Canon.Lemmas.Manifold.SuperPoint.Monomial

/-!
# The value of differential forms at a point of the odd tangent bundle: first lemmas

## Main results

* `Manifold.SuperPoint.exists_eventually_eq_sum_monomial`: smooth forms are sums of monomials
  near each point.
-/

open Filter Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.SuperPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {A : Type*} [Ring A] [Algebra ℝ A]

variable {ε : A →ₐ[ℝ] ℝ} {N : ℕ} {x₀ : M} {φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] A}
  {D : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] A}

variable (I) in
/-- **Smooth forms are sums of monomials near each point**. -/
theorem exists_eventually_eq_sum_monomial (x₀ : M) {k : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hη : IsSmoothForm I η) :
    ∃ (f : (Fin k → Fin (Module.finrank ℝ E)) → C^∞⟮I, M; ℝ⟯)
      (g : (Fin k → Fin (Module.finrank ℝ E)) → Fin k → C^∞⟮I, M; ℝ⟯),
      ∀ᶠ y in 𝓝 x₀, ∀ v : Fin k → TangentSpace I y,
        η y v = ∑ s, f s y * diffWedge I (g s) y v := by
  set b := Module.finBasis ℝ E
  obtain ⟨Y, P, -, -, hPY, hPd⟩ := exists_coords I x₀ b
  choose h hh using fun J : Fin k → Fin (Module.finrank ℝ E) =>
    exists_contMDiffMap_apply_coordVector I x₀ hη (fun a => b (J a))
  refine ⟨fun J => ((k.factorial : ℝ)⁻¹) • h J, fun J a => Y (J a), ?_⟩
  filter_upwards [eventually_all.2 hh, eventually_all.2 fun j => hPd (Y j),
    eventually_all.2 fun i => eventually_all.2 fun j => hPY i j,
    extChartAt_source_mem_nhds (I := I) x₀] with y hhy hPy hδ hs
  have hT : ∀ w : E, tangentCoordChange I x₀ y y (tangentCoordChange I y x₀ y w) = w := fun w =>
    (tangentCoordChange_comp (I := I) ⟨⟨mem_extChartAt_source y, hs⟩,
      mem_extChartAt_source y⟩).trans (tangentCoordChange_self (I := I) (mem_extChartAt_source y))
  have hT' : ∀ w : E, tangentCoordChange I y x₀ y (tangentCoordChange I x₀ y y w) = w := fun w =>
    (tangentCoordChange_comp (I := I) ⟨⟨hs, mem_extChartAt_source y⟩, hs⟩).trans
      (tangentCoordChange_self (I := I) hs)
  let T : E ≃ₗ[ℝ] TangentSpace I y :=
    LinearEquiv.ofLinearMap (tangentCoordChange I x₀ y y).toLinearMap
      (tangentCoordChange I y x₀ y).toLinearMap (LinearMap.ext hT) (LinearMap.ext hT')
  let R : TangentSpace I y [⋀^Fin k]→ₗ[ℝ] ℝ :=
    ∑ s, (((k.factorial : ℝ)⁻¹) * h s y) • (diffWedge I (fun a => Y (s a)) y).toAlternatingMap
  have hRapp : ∀ w : Fin k → TangentSpace I y,
      R w = ∑ s, ((k.factorial : ℝ)⁻¹) * h s y * diffWedge I (fun a => Y (s a)) y w := fun w => by
    let ev : (TangentSpace I y [⋀^Fin k]→ₗ[ℝ] ℝ) →+ ℝ :=
      { toFun := fun f => f w, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact map_sum ev _ _
  have hR : (η y).toAlternatingMap = R := by
    refine (b.map T).ext_alternating fun v _ => ?_
    have hd : ∀ s : Fin k → Fin (Module.finrank ℝ E),
        diffWedge I (fun a => Y (s a)) y (fun c => (b.map T) (v c)) =
          ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            if s = v ∘ σ then 1 else 0 := by
      intro s
      rw [diffWedge_apply, ← Matrix.det_transpose, Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1
      have e : ∀ a, mvfderiv I (Y (s a)) y ((b.map T) (v (σ a))) =
          if s a = v (σ a) then 1 else 0 := fun a => by
        refine (hPy (s a) (v (σ a))).trans ((hδ (v (σ a)) (s a)).trans ?_)
        exact if_congr eq_comm rfl rfl
      simp only [Matrix.transpose_apply, Matrix.of_apply, e, Fintype.prod_boole, funext_iff,
        Function.comp_apply]
      split_ifs <;> rfl
    show η y (fun c => (b.map T) (v c)) = R fun c => (b.map T) (v c)
    simp only [hRapp, hd, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hσ : ∀ σ : Equiv.Perm (Fin k),
        ∑ s, ((k.factorial : ℝ)⁻¹) * h s y * (((Equiv.Perm.sign σ : ℤ) : ℝ) *
          if s = v ∘ σ then 1 else 0) =
        ((k.factorial : ℝ)⁻¹) * η y (fun c => (b.map T) (v c)) := by
      intro σ
      rw [Finset.sum_eq_single (v ∘ σ)]
      · have hp : η y (fun c => (b.map T) (v (σ c))) =
            Equiv.Perm.sign σ • η y (fun c => (b.map T) (v c)) :=
          (η y).toAlternatingMap.map_perm (fun c => (b.map T) (v c)) σ
        rw [if_pos rfl, mul_one, hhy, show
          (fun a => tangentCoordChange I x₀ y y (b ((v ∘ σ) a))) =
            fun c => (b.map T) (v (σ c)) from rfl, hp, Units.smul_def, zsmul_eq_mul]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
      · intro s _ hne
        rw [if_neg hne, mul_zero, mul_zero]
      · exact fun hne => absurd (Finset.mem_univ _) hne
    rw [Finset.sum_congr rfl fun σ _ => hσ σ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast k.factorial_ne_zero), one_mul]
  intro v
  show (η y).toAlternatingMap v = _
  rw [hR, hRapp]
  rfl

end Manifold.SuperPoint

end
