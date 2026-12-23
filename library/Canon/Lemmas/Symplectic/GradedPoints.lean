/-
Graded Lagrangian submanifolds of dimension zero.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Canon.Lemmas.Symplectic.FloerModels

/-!
# Points as graded Lagrangian submanifolds

* `EmbeddedKahler.Models.isVolumeFormOn_const_one`: the constant one trivialises in dimension zero.
* `EmbeddedKahler.Models.isGradedLagrangian_of_subsingleton`: in a zero space every subset with an
  integral grading is a graded exact Lagrangian submanifold.
* `EmbeddedKahler.Models.isGradedLagrangian_singleton`: so is the origin of the plane.
* `EmbeddedKahler.Models.isGradedLagrangian_empty`: so is the empty set, in every dimension.
-/

noncomputable section

namespace EmbeddedKahler.Models

open Set
open scoped ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The empty set is a graded exact Lagrangian submanifold. -/
theorem isGradedLagrangian_empty {d : ℕ} (Y : Set E) (η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ) (θ : E → ℝ) :
    IsGradedLagrangian Y η ∅ θ :=
  ⟨empty_subset _, fun _ h => h.elim, fun _ h => h.elim,
    ⟨univ, fun _ => 0, isOpen_univ, empty_subset _, contDiffOn_const, fun _ h => h.elim⟩,
    continuousOn_empty _, fun _ h => h.elim⟩

/-- The form with the value one on the empty tuple is a volume form in dimension zero. -/
theorem isVolumeFormOn_const_one (Y : Set E) {η : E → E [⋀^Fin 0]→ₗ[ℂ] ℂ} (hη : ∀ y v, η y v = 1) :
    IsVolumeFormOn Y η :=
  ⟨continuousOn_const.congr fun p _ => hη p.1 p.2,
    fun y _ => ⟨0, fun i => i.elim0, by simp [hη]⟩⟩

/-- In a zero space every subset with an integral grading is a graded exact Lagrangian
submanifold of dimension zero. -/
theorem isGradedLagrangian_of_subsingleton [Subsingleton E] {Y L : Set E} (hL : L ⊆ Y)
    {η : E → E [⋀^Fin 0]→ₗ[ℂ] ℂ} (hη : ∀ y v, η y v = 1) {θ : E → ℝ}
    (hθ : ∀ y ∈ L, ∃ m : ℤ, θ y = m) : IsGradedLagrangian Y η L θ := by
  refine ⟨hL, fun x hx => ⟨0, fun _ => 0, by simp [Module.finrank_zero_of_subsingleton],
    contDiff_const, fun w => ⟨0, Subsingleton.elim _ _⟩, univ, isOpen_univ, mem_univ x, ?_⟩,
    fun y _ v _ w _ => by simp [symplecticForm, Subsingleton.elim v 0],
    ⟨univ, fun _ => 0, isOpen_univ, subset_univ _, contDiffOn_const, fun y _ v _ => by
      simp [liouvilleForm, symplecticForm, Subsingleton.elim y 0]⟩, ?_, fun y hy => ?_⟩
  · simp only [inter_univ]
    ext z
    simpa [Subsingleton.elim z x] using hx
  · rcases eq_empty_or_nonempty L with rfl | ⟨a, ha⟩
    · exact continuousOn_empty _
    · exact (continuousOn_const (c := θ a)).congr fun z _ => by rw [Subsingleton.elim z a]
  · obtain ⟨m, hm⟩ := hθ y hy
    refine ⟨(Module.Basis.empty _).reindex (Equiv.refl _), by simp [hη], ?_⟩
    rw [hm, mul_comm, Circle.exp_int_mul_two_pi]
    simp [hη]

/-- The origin of the plane, with an integral grading, is a graded exact Lagrangian submanifold
of itself. -/
theorem isGradedLagrangian_singleton (θ : ℂ → ℝ) (hθ : ∃ m : ℤ, θ 0 = m) :
    IsGradedLagrangian (d := 0) ({0} : Set ℂ)
      (fun _ => AlternatingMap.constOfIsEmpty ℂ ℂ (Fin 0) 1) {0} θ := by
  refine ⟨subset_rfl, fun x hx => ?_, fun y hy v hv w _ => ?_,
    ⟨univ, fun _ => 0, isOpen_univ, subset_univ _, contDiffOn_const, fun y hy v _ => ?_⟩,
    continuousOn_singleton _ _, fun y hy => ?_⟩
  · obtain rfl : x = 0 := hx
    let F : ℂ →L[ℝ] Fin 2 → ℝ := ContinuousLinearMap.pi ![Complex.reCLM, Complex.imCLM]
    refine ⟨2, F, by simp [Complex.finrank_real_complex], F.contDiff, ?_,
      univ, isOpen_univ, mem_univ _, ?_⟩
    · rw [F.fderiv]
      exact fun w => ⟨⟨w 0, w 1⟩, funext fun i => by fin_cases i <;> simp [F]⟩
    · ext z
      simp [F, funext_iff, Fin.forall_fin_two, Complex.ext_iff]
  · obtain rfl : y = 0 := hy
    rw [tangent_singleton_zero, Submodule.mem_bot] at hv
    simp [symplecticForm, hv]
  · obtain rfl : y = 0 := hy
    simp [liouvilleForm, symplecticForm]
  · obtain rfl : y = 0 := hy
    obtain ⟨m, hm⟩ := hθ
    refine (hasSquaredPhase_point_iff _).2 ?_
    rw [hm, mul_comm, Circle.exp_int_mul_two_pi]

end EmbeddedKahler.Models

end
