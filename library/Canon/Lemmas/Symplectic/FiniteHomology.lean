import Canon.Lemmas.Bordism.Higher.LocallyPathConnected
import Canon.Lemmas.Manifold.DifferentialForm.AmbientExtension
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.Propagator.OneForms
import Canon.Lemmas.Symplectic.LiouvilleForm

/-!
# Lagrangian submanifolds with finite first homology

The Liouville form restricts to a closed form on a Lagrangian submanifold.  If the submanifold is
compact and connected and its first homology is finite, this form is exact.

## Main results

* `EmbeddedKahler.exists_primitive_of_finite_homology`
* `EmbeddedKahler.isCompactExactLagrangian_iff_of_finite_homology`
-/

open AlgebraicTopology Manifold Set
open scoped ContDiff Manifold

namespace EmbeddedKahler

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable (E) in
/-- The Liouville form is a continuous bilinear function of the point and the vector. -/
theorem exists_bilinear_eq_liouvilleForm :
    ∃ T : E →L[ℝ] E →L[ℝ] ℝ, ∀ y v, T y v = liouvilleForm y v := by
  let := InnerProductSpace.rclikeToReal ℂ E
  refine ⟨(2⁻¹ : ℝ) • (innerSL ℝ).comp (Complex.I • ContinuousLinearMap.id ℝ E), fun y v => ?_⟩
  simp [real_inner_eq_re_inner ℂ, liouvilleForm, symplecticForm, inner_smul_left]
  ring

/-- **A compact connected Lagrangian submanifold with finite first homology is exact**: on it the
Liouville form is the differential of a function. -/
theorem exists_primitive_of_finite_homology [FiniteDimensional ℂ E] {d : ℕ} {L : Set E}
    (hL : HigherBord.IsSubmanifold d L) (hc : IsCompact L) (hL' : IsConnected L)
    (h : ∀ y ∈ L, ∀ v ∈ tangent L y, ∀ w ∈ tangent L y, symplecticForm v w = 0)
    [Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of L))] :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
      ∀ y ∈ L, ∀ v ∈ tangent L y, fderiv ℝ f y v = liouvilleForm y v := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : CompactSpace L := isCompact_iff_compactSpace.1 hc
  have : ConnectedSpace L := isConnected_iff_connectedSpace.1 hL'
  obtain ⟨_, _, hι, hinj, htan, -⟩ := HigherBord.exists_chartedSpace_of_isSubmanifold
    (ι := ((↑) : L → E)) .subtypeVal (by rwa [Subtype.range_coe])
  have := hL.locallyPathConnectedSpace
  have : PathConnectedSpace L := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have htan' (x : L) (v : E) :
      v ∈ tangent L x ↔ ∃ w, mfderiv (𝓡 d) 𝓘(ℝ, E) ((↑) : L → E) x w = v := by
    obtain ⟨c, F, -, hF⟩ := hL x x.2
    rw [← htan, Subtype.range_coe, tangent, ← HigherBord.coe_tangentSpace_eq_tangentConeAt hF x.2,
      Submodule.span_eq]
  obtain ⟨T, hT⟩ := exists_bilinear_eq_liouvilleForm E
  let α : E → E [⋀^Fin 1]→L[ℝ] ℝ := fun y => .ofSubsingletonLIE (0 : Fin 1) (T y)
  have hα : IsSmoothForm 𝓘(ℝ, E) (M := E) α := (isSmoothForm_self_iff α).2
    ((ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).contDiff.comp T.contDiff)
  have hdα (y u v : E) : extDeriv 𝓘(ℝ, E) α y ![u, v] = liouvilleForm u v - liouvilleForm v u :=
    (extDeriv_apply_of_forall_apply_eq_add (L := 0) (T := T) (fun y v => by
      rw [zero_apply, zero_add]
      rfl) y u v).trans (by rw [hT, hT])
  obtain ⟨g, hg, hgα⟩ := exists_extDeriv_eq_of_finite_homology (hα.pullback hι) (by
    rw [extDeriv_pullback hα hι]
    refine funext fun x => ContinuousAlternatingMap.ext fun w => ?_
    have h1 : (fun i => mfderiv (𝓡 d) 𝓘(ℝ, E) ((↑) : L → E) x (w i)) =
        ![mfderiv (𝓡 d) 𝓘(ℝ, E) ((↑) : L → E) x (w 0),
          mfderiv (𝓡 d) 𝓘(ℝ, E) ((↑) : L → E) x (w 1)] := by
      funext i
      fin_cases i <;> rfl
    have h2 (i j : Fin 2) := h x x.2 _ ((htan' x _).2 ⟨w i, rfl⟩) _ ((htan' x _).2 ⟨w j, rfl⟩)
    refine (congrArg (extDeriv 𝓘(ℝ, E) α x) h1).trans ((hdα _ _ _).trans ?_)
    show symplecticForm _ _ / 2 - symplecticForm _ _ / 2 = 0
    rw [h2, h2, sub_self])
  obtain ⟨G, hG, rfl⟩ := IsSmoothEmbedding.exists_contDiff_pullback_eq
    (isSmoothEmbedding_of_injective_mfderiv (by simp) hι Subtype.val_injective hinj)
    (by rw [Subtype.range_coe]; exact hc.isClosed) hg
  obtain ⟨f, rfl⟩ : ∃ f : E → ℝ, G = fun y => .constOfIsEmpty ℝ E (Fin 0) (f y) :=
    ⟨fun y => G y ![], funext fun y => ContinuousAlternatingMap.ext fun w =>
      congrArg (G y) (Subsingleton.elim _ _)⟩
  have hG' := (isSmoothForm_self_iff _).2 hG
  have hf := (isSmoothForm_constOfIsEmpty_iff f).1 hG'
  refine ⟨f, hf.contDiff, fun y hy v hv => ?_⟩
  obtain ⟨w, hw⟩ := (htan' ⟨y, hy⟩ v).1 hv
  have h1 : (fun i => mfderiv (𝓡 d) 𝓘(ℝ, E) ((↑) : L → E) ⟨y, hy⟩ (![w] i)) = ![v] := by
    funext i
    fin_cases i
    exact hw
  rw [extDeriv_pullback hG' hι] at hgα
  rw [← mfderiv_eq_fderiv]
  exact (extDeriv_constOfIsEmpty_apply f y (hf.mdifferentiable (by simp) y) v).symm.trans
    ((congrArg _ h1).symm.trans ((congrArg (fun ζ => ζ ![w]) (congrFun hgα ⟨y, hy⟩)).trans
      ((congrArg (α y) h1).trans (hT y v))))

/-- **Closed connected Lagrangian submanifolds with finite first homology are compact exact
Lagrangian submanifolds**: the function whose differential is the Liouville form comes for free. -/
theorem isCompactExactLagrangian_iff_of_finite_homology [FiniteDimensional ℂ E] {Y L : Set E}
    (hL : IsConnected L) [Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of L))] :
    IsCompactExactLagrangian Y L ↔ IsSymplecticSubmanifold Y ∧ L ⊆ Y ∧ IsCompact L ∧
      (∃ d : ℕ, HigherBord.IsSubmanifold d L ∧ ∀ y ∈ L, Module.finrank ℝ (tangent Y y) = 2 * d) ∧
      ∀ y ∈ L, ∀ v ∈ tangent L y, ∀ w ∈ tangent L y, symplecticForm v w = 0 :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h₁, h₂, h₃, ⟨d, h₄, h₅⟩, h₆⟩ =>
    ⟨h₁, h₂, h₃, ⟨d, h₄, h₅⟩, h₆, exists_primitive_of_finite_homology h₄ h₃ hL h₆⟩⟩

end EmbeddedKahler
