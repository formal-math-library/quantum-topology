/-
Existence of propagators on rational homology spheres.
-/
import Canon.Lemmas.Manifold.Propagator.AntisymmetricPrimitive
import Canon.Lemmas.Manifold.Propagator.DirectionFormExists
import Canon.Lemmas.Manifold.Propagator.OneForms
import Canon.Manifold3.RationalHomologySphere

/-!
# Propagators exist

The direction form plus an antisymmetric primitive of minus its differential, extended by zero, is
a propagator.  Such a primitive exists on a compact manifold on which closed one-forms are exact,
in particular on a rational homology three-sphere.

## Main results

* `Manifold.IsStandardAtInfinity.isPropagator_add`: a direction form plus a primitive.
* `Manifold.IsStandardAtInfinity.exists_isPropagator`: existence.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points of three-manifolds. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]
  {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- An antisymmetric form plus an antisymmetric primitive of minus its differential is a
propagator as soon as it has the boundary values. -/
theorem IsStandardAtInfinity.isPropagator_add [T2Space M] (h : IsStandardAtInfinity o e r τ)
    {S β : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ}
    (hS : IsSmoothFormOn I₂ (finitePairs e) S) (hSa : pullback I₂ I₂ Prod.swap S = -S)
    (hβ : IsSmoothForm I₂ β) (hβa : pullback I₂ I₂ Prod.swap β = -β)
    (hd : ∀ p ∈ finitePairs e, extDeriv I₂ β p = -extDeriv I₂ S p)
    (hv : (∀ x₀, HasDiagonalValue (S + β) e τ x₀ ∧ HasFirstInfinityValue (S + β) e r x₀) ∧
      HasInfinityValue (S + β) e r ∧ HasFasterInfinityValue (S + β) e r) :
    IsPropagator o e r τ (S + β) := by
  refine ⟨h, fun p₀ => contDiffOn_formInChartB_of_forall (hS.add (hβ.isSmoothFormOn _)) p₀, ?_,
    ?_, hv⟩
  · intro p h1 h2 h3
    rw [hS.extDeriv_add (hβ.isSmoothFormOn _) ⟨h1, h2, h3⟩, hd p ⟨h1, h2, h3⟩, add_neg_cancel]
  · intro x y _ _ _ a b a' b'
    have key : ∀ ω' : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ,
        pullback I₂ I₂ Prod.swap ω' = -ω' →
          ω' (y, x) ![(b, a), (b', a')] = -ω' (x, y) ![(a, b), (a', b')] := by
      intro ω' hω
      have := congrArg (fun A => A ![(a, b), (a', b')]) (congrFun hω (x, y))
      simp only [pullback_apply, Pi.neg_apply] at this
      refine Eq.trans (congrArg (ω' (y, x)) (funext fun i => ?_)) this
      fin_cases i
      exacts [(mfderiv_pairSwap_apply (x, y) (a, b)).symm,
        (mfderiv_pairSwap_apply (x, y) (a', b')).symm]
    show S (y, x) _ + β (y, x) _ = -(S (x, y) _ + β (x, y) _)
    rw [key S hSa, key β hβa]
    exact (neg_add _ _).symm

variable [T2Space M] [CompactSpace M]

/-- On a compact three-manifold on which closed one-forms are exact, an antisymmetric form closed
near the diagonal and the lines at infinity has a smooth antisymmetric correction to a closed
form, vanishing on these three. -/
theorem exists_antisymm_correction [ConnectedSpace M]
    (hH1 : ∀ ν : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm (𝓡 3) ν →
      extDeriv (𝓡 3) ν = 0 → ∃ g, IsSmoothForm (𝓡 3) g ∧ extDeriv (𝓡 3) g = ν)
    {S : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ} {N : Set (M × M)}
    (hS : IsSmoothFormOn I₂ (finitePairs e) S) (hSa : pullback I₂ I₂ Prod.swap S = -S)
    (hNo : IsOpen N) (hDN : ∀ p, p.1 = p.2 ∨ p.1 = e 0 ∨ p.2 = e 0 → p ∈ N)
    (hSd : ∀ p ∈ N, p ∈ finitePairs e → extDeriv I₂ S p = 0) :
    ∃ β : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ,
      IsSmoothForm I₂ β ∧ pullback I₂ I₂ Prod.swap β = -β ∧
      (∀ p ∈ finitePairs e, extDeriv I₂ β p = -extDeriv I₂ S p) ∧
      pullback (𝓡 3) I₂ (fun y : M => (e 0, y)) β = 0 ∧
      pullback (𝓡 3) I₂ (fun x : M => (x, e 0)) β = 0 ∧
      pullback (𝓡 3) I₂ (fun x : M => (x, x)) β = 0 := by
  classical
  set F := finitePairs e
  have hF : IsOpen F := isOpen_finitePairs e
  set T : (p : M × M) → TangentSpace I₂ p [⋀^Fin 3]→L[ℝ] ℝ := fun p =>
    if p ∈ F then -extDeriv I₂ S p else 0
  have hcase : ∀ p, p ∈ F ∨ p ∈ N := fun p => or_iff_not_imp_right.2 fun hp =>
    ⟨fun h' => hp (hDN p (Or.inl h')), fun h' => hp (hDN p (Or.inr (Or.inl h'))),
      fun h' => hp (hDN p (Or.inr (Or.inr h')))⟩
  have hTN : ∀ p ∈ N, T p = 0 := fun p hp => by
    show (if p ∈ F then _ else _) = _
    by_cases hpF : p ∈ F
    · rw [if_pos hpF, hSd p hp hpF, neg_zero]
    · rw [if_neg hpF]
  have hdS : IsSmoothFormOn I₂ F (extDeriv I₂ S) := hS.extDeriv hF
  have hTF : ∀ p ∈ F, T p = ((-1 : ℝ) • extDeriv I₂ S) p := fun p hp => by
    show (if p ∈ F then _ else _) = (-1 : ℝ) • extDeriv I₂ S p
    rw [if_pos hp, neg_one_smul]
  have hT : IsSmoothForm I₂ T := by
    refine IsSmoothFormOn.isSmoothForm fun p _ => ?_
    rcases hcase p with hp | hp
    · exact ((hdS.smul (-1)).congr hF hTF) p hp
    · exact ((isSmoothFormOn_zero (U := N)).congr hNo hTN) p hp
  have hTd : extDeriv I₂ T = 0 := funext fun p => by
    rcases hcase p with hp | hp
    · rw [extDeriv_congr_of_eqOn hF hTF hp, extDeriv_smul, Pi.smul_apply,
        extDeriv_extDeriv_apply hF hS hp, smul_zero]
      rfl
    · rw [extDeriv_congr_of_eqOn (η' := (0 : ℝ) • T) hNo
        (fun q hq => by rw [hTN q hq, Pi.smul_apply, hTN q hq, smul_zero]) hp, extDeriv_smul]
      simp
  have hTs : pullback I₂ I₂ Prod.swap T = -T := funext fun p => by
    by_cases hp : p ∈ F
    · have hps := swap_mem_finitePairs hp
      have h1 := hS.extDeriv_pullback hF (f := (Prod.swap : M × M → M × M))
        (fun q _ => contMDiff_swap q) (fun q hq => swap_mem_finitePairs hq) hp
      rw [hSa, show -S = (-1 : ℝ) • S from (neg_one_smul ℝ S).symm, extDeriv_smul] at h1
      ext v
      have h2 := congrArg (fun A => A v) h1
      simp only [pullback_apply, Pi.smul_apply] at h2
      show (if p.swap ∈ F then _ else _ : TangentSpace I₂ p.swap [⋀^Fin 3]→L[ℝ] ℝ) _ =
        (-(if p ∈ F then _ else _) : TangentSpace I₂ p [⋀^Fin 3]→L[ℝ] ℝ) v
      rw [if_pos hps, if_pos hp, ContinuousAlternatingMap.neg_apply]
      refine (congrArg Neg.neg h2.symm).trans ?_
      simp
    · have hp' : p.swap ∉ F := fun h' => hp (by simpa using swap_mem_finitePairs h')
      ext v
      rw [pullback_apply]
      simp [T, if_neg hp, if_neg hp']
  have hTl : pullback (𝓡 3) I₂ (fun y : M => (e 0, y)) T = 0 := funext fun y => by
    ext v
    rw [pullback_apply, hTN _ (hDN _ (Or.inr (Or.inl rfl)))]
    rfl
  obtain ⟨β, hβ, hβd, hβa, hβl, hβr, hβdiag⟩ := exists_antisymm_primitive (e 0) hH1 hT hTd hTs hTl
  refine ⟨β, hβ, hβa, fun p hp => ?_, hβl, hβr, hβdiag⟩
  rw [hβd]
  exact if_pos hp

/-- On a compact three-manifold on which closed one-forms are exact a framing standard at
infinity has a propagator. -/
theorem IsStandardAtInfinity.exists_isPropagator_of_exact [ConnectedSpace M]
    (h : IsStandardAtInfinity o e r τ)
    (hH1 : ∀ ν : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm (𝓡 3) ν →
      extDeriv (𝓡 3) ν = 0 → ∃ g, IsSmoothForm (𝓡 3) g ∧ extDeriv (𝓡 3) g = ν) :
    ∃ η, IsPropagator o e r τ η := by
  obtain ⟨S, N, hS, hSa, hNo, hDN, hSd, hv⟩ := h.exists_directionForm
  obtain ⟨β, hβ, hβa, hβd, hβl, hβr, hβdiag⟩ :=
    exists_antisymm_correction hH1 hS hSa hNo hDN hSd
  exact ⟨S + β, h.isPropagator_add hS hSa hβ hβa hβd (hv β hβ hβl hβr hβdiag)⟩

end

/-- **Propagators exist**: a framing standard at infinity of a rational homology three-sphere has
a propagator. -/
theorem IsStandardAtInfinity.exists_isPropagator {M : Type} [TopologicalSpace M] [ChartedSpace E₃ M]
    [IsManifold (𝓡 3) ∞ M] (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
    {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p} (h : IsStandardAtInfinity o e r τ) :
    ∃ η, IsPropagator o e r τ η := by
  obtain ⟨-, _, _, -, _, _⟩ := hM
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E₃ M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  exact h.exists_isPropagator_of_exact fun ν hν hd => exists_extDeriv_eq_of_finite_homology hν hd

end Manifold

end
