/-
Families made from propagators of one framing.
-/
import Canon.Lemmas.Manifold3.KKT.Families.DirectionForm
import Canon.Lemmas.Manifold3.KKT.Families.Interpolation
import Canon.Lemmas.Manifold3.KKT.Transport.Propagator

/-!
# Families made from propagators

With a primitive of their difference vanishing on the boundary, two propagators for one framing
are joined by a family whose data on the diagonal is the solid angle of the direction.

## Main results

* `Manifold3.KKT.isFamily_interpolation`: the family joining two propagators.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

open Manifold

/-- The model space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

variable [IsManifold (𝓡 3) ∞ M]

variable {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {η₀ η₁ : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
  {μ : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 1]→L[ℝ] ℝ}

/-- The framed point is differentiable over the chart, away from the point at infinity. -/
theorem mdifferentiableAt_framedPoint [T1Space M] (hτ : IsStandardAtInfinity o e r τ) (x₀ : M)
    {q : ℝ × E₃ × ℝ × E₃} (hz : q.2.1 ∈ (extChartAt (𝓡 3) x₀).target)
    (hne : (extChartAt (𝓡 3) x₀).symm q.2.1 ≠ e 0) :
    MDifferentiableAt 𝓘(ℝ, ℝ × E₃ × ℝ × E₃) familyModel (framedPoint τ x₀) q ∧
      DifferentiableAt ℝ (fun x : ℝ × E₃ × ℝ × E₃ =>
        framedDirection x₀ τ (x.2.1, x.2.2.2)) q := by
  have hd : ContDiffAt ℝ ∞ (framedDirection x₀ τ) (q.2.1, q.2.2.2) :=
    contDiffAt_framedDirection isOpen_compl_singleton hτ.2.2.2.1 x₀ hz hne
  have hD : DifferentiableAt ℝ (fun x : ℝ × E₃ × ℝ × E₃ =>
      framedDirection x₀ τ (x.2.1, x.2.2.2)) q :=
    DifferentiableAt.comp (g := framedDirection x₀ τ) q (hd.differentiableAt (by simp))
      (by fun_prop : DifferentiableAt ℝ (fun x : ℝ × E₃ × ℝ × E₃ => (x.2.1, x.2.2.2)) q)
  have hsymm : MDifferentiableAt (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x₀).symm q.2.1 :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)).mdifferentiableAt (by simp)
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × E₃ × ℝ × E₃) 𝓘(ℝ, ℝ)
      (fun x : ℝ × E₃ × ℝ × E₃ => x.1) q :=
    mdifferentiableAt_iff_differentiableAt.2 differentiableAt_fst
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × E₃ × ℝ × E₃) (𝓡 3)
      (fun x : ℝ × E₃ × ℝ × E₃ => (extChartAt (𝓡 3) x₀).symm x.2.1) q :=
    hsymm.comp q (mdifferentiableAt_iff_differentiableAt.2
      (by fun_prop : DifferentiableAt ℝ (fun x : ℝ × E₃ × ℝ × E₃ => x.2.1) q))
  exact ⟨h1.prodMk (h2.prodMk (mdifferentiableAt_iff_differentiableAt.2 hD)), hD⟩

/-- The solid angle of the direction read on the diagonal is the solid angle of the framed direction. -/
theorem directionForm_framedPoint [T1Space M] (hτ : IsStandardAtInfinity o e r τ) (x₀ : M)
    {q : ℝ × E₃ × ℝ × E₃} (hz : q.2.1 ∈ (extChartAt (𝓡 3) x₀).target)
    (hne : (extChartAt (𝓡 3) x₀).symm q.2.1 ≠ e 0) (a b : ℝ × E₃ × ℝ × E₃) :
    (directionForm (framedPoint τ x₀ q)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, ℝ × E₃ × ℝ × E₃) familyModel (framedPoint τ x₀) q) ![a, b] =
      constantDirectionValue (fun x => framedDirection x₀ τ (x.1, x.2.2)) q ![a, b] := by
  obtain ⟨hP, hD⟩ := mdifferentiableAt_framedPoint hτ x₀ hz hne
  have hd : ContDiffAt ℝ ∞ (framedDirection x₀ τ) (q.2.1, q.2.2.2) :=
    contDiffAt_framedDirection isOpen_compl_singleton hτ.2.2.2.1 x₀ hz hne
  have hG : DifferentiableAt ℝ (fun x : E₃ × ℝ × E₃ => framedDirection x₀ τ (x.1, x.2.2)) q.2 :=
    DifferentiableAt.comp (g := framedDirection x₀ τ) q.2 (hd.differentiableAt (by simp))
      (by fun_prop : DifferentiableAt ℝ (fun x : E₃ × ℝ × E₃ => (x.1, x.2.2)) q.2)
  have hcomp := mfderiv_comp q
    ((mdifferentiableAt_snd (I := 𝓡 3) (I' := 𝓡 3) (x := (framedPoint τ x₀ q).2)).comp
      (framedPoint τ x₀ q) mdifferentiableAt_snd) hP
  have key : ∀ v : ℝ × E₃ × ℝ × E₃,
      (mfderiv 𝓘(ℝ, ℝ × E₃ × ℝ × E₃) familyModel (framedPoint τ x₀) q v :
          ℝ × (E₃ × E₃)).2.2 =
        fderiv ℝ (fun x : E₃ × ℝ × E₃ => framedDirection x₀ τ (x.1, x.2.2)) q.2 v.2 := by
    intro v
    have h := congrArg (fun L : ℝ × E₃ × ℝ × E₃ →L[ℝ] E₃ => L v)
      ((hG.hasFDerivAt.comp q hasFDerivAt_snd).hasMFDerivAt.mfderiv.symm.trans hcomp)
    refine Eq.trans ?_ h.symm
    exact (congrArg (fun L : ℝ × (E₃ × E₃) →L[ℝ] E₃ =>
      L (mfderiv 𝓘(ℝ, ℝ × E₃ × ℝ × E₃) familyModel (framedPoint τ x₀) q v))
        (mfderiv_direction (framedPoint τ x₀ q))).symm
  refine (directionForm_apply (framedPoint τ x₀ q)
    (mfderiv 𝓘(ℝ, ℝ × E₃ × ℝ × E₃) familyModel (framedPoint τ x₀) q a)
    (mfderiv 𝓘(ℝ, ℝ × E₃ × ℝ × E₃) familyModel (framedPoint τ x₀) q b) |> Eq.trans ?_).trans ?_
  · exact congrArg (directionForm (framedPoint τ x₀ q)) (funext fun i => by fin_cases i <;> rfl)
  rw [key, key]
  refine congrArg (solidAngleForm _) (funext fun i => ?_)
  fin_cases i <;> rfl

variable [T2Space M]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The pairs of distinct points other than a given one form an open set. -/
theorem isOpen_pairs (a : M) : IsOpen {p : M × M | p.1 ≠ p.2 ∧ p.1 ≠ a ∧ p.2 ≠ a} :=
  (isOpen_ne_fun continuous_fst continuous_snd).inter
    ((isOpen_compl_singleton.preimage continuous_fst).inter
      (isOpen_compl_singleton.preimage continuous_snd))

/-- **The family joining two propagators of one framing**: with a primitive of their difference
vanishing on the boundary, the interpolation is a family with the constant data. -/
theorem isFamily_interpolation (h₀ : IsPropagator o e r τ η₀) (h₁ : IsPropagator o e r τ η₁)
    (hμ : IsPrimitive e r η₀ η₁ μ) :
    IsFamily o e r τ directionForm (interpolation η₀ η₁ μ) := by
  obtain ⟨hτ, hs₀, hc₀, ha₀, hf₀, hi₀, hj₀⟩ := h₀
  obtain ⟨-, -, -, ha₁, hf₁, hi₁, hj₁⟩ := h₁
  set U : Set (M × M) := {p | p.1 ≠ p.2 ∧ p.1 ≠ e 0 ∧ p.2 ≠ e 0} with hUdef
  have hU : IsOpen U := isOpen_pairs (e 0)
  have hη : IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) U η₀ := fun p hp =>
    contDiffWithinAt_formInChartB_of_contDiffOn hU hp (hs₀ p)
  have hd : ∀ p ∈ U, Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) μ p = η₁ p - η₀ p :=
    fun p hp => hμ.deriv p hp.1 hp.2.1 hp.2.2
  refine ⟨hτ, isBoundaryData_directionForm e,
    contDiffOn_formInChartB_of_forall (isSmoothFormOn_interpolation hU hη hμ.smooth hd),
    fun q h h' h'' => extDeriv_interpolation_eq_zero hU hη
      (fun p hp => hc₀ p hp.1 hp.2.1 hp.2.2) hμ.smooth hd ⟨h, h', h''⟩, ?_,
    fun x₀ => ?_, fun x₀ => ?_, ?_, ?_⟩
  · intro u x y h h' h'' s s' a b a' b'
    refine (interpolation_apply u (y, x) (s, b, a) (s', b', a')).trans ?_
    rw [interpolation_apply, ha₀ x y h h' h'', ha₁ x y h h' h'', hμ.antisymm x y h h' h'',
      hμ.antisymm x y h h' h'']
    ring!
  · exact extendsAs_interpolation (hf₀ x₀).1 (hf₁ x₀).1 (hμ.diagonal x₀)
      fun _ q hq _ a b _ _ => directionForm_framedPoint hτ x₀ hq.1.1 hq.2.1 a b
  · exact extendsAs_interpolation (hf₀ x₀).2 (hf₁ x₀).2 (hμ.firstInfinity x₀)
      fun _ _ _ _ _ _ _ _ => rfl
  · exact extendsAs_interpolation hi₀ hi₁ hμ.infinity fun _ _ _ _ _ _ _ _ => rfl
  · exact extendsAs_interpolation hj₀ hj₁ hμ.fasterInfinity fun _ _ _ _ _ _ _ _ => rfl

end Manifold3.KKT

end
