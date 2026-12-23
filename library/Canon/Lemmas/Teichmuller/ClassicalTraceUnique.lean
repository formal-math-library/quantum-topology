/-
Uniqueness of the classical trace of a triangulated surface.
-/
import Canon.Lemmas.QuantumTrace.Classical.ClassicalLimit
import Canon.Lemmas.QuantumTrace.TraceExists
import Canon.Lemmas.Skein.Bridge.RibbonRel
import Canon.Lemmas.Skein.ChebyshevFrobenius.Generators
import Canon.Lemmas.Surface.IdealRealization.Hausdorff
import Canon.Lemmas.Teichmuller.ShearSeparation
import Canon.Lemmas.Teichmuller.TraceExistence

/-!
# The classical trace is unique

For every family of positive numbers on the edges of a smooth ideal triangulation, every smooth
immersed closed curve has a trace for some hyperbolic structure with these shear coordinates.  So
the trace condition determines the Laurent polynomial attached to a knot with vertical framing, and
the classes of these knots generate the skein algebra: a smooth ideal triangulation of a surface
without boundary has exactly one classical trace homomorphism.

## Main statements

* `Teichmuller.IsClassicalTrace.apply_eq_of_isVerticalKnot`: two classical traces agree on a knot
  with vertical framing.
* `Teichmuller.IsClassicalTrace.eq`: two classical traces are equal.
* `Teichmuller.existsUnique_isClassicalTrace`: existence and uniqueness of the classical trace.
-/

open MulOpposite Set
open scoped Manifold ContDiff

universe u

namespace Teichmuller

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] {F E : Type*} [Fintype F] [Fintype E]
  {o : Manifold.Orientation (𝓡∂ 2) S} {lam : Surface.IdealTriangulation S F E}

/-- Two classical traces take the same value on a knot with vertical framing: at all families of
positive numbers both Laurent polynomials have the trace of the curve as value. -/
theorem IsClassicalTrace.apply_eq_of_isVerticalKnot (hlam : lam.IsSmooth (𝓡∂ 2) o)
    {τ τ' : (Skein.CoarseStatedSkein o ℂ ((1 : ℂˣ)⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
      ↥(Skein.ChekhovFock.balanced (1 : ℂˣ) lam.side)}
    (h : IsClassicalTrace o lam τ) (h' : IsClassicalTrace o lam τ') {γ : ℝ → S}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) (hper : Function.Periodic γ 1)
    (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t ≠ 0) {K : Skein.StatedSurfaceTangle (𝓡∂ 2) S}
    (hK : K.IsVerticalKnot γ) :
    τ (op (Skein.CoarseStatedSkein.mk o ℂ _ K)) = τ' (op (Skein.CoarseStatedSkein.mk o ℂ _ K)) :=
  Subtype.ext <| eq_of_forall_shearEval_eq _ _ _ _ fun x hx => by
    obtain ⟨X, _, π, dev, v, hsh, hv⟩ := exists_isShearOnComponent_isTraceAlong hlam hx hγ hper himm
    exact (h K X π dev γ hK x v hsh hv).trans (h' K X π dev γ hK x v hsh hv).symm

/-- **The classical trace is unique.**  A surface without boundary with a smooth ideal triangulation
has at most one classical trace homomorphism. -/
theorem IsClassicalTrace.eq (hlam : lam.IsSmooth (𝓡∂ 2) o)
    {τ τ' : (Skein.CoarseStatedSkein o ℂ ((1 : ℂˣ)⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
      ↥(Skein.ChekhovFock.balanced (1 : ℂˣ) lam.side)}
    (h : IsClassicalTrace o lam τ) (h' : IsClassicalTrace o lam τ') : τ = τ' := by
  have := lam.t2Space
  obtain ⟨B, hB, hBm⟩ := Skein.exists_algHom_bijective_skeinModule_coarseStatedSkein o ℂ
    ((1 : ℂˣ)⁻¹ ^ 2)
  have key : ∀ a, a ∈ ((AlgHom.equalizer τ τ').unop).comap B := by
    have htop := Skein.adjoin_curveClass_isSmoothSimpleClosedCurve_eq_top o ℂ ((1 : ℂˣ)⁻¹ ^ 2)
    intro a
    have ha : a ∈ (⊤ : Subalgebra ℂ (Skein.SkeinAlgebra o ℂ ((1 : ℂˣ)⁻¹ ^ 2))) := Algebra.mem_top
    rw [← htop] at ha
    refine Algebra.adjoin_le ?_ ha
    rintro _ ⟨C, ⟨γ, hγ, hper, himm, hinj, hint, rfl⟩, rfl⟩
    have himm' : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t ≠ 0 := fun t h0 => by
      have h4 : (1 : ℝ) = 0 := @himm t (1 : ℝ) (0 : ℝ) (by rw [h0]; rfl)
      exact one_ne_zero h4
    have hb := Skein.isBandFamily_verticalBand_fin_one (h := fun _ => 0) one_pos hγ contDiff_const
      hper (fun _ => rfl) himm' (fun t t' e => .inl (hinj t t' e)) hint
    obtain ⟨L, hL⟩ := Skein.exists_framedLink_iUnion_range_prod_Icc (I := 𝓡∂ 2)
      (γ := fun _ : Fin 1 => γ) (fun _ => hγ) (fun _ => hper) (fun _ => himm')
      (fun j j' t t' e => ⟨Subsingleton.elim j j', hinj t t' e⟩) (fun _ => hint) (a := -1) (b := 1)
      (by norm_num)
    have hK := IsClassicalTrace.apply_eq_of_isVerticalKnot hlam h h' hγ hper himm'
      (K := Skein.linkTangle ((𝓡∂ 2).boundary S) ℤˣ hb)
      ⟨fun _ => 0, 1, Skein.isTangleParam_of_isBandFamily hb _, rfl, fun _ => rfl⟩
    rw [← hBm L _ ((Skein.bandSet_verticalBand_const_const (fun _ : Fin 1 => γ) 0 one_pos).trans
      (by rw [hL, zero_sub, zero_add]))] at hK
    rw [iUnion_const] at hL
    rw [Skein.curveClass_eq_mk_of_coe_eq o ℂ _ hL]
    exact hK
  refine AlgHom.ext fun a => ?_
  obtain ⟨b, hb⟩ := hB.2 a.unop
  have := key b
  rw [Subalgebra.mem_comap, hb] at this
  exact this

/-- **Existence and uniqueness of the classical trace.**  For every smooth ideal triangulation `lam`
of an oriented surface without boundary there is exactly one homomorphism from the skein algebra at
`A = 1` to the balanced Chekhov–Fock algebra at `ω = 1` that sends every knot with vertical framing
to the Laurent polynomial expressing the trace of the holonomy along the knot in terms of the shear
coordinates. -/
theorem existsUnique_isClassicalTrace (hlam : lam.IsSmooth (𝓡∂ 2) o) :
    ∃! τ, IsClassicalTrace o lam τ := by
  obtain ⟨Tr, hTr⟩ := Skein.IsQuantumTrace.exists_isQuantumTrace (R := ℂ) (1 : ℂˣ)
  exact ⟨_, hTr.isClassicalTrace S o F E lam hlam, fun τ h => h.eq hlam
    (hTr.isClassicalTrace S o F E lam hlam)⟩

end Teichmuller
