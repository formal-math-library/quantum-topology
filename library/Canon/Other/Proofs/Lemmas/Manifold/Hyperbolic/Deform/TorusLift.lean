import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTori
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.QuotientIso
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifts of maps of the torus to hyperbolic space

A map of the torus to `H³/Γ` lifted to the plane has a pair of periods in `Γ`. Homotopic maps have
the same pairs, and any two pairs of one map are conjugate.

## Main results

* `Canon.IsTorusLift.exists_of_homotopic`
* `Canon.IsTorusLift.exists_conj`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups unitInterval

namespace Canon

open UpperHalfSpace3

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- The map `w` of the plane lifts the map `f` of the torus and has the periods `l` and `m`. -/
def IsTorusLift (f : C(Torus, MulAction.orbitRel.Quotient Γ UpperHalfSpace3))
    (w : C(ℝ × ℝ, UpperHalfSpace3)) (m l : Γ) : Prop :=
  (∀ s t, w (s + 1, t) = l • w (s, t) ∧ w (s, t + 1) = m • w (s, t)) ∧
    ∀ v, Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (w v) = f (Gaussian.torusExp v)

theorem torusExp_add_one (s t : ℝ) :
    Gaussian.torusExp (s + 1, t) = Gaussian.torusExp (s, t) ∧
      Gaussian.torusExp (s, t + 1) = Gaussian.torusExp (s, t) := by
  constructor <;> refine Prod.ext ?_ ?_ <;> simp only [Gaussian.torusExp] <;>
    first | rfl | exact Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩

namespace IsTorusLift

variable {X : Type*} [TopologicalSpace X]
  {f f' : C(Torus, MulAction.orbitRel.Quotient Γ UpperHalfSpace3)}
  {w w' : C(ℝ × ℝ, UpperHalfSpace3)} {m l m' l' : Γ}

/-- Homotopic maps of the torus have the same periods. -/
theorem exists_of_homotopic (hΓ : IsUniformizingGroup Γ X) (hf : f.Homotopic f')
    (hw : IsTorusLift f w m l) : ∃ w', IsTorusLift f' w' m l := by
  have := hΓ.properlyDiscontinuous
  have : IsCancelSMul Γ UpperHalfSpace3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 hΓ.eq_one_of_smul_eq
  have hcov : IsCoveringMap (Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3)) :=
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ)
      (E := UpperHalfSpace3)).isCoveringMap
  obtain ⟨F⟩ := hf
  have : SimplyConnectedSpace ((ℝ × ℝ) × ℝ) := by
    have : ContractibleSpace ((ℝ × ℝ) × ℝ) := RealTopologicalVectorSpace.contractibleSpace
    infer_instance
  let G : C((ℝ × ℝ) × ℝ, MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    ⟨fun x => F (projIcc 0 1 zero_le_one x.2, Gaussian.torusExp x.1),
      F.continuous.comp ((continuous_projIcc.comp continuous_snd).prodMk
        (Gaussian.isOpenQuotientMap_torusExp.continuous.comp continuous_fst))⟩
  have hG0 : ∀ v, G (v, 0) = f (Gaussian.torusExp v) := fun v => by
    show F (projIcc 0 1 zero_le_one (0 : ℝ), _) = _
    rw [projIcc_left]
    exact F.apply_zero _
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := hcov.existsUnique_continuousMap_lifts G ((0, 0), 0) (w (0, 0))
    ((hw.2 _).trans (hG0 _).symm)
  have hL' : ∀ x, Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (L x) = G x := congrFun hL
  have hLw : ∀ v, L (v, 0) = w v := congrFun (hcov.eq_of_comp_eq (g₁ := fun v => L (v, 0))
    (g₂ := w) (by fun_prop) w.continuous
    (funext fun v => ((hL' _).trans (hG0 v)).trans (hw.2 v).symm) (0, 0) hL0)
  have hper : ∀ (γ : Γ) (d : ℝ × ℝ), (∀ v, Gaussian.torusExp (v + d) = Gaussian.torusExp v) →
      (∀ v, w (v + d) = γ • w v) → ∀ v t, L (v + d, t) = γ • L (v, t) := fun γ d hd hwd v t =>
    congrFun (hcov.eq_of_comp_eq (g₁ := fun x => L (x.1 + d, x.2)) (g₂ := fun x => γ • L x)
      (by fun_prop) (L.continuous.const_smul γ) (funext fun x => by
        simp only [Function.comp_apply]
        rw [hL', show Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (γ • L x) = G x from
          (Quotient.sound' (MulAction.orbitRel_apply.2 ⟨γ, rfl⟩)).trans (hL' x)]
        show F (_, Gaussian.torusExp (x.1 + d)) = F (_, Gaussian.torusExp x.1)
        rw [hd]) ((0, 0), 0) (by simp only [hLw, hwd])) (v, t)
  refine ⟨⟨fun v => L (v, 1), by fun_prop⟩, fun s t => ⟨?_, ?_⟩, fun v => ?_⟩
  · simpa using hper l (1, 0) (fun ⟨x, y⟩ => by simpa using (torusExp_add_one x y).1)
      (fun ⟨x, y⟩ => by simpa using (hw.1 x y).1) (s, t) 1
  · simpa using hper m (0, 1) (fun ⟨x, y⟩ => by simpa using (torusExp_add_one x y).2)
      (fun ⟨x, y⟩ => by simpa using (hw.1 x y).2) (s, t) 1
  · show Quotient.mk _ (L (v, 1)) = _
    rw [hL']
    show F (projIcc 0 1 zero_le_one (1 : ℝ), _) = _
    rw [projIcc_right]
    exact F.apply_one _

/-- Two pairs of periods of one map are conjugate. -/
theorem exists_conj (hΓ : IsUniformizingGroup Γ X) (hw : IsTorusLift f w m l)
    (hw' : IsTorusLift f w' m' l') : ∃ γ : Γ, m' = γ * m * γ⁻¹ ∧ l' = γ * l * γ⁻¹ := by
  have := hΓ.properlyDiscontinuous
  have : IsCancelSMul Γ UpperHalfSpace3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 hΓ.eq_one_of_smul_eq
  have hcov : IsCoveringMap (Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3)) :=
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ)
      (E := UpperHalfSpace3)).isCoveringMap
  obtain ⟨γ, hγ⟩ :=
    MulAction.orbitRel_apply.1 (Quotient.exact' ((hw'.2 (0, 0)).trans (hw.2 (0, 0)).symm))
  have hall : ∀ v, w' v = γ • w v := congrFun (hcov.eq_of_comp_eq (g₁ := w')
    (g₂ := fun v => γ • w v) w'.continuous (w.continuous.const_smul γ) (funext fun v =>
      ((hw'.2 v).trans (hw.2 v).symm).trans
        (Quotient.sound' (MulAction.orbitRel_apply.2 ⟨γ, rfl⟩)).symm) (0, 0) hγ.symm)
  refine ⟨γ, hΓ.eq_of_smul_eq (p := w' (0, 0)) ?_, hΓ.eq_of_smul_eq (p := w' (0, 0)) ?_⟩
  · rw [← (hw'.1 0 0).2, hall, (hw.1 0 0).2, mul_smul, mul_smul, hall, inv_smul_smul]
  · rw [← (hw'.1 0 0).1, hall, (hw.1 0 0).1, mul_smul, mul_smul, hall, inv_smul_smul]

end IsTorusLift

end Canon

end
