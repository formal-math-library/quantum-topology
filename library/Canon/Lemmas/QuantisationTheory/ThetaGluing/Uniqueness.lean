/-
Identifications of theta functions with vacua agree up to a scalar where gluings reach.
-/
import Canon.QuantumRep.SUn.ThetaIdentification

/-!
# Uniqueness of the identification of theta functions with vacua

At a point of the circle bundle over a glued bundle two identifications make one section vanish
together. So a change of an identification that moves a section vanishing there to one that does
not is no identification. If every stable bundle is glued and the points where some section is
not zero form a connected set, two identifications differ by a scalar.

## Main results

* `QuantisationTheory.ThetaGluing.apply_eq_zero_iff_of_isThetaIdentification`
* `QuantisationTheory.ThetaGluing.not_isThetaIdentification_of_moved_zero`
* `QuantisationTheory.ThetaGluing.exists_smul_eq_of_isThetaIdentification`
-/

noncomputable section

open scoped MatrixGroups Topology
open QuantumRep.SUn FlatConnection Filter

namespace QuantisationTheory.ThetaGluing

variable {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N} {k : ℕ+}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
  {e e' : Q.verlindeFibre k h hh ≃ₗ[ℂ] vacua hN k (mirrorMarking h)}

/-- At a glued point two identifications make one section vanish together. -/
theorem apply_eq_zero_iff_of_isThetaIdentification (he : Q.IsThetaIdentification hN k h hh e)
    (he' : Q.IsThetaIdentification hN k h hh e') {ρ : IrreducibleRep g N 0}
    {w : List (RootFactor N)}
    (hw : IsGluingOf (mirrorMarking h) (fun x => ρ.holonomy (FreeGroup.of x)) w)
    {p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g N 0}} (hp : Q.projIrr p = ρ.toModuli)
    (s : Q.verlindeFibre k h hh) : s.1 p = 0 ↔ (e.symm (e' s)).1 p = 0 := by
  refine (he' ρ w hw p hp s).trans (Iff.trans ?_ (he ρ w hw p hp (e.symm (e' s))).symm)
  simp

/-- **A non-example**: a change of an identification that moves a section vanishing at a glued
point to one that does not. -/
theorem not_isThetaIdentification_of_moved_zero (he : Q.IsThetaIdentification hN k h hh e)
    (σ : Q.verlindeFibre k h hh ≃ₗ[ℂ] Q.verlindeFibre k h hh) {ρ : IrreducibleRep g N 0}
    {w : List (RootFactor N)}
    (hw : IsGluingOf (mirrorMarking h) (fun x => ρ.holonomy (FreeGroup.of x)) w)
    {p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g N 0}} (hp : Q.projIrr p = ρ.toModuli)
    {s : Q.verlindeFibre k h hh} (hs : s.1 p = 0) (hσ : (σ s).1 p ≠ 0) :
    ¬ Q.IsThetaIdentification hN k h hh (σ.trans e) := fun hid => by
  refine hσ ?_
  simpa using (apply_eq_zero_iff_of_isThetaIdentification he hid hw hp s).1 hs

/-- A linear endomorphism of functions that keeps the zeros at a point where some function is
not zero multiplies the values there by a number. -/
theorem exists_eq_mul_of_zero_imp {X : Type*} {F : Submodule ℂ (X → ℂ)} (σ : F →ₗ[ℂ] F) {p : X}
    (hσ : ∀ s : F, s.1 p = 0 → (σ s).1 p = 0) {s₀ : F} (h₀ : s₀.1 p ≠ 0) (s : F) :
    (σ s).1 p = (σ s₀).1 p / s₀.1 p * s.1 p := by
  have h1 : (σ (s - (s.1 p / s₀.1 p) • s₀)).1 p = 0 := hσ _ (by simp [h₀])
  simp only [map_sub, map_smul, Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, sub_eq_zero] at h1
  rw [h1]
  ring

/-- A linear endomorphism of a finite-dimensional space of continuous functions that keeps the
zeros at every point is a scalar, when the points where some function is not zero are
connected. -/
theorem exists_eq_smul_of_zero_iff {X : Type*} [TopologicalSpace X] {F : Submodule ℂ (X → ℂ)}
    [FiniteDimensional ℂ F] (hF : ∀ s : F, Continuous s.1)
    (hconn : IsPreconnected {p : X | ∃ s : F, s.1 p ≠ 0}) (σ : F ≃ₗ[ℂ] F)
    (hσ : ∀ (p : X) (s : F), s.1 p = 0 ↔ (σ s).1 p = 0) :
    ∃ a : ℂˣ, ∀ s, σ s = (a : ℂ) • s := by
  classical
  let U : Set X := {p : X | ∃ s : F, s.1 p ≠ 0}
  let c : X → ℂ := fun p => if hp : p ∈ U then (σ hp.choose).1 p / hp.choose.1 p else 0
  have hval : ∀ p (s : F), (σ s).1 p = c p * s.1 p := by
    intro p s
    by_cases hp : p ∈ U
    · simp only [c, dif_pos hp]
      exact exists_eq_mul_of_zero_imp σ.toLinearMap (fun s => (hσ p s).1) hp.choose_spec s
    · have h0 : s.1 p = 0 := not_not.1 fun hne => hp ⟨s, hne⟩
      rw [h0, (hσ p s).1 h0, mul_zero]
  have hcont : ContinuousOn c U := by
    rintro p ⟨s, hs⟩
    refine ((((hF (σ s)).continuousAt).div (hF s).continuousAt hs).congr ?_).continuousWithinAt
    filter_upwards [(hF s).continuousAt.eventually_ne hs] with q hq
    rw [Pi.div_apply, hval q s, mul_div_assoc, div_self hq, mul_one]
  let D : Module.End ℂ (Module.Dual ℂ F) := σ.toLinearMap.dualMap
  have hmaps : Set.MapsTo c U {a | D.HasEigenvalue a} := by
    intro p hp
    let ev : Module.Dual ℂ F := (LinearMap.proj p).comp F.subtype
    have hev : ev ≠ 0 := fun h0 => hp.choose_spec (LinearMap.congr_fun h0 hp.choose)
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 ?_, hev⟩
    ext s
    exact hval p s
  rcases U.eq_empty_or_nonempty with hU | ⟨p₀, hp₀⟩
  · refine ⟨1, fun s => Subtype.ext (funext fun p => ?_)⟩
    have h0 : s.1 p = 0 := not_not.1 fun hne => Set.eq_empty_iff_forall_notMem.1 hU p ⟨s, hne⟩
    simp [h0, (hσ p s).1 h0]
  · have hne : c p₀ ≠ 0 := fun h0 => hp₀.choose_spec
      ((hσ p₀ _).2 (by rw [hval p₀ hp₀.choose, h0, zero_mul]))
    refine ⟨Units.mk0 _ hne, fun s => Subtype.ext (funext fun p => ?_)⟩
    by_cases hp : p ∈ U
    · have hfin : {a | D.HasEigenvalue a}.Finite := Module.End.finite_hasEigenvalue D
      rw [hval p s, hconn.constant_of_mapsTo hfin.isDiscrete hcont hmaps hp hp₀]
      rfl
    · have h0 : s.1 p = 0 := not_not.1 fun hne => hp ⟨s, hne⟩
      simp [h0, (hσ p s).1 h0]

/-- A value of the Verlinde bundle is a continuous section. -/
theorem continuous_verlindeFibre (s : Q.verlindeFibre k h hh) : Continuous s.1 := by
  obtain ⟨hs, -, -⟩ := s.2
  exact hs.1.continuous

/-- **Uniqueness up to a scalar**: two identifications differ by a number, if every stable bundle
is glued and the points where some section is not zero form a connected set. -/
theorem exists_smul_eq_of_isThetaIdentification [FiniteDimensional ℂ (Q.verlindeFibre k h hh)]
    (he : Q.IsThetaIdentification hN k h hh e) (he' : Q.IsThetaIdentification hN k h hh e')
    (hglue : ∀ ρ : IrreducibleRep g N 0, ∃ w,
      IsGluingOf (mirrorMarking h) (fun x => ρ.holonomy (FreeGroup.of x)) w)
    (hconn : IsPreconnected {p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g N 0} |
      ∃ s : Q.verlindeFibre k h hh, s.1 p ≠ 0}) :
    ∃ a : ℂˣ, ∀ s, e' s = (a : ℂ) • e s := by
  obtain ⟨a, ha⟩ := exists_eq_smul_of_zero_iff continuous_verlindeFibre hconn
    (e'.trans e.symm) fun p s => by
      obtain ⟨ρ, hρ⟩ : ∃ ρ : IrreducibleRep g N 0, Q.projIrr p = ρ.toModuli := by
        obtain ⟨ρ, hρ, hq⟩ := p.2
        exact ⟨⟨ρ, hρ⟩, Subtype.ext hq.symm⟩
      obtain ⟨w, hw⟩ := hglue ρ
      exact apply_eq_zero_iff_of_isThetaIdentification he he' hw hρ s
  exact ⟨a, fun s => e.symm.injective (by simpa using ha s)⟩

end QuantisationTheory.ThetaGluing

end
