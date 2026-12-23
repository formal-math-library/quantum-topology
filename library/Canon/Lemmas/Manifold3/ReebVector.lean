/-
The Reeb vector of a contact form exists and is unique, and so is the Reeb flow.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Manifold3.ReebOrbit
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Tactic

/-!
# The Reeb vector field

At every point a positive contact form of an oriented three-manifold has exactly one Reeb vector.
A Reeb flow moves every point along a smooth vector field, so on a Hausdorff manifold without
boundary any two of them are equal, and Reeb trajectories through one point differ by a shift.
-/

universe u

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace Manifold3.Reeb

/-- Euclidean three-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- For a volume form `a ∧ η` on three-space, a vector killed by `a` and by contraction with `η`
is zero. -/
theorem eq_zero_of_wedge_ne_zero (a : E3 → ℝ) (η : E3 [⋀^Fin 2]→L[ℝ] ℝ)
    (Ω : E3 [⋀^Fin 3]→L[ℝ] ℝ)
    (hΩ : ∀ p q r : E3, Ω ![p, q, r] = a p * η ![q, r] - a q * η ![p, r] + a r * η ![p, q])
    (b : Basis (Fin 3) ℝ E3) (hb : Ω b ≠ 0) (u : E3) (hu : a u = 0)
    (hη : ∀ w, η ![u, w] = 0) : u = 0 := by
  have hskew : ∀ w, η ![w, u] = 0 := fun w => by
    have h := η.toAlternatingMap.map_swap (![u, w] : Fin 2 → E3)
      (show (0 : Fin 2) ≠ 1 by decide)
    have e : (![u, w] : Fin 2 → E3) ∘ Equiv.swap (0 : Fin 2) 1 = ![w, u] := by
      funext i; fin_cases i <;> rfl
    rw [e] at h
    exact h.trans (neg_eq_zero.2 (hη w))
  refine b.ext_elem fun i => ?_
  have hdet : Ω (Function.update b i u) = Ω b * b.repr u i := by
    have h := congrArg (fun f => f (Function.update b i u))
      (Ω.toAlternatingMap.eq_smul_basis_det b)
    simp only [AlternatingMap.smul_apply, ContinuousAlternatingMap.coe_toAlternatingMap,
      smul_eq_mul] at h
    rw [h, b.det_apply, Matrix.det_fin_three]
    fin_cases i <;> simp [Basis.toMatrix_apply]
  have hzero : Ω (Function.update b i u) = 0 := by
    have h3 : ∀ v : Fin 3 → E3, v = ![v 0, v 1, v 2] := fun v => by
      funext j; fin_cases j <;> rfl
    rw [h3 (Function.update b i u), hΩ]
    fin_cases i <;> simp [hu, hη, hskew]
  rw [hzero] at hdet
  simpa using (mul_eq_zero.1 hdet.symm).resolve_left hb

/-- At each point of a manifold with a positive contact form `α`, the tensor `α ∧ dα` is non-zero
on some basis and is given on three vectors by the three terms of the wedge product. -/
theorem exists_wedge (hα : IsContactForm o α) (x : M) :
    ∃ (Ω : E3 [⋀^Fin 3]→L[ℝ] ℝ) (b : Basis (Fin 3) ℝ E3), 0 < Ω b ∧
      ∀ p q r : E3, Ω ![p, q, r] =
        α x (fun _ => p) * Manifold.extDeriv (𝓡 3) α x ![q, r]
          - α x (fun _ => q) * Manifold.extDeriv (𝓡 3) α x ![p, r]
          + α x (fun _ => r) * Manifold.extDeriv (𝓡 3) α x ![p, q] := by
  have hfin : finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  let b₀ : Basis (Fin (finrank ℝ E3)) ℝ E3 := finBasis ℝ E3
  have : Nonempty (Fin (finrank ℝ E3)) := ⟨finCongr hfin.symm 0⟩
  let b : Basis (Fin (finrank ℝ E3)) ℝ E3 := b₀.adjustToOrientation (o.toFun x)
  refine ⟨Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α
    (Manifold.extDeriv (𝓡 3) α) x, b.reindex (finCongr hfin), ?_, fun p q r => ?_⟩
  · have h := hα.2 x b (b₀.orientation_adjustToOrientation (o.toFun x))
    have e : (b.reindex (finCongr hfin) : Fin 3 → E3) = fun i => b (finCongr hfin.symm i) := by
      funext i; simp
    exact lt_of_lt_of_eq h (congrArg _ e.symm)
  · have h1 : ∀ d : E3, (fun _ => d) = (![d] : Fin 1 → E3) := fun d => by
      funext i; fin_cases i; rfl
    rw [h1 p, h1 q, h1 r]
    exact Manifold.wedgeOne_apply_two (I := 𝓡 3) (M := M) (ContinuousLinearMap.mul ℝ ℝ) α
      (Manifold.extDeriv (𝓡 3) α) x p q r

/-- A positive contact form has exactly one Reeb vector at every point. -/
theorem existsUnique_isReebVector (hα : IsContactForm o α) (x : M) :
    ∃! v : E3, IsReebVector α x v := by
  obtain ⟨Ω, b, hb, hΩ⟩ := exists_wedge hα x
  let a : E3 →ₗ[ℝ] ℝ :=
    { toFun := fun v => α x (fun _ => v)
      map_add' := fun v w => by
        have h := (show E3 [⋀^Fin 1]→L[ℝ] ℝ from α x).map_update_add (fun _ => v) 0 v w
        have e : ∀ y z : E3, Function.update (fun _ : Fin 1 => y) 0 z = fun _ => z := fun y z => by
          funext i; fin_cases i; simp
        rw [e, e, e] at h
        exact h
      map_smul' := fun c v => by
        have h := (show E3 [⋀^Fin 1]→L[ℝ] ℝ from α x).map_update_smul (fun _ => v) 0 c v
        have e : ∀ y z : E3, Function.update (fun _ : Fin 1 => y) 0 z = fun _ => z := fun y z => by
          funext i; fin_cases i; simp
        rw [e, e] at h
        exact h }
  let η : E3 [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α x
  have hadd : ∀ p q w : E3, η ![p + q, w] = η ![p, w] + η ![q, w] := fun p q w => by
    have h := η.map_update_add (![p, w] : Fin 2 → E3) 0 p q
    have e : ∀ z : E3, Function.update (![p, w] : Fin 2 → E3) 0 z = ![z, w] := fun z => by
      funext i; fin_cases i <;> simp
    rw [e, e, e] at h
    exact h
  have hsmul : ∀ (c : ℝ) (p w : E3), η ![c • p, w] = c * η ![p, w] := fun c p w => by
    have h := η.map_update_smul (![p, w] : Fin 2 → E3) 0 c p
    have e : ∀ z : E3, Function.update (![p, w] : Fin 2 → E3) 0 z = ![z, w] := fun z => by
      funext i; fin_cases i <;> simp
    rw [e, e, smul_eq_mul] at h
    exact h
  have hsw : ∀ p q : E3, η ![q, p] = -η ![p, q] := fun p q => by
    have h := η.toAlternatingMap.map_swap (![p, q] : Fin 2 → E3)
      (show (0 : Fin 2) ≠ 1 by decide)
    have e : (![p, q] : Fin 2 → E3) ∘ Equiv.swap (0 : Fin 2) 1 = ![q, p] := by
      funext i; fin_cases i <;> rfl
    rw [e] at h
    exact h
  have hself : ∀ p : E3, η ![p, p] = 0 := fun p => by linarith [hsw p p]
  let u : E3 := η ![b 1, b 2] • b 0 + η ![b 2, b 0] • b 1 + η ![b 0, b 1] • b 2
  have hau : a u = Ω b := by
    have e : (b : Fin 3 → E3) = ![b 0, b 1, b 2] := by funext i; fin_cases i <;> rfl
    rw [e, hΩ]
    simp only [u, map_add, map_smul, smul_eq_mul]
    show η ![b 1, b 2] * a (b 0) + η ![b 2, b 0] * a (b 1) + η ![b 0, b 1] * a (b 2) =
      a (b 0) * η ![b 1, b 2] - a (b 1) * η ![b 0, b 2] + a (b 2) * η ![b 0, b 1]
    rw [hsw (b 0) (b 2)]
    ring
  have hηb : ∀ j, η ![u, b j] = 0 := fun j => by
    simp only [u, hadd, hsmul]
    fin_cases j <;> simp [hself, hsw (b 0) (b 1), hsw (b 1) (b 2), hsw (b 2) (b 0)] <;> ring
  have hηu : ∀ w, η ![u, w] = 0 := fun w => by
    let f : E3 →ₗ[ℝ] ℝ :=
      { toFun := fun w => η ![u, w]
        map_add' := fun p q => by rw [hsw _ u, hadd, neg_add, ← hsw, ← hsw]
        map_smul' := fun c p => by
          rw [hsw _ u, hsmul, hsw u p, RingHom.id_apply, smul_eq_mul]
          ring }
    exact LinearMap.congr_fun (b.ext (f₁ := f) (f₂ := 0) fun j => hηb j) w
  refine ⟨(Ω b)⁻¹ • u, ⟨?_, fun w => ?_⟩, fun v hv => ?_⟩
  · show a ((Ω b)⁻¹ • u) = 1
    rw [map_smul, hau, smul_eq_mul, inv_mul_cancel₀ hb.ne']
  · exact (hsmul (Ω b)⁻¹ u w).trans (by rw [hηu w, mul_zero])
  · refine sub_eq_zero.1 (eq_zero_of_wedge_ne_zero a η Ω hΩ b hb.ne' _ ?_ fun w => ?_)
    · rw [map_sub, map_smul, hau, smul_eq_mul, inv_mul_cancel₀ hb.ne']
      exact sub_eq_zero.2 hv.1
    · have h1 : η ![v, w] = 0 := hv.2 w
      rw [sub_eq_add_neg, hadd, h1, ← neg_one_smul ℝ, hsmul, hsmul, hηu]
      ring

/-- The Reeb field of a contact form: the Reeb vector at each point. -/
def field (hα : IsContactForm o α) (x : M) : TangentSpace (𝓡 3) x :=
  (existsUnique_isReebVector hα x).choose

/-- A Reeb vector is the value of the Reeb field. -/
theorem eq_field (hα : IsContactForm o α) {x : M} {v : TangentSpace (𝓡 3) x}
    (hv : IsReebVector α x v) : v = field hα x :=
  (existsUnique_isReebVector hα x).choose_spec.2 v hv

/-- A Reeb trajectory is an integral curve of the Reeb field. -/
theorem isMIntegralCurve_field (hα : IsContactForm o α) {γ : ℝ → M}
    (hγ : IsReebTrajectory α γ) : IsMIntegralCurve γ (field hα) := fun t => by
  have h := (hγ.1 t).hasMFDerivAt
  rw [← eq_field hα (hγ.2 t)]
  refine h.congr_mfderiv ?_
  exact ContinuousLinearMap.ext_ring (one_smul ℝ _).symm

/-- When there is a Reeb flow the Reeb field is smooth. -/
theorem contMDiff_field (hα : IsContactForm o α) {φ : ℝ → M → M} (hφ : IsReebFlow α φ) :
    ContMDiff (𝓡 3) (𝓡 3).tangent 1 fun x => (⟨x, field hα x⟩ : TangentBundle (𝓡 3) M) := by
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)).tangent (𝓡 3).tangent 1
      (tangentMap (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) fun p : ℝ × M => φ p.1 p.2) :=
    hφ.1.contMDiff_tangentMap (by decide)
  have hι : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)).tangent 1 fun x : M =>
      (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ (𝓡 3) M).symm
        ((⟨0, 1⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ),
          (Bundle.zeroSection E3 (TangentSpace (𝓡 3) : M → Type _) x)) :=
    contMDiff_equivTangentBundleProd_symm.comp
      (contMDiff_const.prodMk (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : M → Type _)))
  refine (hF.comp hι).congr fun x => ?_
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3)
      (fun p : ℝ × M => φ p.1 p.2) (0, x) := (hφ.1.mdifferentiable (by simp)) _
  have hm := mfderiv_prod_eq_add_apply hd (v := ((1 : ℝ), (0 : E3)))
  have hv : field hα (φ 0 x) = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => φ t x) 0 (1 : ℝ) :=
    (eq_field hα ((hφ.2.2 x).2 0)).symm
  have he : (⟨φ 0 x, field hα (φ 0 x)⟩ : TangentBundle (𝓡 3) M) = ⟨x, field hα x⟩ :=
    congrArg (fun y => (⟨y, field hα y⟩ : TangentBundle (𝓡 3) M)) (hφ.2.1 x)
  refine he.symm.trans (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
  rw [hv]
  refine Eq.trans ?_ hm.symm
  simp only
  exact (add_zero _).symm.trans (congrArg (_ + ·) (map_zero _).symm)

/-- Two Reeb trajectories that meet at one time are equal, if there is a Reeb flow. -/
theorem trajectory_eq [T2Space M] (hα : IsContactForm o α)
    {φ : ℝ → M → M} (hφ : IsReebFlow α φ) {γ γ' : ℝ → M} (hγ : IsReebTrajectory α γ)
    (hγ' : IsReebTrajectory α γ') {t₀ : ℝ} (h : γ t₀ = γ' t₀) : γ = γ' :=
  isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (contMDiff_field hα hφ)
    (isMIntegralCurve_field hα hγ) (isMIntegralCurve_field hα hγ') h

/-- A contact form has at most one Reeb flow. -/
theorem flow_unique [T2Space M] (hα : IsContactForm o α) {φ ψ : ℝ → M → M}
    (hφ : IsReebFlow α φ) (hψ : IsReebFlow α ψ) : φ = ψ := by
  funext t x
  exact congrFun (trajectory_eq hα hφ (hφ.2.2 x) (hψ.2.2 x)
    ((hφ.2.1 x).trans (hψ.2.1 x).symm)) t

end Manifold3.Reeb
