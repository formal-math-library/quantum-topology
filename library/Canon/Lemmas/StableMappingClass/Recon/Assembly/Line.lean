/-
Theories on a line.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Values

/-!
# Theories on a line

A theory on the line spanned by its unit `1`, with `η(1, 1) = θ`, is semisimple, and its classes
of degree zero are `θ^(1-g)` times the coordinates.

## Main definitions

* `StableMappingClass.Recon.lineEquiv`: the line as functions on one point.

## Main results

* `StableMappingClass.Recon.exists_lineCoord`: the coordinate on the line.
* `StableMappingClass.Recon.isSemisimple_of_line`, `StableMappingClass.Recon.degreeZero_of_line`.
-/

open Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F : UnitalCohFT M V} {θ : ℂ}

omit [FiniteDimensional ℂ V] in
/-- The coordinate on the line spanned by a nonzero vector. -/
theorem exists_lineCoord {one : V} (h0 : one ≠ 0) (h : Submodule.span ℂ {one} = ⊤) :
    ∃ φ : V →ₗ[ℂ] ℂ, (∀ v, φ v • one = v) ∧ φ one = 1 := by
  let e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ V one)
    ⟨fun x y hxy => smul_left_injective ℂ h0 hxy, fun v => Submodule.mem_span_singleton.1
      (h.symm ▸ Submodule.mem_top : v ∈ Submodule.span ℂ {one})⟩
  exact ⟨e.symm, fun v => e.apply_symm_apply v,
    e.symm_apply_eq.2 (one_smul ℂ one).symm⟩

variable (φ : V →ₗ[ℂ] ℂ) (hφ : ∀ v, φ v • F.unit = v)

/-- The line identified with the functions on one point. -/
def lineEquiv (hφ1 : φ F.unit = 1) : V ≃ₗ[ℂ] (Fin 1 → ℂ) where
  toFun v _ := φ v
  map_add' u w := funext fun _ => map_add φ u w
  map_smul' c u := funext fun _ => map_smul φ c u
  invFun x := x 0 • F.unit
  left_inv := hφ
  right_inv x := funext fun i => by
    show φ (x 0 • F.unit) = x i
    rw [map_smul, hφ1, smul_eq_mul, mul_one, Subsingleton.elim i 0]

include hφ

/-- The classes are multiples of those at the unit. -/
theorem omega_eq_prod_smul (g n : ℕ) (v : Fin n → V) :
    F.omega g n v = (∏ i, φ (v i)) • F.omega g n fun _ => F.unit := by
  conv_lhs => rw [show v = fun i => φ (v i) • F.unit from funext fun i => (hφ (v i)).symm]
  exact (F.omega g n).map_smul_univ (fun i => φ (v i)) fun _ => F.unit

/-- The pairing on the line. -/
theorem pairing_eq_mul (hθ : F.pairing F.unit F.unit = θ) (u w : V) :
    F.pairing u w = θ * φ u * φ w := by
  conv_lhs => rw [← hφ u, ← hφ w]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hθ]
  ring

/-- **A theory on a line is semisimple.** -/
theorem isSemisimple_of_line (hθ : F.pairing F.unit F.unit = θ) (h0 : θ ≠ 0) (hφ1 : φ F.unit = 1)
    (h3 : PathConnectedSpace (M.space 0 3)) (hfin : Module.finrank ℂ V = 1) : F.IsSemisimple := by
  have hthree : ∀ u w x, F.threePoint ![u, w, x] = θ * φ u * φ w * φ x := fun u w x => by
    have hone : F.omega 0 3 (fun _ => F.unit) = θ • 1 := by
      rw [← hθ, ← F.omega_three F.unit F.unit]
      exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
    rw [UnitalCohFT.threePoint, dif_pos h3, LinearMap.compMultilinearMap_apply,
      omega_eq_prod_smul φ hφ, hone, map_smul, map_smul, valueAt_unit, Fin.prod_univ_three]
    simp
    ring
  have hmul : ∀ u w, φ (F.mul u w) = φ u * φ w := fun u w => by
    have h : F.pairing (F.mul u w) F.unit = F.threePoint ![u, w, F.unit] := by
      rw [UnitalCohFT.mul, LinearMap.BilinForm.apply_toDual_symm_apply,
        MultilinearMap.toLinearMap_apply]
      congr 1
      funext i
      fin_cases i <;> simp [Function.update]
    rw [pairing_eq_mul φ hφ hθ, hthree, hφ1, mul_one, mul_one] at h
    exact mul_left_cancel₀ h0 (by linear_combination h)
  let e := lineEquiv φ hφ hφ1
  have hss : ∀ d, d = 1 →
      ∃ e : V ≃ₗ[ℂ] (Fin d → ℂ), ∀ u w, e (F.mul u w) = e u * e w := fun d hd => by
    subst hd
    exact ⟨e, fun u w => funext fun _ => hmul u w⟩
  exact hss _ hfin

/-- **The classes of degree zero on a line.** -/
theorem degreeZero_of_line (H : IntersectionFacts M) (hF : F.IsSemisimple)
    (hθ : F.pairing F.unit F.unit = θ) (hφ1 : φ F.unit = 1) (hfin : Module.finrank ℂ V = 1)
    {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → V) :
    F.degreeZero.omega g n v = (θ ^ (1 - (g : ℤ)) * ∏ i, φ (v i)) • 1 := by
  obtain ⟨f⟩ := exists_frame H.pathConnectedSpace_zero_three hF
  have hr : f.rank = 1 := by
    rw [← hfin, LinearEquiv.finrank_eq f.coord, Module.finrank_fin_fun]
  have hsub : Subsingleton (Fin f.rank) := by rw [hr]; infer_instance
  let a : Fin f.rank := Fin.cast hr.symm 0
  have hc : ∀ u, f.coord u a = φ u := fun u => by
    conv_lhs => rw [← hφ u, map_smul, Pi.smul_apply, f.coord_unit, smul_eq_mul, mul_one]
  have hth : f.theta a = θ := by
    rw [← hθ, f.pairing_eq, Fintype.sum_eq_single a fun b hb => (hb (Subsingleton.elim b a)).elim,
      hc, hφ1, mul_one, mul_one]
  rw [H.hasTQFTValues f g n h v, Frame.tqftValue,
    Fintype.sum_eq_single a fun b hb => (hb (Subsingleton.elim b a)).elim, hth]
  simp only [hc]

end StableMappingClass.Recon
