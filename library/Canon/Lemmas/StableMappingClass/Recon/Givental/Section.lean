/-
A theory on the sections of forgetting a third point.
-/
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Section
import Canon.Lemmas.StableMappingClass.Recon.Stable.Handle

/-!
# A theory on the sections

On the one point space `M(0, 3)` a theory is its three point numbers, so on the section at a
point of `M(g, 2)` in `M(g, 3)` it is the class at the product of the two vectors glued there.

## Main results

* `StableMappingClass.Recon.omega_zero_three`: the class on `M(0, 3)`.
* `StableMappingClass.Recon.pullback_sectionMap_omega_zero`,
  `StableMappingClass.Recon.pullback_sectionMap_omega_one`: the classes on the two sections.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F : UnitalCohFT M V} (f : Frame F) [Subsingleton (M.space 0 3)]

/-- A class on a one point space has degree zero. -/
theorem degreeZero_of_subsingleton (x : ComplexCohomology (M.space 0 3)) :
    ComplexCohomology.degreeZero (M.space 0 3) x = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb]
  | of k a =>
    rw [← DirectSum.lof_eq_of ℂ]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact (ComplexCohomology.degreeZero_of 0 a).trans (if_pos rfl)
    · have := subsingleton_singularCohomology_of_totallyDisconnectedSpace ℂ (M.space 0 3) ℂ hk.ne'
      rw [Subsingleton.elim a 0, map_zero, map_zero]

/-- **The class on `M(0, 3)`.** -/
theorem omega_zero_three [Nonempty (M.space 0 3)] (v : Fin 3 → V) :
    F.omega 0 3 v = f.tqftValue 0 v • 1 :=
  (degreeZero_of_subsingleton (F.omega 0 3 v)).symm.trans (f.hasTQFTValues_zero_three v)

omit [Subsingleton (M.space 0 3)] in
/-- The idempotents weighted by the values at the dual ones. -/
theorem sum_tqftValue_smul_basis (g : ℕ) {n : ℕ} (w : Fin n → V) :
    ∑ i, f.tqftValue g (Fin.snoc w (F.pairing.dualBasis F.pairing_nondegenerate f.basis i)) •
      f.basis i = f.handleVector g w := by
  refine f.coord.injective (funext fun a => ?_)
  have h := f.sum_mul_tqftValue_dual g (LinearMap.proj a ∘ₗ f.coord.toLinearMap) w
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply] at h
  rw [← h, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- A theory on a section, before naming the point. -/
theorem pullback_sectionMap_omega {G : ℕ} (h : 2 < 2 * G + 2) (i : Fin 2) (pt : M.space 0 3)
    (u : Fin 3 → V) :
    ComplexCohomology.pullback (sectionMap M (g := G) (m := 1) i pt) (F.omega G 3 u) =
      F.omega G 2 (![u (Equiv.swap i.castSucc 1 0),
        f.handleVector 0 ![u (Equiv.swap i.castSucc 1 1), u (Equiv.swap i.castSucc 1 2)]] ∘
          Equiv.swap i 1) := by
  have : Nonempty (M.space 0 3) := ⟨pt⟩
  set σ := Equiv.swap i.castSucc (1 : Fin 3) with hσ
  rw [sectionMap, ← singularCohomologyRingMap_map, ← singularCohomologyRingMap_map]
  show ComplexCohomology.pullback _ (ComplexCohomology.pullback
    (M.glueSep (g₁ := G) (n₁ := 1) (g₂ := 0) (n₂ := 2) (Nat.add_zero G) rfl).hom
      (ComplexCohomology.pullback (M.relabel σ).hom (F.omega G 3 u))) = _
  rw [F.omega_relabel (by omega), F.omega_glueSep (Nat.add_zero G) (show 1 + 2 = 3 from rfl)
    (by omega) (by omega) f.basis, map_sum, ← F.omega_relabel h (Equiv.swap i 1),
    ← sum_tqftValue_smul_basis f 0]
  have hv : ∀ x : V, (![u (σ 0), x] : Fin 2 → V) = Function.update ![u (σ 0), 0] 1 x := fun x => by
    funext j; fin_cases j <;> simp
  rw [hv, MultilinearMap.map_update_sum (F.omega G 2), map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [MultilinearMap.map_update_smul, ← hv, omega_zero_three f, map_smul, map_one, map_mul,
    map_smul, map_one, mul_smul_one, singularCohomologyRingMap_map, map_smul]
  refine congrArg₂ (fun (c : ℂ) (w : Fin 2 → V) => c •
    ComplexCohomology.pullback (M.relabel (g := G) (Equiv.swap i (Fin.last 1))).hom
      (F.omega G 2 w)) ?_ ?_
  · exact congrArg (f.tqftValue 0) (funext fun j => by fin_cases j <;> rfl)
  · funext j; fin_cases j <;> rfl

/-- **The section at the first point.** -/
theorem pullback_sectionMap_omega_zero {G : ℕ} (h : 2 < 2 * G + 2) (pt : M.space 0 3)
    (u : Fin 3 → V) :
    ComplexCohomology.pullback (sectionMap M (g := G) (m := 1) 0 pt) (F.omega G 3 u) =
      F.omega G 2 ![f.handleVector 0 ![u 0, u 2], u 1] := by
  rw [pullback_sectionMap_omega f h]
  refine congrArg (F.omega G 2) (funext fun j => ?_)
  fin_cases j <;> simp [Equiv.swap_apply_of_ne_of_ne]

/-- **The section at the second point.** -/
theorem pullback_sectionMap_omega_one {G : ℕ} (h : 2 < 2 * G + 2) (pt : M.space 0 3)
    (u : Fin 3 → V) :
    ComplexCohomology.pullback (sectionMap M (g := G) (m := 1) 1 pt) (F.omega G 3 u) =
      F.omega G 2 ![u 0, f.handleVector 0 ![u 1, u 2]] := by
  rw [pullback_sectionMap_omega f h]
  refine congrArg (F.omega G 2) (funext fun j => ?_)
  fin_cases j <;> simp

end StableMappingClass.Recon
