/-
Meridians and longitudes.
-/
import Canon.ThreeDIndex.Index
import Canon.Lemmas.ThreeDIndex.PeripheralRank

/-!
# Meridians and longitudes exist

For each torus cusp an integral basis of its cycles modulo its boundaries is carried by essential
multicurves on that cusp, and together these give a basis of the peripheral homology.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

open Classical in
/-- A function on the sides, kept on the cusp `h` only. -/
def onCusp (h : T.Cusp) (φ : T.Tet → Fin 4 → Fin 4 → ℤ) (t : T.Tet) (a b : Fin 4) : ℤ :=
  if T.cuspAt t a = h then φ t a b else 0

/-- A cycle kept on one cusp is a cycle there. -/
theorem onCusp_mem_cuspCycles (hi : ∀ t a, T.ideal t a) {φ : T.Tet → Fin 4 → Fin 4 → ℤ}
    (hφ : φ ∈ T.peripheralCycles) (h : T.Cusp) : onCusp h φ ∈ T.cuspCycles h := by
  refine (mem_cuspCycles_iff hi).2 ⟨⟨fun t a => ?_, fun t a => ?_, fun f a ha => ?_,
    fun t a _ hn => absurd (hi t a) hn⟩, fun t a hta b => if_neg hta⟩
  · simp [onCusp, hφ.1]
  · unfold onCusp
    split_ifs
    · exact hφ.2.1 t a
    · simp
  · unfold onCusp
    rw [cuspAt_perm ha]
    split_ifs
    · exact hφ.2.2.1 f a ha
    · simp

/-- The parts on the cusps add up. -/
theorem sum_onCusp (φ : T.Tet → Fin 4 → Fin 4 → ℤ) : ∑ h, onCusp h φ = φ := by
  funext t a b
  simp only [Finset.sum_apply, onCusp]
  rw [sum_eq_single (T.cuspAt t a) (fun h _ hne => if_neg hne.symm) (by simp), if_pos rfl]

/-- The part of a boundary on a cusp is a boundary there. -/
theorem onCusp_mem_range {φ : T.Tet → Fin 4 → Fin 4 → ℤ} (hφ : φ ∈ T.peripheralBoundaries)
    (h : T.Cusp) : onCusp h φ ∈ LinearMap.range (T.boundaryMap h) := by
  classical
  obtain ⟨u, rfl⟩ := hφ
  refine ⟨fun v => u v.1, ?_⟩
  funext t a b
  show T.sideFlux (T.vertexWeight _) t a b = onCusp h _ t a b
  unfold onCusp
  simp only [sideFlux]
  split_ifs with hh
  · refine sum_congr rfl fun π _ => ?_
    congr 1 <;>
    · unfold vertexWeight
      split_ifs with h1
      · exact dif_pos hh
      · rfl
  · have hz : ∀ c, T.vertexWeight
        (fun v => if _hv : CuspVertex.cusp T v = h then u v else 0) t a c = 0 := fun c => by
      unfold vertexWeight
      split_ifs with h1
      · exact dif_neg hh
      · rfl
    exact sum_eq_zero fun π _ => sub_eq_zero.2 ((hz _).trans (hz _).symm)

/-- The boundaries of one cusp are boundaries. -/
theorem range_boundaryMap_le {h : T.Cusp} {φ : T.Tet → Fin 4 → Fin 4 → ℤ}
    (hφ : φ ∈ LinearMap.range (T.boundaryMap h)) : φ ∈ T.peripheralBoundaries := by
  obtain ⟨u, rfl⟩ := hφ
  exact ⟨_, rfl⟩

/-- **Meridians and longitudes exist.** -/
theorem IsTorusCusped.exists_isPeripheralBasis (hT : T.IsTorusCusped) :
    ∃ μ lam, T.IsPeripheralBasis μ lam := by
  classical
  choose φ₁ φ₂ hφ₁ hφ₂ hspan hind using fun h => hT.exists_cusp_basis h
  have hcyc {h φ} (hφ : φ ∈ T.cuspCycles h) := ((mem_cuspCycles_iff hT.1.1).1 hφ).1
  have hoff {h φ} (hφ : φ ∈ T.cuspCycles h) := ((mem_cuspCycles_iff hT.1.1).1 hφ).2
  choose μ hμe hμc hμs using fun h =>
    exists_essential hT.1 ⟨φ₁ h, hcyc (hφ₁ h)⟩ (fun t a => T.cuspAt t a = h) (hoff (hφ₁ h))
  choose lam hle hlc hls using fun h =>
    exists_essential hT.1 ⟨φ₂ h, hcyc (hφ₂ h)⟩ (fun t a => T.cuspAt t a = h) (hoff (hφ₂ h))
  refine ⟨μ, lam, fun h => ⟨hμe h, hle h, fun t a c hne => ?_, fun t a c hne => ?_⟩, ?_⟩
  · exact not_not.1 fun hh => hne (hμs h t a c hh)
  · exact not_not.1 fun hh => hne (hls h t a c hh)
  let comb (c : T.Cusp → ℤ × ℤ) : T.peripheralCycles :=
    ∑ h, ((c h).1 • ⟨φ₁ h, hcyc (hφ₁ h)⟩ + (c h).2 • ⟨φ₂ h, hcyc (hφ₂ h)⟩)
  have hcomb (c : T.Cusp → ℤ × ℤ) :
      ∑ h, ((c h).1 • (μ h).homologyClass + (c h).2 • (lam h).homologyClass) =
        QuotientAddGroup.mk' _ (comb c) := by
    simp only [hμc, hlc, comb, map_sum, map_add, map_zsmul, QuotientAddGroup.mk'_apply]
  have hval (c : T.Cusp → ℤ × ℤ) (h : T.Cusp) :
      onCusp h (comb c).1 = (c h).1 • φ₁ h + (c h).2 • φ₂ h := by
    funext t a b
    have e : (comb c).1 t a b = ∑ h, ((c h).1 * φ₁ h t a b + (c h).2 * φ₂ h t a b) := by
      simp [comb, Finset.sum_apply]
    simp only [onCusp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
    split_ifs with hh
    · refine sum_eq_single h (fun h' _ hne => ?_) (by simp)
      rw [hoff (hφ₁ h') t a (hh ▸ hne.symm) b, hoff (hφ₂ h') t a (hh ▸ hne.symm) b]
      ring
    · rw [hoff (hφ₁ h) t a hh b, hoff (hφ₂ h) t a hh b]
      ring
  constructor
  · intro c c' hcc
    simp only [hcomb, QuotientAddGroup.mk'_apply] at hcc
    have hb := AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq.1 hcc)
    funext h
    have h1 := onCusp_mem_range hb h
    have h2 : onCusp h (((-comb c) + comb c' : T.peripheralCycles)).1 =
        ((c' h).1 - (c h).1) • φ₁ h + ((c' h).2 - (c h).2) • φ₂ h := by
      funext t a b
      have e1 := congrFun (congrFun (congrFun (hval c h) t) a) b
      have e2 := congrFun (congrFun (congrFun (hval c' h) t) a) b
      simp only [onCusp, AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul] at e1 e2 ⊢
      split_ifs with hh
      · rw [if_pos hh] at e1 e2; rw [e1, e2]; ring
      · rw [if_neg hh] at e1 e2; linear_combination e2 - e1
    rw [h2] at h1
    obtain ⟨ha, hb'⟩ := hind h _ _ h1
    exact Prod.ext (sub_eq_zero.1 ha).symm (sub_eq_zero.1 hb').symm
  · intro x
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
    choose a b hab using fun h => hspan h _ (onCusp_mem_cuspCycles hT.1.1 φ.2 h)
    refine ⟨fun h => (a h, b h), ?_⟩
    show ∑ h, _ = _
    rw [hcomb, QuotientAddGroup.mk'_apply]
    refine QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)
    have e : (-comb (fun h => (a h, b h)) + φ : T.peripheralCycles).1 =
        ∑ h, (onCusp h φ.1 - (a h • φ₁ h + b h • φ₂ h)) := by
      rw [sum_sub_distrib, sum_onCusp]
      simp only [comb, AddSubgroup.coe_add, AddSubgroup.coe_neg, AddSubgroup.val_finsetSum,
        AddSubgroupClass.coe_zsmul]
      abel
    rw [e]
    exact sum_mem fun h _ => range_boundaryMap_le (hab h)

end TuraevViro.GluedTetrahedra

end
