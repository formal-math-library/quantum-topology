/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Soergel.Basic
import Canon.Lemmas.Soergel.Hochschild
import Canon.Lemmas.Soergel.MellitComplex
import Canon.Lemmas.Soergel.PolynomialDegree
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Mellit's homology of a complex outside the category of the source

Every complex of graded bimodules has a largest part on which the symmetric polynomials act alike
from both sides, and Mellit's homology of the complex is that of this part.

## Main results

* `Soergel.exists_balanced_mellitHHH`.
-/

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The homogeneous parts of a symmetric polynomial are symmetric, so the balanced part is a sum of
homogeneous ones. -/
private theorem proj_mem_balancedPart (M : BimoduleComplex k n) (p : ℤ × ℤ) {m : M.carrier}
    (hm : m ∈ M.balancedPart) :
    Internal.proj (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal p m ∈ M.balancedPart := by
  intro f hf
  have shift (e : ℤ) (T : Module.End k M.carrier)
      (hT : ∀ a b v, v ∈ M.piece a b → T v ∈ M.piece (a + e) b) (v : M.carrier) :
      Internal.proj (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal (p.1 + e, p.2) (T v) =
        T (Internal.proj (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal p v) := by
    refine Internal.induction_of_isInternal _ M.isInternal
      (motive := fun v => Internal.proj (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal
        (p.1 + e, p.2) (T v) = T (Internal.proj _ M.isInternal p v)) (by simp) (fun q v hv => ?_)
      (fun v w hv hw => by simp only [map_add, hv, hw]) v
    rcases eq_or_ne p q with rfl | hpq
    · rw [Internal.proj_of_mem _ M.isInternal hv,
        Internal.proj_of_mem _ M.isInternal (i := (p.1 + e, p.2)) (hT _ _ _ hv)]
    · rw [Internal.proj_of_mem_ne _ M.isInternal hpq hv, map_zero]
      refine Internal.proj_of_mem_ne _ M.isInternal (j := (q.1 + e, q.2)) (fun h => hpq ?_)
        (hT _ _ _ hv)
      exact Prod.ext (add_right_cancel (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  rw [← MvPolynomial.sum_homogeneousComponent f, map_sum, map_sum, LinearMap.sum_apply,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hs : (MvPolynomial.homogeneousComponent d f).IsSymmetric := fun e => by
    rw [MvPolynomial.rename_homogeneousComponent, hf e]
  have hp : MvPolynomial.homogeneousComponent d f ∈ polyPiece k n (2 * d) := by
    refine (mem_polyPiece_iff k n).2 fun e he => ?_
    rw [MvPolynomial.coeff_homogeneousComponent] at he
    rw [(ite_ne_right_iff.1 he).1]
  rw [← shift (2 * d) (lact M _) (fun a b v hv => polyAct_mem M.xl M.xl_comm (M.piece · b)
      (fun i a => M.xl_mem i a b) hp hv), hm _ hs,
    shift (2 * d) (ract M _) (fun a b v hv => polyAct_mem M.xr M.xr_comm (M.piece · b)
      (fun i a => M.xr_mem i a b) hp hv)]

/-- A map of complexes onto the balanced part induces an isomorphism in Mellit's homology. -/
theorem nonempty_linearEquiv_mellitHHH_of_range_eq {M N : BimoduleComplex k n}
    (ι : N.carrier →ₗ[k] M.carrier) (hι : Function.Injective ι)
    (hl : ∀ i m, ι (N.xl i m) = M.xl i (ι m)) (hr : ∀ i m, ι (N.xr i m) = M.xr i (ι m))
    (hd : ∀ m, ι (N.d m) = M.d (ι m)) (hp : ∀ a b, N.piece a b = (M.piece a b).comap ι)
    (hrange : LinearMap.range ι = M.balancedPart) (a j b : ℤ) :
    Nonempty (mellitHHH N a j b ≃ₗ[k] mellitHHH M a j b) := by
  have hmem (m : N.carrier) : ι m ∈ M.balancedPart := hrange ▸ LinearMap.mem_range_self ι m
  have hN (m : N.carrier) : m ∈ N.balancedPart := fun f hf => hι (by
    rw [comp_lact N M ι hl, comp_ract N M ι hr, hmem m f hf])
  let e : N.balancedPart ≃ₗ[k] M.balancedPart := LinearEquiv.ofBijective
    ((ι ∘ₗ N.balancedPart.subtype).codRestrict _ fun m => hmem m)
    ⟨fun m m' h => Subtype.ext (hι (congrArg Subtype.val h)), fun m => by
      obtain ⟨x, hx⟩ := hrange.ge m.2
      exact ⟨⟨x, hN x⟩, Subtype.ext hx⟩⟩
  have he' (m : N.balancedPart) : (e m : M.carrier) = ι m := rfl
  let E : N.MellitCochains ≃ₗ[k] M.MellitCochains := LinearEquiv.piCongrRight fun p =>
    LinearEquiv.alternatingMapCongrRight e
  have he (v : mellitSpace k n) (m : N.balancedPart) :
      e (N.mellitTheta v m) = M.mellitTheta v (e m) := by
    induction v using Submodule.Quotient.induction_on with
    | _ c =>
      refine Subtype.ext ?_
      rw [coe_mellitTheta_mk, he', coe_mellitTheta_mk, map_sum]
      simp only [map_smul, theta, LinearMap.sub_apply, map_sub, hl, hr, he']
  have hD (φ : N.MellitCochains) : M.mellitD (E φ) = E (N.mellitD φ) := by
    funext p
    cases p with
    | zero => exact (congrFun (map_zero E) 0).symm
    | succ p =>
      ext v
      change ((∑ i : Fin (p + 1), (-1) ^ (i : ℕ) • M.mellitTheta (v i) (e (φ p (i.removeNth v))) :
        M.balancedPart) : M.carrier) = e (∑ i : Fin (p + 1), (-1) ^ (i : ℕ) •
          N.mellitTheta (v i) (φ p (i.removeNth v)))
      simp only [map_sum, map_zsmul, he]
  have hE (φ : N.MellitCochains) : M.mellitCompD (E φ) = E (N.mellitCompD φ) := by
    funext p
    ext v
    exact (hd (φ p v)).symm
  have hC (j b : ℤ) : (N.mellitCochain a j b).map E.toLinearMap = M.mellitCochain a j b := by
    have hpiece (c : ℤ) (m : N.balancedPart) :
        (m : N.carrier) ∈ N.piece c b ↔ (e m : M.carrier) ∈ M.piece c b := by
      rw [hp, Submodule.mem_comap, he']
    ext φ
    constructor
    · rintro ⟨φ, hφ, rfl⟩ p
      refine ⟨fun v => (hpiece _ _).1 ((hφ p).1 v), fun hp => ?_⟩
      change LinearEquiv.alternatingMapCongrRight e (φ p) = 0
      rw [(hφ p).2 hp, map_zero]
    · intro hφ
      refine ⟨E.symm φ, fun p => ⟨fun v => (hpiece _ _).2 ?_, fun hp => ?_⟩, E.apply_symm_apply φ⟩
      · change (e (e.symm (φ p v)) : M.carrier) ∈ _
        rw [e.apply_symm_apply]
        exact (hφ p).1 v
      · change (LinearEquiv.alternatingMapCongrRight e).symm (φ p) = 0
        rw [(hφ p).2 hp, map_zero]
  let F (b : ℤ) : N.mellitHochschildCohomology a j b ≃ₗ[k] M.mellitHochschildCohomology a j b :=
    subquotientEquiv E _ _ _ _
      (by
        unfold mellitCocycle
        rw [Submodule.map_inf _ E.injective, hC, map_ker_of_comm E E _ _ hD])
      (by
        unfold mellitCoboundary
        rw [← hC, ← Submodule.map_comp, ← Submodule.map_comp]
        exact congrArg (Submodule.map · _) (LinearMap.ext fun φ => (hD φ).symm))
  have hF (b b' : ℤ) (h : b + 1 = b') (x : N.mellitHochschildCohomology a j b) :
      M.mellitHochschildMap a j b b' h (F b x) = F b' (N.mellitHochschildMap a j b b' h x) := by
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg (Submodule.Quotient.mk (p := (M.mellitCoboundary a j b').submoduleOf
      (M.mellitCocycle a j b'))) (Subtype.ext (hE φ.1))
  exact ⟨(mellitHHHHomologyEquiv N a j b).trans ((subquotientEquiv (F b) _ _ _ _
    (map_ker_of_comm (F b) (F (b + 1)) _ _ (hF b (b + 1) rfl))
    (map_range_of_comm (F (b - 1)) (F b) _ _ (hF (b - 1) b (sub_add_cancel b 1)))).trans
      (mellitHHHHomologyEquiv M a j b).symm)⟩

/-- **The value outside the category of the source.**  Every complex `M` has a largest part `N` on
which the symmetric polynomials act alike from both sides, and Mellit's homology of `M` is that of
`N`. -/
theorem exists_balanced_mellitHHH (M : BimoduleComplex k n) :
    ∃ (N : BimoduleComplex k n) (ι : N.carrier →ₗ[k] M.carrier),
      Function.Injective ι ∧ (∀ i m, ι (N.xl i m) = M.xl i (ι m)) ∧
      (∀ i m, ι (N.xr i m) = M.xr i (ι m)) ∧ (∀ m, ι (N.d m) = M.d (ι m)) ∧
      (∀ a b, N.piece a b = (M.piece a b).comap ι) ∧
      (∀ m, m ∈ LinearMap.range ι ↔
        ∀ f : MvPolynomial (Fin n) k, f.IsSymmetric → lact M f m = ract M f m) ∧
      ∀ a j b, Nonempty (mellitHHH N a j b ≃ₗ[k] mellitHHH M a j b) := by
  let N : BimoduleComplex k n :=
    { carrier := M.balancedPart
      xl := fun i => (M.xl i).restrict fun _ => M.map_mem_balancedPart (M.xl i) (M.xl_comm_apply i)
        (M.xl_xr_comm_apply i)
      xr := fun i => (M.xr i).restrict fun _ => M.map_mem_balancedPart (M.xr i)
        (fun j m => (M.xl_xr_comm_apply j i m).symm) (M.xr_comm_apply i)
      xl_comm := fun i j => LinearMap.ext fun m => Subtype.ext (M.xl_comm_apply i j m)
      xr_comm := fun i j => LinearMap.ext fun m => Subtype.ext (M.xr_comm_apply i j m)
      xl_xr_comm := fun i j => LinearMap.ext fun m => Subtype.ext (M.xl_xr_comm_apply i j m)
      piece := fun a b => (M.piece a b).comap M.balancedPart.subtype
      isInternal := by
        let π (p : ℤ × ℤ) := (Internal.proj (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal
          p).restrict (p := M.balancedPart) (q := M.balancedPart) fun _ => proj_mem_balancedPart M p
        refine Internal.isInternal_of_proj _ (eq_top_iff.2 fun m _ => ?_) π
          (fun p m hm => Subtype.ext (Internal.proj_of_mem _ M.isInternal hm))
          fun p q hpq m hm => Subtype.ext (Internal.proj_of_mem_ne _ M.isInternal hpq hm)
        obtain ⟨s, hs⟩ := Internal.exists_finset_sum_proj _ M.isInternal (m : M.carrier)
        rw [show m = ∑ p ∈ s, π p m from Subtype.ext (by rw [Submodule.coe_sum]; exact hs)]
        exact sum_mem fun p _ => Submodule.mem_iSup_of_mem p (Internal.proj_mem _ M.isInternal p _)
      xl_mem := fun i a b m => M.xl_mem i a b m
      xr_mem := fun i a b m => M.xr_mem i a b m
      d := M.balancedD
      d_xl := fun i => LinearMap.ext fun m => Subtype.ext (M.d_xl_apply i m)
      d_xr := fun i => LinearMap.ext fun m => Subtype.ext (M.d_xr_apply i m)
      d_mem := fun a b m => M.d_mem a b m
      d_comp_d := LinearMap.ext fun m => Subtype.ext (M.d_d_apply m) }
  have hr : LinearMap.range M.balancedPart.subtype = M.balancedPart := Submodule.range_subtype _
  exact ⟨N, M.balancedPart.subtype, Subtype.val_injective, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => rfl, fun _ _ => rfl, fun m => by rw [hr]; rfl,
    nonempty_linearEquiv_mellitHHH_of_range_eq (N := N) M.balancedPart.subtype
      Subtype.val_injective (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) hr⟩

end Soergel

end
