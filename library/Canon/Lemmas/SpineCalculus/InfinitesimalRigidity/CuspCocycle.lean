/-
Cocycles on the translations of a cusp and their model maps.
-/
import Canon.Lemmas.Hyperbolic.FibreLift
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.CuspSystem
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Periodize
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Covariance
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Normed.Module.Dual

/-!
# Cocycles on the translations of a cusp

On a cocompact lattice of translations a cocycle with values in traceless matrices whose lower
left entry vanishes at one non-trivial translation is, up to a coboundary, a multiple of the
conjugate of the translation on the parabolic line.  So it has the model map `β conj z N - v`,
whose energy density is constant.

## Main definitions

* `SpineCalculus.InfinitesimalRigidity.cuspModel`: the model in the coordinate of the cusp.
* `SpineCalculus.InfinitesimalRigidity.cuspMap`: the model in the space.

## Main results

* `SpineCalculus.InfinitesimalRigidity.exists_cuspMap_equivariant`: the model is equivariant.
* `SpineCalculus.InfinitesimalRigidity.exists_energyPair_cuspMap_le`: its density is bounded.
-/

noncomputable section

open Set Metric ComplexConjugate
open scoped MatrixGroups Topology

namespace SpineCalculus.InfinitesimalRigidity

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- The adjoint action of a translation. -/
theorem adVec_translationMatrix (l : ℂ) (v : Fin 3 → ℂ) :
    adVec (translationMatrix l) v = ![v 0 - 2 * l * v 1 - l ^ 2 * v 2, v 1 + l * v 2, v 2] := by
  ext i
  fin_cases i <;>
    simp [adVec, adjointMatrixHom, translationMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  ring

/-- The model in the coordinate of the cusp. -/
def cuspModel (β : ℂ) (v : Fin 3 → ℂ) (y : ℂ × ℝ) : Fin 3 → ℂ :=
  ![β * conj y.1, 0, 0] - v

/-- The model of a cusp with the coordinate `H`. -/
def cuspMap (H : SL(2, ℂ)) (β : ℂ) (v : Fin 3 → ℂ) (y : ℂ × ℝ) : Fin 3 → ℂ :=
  adVec H (cuspModel β v (coordinateMap ((moebius H)⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace) y))

/-- The model at a point given in the coordinate. -/
theorem cuspMap_coords (H : SL(2, ℂ)) (β : ℂ) (v : Fin 3 → ℂ) (p : UpperHalfSpace) :
    cuspMap H β v (coords (moebius H p)) = adVec H (cuspModel β v (coords p)) := by
  rw [cuspMap, coordinateMap_coords]
  exact congrArg (fun q => adVec H (cuspModel β v (coords q))) ((moebius H).symm_apply_apply p)

/-- The differential of the model. -/
def cuspModelDeriv (β : ℂ) : ℂ × ℝ →L[ℝ] Fin 3 → ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => ![β * conj w.1, 0, 0]
      map_add' := fun a b => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r a => by ext i; fin_cases i <;> simp [mul_left_comm] }

/-- The model of a cusp is smooth on the half-space. -/
theorem contDiffAt_cuspMap (H : SL(2, ℂ)) (β : ℂ) (v : Fin 3 → ℂ) {y : ℂ × ℝ} (hy : 0 < y.2) :
    ContDiffAt ℝ 2 (cuspMap H β v) y := by
  let A := adjointActL (H : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
  have h : ContDiffAt ℝ 2 (fun y => A (cuspModelDeriv β
      (coordinateMap ((moebius H)⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace) y) - v)) y :=
    A.contDiff.contDiffAt.comp y
      ((((cuspModelDeriv β).contDiff.contDiffAt).comp y (contDiffAt_coordinateMap _ hy)).sub
        contDiffAt_const)
  exact h

/-- **The density of the model is bounded** on the whole space. -/
theorem exists_energyPair_cuspMap_le (H : SL(2, ℂ)) (β : ℂ) (v : Fin 3 → ℂ) :
    ∃ C, ∀ q : UpperHalfSpace,
      energyPair (cuspMap H β v) (cuspMap H β v) (coords q) ≤ C := by
  refine ⟨∑ i, frobInner ![β * conj (tangentBasis i).1, 0, 0]
    ![β * conj (tangentBasis i).1, 0, 0], fun q => ?_⟩
  obtain ⟨p, rfl⟩ := (moebius H).surjective q
  have hM : DifferentiableAt ℝ (cuspMap H β v) (coords (moebius H p)) :=
    (contDiffAt_cuspMap H β v (moebius H p).t_pos).differentiableAt two_ne_zero
  let A := adjointActL (H : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
  have hev : (fun y => cuspMap H β v (coordinateMap (moebius H) y)) =ᶠ[𝓝 (coords p)]
      fun y => A (cuspModelDeriv β y - v) := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
      (show 0 < (coords p).2 from p.t_pos)] with y hy
    rw [coordinateMap, dif_pos hy]
    exact cuspMap_coords H β v (UpperHalfSpace.mk y.1 y.2 hy)
  have hM' : HasFDerivAt (cuspMap H β v) (fderiv ℝ (cuspMap H β v) (coords (moebius H p)))
      (coordinateMap (moebius H) (coords p)) := by
    rw [coordinateMap_coords]
    exact hM.hasFDerivAt
  have h1 := hM'.comp (coords p) (differentiableAt_coordinateMap (moebius H) p).hasFDerivAt
  have h2 : HasFDerivAt (fun y => A (cuspModelDeriv β y - v))
      (A.comp (cuspModelDeriv β)) (coords p) :=
    A.hasFDerivAt.comp (coords p) ((cuspModelDeriv β).hasFDerivAt.sub_const v)
  have hcov : ∀ w, fderiv ℝ (cuspMap H β v) (coords (moebius H p))
      (fderiv ℝ (coordinateMap (moebius H)) (coords p) w) = adVec H (cuspModelDeriv β w) := by
    intro w
    have := DFunLike.congr_fun ((h1.congr_of_eventuallyEq hev.symm).unique h2) w
    simpa [A, adjointAct_coe] using this
  show formDensity (coords (moebius H p)) (fderiv ℝ (cuspMap H β v) (coords (moebius H p))) ≤ _
  rw [formDensity_eq_of_covariant (A := cuspModelDeriv β) hcov]
  refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
  have hi : frameTriple (coords p) (cuspModelDeriv β) i = ![β * conj (tangentBasis i).1, 0, 0] := by
    have ht : (p.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p.t_pos.ne'
    ext k
    fin_cases k <;> simp [frameTriple, frameForm, frameAd, cuspModelDeriv, coords]
    field_simp
  rw [hi]

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {F : Set UpperHalfSpace}
  {L : Γ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} {c : Γ → Fin 3 → ℂ}

/-- The lift of a translation acts on the coefficients through its matrix. -/
theorem adjointAct_cuspTranslation (hL : IsLift L) (H : SL(2, ℂ)) (l : ℂ)
    (hl : cuspTranslation H l ∈ Γ) (v : Fin 3 → ℂ) :
    adjointAct (L ⟨_, hl⟩) v = adVec H (adVec (translationMatrix l) (adVec H⁻¹ v)) := by
  have e : L ⟨_, hl⟩ = ((H * translationMatrix l * H⁻¹ : SL(2, ℂ)) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :=
    pslIsometry_injective_of_moebius ((hL ⟨_, hl⟩).trans (cuspTranslation_eq_moebius H l))
  rw [e, adjointAct_coe, adVec_mul, adVec_mul]

/-- The translations of a group in a coordinate. -/
def cuspLattice (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (H : SL(2, ℂ)) :
    AddSubgroup ℂ where
  carrier := {l | cuspTranslation H l ∈ Γ}
  add_mem' {a b} ha hb := by
    show cuspTranslation H (a + b) ∈ Γ
    rw [cuspTranslation_add]
    exact Γ.mul_mem ha hb
  zero_mem' := by
    show cuspTranslation H 0 ∈ Γ
    rw [cuspTranslation_zero]
    exact Γ.one_mem
  neg_mem' {a} ha := by
    show cuspTranslation H (-a) ∈ Γ
    have h := cuspTranslation_add H (-a) a
    rw [neg_add_cancel, cuspTranslation_zero, ← mul_inv_eq_iff_eq_mul, one_mul] at h
    rw [← h]
    exact Γ.inv_mem ha

/-- The translations form a discrete subgroup. -/
theorem discreteTopology_cuspLattice (h : IsUnfolding Γ F) (H : SL(2, ℂ)) :
    DiscreteTopology (cuspLattice Γ H) := by
  refine discreteTopology_of_isOpen_singleton_zero ?_
  have hfin : {l : ℂ | l ∈ cuspLattice Γ H ∧ ‖l‖ ≤ 1}.Finite := by
    have hc : Continuous fun l : ℂ => moebius H (UpperHalfSpace.mk l 1 one_pos) := by
      refine (moebius H).continuous.comp ?_
      rw [isOpenEmbedding_coords.isInducing.continuous_iff]
      exact continuous_id.prodMk continuous_const
    have happ : ∀ l, cuspTranslation H l (moebius H (UpperHalfSpace.mk 0 1 one_pos)) =
        moebius H (UpperHalfSpace.mk l 1 one_pos) := fun l => by
      rw [cuspTranslation_apply]
      exact congrArg (moebius H) (UpperHalfSpace.ext (by simp [translation_apply_z])
        (by simp [translation_apply_t]))
    have hinj : InjOn (cuspTranslation H) {l : ℂ | l ∈ cuspLattice Γ H ∧ ‖l‖ ≤ 1} :=
      fun a _ b _ e => by
        have := congrArg UpperHalfSpace.z ((moebius H).injective
          ((happ a).symm.trans ((congrArg (fun g : UpperHalfSpace ≃ᵢ UpperHalfSpace => g _) e).trans
            (happ b))))
        simpa using this
    refine Finite.of_finite_image (((h.finite_of_isCompact
      ((isCompact_closedBall (0 : ℂ) 1).image hc)).image Subtype.val).subset ?_) hinj
    rintro _ ⟨l, ⟨hl, hn⟩, rfl⟩
    exact ⟨⟨_, hl⟩, ⟨_, ⟨0, mem_closedBall_self zero_le_one, rfl⟩,
      l, mem_closedBall_zero_iff.2 hn, (happ l).symm⟩, rfl⟩
  rw [isOpen_induced_iff]
  refine ⟨ball 0 1 \ ({l : ℂ | l ∈ cuspLattice Γ H ∧ ‖l‖ ≤ 1} \ {0}),
    isOpen_ball.sdiff (hfin.subset sdiff_subset).isClosed, ?_⟩
  ext ⟨l, hl⟩
  simp only [mem_preimage, mem_sdiff, mem_ball_zero_iff, mem_ofPred_eq, mem_singleton_iff,
    AddSubgroup.mk_eq_zero]
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun e => ?_⟩
  · by_contra hne
    exact h2 ⟨⟨hl, h1.le⟩, hne⟩
  · subst e
    simp

/-- An additive map on a cocompact lattice of translations is the sum of a linear and a conjugate
linear one. -/
theorem exists_eq_add_conj (h : IsUnfolding Γ F) (H : SL(2, ℂ)) {D : Set ℂ} (hD : IsCompact D)
    (hcov : ∀ z, ∃ l, cuspTranslation H l ∈ Γ ∧ z + l ∈ D) (y : cuspLattice Γ H →+ ℂ) :
    ∃ α β : ℂ, ∀ l : cuspLattice Γ H, y l = α * l + β * conj (l : ℂ) := by
  let Λ : Submodule ℤ ℂ := (cuspLattice Γ H).toIntSubmodule
  have : DiscreteTopology Λ := discreteTopology_cuspLattice h H
  have hspan : Submodule.span ℝ (Λ : Set ℂ) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    obtain ⟨z, hz⟩ : ∃ z, f z ≠ 0 := by
      by_contra hall
      exact hf (LinearMap.ext fun z => not_not.1 fun e => hall ⟨z, e⟩)
    obtain ⟨B, hB⟩ := (hD.image_of_continuousOn
      (LinearMap.toContinuousLinearMap f).continuous.continuousOn).isBounded.exists_norm_le
    obtain ⟨l, hl, hlD⟩ := hcov (((|B| + 1) / f z) • z)
    have hfl : f l = 0 := hker (Submodule.subset_span hl)
    have := hB _ ⟨_, hlD, rfl⟩
    simp only [LinearMap.coe_toContinuousLinearMap', map_add, map_smul, hfl, add_zero,
      smul_eq_mul, div_mul_cancel₀ _ hz, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ |B| + 1 by positivity)] at this
    linarith [le_abs_self B]
  have : IsZLattice ℝ Λ := ⟨hspan⟩
  have : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  have : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  let b := Module.Free.chooseBasis ℤ Λ
  let Y : ℂ →ₗ[ℝ] ℂ := (b.ofZLatticeBasis ℝ Λ).constr ℝ fun i => y ⟨(b i : ℂ), (b i).2⟩
  have hY : ∀ l : Λ, Y l = y ⟨(l : ℂ), l.2⟩ := by
    have e : (Y.restrictScalars ℤ).comp Λ.subtype =
        (y.comp (AddMonoidHom.mk' (fun l : Λ => (⟨(l : ℂ), l.2⟩ : cuspLattice Γ H))
          fun _ _ => rfl)).toIntLinearMap := b.ext fun i => by
      simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, Submodule.subtype_apply,
        AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply]
      exact (congrArg Y (b.ofZLatticeBasis_apply ℝ Λ i)).symm.trans
        (Module.Basis.constr_basis _ _ _ _)
    exact fun l => LinearMap.congr_fun e l
  refine ⟨(Y 1 - Complex.I * Y Complex.I) / 2, (Y 1 + Complex.I * Y Complex.I) / 2, fun l => ?_⟩
  rw [show y l = Y l from (hY ⟨l, l.2⟩).symm]
  conv_lhs => rw [show (l : ℂ) = (l : ℂ).re • (1 : ℂ) + (l : ℂ).im • Complex.I from by
    simp [Complex.re_add_im]]
  rw [map_add, map_smul, map_smul]
  apply Complex.ext <;> simp <;> ring

/-- **The cusp model is equivariant**: a cocycle with vanishing lower left entry at one
non-trivial translation has one, for all translations of the group in the coordinate. -/
theorem exists_cuspMap_equivariant (hL : IsLift L) (h : IsUnfolding Γ F)
    (hc : ∀ g k, c (g * k) = c g + adjointAct (L g) (c k)) (H : SL(2, ℂ)) {D : Set ℂ}
    (hD : IsCompact D) (hcov : ∀ z, ∃ l, cuspTranslation H l ∈ Γ ∧ z + l ∈ D)
    (htrace : ∃ l, l ≠ 0 ∧ ∃ hl : cuspTranslation H l ∈ Γ, adVec H⁻¹ (c ⟨_, hl⟩) 2 = 0) :
    ∃ (β : ℂ) (v : Fin 3 → ℂ), ∀ (l : ℂ) (hl : cuspTranslation H l ∈ Γ) (q : UpperHalfSpace),
      cuspMap H β v (coords (cuspTranslation H l q)) =
        adjointAct (L ⟨_, hl⟩) (cuspMap H β v (coords q)) + c ⟨_, hl⟩ := by
  obtain ⟨l₀, hl₀, hl₀Γ, h0⟩ := htrace
  let x : cuspLattice Γ H → Fin 3 → ℂ := fun l => adVec H⁻¹ (c ⟨_, l.2⟩)
  have hadd : ∀ l m, x (l + m) = x l + adVec (translationMatrix l) (x m) := fun l m => by
    have e : (⟨_, (l + m).2⟩ : Γ) = ⟨_, l.2⟩ * ⟨_, m.2⟩ :=
      Subtype.ext (cuspTranslation_add H l m)
    show adVec H⁻¹ (c _) = _
    rw [e, hc, adjointAct_cuspTranslation hL H (l : ℂ) l.2]
    show Matrix.mulVec _ (_ + _) = _
    rw [Matrix.mulVec_add]
    show adVec H⁻¹ _ + adVec H⁻¹ (adVec H _) = _
    rw [← adVec_mul H⁻¹ H, inv_mul_cancel, adVec_one]
  have hcomm : ∀ l m, x l + adVec (translationMatrix l) (x m) =
      x m + adVec (translationMatrix m) (x l) := fun l m => by
    rw [← hadd, ← hadd, add_comm]
  let e₀ : cuspLattice Γ H := ⟨l₀, hl₀Γ⟩
  have hC : ∀ m, x m 2 = 0 := fun m => by
    have h1 := congrFun (hcomm e₀ m) 1
    simp only [adVec_translationMatrix, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      show x e₀ 2 = 0 from h0, mul_zero] at h1
    refine (mul_eq_zero.1 (?_ : l₀ * x m 2 = 0)).resolve_left hl₀
    linear_combination h1
  set q := x e₀ 1 / l₀
  have hB : ∀ m : cuspLattice Γ H, x m 1 = q * m := fun m => by
    have h1 := congrFun (hcomm e₀ m) 0
    simp only [adVec_translationMatrix, Pi.add_apply, Matrix.cons_val_zero, hC, mul_zero,
      sub_zero] at h1
    simp only [q]
    field_simp
    linear_combination (-1 / 2 : ℂ) * h1
  let y : cuspLattice Γ H →+ ℂ := AddMonoidHom.mk' (fun l => x l 0 + q * (l : ℂ) ^ 2) fun l m => by
    have h1 := congrFun (hadd l m) 0
    simp only [adVec_translationMatrix, Pi.add_apply, Matrix.cons_val_zero, hB, hC] at h1
    rw [h1, AddSubgroup.coe_add]
    ring
  obtain ⟨α, β, hαβ⟩ := exists_eq_add_conj h H hD hcov y
  refine ⟨β, ![0, -α / 2, q], fun l hl p => ?_⟩
  obtain ⟨p, rfl⟩ := (moebius H).surjective p
  rw [cuspTranslation_apply, cuspMap_coords, cuspMap_coords, adjointAct_cuspTranslation hL H l hl,
    ← adVec_mul H⁻¹ H, inv_mul_cancel, adVec_one]
  rw [show c ⟨_, hl⟩ = adVec H (x ⟨l, hl⟩) by
    show _ = adVec H (adVec H⁻¹ _)
    rw [← adVec_mul, mul_inv_cancel, adVec_one]]
  show Matrix.mulVec _ _ = Matrix.mulVec _ _ + Matrix.mulVec _ _
  rw [← Matrix.mulVec_add]
  refine congrArg _ ?_
  have hy := hαβ ⟨l, hl⟩
  simp only [y, AddMonoidHom.mk'_apply] at hy
  ext i
  fin_cases i
  · simp [cuspModel, adVec_translationMatrix, coords, translation_apply_z]
    linear_combination -hy
  · simp [cuspModel, adVec_translationMatrix, coords, hB ⟨l, hl⟩]
    ring
  · simp [cuspModel, adVec_translationMatrix, hC ⟨l, hl⟩]

end SpineCalculus.InfinitesimalRigidity

end
