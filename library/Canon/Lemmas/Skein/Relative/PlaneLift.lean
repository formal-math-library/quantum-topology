/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Relative.Dent
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Level-preserving maps of a thickened surface over an embedded plane

Let `D` be a smooth embedding of the plane in a surface `F`.  A map `G` of the plane depending
on a height, `(z, t) ↦ G (z, t)`, gives the self-map of the thickened surface `F × [0, 1]` that
sends `(D z, t)` to `(D (G (z, t)), t)` and fixes the points which do not lie over the image of
`D`.  If `G` is smooth and `G (z, t) = z` for `z` outside a compact set, this map is smooth, also
jointly in a parameter.

The main example is the horizontal translation by a vector `v`, cut off by a function `β` of the
point and the height: `(z, t) ↦ z + τ β (z, t) v`.  For a Lipschitz cut-off and a small vector it
is invertible at every time `τ` in `[0, 1]`, with a smooth inverse of the same kind.

## Main definitions

* `Skein.Dent.planeLift D G`: the map `(D z, t) ↦ (D (G (z, t)), t)` of `F × [0, 1]`.
* `Skein.Dent.shift β v τ`: the cut-off translation `(z, t) ↦ z + τ β (z, t) v` of the plane.

## Main results

* `Skein.Dent.isLocalDiffeomorphAt_of_isSmoothEmbedding_plane`: a smooth embedding of the plane
  in a surface is a local diffeomorphism.
* `Skein.Dent.contMDiff_planeLift`: smoothness of the lifted maps in a parameter and the point.
* `Skein.Dent.exists_inverse_planeLift_shift`: the lifted cut-off translations have smooth
  inverses.
-/

open Set Function
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace Skein

namespace Dent

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {D : EuclideanSpace ℝ (Fin 2) → F}

/-- A smooth embedding of the plane in a surface is a local diffeomorphism at every point. -/
theorem isLocalDiffeomorphAt_of_isSmoothEmbedding_plane [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (z : EuclideanSpace ℝ (Fin 2)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D z := by
  have : FiniteDimensional ℝ E' := Module.finite_of_finrank_pos (by omega)
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  have hinj : Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J D z) :=
    (hD.isImmersion.isImmersionAt z).mfderiv_injective (by simp)
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] E' := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J D z
  have hinjA : Injective (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E') := hinj
  have hsurj : Surjective (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E') :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_euclideanSpace_fin, hJ])).1 hinjA
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun y => hD.isImmersion.contMDiff y) ⟨hinj, hsurj⟩

/-- The self-map of the thickened surface `F × [0, 1]` which sends the point `(D z, t)` over the
image of `D` to `(D (G (z, t)), t)` and fixes the points that do not lie over the image of `D`. -/
def planeLift (D : EuclideanSpace ℝ (Fin 2) → F)
    (G : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)) (x : F × unitInterval) :
    F × unitInterval :=
  (open Classical in if x.1 ∈ range D then D (G (invFun D x.1, (x.2 : ℝ))) else x.1, x.2)

omit [TopologicalSpace F] [ChartedSpace H' F] in
/-- The lifted map over the image of `D`. -/
theorem planeLift_apply (hD : Injective D)
    (G : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2))
    (t : unitInterval) : planeLift D G (D z, t) = (D (G (z, (t : ℝ))), t) := by
  simp only [planeLift]
  rw [if_pos (mem_range_self z), leftInverse_invFun hD z]

omit [TopologicalSpace F] [ChartedSpace H' F] in
/-- The lifted map fixes the points that do not lie over the image of `D`. -/
theorem planeLift_of_notMem (G : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    {x : F × unitInterval} (hx : x.1 ∉ range D) : planeLift D G x = x := by
  simp only [planeLift]
  rw [if_neg hx]

omit [TopologicalSpace F] [ChartedSpace H' F] in
/-- The lift of the first projection is the identity. -/
theorem planeLift_fst (hD : Injective D) (x : F × unitInterval) :
    planeLift D Prod.fst x = x := by
  by_cases hx : x.1 ∈ range D
  · obtain ⟨z, hz⟩ := hx
    obtain ⟨x1, t⟩ := x
    obtain rfl : D z = x1 := hz
    rw [planeLift_apply hD]
  · exact planeLift_of_notMem _ hx

omit [TopologicalSpace F] [ChartedSpace H' F] in
/-- The lifted map fixes the points over the image of `D` at which `G` does not move the point
of the plane. -/
theorem planeLift_eq_self (hD : Injective D)
    {G : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)} {z : EuclideanSpace ℝ (Fin 2)}
    {t : unitInterval} (h : G (z, (t : ℝ)) = z) : planeLift D G (D z, t) = (D z, t) := by
  rw [planeLift_apply hD, h]

omit [TopologicalSpace F] [ChartedSpace H' F] in
/-- If `G' (·, t)` is a right inverse of `G (·, t)` at every height `t`, the lift of `G'` is a
right inverse of the lift of `G`. -/
theorem planeLift_planeLift (hD : Injective D)
    {G G' : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ, G (G' p, p.2) = p.1) (x : F × unitInterval) :
    planeLift D G (planeLift D G' x) = x := by
  by_cases hx : x.1 ∈ range D
  · obtain ⟨z, hz⟩ := hx
    obtain ⟨x1, t⟩ := x
    obtain rfl : D z = x1 := hz
    rw [planeLift_apply hD, planeLift_apply hD, h]
  · rw [planeLift_of_notMem _ hx, planeLift_of_notMem _ hx]

/-- **Smoothness of the lifted maps.**  If `G (τ, z, t)` is smooth and `G (τ, z, t) = z` for `z`
outside a compact set `K` of the plane, the lifted maps form a smooth family of self-maps of the
thickened surface, smooth in the parameter `τ` and the point together. -/
theorem contMDiff_planeLift [T2Space F] [IsManifold J ∞ F] (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {G : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)} (hG : ContDiff ℝ ∞ G)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hid : ∀ τ z t, z ∉ K → G (τ, z, t) = z) :
    ContMDiff (𝓘(ℝ, ℝ).prod (J.prod (𝓡∂ 1))) (J.prod (𝓡∂ 1)) ∞
      fun q : ℝ × F × unitInterval => planeLift D (fun p => G (q.1, p)) q.2 := by
  have hinj : Injective D := hD.isEmbedding.injective
  have hDsm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D := hD.isImmersion.contMDiff
  have hclosed : IsClosed (D '' K) := (hK.image hDsm.continuous).isClosed
  have hcoe : ContMDiff (𝓘(ℝ, ℝ).prod (J.prod (𝓡∂ 1))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × F × unitInterval => (q.2.2 : ℝ) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp contMDiff_snd)
  refine ContMDiff.prodMk ?_ (contMDiff_snd.comp contMDiff_snd)
  intro q
  by_cases hq : q.2.1 ∈ D '' K
  · obtain ⟨z, -, hz⟩ := hq
    have hloc := isLocalDiffeomorphAt_of_isSmoothEmbedding_plane hJ hD z
    have hopen : IsOpen {r : ℝ × F × unitInterval | r.2.1 ∈ hloc.localInverse.source} :=
      hloc.localInverse_open_source.preimage (continuous_fst.comp continuous_snd)
    have hmem : q ∈ {r : ℝ × F × unitInterval | r.2.1 ∈ hloc.localInverse.source} := by
      change q.2.1 ∈ hloc.localInverse.source
      rw [← hz]
      exact hloc.localInverse_mem_source
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod (J.prod (𝓡∂ 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun r : ℝ × F × unitInterval => hloc.localInverse r.2.1)
        {r : ℝ × F × unitInterval | r.2.1 ∈ hloc.localInverse.source} :=
      hloc.localInverse_contMDiffOn.comp (contMDiff_fst.comp contMDiff_snd).contMDiffOn
        fun r hr => hr
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod (J.prod (𝓡∂ 1)))
        𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) ∞
        (fun r : ℝ × F × unitInterval => (r.1, hloc.localInverse r.2.1, (r.2.2 : ℝ)))
        {r : ℝ × F × unitInterval | r.2.1 ∈ hloc.localInverse.source} :=
      contMDiffOn_fst.prodMk_space (h1.prodMk_space hcoe.contMDiffOn)
    have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod (J.prod (𝓡∂ 1))) J ∞
        (fun r : ℝ × F × unitInterval => D (G (r.1, hloc.localInverse r.2.1, (r.2.2 : ℝ))))
        {r : ℝ × F × unitInterval | r.2.1 ∈ hloc.localInverse.source} :=
      hDsm.comp_contMDiffOn (hG.contMDiff.comp_contMDiffOn h2)
    refine (h3.contMDiffAt (hopen.mem_nhds hmem)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with r hr
    have h4 : D (hloc.localInverse r.2.1) = r.2.1 := hloc.localInverse_right_inv hr
    have h5 : invFun D r.2.1 = hloc.localInverse r.2.1 := by
      conv_lhs => rw [← h4]
      exact leftInverse_invFun hinj _
    rw [if_pos ⟨_, h4⟩, h5]
  · have hopen : IsOpen {r : ℝ × F × unitInterval | r.2.1 ∉ D '' K} :=
      hclosed.isOpen_compl.preimage (continuous_fst.comp continuous_snd)
    refine (contMDiffAt_fst.comp q contMDiffAt_snd).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hq] with r hr
    simp only [comp_apply]
    split_ifs with hr'
    · obtain ⟨z, hz⟩ := hr'
      have hzK : z ∉ K := fun hzK => hr ⟨z, hzK, hz⟩
      rw [← hz, leftInverse_invFun hinj z, hid _ _ _ hzK]
    · rfl

/-- The cut-off translation of the plane at the height `t`: the point `z` moves to
`z + τ β (z, t) v`. -/
def shift (β : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 2)) (τ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  p.1 + (τ * β p) • v

/-- The cut-off translations form a smooth family. -/
theorem contDiff_shift {β : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ => shift β v q.1 q.2 :=
  contDiff_snd.fst.add ((contDiff_fst.mul (hβ.comp contDiff_snd)).smul contDiff_const)

/-- The cut-off translation at the time `0` is the first projection. -/
theorem shift_zero (β : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    shift β v 0 = Prod.fst := by
  funext p
  simp [shift]

/-- The cut-off translation does not move the points at which the cut-off vanishes. -/
theorem shift_of_eq_zero {β : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} (v : EuclideanSpace ℝ (Fin 2))
    (τ : ℝ) {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hp : β p = 0) : shift β v τ p = p.1 := by
  simp [shift, hp]

/-- **The lifted cut-off translations are invertible.**  Let `β` be a smooth cut-off with
Lipschitz constant `C` which vanishes at the points `(z, t)` with `z` outside a compact set `K`,
and let `v` be a vector with `C ‖v‖ < 1`.  For every time `τ` in `[0, 1]` the lift of the cut-off
translation `(z, t) ↦ z + τ β (z, t) v` has a smooth two-sided inverse, which fixes every point
fixed by all lifted maps that are the identity where `β` vanishes. -/
theorem exists_inverse_planeLift_shift [T2Space F] [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {β : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {C : ℝ≥0}
    (hC : LipschitzWith C β) {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hβK : ∀ z t, z ∉ K → β (z, t) = 0) {v : EuclideanSpace ℝ (Fin 2)} (hv : C * ‖v‖₊ < 1)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∃ Ψ : F × unitInterval → F × unitInterval,
      ContMDiff (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ Ψ ∧
      (∀ x, Ψ (planeLift D (shift β v τ) x) = x) ∧ ∀ x, planeLift D (shift β v τ) (Ψ x) = x := by
  have hinj : Injective D := hD.isEmbedding.injective
  -- the cut-off translation of the plane times the line, a perturbation of the identity
  set g : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun p => (τ * β p) • ((v, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) with hg
  have hgs : ContDiff ℝ ∞ g := (contDiff_const.mul hβ).smul contDiff_const
  have hnorm : ‖((v, 0) : EuclideanSpace ℝ (Fin 2) × ℝ)‖ = ‖v‖ := by
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg v)]
  have hgL : LipschitzWith (C * ‖v‖₊) g := by
    refine LipschitzWith.of_dist_le_mul fun p p' => ?_
    have h1 := hC.dist_le_mul p p'
    have h2 : g p - g p' = (τ * (β p - β p')) • ((v, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
      simp only [hg, ← sub_smul]
      congr 1
      ring
    rw [dist_eq_norm, h2, norm_smul, hnorm, norm_mul]
    rw [Real.dist_eq] at h1
    push_cast
    have h3 : ‖τ‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hτ.1]
      exact hτ.2
    calc ‖τ‖ * ‖β p - β p'‖ * ‖v‖ ≤ 1 * (C * dist p p') * ‖v‖ := by
          gcongr
          rw [Real.norm_eq_abs]
          exact h1
      _ = C * ‖v‖ * dist p p' := by ring
  set Θ := SmoothPerturbation.diffeomorph g hgL hv hgs with hΘ
  have hΘapp : ∀ p, Θ p = (shift β v τ p, p.2) := fun p => by
    rw [hΘ, SmoothPerturbation.diffeomorph_apply]
    simp only [hg, shift]
    ext
    · simp
    · simp
  have hΘsnd : ∀ p, (Θ.symm p).2 = p.2 := fun p => by
    have h1 := hΘapp (Θ.symm p)
    rw [Θ.apply_symm_apply] at h1
    exact (congrArg Prod.snd h1).symm
  set G' : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) := fun p => (Θ.symm p).1
    with hG'
  have hG'sm : ContDiff ℝ ∞ G' :=
    contDiff_fst.comp (contMDiff_iff_contDiff.1 Θ.symm.contMDiff)
  have h12 : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ, shift β v τ (G' p, p.2) = p.1 := fun p => by
    have h1 : (G' p, p.2) = Θ.symm p := Prod.ext rfl (hΘsnd p).symm
    have h2 := hΘapp (Θ.symm p)
    rw [Θ.apply_symm_apply] at h2
    rw [h1]
    exact (congrArg Prod.fst h2).symm
  have h21 : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ, G' (shift β v τ p, p.2) = p.1 := fun p => by
    simp only [hG']
    rw [← hΘapp p, Θ.symm_apply_apply]
  have hG'K : ∀ z t, z ∉ K → G' (z, t) = z := fun z t hz => by
    have h1 : Θ (z, t) = (z, t) := by
      rw [hΘapp, shift_of_eq_zero v τ (hβK z t hz)]
    simp only [hG']
    rw [← h1, Θ.symm_apply_apply]
  refine ⟨planeLift D G', ?_, planeLift_planeLift hinj h21, planeLift_planeLift hinj h12⟩
  have h1 := contMDiff_planeLift hJ hD (G := fun q => G' q.2) (hG'sm.comp contDiff_snd) hK
    fun _ z t hz => hG'K z t hz
  exact h1.comp (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)

end Dent

end Skein
