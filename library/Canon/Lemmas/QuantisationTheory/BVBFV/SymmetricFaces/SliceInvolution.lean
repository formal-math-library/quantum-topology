/-
Integrals over slices of functions reversed by an involution of the relative positions.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorSliceChange

/-!
# Involutions of relative positions

A linear involution of the relative positions of a cluster, not necessarily point by point, acts
on the two slices where the first coordinate of the second point is `1` or `-1` by a projective
map.  If it reverses the orientation and preserves a form of top degree, the difference of the
integrals of the form over the two slices is zero.

## Main definitions

* `QuantisationTheory.BVBFV.positionsChange`: the projective map.

## Main results

* `QuantisationTheory.BVBFV.det_positionsChangeDeriv`: its determinant.
* `QuantisationTheory.BVBFV.integral_interiorDomain_involution`: **the difference of the integrals**,
  and `QuantisationTheory.BVBFV.integral_interiorDomain_eq_zero_of_involution`, where it is zero.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter Function
open scoped Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n j : ℕ}
  (L : (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ]
    (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))))

/-- The images of the relative positions on the slice `ε` have this multiple of `ε'` as height, for
the two slices `ε' = 1` and `ε' = -1`: there the height over `ε'` is the height times `ε'`. -/
def positionsScale (ε ε' : ℝ) (u : ConfigurationVector n j 1) : ℝ :=
  ε' * sliceHeight (L (interiorSlice ε u))

/-- The images of the relative positions, scaled to the slice `ε'`, which is `1` or `-1`. -/
def positionsChange (ε ε' : ℝ) (u : ConfigurationVector n j 1) : ConfigurationVector n j 1 :=
  (positionsScale L ε ε' u)⁻¹ • sliceCoordinates (L (interiorSlice ε u))

/-- The differential of the change. -/
def positionsChangeDeriv (ε ε' : ℝ) (u : ConfigurationVector n j 1) :
    ConfigurationVector n j 1 →L[ℝ] ConfigurationVector n j 1 :=
  projectiveDeriv ε' (positionsScale L ε ε' u) (positionsChange L ε ε' u)
    (L.comp ((interiorSliceCone 0).comp (ContinuousLinearMap.inr ℝ ℝ _)))

variable {L} {ε ε' : ℝ} {u : ConfigurationVector n j 1}

/-- The scale times `ε'` is the height of the images. -/
theorem positionsScale_mul (hε' : ε' * ε' = 1) :
    positionsScale L ε ε' u * ε' = sliceHeight (L (interiorSlice ε u)) := by
  rw [positionsScale, mul_right_comm, hε', one_mul]

/-- The changed positions on the slice `ε'` are the images over the scale. -/
theorem positionsScale_smul_interiorSlice (hε' : ε' * ε' = 1) (hu : positionsScale L ε ε' u ≠ 0) :
    positionsScale L ε ε' u • interiorSlice ε' (positionsChange L ε ε' u) =
      L (interiorSlice ε u) :=
  smul_interiorSlice_coordinates hε' hu

/-- The differential of the change of slices. -/
theorem hasFDerivAt_positionsChange (hu : positionsScale L ε ε' u ≠ 0) :
    HasFDerivAt (positionsChange L ε ε') (positionsChangeDeriv L ε ε' u) u := by
  have hs := L.hasFDerivAt.comp u (hasFDerivAt_interiorSlice ε u)
  have hρ : HasFDerivAt (positionsScale L ε ε') (ε' • (sliceHeight.comp
      (L.comp ((interiorSliceCone 0).comp (ContinuousLinearMap.inr ℝ ℝ _))))) u :=
    ((sliceHeight (n := n) (j := j)).hasFDerivAt.comp u hs).const_mul ε'
  have h := ((hasFDerivAt_inv hu).comp u hρ).smul
    ((sliceCoordinates (n := n) (j := j)).hasFDerivAt.comp u hs)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun η => ?_)
  simp only [positionsChangeDeriv, projectiveDeriv, positionsChange, Function.comp_apply,
    add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  match_scalars <;> field_simp

/-- **The determinant of the change of slices.** -/
theorem det_positionsChangeDeriv (hε : ε * ε = 1) (hε' : ε' * ε' = 1)
    (hu : positionsScale L ε ε' u ≠ 0) :
    (positionsChangeDeriv L ε ε' u).det *
        positionsScale L ε ε' u ^ (finrank ℝ (ConfigurationVector n j 1) + 1) =
      ε * ε' * LinearMap.det L.toLinearMap := by
  set ρ := positionsScale L ε ε' u with hρ
  set v := positionsChange L ε ε' u with hv
  set DΨ := positionsChangeDeriv L ε ε' u with hD
  let dρ : ConfigurationVector n j 1 →ₗ[ℝ] ℝ :=
    ε' • (sliceHeight.comp (L.comp
      ((interiorSliceCone 0).comp (ContinuousLinearMap.inr ℝ ℝ _)))).toLinearMap
  let Su : (ℝ × ConfigurationVector n j 1) →ₗ[ℝ] (ℝ × ConfigurationVector n j 1) :=
    (LinearMap.inr ℝ ℝ _).comp ((LinearMap.fst ℝ ℝ _).smulRight u)
  let Sv : (ℝ × ConfigurationVector n j 1) →ₗ[ℝ] (ℝ × ConfigurationVector n j 1) :=
    (LinearMap.inr ℝ ℝ _).comp ((LinearMap.fst ℝ ℝ _).smulRight v)
  let N : (ℝ × ConfigurationVector n j 1) →ₗ[ℝ] (ℝ × ConfigurationVector n j 1) :=
    (LinearMap.inl ℝ ℝ _).comp ((ρ⁻¹ • dρ).comp (LinearMap.snd ℝ ℝ _))
  let D : (ℝ × ConfigurationVector n j 1) →ₗ[ℝ] (ℝ × ConfigurationVector n j 1) :=
    (ρ • LinearMap.id).prodMap (ρ • DΨ.toLinearMap)
  let M : (ℝ × ConfigurationVector n j 1) →ₗ[ℝ] (ℝ × ConfigurationVector n j 1) :=
    ((interiorSliceEquiv hε').symm.toLinearMap.comp L.toLinearMap).comp
      (interiorSliceEquiv hε).toLinearMap
  have hkey : M * (1 + Su) = (1 + Sv) * (D * (1 + N)) := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨r, η⟩ := x
    have hx : interiorSliceCone ε (r, η + r • u) =
        r • interiorSlice ε u + interiorSliceCone 0 ((0 : ℝ), η) := by
      rw [← interiorSliceCone_one, ← interiorSliceCone_inr ε, ← map_smul, ← map_add]
      simp [add_comm]
    have hs : L (interiorSlice ε u) = ρ • interiorSlice ε' v :=
      (positionsScale_smul_interiorSlice hε' hu).symm
    have h1 : (1 + Su) (r, η) = (r, η + r • u) := by simp [Su]
    have h2 : D ((1 + N) (r, η)) = (ρ * r + dρ η, ρ • DΨ η) := by
      simp [N, D, mul_add, ← mul_assoc, mul_inv_cancel₀ hu]
    rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, h1, h2]
    refine (interiorSliceEquiv hε').injective ?_
    show (interiorSliceEquiv hε') ((interiorSliceEquiv hε').symm
      (L (interiorSliceEquiv hε (r, η + r • u)))) = _
    rw [LinearEquiv.apply_symm_apply]
    show L (interiorSliceCone ε (r, η + r • u)) =
      interiorSliceCone ε' ((1 + Sv) (ρ * r + dρ η, ρ • DΨ η))
    rw [hx, map_add, map_smul, hs, smul_smul, mul_comm r, ← interiorSliceCone_coordinates hε'
      (L (interiorSliceCone 0 ((0 : ℝ), η))), ← interiorSliceCone_one, ← map_smul, ← map_add]
    refine congrArg _ (Prod.ext ?_ ?_)
    · simp [Sv, dρ]
    · simp only [Sv, dρ, hD, positionsChangeDeriv, projectiveDeriv, ← hρ, ← hv]
      simp [smul_smul, mul_inv_cancel₀ hu, add_smul]
      abel
  have hM : LinearMap.det M = ε * ε' * LinearMap.det L.toLinearMap := by
    let σ : (ℝ × ConfigurationVector n j 1) →ₗ[ℝ] (ℝ × ConfigurationVector n j 1) :=
      ((ε' * ε) • LinearMap.id).prodMap LinearMap.id
    have hσ : M = σ * ((interiorSliceEquiv hε).symm.toLinearMap.comp
        (L.toLinearMap.comp (interiorSliceEquiv hε).toLinearMap)) := LinearMap.ext fun x => by
      show (ε' * sliceHeight (L (interiorSliceEquiv hε x)),
          sliceCoordinates (L (interiorSliceEquiv hε x))) =
        σ (ε * sliceHeight (L (interiorSliceEquiv hε x)),
          sliceCoordinates (L (interiorSliceEquiv hε x)))
      refine Prod.ext ?_ rfl
      simp [σ, ← mul_assoc, mul_assoc ε', hε]
    have hc : LinearMap.det ((interiorSliceEquiv hε).symm.toLinearMap.comp
        (L.toLinearMap.comp (interiorSliceEquiv hε).toLinearMap)) =
          LinearMap.det L.toLinearMap := by
      have h := LinearMap.det_conj L.toLinearMap (interiorSliceEquiv hε).symm
      rwa [LinearEquiv.symm_symm] at h
    rw [hσ, map_mul, hc, LinearMap.det_prodMap, LinearMap.det_id, mul_one, LinearMap.det_smul,
      LinearMap.det_id, finrank_self, pow_one, mul_one, mul_comm ε' ε]
  have hdet := congrArg LinearMap.det hkey
  rw [map_mul, map_mul, map_mul,
    det_one_add_of_comp_self_eq_zero Su (LinearMap.ext fun x => by simp [Su]),
    det_one_add_of_comp_self_eq_zero Sv (LinearMap.ext fun x => by simp [Sv]),
    det_one_add_of_comp_self_eq_zero N (LinearMap.ext fun x => by simp [N]), hM, mul_one, mul_one,
    one_mul, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, finrank_self, pow_one,
    mul_one, LinearMap.det_smul] at hdet
  rw [hdet, pow_succ, ContinuousLinearMap.det]
  ring

/-- A linear function of the relative positions which is not zero vanishes on a null set of a
slice. -/
theorem volume_interiorSlice_kernel (hε : ε * ε = 1)
    {ℓ : (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) →ₗ[ℝ] ℝ} (hℓ : ℓ ≠ 0) :
    volume {u : ConfigurationVector n j 1 | ℓ (interiorSlice ε u) = 0} = 0 := by
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := j) (m := 1)
  let l : ConfigurationVector n j 1 →ₗ[ℝ] ℝ := ℓ.comp
    ((interiorSliceCone 0).comp (ContinuousLinearMap.inr ℝ ℝ _)).toLinearMap
  set c : ℝ := ℓ (interiorSlice (n := n) (j := j) ε 0) with hc
  have haff : ∀ u, ℓ (interiorSlice ε u) = c + l u := fun u => by
    have h : interiorSlice ε u = interiorSlice ε 0 + interiorSliceCone 0 ((0 : ℝ), u) := by
      rw [← interiorSliceCone_inr ε, ← interiorSliceCone_one, ← interiorSliceCone_one, ← map_add]
      simp
    rw [h, map_add]
    rfl
  by_cases hl : l = 0
  · have hc0 : c ≠ 0 := fun h0 => hℓ <| LinearMap.ext fun s => by
      rw [← interiorSliceCone_coordinates hε s,
        show ((ε * sliceHeight s, sliceCoordinates s) : ℝ × ConfigurationVector n j 1) =
          (ε * sliceHeight s) • ((1 : ℝ), (0 : ConfigurationVector n j 1)) +
            ((0 : ℝ), sliceCoordinates s) by simp,
        map_add, map_smul, interiorSliceCone_one, interiorSliceCone_inr, map_add, map_smul, ← hc,
        h0, smul_zero, zero_add]
      exact LinearMap.congr_fun hl _
    convert measure_empty (μ := (volume : Measure (ConfigurationVector n j 1)))
    ext u
    simp [haff, hl, hc0]
  · obtain ⟨w, hw⟩ : ∃ w, l w ≠ 0 := by
      by_contra h
      push Not at h
      exact hl (LinearMap.ext h)
    have heq : {u : ConfigurationVector n j 1 | ℓ (interiorSlice ε u) = 0} =
        (fun u => u + (c / l w) • w) ⁻¹' (l.ker : Set (ConfigurationVector n j 1)) := by
      ext u
      simp [haff, div_mul_cancel₀ _ hw, add_comm c]
    rw [heq, measure_preimage_add_right]
    exact Measure.addHaar_submodule _ _ fun htop => hl (LinearMap.ker_eq_top.1 htop)

/-- The part of the slice `ε` whose images are distinct points of positive height over `ε'`. -/
def positionsDomain (L : (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ]
    (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)))) (ε ε' : ℝ) :
    Set (ConfigurationVector n j 1) :=
  {u | u ∈ interiorDomain ε ∧ 0 < positionsScale L ε ε' u ∧
    positionsChange L ε ε' u ∈ interiorDomain ε'}

/-- The slices of the domains are measurable. -/
theorem measurableSet_positionsDomain : MeasurableSet (positionsDomain L ε ε') := by
  have hs : Continuous fun u : ConfigurationVector n j 1 => L (interiorSlice ε u) :=
    L.continuous.comp
      (continuous_iff_continuousAt.2 fun u => (hasFDerivAt_interiorSlice ε u).continuousAt)
  have hρ : Continuous (positionsScale L ε ε') :=
    continuous_const.mul (sliceHeight.continuous.comp hs)
  have hc : ContinuousOn (positionsChange L ε ε') {u | 0 < positionsScale L ε ε' u} :=
    (hρ.continuousOn.inv₀ fun _ hu => hu.ne').smul
      (sliceCoordinates.continuous.comp hs).continuousOn
  exact (isOpen_interiorSliceDomain ε).measurableSet.inter
    (hc.isOpen_inter_preimage (isOpen_lt continuous_const hρ)
      (isOpen_interiorSliceDomain ε')).measurableSet

variable (hinv : ∀ s, L (L s) = s)
include hinv

/-- The change of an involution is inverted by the change. -/
theorem positionsChange_involution (hε : ε * ε = 1) (hε' : ε' * ε' = 1)
    (hu : u ∈ positionsDomain L ε ε') :
    positionsChange L ε ε' u ∈ positionsDomain L ε' ε ∧
      positionsChange L ε' ε (positionsChange L ε ε' u) = u := by
  obtain ⟨hu1, hρ0, hu3⟩ := hu
  set ρ := positionsScale L ε ε' u with hρ
  set v := positionsChange L ε ε' u
  have hs : L (interiorSlice ε u) = ρ • interiorSlice ε' v :=
    (positionsScale_smul_interiorSlice hε' hρ0.ne').symm
  have hback : L (interiorSlice ε' v) = ρ⁻¹ • interiorSlice ε u := by
    rw [← inv_smul_smul₀ hρ0.ne' (interiorSlice ε' v), ← hs, map_smul, hinv]
  have hscale : positionsScale L ε' ε v = ρ⁻¹ := by
    rw [positionsScale, hback, map_smul, ← interiorSliceCone_one, sliceHeight_interiorSliceCone,
      smul_eq_mul, mul_one, mul_left_comm, hε, mul_one]
  have hchange : positionsChange L ε' ε v = u := by
    rw [positionsChange, hscale, hback, map_smul, smul_smul,
      inv_mul_cancel₀ (inv_ne_zero hρ0.ne'), one_smul, ← interiorSliceCone_one,
      sliceCoordinates_interiorSliceCone]
  exact ⟨⟨hu3, by rw [hscale]; exact inv_pos.2 hρ0, by rwa [hchange]⟩, hchange⟩

/-- The two halves of a slice fill it up to a null set. -/
theorem positionsDomain_union_ae_eq (hε : ε * ε = 1) :
    (positionsDomain L ε 1 ∪ positionsDomain L ε (-1) : Set (ConfigurationVector n j 1))
      =ᵐ[volume] interiorDomain ε := by
  have hsurj : Surjective L := fun s => ⟨L s, hinv s⟩
  have hscale : ∀ᵐ u : ConfigurationVector n j 1, positionsScale L ε 1 u ≠ 0 := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    simp only [positionsScale, one_mul]
    refine volume_interiorSlice_kernel hε (ℓ := (sliceHeight.comp L).toLinearMap) fun h => ?_
    obtain ⟨s, hs⟩ := hsurj fun _ => EuclideanSpace.single 0 (1 : ℝ)
    have := LinearMap.congr_fun h s
    simp [sliceHeight, hs] at this
  let pos : Fin (j + 2) → (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) := Fin.cons 0 fun i => ContinuousLinearMap.proj i
  have hpos : ∀ s w, pos w s = (Fin.cons 0 s : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1))) w := by
    intro s w
    obtain rfl | ⟨i, rfl⟩ := w.eq_zero_or_eq_succ <;> simp [pos]
  have hdist : ∀ᵐ u : ConfigurationVector n j 1, ∀ a b : Fin (j + 2), a ≠ b →
      pos a (L (interiorSlice ε u)) ≠ pos b (L (interiorSlice ε u)) := by
    simp only [ae_all_iff]
    intro a b hab
    obtain ⟨s, hs⟩ := hsurj fun i => if i.succ = a ∨ (a = 0 ∧ i.succ = b) then
      EuclideanSpace.single 0 (1 : ℝ) else 0
    let ℓ : (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) →ₗ[ℝ] ℝ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).comp ((pos a - pos b).comp L)).toLinearMap
    have hℓ : ℓ ≠ 0 := fun h => by
      have h := LinearMap.congr_fun h s
      obtain rfl | ⟨i, rfl⟩ := a.eq_zero_or_eq_succ
      · obtain rfl | ⟨k, rfl⟩ := b.eq_zero_or_eq_succ
        · exact hab rfl
        simp [ℓ, hs, pos] at h
      · obtain rfl | ⟨k, rfl⟩ := b.eq_zero_or_eq_succ
        · simp [ℓ, hs, pos] at h
        · simp [ℓ, hs, pos, Ne.symm hab] at h
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_interiorSlice_kernel hε hℓ)]
      with u hu he
    exact hu (show ℓ (interiorSlice ε u) = 0 by simp [ℓ, he])
  filter_upwards [hscale, hdist] with u hu hd
  refine propext ⟨fun h => h.elim And.left And.left, fun h => ?_⟩
  have hneg : positionsScale L ε (-1) u = -positionsScale L ε 1 u := by simp [positionsScale]
  have hmem : ∀ δ : ℝ, δ * δ = 1 → positionsScale L ε δ u ≠ 0 →
      positionsChange L ε δ u ∈ interiorDomain δ := by
    intro δ hδ hρ a b hab
    by_contra hne
    refine hd a b hne ?_
    rw [hpos, hpos, ← smul_interiorSlice_coordinates hδ (s := L (interiorSlice ε u)) hρ]
    have e : ∀ w, (Fin.cons 0 ((δ * sliceHeight (L (interiorSlice ε u))) •
        interiorSlice δ (positionsChange L ε δ u)) : Fin (j + 2) → _) w =
        (δ * sliceHeight (L (interiorSlice ε u))) •
          interiorRelative δ (positionsChange L ε δ u) w := fun w => by
      obtain rfl | ⟨i, rfl⟩ := w.eq_zero_or_eq_succ <;> simp [interiorSlice, interiorRelative]
    exact (e a).trans ((congrArg _ hab).trans (e b).symm)
  rcases lt_or_gt_of_ne hu with h' | h'
  · exact Or.inr ⟨h, by rw [hneg]; linarith, hmem _ (by norm_num) (by rw [hneg]; linarith)⟩
  · exact Or.inl ⟨h, h', hmem _ (one_mul 1) h'.ne'⟩

/-- **Involutions of the relative positions** keep the difference of the integrals over the two
slices up to the sign of the orientation. -/
theorem integral_interiorDomain_involution {f F : ℝ → ConfigurationVector n j 1 → ℝ}
    (hf : ∀ δ : ℝ, δ * δ = 1 → IntegrableOn (f δ) (interiorDomain δ))
    (hF : ∀ δ δ' : ℝ, δ * δ = 1 → δ' * δ' = 1 → ∀ u ∈ positionsDomain L δ δ',
      F δ u = (positionsChangeDeriv L δ δ' u).det * f δ' (positionsChange L δ δ' u)) :
    (∫ u in interiorDomain 1, F 1 u) - ∫ u in interiorDomain (-1), F (-1) u =
      LinearMap.det L.toLinearMap *
        ((∫ u in interiorDomain 1, f 1 u) - ∫ u in interiorDomain (-1), f (-1) u) := by
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := j) (m := 1)
  set s := LinearMap.det L.toLinearMap with hs
  have hs2 : s * s = 1 := by
    rw [← map_mul, show L.toLinearMap * L.toLinearMap = 1 from LinearMap.ext hinv, map_one]
  have hpiece : ∀ δ δ' : ℝ, δ * δ = 1 → δ' * δ' = 1 →
      IntegrableOn (F δ) (positionsDomain L δ δ') ∧ ∫ u in positionsDomain L δ δ', F δ u =
        δ * δ' * s * ∫ v in positionsDomain L δ' δ, f δ' v := by
    intro δ δ' hδ hδ'
    set Z := positionsDomain L δ δ'
    have hd : ∀ u ∈ Z, HasFDerivWithinAt (positionsChange L δ δ')
        (positionsChangeDeriv L δ δ' u) Z u :=
      fun u hu => (hasFDerivAt_positionsChange hu.2.1.ne').hasFDerivWithinAt
    have hinj : InjOn (positionsChange L δ δ') Z :=
      LeftInvOn.injOn (f₁' := positionsChange L δ' δ)
        fun u hu => (positionsChange_involution hinv hδ hδ' hu).2
    have himage : positionsChange L δ δ' '' Z = positionsDomain L δ' δ := by
      refine Subset.antisymm
        (image_subset_iff.2 fun u hu => (positionsChange_involution hinv hδ hδ' hu).1)
        fun v hv => ?_
      have h := positionsChange_involution hinv hδ' hδ hv
      exact ⟨_, h.1, h.2⟩
    have hc2 : (δ * δ' * s) * (δ * δ' * s) = 1 := by
      linear_combination (δ' * δ' * s * s) * hδ + (s * s) * hδ' + hs2
    have habs : ∀ u ∈ Z, |(positionsChangeDeriv L δ δ' u).det| •
        f δ' (positionsChange L δ δ' u) = δ * δ' * s * F δ u := fun u hu => by
      have hρ : 0 < positionsScale L δ δ' u ^ (finrank ℝ (ConfigurationVector n j 1) + 1) :=
        pow_pos hu.2.1 _
      have h1 : δ * δ' * s * (positionsChangeDeriv L δ δ' u).det *
          positionsScale L δ δ' u ^ (finrank ℝ (ConfigurationVector n j 1) + 1) = 1 := by
        rw [mul_assoc, det_positionsChangeDeriv hδ hδ' hu.2.1.ne', ← hs, hc2]
      have hpos : 0 < δ * δ' * s * (positionsChangeDeriv L δ δ' u).det :=
        pos_of_mul_pos_left (h1 ▸ one_pos) hρ.le
      have hone : |δ * δ' * s| = 1 := by rw [← Real.sqrt_mul_self_eq_abs, hc2, Real.sqrt_one]
      have habsdet : |(positionsChangeDeriv L δ δ' u).det| =
          δ * δ' * s * (positionsChangeDeriv L δ δ' u).det := by
        rw [← abs_of_pos hpos, abs_mul, hone, one_mul]
      rw [hF δ δ' hδ hδ' u hu, smul_eq_mul, habsdet, mul_assoc]
    have hZ : MeasurableSet Z := measurableSet_positionsDomain
    refine ⟨?_, ?_⟩
    · have h1 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hZ hd hinj
        (f δ')).1 ((hf δ' hδ').mono_set (himage ▸ fun u hu => hu.1))
      refine ((integrableOn_congr_fun habs hZ).1 h1).const_mul (δ * δ' * s) |>.congr
        (Eventually.of_forall fun u => ?_)
      show δ * δ' * s * (δ * δ' * s * F δ u) = F δ u
      rw [← mul_assoc, hc2, one_mul]
    · rw [← himage, integral_image_eq_integral_abs_det_fderiv_smul volume hZ hd hinj,
        setIntegral_congr_fun hZ habs, integral_const_mul, ← mul_assoc, hc2, one_mul]
  have hsplit : ∀ δ : ℝ, δ * δ = 1 → ∀ g : ConfigurationVector n j 1 → ℝ,
      IntegrableOn g (positionsDomain L δ 1) → IntegrableOn g (positionsDomain L δ (-1)) →
        ∫ u in interiorDomain δ, g u =
          (∫ u in positionsDomain L δ 1, g u) + ∫ u in positionsDomain L δ (-1), g u := by
    intro δ hδ g h1 h2
    have hdisj : Disjoint (positionsDomain L δ 1) (positionsDomain L δ (-1)) :=
      disjoint_left.2 fun u hu hu' => by
        have h : 0 < -positionsScale L δ 1 u := by
          have h := hu'.2.1
          simp [positionsScale] at h ⊢
          linarith
        linarith [hu.2.1]
    rw [← setIntegral_union hdisj measurableSet_positionsDomain h1 h2]
    exact setIntegral_congr_set (positionsDomain_union_ae_eq hinv hδ).symm
  have h1 : (1 : ℝ) * 1 = 1 := one_mul 1
  have h2 : (-1 : ℝ) * -1 = 1 := by norm_num
  have hfint : ∀ δ δ' : ℝ, δ' * δ' = 1 → IntegrableOn (f δ') (positionsDomain L δ' δ) :=
    fun δ δ' h => (hf δ' h).mono_set fun u hu => hu.1
  rw [hsplit 1 h1 _ (hpiece 1 1 h1 h1).1 (hpiece 1 (-1) h1 h2).1,
    hsplit (-1) h2 _ (hpiece (-1) 1 h2 h1).1 (hpiece (-1) (-1) h2 h2).1,
    hsplit 1 h1 _ (hfint 1 1 h1) (hfint (-1) 1 h1),
    hsplit (-1) h2 _ (hfint 1 (-1) h2) (hfint (-1) (-1) h2),
    (hpiece 1 1 h1 h1).2, (hpiece 1 (-1) h1 h2).2, (hpiece (-1) 1 h2 h1).2,
    (hpiece (-1) (-1) h2 h2).2]
  ring

/-- **A function of top degree preserved by an involution reversing the orientation** has equal
integrals over the two slices. -/
theorem integral_interiorDomain_eq_zero_of_involution
    (hdet : LinearMap.det L.toLinearMap = -1) {f : ℝ → ConfigurationVector n j 1 → ℝ}
    (hf : ∀ δ : ℝ, δ * δ = 1 → IntegrableOn (f δ) (interiorDomain δ))
    (hF : ∀ δ δ' : ℝ, δ * δ = 1 → δ' * δ' = 1 → ∀ u ∈ positionsDomain L δ δ',
      f δ u = (positionsChangeDeriv L δ δ' u).det * f δ' (positionsChange L δ δ' u)) :
    (∫ u in interiorDomain 1, f 1 u) - ∫ u in interiorDomain (-1), f (-1) u = 0 := by
  have h := integral_interiorDomain_involution hinv hf hF
  rw [hdet] at h
  linarith

end QuantisationTheory.BVBFV
