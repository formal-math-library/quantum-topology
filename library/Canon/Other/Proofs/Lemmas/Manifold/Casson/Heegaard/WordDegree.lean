import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TupleDegree
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.WordDegree.Words

/-!
# The degree of a word map on tuples in `SU(2)`

The degree of `u ↦ (lift u (w i))ᵢ` over any target is the determinant of the matrix of exponent
sums of the words; at a regular value it is the sum of the signs of the differential at the
preimages.

Moving each letter into a small ball of its own is a homotopy of the radial extension to tuples of
quaternions, after which the preimages of `(-1, …, -1)` correspond to the terms of the determinant.

## Main results

* `Canon.CassonHeegaard.tupleDegree_wordMap`
* `Canon.CassonHeegaard.finite_wordMap_preimage`
* `Canon.CassonHeegaard.finsum_sign_det_differentialMatrix`
-/

noncomputable section

open Set Quaternion
open scoped ContDiff Quaternion

namespace Canon.CassonHeegaard

/-- Angles and a radius keeping the occurrences of the letters apart. -/
theorem exists_isSeparated {ι : Type*} [Fintype ι] (L : ι → List (ι × Bool)) :
    ∃ (δ : ℝ) (θ : ∀ i, Fin (L i).length → ℝ), 0 < δ ∧ IsSeparated δ θ := by
  let N := Fintype.card (Σ i, Fin (L i).length)
  let ang : (Σ i, Fin (L i).length) → ℝ := fun a =>
    ((Fintype.equivFin _ a : ℕ) : ℝ) / N * Real.pi
  have hang : ∀ a, ang a ∈ Icc 0 Real.pi := fun a =>
    ⟨by positivity, mul_le_of_le_one_left Real.pi_pos.le (div_le_one_of_le₀
      (Nat.cast_le.2 (Fintype.equivFin _ a).isLt.le) (Nat.cast_nonneg _))⟩
  have hinj : Function.Injective fun a => rotation (ang a) := fun a b h => by
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨a⟩).ne'
    have := rotation_injOn (hang a) (hang b) h
    simpa [ang, hN, Real.pi_ne_zero, Fin.val_inj] using this
  have hev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), 0 < δ ∧
      ∀ a b, a ≠ b → 8 * δ < ‖rotation (ang a) - rotation (ang b)‖ ^ 2 := by
    refine eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Filter.eventually_all.2 fun a =>
      Filter.eventually_all.2 fun b => ?_))
    rcases eq_or_ne a b with rfl | hab
    · exact Filter.Eventually.of_forall fun _ h => (h rfl).elim
    · refine ((continuous_const.mul continuous_id).continuousAt.eventually
        (gt_mem_nhds ?_)).mono fun δ h _ => h
      simpa using pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (hinj.ne hab))) 2
  obtain ⟨δ, hδ, hsep⟩ := hev.exists
  refine ⟨δ, fun i k => ang ⟨i, k⟩, hδ, fun a b z hz ha hb => ?_⟩
  by_contra hab
  exact lt_asymm (hsep a b hab) (IsFeltAt.norm_rotation_sub_lt hz ha hb)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- After the homotopy the degree is the determinant of the exponent sums. -/
theorem zeroDegree_letterFamily_one (e : ι ≃ Fin m) (w : ι → FreeGroup ι) {δ : ℝ} (hδ : 0 < δ)
    {θ : ∀ i, Fin (letters w i).length → ℝ} (hsep : IsSeparated δ θ) :
    zeroDegree (coneInCoords (letterFamily δ (letters w) θ 1) (-1))
        (realCoords.symm ⁻¹' {x : ι → ℍ[ℝ] | ∀ j, x j ≠ 0}) =
      (Matrix.of fun i k => exponentSum (e k) (FreeGroup.map e (w i))).det := by
  classical
  set C := {k : ∀ i, Fin (letters w i).length |
    Function.Injective fun i => letterVar (letters w) i (k i)} with hC
  have hne : ∀ x : ι → ℍ[ℝ], (∀ j, ‖x j‖ = 1) → ∀ j, x j ≠ 0 := fun x hx j e => by
    simpa [e] using hx j
  have hS : {x : ι → ℍ[ℝ] | x ∈ {x : ι → ℍ[ℝ] | ∀ j, x j ≠ 0} ∧ (∀ j, ‖x j‖ = 1) ∧
      letterFamily δ (letters w) θ 1 x = -1} = choicePoint θ '' C := by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · exact (isNegOnePreimage_iff hδ hsep x).1 hx.2
    · have h := (isNegOnePreimage_iff hδ hsep x).2 hx
      exact ⟨hne x h.1, h⟩
  have hsign : ∀ k ∈ C, (SignType.sign
      (fderiv ℝ (coneMap (letterFamily δ (letters w) θ 1) (-1)) (choicePoint θ k)).det : ℤ) =
      (choiceMatrix (letterVar (letters w)) (letterSign (letters w)) k).det := fun k hk =>
    sign_det_fderiv_choicePoint hδ hsep hk (-1)
  obtain ⟨-, hdeg⟩ := zeroDegree_coneInCoords_eq_finsum (c := -1)
    (f := letterFamily δ (letters w) θ 1) isOpen_nonzero (fun _ hx => hx)
    (fun x hx => (contDiffAt_letterFamily hδ (p := ((1 : ℝ), x)) hx).comp x
      (contDiffAt_const.prodMk contDiffAt_id))
    (fun x hx i => norm_letterFamily hδ 1 hx i) (fun i => by simp)
    (by rw [hS]; exact ((Set.toFinite C).image _).isCompact)
    fun x hxD hx he hdet => by
      obtain ⟨k, hk, rfl⟩ : x ∈ choicePoint θ '' C := hS ▸ ⟨hxD, hx, he⟩
      have hsq := det_choiceMatrix_sq _ _ letterSign_mul_self hk
      rw [← hsign k hk, hdet, sign_zero] at hsq
      simp at hsq
  rw [hdeg, hS, finsum_mem_image (choicePoint_injOn hsep hδ), finsum_mem_congr rfl hsign,
    finsum_mem_eq_toFinset_sum,
    Finset.sum_subset (Finset.subset_univ C.toFinset) fun k _ hk =>
      det_choiceMatrix_of_not_injective _ _ fun hi => hk (Set.mem_toFinset.2 hi),
    sum_det_choiceMatrix]
  exact congrArg Matrix.det (Matrix.ext fun i k => sum_letterSign_eq_exponentSum e w i k)

/-- **The degree of a word map** over any target is the determinant of the exponent sums, read
through a numbering of the generators. -/
theorem tupleDegree_wordMap (e : ι ≃ Fin m) (w : ι → FreeGroup ι) (c : SUTwoTuple ι) :
    tupleDegree (wordMap w) univ c =
      (Matrix.of fun i k => exponentSum (e k) (FreeGroup.map e (w i))).det := by
  obtain ⟨δ, θ, hδ, hsep⟩ := exists_isSeparated (letters w)
  choose γ hγs hγn hγ0 hγ1 using fun i => exists_path_to_neg_one (norm_toQuaternion (c i))
  set D := {x : ι → ℍ[ℝ] | ∀ j, x j ≠ 0} with hD
  set P : Set (ℝ × (ι → ℍ[ℝ])) := Prod.snd ⁻¹' D with hP
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Set.pi univ fun _ : ι => Metric.sphere (0 : ℍ[ℝ]) 1) :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_sphere _ _)
  have hne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Set.pi univ fun _ : ι => Metric.sphere (0 : ℍ[ℝ]) 1,
      p ∈ P := fun p hp j e => by
    have := mem_sphere_zero_iff_norm.1 (hp.2 j trivial)
    simp [e] at this
  have hcont : ContinuousOn (fun p : ℝ × (ι → ℍ[ℝ]) =>
      letterFamily δ (letters w) θ p.1 p.2 - fun i => γ i p.1)
      (Icc (0 : ℝ) 1 ×ˢ Set.pi univ fun _ : ι => Metric.sphere (0 : ℍ[ℝ]) 1) := fun p hp =>
    ((contDiffAt_letterFamily hδ (hne p hp)).continuousAt.sub
      (continuous_pi fun i => (hγs i).continuous.comp continuous_fst).continuousAt).continuousWithinAt
  have hZ := hK.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed hK.isClosed
    (isClosed_singleton (x := 0))) inter_subset_left
  have hhom := zeroDegree_coneInCoords_eq_of_homotopy
    (G := fun t => letterFamily δ (letters w) θ t) (γ := fun t i => γ i t)
    (isOpen_nonzero.preimage continuous_snd) (fun _ hp => hp)
    (fun p hp => contDiffAt_letterFamily hδ hp) (fun p hp i => norm_letterFamily hδ p.1 hp i)
    (contDiff_pi.2 hγs) (fun t i => hγn i t) (by
      convert hZ using 1
      ext ⟨t, x⟩
      exact ⟨fun h => ⟨⟨h.2.1, fun j _ => mem_sphere_zero_iff_norm.2 (h.2.2.1 j)⟩,
          sub_eq_zero.2 h.2.2.2⟩,
        fun h => ⟨hne _ h.1, h.1.1, fun j => mem_sphere_zero_iff_norm.1 (h.1.2 j trivial),
          sub_eq_zero.1 h.2⟩⟩)
  rw [show (fun i => γ i 0) = quaternionTuple c from funext hγ0,
    show (fun i => γ i 1) = (-1 : ι → ℍ[ℝ]) from funext hγ1] at hhom
  rw [← zeroDegree_letterFamily_one e w hδ hsep, tupleDegree,
    show coneOver (univ : Set (SUTwoTuple ι)) = D from Set.ext fun x => and_iff_left trivial]
  refine Eq.trans ?_ hhom
  refine zeroDegree_congr (isOpen_realCoords_preimage isOpen_nonzero) fun z hz => ?_
  simp only [coneInCoords]
  congr 1
  funext i
  have hx : ∀ j, realCoords.symm z j ≠ 0 := hz
  simp only [coneMap, quaternionExtension]
  congr 2
  rw [show quaternionTuple (wordMap w (direction (realCoords.symm z))) i =
      toQuaternion (wordMap w (direction (realCoords.symm z)) i) from rfl,
    ← letterFamily_zero_toQuaternion w θ (δ := δ)]
  rw [letterFamily_zero fun j => toQuaternion_ne_zero _, letterFamily_zero hx]
  refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
  rw [show toQuaternion (direction (realCoords.symm z) p.1) = unitize (realCoords.symm z p.1) from
    congrFun (quaternionTuple_direction hx) p.1, unitize_of_norm_eq_one (norm_unitize (hx _))]

variable (w : Fin m → FreeGroup (Fin m)) (y : SUTwoTuple (Fin m))

theorem isCompact_wordMap_preimage : IsCompact (univ ∩ wordMap w ⁻¹' {y}) := by
  have := CharacterVariety.compactSpace_suTwo
  rw [univ_inter]
  exact (isClosed_singleton.preimage (isSmoothFamily_wordMap w).continuous).isCompact

/-- A regular value of a word map has finitely many preimages. -/
theorem finite_wordMap_preimage
    (hy : ∀ u, wordMap w u = y → (differentialMatrix (wordMap w) u).det ≠ 0) :
    (wordMap w ⁻¹' {y}).Finite := by
  simpa using (tupleDegree_eq_finsum isOpen_univ (isSmoothFamily_wordMap w)
    (isCompact_wordMap_preimage w y) fun u _ => hy u).1

/-- At a regular value of a word map the signs of the differential at the preimages add up to the
determinant of the exponent sums. -/
theorem finsum_sign_det_differentialMatrix
    (hy : ∀ u, wordMap w u = y → (differentialMatrix (wordMap w) u).det ≠ 0) :
    ∑ᶠ u ∈ wordMap w ⁻¹' {y}, (SignType.sign (differentialMatrix (wordMap w) u).det : ℤ) =
      (Matrix.of fun i k => exponentSum k (w i)).det := by
  have h := (tupleDegree_eq_finsum isOpen_univ (isSmoothFamily_wordMap w)
    (isCompact_wordMap_preimage w y) fun u _ => hy u).2
  rw [tupleDegree_wordMap (Equiv.refl _) w y, univ_inter] at h
  simpa using h.symm

end Canon.CassonHeegaard

end
