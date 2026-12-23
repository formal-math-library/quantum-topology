/-
Systems of horoballs of equal volume: existence, uniqueness and naturality.
-/
import Canon.Lemmas.SpineCalculus.EpsteinPenner.CanonicalCells
import Canon.Lemmas.Hyperbolic.HoroballVolume
import Canon.Lemmas.Hyperbolic.CuspBasisHoroballs

/-!
# Cusp neighbourhoods of equal volume

A cusp basis gives horoballs of equal volume: those of heights proportional to the roots of the
areas of the cusps, high enough. Two such systems differ by one scale factor in the light cone, so
they have the same canonical cells.

## Main results

* `SpineCalculus.EpsteinPenner.exists_isEqualVolumeSystem`
* `SpineCalculus.EpsteinPenner.exists_scale`: two systems differ by one factor.
* `SpineCalculus.EpsteinPenner.isCanonicalCell_iff_of_isEqualVolumeSystem`: independence.
* `SpineCalculus.EpsteinPenner.horoballVolume_conj`: the volumes are invariant under
  conjugation.
-/

noncomputable section

open Set Matrix MeasureTheory Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure
open Complex ComplexConjugate
open scoped MatrixGroups OnePoint ENNReal

namespace SpineCalculus.EpsteinPenner

/-- Dilating the coordinate of a horoball scales its vector. -/
theorem horoballVector_mul_dilationMatrix (G : SL(2, ℂ)) (c : ℝ) (hc : 0 < c) :
    horoballVector (G * dilationMatrix c hc) = c • horoballVector G := by
  refine eq_of_forall_polar_ofPoint_eq fun p => ?_
  obtain ⟨q, rfl⟩ : ∃ q, (G * dilationMatrix c hc) • q = p := ⟨_, smul_inv_smul _ p⟩
  rw [polar_horoballVector, map_smul, LinearMap.smul_apply, mul_smul, polar_horoballVector,
    dilationMatrix_smul_t, smul_eq_mul]
  field_simp

/-- A horoball is determined by its vector. -/
theorem horoball_eq_of_horoballVector_eq {G G' : SL(2, ℂ)}
    (h : horoballVector G = horoballVector G') : horoball G = horoball G' :=
  Set.ext fun p => by rw [← polar_horoballVector_lt_iff, h, polar_horoballVector_lt_iff]

/-- The closed horoballs transform in the same way. -/
theorem image_closedHoroball (A G : SL(2, ℂ)) :
    moebius A '' closedHoroball G = closedHoroball (A * G) := by
  rw [closedHoroball, closedHoroball, image_image]
  exact image_congr fun p _ => (mul_smul A G p).symm

/-- Two independent complex numbers span a parallelogram of positive area. -/
theorem abs_im_conj_mul_pos {a b : ℂ} (h : LinearIndependent ℝ ![a, b]) :
    0 < |(conj a * b).im| := by
  refine abs_pos.2 fun h0 => ?_
  have ha : a ≠ 0 := h.ne_zero 0
  have hb : b = ((conj a * b).re / normSq a) • a := by
    refine mul_left_cancel₀ ((map_ne_zero conj).2 ha) ?_
    rw [Complex.real_smul, mul_left_comm, ← normSq_eq_conj_mul_self, ← ofReal_mul,
      div_mul_cancel₀ _ (normSq_pos.2 ha).ne']
    exact Complex.ext rfl h0
  rw [LinearIndependent.pair_iff] at h
  exact absurd (h ((conj a * b).re / normSq a) (-1) (by rw [neg_one_smul, ← hb, add_neg_cancel])).2
    (by norm_num)

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)}

/-- Open horoballs lie in the closed ones. -/
theorem horoball_subset_closedHoroball (G : SL(2, ℂ)) : horoball G ⊆ closedHoroball G :=
  image_mono fun _ hp => le_of_lt (show (1 : ℝ) < _ from hp)

/-- **A cusp basis gives neighbourhoods of equal volume.** -/
theorem exists_isEqualVolumeSystem (B : S.CuspBasis k) :
    ∃ g : Fin k → SL(2, ℂ), S.IsEqualVolumeSystem g := by
  obtain ⟨g₀, a, b, hab, hm, hl, hsep, K, hK, hcov⟩ := B.isCuspBasis
  set V : Fin k → ℝ := fun i => |(conj (a i) * b i).im| / 2
  have hV : ∀ i, 0 < V i := fun i => half_pos (abs_im_conj_mul_pos (hab i))
  -- one factor above the reciprocals of the roots of all areas
  set R := 1 + ∑ i, (√(V i))⁻¹
  have hR0 : 0 < R := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i _ => inv_nonneg.2 (Real.sqrt_nonneg _))
  set c : Fin k → ℝ := fun i => R * √(V i) with hcdef
  have hc : ∀ i, 1 < c i := fun i => by
    show 1 < R * √(V i)
    have hs := Real.sqrt_pos.2 (hV i)
    rw [← inv_mul_cancel₀ hs.ne', mul_lt_mul_iff_left₀ hs]
    exact lt_of_le_of_lt (Finset.single_le_sum (f := fun i => (√(V i))⁻¹)
      (fun i _ => inv_nonneg.2 (Real.sqrt_nonneg _)) (Finset.mem_univ i)) (lt_one_add _)
  have hclosed : ∀ i j, ∀ γ ∈ S.Γ,
      (γ '' horoball (g₀ i) ∩ closedHoroball (g₀ j * dilationMatrix (c j)
        (one_pos.trans (hc j)))).Nonempty →
      i = j ∧ γ ∈ Subgroup.closure {(B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace),
        (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)} := fun i j γ hγ hne =>
    hsep i j γ hγ (hne.mono (inter_subset_inter subset_rfl
      (closedHoroball_mul_dilationMatrix_subset (g₀ j) (hc j))))
  refine ⟨fun i => g₀ i * dilationMatrix (c i) (one_pos.trans (hc i)),
    ⟨B, fun i => ⟨_, _, linearIndependent_pair_div (hab i) (one_pos.trans (hc i)).ne',
      apply_mul_dilationMatrix_smul (hm i) _ _, apply_mul_dilationMatrix_smul (hl i) _ _⟩,
      fun i j γ hγ hne => hclosed i j γ hγ (hne.mono (inter_subset_inter
        (image_mono (closedHoroball_mul_dilationMatrix_subset (g₀ i) (hc i))) subset_rfl)),
      S.exists_isCompact_forall_exists_mem_mul_dilationMatrix hab hm hl hK hcov c
        fun i => one_pos.trans (hc i)⟩, fun i j => ?_⟩
  have hvol : ∀ i, S.horoballVolume (g₀ i * dilationMatrix (c i) (one_pos.trans (hc i))) =
      ENNReal.ofReal (1 / R ^ 2) := fun i => by
    refine (iSup_volume_horoball_eq S (linearIndependent_pair_div (hab i)
      (one_pos.trans (hc i)).ne') (B.meridian i).2 (B.longitude i).2
      (apply_mul_dilationMatrix_smul (hm i) _ _) (apply_mul_dilationMatrix_smul (hl i) _ _)
      fun γ hγ hne => (hclosed i i γ hγ ?_).2).trans ?_
    · refine hne.mono (inter_subset_inter (image_mono ?_) (horoball_subset_closedHoroball _))
      exact (horoball_subset_closedHoroball _).trans
        (closedHoroball_mul_dilationMatrix_subset (g₀ i) (hc i))
    · congr 1
      have e : (conj (a i / (c i : ℂ)) * (b i / (c i : ℂ))).im =
          (conj (a i) * b i).im / c i ^ 2 := by
        rw [map_div₀, conj_ofReal, div_mul_div_comm, ← ofReal_mul, div_ofReal_im, sq]
      rw [e, abs_div, abs_of_pos (pow_pos (one_pos.trans (hc i)) 2), div_right_comm]
      show V i / (R * √(V i)) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt (hV i).le]
      field_simp [(hV i).ne']
  exact (hvol i).trans (hvol j).symm

section Conj

variable {Y : Type*} [TopologicalSpace Y] {T : CompleteStructure Y} {A : SL(2, ℂ)}
  (hA : T.Γ = S.Γ.map (MulAut.conj (moebius A)).toMonoidHom)

include hA in
/-- Membership in the conjugate group. -/
theorem mem_conj_iff {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} :
    γ ∈ T.Γ ↔ (moebius A)⁻¹ * γ * moebius A ∈ S.Γ := by
  rw [hA, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

include hA in
/-- The volume of a cusp neighbourhood is invariant under conjugation. -/
theorem horoballVolume_conj (G : SL(2, ℂ)) :
    T.horoballVolume (A * G) = S.horoballVolume G := by
  have step : ∀ (Γ₁ Γ₂ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (M : SL(2, ℂ)) (H : SL(2, ℂ)),
      (∀ γ ∈ Γ₂, (moebius M)⁻¹ * γ * moebius M ∈ Γ₁) →
      ∀ B : Set UpperHalfSpace, MeasurableSet B ∧ B ⊆ horoball H ∧
          (∀ γ ∈ Γ₁, γ ≠ 1 → Disjoint (γ '' B) B) →
        volume B ≤ ⨆ C ∈ {C : Set UpperHalfSpace | MeasurableSet C ∧ C ⊆ horoball (M * H) ∧
          ∀ γ ∈ Γ₂, γ ≠ 1 → Disjoint (γ '' C) C}, volume C := by
    intro Γ₁ Γ₂ M H hconj B hB
    refine le_iSup₂_of_le (moebius M '' B) ⟨?_, ?_, fun γ hγ hne => ?_⟩ ?_
    · exact UpperHalfSpace.measurableSet_image_isometryEquiv _ hB.1
    · rw [← moebius_image_horoball]
      exact image_mono hB.2.1
    · have h1 : (moebius M)⁻¹ * γ * moebius M ≠ 1 := fun h => hne (by
        have := congrArg (fun δ => moebius M * δ * (moebius M)⁻¹) h
        simpa [mul_assoc] using this)
      have := (hB.2.2 _ (hconj γ hγ) h1).image
        (f := moebius M) (u := univ) (moebius M).injective.injOn (subset_univ _) (subset_univ _)
      rw [image_image] at this ⊢
      refine Disjoint.mono_left (le_of_eq (image_congr fun p _ => ?_)) this
      show γ (moebius M p) = moebius M ((moebius M)⁻¹ (γ (moebius M p)))
      exact ((moebius M).apply_symm_apply _).symm
    · rw [UpperHalfSpace.volume_image_isometryEquiv]
  refine le_antisymm (iSup₂_le fun B hB => ?_) (iSup₂_le fun B hB => ?_)
  · have := step T.Γ S.Γ A⁻¹ (A * G) (fun γ hγ => (mem_conj_iff hA).2 (by
      simpa [map_inv, mul_assoc] using hγ)) B hB
    rwa [inv_mul_cancel_left] at this
  · exact step S.Γ T.Γ A G (fun γ hγ => (mem_conj_iff hA).1 hγ) B hB

end Conj

/-- An element of the group conjugates it to itself. -/
theorem map_conj_eq_of_mem {A : SL(2, ℂ)} (hA : moebius A ∈ S.Γ) :
    S.Γ = S.Γ.map (MulAut.conj (moebius A)).toMonoidHom := by
  refine Subgroup.ext fun γ => ?_
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  refine ⟨fun h => S.Γ.mul_mem (S.Γ.mul_mem (S.Γ.inv_mem hA) h) hA, fun h => ?_⟩
  have := S.Γ.mul_mem (S.Γ.mul_mem hA h) (S.Γ.inv_mem hA)
  simpa [mul_assoc] using this

variable {k' : ℕ} {g' : Fin k' → SL(2, ℂ)} (hS : S.Γ ≤ orientationPreserving)
include hS

/-- **Two systems of equal volume differ by one factor in the light cone.** -/
theorem exists_scale (hg : S.IsEqualVolumeSystem g) (hg' : S.IsEqualVolumeSystem g') :
    ∃ c : ℝ, 0 < c ∧
      (∀ j A, moebius A ∈ S.Γ → ∃ i B, moebius B ∈ S.Γ ∧
        horoballVector (A * g' j) = c • horoballVector (B * g i)) ∧
      ∀ i B, moebius B ∈ S.Γ → ∃ j A, moebius A ∈ S.Γ ∧
        horoballVector (A * g' j) = c • horoballVector (B * g i) := by
  obtain ⟨m, l, a, b, h⟩ := exists_isCuspCoordinates hg
  obtain ⟨m', l', a', b', h'⟩ := exists_isCuspCoordinates hg'
  set V : Fin k → ℝ := fun i => |(conj (a i) * b i).im| / 2
  have hV : ∀ i, 0 < V i := fun i => half_pos (abs_im_conj_mul_pos (h.linearIndependent i))
  have hvol : ∀ i, S.horoballVolume (g i) = ENNReal.ofReal (V i) := fun i =>
    iSup_volume_horoball_eq S (h.linearIndependent i) (m i).2 (l i).2 (h.shift_meridian i)
      (h.shift_longitude i) fun γ hγ hne => (h.eq_of_nonempty i i γ hγ hne).2
  -- each vector of the second system is a multiple of one of the first
  have hex : ∀ j A, moebius A ∈ S.Γ → ∃ i B, moebius B ∈ S.Γ ∧ ∃ c : ℝ, 0 < c ∧
      horoballVector (A * g' j) = c • horoballVector (B * g i) := fun j A hA => by
    obtain ⟨v', hv'⟩ := exists_vec_eq (hΓ := hS) (g := g') j hA
    obtain ⟨v, hv⟩ := exists_cuspPoint_eq (hΓ := hS) h
      (isParabolicFixedPoint_cuspPoint (hΓ := hS) h' v')
    obtain ⟨i, B, hB, hvB⟩ := exists_eq_horoballVector v
    obtain ⟨hmem, hne, hq⟩ := vec_cuspSite_mem v
    obtain ⟨hmem', hne', hq'⟩ := vec_cuspSite_mem v'
    obtain ⟨c, hc⟩ := exists_smul_eq_of_polar_eq_zero hmem' hmem hne
      (polar_eq_zero_of_nullPoint_eq hq hq' hv)
    refine ⟨i, B, hB, c, ?_, by rw [← hv', ← hvB, hc]⟩
    have := height_pos hmem' hne'
    rw [← hc, map_smul, smul_eq_mul] at this
    exact pos_of_mul_pos_left this (height_pos hmem hne).le
  choose ι β hβ c hc hce using fun j => hex j 1 (by rw [map_one]; exact S.Γ.one_mem)
  have hce' : ∀ j, horoballVector (g' j) = c j • horoballVector (β j * g (ι j)) := fun j => by
    simpa using hce j
  -- the factor is the ratio of the roots of the volumes
  have hfac : ∀ j, S.horoballVolume (g' j) = ENNReal.ofReal (V (ι j) / c j ^ 2) := fun j => by
    set i := ι j with hi
    set B := β j with hB'
    set G := g i * dilationMatrix (c j) (hc j)
    have hball : horoball (g' j) = horoball (B * G) :=
      horoball_eq_of_horoballVector_eq (by
        rw [hce' j, ← mul_assoc, horoballVector_mul_dilationMatrix])
    have e : S.horoballVolume (g' j) = S.horoballVolume (B * G) := by
      simp only [CompleteStructure.horoballVolume, hball]
    rw [e, horoballVolume_conj (map_conj_eq_of_mem (hβ j))]
    refine (iSup_volume_horoball_eq S (linearIndependent_pair_div (h.linearIndependent i)
      (hc j).ne') (m i).2 (l i).2 (apply_mul_dilationMatrix_smul (h.shift_meridian i) _ _)
      (apply_mul_dilationMatrix_smul (h.shift_longitude i) _ _) fun γ hγ hne => ?_).trans ?_
    · -- the conjugate fixes the horoball of the second system, hence the vector of the first
      set δ := moebius B * γ * (moebius B)⁻¹ with hδ
      have hδΓ : δ ∈ S.Γ := S.Γ.mul_mem (S.Γ.mul_mem (hβ j) hγ) (S.Γ.inv_mem (hβ j))
      have hmeet : (δ '' horoball (g' j) ∩ horoball (g' j)).Nonempty := by
        obtain ⟨_, ⟨q, hq, rfl⟩, hq2⟩ := hne
        refine ⟨moebius B (γ q), ⟨moebius B q, hball ▸ ?_, ?_⟩, hball ▸ ?_⟩
        · exact moebius_image_horoball B G ▸ mem_image_of_mem _ hq
        · show moebius B (γ ((moebius B)⁻¹ (moebius B q))) = _
          rw [show (moebius B)⁻¹ (moebius B q) = q from (moebius B).symm_apply_apply q]
        · exact moebius_image_horoball B G ▸ mem_image_of_mem _ hq2
      obtain ⟨D, hD⟩ := MonoidHom.mem_range.1 (hS hγ)
      have hfix := linearAction_horoballVector_eq (hΓ := hS) h' (γ := ⟨δ, hδΓ⟩) (i := j)
        (h'.eq_of_nonempty j j δ hδΓ hmeet).2
      rw [linearAction_eq_congruence (A := B * D * B⁻¹) (by rw [map_mul, map_mul, map_inv, hD]),
        hce' j, map_smul] at hfix
      have hfixB := smul_right_injective Space (hc j).ne' hfix
      simp only [horoballVector, ← Module.End.mul_apply, ← map_mul] at hfixB
      have hDi : congruence D (horoballVector (g i)) = horoballVector (g i) := by
        have := congrArg (congruence B⁻¹) hfixB
        simp only [← Module.End.mul_apply, ← map_mul] at this
        rwa [show B⁻¹ * (B * D * B⁻¹ * (B * g i)) = D * g i by group, inv_mul_cancel_left,
          map_mul, Module.End.mul_apply] at this
      set q := g i • UpperHalfSpace.mk 0 2 two_pos with hqdef
      refine (h.eq_of_nonempty i i γ hγ ⟨γ q, mem_image_of_mem _
        ⟨_, show (1 : ℝ) < 2 from one_lt_two, rfl⟩, ?_⟩).2
      rw [← polar_horoballVector_lt_iff, ← hDi, ← hD,
        show moebius D q = D • q from rfl, ← congruence_ofPoint, polar_congruence,
        polar_horoballVector_lt_iff]
      exact ⟨_, show (1 : ℝ) < 2 from one_lt_two, rfl⟩
    · congr 1
      have e : (conj (a i / (c j : ℂ)) * (b i / (c j : ℂ))).im =
          (conj (a i) * b i).im / c j ^ 2 := by
        rw [map_div₀, conj_ofReal, div_mul_div_comm, ← ofReal_mul, div_ofReal_im, sq]
      rw [e, abs_div, abs_of_pos (pow_pos (hc j) 2), div_right_comm]
  rcases Nat.eq_zero_or_pos k' with hk' | hk'
  · subst hk'
    refine ⟨1, one_pos, fun j => j.elim0, fun i B hB => ?_⟩
    obtain ⟨v, hv⟩ := exists_vec_eq (hΓ := hS) (g := g) i hB
    obtain ⟨v', -⟩ := exists_cuspPoint_eq (hΓ := hS) h'
      (isParabolicFixedPoint_cuspPoint (hΓ := hS) h v)
    exact v'.exists_of_eq.choose_spec.choose.elim0
  set j₀ : Fin k' := ⟨0, hk'⟩
  have hconst : ∀ j, c j = c j₀ := fun j => by
    have h1 := (hfac j).symm.trans ((hg'.2 j j₀).trans (hfac j₀))
    have h2 : V (ι j) = V (ι j₀) := by
      have := (hvol (ι j)).symm.trans ((hg.2 (ι j) (ι j₀)).trans (hvol (ι j₀)))
      exact (ENNReal.ofReal_eq_ofReal_iff (hV _).le (hV _).le).1 this
    rw [ENNReal.ofReal_eq_ofReal_iff (by have := hV (ι j); positivity)
      (by have := hV (ι j₀); positivity), h2,
      div_eq_div_iff (pow_pos (hc j) 2).ne' (pow_pos (hc j₀) 2).ne'] at h1
    exact ((pow_left_inj₀ (hc j₀).le (hc j).le two_ne_zero).1
      (mul_left_cancel₀ (hV _).ne' h1)).symm
  refine ⟨c j₀, hc j₀, fun j A hA => ⟨ι j, A * β j, ?_, ?_⟩, fun i B hB => ?_⟩
  · rw [map_mul]
    exact S.Γ.mul_mem hA (hβ j)
  · rw [horoballVector, map_mul, Module.End.mul_apply, ← horoballVector, hce' j, hconst j,
      map_smul, horoballVector, horoballVector, ← Module.End.mul_apply, ← map_mul, mul_assoc]
  · obtain ⟨v, hv⟩ := exists_vec_eq (hΓ := hS) (g := g) i hB
    obtain ⟨v', hv'⟩ := exists_cuspPoint_eq (hΓ := hS) h'
      (isParabolicFixedPoint_cuspPoint (hΓ := hS) h v)
    obtain ⟨j, A, hA, hvA⟩ := exists_eq_horoballVector v'
    refine ⟨j, A, hA, ?_⟩
    have hA' : moebius (A * β j) ∈ S.Γ := by rw [map_mul]; exact S.Γ.mul_mem hA (hβ j)
    obtain ⟨w, hw⟩ := exists_vec_eq (hΓ := hS) (g := g) (ι j) hA'
    have e : horoballVector (A * g' j) = c j₀ • w.vec := by
      rw [hw, horoballVector, map_mul, Module.End.mul_apply, ← horoballVector, hce' j, hconst j,
        map_smul, horoballVector, horoballVector, ← Module.End.mul_apply, ← map_mul, mul_assoc]
    rw [e, ← hv, cuspPoint_injective h (hv'.symm.trans ?_ : cuspPoint hS g v = cuspPoint hS g w)]
    show nullPoint v'.vec = nullPoint w.vec
    rw [hvA, e]
    have : (c j₀ : ℂ) ≠ 0 := ofReal_ne_zero.2 (hc j₀).ne'
    simp only [nullPoint, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_eq_zero, (hc j₀).ne',
      false_or, Complex.real_smul, ofReal_mul, mul_div_mul_left _ _ this]

/-- **The canonical cells do not depend on the system of equal volume.** -/
theorem isCanonicalCell_iff_of_isEqualVolumeSystem (hg : S.IsEqualVolumeSystem g)
    (hg' : S.IsEqualVolumeSystem g') (P : Set (OnePoint ℂ)) :
    S.IsCanonicalCell g' P ↔ S.IsCanonicalCell g P := by
  obtain ⟨c, hc, h1, h2⟩ := exists_scale hS hg hg'
  have hpt : ∀ {G G' : SL(2, ℂ)}, horoballVector G' = c • horoballVector G →
      lightConePoint G' = c • lightConePoint G ∧
        moebiusAtInfinity G' ∞ = moebiusAtInfinity G ∞ := fun {G G'} e => by
    refine ⟨by rw [← toMatrix_horoballVector, e, map_smul, toMatrix_horoballVector], ?_⟩
    rw [← nullPoint_horoballVector, e, ← nullPoint_horoballVector]
    have : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
    simp only [nullPoint, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_eq_zero, hc.ne',
      false_or, Complex.real_smul, ofReal_mul, mul_div_mul_left _ _ this]
  rw [isCanonicalCell_iff_products hS, isCanonicalCell_iff_products hS]
  constructor
  · rintro ⟨-, L, hL, rfl, hspan⟩
    refine ⟨hg, c • L, fun i B hB => ?_, Set.ext fun p => ⟨?_, ?_⟩, hspan⟩
    · obtain ⟨j, A, hA, e⟩ := h2 i B hB
      have := hL j A hA
      rwa [(hpt e).1, map_smul] at this
    · rintro ⟨j, A, hA, rfl, h⟩
      obtain ⟨i, B, hB, e⟩ := h1 j A hA
      exact ⟨i, B, hB, (hpt e).2.symm, by rwa [(hpt e).1, map_smul] at h⟩
    · rintro ⟨i, B, hB, rfl, h⟩
      obtain ⟨j, A, hA, e⟩ := h2 i B hB
      exact ⟨j, A, hA, (hpt e).2, by rwa [(hpt e).1, map_smul]⟩
  · rintro ⟨-, L, hL, rfl, hspan⟩
    refine ⟨hg', c⁻¹ • L, fun j A hA => ?_, Set.ext fun p => ⟨?_, ?_⟩, hspan⟩
    · obtain ⟨i, B, hB, e⟩ := h1 j A hA
      rw [(hpt e).1, LinearMap.smul_apply, map_smul, inv_smul_smul₀ hc.ne']
      exact hL i B hB
    · rintro ⟨i, B, hB, rfl, h⟩
      obtain ⟨j, A, hA, e⟩ := h2 i B hB
      exact ⟨j, A, hA, (hpt e).2, by
        rw [(hpt e).1, LinearMap.smul_apply, map_smul, inv_smul_smul₀ hc.ne']
        exact h⟩
    · rintro ⟨j, A, hA, rfl, h⟩
      obtain ⟨i, B, hB, e⟩ := h1 j A hA
      exact ⟨i, B, hB, (hpt e).2.symm, by
        rwa [(hpt e).1, LinearMap.smul_apply, map_smul, inv_smul_smul₀ hc.ne'] at h⟩

end SpineCalculus.EpsteinPenner
