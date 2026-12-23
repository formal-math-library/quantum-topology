/-
Below each level a closed piece has finitely many monopoles.
-/
import Canon.Lemmas.SeibergWitten.Compactness.BaseRemainder
import Canon.Lemmas.SeibergWitten.Compactness.UniformBound
import Canon.Lemmas.SeibergWitten.Cylinder.EndEnergy
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Patching
import Canon.Lemmas.SeibergWitten.Invariance.FiniteOrbits
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.ClosedCounts
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.ClosedChamber
import Canon.Lemmas.SeibergWitten.TorsionSide.StretchedRegular

/-!
# Finitely many monopoles of a closed piece below a level

For regular data of a closed connected piece every monopole of a field is non-degenerate, so the
form of every field is suitable and each structure has finitely many monopoles up to conjugation.
Below a level of the class there are finitely many forms, so the curvatures of the monopoles are
bounded in the square mean, and infinitely many of them would have conjugate fields, of one
structure.  So there are finitely many.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.isSuitable_form`: the forms are suitable.
* `SeibergWitten.TorsionSide.TorusManifold.Data.finite_homologous`: one structure.
* `SeibergWitten.TorsionSide.TorusManifold.Data.finite_relClass_le_of_numEnds_eq_zero`: one level.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.Data

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.Data b)

/-- The degree against the periods is bounded by the level of the class. -/
theorem sum_periods_mul_degree_le (m : P.H) (u : P.Field) :
    ∑ j, d.periods j * d.degree u j ≤ b.constr ℤ d.periods (d.fieldClass m u) +
      ∑ j, (|d.periods j| / 2 + d.periods j * ((b.coord j m : ℝ) / 2)) := by
  simp only [fieldClass, map_sum, map_zsmul, Basis.constr_basis, zsmul_eq_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h : d.periods j * (d.degree u j - (b.coord j m : ℝ) / 2 -
      round (d.degree u j - (b.coord j m : ℝ) / 2)) ≤ |d.periods j| * (1 / 2) :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_sub_round _) (abs_nonneg _))
  linarith

variable [CompactSpace P.carrier] [ConnectedSpace P.carrier]

/-- **The forms of regular data are suitable.** -/
theorem isSuitable_form (hP : P.numEnds = 0) {u : P.Field}
    (hu : IsEndField d.isFrame d.endField u) (k : ℕ) :
    IsSuitable d.isFrame u k (d.form u) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hu' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) P.carrier)) ∧ ∀ x, u x ≠ 0 :=
    ⟨hu.contMDiff, hu.ne_zero⟩
  have hη := fun l => d.form_mem_restrictedPerturbations hP hu l
  refine isSuitable_of_forall_isNondegenerate hE hu' hη (fun c hc => ?_) k
  obtain ⟨f, c', hf, heq, hc', hcc'⟩ :=
    exists_smooth_gaugeEquivalent hE hu' (d.contMDiff_form_frame u) hc
  have hm := isEndMonopole_of_compactSpace hf d.contMDiff_reference heq
  have hm' := (hcc'.isMonopole_iff hE).1 hc
  refine (hcc'.isNondegenerate_iff hE).2 ((isNondegenerate_iff_injective hE d.isFrame hu' _ _).2
    ⟨hm', hm'.isIrreducible_of_mem_restrictedPerturbations hE hu' (hη 0),
      (injective_iff_map_eq_zero _).2 fun J hJ => d.regular u f hu hm J ?_⟩)
  have h0 : ((fun x => linearizationAt d.isFrame u x ((c'.1 x).1.1) ((c'.1 x).1.2)
        (J.1 x) : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
          (ae (frameVolume d.frame)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) =
      ((0 : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae (frameVolume d.frame)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) := hJ
  filter_upwards [Germ.coe_eq.1 h0, hc'] with x h1 h2
  rw [h2] at h1
  exact h1

/-- **A structure has finitely many monopoles up to conjugation.** -/
theorem finite_homologous (hP : P.numEnds = 0) {v : P.Field}
    (hv : IsEndField d.isFrame d.endField v) :
    {z : d.Zero | SmoothEulerStructure.Homologous (𝓡 3) (d.zeroField z) v}.Finite := by
  obtain ⟨N, hN⟩ :=
    (d.isSuitable_form hP hv 0).exists_isMonopoleCount_iff finrank_euclideanSpace_fin
  refine (finite_and_finsum_eq_sum_monopoleCount (ε := 0) (sgn := fun _ => 0) d.form_conjugate
    d.contMDiff_form_frame d.contMDiff_reference (fun _ : Unit => v) (fun _ => hv)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun p => ?_)
    (fun _ _ _ => (zero_mul _).symm) (fun _ => (hN N).2 rfl)).1
  obtain ⟨g, hg, hg1, hgc, -⟩ :=
    (endZero_mk_eq_iff (Quot.out (Quot.mk _ p : d.Zero)) p).1 (Quot.out_eq _)
  have h := homologous_of_conjugation d.isFrame (d.isEndField_zeroField _).contMDiff
    (d.isEndField_zeroField _).ne_zero p.2.1.contMDiff p.2.1.ne_zero hg.continuous hg1 hgc
  exact ⟨fun hp => ⟨(), h.trans hp⟩, fun ⟨_, hp⟩ => h.symm.trans hp⟩

omit [ConnectedSpace P.carrier] in
/-- Below each level the curvatures of the monopoles are bounded in the square mean. -/
theorem exists_eLpNorm_curvature_le_of_compactSpace (c : ℝ) : ∃ C : ℝ≥0, ∀ u f,
    IsEndField d.isFrame d.endField u →
      IsEndMonopole d.isFrame u (d.form u) d.reference f →
      ∑ j, d.periods j * d.degree u j ≤ c →
      eLpNorm (fun x (l : Fin 3) => curvature d.isFrame u x (f x).2
        (fun i => (frameDeriv d.frame i f x).2) (l + 1) (l + 2)) 2 (frameVolume d.frame) ≤ C := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hdir : ∀ {v : P.Field}, IsEndField d.isFrame d.endField v →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction d.isFrame v) ∧
        ∀ x, direction d.isFrame v x 0 ^ 2 + direction d.isFrame v x 1 ^ 2 +
          direction d.isFrame v x 2 ^ 2 = 1 := fun {v} hv =>
    ⟨contMDiff_direction d.isFrame v hv.contMDiff hv.ne_zero, fun x => by
      simpa [Fin.sum_univ_three] using sum_direction_sq d.isFrame v (hv.ne_zero x)⟩
  obtain ⟨h0, h0'⟩ := hdir d.isEndField
  obtain ⟨K, hK0, hK⟩ := exists_bound_spinorRemainder h0
  obtain ⟨F, hF⟩ := ((d.finite_form c).image fun η : P.TwoForm =>
    ∫ x, ∑ k, η x ![d.frame (k + 1) x, d.frame (k + 2) x] ^ 2 ∂frameVolume d.frame).bddAbove
  set B := 16 * (3 * K + 14 * K ^ 2) ^ 2 * (frameVolume d.frame).real univ + 6 * F
  refine ⟨(√B).toNNReal, fun u f hu hf hc => ?_⟩
  obtain ⟨hd, hd'⟩ := hdir hu
  obtain ⟨r, hr⟩ := exists_configuration_of_contMDiff d.isFrame hf.contMDiff
  have hrm : IsMonopole d.isFrame u (d.form u) r := by
    filter_upwards [hr] with x hx
    rw [hx]
    exact hf.equation x
  have hle := (hrm.integral_le hE hd hd' hK0
    fun k x => by rw [spinorRemainder_eq_of_unit hd hd' h0 h0' k]; exact hK k x).2
  have hFu := hF (mem_image_of_mem _ (mem_image_of_mem d.form
    (show u ∈ {u | IsEndField d.isFrame d.endField u ∧ ∑ j, d.periods j *
      IsTuraevClass.degree P.orientation d.isFrame (d.circleMap j) u ≤ c} from ⟨hu, hc⟩)))
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  have hmem : MemLp (fun x (l : Fin 3) => curvature d.isFrame u x (f x).2
      (fun i => (frameDeriv d.frame i f x).2) (l + 1) (l + 2)) 2 (frameVolume d.frame) :=
    (continuous_pi fun l : Fin 3 => continuous_curvature_of_contMDiff hd hf.contMDiff (l + 1)
      (l + 2)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
  refine ENNReal.ofReal_le_ofReal (toReal_eLpNorm_le_sqrt hmem (le_of_eq_of_le ?_ (hle.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hFu (by norm_num))))))
  exact integral_congr_ae (hr.mono fun x hx => by simp [hx])

/-- **Below each level a closed piece has finitely many monopoles.** -/
theorem finite_relClass_le_of_numEnds_eq_zero (hP : P.numEnds = 0) (m : P.H) (k : ℝ) :
    {z : d.Zero | b.constr ℤ d.periods (d.relClass m z) ≤ k}.Finite := by
  by_contra hinf
  have e := Set.Infinite.natEmbedding _ hinf
  set u : ℕ → P.Field := fun i => d.zeroField (e i).1
  set f : ℕ → P.carrier → ℍ[ℝ] × (Fin 3 → ℝ) := fun i => (Quot.out (e i).1).1.2
  set c := k + ∑ j, (|d.periods j| / 2 + d.periods j * ((b.coord j m : ℝ) / 2))
  have hu : ∀ i, IsEndField d.isFrame d.endField (u i) := fun i => d.isEndField_zeroField _
  have hf : ∀ i, IsEndMonopole d.isFrame (u i) (d.form (u i)) d.reference (f i) := fun i =>
    d.isEndMonopole_out _
  have hc : ∀ i, ∑ j, d.periods j * d.degree (u i) j ≤ c := fun i =>
    (d.sum_periods_mul_degree_le m (u i)).trans (add_le_add (e i).2 le_rfl)
  obtain ⟨C, hC⟩ := d.exists_eLpNorm_curvature_le_of_compactSpace c
  set a : ℕ → P.carrier → Fin 3 → ℝ := fun i x => (f i x).2
  have hda : ∀ i x, (fun m => frameDeriv d.frame m (a i) x) =
      fun m => (frameDeriv d.frame m (f i) x).2 := fun i x => funext fun m =>
    frameDeriv_clm_apply d.frame m (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
      ((hf i).contMDiff.mdifferentiableAt (by simp))
  obtain ⟨S, j, _, _, hS, -, -, hg⟩ := exists_infinite_conjugate (he := d.isFrame) (u := u)
    (V := (∅ : Set P.carrier)) (F := ∅) isOpen_empty isClosed_empty subset_rfl
    (by simpa using isCompact_univ)
    (fun i => contMDiff_direction d.isFrame (u i) (hu i).contMDiff (hu i).ne_zero)
    (fun i x => dotProduct_direction_self d.isFrame (u i) ((hu i).ne_zero x))
    (a := a)
    (fun i => (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp (hf i).contMDiff)
    (fun _ _ h => h.elim)
    (fun K _ => ⟨C, fun i => by
      simp only [hda]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        (hC (u i) (f i) (hu i) (hf i) (hc i))⟩)
    ⟨0, fun i => by simp⟩
  refine hS (((d.finite_homologous hP (hu j)).preimage
    ((Subtype.val_injective.comp e.injective).injOn (s := univ).mono (subset_univ _))).subset
      fun i hi => ?_)
  obtain ⟨g, hg, hg1, -, hgc, -⟩ := hg i hi
  exact (homologous_of_conjugation d.isFrame (hu i).contMDiff (hu i).ne_zero (hu j).contMDiff
    (hu j).ne_zero hg.continuous hg1 hgc).symm

end SeibergWitten.TorsionSide.TorusManifold.Data

end
