/-
Fields without zeros which point out along the ends.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.EndFrame
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.TorusEnd
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Datum

/-!
# Outward fields

The signs of monopoles on a piece are read against a field without zeros which far out on each
end is the coordinate field along the end.  Such a field is the last field of a frame adapted to
the ends, so every piece with a global frame has one.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.endDirection`: the direction along the end.
* `SeibergWitten.TorsionSide.TorusManifold.OutwardField`: the fields.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.exists_outwardField_bound_eq_zero`,
  `SeibergWitten.TorsionSide.TorusManifold.nonempty_outwardField`: framed pieces have one.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold SeibergWitten.Cylinder

noncomputable section

namespace SeibergWitten.TorsionSide

/-- The tangent vector along the line of the thickened torus. -/
def endDirection (p : Torus × ℝ) : TangentSpace endModel p :=
  (((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))), (1 : ℝ))

/-- The cover carries the last coordinate vector to the direction along the line. -/
theorem mfderiv_torusCover_single_two (y : Fin 3 → ℝ) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) endModel torusCover y (Pi.single 2 1) =
      endDirection (torusCover y) := by
  have hγ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ)
      (fun s : ℝ => y + s • (Pi.single 2 1 : Fin 3 → ℝ)) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (Pi.single 2 1 : Fin 3 → ℝ)) :=
    hasMFDerivAt_iff_hasFDerivAt.2
      ((ContinuousLinearMap.toSpanSingleton ℝ (Pi.single 2 1 : Fin 3 → ℝ)).hasFDerivAt.const_add y)
  have hy : (fun s : ℝ => y + s • (Pi.single 2 1 : Fin 3 → ℝ)) 0 = y := by simp
  have hT : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) endModel torusCover
      ((fun s : ℝ => y + s • (Pi.single 2 1 : Fin 3 → ℝ)) 0)
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) endModel torusCover y) := by
    rw [hy]
    exact (contMDiff_torusCover.mdifferentiableAt (by simp)).hasMFDerivAt
  have hfun : torusCover ∘ (fun s : ℝ => y + s • (Pi.single 2 1 : Fin 3 → ℝ)) =
      fun s => ((torusCover y).1, y 2 + s) := by
    funext s
    simp [torusCover]
  have hline : HasMFDerivAt 𝓘(ℝ, ℝ) endModel (fun s : ℝ => ((torusCover y).1, y 2 + s)) 0
      ((0 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ]
        TangentSpace ((𝓡 1).prod (𝓡 1)) (torusCover y).1).prod
        (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const (torusCover y).1 (0 : ℝ)).prodMk
      (hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id (0 : ℝ)).const_add (y 2)))
  have h := hT.comp 0 hγ
  rw [hfun] at h
  have h' := DFunLike.congr_fun (hasMFDerivAt_unique h hline) (1 : ℝ)
  refine Eq.trans ?_ h'
  exact congrArg (mfderiv 𝓘(ℝ, Fin 3 → ℝ) endModel torusCover y)
    (one_smul ℝ (Pi.single 2 1 : Fin 3 → ℝ)).symm

/-- The reflection of the first angle when `c = -1`. -/
private def angleScale (c : ℝ) (hc : c * c = 1) : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.pi ![c • ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1,
      ContinuousLinearMap.proj 2])
    (ContinuousLinearMap.pi ![c • ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1,
      ContinuousLinearMap.proj 2])
    (fun y => by funext k; fin_cases k <;> simp [← mul_assoc, hc])
    fun y => by funext k; fin_cases k <;> simp [← mul_assoc, hc]

private theorem angleScale_apply {c : ℝ} (hc : c * c = 1) (y : Fin 3 → ℝ) :
    angleScale c hc y = ![c * y 0, y 1, y 2] ∧ (angleScale c hc).symm y = ![c * y 0, y 1, y 2] := by
  constructor <;> (funext k; fin_cases k <;> simp [angleScale])

namespace TorusManifold

variable (P : TorusManifold)

/-- A field without zeros which far out on each end is the field along the end. -/
structure OutwardField where
  /-- The field. -/
  toFun : P.Field
  /-- It is smooth. -/
  contMDiff : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, toFun x⟩ : TangentBundle (𝓡 3) P.carrier)
  /-- It has no zeros. -/
  ne_zero : ∀ x, toFun x ≠ 0
  /-- Where it is the field along the ends. -/
  bound : ℝ
  /-- There it is. -/
  apply_torusEnd : ∀ i p, bound ≤ p.2 →
    toFun (P.torusEnd i p) = mfderiv endModel (𝓡 3) (P.torusEnd i) p (endDirection p)

variable {P}

/-- **Every piece with a global frame has an outward field** which is the field along the ends on
their closed halves. -/
theorem exists_outwardField_bound_eq_zero {e : Fin 3 → P.Field}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ∃ Q : P.OutwardField, Q.bound = 0 := by
  classical
  have h0 : (0 : Fin 3 → ℝ) ∈ slab 1 := by simp [mem_slab]
  let c : Fin P.numEnds → ℝ := fun i =>
    if 0 < (collarMatrix he (P.endCollar i) 0).det then 1 else -1
  have hc : ∀ i, c i * c i = 1 := fun i => by simp only [c]; split_ifs <;> norm_num
  let A : Fin P.numEnds → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) := fun i => angleScale (c i) (hc i)
  have hA2 : ∀ i y, A i y 2 = y 2 := fun i y => by simp [A, (angleScale_apply (hc i) y).1]
  have hs2 : ∀ i y, (A i).symm y 2 = y 2 := fun i y => by simp [A, (angleScale_apply (hc i) y).2]
  have hbasis : ∀ i, ∃ b : Fin 2 → Fin 3 → ℝ, b 0 0 * b 1 1 - b 0 1 * b 1 0 ≠ 0 ∧
      ∀ l, l ∈ torusPeriods.map (A i : (Fin 3 → ℝ) →+ (Fin 3 → ℝ)) ↔
        ∃ n : Fin 2 → ℤ, l = (n 0 : ℝ) • b 0 + (n 1 : ℝ) • b 1 := fun i => by
    refine ⟨![A i (Pi.single 0 1), A i (Pi.single 1 1)], ?_, fun l => ⟨?_, fun ⟨n, hn⟩ => ?_⟩⟩
    · have : c i ≠ 0 := fun h => by simpa [h] using hc i
      simp [A, (angleScale_apply (hc i) _).1, this]
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨n, rfl⟩ := mem_torusPeriods.1 hm
      exact ⟨n, by simp⟩
    · exact ⟨_, mem_torusPeriods.2 ⟨n, rfl⟩, by simp [hn]⟩
  set Ψ : Fin P.numEnds → (Fin 3 → ℝ) → P.carrier := fun i => P.endCollar i ∘ (A i).symm
  have hΨ : ∀ i ℓ, IsTorusCollar (𝓡 3) (Ψ i)
      (torusPeriods.map (A i : (Fin 3 → ℝ) →+ (Fin 3 → ℝ))) ℓ := fun i ℓ =>
    (P.isTorusCollar_endCollar i ℓ).comp_linear (A i) (hA2 i) (hbasis i)
  have himage : ∀ i a, Ψ i '' {y | a ≤ y 2} = P.torusEnd i '' {p | a ≤ p.2} := fun i a => by
    rw [← P.image_endCollar i a, image_comp]
    congr 1
    ext z
    refine ⟨?_, fun hz => ⟨A i z, ?_, (A i).symm_apply_apply z⟩⟩
    · rintro ⟨y, hy, rfl⟩
      show a ≤ (A i).symm y 2
      rwa [hs2]
    · show a ≤ A i z 2
      rwa [hA2]
  have hdisj : Pairwise fun i j => Disjoint (range (Ψ i)) (range (Ψ j)) := fun i j hij => by
    have hr : ∀ k, range (Ψ k) = range (P.torusEnd k) := fun k => by
      rw [(A k).symm.surjective.range_comp, P.range_endCollar k]
    show Disjoint _ _
    rw [hr, hr]
    exact P.disjoint_torusEnd hij
  have hpos : ∀ i, ∀ y ∈ slab 1, 0 < (collarMatrix he (Ψ i) y).det := fun i => by
    have hne : ∀ y ∈ slab 1, (collarMatrix he (Ψ i) y).det ≠ 0 := fun y hy =>
      (hΨ i 1).det_collarMatrix_ne_zero he hy
    have hcont : ContinuousOn (fun y => (collarMatrix he (Ψ i) y).det) (slab 1) := fun y hy => by
      have h : ∀ a b, ContinuousAt (fun z => collarMatrix he (Ψ i) z a b) y := fun a b =>
        ((hΨ i 1).contDiffAt_collarMatrix he hy a b).continuousAt
      simp only [Matrix.det_fin_three]
      exact (by fun_prop : ContinuousAt _ y).continuousWithinAt
    have hzero : 0 < (collarMatrix he (Ψ i) 0).det := by
      refine lt_of_le_of_ne ?_ (hne 0 h0).symm
      have hm : (A i).symm 0 = 0 := map_zero _
      show (0 : ℝ) ≤ (collarMatrix he (P.endCollar i ∘ ((A i).symm : (Fin 3 → ℝ) →L[ℝ] _)) 0).det
      rw [(P.isTorusCollar_endCollar i 1).collarMatrix_comp_linear he _ (by simpa [hm] using h0),
        Matrix.det_mul,
        show ((A i).symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) 0 = 0 from hm,
        show (Matrix.of fun j k => ((A i).symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) (Pi.single j 1) k).det
          = c i by simp [Matrix.det_fin_three, A, (angleScale_apply (hc i) _).2]]
      simp only [c]
      split_ifs with h
      · simpa using h.le
      · linarith [not_lt.1 h]
    refine fun y hy => (hne y hy).lt_or_gt.resolve_left fun h => ?_
    have hconv : Convex ℝ (slab 1) := by
      have : slab 1 = (LinearMap.proj 2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) ⁻¹' Ioo (-1) 1 := by
        ext w
        simp [mem_slab, abs_lt]
      rw [this]
      exact (convex_Ioo _ _).linear_preimage _
    obtain ⟨z, hz, hz0⟩ := hconv.isPreconnected.intermediate_value hy h0 hcont
      (show (0 : ℝ) ∈ Icc _ _ from ⟨h.le, hzero.le⟩)
    exact hne z hz hz0
  obtain ⟨e', he', -, -, had⟩ := exists_isAdaptedFrame_end hΨ hdisj
    (fun i => by rw [himage]; exact P.isClosed_image_torusEnd i) he hpos
  refine ⟨⟨e' 2, contMDiffOn_univ.1 (he'.contMDiffOn 2),
    fun x => (he'.linearIndependent (mem_univ x)).ne_zero 2, 0, fun i p hp => ?_⟩, rfl⟩
  obtain ⟨φ, -, -, hφ⟩ := had i
  obtain ⟨z, rfl⟩ := surjective_torusCover p
  have hz : (A i).symm (A i z) = z := (A i).symm_apply_apply z
  have h := hφ (A i z) (by rw [hA2]; exact lt_of_lt_of_le (by norm_num) hp) 2
  simp only [axisRotation_eq, Fin.sum_univ_three] at h
  simp only [Matrix.cons_val, Matrix.of_apply, zero_smul, one_smul, zero_add] at h
  have hd : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (A i).symm (A i z)
      ((A i).symm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) :=
    hasMFDerivAt_iff_hasFDerivAt.2 (A i).symm.hasFDerivAt
  have hE := (P.isLocalDiffeomorph_torusEnd i).mdifferentiable (by simp) (torusCover z)
  have hcomp : mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (Ψ i) (A i z) (Pi.single 2 1) =
      mfderiv endModel (𝓡 3) (P.torusEnd i) (torusCover z) (endDirection (torusCover z)) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endCollar i) ((A i).symm (A i z))
        ((mfderiv endModel (𝓡 3) (P.torusEnd i) (torusCover z)).comp
          (mfderiv 𝓘(ℝ, Fin 3 → ℝ) endModel torusCover z)) := by
      rw [hz]
      exact hE.hasMFDerivAt.comp z (contMDiff_torusCover.mdifferentiableAt (by simp)).hasMFDerivAt
    rw [(h1.comp (A i z) hd).mfderiv, ← mfderiv_torusCover_single_two z]
    have hsing : (A i).symm (Pi.single 2 1) = Pi.single 2 1 := by
      rw [(angleScale_apply (hc i) _).2]
      funext k
      fin_cases k <;> simp
    exact congrArg (fun v : Fin 3 → ℝ => mfderiv endModel (𝓡 3) (P.torusEnd i) (torusCover z)
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) endModel torusCover z v)) hsing
  have hpt : Ψ i (A i z) = P.torusEnd i (torusCover z) := by
    show P.torusEnd i (torusCover ((A i).symm (A i z))) = _
    rw [hz]
  exact ((congrArg (fun w => (e' 2 w : EuclideanSpace ℝ (Fin 3))) hpt).symm.trans h).trans hcomp

/-- Every piece with a global frame has an outward field. -/
theorem nonempty_outwardField {e : Fin 3 → P.Field}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) : Nonempty P.OutwardField :=
  (exists_outwardField_bound_eq_zero he).nonempty

end TorusManifold

end SeibergWitten.TorsionSide

end
