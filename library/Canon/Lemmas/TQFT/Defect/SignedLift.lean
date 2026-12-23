/-
Changes of coordinates lifted to signed models.
-/
import Canon.AlgebraicTopology.TQFT.Defect.Incidence

/-!
# Changes of coordinates of a stratum

* `SignedModel.contDiffAt_of_comp_immersion`: a continuous change between two immersions is smooth.
* `SignedModel.signedLift`: a partial homeomorphism of `ℝ^j` on points with a sign.
* `HasCoordinates.change`: coordinates of a stratum followed by a local diffeomorphism.
-/

open Set Filter Topology SignedModel
open scoped ContDiff Manifold

noncomputable section

universe u

namespace SignedModel

section Immersion

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {j : ℕ}
  {k : (Fin j → ℝ) → Fin j → ℝ} {P P' : (Fin j → ℝ) → F} {v : Fin j → ℝ}

/-- A continuous change between two immersions is smooth. -/
theorem contDiffAt_of_comp_immersion [FiniteDimensional ℝ F] (hP : ContDiffAt ℝ ∞ P v)
    (hP' : ContDiffAt ℝ ∞ P' (k v)) (hinj : Function.Injective (fderiv ℝ P' (k v)))
    (hk : ContinuousAt k v) (h : P' ∘ k =ᶠ[𝓝 v] P) : ContDiffAt ℝ ∞ k v := by
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℝ P' (k v)).toLinearMap
    (LinearMap.ker_eq_bot.2 hinj)
  let G' : F →L[ℝ] Fin j → ℝ := LinearMap.toContinuousLinearMap G
  have hQ : ContDiffAt ℝ ∞ (G' ∘ P') (k v) := G'.contDiff.contDiffAt.comp _ hP'
  have hd : HasFDerivAt (G' ∘ P') ((ContinuousLinearEquiv.refl ℝ (Fin j → ℝ) :
      (Fin j → ℝ) ≃L[ℝ] Fin j → ℝ) : (Fin j → ℝ) →L[ℝ] Fin j → ℝ) (k v) := by
    have h1 := G'.hasFDerivAt.comp (k v) (hP'.differentiableAt (by simp)).hasFDerivAt
    have h2 : G'.comp (fderiv ℝ P' (k v)) = ((ContinuousLinearEquiv.refl ℝ (Fin j → ℝ) :
        (Fin j → ℝ) ≃L[ℝ] Fin j → ℝ) : (Fin j → ℝ) →L[ℝ] Fin j → ℝ) :=
      ContinuousLinearMap.ext fun w => LinearMap.congr_fun hG w
    rwa [h2] at h1
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hinv := hQ.to_localInverse hd hn
  have hleft := (hQ.hasStrictFDerivAt' hd hn).eventually_left_inverse
  have hcomp : ContDiffAt ℝ ∞ (hQ.localInverse hd hn ∘ (G' ∘ P)) v := by
    refine ContDiffAt.comp v ?_ (G'.contDiff.contDiffAt.comp _ hP)
    rw [show (G' ∘ P) v = (G' ∘ P') (k v) from congrArg G' h.self_of_nhds.symm]
    exact hinv
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hk.eventually hleft, h] with w h1 h2
  rw [← h1]
  exact congrArg _ (congrArg G' h2)

end Immersion

variable {j : ℕ}

/-- A partial homeomorphism of `ℝ^j` that multiplies the sign by `τ`. -/
def signedLift (τ : ℤˣ) (K : OpenPartialHomeomorph (Fin j → ℝ) (Fin j → ℝ)) :
    OpenPartialHomeomorph (SignedModel (univ : Set (Fin j → ℝ)))
      (SignedModel (univ : Set (Fin j → ℝ))) :=
  (mulSign τ).toOpenPartialHomeomorph ≫ₕ
    ((OpenPartialHomeomorph.refl ℤˣ).prod ((Homeomorph.Set.univ _).toOpenPartialHomeomorph ≫ₕ
      (K ≫ₕ (Homeomorph.Set.univ _).symm.toOpenPartialHomeomorph)))

variable {τ : ℤˣ} {K : OpenPartialHomeomorph (Fin j → ℝ) (Fin j → ℝ)}
  {p : SignedModel (univ : Set (Fin j → ℝ))}

theorem mem_signedLift_source : p ∈ (signedLift τ K).source ↔ (p.2 : Fin j → ℝ) ∈ K.source := by
  simp [signedLift, mulSign]

theorem mem_signedLift_target : p ∈ (signedLift τ K).target ↔ (p.2 : Fin j → ℝ) ∈ K.target := by
  simp [signedLift, mulSign]

theorem signedLift_fst : (signedLift τ K p).1 = τ * p.1 := rfl

theorem signedLift_snd : ((signedLift τ K p).2 : Fin j → ℝ) = K p.2 := rfl

theorem signedLift_symm_fst : ((signedLift τ K).symm p).1 = τ * p.1 := rfl

theorem signedLift_symm_snd : (((signedLift τ K).symm p).2 : Fin j → ℝ) = K.symm p.2 := rfl

theorem isExtendedBy_of_lift {f : SignedModel (univ : Set (Fin j → ℝ)) →
    SignedModel (univ : Set (Fin j → ℝ))} {g : (Fin j → ℝ) → Fin j → ℝ}
    (h1 : ∀ q, (f q).1 = τ * q.1) (h2 : ∀ q, ((f q).2 : Fin j → ℝ) = g q.2) :
    IsExtendedBy f p g := by
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    ((isOpen_discrete {p.1}).mem_nhds rfl)] with q hq
  exact ⟨by rw [h1, h1, show q.1 = p.1 from hq], h2 q⟩

/-- The lift of a diffeomorphism whose Jacobian has the sign `τ` is a change of coordinates. -/
theorem signedLift_mem_smoothGroupoid
    (hK : ∀ v ∈ K.source, ContDiffAt ℝ ∞ K v ∧ 0 < sign τ * (fderiv ℝ K v).det) :
    signedLift τ K ∈ smoothGroupoid (univ : Set (Fin j → ℝ)) := by
  have hsign : ∀ q : SignedModel (univ : Set (Fin j → ℝ)), (1 : ℤˣ) * (q.1 * (τ * q.1)) = τ :=
    fun q => by rw [one_mul, mul_left_comm, Int.units_mul_self, mul_one]
  refine ⟨fun p hp => ⟨by simp [KeepsInterior], K,
    isExtendedBy_of_lift (fun _ => signedLift_fst) fun _ => signedLift_snd, ?_, ?_⟩,
    fun p hp => ⟨by simp [KeepsInterior], K.symm,
    isExtendedBy_of_lift (fun _ => signedLift_symm_fst) fun _ => signedLift_symm_snd, ?_⟩⟩
  · exact (hK _ (mem_signedLift_source.1 hp)).1
  · rw [signedLift_fst, hsign]
    exact (hK _ (mem_signedLift_source.1 hp)).2
  · have hp' := mem_signedLift_target.1 hp
    obtain ⟨h1, h2⟩ := hK _ (K.map_target hp')
    have hdet : (fderiv ℝ K (K.symm p.2)).det ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at h2
      exact lt_irrefl _ h2
    let A := (fderiv ℝ K (K.symm p.2)).toContinuousLinearEquivOfDetNeZero hdet
    have hA : HasFDerivAt K (A : (Fin j → ℝ) →L[ℝ] Fin j → ℝ) (K.symm p.2) :=
      (h1.differentiableAt (by simp)).hasFDerivAt
    refine ⟨K.contDiffAt_symm hp' hA h1, ?_⟩
    rw [signedLift_symm_fst, hsign, (K.hasFDerivAt_symm hp' hA).fderiv]
    have h3 : (A : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).det *
        (A.symm : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).det = 1 := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp,
        show ((A : (Fin j → ℝ) →L[ℝ] Fin j → ℝ) : (Fin j → ℝ) →ₗ[ℝ] _) ∘ₗ
          ((A.symm : (Fin j → ℝ) →L[ℝ] Fin j → ℝ) : (Fin j → ℝ) →ₗ[ℝ] _) = LinearMap.id from
          LinearMap.ext fun v => A.apply_symm_apply v, LinearMap.det_id]
    have h4 : 0 < sign τ * (A : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).det := h2
    nlinarith [sign_mul_self τ, mul_self_nonneg (A.symm : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).det]

/-- The lift of a homeomorphism that preserves orientation is a change of coordinates. -/
theorem signedLift_mem_degreeGroupoid (hK : ∀ v ∈ K.source, IsOrientationPreservingAt K v)
    (hK' : ∀ v ∈ K.target, IsOrientationPreservingAt K.symm v) :
    signedLift 1 K ∈ degreeGroupoid (univ : Set (Fin j → ℝ)) := by
  have hsign : ∀ q : SignedModel (univ : Set (Fin j → ℝ)), (1 : ℤˣ) * (q.1 * (1 * q.1)) = 1 :=
    fun q => by rw [one_mul, one_mul, Int.units_mul_self]
  have key : ∀ {g : (Fin j → ℝ) → Fin j → ℝ} {v}, IsOrientationPreservingAt g v →
      HasLocalDegree 1 g v := fun h =>
    ⟨ContinuousLinearEquiv.refl ℝ _, by simp [sign_one, ContinuousLinearMap.det], h⟩
  refine ⟨fun p hp => ⟨by simp [KeepsInterior], fun _ => ⟨K,
    isExtendedBy_of_lift (fun _ => signedLift_fst) fun _ => signedLift_snd, ?_⟩⟩,
    fun p hp => ⟨by simp [KeepsInterior], fun _ => ⟨K.symm,
    isExtendedBy_of_lift (fun _ => signedLift_symm_fst) fun _ => signedLift_symm_snd, ?_⟩⟩⟩
  · rw [signedLift_fst, hsign]
    exact key (hK _ (mem_signedLift_source.1 hp))
  · rw [signedLift_symm_fst, hsign]
    exact key (hK' _ (mem_signedLift_target.1 hp))

end SignedModel

namespace OrientedStratified.Stratification

variable {X : Type u} [TopologicalSpace X] {n j : ℕ} {S : Stratification fullSpace n X}
  {σ σ' : ℤˣ} {q q' : X → Fin j → ℝ} {x : X}

/-- Coordinates of a stratum followed by a local diffeomorphism of the right sign. -/
theorem HasCoordinates.change {k : (Fin j → ℝ) → Fin j → ℝ} (h : S.HasCoordinates j σ q x)
    (hk : ∀ᶠ v in 𝓝 (q x), ContDiffAt ℝ ∞ k v ∧ 0 < sign (σ * σ') * (fderiv ℝ k v).det)
    (hq' : ∀ᶠ y in 𝓝 x, y ∈ S.stratum j → k (q y) = q' y) : S.HasCoordinates j σ' q' x := by
  obtain ⟨hx, c, hc, hxc, hq⟩ := h
  obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1 hk
  have hdet : (fderiv ℝ k (q x)).det ≠ 0 := fun h0 => by
    have := (hN _ hxN).2
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  have hf : HasFDerivAt k (((fderiv ℝ k (q x)).toContinuousLinearEquivOfDetNeZero hdet :
      (Fin j → ℝ) ≃L[ℝ] Fin j → ℝ) : (Fin j → ℝ) →L[ℝ] Fin j → ℝ) (q x) :=
    ((hN _ hxN).1.differentiableAt (by simp)).hasFDerivAt
  let K := ((hN _ hxN).1.toOpenPartialHomeomorph k hf (by simp)).restr N
  have hKs : q x ∈ K.source := by
    rw [OpenPartialHomeomorph.restr_source' _ _ hNo]
    exact ⟨(hN _ hxN).1.mem_toOpenPartialHomeomorph_source hf (by simp), hxN⟩
  have hmem : signedLift (σ * σ') K ∈ smoothGroupoid (fullSpace j) :=
    signedLift_mem_smoothGroupoid fun v hv => by
      rw [OpenPartialHomeomorph.restr_source' _ _ hNo] at hv
      exact hN v hv.2
  refine ⟨hx, c ≫ₕ signedLift (σ * σ') K, (S.strataAtlas j).trans_mem hc hmem, ⟨hxc, ?_⟩, ?_⟩
  · have h1 : ((c ⟨x, hx⟩).2 : Fin j → ℝ) ∈ K.source := by rwa [hq.self_of_nhds.2]
    exact mem_signedLift_source.2 h1
  · have h2 : ∀ᶠ y : S.stratum j in 𝓝 ⟨x, hx⟩, k (q y) = q' y :=
      (continuous_subtype_val.continuousAt.eventually hq').mono fun y hy => hy y.2
    filter_upwards [hq, h2] with y hy hy'
    refine ⟨?_, ?_⟩
    · show σ * σ' * (c y).1 = σ'
      rw [hy.1, mul_comm σ, mul_assoc, Int.units_mul_self, mul_one]
    · show k ((c y).2 : Fin j → ℝ) = q' y
      rw [hy.2, hy']

theorem HasCoordinates.toHalf {j : ℕ} {q : X → Fin (j + 1) → ℝ}
    (h : S.HasCoordinates (j + 1) σ q x) :
    S.toHalf.HasCoordinates (j + 1) σ (fun y => mapLast j Real.exp (q y)) x := by
  obtain ⟨hx, c, hc, hxc, hq⟩ := h
  refine ⟨hx, c ≫ₕ interiorChange (j + 1), MaximalAtlas.trans_mem_push _ _
    (interiorChange_source _) (Stratification.toHalf_mem_smoothGroupoid _) hc,
    ⟨hxc, trivial⟩, ?_⟩
  filter_upwards [hq] with y hy
  exact ⟨hy.1, congrArg (mapLast j Real.exp) hy.2⟩

end OrientedStratified.Stratification
