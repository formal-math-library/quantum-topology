/-
Coordinates of a stretched neck in the arclength.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.Collar
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.End
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch.SobolevBound

/-!
# Coordinates of a stretched neck

Let `Φ` be coordinates of a collar in which the coordinate across is the last one.  With the
arclength of a profile in place of that coordinate it carries the coordinate fields to the turned
fields of the stretched frame, so the decay along long necks applies to stretched necks.

## Main definitions

* `SeibergWitten.Cylinder.neckTime`: the inverse of the arclength.
* `SeibergWitten.Cylinder.stretchedCoordinates`: coordinates with the arclength in place of the
  coordinate across.

## Main results

* `SeibergWitten.Cylinder.le_arcLength_of_quarter_le`: the neck is long on both sides.
* `SeibergWitten.Cylinder.IsTorusCollar.stretchedCoordinates`: they are a collar of the torus.
* `SeibergWitten.Cylinder.IsCollar.mfderiv_stretchedCoordinates`: their fields.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace SeibergWitten.Cylinder

/-- **A standard neck is long on both sides** of its middle. -/
theorem le_arcLength_of_quarter_le {L w : ℝ} (hL : 0 ≤ L) (hw : 1 / 4 ≤ w) :
    L / 2 ≤ arcLength (neckProfile L) w ∧ arcLength (neckProfile L) (-w) ≤ -(L / 2) := by
  have hρ := isNeckProfile_neckProfile hL
  have key : ∀ t, |t| ≤ 1 / 4 → arcLength (neckProfile L) t = t * (1 + 2 * L) := fun t ht => by
    rw [arcLength, intervalIntegral.integral_congr (g := fun _ => 1 + 2 * L) fun s hs => ?_]
    · simp
      ring
    · have h := abs_sub_left_of_mem_uIcc hs
      simp only [sub_zero] at h
      exact neckProfile_of_le_quarter (h.trans ht)
  have h1 := (strictMono_arcLength hρ).monotone hw
  have h2 := (strictMono_arcLength hρ).monotone (neg_le_neg hw)
  rw [key (1 / 4) (by norm_num)] at h1
  rw [key (-(1 / 4)) (by norm_num)] at h2
  constructor <;> linarith

/-- The coordinate at a value of the arclength. -/
def neckTime (ρ : ℝ → ℝ) : ℝ → ℝ := Function.invFun (arcLength ρ)

/-- The arclength at the coordinate. -/
theorem arcLength_neckTime {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) (s : ℝ) :
    arcLength ρ (neckTime ρ s) = s :=
  Function.invFun_eq (surjective_arcLength hρ s)

/-- The coordinate of the arclength. -/
theorem neckTime_arcLength {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) (t : ℝ) :
    neckTime ρ (arcLength ρ t) = t :=
  Function.leftInverse_invFun (strictMono_arcLength hρ).injective t

/-- The coordinate grows with the arclength. -/
theorem strictMono_neckTime {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) : StrictMono (neckTime ρ) :=
  fun s t hst => (strictMono_arcLength hρ).lt_iff_lt.1 (by simpa [arcLength_neckTime hρ] using hst)

/-- The coordinate is smooth in the arclength, with the reciprocal of the profile as derivative. -/
theorem contDiff_neckTime {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) :
    ContDiff ℝ ∞ (neckTime ρ) ∧ ∀ s, HasDerivAt (neckTime ρ) (ρ (neckTime ρ s))⁻¹ s := by
  set a : ℝ ≃ₜ ℝ := ((strictMono_arcLength hρ).orderIsoOfSurjective _
    (surjective_arcLength hρ)).toHomeomorph
  have ha : neckTime ρ = a.symm := funext fun s => a.injective <| by
    rw [a.apply_symm_apply]
    exact arcLength_neckTime hρ s
  have hρ0 : ∀ t, ρ t ≠ 0 := fun t => by linarith [hρ.one_le t]
  rw [ha]
  exact ⟨a.contDiff_symm_deriv (f' := ρ) hρ0 (fun t => hasDerivAt_arcLength hρ t)
    (contDiff_arcLength hρ), fun s => (hasDerivAt_arcLength hρ (a.symm s)).of_local_left_inverse
      a.symm.continuous.continuousAt (hρ0 _) (Eventually.of_forall a.apply_symm_apply)⟩

/-- Coordinates of a collar with the arclength in place of the coordinate across. -/
def stretchedCoordinates {M : Type*} (Φ : (Fin 3 → ℝ) → M) (ρ : ℝ → ℝ) (y : Fin 3 → ℝ) : M :=
  Φ (Function.update y 2 (neckTime ρ (y 2)))

/-- The change of the coordinate across. -/
theorem hasFDerivAt_neckTime_update {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) (y : Fin 3 → ℝ) :
    HasFDerivAt (fun z : Fin 3 → ℝ => Function.update z 2 (neckTime ρ (z 2)))
      (ContinuousLinearMap.pi fun i => (if i = 2 then (ρ (neckTime ρ (y 2)))⁻¹ else 1) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) y := by
  refine hasFDerivAt_pi.2 fun i => ?_
  by_cases hi : i = 2
  · subst hi
    simpa [Function.comp_def] using
      ((contDiff_neckTime hρ).2 (y 2)).comp_hasFDerivAt y (hasFDerivAt_apply 2 y)
  · simpa [hi] using hasFDerivAt_apply i y

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Collar

variable {Φ : (Fin 3 → ℝ) → M} {ρ : ℝ → ℝ} {w ℓ : ℝ}

/-- Where the arclength is short the coordinate is within the collar. -/
theorem update_neckTime_mem_slab (hρ : IsNeckProfile ρ) (hℓ : ℓ ≤ arcLength ρ w)
    (hℓ' : ℓ ≤ -arcLength ρ (-w)) {y : Fin 3 → ℝ} (hy : y ∈ slab ℓ) :
    Function.update y 2 (neckTime ρ (y 2)) ∈ slab w := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (mem_slab.1 hy)
  rw [mem_slab, Function.update_self, abs_lt]
  constructor <;> refine (strictMono_arcLength hρ).lt_iff_lt.1 ?_ <;>
    rw [arcLength_neckTime hρ] <;> linarith

omit [IsManifold I ∞ M] in
/-- The chain rule for the stretched coordinates. -/
theorem mfderiv_stretchedCoordinates_apply {L : AddSubgroup (Fin 3 → ℝ)}
    (hΦ : IsTorusCollar I Φ L w) (hρ : IsNeckProfile ρ) (hℓ : ℓ ≤ arcLength ρ w)
    (hℓ' : ℓ ≤ -arcLength ρ (-w)) {y : Fin 3 → ℝ} (hy : y ∈ slab ℓ) (v : Fin 3 → ℝ) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (stretchedCoordinates Φ ρ) y v =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ (Function.update y 2 (neckTime ρ (y 2)))
        fun i => (if i = 2 then (ρ (neckTime ρ (y 2)))⁻¹ else 1) * v i := by
  have hσ := hasFDerivAt_neckTime_update hρ y
  rw [show stretchedCoordinates Φ ρ = Φ ∘ fun z => Function.update z 2 (neckTime ρ (z 2)) from rfl,
    mfderiv_comp y ((hΦ.contMDiffAt (update_neckTime_mem_slab hρ hℓ hℓ' hy)).mdifferentiableAt
      (by simp)) hσ.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hσ.fderiv]
  rfl

omit [IsManifold I ∞ M] in
/-- **They are a collar of the torus** as long as the arclength of the collar. -/
theorem IsTorusCollar.stretchedCoordinates {L : AddSubgroup (Fin 3 → ℝ)}
    (hΦ : IsTorusCollar I Φ L w) (hρ : IsNeckProfile ρ) (hℓ : ℓ ≤ arcLength ρ w)
    (hℓ' : ℓ ≤ -arcLength ρ (-w)) :
    IsTorusCollar I (Cylinder.stretchedCoordinates Φ ρ) L ℓ where
  contMDiffOn := hΦ.contMDiffOn.comp (f := fun z : Fin 3 → ℝ =>
      Function.update z 2 (neckTime ρ (z 2)))
    (contDiff_pi.2 fun i => by
      by_cases hi : i = 2
      · subst hi
        simpa [Function.comp_def] using (contDiff_neckTime hρ).1.comp (contDiff_apply ℝ ℝ 2)
      · simpa [hi] using contDiff_apply ℝ ℝ i).contMDiff.contMDiffOn
    fun y hy => update_neckTime_mem_slab hρ hℓ hℓ' hy
  bijective_mfderiv y hy := by
    have hc : ∀ i : Fin 3, (if i = 2 then (ρ (neckTime ρ (y 2)))⁻¹ else (1 : ℝ)) ≠ 0 := fun i => by
      split_ifs
      exacts [inv_ne_zero (by linarith [hρ.one_le (neckTime ρ (y 2))]), one_ne_zero]
    rw [show (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (Cylinder.stretchedCoordinates Φ ρ) y :
      (Fin 3 → ℝ) → _) = _ from funext (mfderiv_stretchedCoordinates_apply hΦ hρ hℓ hℓ' hy)]
    exact (hΦ.bijective_mfderiv _ (update_neckTime_mem_slab hρ hℓ hℓ' hy)).comp
      ⟨fun a b h => funext fun i => mul_left_cancel₀ (hc i) (congrFun h i),
        fun b => ⟨fun i => (if i = 2 then (ρ (neckTime ρ (y 2)))⁻¹ else 1)⁻¹ * b i,
          funext fun i => mul_inv_cancel_left₀ (hc i) _⟩⟩
  horizontal := hΦ.horizontal
  eq_iff y hy z hz := by
    rw [Cylinder.stretchedCoordinates, Cylinder.stretchedCoordinates,
      hΦ.eq_iff _ (update_neckTime_mem_slab hρ hℓ hℓ' hy) _
        (update_neckTime_mem_slab hρ hℓ hℓ' hz)]
    have key : y 2 = z 2 → Function.update z 2 (neckTime ρ (z 2)) -
        Function.update y 2 (neckTime ρ (y 2)) = z - y := fun h => funext fun i => by
      by_cases hi : i = 2
      · subst hi
        simp [h]
      · simp [hi]
    constructor
    · intro h
      have h2 := hΦ.horizontal _ h
      rw [Pi.sub_apply, Function.update_self, Function.update_self, sub_eq_zero] at h2
      rwa [key ((strictMono_neckTime hρ).injective h2).symm] at h
    · intro h
      have h2 := hΦ.horizontal _ h
      rw [Pi.sub_apply, sub_eq_zero] at h2
      rwa [key h2.symm]
  exists_basis := hΦ.exists_basis

end Collar

variable [FiniteDimensional ℝ E] {e : Fin 3 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x} {U : Set M} {τ : M → ℝ}

omit [FiniteDimensional ℝ E] in
/-- **Their fields**: if the coordinate fields of the collar are the turned fields and the
coordinate across is the last one, the stretched coordinates carry the coordinate fields to the
turned fields of the stretched frame. -/
theorem IsCollar.mfderiv_stretchedCoordinates (hU : IsCollar he u U τ) {Φ : (Fin 3 → ℝ) → M}
    {w : ℝ} {L : AddSubgroup (Fin 3 → ℝ)} (hΦ : IsTorusCollar I Φ L w)
    (hΦU : MapsTo Φ (slab w) U) (hτ : ∀ y ∈ slab w, τ (Φ y) = y 2)
    (hΦd : ∀ y ∈ slab w, ∀ k,
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) = flatField he u k (Φ y))
    {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) {ℓ : ℝ} (hℓ : ℓ ≤ arcLength ρ w)
    (hℓ' : ℓ ≤ -arcLength ρ (-w)) {y : Fin 3 → ℝ} (hy : y ∈ slab ℓ) (k : Fin 3) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (stretchedCoordinates Φ ρ) y (Pi.single k 1) =
      flatField (hU.isLocalFrameOn_stretchFrame hρ) u k (stretchedCoordinates Φ ρ y) := by
  set z := Function.update y 2 (neckTime ρ (y 2)) with hz
  have hzs := update_neckTime_mem_slab hρ hℓ hℓ' hy
  have hn : neckScale U τ ρ (Φ z) = ρ (neckTime ρ (y 2)) := by
    rw [neckScale_of_mem (hΦU hzs), hτ _ hzs]
    simp
  have hv : (fun i => (if i = 2 then (ρ (neckTime ρ (y 2)))⁻¹ else 1) *
      (Pi.single k 1 : Fin 3 → ℝ) i) = stretchFactor U τ ρ k (Φ z) • Pi.single k 1 :=
    funext fun i => by
    by_cases hik : i = k
    · subst hik
      simp [stretchFactor, hn]
    · simp [hik]
  rw [mfderiv_stretchedCoordinates_apply hΦ hρ hℓ hℓ' hy, hv]
  refine (map_smul _ _ _).trans ((congrArg (fun b : E => stretchFactor U τ ρ k (Φ z) • b)
    (hΦd _ hzs k)).trans ?_)
  exact (hU.flatField_stretchFrame hρ k _).symm

end SeibergWitten.Cylinder
