/-
Clusters of positions in coordinates of a tree of clusters.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Blowup
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient

/-!
# Scales and normalised clusters in tree coordinates

In coordinates adapted to a tree of clusters the positions of the points of a cluster are a
common point plus a scale times relative positions, two of which differ.  The scale of the
cluster is then the scale of the coordinates times a positive function, so its logarithm is the
logarithm of the scale plus a smooth function, the normalised cluster is smooth where the scale
vanishes, and smooth forms on the compactified configurations pull back to smooth forms.

## Main results

* `QuantisationTheory.BVBFV.log_clusterScale_affine`: the logarithm of the scale of a cluster.
* `QuantisationTheory.BVBFV.exists_blowupLift`: the lift to the compactified configurations.
* `QuantisationTheory.BVBFV.exists_blowup_pullback_extension`: pulled-back forms extend smoothly.
* `QuantisationTheory.BVBFV.exists_relativePosition`: relative positions in a Euclidean space.
-/

open Set Filter Finset
open scoped ContDiff Topology
open FieldTheoryResults.BVBFV

noncomputable section

namespace QuantisationTheory.BVBFV

variable {D m : ℕ} {S : Finset (Fin m)}

/-- Moving the points of `S` by an affine map scales their centred positions. -/
theorem centredPositions_affine {x u : Fin m → EuclideanSpace ℝ (Fin D)}
    {c : EuclideanSpace ℝ (Fin D)} {M : ℝ} (h : ∀ i ∈ S, x i = c + M • u i) :
    centredPositions x S = M • centredPositions u S := by
  funext i
  by_cases hi : i ∈ S
  · have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hi)
    have hsum : ∑ j ∈ S, x j = (S.card : ℝ) • c + M • ∑ j ∈ S, u j := by
      rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const,
        ← Nat.cast_smul_eq_nsmul ℝ, Finset.smul_sum]
    simp only [centredPositions, if_pos hi, Pi.smul_apply, hsum, h i hi, smul_add, smul_sub,
      smul_smul, inv_mul_cancel₀ hcard, one_smul, mul_comm M]
    abel
  · simp [centredPositions, hi]

/-- Moving the points of `S` by an affine map scales the scale of the cluster. -/
theorem clusterScale_affine {x u : Fin m → EuclideanSpace ℝ (Fin D)}
    {c : EuclideanSpace ℝ (Fin D)} {M : ℝ} (h : ∀ i ∈ S, x i = c + M • u i) :
    clusterScale x S = |M| * clusterScale u S := by
  simp only [clusterScale, centredPositions_affine h, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]

/-- A cluster with two different positions has a positive scale. -/
theorem clusterScale_pos_of_ne {u : Fin m → EuclideanSpace ℝ (Fin D)} {i j : Fin m} (hi : i ∈ S)
    (hj : j ∈ S) (h : u i ≠ u j) : 0 < clusterScale u S :=
  pos_of_mul_pos_right ((norm_pos_iff.2 (sub_ne_zero.2 h)).trans_le
    (norm_sub_le_two_mul_clusterScale u hi hj)) zero_le_two

/-- The normalised cluster does not change under a motion with positive factor. -/
theorem normalisedCluster_affine {x u : Fin m → EuclideanSpace ℝ (Fin D)}
    {c : EuclideanSpace ℝ (Fin D)} {M : ℝ} (hM : 0 < M) (h : ∀ i ∈ S, x i = c + M • u i)
    (i : Fin m) : (blowupMap x).2 S i = (blowupMap u).2 S i := by
  simp only [blowupMap, clusterScale_affine h, centredPositions_affine h, abs_of_pos hM,
    Pi.smul_apply, smul_smul]
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hM.ne', mul_one]

/-- **The logarithm of the scale of a cluster**: the logarithm of the factor plus that of the
scale of the relative positions. -/
theorem log_clusterScale_affine {x u : Fin m → EuclideanSpace ℝ (Fin D)}
    {c : EuclideanSpace ℝ (Fin D)} {M : ℝ} (hM : 0 < M) (h : ∀ i ∈ S, x i = c + M • u i)
    {i j : Fin m} (hi : i ∈ S) (hj : j ∈ S) (hu : u i ≠ u j) :
    Real.log (clusterScale x S) = Real.log M + Real.log (clusterScale u S) := by
  rw [clusterScale_affine h, abs_of_pos hM, Real.log_mul hM.ne' (clusterScale_pos_of_ne hi hj hu).ne']

/-- The normalised cluster is smooth where its scale does not vanish, and constant for at most
one point. -/
theorem contDiffAt_blowupMap_snd {x : Fin m → EuclideanSpace ℝ (Fin D)}
    (hx : 2 ≤ S.card → 0 < clusterScale x S) :
    ContDiffAt ℝ ∞ (fun y => (blowupMap y).2 S) x := by
  refine contDiffAt_pi.2 fun i => ?_
  simp only [blowupMap_snd_apply]
  have hd : ContDiffAt ℝ ∞ (clusterDirection S) x := by
    rcases le_or_gt 2 S.card with h | h
    · have hne : clusterCLM S x ≠ 0 := fun h0 =>
        (hx h).ne' (by rw [clusterScale_eq_norm, h0, norm_zero])
      exact (((contDiffAt_norm ℝ hne).comp x (clusterCLM S).contDiff.contDiffAt).inv
        (norm_ne_zero_iff.2 hne)).smul (clusterCLM S).contDiff.contDiffAt
    · rw [show clusterDirection (D := D) S = fun _ => 0 from funext fun y => by
        simp [clusterDirection, clusterCLM_eq_zero_of_card_le_one (by omega : S.card ≤ 1)]]
      exact contDiffAt_const
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => EuclideanSpace ℝ (Fin D)) i).contDiff.contDiffAt.comp
    x hd

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U s : Set X}
  {x : X → Fin m → EuclideanSpace ℝ (Fin D)}

/-- **The lift to the compactified configurations.** If in every cluster of two or more points
the positions are a common point plus a non-negative factor times relative positions, two of
which differ, then the blow-up map extends smoothly to the parameters at which factors vanish. -/
theorem exists_blowupLift (hU : IsOpen U) (hsU : s ⊆ U)
    (c : Finset (Fin m) → X → EuclideanSpace ℝ (Fin D)) (M : Finset (Fin m) → X → ℝ)
    (u : Finset (Fin m) → X → Fin m → EuclideanSpace ℝ (Fin D))
    (hx : ContDiffOn ℝ ∞ x U) (hu : ∀ S, ContDiffOn ℝ ∞ (u S) U)
    (heq : ∀ S : Finset (Fin m), 2 ≤ S.card → ∀ y ∈ s, ∀ i ∈ S, x y i = c S y + M S y • u S y i)
    (hne : ∀ S : Finset (Fin m), 2 ≤ S.card → ∀ y ∈ s, ∃ i ∈ S, ∃ j ∈ S, u S y i ≠ u S y j) :
    ∃ (B : X → BlowupSpace D m) (V : Set X), IsOpen V ∧ s ⊆ V ∧ ContDiffOn ℝ ∞ B V ∧
      ∀ y ∈ s, (∀ S : Finset (Fin m), 2 ≤ S.card → 0 < M S y) → B y = blowupMap (x y) := by
  classical
  let B : X → BlowupSpace D m := fun y => (x y, fun S => (blowupMap (u S y)).2 S)
  let V : Set X := U ∩ ⋂ S : Finset (Fin m),
    {y | y ∈ U → 2 ≤ S.card → 0 < clusterScale (u S y) S}
  have hVdef : ∀ y, y ∈ V ↔ y ∈ U ∧ ∀ S : Finset (Fin m), 2 ≤ S.card →
      0 < clusterScale (u S y) S := fun y => by
    simp only [V, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1, fun S => h.2 S h.1⟩, fun h => ⟨h.1, fun S _ => h.2 S⟩⟩
  have hVo : IsOpen V := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    obtain ⟨hyU, hpos⟩ := (hVdef y).1 hy
    have he : ∀ S : Finset (Fin m), ∀ᶠ y' in 𝓝 y, 2 ≤ S.card → 0 < clusterScale (u S y') S := by
      intro S
      rcases le_or_gt 2 S.card with h | h
      · have hc : ContinuousAt (fun y' => clusterScale (u S y') S) y := by
          simp only [clusterScale_eq_norm]
          exact ((clusterCLM S).continuous.continuousAt.comp
            ((hu S).continuousOn.continuousAt (hU.mem_nhds hyU))).norm
        filter_upwards [hc.eventually (lt_mem_nhds (hpos S h))] with y' hy' _ using hy'
      · exact Eventually.of_forall fun _ h' => absurd h' (by omega)
    filter_upwards [hU.mem_nhds hyU, eventually_all.2 he] with y' h1 h2
    exact (hVdef y').2 ⟨h1, h2⟩
  refine ⟨B, V, hVo, fun y hy => (hVdef y).2 ⟨hsU hy, fun S hS => ?_⟩, fun y hy => ?_,
    fun y hy hMy => ?_⟩
  · obtain ⟨i, hi, j, hj, hij⟩ := hne S hS y hy
    exact clusterScale_pos_of_ne hi hj hij
  · obtain ⟨hyU, hpos⟩ := (hVdef y).1 hy
    refine ((hx.contDiffAt (hU.mem_nhds hyU)).prodMk (contDiffAt_pi.2 fun S => ?_)).contDiffWithinAt
    exact (contDiffAt_blowupMap_snd (hpos S)).comp y ((hu S).contDiffAt (hU.mem_nhds hyU))
  · refine Prod.ext rfl (funext fun S => funext fun i => ?_)
    rcases le_or_gt 2 S.card with h | h
    · exact (normalisedCluster_affine (hMy S h) (heq S h y hy) i).symm
    · simp [B, blowupMap_snd_apply, clusterDirection,
        clusterCLM_eq_zero_of_card_le_one (by omega : S.card ≤ 1)]

/-- A smooth form on the compactified configurations, pulled back through the blow-up map, extends
smoothly to the parameters at which factors vanish. -/
theorem exists_blowup_pullback_extension {q : ℕ} (hU : IsOpen U) (hsU : s ⊆ U)
    (c : Finset (Fin m) → X → EuclideanSpace ℝ (Fin D)) (M : Finset (Fin m) → X → ℝ)
    (u : Finset (Fin m) → X → Fin m → EuclideanSpace ℝ (Fin D))
    (hx : ContDiffOn ℝ ∞ x U) (hu : ∀ S, ContDiffOn ℝ ∞ (u S) U)
    (hM : ∀ S, ContDiffOn ℝ ∞ (M S) U)
    (heq : ∀ S : Finset (Fin m), 2 ≤ S.card → ∀ y ∈ s, ∀ i ∈ S, x y i = c S y + M S y • u S y i)
    (hne : ∀ S : Finset (Fin m), 2 ≤ S.card → ∀ y ∈ s, ∃ i ∈ S, ∃ j ∈ S, u S y i ≠ u S y j)
    {Θ : BlowupSpace D m → BlowupSpace D m [⋀^Fin q]→L[ℝ] ℝ} (hΘ : ContDiff ℝ ∞ Θ) :
    ∃ φ : X → X [⋀^Fin q]→L[ℝ] ℝ, ContDiffOn ℝ ∞ φ s ∧
      ∀ y ∈ interior s, (∀ S : Finset (Fin m), 2 ≤ S.card → 0 < M S y) →
        φ y = (Θ (blowupMap (x y))).compContinuousLinearMap
          ((fderiv ℝ blowupMap (x y)).comp (fderiv ℝ x y)) := by
  obtain ⟨B, V, hV, hsV, hB, hBeq⟩ := exists_blowupLift hU hsU c M u hx hu heq hne
  refine ⟨fun y => (Θ (B y)).compContinuousLinearMap (fderiv ℝ B y), ?_, fun y hy hMy => ?_⟩
  · exact Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      (((hΘ.comp_contDiffOn hB).prodMk
        (hB.fderiv_of_isOpen hV (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞))).mono hsV)
  · have hys := interior_subset hy
    have hyU := hsU hys
    have hev : B =ᶠ[𝓝 y] fun y' => blowupMap (x y') := by
      have hMev : ∀ S : Finset (Fin m), ∀ᶠ y' in 𝓝 y, 2 ≤ S.card → 0 < M S y' := by
        intro S
        rcases le_or_gt 2 S.card with h | h
        · filter_upwards [((hM S).continuousOn.continuousAt (hU.mem_nhds hyU)).eventually
            (lt_mem_nhds (hMy S h))] with y' hy' _ using hy'
        · exact Eventually.of_forall fun _ h' => absurd h' (by omega)
      filter_upwards [mem_interior_iff_mem_nhds.1 hy, eventually_all.2 hMev] with y' h1 h2
      exact hBeq y' h1 h2
    have hinj : Function.Injective (x y) := fun i j hij => by
      by_contra hne'
      have h2 : 2 ≤ ({i, j} : Finset (Fin m)).card := (Finset.card_pair hne').ge
      obtain ⟨a, ha, b, hb, hab⟩ := hne _ h2 y hys
      refine hab (smul_right_injective _ (hMy _ h2).ne' (add_left_cancel (a := c {i, j} y) ?_))
      simp only [← heq _ h2 y hys a ha, ← heq _ h2 y hys b hb]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hij]
    dsimp only
    rw [hev.fderiv_eq, hBeq y hys hMy,
      ← fderiv_comp y ((contDiffAt_blowupMap hinj).differentiableAt (by simp))
        ((hx.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp))]
    rfl

/-- **Relative positions.** Near a point `a` a smooth `g` sends `z + t • v` to `g z` plus `t`
times a smooth function of `(z, t, v)`, which is the derivative at `z` applied to `v` for `t`
zero; so for an immersion relative positions in a cluster stay distinct at scale zero. -/
theorem exists_relativePosition {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : P → F} {a : P} (hg : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ g z) :
    ∃ (H : P × ℝ × P → F) (W : Set P), ContDiff ℝ ∞ H ∧ IsOpen W ∧ a ∈ W ∧
      (∀ z t v, z ∈ W → z + t • v ∈ W → g (z + t • v) = g z + t • H (z, t, v)) ∧
      ∀ z v, z ∈ W → H (z, 0, v) = fderiv ℝ g z v := by
  obtain ⟨H, W, hH, hW, haW, h1, h2⟩ := Hadamard.exists_twoPointQuotient
    (g := fun p : P × P => g p.2) (a := a)
    ((continuous_snd.tendsto (a, a)).eventually hg |>.mono fun p hp => hp.comp p contDiffAt_snd)
  obtain ⟨A, B, hA, hB, haA, haB, hAB⟩ := isOpen_prod_iff.1 hW a a haW
  refine ⟨H, A ∩ B, hH, hA.inter hB, ⟨haA, haB⟩, fun z t v hz hzv => ?_,
    fun z v hz => h2 z v (hAB (Set.mk_mem_prod hz.1 hz.2))⟩
  rw [h1 z t v (hAB (Set.mk_mem_prod hz.1 hz.2)) (hAB (Set.mk_mem_prod hz.1 hzv.2)),
    add_sub_cancel]

end QuantisationTheory.BVBFV

end
