import Canon.Other.Proofs.Lemmas.Manifold.BallsDiscTheorem
import Canon.Other.Proofs.Lemmas.Manifold.ComponentInduction
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.ConeGerms
import Canon.Other.Proofs.Lemmas.Manifold.SumOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.FinitePoints
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification

/-!
# Discs in closed oriented surfaces in standard position

Two connected closed oriented surfaces with one Euler characteristic are diffeomorphic in such a
way that finitely many disjoint positive discs of the first go to given ones of the second with
their parameters kept on any bounded part. With a positive disc in a given direction at a point
this also carries points with non-zero tangent vectors to given ones.

## Main results

* `Canon.preservesOrientationAt_comp_reflectPlane`: a disc or its mirror image is positive;
* `Canon.preservesOrientationAt_univBall`: a plane shrunk onto a disc is positive;
* `Canon.exists_positive_disc`: a small positive disc with a given velocity at its centre;
* `Canon.exists_diffeomorph_eqOn_discs`: the diffeomorphism;
* `Canon.exists_diffeomorph_eqOn_discs_parts`: the same for surfaces made of two connected parts.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon

open Cone (reflectPlane det_reflectPlane preservesOrientationAt_plane_iff)

/-- Of a disc in an oriented surface and its mirror image one is positive. -/
theorem preservesOrientationAt_comp_reflectPlane {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    {o : ManifoldOrientation (𝓡 2) X} {c : EuclideanSpace ℝ (Fin 2) → X}
    (hc : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ c 0)
    (h : ¬PreservesOrientationAt (standardOrientation 2) o c 0) :
    PreservesOrientationAt (standardOrientation 2) o (c ∘ reflectPlane) 0 := by
  have hneg : PreservesOrientationAt (standardOrientation 2) (-standardOrientation 2)
      reflectPlane (0 : EuclideanSpace ℝ (Fin 2)) := by
    refine (preservesOrientationAt_or_neg (bijective_differential (n := ∞)
      (reflectPlane.toDiffeomorph.isLocalDiffeomorph 0) (by simp))).resolve_left fun h' => ?_
    have := preservesOrientationAt_plane_iff.1 h'
    rw [show fderiv ℝ (⇑reflectPlane.toDiffeomorph) 0 = _ from reflectPlane.fderiv,
      det_reflectPlane] at this
    linarith
  have h' : PreservesOrientationAt (-standardOrientation 2) o c (reflectPlane 0) := by
    rw [map_zero, preservesOrientationAt_neg_left_iff]
    exact (preservesOrientationAt_or_neg (bijective_differential hc (by simp))).resolve_left h
  exact h'.comp hneg (by rw [map_zero]; exact hc.mdifferentiableAt (by simp))
    ((reflectPlane.toDiffeomorph.isLocalDiffeomorph 0).mdifferentiableAt (by simp))

/-- Shrinking the plane onto a disc preserves the orientation at the origin. -/
theorem preservesOrientationAt_univBall {r : ℝ} (hr : 0 < r) :
    PreservesOrientationAt (standardOrientation 2) (standardOrientation 2)
      (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) r) 0 := by
  have happ : ∀ v : EuclideanSpace ℝ (Fin 2),
      OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) r v =
        (r * (√(1 + ‖v‖ ^ 2))⁻¹) • v := fun v => by
    rw [OpenPartialHomeomorph.univBall, dif_pos hr]
    show r • OpenPartialHomeomorph.univUnitBall v +ᵥ (0 : EuclideanSpace ℝ (Fin 2)) = _
    simp [OpenPartialHomeomorph.univUnitBall_apply, smul_smul]
  have hc : DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (Fin 2) => r * (√(1 + ‖x‖ ^ 2))⁻¹) 0 :=
    ((((contDiff_norm_sq ℝ (n := ∞)).differentiable (by simp) 0).const_add 1).sqrt (by simp)
      |>.inv (by simp)).const_mul r
  have hd : HasFDerivAt (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) r)
      (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 :=
    ((hc.hasFDerivAt.smul (hasFDerivAt_id _)).congr_fderiv (by simp)).congr_of_eventuallyEq
      (.of_forall happ)
  refine preservesOrientationAt_plane_iff.2 ?_
  rw [hd.fderiv]
  show 0 < LinearMap.det (r • (LinearMap.id :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
  simp only [LinearMap.det_smul, finrank_euclideanSpace_fin, LinearMap.det_id, mul_one]
  positivity

/-- About a point in an open set of an oriented surface there is a positive disc in the set whose
first axis leaves the centre with a given non-zero velocity. -/
theorem exists_positive_disc {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    (o : ManifoldOrientation (𝓡 2) X) {U : Set X} (hU : IsOpen U) {p : X} (hp : p ∈ U)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    ∃ j : EuclideanSpace ℝ (Fin 2) → X, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ j ∧ Injective j ∧
      range j ⊆ U ∧ j 0 = p ∧ PreservesOrientationAt (standardOrientation 2) o j 0 ∧
        differential (𝓡 2) (𝓡 2) j 0 (EuclideanSpace.single 0 1) = w := by
  obtain ⟨c, hc, hemb, hcU, hc0⟩ := exists_modelSpace_embedding_subset
    (E := EuclideanSpace ℝ (Fin 2)) hU hp
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    differential (𝓡 2) (𝓡 2) c 0 with hD
  have hb : Bijective D := bijective_differential (hc 0) (by simp)
  obtain ⟨u, rfl⟩ := hb.2 w
  have hu : u ≠ 0 := fun h => hw (by rw [h, map_zero])
  -- a linear automorphism taking the first axis to `u`
  obtain ⟨A, hA⟩ : ∃ A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      A (EuclideanSpace.single 0 1) = u := by
    let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      Matrix.toEuclideanLin !![u 0, -u 1; u 1, u 0]
    have hL : Injective L := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h0 : u 0 * v 0 - u 1 * v 1 = 0 := by
        simpa [L, Matrix.toLpLin_apply, Matrix.mulVec, Fin.sum_univ_two, dotProduct,
          sub_eq_add_neg] using congr($hv 0)
      have h1 : u 1 * v 0 + u 0 * v 1 = 0 := by
        simpa [L, Matrix.toLpLin_apply, Matrix.mulVec, Fin.sum_univ_two, dotProduct]
          using congr($hv 1)
      have hpos : u 0 * u 0 + u 1 * u 1 ≠ 0 := fun h => hu <| by
        obtain ⟨e0, e1⟩ := mul_self_add_mul_self_eq_zero.1 h
        ext i
        fin_cases i <;> simpa
      have e0 : (u 0 * u 0 + u 1 * u 1) * v 0 = 0 := by linear_combination u 0 * h0 + u 1 * h1
      have e1 : (u 0 * u 0 + u 1 * u 1) * v 1 = 0 := by linear_combination u 0 * h1 - u 1 * h0
      ext i
      fin_cases i
      · simpa using (mul_eq_zero.1 e0).resolve_left hpos
      · simpa using (mul_eq_zero.1 e1).resolve_left hpos
    refine ⟨(LinearEquiv.ofInjectiveEndo L hL).toContinuousLinearEquiv, ?_⟩
    show L _ = u
    ext i
    fin_cases i <;>
      simp [L, Matrix.toLpLin_apply]
  -- either this or its reflection is positive
  obtain ⟨B, hB, hBo⟩ : ∃ B : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      B (EuclideanSpace.single 0 1) = u ∧
        PreservesOrientationAt (standardOrientation 2) o (c ∘ B) 0 := by
    by_cases h : PreservesOrientationAt (standardOrientation 2) o (c ∘ A) 0
    · exact ⟨A, hA, h⟩
    refine ⟨reflectPlane.trans A, ?_, preservesOrientationAt_comp_reflectPlane
      ((A.toDiffeomorph.isLocalDiffeomorph 0).comp (g := c) (hg := hc _)) h⟩
    show A (reflectPlane _) = u
    rw [show reflectPlane (EuclideanSpace.single 0 (1 : ℝ)) = EuclideanSpace.single 0 1 by
      ext i; fin_cases i <;> simp [reflectPlane], hA]
  refine ⟨c ∘ B, fun q => (B.toDiffeomorph.isLocalDiffeomorph q).comp (g := c) (hg := hc _),
    hemb.injective.comp B.injective, (range_comp_subset_range _ _).trans hcU, ?_, hBo, ?_⟩
  · rw [comp_apply, map_zero, hc0]
  · rw [differential_comp (g := c) (f := ⇑B) ((hc _).mdifferentiableAt (by simp))
      ((B.toDiffeomorph.isLocalDiffeomorph 0).mdifferentiableAt (by simp) :
        MDifferentiableAt (𝓡 2) (𝓡 2) B 0),
      ContinuousLinearMap.comp_apply, map_zero,
      show differential (𝓡 2) (𝓡 2) B 0 = B.toContinuousLinearMap from
        mfderiv_eq_fderiv.trans B.fderiv]
    exact congrArg D hB

/-- Connected closed oriented surfaces with one Euler characteristic are diffeomorphic, with
their orientations, so that disjoint positive discs of one go to those of the other with the
parameters kept on a given bounded part. -/
theorem exists_diffeomorph_eqOn_discs {X X' : ClosedOrientedManifold 2}
    [ConnectedSpace X.carrier] [ConnectedSpace X'.carrier] {χ : ℤ}
    (hχ : HasEulerChar X.carrier χ) (hχ' : HasEulerChar X'.carrier χ) {ι : Type*} [Finite ι]
    {d : ι → EuclideanSpace ℝ (Fin 2) → X.carrier} {d' : ι → EuclideanSpace ℝ (Fin 2) → X'.carrier}
    (hd : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (d i)) (hdi : ∀ i, Injective (d i))
    (hdd : Pairwise (Disjoint on fun i => range (d i)))
    (hdo : ∀ i, PreservesOrientationAt (standardOrientation 2) X.orientation (d i) 0)
    (hd' : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (d' i)) (hdi' : ∀ i, Injective (d' i))
    (hdd' : Pairwise (Disjoint on fun i => range (d' i)))
    (hdo' : ∀ i, PreservesOrientationAt (standardOrientation 2) X'.orientation (d' i) 0)
    (R : ℝ) :
    ∃ Φ : X.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ X'.carrier,
      IsOrientationPreserving X.orientation X'.orientation Φ ∧
        ∀ i, ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, Φ (d i v) = d' i v := by
  obtain ⟨Θ, hΘ⟩ := StandardSurface.exists_diffeomorph_of_hasEulerChar hχ hχ'
  let e : ι → EuclideanSpace ℝ (Fin 2) → X'.carrier := fun i => Θ ∘ d i
  have he : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (e i) := fun i q =>
    (hd i q).comp (g := Θ) (hg := Θ.isLocalDiffeomorph _)
  have hei : ∀ i, Injective (e i) := fun i => Θ.injective.comp (hdi i)
  have hed : Pairwise (Disjoint on fun i => range (e i)) := fun i j hij => by
    simpa [onFun, e, range_comp] using (disjoint_image_iff Θ.injective).2 (hdd hij)
  have h0 : ∀ {Y : Type} {f : ι → EuclideanSpace ℝ (Fin 2) → Y},
      Pairwise (Disjoint on fun i => range (f i)) → Injective fun i => f i 0 :=
    fun {Y f} hf i j hij => by_contra fun hne =>
      disjoint_left.1 (hf hne) (mem_range_self 0) ⟨0, hij.symm⟩
  obtain ⟨h, hh, hgerm⟩ := exists_isCompactlyIsotopicToId_germs (n := 2) (F := X'.carrier) le_rfl
    (o := X'.orientation) (p := euclideanOrientation 2) (j := e) (j' := d')
    (fun i => he i 0) (fun i => hd' i 0)
    (fun i => PreservesOrientationAt.comp (hΘ _) (hdo i)
      (Θ.contMDiff.mdifferentiableAt (by simp)) ((hd i 0).mdifferentiableAt (by simp)))
    hdo' (h0 hed) (h0 hdd')
  obtain ⟨ε, hε, hεg⟩ : ∃ ε, 0 < ε ∧ ∀ i, ∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
      h (e i u) = d' i u := by
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 hgerm)
    exact ⟨ε, hε, fun i u hu => hb u hu i⟩
  have hδ : 0 < ε / (|R| + 1) := div_pos hε (by positivity)
  obtain ⟨H, hH, hHe⟩ := exists_isIsotopicToIdIn_shrink he hei hed hδ R
  obtain ⟨H', hH', hHe'⟩ := exists_isIsotopicToIdIn_shrink hd' hdi' hdd' hδ R
  obtain ⟨G, hG, hGl, -⟩ := hH'.exists_inverse
  have hall := hG.comp (hh.isIsotopicToIdIn_univ.comp hH)
  obtain ⟨Ψ, hΨ⟩ := hall.exists_diffeomorph
  refine ⟨Θ.trans Ψ, ?_, fun i v hv => ?_⟩
  · have hΨo : IsOrientationPreserving X'.orientation X'.orientation Ψ :=
      hΨ ▸ hall.isCompactlyIsotopicToId.isOrientationPreserving
    exact hΨo.comp hΘ (Ψ.contMDiff.mdifferentiable (by simp))
      (Θ.contMDiff.mdifferentiable (by simp))
  · have hsmall : (ε / (|R| + 1)) • v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ε := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hδ.le, div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)]
      have := mem_closedBall_zero_iff.1 hv
      exact mul_lt_mul_of_pos_left (by linarith [le_abs_self R]) hε
    show Ψ (e i v) = d' i v
    rw [hΨ, comp_apply, comp_apply, hHe i v hv, hεg i _ hsmall, ← hHe' i v hv, hGl]

/-- A family of positive discs inside an open closed part, read in the part. -/
theorem exists_discs_part {X : ClosedOrientedManifold 2} {U : TopologicalSpace.Opens X.carrier}
    (hU : IsClosed (U : Set X.carrier)) {ι : Type*}
    {d : ι → EuclideanSpace ℝ (Fin 2) → X.carrier}
    (hd : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (d i)) (hdi : ∀ i, Injective (d i))
    (hdd : Pairwise (Disjoint on fun i => range (d i)))
    (hdo : ∀ i, PreservesOrientationAt (standardOrientation 2) X.orientation (d i) 0)
    (h0 : ∀ i, d i 0 ∈ U) :
    ∃ f : ι → EuclideanSpace ℝ (Fin 2) → (X.part U hU).carrier,
      (∀ i v, ((f i v : U) : X.carrier) = d i v) ∧
      (∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (f i)) ∧ (∀ i, Injective (f i)) ∧
      Pairwise (Disjoint on fun i => range (f i)) ∧
      ∀ i, PreservesOrientationAt (standardOrientation 2) (X.part U hU).orientation (f i) 0 := by
  have hmem : ∀ i v, d i v ∈ U := fun i v =>
    ((isPreconnected_range (hd i).contMDiff.continuous).subset_isClopen ⟨hU, U.isOpen⟩
      ⟨_, mem_range_self 0, h0 i⟩) (mem_range_self v)
  let f : ι → EuclideanSpace ℝ (Fin 2) → (X.part U hU).carrier := fun i v => ⟨d i v, hmem i v⟩
  have hf : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (f i) := fun i v =>
    (U.isLocalDiffeomorph_val (f i v)).of_comp
      ((hd i).contMDiff.continuous.subtype_mk _).continuousAt (hd i v)
  refine ⟨f, fun _ _ => rfl, hf, fun i v w h => hdi i (congrArg Subtype.val h),
    fun i j hij => ?_, fun i => ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
    exact disjoint_left.1 (hdd hij) ⟨v, rfl⟩ ⟨w, congrArg Subtype.val hw⟩
  · exact PreservesOrientationAt.of_comp_left (g := Subtype.val)
      (X.orientation.isOrientationPreserving_restrict U (f i 0)) (hdo i)
      ((U.isLocalDiffeomorph_val (n := ∞) (f i 0)).mdifferentiableAt (by simp))
      ((hf i 0).mdifferentiableAt (by simp))

/-- Two closed oriented surfaces, each made of two connected parts, with the Euler characteristics
of corresponding parts equal, are diffeomorphic with their orientations, part to part, so that
disjoint positive discs in corresponding parts go to each other with the parameters kept on a
given bounded part. -/
theorem exists_diffeomorph_eqOn_discs_parts {X X' : ClosedOrientedManifold 2}
    {U V : TopologicalSpace.Opens X.carrier} {U' V' : TopologicalSpace.Opens X'.carrier}
    (hUV : IsCompl (U : Set X.carrier) V) (hUV' : IsCompl (U' : Set X'.carrier) V')
    (hU : IsConnected (U : Set X.carrier)) (hV : IsConnected (V : Set X.carrier))
    (hU' : IsConnected (U' : Set X'.carrier)) (hV' : IsConnected (V' : Set X'.carrier))
    {χ χ₂ : ℤ} (hχ : HasEulerChar U χ) (hχ' : HasEulerChar U' χ)
    (hχ₂ : HasEulerChar V χ₂) (hχ₂' : HasEulerChar V' χ₂) {ι : Type*} [Finite ι]
    {d : ι → EuclideanSpace ℝ (Fin 2) → X.carrier} {d' : ι → EuclideanSpace ℝ (Fin 2) → X'.carrier}
    (hd : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (d i)) (hdi : ∀ i, Injective (d i))
    (hdd : Pairwise (Disjoint on fun i => range (d i)))
    (hdo : ∀ i, PreservesOrientationAt (standardOrientation 2) X.orientation (d i) 0)
    (hd' : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (d' i)) (hdi' : ∀ i, Injective (d' i))
    (hdd' : Pairwise (Disjoint on fun i => range (d' i)))
    (hdo' : ∀ i, PreservesOrientationAt (standardOrientation 2) X'.orientation (d' i) 0)
    (hside : ∀ i, d i 0 ∈ U ↔ d' i 0 ∈ U') (R : ℝ) :
    ∃ Φ : X.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ X'.carrier,
      IsOrientationPreserving X.orientation X'.orientation Φ ∧ (∀ x, Φ x ∈ U' ↔ x ∈ U) ∧
        ∀ i, ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, Φ (d i v) = d' i v := by
  have hUc : IsClosed (U : Set X.carrier) := hUV.symm.compl_eq ▸ V.isOpen.isClosed_compl
  have hVc : IsClosed (V : Set X.carrier) := hUV.compl_eq ▸ U.isOpen.isClosed_compl
  have hUc' : IsClosed (U' : Set X'.carrier) := hUV'.symm.compl_eq ▸ V'.isOpen.isClosed_compl
  have hVc' : IsClosed (V' : Set X'.carrier) := hUV'.compl_eq ▸ U'.isOpen.isClosed_compl
  have : ConnectedSpace (X.part U hUc).carrier := Subtype.connectedSpace hU
  have : ConnectedSpace (X.part V hVc).carrier := Subtype.connectedSpace hV
  have : ConnectedSpace (X'.part U' hUc').carrier := Subtype.connectedSpace hU'
  have : ConnectedSpace (X'.part V' hVc').carrier := Subtype.connectedSpace hV'
  have hnot : ∀ i, ¬d i 0 ∈ U → d i 0 ∈ V := fun i h =>
    show d i 0 ∈ (V : Set X.carrier) from hUV.compl_eq ▸ h
  have hnot' : ∀ i, ¬d i 0 ∈ U → d' i 0 ∈ V' := fun i h =>
    show d' i 0 ∈ (V' : Set X'.carrier) from hUV'.compl_eq ▸ fun h' => h ((hside i).2 h')
  -- the discs of the first parts and of the second parts
  let κ := {i : ι // d i 0 ∈ U}
  let κ' := {i : ι // ¬d i 0 ∈ U}
  obtain ⟨f, hf, hfl, hfi, hfd, hfo⟩ := exists_discs_part hUc (d := fun i : κ => d i)
    (fun i => hd _) (fun i => hdi _) (hdd.comp_of_injective Subtype.val_injective)
    (fun i => hdo _) fun i => i.2
  obtain ⟨f', hf', hfl', hfi', hfd', hfo'⟩ := exists_discs_part hUc' (d := fun i : κ => d' i)
    (fun i => hd' _) (fun i => hdi' _) (hdd'.comp_of_injective Subtype.val_injective)
    (fun i => hdo' _) fun i => (hside i).1 i.2
  obtain ⟨p, hp, hpl, hpi, hpd, hpo⟩ := exists_discs_part hVc (d := fun i : κ' => d i)
    (fun i => hd _) (fun i => hdi _) (hdd.comp_of_injective Subtype.val_injective)
    (fun i => hdo _) fun i => hnot i i.2
  obtain ⟨p', hp', hpl', hpi', hpd', hpo'⟩ := exists_discs_part hVc' (d := fun i : κ' => d' i)
    (fun i => hd' _) (fun i => hdi' _) (hdd'.comp_of_injective Subtype.val_injective)
    (fun i => hdo' _) fun i => hnot' i i.2
  obtain ⟨F, hF, hFe⟩ := exists_diffeomorph_eqOn_discs (X := X.part U hUc)
    (X' := X'.part U' hUc') hχ hχ' hfl hfi hfd hfo hfl' hfi' hfd' hfo' R
  obtain ⟨G, hG, hGe⟩ := exists_diffeomorph_eqOn_discs (X := X.part V hVc)
    (X' := X'.part V' hVc') hχ₂ hχ₂' hpl hpi hpd hpo hpl' hpi' hpd' hpo' R
  obtain ⟨e, he, heo⟩ := X.exists_diffeomorph_parts hUc hVc hUV
  obtain ⟨e', he', heo'⟩ := X'.exists_diffeomorph_parts hUc' hVc' hUV'
  have hsum : IsOrientationPreserving ((X.part U hUc).disjointUnion (X.part V hVc)).orientation
      ((X'.part U' hUc').disjointUnion (X'.part V' hVc')).orientation (F.sumCongr G) :=
    hF.sumMap hG (F.mdifferentiable (by simp)) (G.mdifferentiable (by simp))
  let Φ := (e.symm.trans (F.sumCongr G)).trans e'
  have hinl : ∀ y : U, Φ y = (F y : U') := fun y => by
    show e' (F.sumCongr G (e.symm (y : X.carrier))) = _
    rw [show e.symm (y : X.carrier) = Sum.inl y from
      e.injective ((e.apply_symm_apply _).trans (congrFun he (Sum.inl y)).symm), he']
    rfl
  have hinr : ∀ y : V, Φ y = (G y : V') := fun y => by
    show e' (F.sumCongr G (e.symm (y : X.carrier))) = _
    rw [show e.symm (y : X.carrier) = Sum.inr y from
      e.injective ((e.apply_symm_apply _).trans (congrFun he (Sum.inr y)).symm), he']
    rfl
  refine ⟨Φ, ?_, fun x => ?_, fun i v hv => ?_⟩
  · have hes : IsOrientationPreserving X.orientation
        ((X.part U hUc).disjointUnion (X.part V hVc)).orientation e.symm := fun x => by
      have h := PreservesOrientationAt.of_comp_right (g := e.symm) (heo (e.symm x))
        (o'' := ((X.part U hUc).disjointUnion (X.part V hVc)).orientation)
        (by rw [show (e.symm : _ → _) ∘ e = id from funext e.symm_apply_apply]
            exact preservesOrientationAt_id _)
        (e.symm.contMDiff.mdifferentiableAt (by simp)) (e.contMDiff.mdifferentiableAt (by simp))
      rwa [e.apply_symm_apply] at h
    exact heo'.comp (hsum.comp hes ((F.sumCongr G).mdifferentiable (by simp))
      (e.symm.mdifferentiable (by simp))) (e'.mdifferentiable (by simp))
      ((e.symm.trans (F.sumCongr G)).mdifferentiable (by simp))
  · by_cases hx : x ∈ U
    · exact iff_of_true (hinl ⟨x, hx⟩ ▸ Subtype.coe_prop _) hx
    · refine iff_of_false ?_ hx
      rw [hinr ⟨x, show x ∈ (V : Set X.carrier) from hUV.compl_eq ▸ hx⟩]
      exact fun h => disjoint_left.1 hUV'.disjoint h (Subtype.coe_prop _)
  · by_cases hi : d i 0 ∈ U
    · have h1 := hinl (f ⟨i, hi⟩ v)
      rw [hFe ⟨i, hi⟩ v hv, hf, hf'] at h1
      exact h1
    · have h1 := hinr (p ⟨i, hi⟩ v)
      rw [hGe ⟨i, hi⟩ v hv, hp, hp'] at h1
      exact h1

end Canon

end
