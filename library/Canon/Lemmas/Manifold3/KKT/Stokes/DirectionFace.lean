/-
The full face of a family with one framing.
-/
import Canon.Lemmas.Manifold3.KKT.Stokes.FaceForms
import Canon.Lemmas.Manifold3.KKT.Stokes.FullFaceConstant

/-!
# The full face of a family with one framing

On the one block of all vertices the boundary data that are the solid angle of the direction see
the framed differential of the place coordinates at the place of the block, applied to the
difference of the offsets.  So the edges see a direction linear in the offsets and the face is
zero.

## Main results

* `Manifold3.KKT.BlockMap.graphFace_directionForm_eq_zero`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold Jacobi Jacobi.PointClusters
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {e : E3 → M}

/-- The framed differential of the coordinates about the place `x`. -/
def framedPlaceDeriv (e : E3 → M)
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (x : M) (c : E3) :
    E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap ((τ (placeMap e x c)).symm.toLinearMap ∘ₗ
    (mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e x) c : E3 →L[ℝ] E3).toLinearMap)

variable [IsManifold (𝓡 3) ∞ M] [T1Space M] {o : Manifold.Orientation (𝓡 3) M} {r ε : ℝ}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- Away from the point at infinity the framed differential is differentiable. -/
theorem differentiableAt_framedPlaceDeriv (hτ : IsStandardAtInfinity o e r τ) {x : M} {c : E3}
    (hs : ∀ᶠ u in 𝓝 c, ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞ (placeMap e x) u)
    (hne : placeMap e x c ≠ e 0) :
    DifferentiableAt ℝ (framedPlaceDeriv e τ x) c := by
  set x₀ := placeMap e x c with hx₀
  set φ : E3 → E3 := extChartAt (𝓡 3) x₀ ∘ placeMap e x with hφ
  have hsrc : ∀ᶠ u in 𝓝 c, placeMap e x u ∈ (extChartAt (𝓡 3) x₀).source :=
    hs.self_of_nhds.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀))
  have hφd : ContDiffAt ℝ ∞ φ c := contMDiffAt_iff_contDiffAt.1
    ((contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hsrc.self_of_nhds)).comp c
      hs.self_of_nhds)
  have hD : DifferentiableAt ℝ (fderiv ℝ φ) c :=
    (hφd.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)
  have heq : framedPlaceDeriv e τ x =ᶠ[𝓝 c] fun u => ∑ i : Fin 3,
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).smulRight
        (framedDirection x₀ τ (φ u, fderiv ℝ φ u (EuclideanSpace.single i 1))) := by
    filter_upwards [hs.and hsrc] with u hu
    have hmd : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) (placeMap e x) u :=
      hu.1.mdifferentiableAt (by simp)
    have hfd : fderiv ℝ φ u = placeDeriv e x x₀ u := by
      have h := Manifold.hasFDerivAt_extChartAt_comp (𝓡 3) hmd hu.2
      exact HasFDerivAt.fderiv (𝕜 := ℝ) (E := E3) (F := E3) h
    have hval : ∀ y, framedPlaceDeriv e τ x u y =
        framedDirection x₀ τ (φ u, fderiv ℝ φ u y) := fun y => by
      refine Eq.trans ?_ (framedDirection_of_eq (τ := τ) (w := fderiv ℝ φ u y)
        ((extChartAt (𝓡 3) x₀).left_inv hu.2)).symm
      rw [hfd, tangentCoordChange_placeDeriv hu.2]
      rfl
    refine ContinuousLinearMap.ext fun y => ?_
    have hy : y = ∑ i : Fin 3, y i • EuclideanSpace.single i (1 : ℝ) := by
      simpa using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y).symm
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, EuclideanSpace.proj, ← hval]
    conv_lhs => rw [hy]
    simp [map_sum, map_smul]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  refine DifferentiableAt.fun_sum fun i _ => ?_
  have hF : ∀ w : E3, DifferentiableAt ℝ (framedDirection x₀ τ) (φ c, w) := fun w =>
    (contDiffAt_framedDirection (w := (φ c, w)) isOpen_compl_singleton hτ.2.2.2.1 x₀
      ((extChartAt (𝓡 3) x₀).map_source hsrc.self_of_nhds)
      (((extChartAt (𝓡 3) x₀).left_inv hsrc.self_of_nhds).trans_ne hne)).differentiableAt (by simp)
  exact ((ContinuousLinearMap.smulRightL ℝ E3 E3
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)).differentiableAt.comp c
      (DifferentiableAt.comp (g := framedDirection x₀ τ)
        (f := fun u => (φ u, fderiv ℝ φ u (EuclideanSpace.single i 1))) c (hF _)
        ((hφd.differentiableAt (by simp)).prodMk (hD.clm_apply (differentiableAt_const _)))))

namespace BlockMap

variable {m : ℕ} {z : Fin m → M} {f : BlockMap (place e z)}
  {Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}

omit [IsManifold (𝓡 3) ∞ M] [T1Space M] in
/-- The form of the solid angle inside a block kills the vectors that do not move the direction. -/
theorem blockTwoForm_directionForm_eq_zero {a b : Fin m} {t : ℝ} {q : Fin m → E3}
    {w x : ℝ × (Fin m → E3)}
    (hw : fderiv ℝ (fun p => (f.blockPoint e z τ a b p).2.2) (t, q) w = 0) :
    f.blockTwoForm e z τ directionForm a b (t, q) ![w, x] = 0 := by
  set g := f.blockPoint e z τ a b with hg
  let L : ℝ × (Fin m → E3) →L[ℝ] ℝ × (E3 × E3) :=
    mfderiv 𝓘(ℝ, ℝ × (Fin m → E3)) familyModel g (t, q)
  show (show (ℝ × (E3 × E3)) [⋀^Fin 2]→L[ℝ] ℝ from directionForm (g (t, q))) (⇑L ∘ ![w, x]) = 0
  rw [show ⇑L ∘ ![w, x] = ![L w, L x] from funext fun i => by fin_cases i <;> rfl]
  refine (directionForm_apply (g (t, q)) (L w) (L x)).trans ?_
  suffices h : (L w).2.2 = 0 by
    rw [h]
    exact ContinuousAlternatingMap.map_coord_zero _ (i := (0 : Fin 2)) rfl
  by_cases hgd : MDifferentiableAt 𝓘(ℝ, ℝ × (Fin m → E3)) familyModel g (t, q)
  · have hchain := mfderiv_comp (t, q)
      (contMDiff_direction.mdifferentiableAt (by simp) : MDifferentiableAt familyModel (𝓡 3)
        (fun q : ℝ × (M × E3) => q.2.2) (g (t, q))) hgd
    rw [show ((fun q : ℝ × (M × E3) => q.2.2) ∘ g) = fun p => (g p).2.2 from rfl,
      mfderiv_eq_fderiv, mfderiv_direction] at hchain
    exact (DFunLike.congr_fun hchain w).symm.trans hw
  · rw [show L = 0 from mfderiv_zero_of_not_mdifferentiableAt hgd]
    simp

variable [DecidableEq M]

/-- **With one framing the full face is zero.** -/
theorem graphFace_directionForm_eq_zero (hΩ : IsFamily o e r τ directionForm Ω)
    (hε : IsRadius e r z ε) {I : Set ℝ}
    (hγ : f.HasFaceShape (f.faceForms e z τ directionForm Ω) I (pieceBox e z ε)) {t : ℝ}
    (ht : t ∈ I) {W : (Fin m → E3) → ℝ} (hW : tsupport W ⊆ pieceBox e z ε)
    {D : Diagram (Fin m) Empty} (hD : D.IsLoopFree) (hf : f.IsFullFace) :
    f.graphFace W (f.faceForms e z τ directionForm Ω) t D = 0 := by
  obtain ⟨he, -, hr, -⟩ := hΩ.frame
  obtain ⟨v, hv⟩ := hf
  refine f.graphFace_eq_zero_of_linearDirection hW hD hγ ht hv fun q hq => ?_
  have hU : ∀ x ∈ pieceBox e z ε, ∀ u, x u ∈ Metric.closedBall (placeCentre e (z u)) ε :=
    fun x hx => mem_closedBall_of_mem_pieceBox hx
  have hz : ∀ u, z u = z v := fun u =>
    f.place_eq_of_first_eq (fun a b => Iff.rfl) (a := some u) (b := some v) ((hv u).trans (hv v).symm)
  set c := position (some v) q
  have hmem : c ∈ Metric.closedBall (placeCentre e (z v)) ε := by
    have := f.position_first_mem_ball hε hU hq (some v)
    rwa [hv v] at this
  have hne : placeMap e (z v) c ≠ e 0 := by
    have h := f.scaledPoint_zero_ne_infinity hε hU hq he hr (fun a b => Iff.rfl) (v := v)
      (by rw [hv v]; simp)
    rwa [f.scaledPoint_zero, hv v] at h
  set G := framedPlaceDeriv e τ (z v)
  have hG : DifferentiableAt ℝ G c := differentiableAt_framedPlaceDeriv hΩ.frame
    (eventually_contMDiffAt_placeMap he hr hε (a := some v) hmem) hne
  refine ⟨(G c).toLinearMap, (fderiv ℝ G c).toLinearMap₁₂, fun a b hab w hw => ?_⟩
  have hbranch : f.faceTwoForm e z τ directionForm Ω a b (t, q) =
      f.blockTwoForm e z τ directionForm a b (t, q) := by
    rw [BlockMap.faceTwoForm, if_neg (by rw [hv a, hv b]; simp), if_pos ((hv a).trans (hv b).symm)]
  let δ := f.offsetVector (some b, some a)
  have hdir : (fun p => (f.blockPoint e z τ a b p).2.2) =
      fun p : ℝ × (Fin m → E3) => G (position (some v) p.2) (δ p.2) := funext fun p => by
    show (τ (placeMap e (z a) (position (f.first (some a)) p.2))).symm _ = _
    rw [hv a, hz a]
    rfl
  have hGp : HasFDerivAt (fun p : ℝ × (Fin m → E3) => G (position (some v) p.2))
      ((fderiv ℝ G c).comp ((position (some v)).comp (ContinuousLinearMap.snd ℝ ℝ (Fin m → E3))))
      (t, q) :=
    HasFDerivAt.comp (g := G) (t, q) (hG.hasFDerivAt : HasFDerivAt G (fderiv ℝ G c)
        (((position (some v)).comp (ContinuousLinearMap.snd ℝ ℝ (Fin m → E3))) (t, q)))
      ((position (some v)).comp (ContinuousLinearMap.snd ℝ ℝ (Fin m → E3))).hasFDerivAt
  have hF : HasFDerivAt (fun p : ℝ × (Fin m → E3) => G (position (some v) p.2) (δ p.2)) _ (t, q) :=
    hGp.clm_apply (δ.comp (ContinuousLinearMap.snd ℝ ℝ (Fin m → E3))).hasFDerivAt
  refine ContinuousLinearMap.ext fun x => ?_
  rw [show f.faceForms e z τ directionForm Ω a b (t, q) w x =
      f.faceTwoForm e z τ directionForm Ω a b (t, q) ![w, x] from twoFormBilin_apply _ w x, hbranch]
  refine blockTwoForm_directionForm_eq_zero ?_
  rw [hdir, hF.fderiv]
  have hneg : ∀ p, f.offsetVector (some a, some b) p = -δ p := fun p => by
    simp [δ, offsetVector]
  simp only [hneg, map_neg, ← neg_add, neg_eq_zero] at hw
  rw [← hw]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  exact add_comm _ _

end BlockMap

end Manifold3.KKT

end
