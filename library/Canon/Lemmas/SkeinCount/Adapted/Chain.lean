/-
The orientation of the chain of a brane in adapted coordinates.
-/
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen
import Canon.Lemmas.SkeinCount.Adapted.Chart
import Canon.Lemmas.Manifold.BoundaryOfBoundary

/-!
# The orientation of the chain in adapted coordinates

Over an adapted chart the chain consists of two halves, `y₃ > 0` and `y₃ < 0`, each mapped
bijectively and openly on a half-space, so connected, and each reaching the Lagrangian from the
side of the inward vectors.  The boundary orientation, outward vector first, shows that both halves
induce the orientation of `ℝ³` exactly when the Lagrangian has it.

## Main statements

* `SkeinsOnBranes.BraneFamily.isInteriorPoint`: the Lagrangian has no boundary.
* `SkeinsOnBranes.BraneFamily.IsPointChart.isPreconnected_half`: the halves are connected.
* `SkeinsOnBranes.BraneFamily.IsPointChart.isAdaptedChart`: the orientation of the Lagrangian
  determines that of the chain.
* `SkeinsOnBranes.BraneFamily.IsAdaptedChart.preservesAt_map`: the orientation of the Lagrangian.
* `SkeinsOnBranes.BraneFamily.IsAdaptedChart.sign_det_chainCoord`: the orientation of the chain on a
  positive frame.
-/

open Set Module Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M} {s : ℝ} {U : Set X}
  {Φ : X → Fin 3 → ℂ}

/-- The Lagrangian has no boundary, as it bounds the chain. -/
theorem BraneFamily.isInteriorPoint (B : BraneFamily σ IM M) (m : M ⊕ M) : IM.IsInteriorPoint m :=
  HalfSpace.isInteriorPoint_of_range_eq_boundary B.isBoundary.2.1
    (B.contMDiff_boundaryParam.contMDiffAt.mdifferentiableAt (by simp)) (B.isBoundary.2.2.2.1 m)
    B.isBoundary.2.2.1

namespace BraneFamily.IsPointChart

variable (h : B.IsPointChart s U Φ)
include h

/-- The coordinates of the chain have bijective differential. -/
theorem bijective_mfderiv_chainCoord {w : B.Chain} (hw : B.chainMap s w ∈ U) :
    Function.Bijective (mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 4 → ℝ) (chainCoord ∘ Φ ∘ B.chainMap s) w) := by
  let D : EuclideanSpace ℝ (Fin 4) →L[ℝ] (Fin 4 → ℝ) :=
    mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 4 → ℝ) (chainCoord ∘ Φ ∘ B.chainMap s) w
  have hinj : Function.Injective D.toLinearMap := h.injective_mfderiv_chainCoord hw
  have hrank : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (Fin 4 → ℝ) := by
    rw [finrank_euclideanSpace_fin, finrank_fin_fun]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hinj⟩

/-- The height of the chain is zero at its boundary. -/
theorem chainMap_mem_interior {w : B.Chain} (hw : B.chainMap s w ∈ U)
    (hne : (Φ (B.chainMap s w) 2).im ≠ 0) : (𝓡∂ 4).IsInteriorPoint w := by
  refine ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint w).resolve_right fun hb => hne ?_
  obtain ⟨mm, rfl⟩ : w ∈ range B.boundaryParam := B.isBoundary.2.2.1 ▸ hb
  exact (h.2.2.2.2.1 _ hw).1
    ⟨Sum.elim id id mm, (B.chainMap_boundaryParam s mm).symm⟩ 2

/-- The part of the chain in the chart on one side of the Lagrangian is connected. -/
theorem isPreconnected_half (η : ℝ) :
    IsPreconnected {w | B.chainMap s w ∈ U ∧ 0 < η * (Φ (B.chainMap s w) 2).im} := by
  classical
  rcases isEmpty_or_nonempty B.Chain with hE | hE
  · exact Set.Subsingleton.isPreconnected fun x => (hE.false x).elim
  let G : B.Chain → Fin 4 → ℝ := chainCoord ∘ Φ ∘ B.chainMap s
  let S : Set B.Chain := {w | B.chainMap s w ∈ U ∧ 0 < η * G w 0}
  let T : Set (Fin 4 → ℝ) := {v | 0 < η * v 0}
  change IsPreconnected S
  have hP : IsOpen (B.chainMap s ⁻¹' U) :=
    h.1.preimage (B.contMDiff_chainMap_time s).continuous
  have hGc : ContinuousOn G (B.chainMap s ⁻¹' U) := fun w hw =>
    (h.contMDiffAt_chainCoord hw).continuousAt.continuousWithinAt
  have hS : IsOpen S := hGc.isOpen_inter_preimage hP
    (isOpen_lt continuous_const (continuous_const.mul (continuous_apply 0)))
  have hne : ∀ w ∈ S, (Φ (B.chainMap s w) 2).im ≠ 0 := fun w hw h0 => by
    have hh : (0 : ℝ) < η * (Φ (B.chainMap s w) 2).im := hw.2
    simp [h0] at hh
  have hcoord : ∀ w ∈ S, chainSection (G w) = Φ (B.chainMap s w) := fun w hw =>
    chainSection_chainCoord (h.2.2.2.2.2.2.1 w hw.1).1 (h.2.2.2.2.2.2.1 w hw.1).2.1
  have hbij : BijOn G S T := by
    refine ⟨fun w hw => hw.2, fun w hw w' hw' heq => ?_, fun v hv => ?_⟩
    · have hx : B.chainMap s w = B.chainMap s w' := by
        refine h.2.1.injOn hw.1 hw'.1 ?_
        rw [← hcoord w hw, ← hcoord w' hw', heq]
      obtain ⟨w₀, -, huniq⟩ := h.existsUnique_chainMap hw.1 (h.2.2.2.2.2.2.1 w hw.1).1
        (h.2.2.2.2.2.2.1 w hw.1).2.1 (hne w hw)
      exact (huniq w rfl).trans (huniq w' hx.symm).symm
    · obtain ⟨x, hx, hxv⟩ := h.2.1.surjOn (mem_univ (chainSection v))
      have h2 : (Φ x 2).im = v 0 := by
        simp [hxv, chainSection]
      obtain ⟨w, hw, -⟩ := h.existsUnique_chainMap hx (by simp [hxv, chainSection_im_zero])
        (by simp [hxv, chainSection_im_one]) (by
          rw [h2]
          rintro h0
          have hv' : 0 < η * v 0 := hv
          simp [h0] at hv')
      have hG : G w = v := by simp [G, hw, hxv, chainCoord_chainSection]
      exact ⟨w, ⟨hw ▸ hx, by rw [hG]; exact hv⟩, hG⟩
  have hinv : ContinuousOn (Function.invFunOn G S) T := fun v hv => by
    refine ContinuousAt.continuousWithinAt fun N hN => ?_
    obtain ⟨w, hw, rfl⟩ := hbij.surjOn hv
    rw [hbij.invOn_invFunOn.1 hw] at hN
    have hint : (𝓡∂ 4).IsInteriorPoint w := h.chainMap_mem_interior hw.1 (hne w hw)
    have hmap := Manifold.map_nhds_eq_of_surjective_mfderiv
      ((h.contMDiffAt_chainCoord hw.1).of_le (by simp))
      (h.bijective_mfderiv_chainCoord hw.1).2 hint
    have himg : G '' (N ∩ S) ∈ 𝓝 (G w) :=
      hmap ▸ Filter.image_mem_map (inter_mem hN (hS.mem_nhds hw))
    refine Filter.mem_map.2 (mem_of_superset himg ?_)
    rintro _ ⟨w', ⟨hw'N, hw'S⟩, rfl⟩
    change Function.invFunOn G S (G w') ∈ N
    rw [hbij.invOn_invFunOn.1 hw'S]
    exact hw'N
  have hT : IsPreconnected T :=
    ((convex_Ioi (0 : ℝ)).linear_preimage (η • (LinearMap.proj 0 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ)))
      |>.isPreconnected
  have himage : Function.invFunOn G S '' T = S := by
    refine Subset.antisymm ?_ fun w hw => ⟨G w, hbij.mapsTo hw, hbij.invOn_invFunOn.1 hw⟩
    rintro _ ⟨v, hv, rfl⟩
    exact Function.invFunOn_mem (hbij.surjOn hv)
  exact himage ▸ hT.image _ hinv

/-- In the chart the Lagrangian has height zero to first order. -/
theorem chainCoord_mfderiv_map {m : M} (hm : B.map s m ∈ U) (v : F) :
    chainCoord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.map s m)
      (mfderiv IM 𝓘(ℝ, E) (B.map s) m v)) =
      Fin.cons (0 : ℝ)
        (mfderiv IM 𝓘(ℝ, Fin 3 → ℝ) (fun m' i => (Φ (B.map s m') i).re) m v) := by
  let re3 : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i)
  let cons0 : (Fin 3 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    ContinuousLinearMap.pi (Fin.cons 0 fun i => ContinuousLinearMap.proj i)
  have hmd := (B.contMDiff_map_time s).contMDiffAt (x := m) |>.mdifferentiableAt (by simp)
  have hΦm := (h.mdifferentiableAt hm).comp m hmd
  have hev : chainCoord ∘ Φ ∘ B.map s =ᶠ[𝓝 m] cons0 ∘ re3 ∘ Φ ∘ B.map s := by
    filter_upwards [(B.contMDiff_map_time s).continuous.continuousAt.preimage_mem_nhds
      (h.1.mem_nhds hm)] with m' hm'
    have h0 := (h.2.2.2.2.1 _ hm').1 ⟨m', rfl⟩ 2
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [chainCoord, cons0, h0]
    · simp only [Function.comp_apply, cons0, ContinuousLinearMap.pi_apply, Fin.cons_succ]
      fin_cases k <;> simp [chainCoord, re3]
  have hd := hev.mfderiv_eq (I := IM) (I' := 𝓘(ℝ, Fin 4 → ℝ))
  rw [mfderiv_comp m chainCoord.mdifferentiableAt hΦm,
    mfderiv_comp m cons0.mdifferentiableAt (re3.mdifferentiableAt.comp m hΦm),
    mfderiv_comp m (h.mdifferentiableAt hm) hmd, ContinuousLinearMap.mfderiv_eq,
    ContinuousLinearMap.mfderiv_eq] at hd
  refine (DFunLike.congr_fun hd v).trans ?_
  change cons0 (mfderiv IM 𝓘(ℝ, Fin 3 → ℝ) (re3 ∘ Φ ∘ B.map s) m v) = _
  funext i
  refine Fin.cases ?_ (fun k => ?_) i <;> rfl

/-- In the chart the vectors tangent to the Lagrangian are real. -/
theorem chainSection_mfderiv_map {m : M} (hm : B.map s m ∈ U) (v : F) :
    chainSection (chainCoord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.map s m)
      (mfderiv IM 𝓘(ℝ, E) (B.map s) m v))) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.map s m) (mfderiv IM 𝓘(ℝ, E) (B.map s) m v) := by
  have hmd := (B.contMDiff_map_time s).contMDiffAt (x := m) |>.mdifferentiableAt (by simp)
  have hΦm := (h.mdifferentiableAt hm).comp m hmd
  have hev : Φ ∘ B.map s =ᶠ[𝓝 m] chainSection ∘ chainCoord ∘ Φ ∘ B.map s := by
    filter_upwards [(B.contMDiff_map_time s).continuous.continuousAt.preimage_mem_nhds
      (h.1.mem_nhds hm)] with m' hm'
    have h0 := (h.2.2.2.2.1 _ hm').1 ⟨m', rfl⟩
    exact (chainSection_chainCoord (h0 0) (h0 1)).symm
  have hd := hev.mfderiv_eq (I := IM) (I' := 𝓘(ℝ, Fin 3 → ℂ))
  rw [mfderiv_comp m (h.mdifferentiableAt hm) hmd, mfderiv_comp m chainSection.mdifferentiableAt
    (chainCoord.mdifferentiableAt.comp m hΦm), mfderiv_comp m chainCoord.mdifferentiableAt hΦm,
    mfderiv_comp m (h.mdifferentiableAt hm) hmd, ContinuousLinearMap.mfderiv_eq,
    ContinuousLinearMap.mfderiv_eq] at hd
  exact (DFunLike.congr_fun hd v).symm

/-- The real coordinates of the Lagrangian have bijective differential. -/
theorem bijective_mfderiv_re {m : M} (hm : B.map s m ∈ U) : Function.Bijective
    (mfderiv IM 𝓘(ℝ, Fin 3 → ℝ) (fun m' i => (Φ (B.map s m') i).re) m) := by
  let D : F →L[ℝ] Fin 3 → ℝ := mfderiv IM 𝓘(ℝ, Fin 3 → ℝ) (fun m' i => (Φ (B.map s m') i).re) m
  have hinj : Function.Injective D.toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h0 : (Fin.cons (0 : ℝ) (D v) : Fin 4 → ℝ) = 0 :=
      (congrArg (Matrix.vecCons (0 : ℝ)) hv).trans Matrix.cons_zero_zero
    have h1 := (h.chainSection_mfderiv_map hm v).symm.trans ((congrArg chainSection
      ((h.chainCoord_mfderiv_map hm v).trans h0)).trans (map_zero _))
    exact (B.isLagrangian s).1.injective_mfderiv m
      (((h.bijective_mfderiv hm).1 (h1.trans (map_zero _).symm)).trans (map_zero _).symm)
  have hrank : finrank ℝ F = finrank ℝ (Fin 3 → ℝ) := by
    have := B.isBoundary.2.2.2.2.choose
    rw [finrank_euclideanSpace_fin] at this
    rw [finrank_fin_fun]
    omega
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hinj⟩

/-- On the two copies of a point of the Lagrangian the outward vectors climb in opposite
directions. -/
theorem exists_height_outward {m : M} (hm : B.map s m ∈ U) :
    ∃ a : ℝ, ∀ mm : M ⊕ M, Sum.elim id id mm = m → ∀ ν : EuclideanSpace ℝ (Fin 4),
      IsOutwardPointing (𝓡∂ 4) (B.boundaryParam mm) ν → ∃ r : ℝ, 0 < r ∧
        (show Fin 4 → ℝ from mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 4 → ℝ) (chainCoord ∘ Φ ∘ B.chainMap s)
          (B.boundaryParam mm) ν) 0 = sheetSign mm * r * a := by
  let D : E →L[ℝ] Fin 3 → ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.map s m)
  let di : F →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) (B.map s) m
  obtain ⟨e, he⟩ : ∃ e : E, D e = chainSection (Pi.single 0 1) := (h.bijective_mfderiv hm).2 _
  -- the vectors with coordinates in the chain are tangent to the Lagrangian up to their height
  have hsplit (v : E) (c : Fin 4 → ℝ) (hv : D v = chainSection c) :
      ∃ w : F, v = di w + c 0 • e := by
    obtain ⟨w, hw⟩ := (h.bijective_mfderiv_re hm).2 fun i => c i.succ
    refine ⟨w, (h.bijective_mfderiv hm).1 (hv.trans ?_)⟩
    have h1 : chainCoord (D (di w)) = Fin.cons 0 fun i => c i.succ :=
      (h.chainCoord_mfderiv_map hm w).trans (congrArg _ hw)
    have h2 : D (di w) = chainSection (Fin.cons 0 fun i => c i.succ) :=
      (h.chainSection_mfderiv_map hm w).symm.trans (congrArg chainSection h1)
    refine Eq.trans ?_ (map_add D _ _).symm
    rw [h2, map_smul, he, ← map_smul, ← map_add]
    refine congrArg chainSection (funext fun i => ?_)
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  let f : E [⋀^Fin 2]→L[ℝ] ℝ := (σ s).toFun (B.map s m)
  let ξ : F := B.vectorField s m
  have hadd (a b c : E) (t : ℝ) : f ![a, -(b + t • c)] = -f ![a, b] - t * f ![a, c] := by
    have h (v : E) : (![a, v] : Fin 2 → E) = Function.update ![a, 0] 1 v := by
      ext i; fin_cases i <;> rfl
    rw [← neg_one_smul ℝ, h, f.map_update_smul, f.map_update_add, f.map_update_smul, ← h, ← h,
      smul_eq_mul, smul_eq_mul]
    ring
  let q : ℝ := (B.metric s).inner m ξ ξ
  have hξ : ξ ≠ 0 := fun h0 => by
    obtain ⟨r, hr, h3⟩ := h.2.2.2.2.2.1 m hm
    let A : F →L[ℝ] Fin 3 → ℂ := mfderiv IM 𝓘(ℝ, Fin 3 → ℂ) (fun m' => Φ (B.map s m')) m
    have h4 : Pi.single (M := fun _ : Fin 3 => ℂ) 2 (r : ℂ) = 0 :=
      h3.symm.trans ((congrArg A h0).trans A.map_zero)
    exact hr (Complex.ofReal_eq_zero.1 (Pi.single_eq_zero_iff.1 h4))
  have hq : 0 < q := (B.metric s).pos m ξ hξ
  refine ⟨-(f ![di ξ, e])⁻¹, fun mm hmm ν hν => ?_⟩
  subst hmm
  obtain ⟨r, hr, hc⟩ := B.startsAlongCovectors s mm ν hν
  refine ⟨r * q, mul_pos hr hq, ?_⟩
  let c : Fin 4 → ℝ := mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 4 → ℝ) (chainCoord ∘ Φ ∘ B.chainMap s)
    (B.boundaryParam mm) ν
  have hx := B.chainMap_boundaryParam s mm
  have key : ∀ x : X, x = B.map s (Sum.elim id id mm) → ∀ e : E,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ x e = D e := by
    rintro x rfl e
    rfl
  obtain ⟨w, hw⟩ := hsplit (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) (B.boundaryParam mm) ν) c
    ((key _ hx _).symm.trans
      (h.chainSection_mfderiv_chainCoord (w := B.boundaryParam mm) (hx.symm ▸ hm) ν).symm)
  have h1 : f ![di ξ, -(di w + c 0 • e)] = sheetSign mm * r * q :=
    (congrArg (fun v : E => f ![di ξ, -v]) hw.symm).trans (hc ξ)
  have h2 : f ![di ξ, di w] = 0 := (B.isLagrangian s).2.2 _ ξ w
  rw [hadd, h2, neg_zero, zero_sub] at h1
  have h3 : sheetSign mm * r * q ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ hr.ne') hq.ne'
    rcases mm with m | m <;> norm_num [sheetSign]
  have h4 : f ![di ξ, e] ≠ 0 := fun h0 => h3 (by rw [← h1, h0, mul_zero, neg_zero])
  have h5 : c 0 = sheetSign mm * (r * q) * -(f ![di ξ, e])⁻¹ := by
    rw [← mul_assoc, ← h1]
    field_simp
  exact h5

/-- At a point of the boundary where the Lagrangian has the orientation `d` the coordinates of the
chain preserve orientation exactly when `d` times the outward vectors climb; interior points near it
lie on the other side. -/
theorem exists_near_boundary {m : M} (hm : B.map s m ∈ U) {d : ℝ} (hd₀ : d ≠ 0)
    (hy : B.orientation.PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 3 → ℝ) (realFrame 3).orientation)
      (fun m' i => (Φ (B.map s m') i).re) m ↔ 0 < d) {ι : M → M ⊕ M}
    (hι : ∀ m', Sum.elim id id (ι m') = m') (hιd : MDifferentiable IM IM ι)
    (hιo : B.orientation.PreservesAt B.boundaryOrientation ι m) :
    ∃ a : ℝ, a ≠ 0 ∧
      (∃ ν : EuclideanSpace ℝ (Fin 4), IsOutwardPointing (𝓡∂ 4) (B.boundaryParam (ι m)) ν ∧
        (show Fin 4 → ℝ from mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 4 → ℝ) (chainCoord ∘ Φ ∘ B.chainMap s)
          (B.boundaryParam (ι m)) ν) 0 = a) ∧
      ∃ w, B.chainMap s w ∈ U ∧ (Φ (B.chainMap s w) 2).im * a < 0 ∧
        (B.chainOrientation.PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 4 → ℝ)
          ((Pi.basisFun ℝ (Fin 4)).reindex (finCongr (finrank_fin_fun ℝ).symm)).orientation)
          (chainCoord ∘ Φ ∘ B.chainMap s) w ↔ 0 < a * d) := by
  classical
  set o₄ := Manifold.Orientation.ofModel 𝓘(ℝ, Fin 4 → ℝ)
    ((Pi.basisFun ℝ (Fin 4)).reindex (finCongr (finrank_fin_fun ℝ).symm)).orientation with ho₄
  let G : B.Chain → Fin 4 → ℝ := chainCoord ∘ Φ ∘ B.chainMap s
  let y : M → Fin 3 → ℝ := fun m' i => (Φ (B.map s m') i).re
  set w₀ := B.boundaryParam (ι m) with hw₀
  have hcw₀ : B.chainMap s w₀ = B.map s m := by
    rw [hw₀, B.chainMap_boundaryParam, hι]
  have hw₀U : B.chainMap s w₀ ∈ U := hcw₀ ▸ hm
  have hb₀ : (𝓡∂ 4).IsBoundaryPoint w₀ :=
    show w₀ ∈ (𝓡∂ 4).boundary B.Chain from B.isBoundary.2.2.1 ▸ mem_range_self (ι m)
  -- a positive frame of the Lagrangian, completed by an outward vector
  have hF : finrank ℝ F = 3 := by
    have := B.isBoundary.2.2.2.2.choose
    rw [finrank_euclideanSpace_fin] at this
    omega
  have : Nonempty (Fin (finrank ℝ F)) := ⟨⟨0, by omega⟩⟩
  let oF : _root_.Orientation ℝ F (Fin (finrank ℝ F)) := B.orientation.toFun m
  let bF : Basis (Fin (finrank ℝ F)) ℝ F := (finBasis ℝ F).adjustToOrientation oF
  have hbF : bF.orientation = oF := Basis.orientation_adjustToOrientation _ _
  obtain ⟨A, hA, hAo⟩ := hιo
  let A' : F ≃ₗ[ℝ] F := A
  have hbd : finrank ℝ F + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 4)) :=
    B.isBoundary.2.2.2.2.choose
  have hor := B.isBoundary.2.2.2.2.choose_spec
  obtain ⟨c, hc0, hci⟩ := exists_basis_isOutwardPointing
    (B.contMDiff_boundaryParam.contMDiffAt (x := ι m) |>.mdifferentiableAt (by simp))
    (B.isInteriorPoint _) hb₀ (B.isBoundary.2.2.2.1 (ι m)) hbd (bF.map A')
  have hcor : c.orientation = B.chainOrientation.toFun w₀ := by
    refine (hor (ι m) (bF.map A') c hc0 hci).1 ?_
    have hAo' : _root_.Orientation.reindex ℝ F (finCongr A'.finrank_eq)
        (_root_.Orientation.map _ A' oF) = B.boundaryOrientation.toFun (ι m) := hAo
    rw [Orientation.reindex_finCongr_self] at hAo'
    rw [← hbF, ← Basis.orientation_map] at hAo'
    exact hAo'
  have h4 : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  let c' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (EuclideanSpace ℝ (Fin 4)) := c
  let cc : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) := c'.reindex (finCongr h4)
  have hcc : (cc.reindex (finCongr h4.symm)).orientation = B.chainOrientation.toFun w₀ := by
    rw [← hcor]
    refine congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => ?_)
    exact (Basis.reindex_apply _ _ _).trans
      ((Basis.reindex_apply _ _ _).trans (congrArg c' (Fin.ext rfl)))
  let D : EuclideanSpace ℝ (Fin 4) →L[ℝ] (Fin 4 → ℝ) :=
    mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 4 → ℝ) G w₀
  let Dy : F →L[ℝ] (Fin 3 → ℝ) := mfderiv IM 𝓘(ℝ, Fin 3 → ℝ) y m
  let b : Basis (Fin 3) ℝ F := bF.reindex (finCongr hF)
  have hdy : 0 < ((Pi.basisFun ℝ (Fin 3)).det fun i => Dy (b i)) ↔ 0 < d := by
    refine (Orientation.preservesAt_ofModel_iff_det_pos hF (finrank_fin_fun ℝ) b ?_
      (Pi.basisFun ℝ (Fin 3))).symm.trans hy
    change (b.reindex (finCongr hF.symm)).orientation = oF
    rw [← hbF]
    refine congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => ?_)
    simp [b, Basis.reindex_apply]
  -- the differential on the boundary directions
  have htan : ∀ i : Fin 3, D (cc i.succ) = Fin.cons (0 : ℝ) (Dy (b i)) := by
    intro i
    have hidx : cc i.succ = c (Fin.cast hbd (Fin.cast hF.symm i).succ) := by
      exact (Basis.reindex_apply _ _ _).trans (congrArg c' (Fin.ext rfl))
    have hchain : (G ∘ B.boundaryParam) ∘ ι = chainCoord ∘ Φ ∘ B.map s := funext fun m' => by
      simp [G, B.chainMap_boundaryParam, hι]
    have hGd : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, Fin 4 → ℝ) G w₀ :=
      (h.contMDiffAt_chainCoord hw₀U).mdifferentiableAt (by simp)
    have hjd : MDifferentiableAt IM (𝓡∂ 4) B.boundaryParam (ι m) :=
      B.contMDiff_boundaryParam.contMDiffAt.mdifferentiableAt (by simp)
    have hmd := (B.contMDiff_map_time s).contMDiffAt (x := m) |>.mdifferentiableAt (by simp)
    have hd : mfderiv IM 𝓘(ℝ, Fin 4 → ℝ) ((G ∘ B.boundaryParam) ∘ ι) m =
        mfderiv IM 𝓘(ℝ, Fin 4 → ℝ) (chainCoord ∘ Φ ∘ B.map s) m := by rw [hchain]
    rw [mfderiv_comp m (hGd.comp (ι m) hjd) (hιd m), mfderiv_comp (ι m) hGd hjd,
      mfderiv_comp m chainCoord.mdifferentiableAt ((h.mdifferentiableAt hm).comp m hmd),
      mfderiv_comp m (h.mdifferentiableAt hm) hmd, ContinuousLinearMap.mfderiv_eq] at hd
    have hv := DFunLike.congr_fun hd (b i)
    rw [hidx, hci]
    refine Eq.trans ?_ (hv.trans (h.chainCoord_mfderiv_map hm (b i)))
    change D _ = D (mfderiv IM (𝓡∂ 4) B.boundaryParam (ι m) (mfderiv IM IM ι m (b i)))
    refine congrArg D (congrArg _ ?_)
    refine Eq.trans ?_ (hA _)
    simp only [b, Basis.reindex_apply]
    rfl
  let a : ℝ := D (cc 0) 0
  have hν : cc 0 = c (Fin.cast hbd 0) := by
    exact (Basis.reindex_apply _ _ _).trans (congrArg c' (Fin.ext rfl))
  have hdet : (Pi.basisFun ℝ (Fin 4)).det (fun i => D (cc i)) =
      a * (Pi.basisFun ℝ (Fin 3)).det fun i => Dy (b i) := by
    rw [Basis.det_apply, Basis.det_apply, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp [Basis.toMatrix_apply, htan, a, Matrix.submatrix]
    left
    congr 1
  have hdne : (Pi.basisFun ℝ (Fin 4)).det (fun i => D (cc i)) ≠ 0 := by
    let K := LinearEquiv.ofBijective D.toLinearMap (h.bijective_mfderiv_chainCoord hw₀U)
    exact ((Pi.basisFun ℝ (Fin 4)).isUnit_det (cc.map K)).ne_zero
  have ha : a ≠ 0 := fun h0 => hdne (by rw [hdet, h0, zero_mul])
  have hor₀ : B.chainOrientation.PreservesAt o₄ G w₀ ↔ 0 < a * d := by
    refine (Orientation.preservesAt_ofModel_iff_det_pos h4 (finrank_fin_fun ℝ) cc hcc
      (Pi.basisFun ℝ (Fin 4))).trans ?_
    change 0 < (Pi.basisFun ℝ (Fin 4)).det (fun i => D (cc i)) ↔ _
    rw [hdet]
    have hd₁ := right_ne_zero_of_mul (hdet ▸ hdne)
    have key {c : ℝ} (hc : c < 0) : 0 < a * c ↔ a < 0 :=
      ⟨fun h => (neg_iff_neg_of_mul_pos h).2 hc, fun h => mul_pos_of_neg_of_neg h hc⟩
    rcases lt_or_gt_of_ne hd₀ with hd | hd
    · rw [key (lt_of_le_of_ne (not_lt.1 (hdy.not.2 hd.not_gt)) hd₁), key hd]
    · rw [mul_pos_iff_of_pos_right (hdy.2 hd), mul_pos_iff_of_pos_right hd]
  refine ⟨a, ha, ⟨cc 0, hν ▸ hc0, rfl⟩, ?_⟩
  -- the orientation behaves in the same way near the point
  have hG1 : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, Fin 4 → ℝ) 1 G w₀ :=
    (h.contMDiffAt_chainCoord hw₀U).of_le (by simp)
  have hev : ∀ᶠ w in 𝓝 w₀, B.chainMap s w ∈ U ∧
      (B.chainOrientation.PreservesAt o₄ G w ↔ 0 < a * d) := by
    have hU : ∀ᶠ w in 𝓝 w₀, B.chainMap s w ∈ U :=
      (B.contMDiff_chainMap_time s).continuous.continuousAt.preimage_mem_nhds (h.1.mem_nhds hw₀U)
    refine hU.and ?_
    rcases B.chainOrientation.preservesAt_or_neg o₄ (h.bijective_mfderiv_chainCoord hw₀U)
      with hp | hp
    · filter_upwards [hp.eventually hG1] with w hw
      exact iff_of_true hw (hor₀.1 hp)
    · filter_upwards [hp.eventually hG1] with w hw
      exact iff_of_false (fun h' => h'.not_neg hw) fun h' => (hor₀.2 h').not_neg hp
  -- a point just inside
  let g : B.Chain → ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) ∘ G
  have hgd : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℝ) g w₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).mdifferentiableAt.comp w₀
      (hG1.mdifferentiableAt one_ne_zero)
  obtain ⟨-, ε, hε, hin⟩ := hν ▸ hc0
  let u : EuclideanSpace ℝ (Fin 4) := -cc 0
  have hu : ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt (𝓡∂ 4) w₀ w₀ + t • u ∈ range (𝓡∂ 4) := by
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    simp only [u, smul_neg, ← sub_eq_add_neg]
    exact interior_subset (hin t ht.1 ht.2)
  obtain ⟨-, hlim⟩ := tendsto_slope_writtenInExtChartAt hgd u hu
  have hgu : (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) g w₀ u : ℝ) = -a := by
    rw [mfderiv_comp w₀ (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 4 => ℝ) 0).mdifferentiableAt (hG1.mdifferentiableAt one_ne_zero),
      ContinuousLinearMap.mfderiv_eq]
    change D (-cc 0) 0 = -a
    rw [map_neg]
    rfl
  rw [hgu] at hlim
  have hg0 : g w₀ = 0 := by
    change chainCoord (Φ (B.chainMap s w₀)) 0 = 0
    rw [hcw₀]
    exact (h.2.2.2.2.1 _ hm).1 ⟨m, rfl⟩ 2
  let γ : ℝ → B.Chain := fun t => (extChartAt (𝓡∂ 4) w₀).symm (extChartAt (𝓡∂ 4) w₀ w₀ + t • u)
  have hγ : Tendsto γ (𝓝[>] 0) (𝓝 w₀) := by
    have h1 : Tendsto (fun t : ℝ => extChartAt (𝓡∂ 4) w₀ w₀ + t • u) (𝓝 0)
        (𝓝 (extChartAt (𝓡∂ 4) w₀ w₀ + (0 : ℝ) • u)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    rw [zero_smul, add_zero] at h1
    have h2 := ((continuousAt_extChartAt_symm (I := 𝓡∂ 4) w₀).tendsto.comp h1).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [extChartAt_to_inv] at h2
  have hsign : ∀ᶠ t in 𝓝[>] (0 : ℝ), g (γ t) * a < 0 := by
    have hlt : (-a) * a < 0 := by nlinarith [mul_self_pos.2 ha]
    filter_upwards [(hlim.mul_const a).eventually (gt_mem_nhds hlt), eventually_mem_nhdsWithin]
      with t ht ht0
    rw [mem_Ioi] at ht0
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq, hg0, sub_zero, smul_eq_mul, mul_assoc] at ht
    exact ((mul_neg_iff.1 ht).resolve_right fun h' => not_lt.2 (inv_pos.2 ht0).le h'.1).2
  obtain ⟨t, ht, htU, htor⟩ := (hsign.and (hγ.eventually hev)).exists
  exact ⟨γ t, htU, ht, htor⟩

/-- In the coordinates `(y₃, x₁, x₂, x₃)` the chain is positively oriented exactly below the
Lagrangian, if that has the orientation of `ℝ³` at some point, and exactly above it otherwise. -/
theorem preservesAt_chainCoord_iff {m : M} (hm : B.map s m ∈ U) {d : ℝ} (hd₀ : d ≠ 0)
    (hy : B.orientation.PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 3 → ℝ) (realFrame 3).orientation)
      (fun m' i => (Φ (B.map s m') i).re) m ↔ 0 < d) {w : B.Chain} (hw : B.chainMap s w ∈ U)
    (hne : (Φ (B.chainMap s w) 2).im ≠ 0) :
    B.chainOrientation.PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 4 → ℝ) (realFrame 4).orientation)
      (chainCoord ∘ Φ ∘ B.chainMap s) w ↔ (Φ (B.chainMap s w) 2).im * d < 0 := by
  set o₄ := Manifold.Orientation.ofModel 𝓘(ℝ, Fin 4 → ℝ) (realFrame 4).orientation
  obtain ⟨a₀, ha₀⟩ := h.exists_height_outward hm
  obtain ⟨a, ha, ⟨ν, hν, hνa⟩, w₁, hw₁, hg₁, ho₁⟩ :=
    h.exists_near_boundary hm hd₀ hy (ι := Sum.inl) (fun _ => rfl)
      (ContMDiff.inl.mdifferentiable one_ne_zero) (B.preserves_inl m)
  obtain ⟨a', ha', ⟨ν', hν', hνa'⟩, w₂, hw₂, hg₂, ho₂⟩ :=
    h.exists_near_boundary hm hd₀ hy (ι := Sum.inr) (fun _ => rfl)
      (ContMDiff.inr.mdifferentiable one_ne_zero) (B.preserves_inr m)
  obtain ⟨r, hr, hr'⟩ := ha₀ (Sum.inl m) rfl ν hν
  obtain ⟨r', hr₁, hr₁'⟩ := ha₀ (Sum.inr m) rfl ν' hν'
  have haa : a * a' < 0 := by
    rw [← hνa, ← hνa', hr', hr₁']
    have h0 : a₀ ≠ 0 := fun h0 => ha (by rw [← hνa, hr', h0, mul_zero])
    simp only [sheetSign, Sum.elim_inl, Sum.elim_inr]
    nlinarith [mul_pos hr hr₁, mul_pos (mul_pos hr hr₁) (mul_self_pos.2 h0)]
  obtain ⟨a'', w', hw', hg', ho', hga⟩ : ∃ (a'' : ℝ) (w' : B.Chain), B.chainMap s w' ∈ U ∧
      (Φ (B.chainMap s w') 2).im * a'' < 0 ∧
      (B.chainOrientation.PreservesAt o₄ (chainCoord ∘ Φ ∘ B.chainMap s) w' ↔ 0 < a'' * d) ∧
      (Φ (B.chainMap s w) 2).im * a'' < 0 := by
    rcases lt_or_ge ((Φ (B.chainMap s w) 2).im * a) 0 with hlt | hge
    · exact ⟨a, w₁, hw₁, hg₁, ho₁, hlt⟩
    · refine ⟨a', w₂, hw₂, hg₂, ho₂, ?_⟩
      have hgt : 0 < (Φ (B.chainMap s w) 2).im * a := lt_of_le_of_ne hge (mul_ne_zero hne ha).symm
      have hne' := mul_ne_zero hne ha'
      rcases lt_or_gt_of_ne hne' with hlt | hpos
      · exact hlt
      · nlinarith [mul_pos hgt hpos, mul_self_nonneg (Φ (B.chainMap s w) 2).im]
  have hconn := h.isPreconnected_half (-a'')
  have hmem : w ∈ {w | B.chainMap s w ∈ U ∧ 0 < -a'' * (Φ (B.chainMap s w) 2).im} :=
    ⟨hw, by nlinarith⟩
  have hmem' : w' ∈ {w | B.chainMap s w ∈ U ∧ 0 < -a'' * (Φ (B.chainMap s w) 2).im} :=
    ⟨hw', by nlinarith⟩
  have hiff : B.chainOrientation.PreservesAt o₄ (chainCoord ∘ Φ ∘ B.chainMap s) w ↔
      0 < a'' * d := by
    refine Iff.trans ⟨fun hp => ?_, fun hp => ?_⟩ ho'
    · exact hp.of_isPreconnected hconn (fun z hz => (h.contMDiffAt_chainCoord hz.1).of_le (by simp))
        (fun z hz => h.bijective_mfderiv_chainCoord hz.1) hmem hmem'
    · exact hp.of_isPreconnected hconn (fun z hz => (h.contMDiffAt_chainCoord hz.1).of_le (by simp))
        (fun z hz => h.bijective_mfderiv_chainCoord hz.1) hmem' hmem
  have hpos : 0 < a'' * a'' := mul_self_pos.2 (right_ne_zero_of_mul hga.ne)
  have hprod : (Φ (B.chainMap s w) 2).im * a'' * (a'' * d) =
      a'' * a'' * ((Φ (B.chainMap s w) 2).im * d) := by ring
  refine hiff.trans ⟨fun hp => ?_, fun hn => ?_⟩
  · exact (pos_iff_neg_of_mul_neg (hprod ▸ mul_neg_of_neg_of_pos hga hp)).1 hpos
  · exact (neg_iff_pos_of_mul_neg (hprod.symm ▸ mul_neg_of_pos_of_neg hpos hn)).1 hga

/-- Off the Lagrangian the chain has positive coordinates `(-|y₃|, x₁, x₂, x₃)` exactly when
`(y₃, x₁, x₂, x₃)` are positive below the Lagrangian and negative above it. -/
theorem preservesAt_neg_abs_iff {w : B.Chain} (hw : B.chainMap s w ∈ U)
    (hne : (Φ (B.chainMap s w) 2).im ≠ 0) :
    B.chainOrientation.PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 4 → ℝ) (realFrame 4).orientation)
        (fun v => ![-|(Φ (B.chainMap s v) 2).im|, (Φ (B.chainMap s v) 0).re,
          (Φ (B.chainMap s v) 1).re, (Φ (B.chainMap s v) 2).re]) w ↔
      (B.chainOrientation.PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 4 → ℝ) (realFrame 4).orientation)
        (chainCoord ∘ Φ ∘ B.chainMap s) w ↔ (Φ (B.chainMap s w) 2).im < 0) := by
  let o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) := B.chainOrientation.toFun w
  have h4 : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) := ⟨⟨0, by omega⟩⟩
  let b := ((finBasis ℝ (EuclideanSpace ℝ (Fin 4))).adjustToOrientation o).reindex (finCongr h4)
  have hb : (b.reindex (finCongr h4.symm)).orientation = B.chainOrientation.toFun w := by
    refine Eq.trans (congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => ?_))
      (Basis.orientation_adjustToOrientation (finBasis ℝ (EuclideanSpace ℝ (Fin 4))) o)
    simp [b, Basis.reindex_apply]
  have hdet (f : B.Chain → Fin 4 → ℝ) := Orientation.preservesAt_ofModel_iff_det_pos h4
    (finrank_fin_fun ℝ) b hb (Pi.basisFun ℝ (Fin 4)) (f := f)
  let D : EuclideanSpace ℝ (Fin 4) →L[ℝ] (Fin 4 → ℝ) :=
    mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 4 → ℝ) (chainCoord ∘ Φ ∘ B.chainMap s) w
  have hD : (Pi.basisFun ℝ (Fin 4)).det (fun i => D (b i)) ≠ 0 :=
    ((Pi.basisFun ℝ (Fin 4)).isUnit_det (b.map (LinearEquiv.ofBijective D.toLinearMap
      (h.bijective_mfderiv_chainCoord hw)))).ne_zero
  let e : ℝ := if (Φ (B.chainMap s w) 2).im < 0 then 1 else -1
  let N : (Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ :=
    (Matrix.toLin' (Matrix.diagonal ![e, 1, 1, 1])).toContinuousLinearMap
  have hev : (fun v => ![-|(Φ (B.chainMap s v) 2).im|, (Φ (B.chainMap s v) 0).re,
      (Φ (B.chainMap s v) 1).re, (Φ (B.chainMap s v) 2).re]) =ᶠ[𝓝 w]
        N ∘ chainCoord ∘ Φ ∘ B.chainMap s := by
    have hy : ContinuousAt (fun v => (Φ (B.chainMap s v) 2).im) w :=
      ((continuous_apply (0 : Fin 4)).continuousAt.comp
        (h.contMDiffAt_chainCoord hw).continuousAt :)
    have hN (x : Fin 4 → ℝ) : N x = ![e * x 0, x 1, x 2, x 3] := by
      funext i
      fin_cases i <;> simp [N, Matrix.mulVec_diagonal]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · filter_upwards [hy.eventually_lt_const hlt] with v hv
      simp [hN, chainCoord_apply, e, hlt, abs_of_neg hv]
    · filter_upwards [hy.eventually_const_lt hgt] with v hv
      simp [hN, chainCoord_apply, e, hgt.not_gt, abs_of_pos hv]
  have hm : mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 4 → ℝ) (N ∘ chainCoord ∘ Φ ∘ B.chainMap s) w = N.comp D := by
    rw [mfderiv_comp w N.mdifferentiableAt ((h.contMDiffAt_chainCoord hw).mdifferentiableAt
      (by simp)), ContinuousLinearMap.mfderiv_eq]
    rfl
  have hNd : (Pi.basisFun ℝ (Fin 4)).det (fun i => N (D (b i))) =
      e * (Pi.basisFun ℝ (Fin 4)).det fun i => D (b i) := by
    refine ((Pi.basisFun ℝ (Fin 4)).det_comp N.toLinearMap _).trans (congrArg (· * _) ?_)
    simp [N, LinearMap.det_toLin', Fin.prod_univ_four]
  refine (hdet _).trans (Iff.trans ?_ (iff_congr (hdet _) Iff.rfl).symm)
  rw [hev.mfderiv_eq, hm]
  change 0 < (Pi.basisFun ℝ (Fin 4)).det (fun i => N (D (b i))) ↔
    (0 < (Pi.basisFun ℝ (Fin 4)).det (fun i => D (b i)) ↔ _)
  rw [hNd]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp [e, hlt]
  · simp only [e, hgt.not_gt, if_false, iff_false, neg_one_mul, neg_pos, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hD⟩

/-- The points of the chain off the Lagrangian have a height. -/
theorem height_ne_zero {w : B.Chain} (hw : B.chainMap s w ∈ U)
    (hwL : B.chainMap s w ∉ range (B.map s)) : (Φ (B.chainMap s w) 2).im ≠ 0 :=
  fun h2 => hwL ((h.2.2.2.2.1 _ hw).2 fun k => by
    obtain ⟨h0, h1, -⟩ := h.2.2.2.2.2.2.1 w hw
    fin_cases k <;> assumption)

/-- **The orientation of the chain in an adapted chart** follows from that of the Lagrangian. -/
theorem isAdaptedChart (hy : ∀ m, B.map s m ∈ U → B.orientation.PreservesAt
    (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 3 → ℝ) (realFrame 3).orientation)
      (fun m' i => (Φ (B.map s m') i).re) m) : B.IsAdaptedChart s U Φ := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2, fun w hw hwL => (h.preservesAt_neg_abs_iff hw (h.height_ne_zero hw hwL)).2 ?_⟩
  obtain ⟨x, hx, hx0⟩ := h.2.1.surjOn (mem_univ (0 : Fin 3 → ℂ))
  obtain ⟨m, rfl⟩ := (h.2.2.2.2.1 x hx).2 (by simp [hx0])
  simpa using h.preservesAt_chainCoord_iff hx one_ne_zero (iff_of_true (hy m hx) one_pos) hw
    (h.height_ne_zero hw hwL)

end BraneFamily.IsPointChart

namespace BraneFamily.IsAdaptedChart

variable (h : B.IsAdaptedChart s U Φ)
include h

/-- In an adapted chart the coordinates `(y₃, x₁, x₂, x₃)` of the chain are positive exactly below
the Lagrangian. -/
theorem preservesAt_chainCoord_iff {w : B.Chain} (hw : B.chainMap s w ∈ U)
    (hne : (Φ (B.chainMap s w) 2).im ≠ 0) :
    B.chainOrientation.PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 4 → ℝ) (realFrame 4).orientation)
      (chainCoord ∘ Φ ∘ B.chainMap s) w ↔ (Φ (B.chainMap s w) 2).im < 0 :=
  (h.isPointChart.preservesAt_neg_abs_iff hw hne).1 (h.2.2.2.2.2.2.2.2 w hw fun hL =>
    hne ((h.2.2.2.2.1 _ hw).1 hL 2))

/-- **An adapted chart carries the orientation of the Lagrangian to that of `ℝ³`.** -/
theorem preservesAt_map {m : M} (hm : B.map s m ∈ U) : B.orientation.PreservesAt
    (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 3 → ℝ) (realFrame 3).orientation)
      (fun m' i => (Φ (B.map s m') i).re) m := by
  by_contra hy
  obtain ⟨x, hx, hx2⟩ := h.2.1.surjOn (mem_univ (Pi.single 2 Complex.I))
  obtain ⟨w, rfl, -⟩ := h.isPointChart.existsUnique_chainMap hx (by simp [hx2]) (by simp [hx2])
    (by simp [hx2])
  have hne : (Φ (B.chainMap s w) 2).im ≠ 0 := by simp [hx2]
  have h1 := h.isPointChart.preservesAt_chainCoord_iff hm (d := -1) (by norm_num)
    (iff_of_false hy (by norm_num)) hx hne
  rw [h.preservesAt_chainCoord_iff hx hne, hx2] at h1
  norm_num at h1

/-- On a positive frame of the chain the determinant in the coordinates `(y₃, x₁, x₂, x₃)` has
the sign of `-y₃`. -/
theorem sign_det_chainCoord {w : B.Chain} (hw : B.chainMap s w ∈ U)
    (hne : (Φ (B.chainMap s w) 2).im ≠ 0) (b : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    (hb : (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).orientation =
      B.chainOrientation.toFun w) :
    SignType.sign ((Pi.basisFun ℝ (Fin 4)).det fun i =>
      (show Fin 4 → ℝ from
        mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 4 → ℝ) (chainCoord ∘ Φ ∘ B.chainMap s) w (b i))) =
      -SignType.sign (Φ (B.chainMap s w) 2).im := by
  let D : EuclideanSpace ℝ (Fin 4) →L[ℝ] (Fin 4 → ℝ) :=
    mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 4 → ℝ) (chainCoord ∘ Φ ∘ B.chainMap s) w
  have hiff := (Orientation.preservesAt_ofModel_iff_det_pos finrank_euclideanSpace_fin
    (finrank_fin_fun ℝ) b hb (Pi.basisFun ℝ (Fin 4))).symm.trans
    (h.preservesAt_chainCoord_iff hw hne)
  change 0 < (Pi.basisFun ℝ (Fin 4)).det (fun i => D (b i)) ↔ _ at hiff
  change SignType.sign ((Pi.basisFun ℝ (Fin 4)).det fun i => D (b i)) = _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [sign_pos (hiff.2 hlt), sign_neg hlt, neg_neg]
  · let K := LinearEquiv.ofBijective D.toLinearMap (h.isPointChart.bijective_mfderiv_chainCoord hw)
    have hd : (Pi.basisFun ℝ (Fin 4)).det (fun i => D (b i)) ≠ 0 :=
      ((Pi.basisFun ℝ (Fin 4)).isUnit_det (b.map K)).ne_zero
    rw [sign_pos hgt, sign_neg (lt_of_le_of_ne (not_lt.1 (hiff.not.2 (not_lt.2 hgt.le))) hd)]

end BraneFamily.IsAdaptedChart

end SkeinsOnBranes
