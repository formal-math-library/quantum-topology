import Canon.Other.Proofs.Lemmas.Manifold.LevelEmbedding
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleBands.Foot
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Endpoint
import Canon.Other.Proofs.Lemmas.Manifold.SwapOrientation
import Canon.Other.Proofs.Manifold.BoundaryOrientation

/-!
# The level three halves of a self-indexing function of a Heegaard flow

A flow with one source and one sink is gradient-like for a self-indexing function whose critical
points are the zeros. Between the values one and two each orbit of the collar crosses a level
once, so the level is the collar of a middle surface at a time varying smoothly with the point.

## Main results

* `HeegaardFlow.MiddleSurface.exists_isSelfIndexing`: the function;
* `HeegaardFlow.MiddleSurface.exists_levelTime`: its level `3 / 2` in the collar;
* `HeegaardFlow.MiddleSurface.preservesOrientation_normalFirstMap_graph`: the surface is oriented
  with the field first.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon

/-- A line before a plane, sheared along the plane and moved after it, keeps product
orientations. -/
theorem preservesOrientation_shear_line_plane {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E = 2) (f : E →ₗ[ℝ] ℝ)
    (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    PreservesOrientation
      ((LinearMap.snd ℝ ℝ E).prod (LinearMap.fst ℝ ℝ E + f ∘ₗ LinearMap.snd ℝ ℝ E))
      (prodOrientation realOrientation o) (prodOrientation o realOrientation) := by
  let S : (E →ₗ[ℝ] ℝ) → E × ℝ →ₗ[ℝ] E × ℝ := fun g =>
    (LinearMap.fst ℝ E ℝ).prod (LinearMap.snd ℝ E ℝ + g ∘ₗ LinearMap.fst ℝ E ℝ)
  have hmul : ∀ g g', S g ∘ₗ S g' = S (g + g') := fun g g' =>
    LinearMap.ext fun p => Prod.ext rfl (by simp [S]; ring)
  have hone : S 0 = LinearMap.id := LinearMap.ext fun p => Prod.ext rfl (by simp [S])
  have hdet : 0 < LinearMap.det (S f) := by
    have h1 : LinearMap.det (S f) = LinearMap.det (S ((2 : ℝ)⁻¹ • f)) ^ 2 := by
      rw [sq, ← LinearMap.det_comp, hmul, ← add_smul]
      norm_num
    have h2 : LinearMap.det (S f) * LinearMap.det (S (-f)) = 1 := by
      rw [← LinearMap.det_comp, hmul, add_neg_cancel, hone, LinearMap.det_id]
    exact lt_of_le_of_ne (h1 ▸ sq_nonneg _) fun h => by simp [← h] at h2
  exact (preservesOrientation_prodComm_line_plane (Module.finrank_self ℝ) hE _ o).comp
    ((preservesOrientation_self_iff_det_pos (S f) _).2 hdet)

namespace HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

include m in
/-- The flow is gradient-like for a self-indexing function whose critical points are the
zeros. -/
theorem exists_isSelfIndexing :
    ∃ f : M.carrier → ℝ, IsSelfIndexing 3 f ∧ IsGradientLike f H.field ∧
      (∀ i, ∀ p ∈ H.zeros i, IsCriticalPoint (𝓡 3) f p ∧ f p = i) ∧
      ∀ p, IsCriticalPoint (𝓡 3) f p → ∃ i, p ∈ H.zeros i := by
  obtain ⟨f, h, hf, hg, -, -, -, -, -, hval, hmorse⟩ := m.exists_isGradientLike_cut
  refine ⟨f, ⟨hf, fun p hp => ?_⟩, hg, hval, fun p hp => ?_⟩ <;>
    obtain ⟨i, ψ, hi, hψ⟩ := hmorse p hp
  · exact ⟨i, ⟨H.le_three_of_mem_zeros hi, ψ, hψ⟩, (hval i p hi).2⟩
  · exact ⟨i, hi⟩

variable {f : M.carrier → ℝ} (hf : IsSelfIndexing 3 f) (hg : IsGradientLike f H.field)
  (hval : ∀ i, ∀ p ∈ H.zeros i, IsCriticalPoint (𝓡 3) f p ∧ f p = i)
include hf hg hval

/-- The level `3 / 2` is the collar at a time which varies smoothly with the point. -/
theorem exists_levelTime :
    ∃ τ : m.surface.carrier → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ τ ∧
      f ⁻¹' {3 / 2} = range fun p => m.collar (p, τ p) := by
  have hfs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := hf.1.1
  have hcut : IsFlowCut H.field fun x => f x - 3 / 2 := by
    refine ⟨hfs.sub contMDiff_const, fun x hx => ?_⟩
    have hnc : ¬ IsCriticalPoint (𝓡 3) f x := fun hc => by
      obtain ⟨i, -, hi⟩ := hf.2 x hc
      have h2 : ((2 * i : ℕ) : ℝ) = (3 : ℕ) := by push_cast; linarith
      have := Nat.cast_injective h2
      omega
    refine lt_of_lt_of_eq (hg.2.1 x hnc) (H.isFlow.differential_eq_of_hasDerivAt
      (hfs.sub contMDiff_const) ?_).symm
    have hd := (H.isFlow.hasDerivAt_comp (hfs.mdifferentiable (by simp)) x 0).sub_const (3 / 2)
    rw [H.isFlow.map_zero] at hd
    exact hd
  have hlim : ∀ {l : Filter ℝ} {x q : M.carrier} {i : ℕ}, q ∈ H.zeros i →
      Tendsto (fun t => H.flow t x) l (𝓝 q) →
        Tendsto (fun t => f (H.flow t x)) l (𝓝 (i : ℝ)) := fun hq h => by
    have := (hfs.continuous.tendsto _).comp h
    rwa [(hval _ _ hq).2] at this
  have hmono : ∀ x, Monotone fun t => f (H.flow t x) :=
    fun x => hg.monotone_height H.isFlow hfs x
  have hcross : ∀ x ∈ range m.collar, x ∈ IsFlowCut.crossed H.flow fun x => f x - 3 / 2 := by
    intro x hx
    obtain ⟨hl, hh⟩ := m.mem_range_iff.1 hx
    obtain ⟨a, ha, hta⟩ := LinearZeroFlow.exists_tendsto_atBot_of_notMem_highGraph hh
    obtain ⟨b, hb, htb⟩ := LinearZeroFlow.exists_tendsto_atTop_of_notMem_lowGraph hl
    refine (hcut.mem_crossed_iff H.isFlow ?_ ?_ hta htb).2 ⟨?_, ?_⟩
    · exact ha.elim LinearZeroFlow.field_eq_zero LinearZeroFlow.field_eq_zero
    · exact hb.elim LinearZeroFlow.field_eq_zero LinearZeroFlow.field_eq_zero
    · rcases ha with ha | ha <;> rw [(hval _ a ha).2] <;> norm_num
    · rcases hb with hb | hb <;> rw [(hval _ b hb).2] <;> norm_num
  set τ : m.surface.carrier → ℝ := fun p =>
    -IsFlowCut.crossTime H.flow (fun x => f x - 3 / 2) (m.collar (p, 0)) with hτ
  have hτf : ∀ p, f (m.collar (p, τ p)) = 3 / 2 := fun p => by
    have h := IsFlowCut.apply_crossTime (hcross _ (mem_range_self (p, (0 : ℝ))))
    rw [m.flow_collar, add_zero] at h
    exact sub_eq_zero.1 h
  refine ⟨τ, fun p => ?_, Subset.antisymm (fun x hx => ?_) (range_subset_iff.2 hτf)⟩
  · exact ((hcut.contMDiffAt_crossTime H.isFlow (hcross _ (mem_range_self _))).2.comp p
      (m.isLocalDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const) p)).neg
  have hx' : f x = 3 / 2 := hx
  have hxr : x ∈ range m.collar := by
    refine m.mem_range_iff.2 ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with h | ⟨q, hq, h⟩
      · rw [(hval 0 x h).2] at hx'
        norm_num at hx'
      · have := (hmono x).ge_of_tendsto (hlim hq h) 0
        simp only [H.isFlow.map_zero, hx'] at this
        norm_num at this
    · rcases h with h | ⟨q, hq, h⟩
      · rw [(hval 3 x h).2] at hx'
        norm_num at hx'
      · have := (hmono x).le_of_tendsto (hlim hq h) 0
        simp only [H.isFlow.map_zero, hx'] at this
        norm_num at this
  obtain ⟨⟨p, s⟩, rfl⟩ := hxr
  refine ⟨p, congrArg (fun t => m.collar (p, t)) (hcut.eq_of_zero H.isFlow (x := m.collar (p, 0))
    ?_ ?_)⟩
  · simp only [m.flow_collar, add_zero, hτf p, sub_self]
  · simp only [m.flow_collar, add_zero, hx', sub_self]

omit hf hg hval

/-- Along the orbits the collar moves with the field. -/
theorem differential_collar_vertical (z : m.surface.carrier × ℝ) :
    differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) m.collar z
      ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) = H.field (m.collar z) := by
  obtain ⟨p, s⟩ := z
  have h1 := ((m.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp)
    (p, (0 : ℝ) + s)).hasMFDerivAt).comp (0 : ℝ)
    ((hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓡 2) p (0 : ℝ)).prodMk
      (hasMFDerivAt_iff_hasFDerivAt.2 ((hasDerivAt_id (0 : ℝ)).add_const s).hasFDerivAt))
  have h2 := H.isFlow.isIntegralCurve (m.collar (p, s)) 0
  have e : (fun t => H.flow t (m.collar (p, s))) = fun t : ℝ => m.collar (p, t + s) :=
    funext fun t => m.flow_collar p s t
  simp only [comp_def, id_eq] at h1
  rw [e] at h2
  have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)
  change differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) m.collar (p, (0 : ℝ) + s)
      ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ) • (1 : ℝ)) =
    (1 : ℝ) • H.field (m.collar (p, (0 : ℝ) + s)) at h3
  rwa [one_smul, one_smul, zero_add] at h3

variable {τ : m.surface.carrier → ℝ} (hτ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ τ)
include hτ

/-- The collar at a smooth time is a smoothly embedded surface. -/
theorem isSmoothEmbedding_graph :
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ fun p => m.collar (p, τ p) := by
  let T : (m.surface.carrier × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯
      (m.surface.carrier × ℝ) :=
    { toFun := fun z => (z.1, τ z.1 + z.2)
      invFun := fun z => (z.1, z.2 - τ z.1)
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      contMDiff_toFun := contMDiff_fst.prodMk ((hτ.comp contMDiff_fst).add contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_snd.sub (hτ.comp contMDiff_fst)) }
  have e : (fun p => (m.collar ∘ T) (p, 0)) = fun p => m.collar (p, τ p) :=
    funext fun p => congrArg (fun t => m.collar (p, t)) (add_zero (τ p))
  exact e ▸ isSmoothEmbedding_zeroLevel (m.isLocalDiffeomorph.comp T.isLocalDiffeomorph)
    (m.injective.comp T.injective)

/-- The collar at a smooth time carries the orientation of the surface, with the field in
front, to that of the manifold. -/
theorem preservesOrientation_normalFirstMap_graph (y : m.surface.carrier) :
    PreservesOrientation (normalFirstMap (𝓡 3) (𝓡 2) (fun p => m.collar (p, τ p)) y
      (H.field (m.collar (y, τ y)))).toLinearMap
      (prodOrientation realOrientation (m.surface.orientation.orient y))
      (M.orientation.orient (m.collar (y, τ y))) := by
  have hd : HasMFDerivAt (𝓡 2) (𝓡 3) (fun p => m.collar (p, τ p)) y
      ((differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) m.collar (y, τ y)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod
          (differential (𝓡 2) 𝓘(ℝ, ℝ) τ y))) :=
    ((m.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp) (y, τ y)).hasMFDerivAt).comp y
      ((hasMFDerivAt_id y).prodMk (hτ.mdifferentiable (by simp) y).hasMFDerivAt)
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have h := (preservesOrientation_shear_line_plane hE
    (differential (𝓡 2) 𝓘(ℝ, ℝ) τ y).toLinearMap (m.surface.orientation.orient y)).comp
    (m.preservesOrientation (y, τ y))
  convert h using 1
  refine LinearMap.ext fun z => ?_
  have e : ((z.2, z.1 + differential (𝓡 2) 𝓘(ℝ, ℝ) τ y z.2) : EuclideanSpace ℝ (Fin 2) × ℝ) =
      z.1 • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) +
        (z.2, differential (𝓡 2) 𝓘(ℝ, ℝ) τ y z.2) := by
    simp
  show z.1 • H.field (m.collar (y, τ y)) +
      differential (𝓡 2) (𝓡 3) (fun p => m.collar (p, τ p)) y z.2 =
    differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) m.collar (y, τ y)
      (z.2, z.1 + differential (𝓡 2) 𝓘(ℝ, ℝ) τ y z.2)
  rw [e, map_add, map_smul, differential_collar_vertical, differential, hd.mfderiv]
  rfl

end HeegaardFlow.MiddleSurface

end Canon

end
