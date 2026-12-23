import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.LevelSurface
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.OneManifoldCircle
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# A surface cut by a transversal function

Where two smooth functions on a 3-manifold have independent differentials they are two of three
coordinates. So their common zeros are a one-manifold, and the part of a regular zero level of the
first where the second is not negative is a surface with these common zeros as boundary.

## Main results

* `Canon.exists_regularPairChart`
* `Canon.hasArcs_pairZeros`, `Canon.hasArcs_pairZeros_inter`
* `Canon.isTopologicalManifoldWithBoundary_halfLevel`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h σ : N → ℝ}

/-- Where the differentials of two functions are independent, the functions are two coordinates
of a chart. -/
theorem exists_regularPairChart (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ)
    {x : N} (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, σ y)) x)) :
    ∃ e : OpenPartialHomeomorph N ((ℝ × ℝ) × ℝ),
      x ∈ e.source ∧ ∀ y ∈ e.source, (e y).1 = (h y, σ y) := by
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, σ y)) x
  obtain ⟨k, hk, hk0⟩ : ∃ k, D k = 0 ∧ k ≠ 0 := by
    by_contra! hall
    have := LinearMap.finrank_le_finrank_of_injective (f := D.toLinearMap)
      ((injective_iff_map_eq_zero _).2 hall)
    simp at this
  let ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ k
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hxc : x ∈ c.source := mem_chart_source _ x
  have hℓ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => ℓ (c y)) c.source :=
    ℓ.contMDiff.comp_contMDiffOn contMDiffOn_chart
  have hF : ContMDiffOn (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (fun y => ((h y, σ y), ℓ (c y))) c.source :=
    (hh.prodMk_space hσ).contMDiffOn.prodMk_space hℓ
  have hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, σ y)) x :=
    ((hh.prodMk_space hσ) x).mdifferentiableAt (by simp)
  have hr : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => ℓ (c y)) x ℓ := by
    have hc : HasMFDerivAt (𝓡 3) (𝓡 3) c x (ContinuousLinearMap.id ℝ _) := by
      have h₁ := (mdifferentiableAt_extChartAt (I := 𝓡 3) hxc).hasMFDerivAt
      rw [mfderiv_extChartAt_self] at h₁
      simpa [c] using h₁
    exact HasMFDerivAt.comp x (g := ℓ) ℓ.hasFDerivAt.hasMFDerivAt hc
  have hd : mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((h y, σ y), ℓ (c y))) x = D.prod ℓ :=
    (show HasMFDerivAt (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((h y, σ y), ℓ (c y))) x (D.prod ℓ) from
      ⟨hG.hasMFDerivAt.1.prodMk hr.1, hG.hasMFDerivAt.2.prodMk hr.2⟩).mfderiv
  have hsurj : Surjective (D.prod ℓ) := by
    rintro ⟨v, t⟩
    obtain ⟨u, rfl⟩ : ∃ u, D u = v := hs v
    refine ⟨u + ((t - ℓ u) / ℓ k) • k, Prod.ext (by simp [hk]) ?_⟩
    have : ℓ k ≠ 0 := by simpa [ℓ] using hk0
    show ℓ (u + ((t - ℓ u) / ℓ k) • k) = t
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ this, add_sub_cancel]
  have hbij : Bijective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ)
      (fun y => ((h y, σ y), ℓ (c y))) x) := by
    rw [hd]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D.prod ℓ).toLinearMap) (by simp)).2 hsurj, hsurj⟩
  obtain ⟨Φ, hxΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv c.open_source hF hxc hbij
  exact ⟨Φ.toOpenPartialHomeomorph, hxΦ, fun y hy => congrArg Prod.fst (hΦ hy).symm⟩

/-- In an open set the common zeros of two functions with independent differentials form a
one-manifold. -/
theorem hasArcs_pairZeros_inter (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ) {V : Set N} (hV : IsOpen V)
    (hreg : ∀ x ∈ V, h x = 0 → σ x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, σ y)) x)) :
    HasArcs {x | x ∈ V ∧ h x = 0 ∧ σ x = 0} := fun ⟨x, hxV, hx⟩ => by
  obtain ⟨e₀, hxe₀, he₀⟩ := exists_regularPairChart hh hσ (hreg x hxV hx.1 hx.2)
  set e := e₀.restrOpen V hV
  have hxe : x ∈ e.source := ⟨hxe₀, hxV⟩
  have he : ∀ y ∈ e.source, (e y).1 = (h y, σ y) := fun y hy => he₀ y hy.1
  have he0 : e x = ((0, 0), (e x).2) := Prod.ext ((he x hxe).trans (Prod.ext hx.1 hx.2)) rfl
  have hT : IsOpen {t : ℝ | ((0, 0), t) ∈ e.target} := e.open_target.preimage (by fun_prop)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hT (e x).2
    (show ((0, 0), (e x).2) ∈ e.target from he0 ▸ e.map_source hxe)
  set B := OpenPartialHomeomorph.univBall (e x).2 r
  have hBt : B.target = Metric.ball (e x).2 r := OpenPartialHomeomorph.univBall_target _ hr
  have hBs : B.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hBm : ∀ t, B t ∈ Metric.ball (e x).2 r := fun t => hBt ▸ B.map_source (hBs ▸ mem_univ t)
  have hTt : ∀ t, ((0, 0), B t) ∈ e.target := fun t => hball (hBm t)
  have hz : ∀ t, e.symm ((0, 0), B t) ∈ V ∧
      h (e.symm ((0, 0), B t)) = 0 ∧ σ (e.symm ((0, 0), B t)) = 0 := fun t =>
    ⟨(e.map_target (hTt t)).2,
      Prod.ext_iff.1 ((he _ (e.map_target (hTt t))).symm.trans (by rw [e.right_inv (hTt t)]))⟩
  refine ⟨fun t => ⟨e.symm ((0, 0), B t), hz t⟩, ?_, ?_⟩
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ (fun t t' ht => ?_) fun U hU => ?_
    · refine Continuous.subtype_mk (e.continuousOn_symm.comp_continuous ?_ hTt) _
      exact continuous_const.prodMk (OpenPartialHomeomorph.continuous_univBall _ _)
    · have h₁ := congrArg Prod.snd (e.symm.injOn (hTt t) (hTt t') (congrArg Subtype.val ht))
      exact B.injOn (hBs ▸ mem_univ t) (hBs ▸ mem_univ t') h₁
    · have hBU : IsOpen (B '' U) := B.isOpen_image_of_subset_source hU (hBs ▸ subset_univ U)
      convert (e.isOpen_inter_preimage (isOpen_univ.prod hBU)).preimage continuous_subtype_val
      ext ⟨y, hy⟩
      constructor
      · rintro ⟨t, ht, he'⟩
        obtain rfl : e.symm ((0, 0), B t) = y := congrArg Subtype.val he'
        exact ⟨e.map_target (hTt t), mem_univ _, t, ht, by rw [e.right_inv (hTt t)]⟩
      · rintro ⟨hye, -, t, ht, hBt'⟩
        refine ⟨t, ht, Subtype.ext ?_⟩
        show e.symm ((0, 0), B t) = y
        rw [hBt', show ((0, 0), (e y).2) = e y from
          Prod.ext ((he y hye).trans (Prod.ext hy.2.1 hy.2.2)).symm rfl, e.left_inv hye]
  · refine ⟨0, Subtype.ext ?_⟩
    show e.symm ((0, 0), B 0) = x
    rw [OpenPartialHomeomorph.univBall_apply_zero, ← he0, e.left_inv hxe]

/-- The common zeros of two functions with independent differentials there form a one-manifold. -/
theorem hasArcs_pairZeros (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ)
    (hreg : ∀ x, h x = 0 → σ x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, σ y)) x)) :
    HasArcs {x | h x = 0 ∧ σ x = 0} := by
  have := hasArcs_pairZeros_inter hh hσ isOpen_univ fun x _ => hreg x
  rwa [show {x | h x = 0 ∧ σ x = 0} = {x | x ∈ univ ∧ h x = 0 ∧ σ x = 0} by ext; simp]

/-- Near a common zero the part of the level where the second function is not negative has a
chart to the half-plane that sends the zero to the edge of the half-plane. -/
private theorem exists_halfChart (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ) {x : {x | h x = 0 ∧ 0 ≤ σ x}} (hx : σ x = 0)
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, σ y)) x.1)) :
    ∃ c : OpenPartialHomeomorph {x | h x = 0 ∧ 0 ≤ σ x} (EuclideanHalfSpace 2),
      x ∈ c.source ∧ (c x).val 0 = 0 := by
  classical
  obtain ⟨e, hxe, he⟩ := exists_regularPairChart hh hσ hs
  let f : {x | h x = 0 ∧ 0 ≤ σ x} → EuclideanHalfSpace 2 := fun y =>
    ⟨!₂[σ y, (e y.1).2], by simpa using y.2.2⟩
  let P : EuclideanHalfSpace 2 → (ℝ × ℝ) × ℝ := fun p => ((0, p.val 0), p.val 1)
  have hP : Continuous P := by fun_prop
  have hPmem : ∀ p, P p ∈ e.target → h (e.symm (P p)) = 0 ∧ σ (e.symm (P p)) = p.val 0 :=
    fun p hp => Prod.ext_iff.1 ((he _ (e.map_target hp)).symm.trans (by rw [e.right_inv hp]))
  let g : EuclideanHalfSpace 2 → {x | h x = 0 ∧ 0 ≤ σ x} := fun p =>
    if hp : P p ∈ e.target then ⟨e.symm (P p), (hPmem p hp).1, (hPmem p hp).2 ▸ p.2⟩ else x
  have hPf : ∀ y : {x | h x = 0 ∧ 0 ≤ σ x}, y.1 ∈ e.source → P (f y) = e y := fun y hy =>
    Prod.ext ((Prod.ext y.2.1.symm (by simp [f]) : ((0 : ℝ), (f y).val 0) = (h y, σ y)).trans
      (he y hy).symm) (by simp [P, f])
  let q : OpenPartialHomeomorph {x | h x = 0 ∧ 0 ≤ σ x} (EuclideanHalfSpace 2) :=
    { toFun := f
      invFun := g
      source := Subtype.val ⁻¹' e.source
      target := P ⁻¹' e.target
      map_source' := fun y hy => ?_
      map_target' := fun p hp => ?_
      left_inv' := fun y hy => ?_
      right_inv' := fun p hp => ?_
      open_source := e.open_source.preimage continuous_subtype_val
      open_target := e.open_target.preimage hP
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }
  · exact ⟨q, hxe, by simpa [q, f] using hx⟩
  · show P (f y) ∈ e.target
    rw [hPf y hy]
    exact e.map_source hy
  · show (g p).1 ∈ e.source
    simp only [g, dif_pos (show P p ∈ e.target from hp)]
    exact e.map_target hp
  · have hm : P (f y) ∈ e.target := hPf y hy ▸ e.map_source hy
    refine Subtype.ext ?_
    simp only [g, dif_pos hm]
    rw [hPf y hy, e.left_inv hy]
  · refine Subtype.ext ?_
    simp only [g, dif_pos (show P p ∈ e.target from hp), f]
    ext i
    fin_cases i
    · simpa using (hPmem p hp).2
    · simp [e.right_inv hp, P]
  · refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    refine ((PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_))
    fin_cases i
    · exact (hσ.continuous.comp continuous_subtype_val).continuousOn
    · exact continuous_snd.comp_continuousOn
        (e.continuousOn.comp continuous_subtype_val.continuousOn fun y hy => hy)
  · refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    refine (e.continuousOn_symm.comp hP.continuousOn fun p hp => hp).congr fun p hp => ?_
    simp only [comp_apply, g, dif_pos (show P p ∈ e.target from hp)]

/-- The points of the level where the second function is positive are interior. -/
private theorem mem_manifoldInterior_halfLevel (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hσ : Continuous σ) (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    {x : {x | h x = 0 ∧ 0 ≤ σ x}} (hx : 0 < σ x) :
    x ∈ manifoldInterior 2 {x | h x = 0 ∧ 0 ≤ σ x} := by
  classical
  let j : {x | h x = 0 ∧ 0 ≤ σ x} → {x | h x = 0} := fun y => ⟨y.1, y.2.1⟩
  let g : {x | h x = 0} → {x | h x = 0 ∧ 0 ≤ σ x} := fun y =>
    if hy : 0 ≤ σ y then ⟨y.1, y.2, hy⟩ else x
  let c : OpenPartialHomeomorph {x | h x = 0 ∧ 0 ≤ σ x} {x | h x = 0} :=
    { toFun := j
      invFun := g
      source := {y | 0 < σ y}
      target := {y | 0 < σ y}
      map_source' := fun y hy => hy
      map_target' := fun y (hy : 0 < σ y) => by simpa [g, hy.le] using hy
      left_inv' := fun y _ => Subtype.ext (by simp [g, j, y.2.2])
      right_inv' := fun y (hy : 0 < σ y) => Subtype.ext (by simp [g, j, hy.le])
      open_source := isOpen_lt continuous_const (hσ.comp continuous_subtype_val)
      open_target := isOpen_lt continuous_const (hσ.comp continuous_subtype_val)
      continuousOn_toFun := (continuous_subtype_val.subtype_mk _).continuousOn
      continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2 <| by
        refine continuous_subtype_val.continuousOn.congr fun y hy => ?_
        simp [g, (show 0 < σ y.1 from hy).le] }
  refine (OpenPartialHomeomorph.mem_manifoldInterior_iff c (show x ∈ c.source from hx)).2 ?_
  have := manifoldBoundary_eq_empty_iff.1 (Chartwise.manifoldBoundary_zeros_eq_empty hh hreg)
  exact this ▸ mem_univ _

/-- The part of a regular level where a transversal function is not negative is a surface with
boundary, the zeros of that function. -/
theorem isTopologicalManifoldWithBoundary_halfLevel [T2Space N] [SigmaCompactSpace N]
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (htr : ∀ x, h x = 0 → σ x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, σ y)) x)) :
    IsTopologicalManifoldWithBoundary 2 {x | h x = 0 ∧ 0 ≤ σ x} ∧
      manifoldBoundary 2 {x | h x = 0 ∧ 0 ≤ σ x} =
        {x : {x | h x = 0 ∧ 0 ≤ σ x} | σ x = 0} := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hint : ∀ x : {x | h x = 0 ∧ 0 ≤ σ x}, σ x ≠ 0 → x ∈ manifoldInterior 2 _ := fun x hx =>
    mem_manifoldInterior_halfLevel hh hσ.continuous hreg (x.2.2.lt_of_ne' hx)
  have hM : IsTopologicalManifoldWithBoundary 2 {x | h x = 0 ∧ 0 ≤ σ x} := by
    refine ⟨inferInstance, inferInstance, fun x => ?_⟩
    by_cases hx : σ x = 0
    · exact (exists_halfChart hh hσ hx (htr x x.2.1 hx)).imp fun c hc => hc.1
    · exact exists_halfSpace_chart_of_mem_manifoldInterior (hint x hx)
  refine ⟨hM, ext fun x => ⟨fun hx => by_contra fun hx' => hx (hint x hx'), fun hx => ?_⟩⟩
  exact hM.mem_manifoldBoundary_iff.2 (exists_halfChart hh hσ hx (htr x x.2.1 hx))

end Canon
