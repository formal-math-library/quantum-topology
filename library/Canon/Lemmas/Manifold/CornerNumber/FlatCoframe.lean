/-
Fields with constant components in a coframe, and fields along a map.
-/
import Canon.Lemmas.Manifold.CornerNumber.Coframes
import Canon.Lemmas.Manifold.CornerNumber.FlatPart

/-!
# Flat coframes and parallel fields

For the coframes of a cobordism with a tube, near the boundary and along the tube, a connection is
flat in the coframe exactly if it makes the trivialisation parallel.

## Main results

* `Manifold.isFlatAt_iff`: the comparison with fields along a map.
* `Manifold.TubedCobordism.isFlatAt_iff_over_space`, `isFlatAt_iff_over_end`,
  `isFlatAt_iff_along_tube`: the three parts of the boundary.
-/

open Set Filter Module Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

section Flat

variable {V : Type} [TopologicalSpace V]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 3))) V]
  [IsManifold boundingCorners ∞ V]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {cov : CovariantDerivative boundingCorners BoundingModel
    (fun x : V => TangentSpace boundingCorners x)}

/-- A connection is flat in a coframe at the image of a point under a local homeomorphism exactly if
it makes the corresponding fields along the map parallel there. -/
theorem isFlatAt_iff {E H N F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    {g : N → V} {X : F → (q : N) → TangentSpace I q} {p : N} (hg : map g (𝓝 p) = 𝓝 (g p))
    {Φ : V → BoundingModel →L[ℝ] P} (hΦ : ∀ᶠ q in 𝓝 p, (Φ (g q)).IsInvertible) (L : F ≃ P)
    (hX : ∀ v, ∀ᶠ q in 𝓝 p, Φ (g q) (mfderiv I boundingCorners g q (X v q)) = L v) :
    IsFlatAt cov Φ (g p) ↔ IsParallelAlong I cov g {p} X := by
  refine ⟨fun h q hq v s hs => ?_, fun h c s hs => h p rfl (L.symm c) s ?_⟩
  · subst hq
    refine h (L v) s ?_
    rw [← hg, eventually_map]
    filter_upwards [hs, hX v] with q h1 h2
    rw [h1, h2]
  · rw [← hg, eventually_map] at hs
    filter_upwards [hs, hΦ, hX (L.symm c)] with q h1 h2 h3
    exact h2.injective (h1.trans ((h3.trans (L.apply_symm_apply c)).symm))

/-- Parallel fields, point by point. -/
theorem isParallelAlong_iff {E H N F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    {g : N → V} {A : Set N} {X : F → (q : N) → TangentSpace I q} :
    IsParallelAlong I cov g A X ↔ ∀ p ∈ A, IsParallelAlong I cov g {p} X :=
  ⟨fun h _ hp _ hq => h _ (mem_singleton_iff.1 hq ▸ hp), fun h p hp => h p hp p rfl⟩

end Flat

/-- The differential of a map on a product after a map of the second factor. -/
theorem mfderiv_comp_map_snd {E₁ E₂ E₃ E : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H₁ H₂ H₃ H : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
    [TopologicalSpace H] {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    {I₃ : ModelWithCorners ℝ E₃ H₃} {I : ModelWithCorners ℝ E H}
    {L N N' V : Type*} [TopologicalSpace L] [ChartedSpace H₁ L] [TopologicalSpace N]
    [ChartedSpace H₂ N] [TopologicalSpace N'] [ChartedSpace H₃ N'] [TopologicalSpace V]
    [ChartedSpace H V] {G : L × N' → V} {k : N → N'} {p : L × N}
    (hG : MDifferentiableAt (I₁.prod I₃) I G (p.1, k p.2)) (hk : MDifferentiableAt I₂ I₃ k p.2)
    (u : E₁) (v : E₂) :
    mfderiv (I₁.prod I₂) I (fun p : L × N => G (p.1, k p.2)) p (show E₁ × E₂ from (u, v)) =
      mfderiv (I₁.prod I₃) I G (p.1, k p.2)
        (show E₁ × E₃ from (u, show E₃ from mfderiv I₂ I₃ k p.2 v)) := by
  have h1 : HasMFDerivAt (I₁.prod I₂) (I₁.prod I₃) (Prod.map id k : L × N → L × N') p _ :=
    HasMFDerivAt.prodMap (hasMFDerivAt_id p.1) hk.hasMFDerivAt
  have h2 := HasMFDerivAt.comp p (g := G) (f := (Prod.map id k : L × N → L × N'))
    hG.hasMFDerivAt h1
  refine (DFunLike.congr_fun h2.mfderiv _).trans ?_
  rw [mfderiv_id]
  rfl

/-- Neighbourhoods under a map of the second factor of a product. -/
theorem map_nhds_map_snd {L N N' V : Type*} [TopologicalSpace L] [TopologicalSpace N]
    [TopologicalSpace N'] [TopologicalSpace V] {G : L × N' → V} {k : N → N'} {p : L × N}
    (hG : map G (𝓝 (p.1, k p.2)) = 𝓝 (G (p.1, k p.2))) (hk : map k (𝓝 p.2) = 𝓝 (k p.2)) :
    map (fun q : L × N => G (q.1, k q.2)) (𝓝 p) = 𝓝 (G (p.1, k p.2)) := by
  have h : 𝓝 (p.1, k p.2) = map (Prod.map id k) (𝓝 p) := by
    rw [nhds_prod_eq, ← hk, show 𝓝 p = 𝓝 p.1 ×ˢ 𝓝 p.2 from nhds_prod_eq, ← prod_map_map_eq',
      map_id]
  rw [← hG, h, map_map]
  rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M} {e : EuclideanSpace ℝ (Fin 3) → M} {r a : ℝ}
  {σ : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {τ τ' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {h : (p : EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

namespace TubedCobordism

variable (W : TubedCobordism o e r) {cov : CovariantDerivative boundingCorners BoundingModel
    (fun x : W.cobordism.carrier => TangentSpace boundingCorners x)}
  {Φ : W.cobordism.carrier → BoundingModel →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)}

/-- Over the ball `B³` the coframe is flat if the translations are parallel. -/
theorem isFlatAt_iff_over_space
    (hσ : ∀ x, ‖x‖ < 1 / a → ∀ v, σ (W.space x) v = mfderiv (𝓡 3) (𝓡 3) W.space x v)
    (hΦi : ∀ p, (Φ (W.cobordism.collar p)).IsInvertible)
    (hΦ : ∀ p, (Φ (W.cobordism.collar p)).comp (show BoundingModel →L[ℝ] BoundingModel from
      mfderiv boundingCorners boundingCorners W.cobordism.collar p) = endsCoframe σ τ' p)
    {t : EuclideanHalfSpace 1} {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ < 1 / a) :
    IsFlatAt cov Φ (W.cobordism.collar (t, Sum.inl (W.space x))) ↔
      IsParallelAlong boundingCorners cov
        (fun p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 3) =>
          W.cobordism.collar (p.1, Sum.inl (W.space p.2))) {(t, x)}
        (fun (v : ℝ × EuclideanSpace ℝ (Fin 3)) _ => (EuclideanSpace.single 0 v.1, v.2)) := by
  have hk (x : EuclideanSpace ℝ (Fin 3)) : HasMFDerivAt (𝓡 3) (𝓡 3)
      (fun x => (Sum.inl (W.space x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ M)) x
      (mfderiv (𝓡 3) (𝓡 3) W.space x) := hasMFDerivAt_inl.comp x
    ((W.isLocalDiffeomorph_space x).mdifferentiableAt (by simp)).hasMFDerivAt
  refine isFlatAt_iff (p := (t, x)) (map_nhds_map_snd (p := (t, x))
    (k := fun x => (Sum.inl (W.space x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ M))
    (W.cobordism.isLocalDiffeomorph_collar.isLocalHomeomorph.map_nhds_eq _) ?_)
    (Eventually.of_forall fun q => hΦi _) (Equiv.refl _) fun c => ?_
  · rw [nhds_inl, ← W.isLocalDiffeomorph_space.isLocalHomeomorph.map_nhds_eq, map_map]
    rfl
  · filter_upwards [(isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
      (show ‖(t, x).2‖ < 1 / a from hx)] with q hq
    rw [mfderiv_comp_map_snd ((W.cobordism.isLocalDiffeomorph_collar _).mdifferentiableAt (by simp))
      (hk q.2).mdifferentiableAt]
    refine (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => Φ (W.cobordism.collar _)
      (mfderiv boundingCorners boundingCorners W.cobordism.collar (q.1, Sum.inl (W.space q.2))
        ((EuclideanSpace.single 0 c.1, v) : BoundingModel)))
      ((DFunLike.congr_fun (hk q.2).mfderiv c.2).trans (hσ q.2 hq c.2).symm)).trans ?_
    exact (DFunLike.congr_fun (hΦ (q.1, Sum.inl (W.space q.2))) _).trans
      (endsCoframe_inl σ τ' q.1 _ c.1 c.2)

/-- Over `B_M` the coframe is flat if the trivialisation by the framing is parallel. -/
theorem isFlatAt_iff_over_end (he : IsClosed (e '' closedBall 0 a))
    (hτ : ∀ q ∉ e '' closedBall 0 a, τ' q = τ q)
    (hΦi : ∀ p, (Φ (W.cobordism.collar p)).IsInvertible)
    (hΦ : ∀ p, (Φ (W.cobordism.collar p)).comp (show BoundingModel →L[ℝ] BoundingModel from
      mfderiv boundingCorners boundingCorners W.cobordism.collar p) = endsCoframe σ τ' p)
    {t : EuclideanHalfSpace 1} {q : M} (hq : q ∉ e '' closedBall 0 a) :
    IsFlatAt cov Φ (W.cobordism.collar (t, Sum.inr q)) ↔
      IsParallelAlong boundingCorners cov
        (fun p : EuclideanHalfSpace 1 × M => W.cobordism.collar (p.1, Sum.inr p.2)) {(t, q)}
        (fun (v : ℝ × EuclideanSpace ℝ (Fin 3)) p => (EuclideanSpace.single 0 v.1, τ p.2 v.2)) := by
  refine isFlatAt_iff (p := (t, q)) (map_nhds_map_snd (p := (t, q)) (k := Sum.inr)
    (W.cobordism.isLocalDiffeomorph_collar.isLocalHomeomorph.map_nhds_eq _) (nhds_inr q).symm)
    (Eventually.of_forall fun q => hΦi _) ((Equiv.neg ℝ).prodCongr (Equiv.refl _)) fun c => ?_
  filter_upwards [(he.isOpen_compl.preimage continuous_snd).mem_nhds
    (show (t, q).2 ∈ (e '' closedBall 0 a)ᶜ from hq)] with p hp
  refine (congrArg (Φ (W.cobordism.collar (p.1, Sum.inr p.2))) (mfderiv_comp_map_snd (I₂ := 𝓡 3)
    ((W.cobordism.isLocalDiffeomorph_collar _).mdifferentiableAt (by simp))
    hasMFDerivAt_inr.mdifferentiableAt (EuclideanSpace.single 0 c.1) (τ p.2 c.2))).trans ?_
  refine (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => Φ (W.cobordism.collar _)
    (mfderiv boundingCorners boundingCorners W.cobordism.collar (p.1, Sum.inr p.2)
      ((EuclideanSpace.single 0 c.1, v) : BoundingModel)))
    ((DFunLike.congr_fun hasMFDerivAt_inr.mfderiv _).trans
      (congrArg (fun f => f c.2) (hτ p.2 hp).symm))).trans ?_
  refine (DFunLike.congr_fun (hΦ (p.1, Sum.inr p.2)) _).trans ?_
  have h := endsCoframe_inr σ τ' p.1 p.2 (-c.1) c.2
  rwa [neg_neg] at h

/-- Along the tube the coframe is flat if the translations are parallel. -/
theorem isFlatAt_iff_along_tube (ha : 0 < a) (hr : 0 < r)
    (hh : ∀ w, a < ‖w‖ → ∀ v, h w v = fderiv ℝ (EuclideanGeometry.inversion 0 1)
      (EuclideanGeometry.inversion 0 1 w) v)
    (hΦi : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ ball (0 : EuclideanSpace ℝ (Fin 3)) r,
      (Φ (W.tube p)).IsInvertible)
    (hΦ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ ball (0 : EuclideanSpace ℝ (Fin 3)) r, (Φ (W.tube p)).comp
      (show ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] BoundingModel from
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) boundingCorners W.tube p) = neckCoframe h p)
    {t : ℝ} (ht : t ∈ Ioo 0 1) {x : EuclideanSpace ℝ (Fin 3)} (hxr : 1 / r < ‖x‖)
    (hxa : ‖x‖ < 1 / a) :
    IsFlatAt cov Φ (W.tube (t, EuclideanGeometry.inversion 0 1 x)) ↔
      IsParallelAlong (𝓘(ℝ, ℝ).prod (𝓡 3)) cov
        (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => W.tube (p.1, EuclideanGeometry.inversion 0 1 p.2))
        {(t, x)} (fun (v : ℝ × EuclideanSpace ℝ (Fin 3)) _ => v) := by
  have hnorm (x : EuclideanSpace ℝ (Fin 3)) : ‖EuclideanGeometry.inversion 0 1 x‖ = 1 / ‖x‖ := by
    simpa using EuclideanGeometry.dist_inversion_center (0 : EuclideanSpace ℝ (Fin 3)) x 1
  have hinv (x : EuclideanSpace ℝ (Fin 3)) :
      EuclideanGeometry.inversion 0 1 (EuclideanGeometry.inversion 0 1 x) = x :=
    EuclideanGeometry.inversion_inversion _ one_ne_zero x
  have hdiff {y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0) : DifferentiableAt ℝ
      (EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1) y :=
    (EuclideanGeometry.hasFDerivAt_inversion hy).differentiableAt
  have hmem : {q : ℝ × EuclideanSpace ℝ (Fin 3) | q.1 ∈ Ioo 0 1 ∧ ‖q.2‖ ∈ Ioo (1 / r) (1 / a)} ∈
      𝓝 (t, x) := ((isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_Ioo.preimage (continuous_norm.comp continuous_snd))).mem_nhds ⟨ht, hxr, hxa⟩
  -- the points of this set go to the part of the tube in question
  have hin (q : ℝ × EuclideanSpace ℝ (Fin 3)) (hq : q.1 ∈ Ioo 0 1 ∧ ‖q.2‖ ∈ Ioo (1 / r) (1 / a)) :
      q.2 ≠ 0 ∧ a < ‖EuclideanGeometry.inversion 0 1 q.2‖ ∧
        (q.1, EuclideanGeometry.inversion 0 1 q.2) ∈ Ioo (0 : ℝ) 1 ×ˢ ball 0 r := by
    have h0 : 0 < ‖q.2‖ := (one_div_pos.2 hr).trans hq.2.1
    refine ⟨norm_pos_iff.1 h0, ?_, hq.1, ?_⟩
    · rw [hnorm]
      exact (lt_one_div ha h0).2 hq.2.2
    · rw [mem_ball_zero_iff, hnorm]
      exact (one_div_lt h0 hr).2 hq.2.1
  have hx0 : x ≠ 0 := (hin (t, x) ⟨ht, hxr, hxa⟩).1
  have hx0' : EuclideanGeometry.inversion 0 1 x ≠ 0 := by
    rw [Ne, EuclideanGeometry.inversion_eq_center one_ne_zero]
    exact hx0
  have hmap : map (EuclideanGeometry.inversion 0 1) (𝓝 x) =
      𝓝 (EuclideanGeometry.inversion 0 1 x) := by
    refine le_antisymm (hdiff hx0).continuousAt ?_
    have h1 := map_mono (m := EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (hdiff hx0').continuousAt
    rwa [map_map, hinv, show EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 ∘
      EuclideanGeometry.inversion 0 1 = id from funext hinv, map_id] at h1
  refine isFlatAt_iff (p := (t, x)) (map_nhds_map_snd (p := (t, x))
    (W.isLocalDiffeomorphOn_tube.isLocalHomeomorphOn.map_nhds_eq
      (hin (t, x) ⟨ht, hxr, hxa⟩).2.2) hmap) ?_ (Equiv.refl _) fun c => ?_
  · filter_upwards [hmem] with q hq
    exact hΦi _ (hin q hq).2.2
  · filter_upwards [hmem] with q hq
    obtain ⟨h0, h1, h2⟩ := hin q hq
    have hd := (hdiff h0).hasFDerivAt.hasMFDerivAt
    refine (congrArg (Φ (W.tube (q.1, EuclideanGeometry.inversion 0 1 q.2)))
      (mfderiv_comp_map_snd (I₂ := 𝓡 3) (I₃ := 𝓡 3)
        ((W.isLocalDiffeomorphOn_tube ⟨_, h2⟩).mdifferentiableAt (by simp)) hd.mdifferentiableAt
        c.1 c.2)).trans ?_
    have h3 : mfderiv (𝓡 3) (𝓡 3) (EuclideanGeometry.inversion 0 1) q.2 c.2 =
        h (EuclideanGeometry.inversion 0 1 q.2) c.2 := by
      rw [hh _ h1, hinv]
      exact DFunLike.congr_fun (hd.mfderiv.trans (hdiff h0).hasFDerivAt.fderiv.symm) c.2
    refine (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => Φ (W.tube _)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) boundingCorners W.tube
        (q.1, EuclideanGeometry.inversion 0 1 q.2) (c.1, v))) h3).trans ?_
    exact (DFunLike.congr_fun (hΦ _ h2) _).trans
      (Prod.ext rfl (framingCoframe_apply h (EuclideanGeometry.inversion 0 1 q.2) c.2))

end TubedCobordism

end Manifold

end
