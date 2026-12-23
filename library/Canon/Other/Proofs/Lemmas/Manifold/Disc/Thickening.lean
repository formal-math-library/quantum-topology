import Canon.Other.Proofs.Lemmas.Knot.TubularNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.Open.Immersion
import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.Skein.SpaceWindow
import Canon.Other.Proofs.Skein.SkeinModule

/-!
# Thickening an embedded disc in space

A smooth map of the plane into space that is injective and immersive on the closed unit disc
extends, along its unit normal direction, to an orientation preserving embedding of space whose
horizontal plane is sent onto the image of the open disc.
-/

noncomputable section

open Set Filter Topology Metric Module
open scoped Manifold ContDiff

namespace Canon.DiscThickening

/-- Space as the product of its horizontal plane and the vertical line. -/
def splitting : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (!₂[x 0, x 1], x 2)
      invFun := fun p => !₂[p.1 0, p.1 1, p.2]
      map_add' := fun x y => by ext i <;> first | (fin_cases i <;> simp) | simp
      map_smul' := fun c x => by ext i <;> first | (fin_cases i <;> simp) | simp
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun p => by
        refine Prod.ext ?_ (by simp)
        ext i; fin_cases i <;> simp }

/-- The cross product of the two partial derivatives of a map of the plane into space. -/
def normalField (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  normalVector (fderiv ℝ f w (EuclideanSpace.single 0 1))
    (fderiv ℝ f w (EuclideanSpace.single 1 1))

/-- The thickening `(w, s) ↦ f w + s (∂₀ f w × ∂₁ f w)`. -/
def thicken (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  f p.1 + p.2 • normalField f p.1

variable {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}

/-- The normal field of a smooth map is smooth. -/
theorem contDiff_normalField (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (normalField f) := by
  have h := fun v => contDiff_euclidean.1
    ((hf.fderiv_right (m := ∞) le_rfl).clm_apply (contDiff_const (c := v)))
  have ha := h (EuclideanSpace.single 0 1)
  have hb := h (EuclideanSpace.single 1 1)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [normalField, normalVector, cross_apply]
  · exact ((ha 1).mul (hb 2)).sub ((ha 2).mul (hb 1))
  · exact ((ha 2).mul (hb 0)).sub ((ha 0).mul (hb 2))
  · exact ((ha 0).mul (hb 1)).sub ((ha 1).mul (hb 0))

/-- The thickening of a smooth map is smooth. -/
theorem contDiff_thicken (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (thicken f) :=
  (hf.comp contDiff_fst).add (contDiff_snd.smul ((contDiff_normalField hf).comp contDiff_fst))

/-- On the horizontal plane the derivative of the thickening is that of the map and the normal. -/
theorem fderiv_thicken (hf : ContDiff ℝ ∞ f) (w v : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    fderiv ℝ (thicken f) (w, 0) (v, s) = fderiv ℝ f w v + s • normalField f w := by
  have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => f p.1)
      ((fderiv ℝ f w).comp (ContinuousLinearMap.fst ℝ _ ℝ)) (w, 0) :=
    HasFDerivAt.comp (w, (0 : ℝ)) (hf.differentiable (by simp) w).hasFDerivAt hasFDerivAt_fst
  have h2 := HasFDerivAt.smul (hasFDerivAt_snd (𝕜 := ℝ) (p := (w, (0 : ℝ))))
    (HasFDerivAt.comp (w, (0 : ℝ))
      ((contDiff_normalField hf).differentiable (by simp) w).hasFDerivAt hasFDerivAt_fst)
  have h := (h1.add h2).fderiv
  rw [show thicken f = fun p => f p.1 + p.2 • normalField f p.1 from rfl]
  rw [show (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => f p.1 + p.2 • normalField f p.1) =
    (fun p => f p.1) + (fun p => p.2 • (normalField f ∘ Prod.fst) p) from rfl]
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
    L (v, s)) h).trans ?_
  simp

/-- Where a map of the plane is immersive, its partial derivatives and its normal are
independent. -/
theorem frame_normalField {w : EuclideanSpace ℝ (Fin 2)}
    (himm : Function.Injective (fderiv ℝ f w)) {a b c : ℝ}
    (h : a • fderiv ℝ f w (EuclideanSpace.single 0 1) + b • fderiv ℝ f w
      (EuclideanSpace.single 1 1) +
      c • normalField f w = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  refine frame_independent ?_ ?_ h
  · intro e
    simpa using himm (e.trans (map_zero _).symm)
  · intro k e
    have := himm (e.trans ((fderiv ℝ f w).map_smul k _).symm)
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) this

/-- The thickening of a map that is injective and immersive on a compact set, and carries it into
an open set, embeds an open neighbourhood of that set into the open set. -/
theorem exists_isOpen_injOn_thicken (hf : ContDiff ℝ ∞ f) {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsCompact K) (hinj : InjOn f K) (himm : ∀ w ∈ K, Function.Injective (fderiv ℝ f w))
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hfU : MapsTo f K U) :
    ∃ O : Set (EuclideanSpace ℝ (Fin 2) × ℝ), IsOpen O ∧ K ×ˢ {0} ⊆ O ∧ InjOn (thicken f) O ∧
      (∀ p ∈ O, Function.Bijective (fderiv ℝ (thicken f) p)) ∧ MapsTo (thicken f) O U := by
  set G := thicken f with hG
  have hGs := contDiff_thicken hf
  set C : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := K ×ˢ {0} with hC
  have hbij : ∀ p ∈ C, Function.Bijective (fderiv ℝ G p) := by
    rintro ⟨w, s⟩ ⟨hw, rfl⟩
    have hi : Function.Injective (fderiv ℝ G (w, 0)) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have e : v.1 = v.1 0 • EuclideanSpace.single 0 1 + v.1 1 • EuclideanSpace.single 1 1 := by
        ext i; fin_cases i <;> simp
      rw [← Prod.mk.eta (p := v), hG, fderiv_thicken hf, e, map_add, map_smul, map_smul] at hv
      obtain ⟨a0, a1, a2⟩ := frame_normalField (himm w hw) hv
      refine Prod.ext ?_ a2
      rw [e, a0, a1]; simp
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
      (f := (fderiv ℝ G (w, 0)).toLinearMap)).1 hi⟩
  have hloc : ∀ p ∈ C, ∃ u ∈ 𝓝 p, InjOn G u := fun p hp => by
    let e := (LinearEquiv.ofBijective (fderiv ℝ G p).toLinearMap
      (hbij p hp)).toContinuousLinearEquiv
    have he : HasStrictFDerivAt G (e : _ →L[ℝ] EuclideanSpace ℝ (Fin 3)) p := by
      refine (hGs.contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv ?_
      ext v <;> rfl
    exact ⟨_, (he.toOpenPartialHomeomorph G).open_source.mem_nhds
      he.mem_toOpenPartialHomeomorph_source, (he.toOpenPartialHomeomorph G).injOn⟩
  have hinjC : InjOn G C := by
    rintro ⟨w, s⟩ ⟨hw, rfl⟩ ⟨w', s'⟩ ⟨hw', rfl⟩ h
    simp only [hG, thicken, zero_smul, add_zero] at h
    exact Prod.ext (hinj hw hw' h) rfl
  obtain ⟨W, hW, hCW, hWinj⟩ := hinjC.exists_isOpen_superset (hK.prod isCompact_singleton)
    (fun p _ => hGs.continuous.continuousAt) hloc
  have hopen : IsOpen {p | Function.Bijective (fderiv ℝ G p)} := by
    suffices e : {p | Function.Bijective (fderiv ℝ G p)} =
        fderiv ℝ G ⁻¹' range ContinuousLinearEquiv.toContinuousLinearMap from
      e ▸ ContinuousLinearEquiv.isOpen.preimage (hGs.continuous_fderiv (by simp))
    ext p
    refine ⟨fun h => ⟨(LinearEquiv.ofBijective (fderiv ℝ G p).toLinearMap
      h).toContinuousLinearEquiv, ?_⟩, ?_⟩
    · ext v <;> rfl
    · rintro ⟨e, he⟩
      rw [mem_ofPred_eq, ← he]
      exact e.bijective
  refine ⟨W ∩ {p | Function.Bijective (fderiv ℝ G p)} ∩ G ⁻¹' U,
    (hW.inter hopen).inter (hU.preimage hGs.continuous),
    fun p hp => ⟨⟨hCW hp, hbij p hp⟩, ?_⟩, hWinj.mono fun p hp => hp.1.1, fun p hp => hp.1.2,
    fun p hp => hp.2⟩
  obtain ⟨w, s⟩ := p
  obtain ⟨hw, rfl⟩ := hp
  show G (w, 0) ∈ U
  simpa [hG, thicken] using hfU hw

/-- Three vectors of space as the columns of a matrix: for `a`, `b` and `a × b` the determinant is
the squared norm of the cross product. -/
theorem det_cross (a b : EuclideanSpace ℝ (Fin 3)) :
    Matrix.det (Matrix.of fun i j => ![a, b, normalVector a b] j i) =
      (normalVector a b) 0 ^ 2 + (normalVector a b) 1 ^ 2 + (normalVector a b) 2 ^ 2 := by
  simp [Matrix.det_fin_three, normalVector, cross_apply]
  ring

/-- A function on a preconnected space without zeros that is somewhere positive is positive. -/
theorem pos_of_ne_zero {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {g : X → ℝ}
    (hg : Continuous g) (h0 : ∀ x, g x ≠ 0) {x₀ : X} (hx₀ : 0 < g x₀) (x : X) : 0 < g x := by
  by_contra h
  obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge hg
    ⟨x, le_of_not_gt h⟩ ⟨x₀, hx₀.le⟩
  exact h0 y hy

/-- A smooth map of the plane into an open subset `U` of space that is injective and immersive on
the closed unit disc extends to a positive embedding of space into `U` whose restriction to the
horizontal plane is the map, the plane being squeezed onto the open disc. -/
theorem exists_isPositiveEmbedding {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hf : ContDiff ℝ ∞ f) (hinj : InjOn f (closedBall 0 1))
    (himm : ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Function.Injective (fderiv ℝ f w))
    (hU : MapsTo f (closedBall 0 1) U) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → U,
      Skein.IsPositiveEmbedding ((standardOrientation 3).restrict U) φ ∧
      ∀ x, x 2 = 0 →
        (φ x : EuclideanSpace ℝ (Fin 3)) = f (OpenPartialHomeomorph.univUnitBall !₂[x 0, x 1]) := by
  set G := thicken f with hG
  have hGs := contDiff_thicken hf
  obtain ⟨O, hO, hCO, hinjO, hbij, hGU⟩ := exists_isOpen_injOn_thicken hf
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) hinj himm U.isOpen hU
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (isCompact_singleton (x := (0 : ℝ)))
    hO hCO
  obtain ⟨ε, hε, hεv⟩ := isOpen_iff.1 hv 0 (h0 rfl)
  set σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w => OpenPartialHomeomorph.univUnitBall w with hσ
  set τ : ℝ → ℝ := fun z => ε * OpenPartialHomeomorph.univUnitBall z with hτ
  set ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun x => (σ (splitting x).1, τ (splitting x).2) with hψ
  have hball : ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (w : V),
      OpenPartialHomeomorph.univUnitBall w ∈ ball (0 : V) 1 := fun w => by
    have h := OpenPartialHomeomorph.univUnitBall.map_source (x := w)
      (by simp [OpenPartialHomeomorph.univUnitBall_source])
    rwa [OpenPartialHomeomorph.univUnitBall_target] at h
  have hψO : ∀ x, ψ x ∈ O := fun x => huv ⟨hu (ball_subset_closedBall (hball _)), hεv (by
    have hz : |OpenPartialHomeomorph.univUnitBall ((splitting x).2)| < 1 := by
      simpa using hball (V := ℝ) ((splitting x).2)
    rw [mem_ball, Real.dist_eq, sub_zero]
    show |ε * OpenPartialHomeomorph.univUnitBall ((splitting x).2)| < ε
    rw [abs_mul, abs_of_pos hε]
    exact mul_lt_of_lt_one_right hε hz)⟩
  have hσinj : ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V],
      Function.Injective fun w : V => OpenPartialHomeomorph.univUnitBall w := fun {V} _ _ a b h =>
    OpenPartialHomeomorph.univUnitBall.injOn (by simp [OpenPartialHomeomorph.univUnitBall_source])
      (by simp [OpenPartialHomeomorph.univUnitBall_source]) h
  have hσ' : ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (w : V),
      Function.Injective (fderiv ℝ (fun w : V => OpenPartialHomeomorph.univUnitBall w) w) := by
    intro V _ _ w
    have h1 : DifferentiableAt ℝ (fun w : V => OpenPartialHomeomorph.univUnitBall w) w :=
      (OpenPartialHomeomorph.contDiff_univUnitBall (n := 1)).differentiable (by simp) w
    have h2 : DifferentiableAt ℝ (OpenPartialHomeomorph.univUnitBall (E := V)).symm
        (OpenPartialHomeomorph.univUnitBall w) :=
      ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := 1)).contDiffAt
        (isOpen_ball.mem_nhds (hball w))).differentiableAt (by simp)
    have h3 := fderiv_comp w h2 h1
    rw [show (OpenPartialHomeomorph.univUnitBall (E := V)).symm ∘
        (fun w : V => OpenPartialHomeomorph.univUnitBall w) = id from funext fun a =>
          OpenPartialHomeomorph.univUnitBall.left_inv
            (by simp [OpenPartialHomeomorph.univUnitBall_source]), fderiv_id] at h3
    intro a b hab
    have ha := congrArg (fun L : V →L[ℝ] V => L a) h3
    have hb := congrArg (fun L : V →L[ℝ] V => L b) h3
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [ha, hb, hab]
  have hψs : ContDiff ℝ ∞ ψ :=
    (OpenPartialHomeomorph.contDiff_univUnitBall.comp (contDiff_fst.comp splitting.contDiff)).prodMk
      (contDiff_const.mul
        (OpenPartialHomeomorph.contDiff_univUnitBall.comp (contDiff_snd.comp splitting.contDiff)))
  have hψd : ∀ x v, fderiv ℝ ψ x v =
      (fderiv ℝ σ (splitting x).1 (splitting v).1,
        ε * fderiv ℝ (fun z : ℝ => OpenPartialHomeomorph.univUnitBall z) (splitting x).2
          (splitting v).2) := by
    intro x v
    have hs1 : DifferentiableAt ℝ σ (splitting x).1 :=
      (OpenPartialHomeomorph.contDiff_univUnitBall (n := 1)).differentiable (by simp) _
    have hs2 : DifferentiableAt ℝ (fun z : ℝ => OpenPartialHomeomorph.univUnitBall z)
        (splitting x).2 :=
      (OpenPartialHomeomorph.contDiff_univUnitBall (n := 1)).differentiable (by simp) _
    have hp1 : HasFDerivAt (fun y => (splitting y).1)
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp (splitting :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ)) x :=
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp (splitting :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ)).hasFDerivAt
    have hp2 : HasFDerivAt (fun y => (splitting y).2)
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp (splitting :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ)) x :=
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp (splitting :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ)).hasFDerivAt
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ => L v)
      ((HasFDerivAt.prodMk (HasFDerivAt.comp x hs1.hasFDerivAt hp1)
        ((HasFDerivAt.comp x hs2.hasFDerivAt hp2).const_mul ε)).fderiv)
  have hψinj : ∀ x, Function.Injective (fderiv ℝ ψ x) := fun x => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [hψd, Prod.mk_eq_zero] at hv
    have h1 : (splitting v).1 = 0 := hσ' _ (hv.1.trans (map_zero _).symm)
    have h2 : (splitting v).2 = 0 :=
      hσ' _ (((mul_eq_zero.1 hv.2).resolve_left hε.ne').trans (map_zero _).symm)
    exact splitting.injective ((Prod.ext h1 h2).trans (map_zero splitting).symm)
  set g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := G ∘ ψ with hg
  have hgs : ContDiff ℝ ∞ g := hGs.comp hψs
  have hgd : ∀ x, Function.Injective (fderiv ℝ g x) := fun x => by
    rw [hg, fderiv_comp x (hGs.differentiable (by simp) _) (hψs.differentiable (by simp) _)]
    exact (hbij _ (hψO x)).1.comp (hψinj x)
  let φ : EuclideanSpace ℝ (Fin 3) → U := fun x => ⟨g x, hGU (hψO x)⟩
  have hφs : ContMDiff (𝓡 3) (𝓡 3) ∞ φ := fun x =>
    (ContMDiffWithinAt.subtypeVal_comp_iff U φ Set.univ x).1 (hgs.contMDiff x)
  have hφd : ∀ x, differential (𝓡 3) (𝓡 3) φ x = fderiv ℝ g x := fun x => by
    have hc := (mfderiv_comp x ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) (φ x))
      (hφs.mdifferentiable (by simp) x)).symm
    rw [mfderiv_opens_val] at hc
    exact (ContinuousLinearMap.id_comp _).symm.trans (hc.trans (mfderiv_eq_fderiv ..))
  have hφinj : Function.Injective φ := by
    intro a b h
    have e := hinjO (hψO a) (hψO b) (congrArg Subtype.val h)
    have e1 := hσinj (congrArg Prod.fst e)
    have e2 := hσinj (mul_left_cancel₀ hε.ne' (congrArg Prod.snd e))
    exact splitting.injective (Prod.ext e1 e2)
  refine ⟨φ, ⟨.of_continuous_injective_isOpenMap hφs.continuous hφinj
    (isOpenMap_of_bijective_mfderiv (hφs.of_le (by simp)) fun x => ?_), hφs, by simp, fun x => ?_⟩,
    fun x hx => ?_⟩
  · show Function.Bijective (differential (𝓡 3) (𝓡 3) φ x)
    rw [hφd]
    exact ⟨hgd x, (LinearMap.injective_iff_surjective (f := (fderiv ℝ g x).toLinearMap)).1 (hgd x)⟩
  · set δ : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun y => Matrix.det (Matrix.of fun i j => fderiv ℝ g y (EuclideanSpace.single j 1) i) with hδ
    have hδc : Continuous δ := Continuous.matrix_det (continuous_matrix fun i j =>
      (EuclideanSpace.proj i).continuous.comp
        ((hgs.continuous_fderiv (by simp)).clm_apply continuous_const))
    have hδ0 : ∀ y, δ y ≠ 0 := by
      intro y h
      obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
      refine hv ?_
      have e : fderiv ℝ g y (∑ j, v j • EuclideanSpace.single j (1 : ℝ)) = 0 := by
        rw [map_sum]
        ext i
        simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hMv i
      have := hgd y (e.trans (map_zero _).symm)
      funext i
      simpa [Pi.single_apply] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z i) this
    have hid : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v : V),
        fderiv ℝ (fun w : V => OpenPartialHomeomorph.univUnitBall w) 0 v = v := by
      intro V _ _ v
      have hs : DifferentiableAt ℝ (fun w : V => (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹) 0 :=
        ((((contDiff_norm_sq ℝ (n := 1)).differentiable (by simp) 0).const_add 1).sqrt
          (by simp)).inv (by simp)
      rw [show (fun w : V => OpenPartialHomeomorph.univUnitBall w) =
        fun w => (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ • w from
          funext fun w => OpenPartialHomeomorph.univUnitBall_apply w,
        fderiv_fun_smul hs differentiableAt_fun_id]
      simp
    have hδpos : 0 < δ 0 := by
      have h0 : ψ 0 = (0, 0) := by simp [hψ, hσ, hτ]
      have hval : ∀ v, fderiv ℝ g 0 v = fderiv ℝ f 0 (splitting v).1 +
          (ε * (splitting v).2) • normalField f 0 := fun v => by
        rw [hg, fderiv_comp 0 (hGs.differentiable (by simp) _) (hψs.differentiable (by simp) _),
          ContinuousLinearMap.comp_apply, hψd, h0, map_zero, Prod.fst_zero, Prod.snd_zero,
          hσ, hid, hid, fderiv_thicken hf]
      set a := fderiv ℝ f 0 (EuclideanSpace.single 0 1) with ha
      set b := fderiv ℝ f 0 (EuclideanSpace.single 1 1) with hb
      have k0 : fderiv ℝ g 0 (EuclideanSpace.single 0 1) = a := by
        rw [hval, show (splitting (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).1 =
          EuclideanSpace.single 0 1 by ext i; fin_cases i <;> simp [splitting]]
        simp [splitting, ← ha]
      have k1 : fderiv ℝ g 0 (EuclideanSpace.single 1 1) = b := by
        rw [hval, show (splitting (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).1 =
          EuclideanSpace.single 1 1 by ext i; fin_cases i <;> simp [splitting]]
        simp [splitting, ← hb]
      have k2 : fderiv ℝ g 0 (EuclideanSpace.single 2 1) = ε • normalVector a b := by
        rw [hval, show (splitting (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).1 = 0 by
          ext i; fin_cases i <;> simp [splitting]]
        simp [splitting, normalField, ← ha, ← hb]
      have hsum : δ 0 = ε * Matrix.det (Matrix.of fun i j => ![a, b, normalVector a b] j i) := by
        simp only [hδ, Matrix.det_fin_three, Matrix.of_apply, k0, k1, k2]
        simp
        ring
      rw [hsum, det_cross]
      refine mul_pos hε ?_
      have hn : normalVector a b ≠ 0 := fun e => by
        have := (frame_normalField (himm 0 (mem_closedBall_self zero_le_one)) (a := 0) (b := 0)
          (c := 1) (by simp [normalField, ← ha,
          ← hb, e])).2.2
        exact one_ne_zero this
      rcases lt_or_eq_of_le (show (0 : ℝ) ≤ (normalVector a b) 0 ^ 2 + (normalVector a b) 1 ^ 2 +
        (normalVector a b) 2 ^ 2 by positivity) with hh | hh
      · exact hh
      · exact absurd (by
          ext i
          fin_cases i <;> simp <;> nlinarith) hn
    have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
    have hp := (Skein.Closure.isPositiveFrame_std (g x)
      (fun j => differential (𝓡 3) (𝓡 3) φ x (EuclideanSpace.single j 1)) h3).2
      (by simpa [hφd] using pos_of_ne_zero hδc hδ0 hδpos x)
    rw [standardOrientation, ManifoldOrientation.restrict_ofVectorSpace_orient]
    exact hp
  · show g x = _
    simp only [hg, hG, hψ, hσ, hτ, Function.comp_apply, thicken]
    simp [splitting, hx]

end Canon.DiscThickening
