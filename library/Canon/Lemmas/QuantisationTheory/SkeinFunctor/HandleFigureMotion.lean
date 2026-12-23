/-
The figure of a handle under the comparison along a motion.
-/
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.HandleComparison
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# The figure of a handle under a motion

A motion along the glueing map keeps the rays at the two points and fixes the neighbourhoods of
the other marked points, so the comparison of two spaces of handles carries the vertical ribbons,
the arc with its framing up to positive factors and the coupon of the first to those of the second.

## Main results

* `FarTopology.ConformalBlocks.IsHandleMap.map_handleFigure`.
-/

open BordismB BordismB.MarkedSurface CategoryTheory DGGPR Filter Function Manifold Metric
  MonoidalCategory Set
open scoped ContDiff Topology

noncomputable section

universe u

namespace FarTopology.ConformalBlocks.Skein

/-- The plane of the charts of a surface. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- The space of the charts of a bordism. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin (2 + 1))

variable {S : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {P Q P' Q' : ℂ → S.surface.carrier} {H : ℝ → S.surface.carrier → S.surface.carrier}

/-- A motion takes the directions of the feet of one pair of discs to positive multiples of those
of another. -/
theorem exists_pos_pushAt_discPush (hD : IsGlueingDiscs c P Q) (hD' : IsGlueingDiscs c P' Q')
    (hH : IsGlueingMotion c H) (t : ℝ) :
    (∃ k > (0 : ℝ), pushAt (H t) p (discPush P 1) = k • discPush P' 1) ∧
      ∃ k > (0 : ℝ), pushAt (H t) q (discPush Q 1) = k • discPush Q' 1 := by
  obtain ⟨h₁, e₁⟩ : ∃ h : discPush P 1 ≠ 0,
      rayOfNeZero ℝ (M := E₂) (discPush P 1) h = S.ray p := hD.1.2.2.2.2.1
  obtain ⟨h₂, e₂⟩ : ∃ h : discPush P' 1 ≠ 0,
      rayOfNeZero ℝ (M := E₂) (discPush P' 1) h = S.ray p := hD'.1.2.2.2.2.1
  have hne : ∀ (R : ℂ → S.surface.carrier) (x : S.points), IsMarkedDisc S x R →
      discPush R 1 ≠ 0 := fun R x hR h => by
    have e := (hR.2.1 0).mfderivToContinuousLinearEquiv_coe (by simp)
    have h0 : (hR.2.1 0).mfderivToContinuousLinearEquiv (by simp) (show ℂ from 1) = 0 := by
      rw [← ContinuousLinearEquiv.coe_coe, e]
      exact h
    exact one_ne_zero (α := ℂ) ((ContinuousLinearEquiv.map_eq_zero_iff _).1 h0)
  have hw := hne Q q hD.2.1
  have hw' := hne Q' q hD'.2.1
  obtain ⟨hv'', hw'', e⟩ := hH.map_glueing t _ _ h₁ hw
    ((hD.2.2.2 1 h₁ (by rw [map_one]; exact hw)).trans ((ray_eq_iff _ _).2 (by rw [map_one]; rfl)))
  have hs : SameRay ℝ (pushAt (H t) p (discPush P 1)) (discPush P' 1) :=
    (hH.sameRay_left t _ h₁ e₁).trans ((ray_eq_iff h₁ h₂).1 (e₁.trans e₂.symm)) fun h => absurd h h₁
  have hs' : SameRay ℝ (pushAt (H t) q (discPush Q 1)) (discPush Q' 1) := by
    refine (ray_eq_iff hw'' hw').1 (e.symm.trans ?_)
    rw [(ray_eq_iff hv'' h₂).2 hs]
    exact (hD'.2.2.2 1 h₂ (by rw [map_one]; exact hw')).trans
      ((ray_eq_iff _ _).2 (by rw [map_one]; rfl))
  exact ⟨hs.exists_pos_right hv'' h₂, hs'.exists_pos_right hw'' hw'⟩

/-- Ribbons pushed by a differential which takes the directions to the directions and the framings
to positive multiples of the framings. -/
theorem image_ribbons {C : Type u} {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] (F : X → Y) {ι : Type*} (I : Set ι) (σ : ℝ → ℝ)
    (col : ι → C) (g : ι → X) (g' : ι → Y) (v w : ι → E₃) (v' w' : ι → E₃)
    (h : ∀ i ∈ I, F (g i) = g' i ∧ mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F (g i) (v i) = v' i ∧
      ∃ k > (0 : ℝ), mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F (g i) (w i) = k • w' i) :
    (fun z : Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C =>
        (⟨F z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F z.1 z.2.1,
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F z.1 z.2.2.1, z.2.2.2⟩ :
          Σ y : Y, TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × C)) ''
      {z | ∃ i ∈ I, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
        z = ⟨g i, σ a • v i, b • w i + e • v i, col i⟩} =
      {z | ∃ i ∈ I, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
        z = ⟨g' i, σ a • v' i, b • w' i + e • v' i, col i⟩} := by
  ext z
  constructor
  · rintro ⟨_, ⟨i, hi, a, ha, b, hb, e, rfl⟩, rfl⟩
    obtain ⟨h₁, h₂, k, hk, h₃⟩ := h i hi
    refine ⟨i, hi, a, ha, b * k, mul_pos hb hk, e, ?_⟩
    refine figurePoint_ext h₁ ?_ ?_ _
    · exact (map_smul _ _ _).trans (congrArg (σ a • ·) h₂)
    · refine (map_add _ _ _).trans ?_
      refine congrArg₂ (· + ·) ((map_smul _ _ _).trans ?_)
        ((map_smul _ _ _).trans (congrArg (e • ·) h₂))
      exact (congrArg (b • ·) h₃).trans (smul_smul b k _)
  · rintro ⟨i, hi, a, ha, b, hb, e, rfl⟩
    obtain ⟨h₁, h₂, k, hk, h₃⟩ := h i hi
    refine ⟨_, ⟨i, hi, a, ha, b / k, div_pos hb hk, e, rfl⟩, ?_⟩
    refine figurePoint_ext h₁ ?_ ?_ _
    · exact (map_smul _ _ _).trans (congrArg (σ a • ·) h₂)
    · refine (map_add _ _ _).trans ?_
      refine congrArg₂ (· + ·) ((map_smul _ _ _).trans ?_)
        ((map_smul _ _ _).trans (congrArg (e • ·) h₂))
      exact (congrArg ((b / k) • ·) h₃).trans
        ((smul_smul _ k _).trans (by rw [div_mul_cancel₀ b hk.ne']))

/-- The two partial differentials of a map of the line times the plane. -/
theorem mfderiv_arc_partial {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] {g : ℝ × ℂ → Y} {t : ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) g (t, 0)) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) g (t, 0) (1, 0) : E₃) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => g (s, 0)) t 1 ∧
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) g (t, 0) (0, 1) : E₃) =
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ (2 + 1)) (fun z => g (t, z)) 0 (1 : ℂ) := by
  have h₁ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) (fun s : ℝ => (s, (0 : ℂ))) t
      (ContinuousLinearMap.inl ℝ ℝ ℂ) := ((hasFDerivAt_id t).prodMk
        (hasFDerivAt_const (0 : ℂ) t)).hasMFDerivAt
  have h₂ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) (fun z : ℂ => (t, z)) 0
      (ContinuousLinearMap.inr ℝ ℝ ℂ) := ((hasFDerivAt_const t (0 : ℂ)).prodMk
        (hasFDerivAt_id (0 : ℂ))).hasMFDerivAt
  refine ⟨?_, ?_⟩
  · have e : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => g (s, (0 : ℂ))) t = _ :=
      (hg.hasMFDerivAt.comp t h₁).mfderiv
    exact (congrArg (fun T => T (1 : ℝ)) e).symm
  · have e : mfderiv 𝓘(ℝ, ℂ) (𝓡∂ (2 + 1)) (fun z => g (t, z)) 0 = _ :=
      (hg.hasMFDerivAt.comp (0 : ℂ) h₂).mfderiv
    exact (congrArg (fun T => T (1 : ℂ)) e).symm

end FarTopology.ConformalBlocks.Skein

namespace FarTopology.ConformalBlocks.IsHandleMap

open FarTopology.ConformalBlocks.Skein

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q c S'} {W W' : BordismB S.surface S'.surface}
  {P Q P' Q' : ℂ → S.surface.carrier} {j : ℝ → S.surface.carrier → W.carrier}
  {j' : ℝ → S.surface.carrier → W'.carrier} {H : ℝ → S.surface.carrier → S.surface.carrier}

/-- **The comparison along a motion carries the figure of a handle to that of the other.** -/
theorem map_handleFigure (hj : IsHandleMap G W P Q j) (hj' : IsHandleMap G W' P' Q' j')
    (hH : IsGlueingMotion c H)
    (hH2 : ∀ z ∈ closedBall (0 : ℂ) 2, H 1 (P z) = P' z ∧ H 1 (Q z) = Q' z)
    {F : W.carrier → W'.carrier}
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F (j t x) = j' t (H (timeProfile t) x))
    (hreg : ∀ w, (𝓡∂ (2 + 1)).IsInteriorPoint w →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F w)
    {δ : SurfaceDecoration S} {col : S.points → C} {V V' : C} (φ : V ⟶ V'ᘁ) :
    (handleFigure (δ.decorate col {p, q}ᶜ) j P Q φ).map F =
      handleFigure (δ.decorate col {p, q}ᶜ) j' P' Q' φ := by
  have hD := hj.1
  have hD' := hj'.1
  obtain ⟨-, -, -, -, hjr, hja, -, -, -⟩ := hj
  obtain ⟨-, -, -, -, hjr', hja', -, -, -⟩ := hj'
  have hint : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H₀ : Type}
      [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} {N : Type} [TopologicalSpace N]
      [ChartedSpace H₀ N] {f : N → W.carrier} {a : N},
      IsLocalDiffeomorphAt I (𝓡∂ (2 + 1)) ∞ f a → I.IsInteriorPoint a →
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F (f a) := fun hf ha =>
    (hreg _ ((hf.isInteriorPoint_iff (by simp)).1 ha)).mdifferentiableAt (by simp)
  let jH : ℝ → S.surface.carrier → W'.carrier := fun s x => j' s (H (timeProfile s) x)
  -- along the arc
  have harc : ∀ t ∈ Ioo (0 : ℝ) 2, F (arcMap j P Q (t, 0)) = arcMap j' P' Q' (t, 0) ∧
      (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F (arcMap j P Q (t, 0))
          (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (arcMap j P Q) (t, 0) (1, 0)) : E₃) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (arcMap j' P' Q') (t, 0) (1, 0) ∧
      ∃ k > (0 : ℝ), (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F (arcMap j P Q (t, 0))
          (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (arcMap j P Q) (t, 0) (0, 1)) : E₃) =
        k • (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (arcMap j' P' Q') (t, 0) (0, 1) : E₃) := by
    intro t ht
    have hv : ((t, 0) : ℝ × ℂ) ∈ Ioo (0 : ℝ) 2 ×ˢ ball (0 : ℂ) 1 := ⟨ht, mem_ball_self one_pos⟩
    have hd := (hja _ hv).mdifferentiableAt (by simp)
    have hd' := (hja' _ hv).mdifferentiableAt (by simp)
    have hFd := hint (hja _ hv) BoundarylessManifold.isInteriorPoint
    have hval : ∀ a : ℝ × ℂ, a.1 ∈ Icc (0 : ℝ) 2 →
        F (arcMap j P Q a) = arcMap jH P Q a := fun a ha => by
      unfold arcMap
      split
      · exact hF _ ⟨ha.1, by assumption⟩ _
      · exact hF _ ⟨by linarith [ha.2], by linarith⟩ _
    have hev : F ∘ arcMap j P Q =ᶠ[𝓝 ((t, 0) : ℝ × ℂ)] arcMap jH P Q := by
      filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds
        (show ((t, 0) : ℝ × ℂ).1 ∈ Ioo (0 : ℝ) 2 from ht)] with a ha
      exact hval a (Ioo_subset_Icc_self ha)
    have hdH : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (arcMap jH P Q) (t, 0) :=
      (hFd.comp _ hd).congr_of_eventuallyEq hev.symm
    have hchain : ∀ v : ℝ × ℂ, (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F (arcMap j P Q (t, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (arcMap j P Q) (t, 0) v) : E₃) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (arcMap jH P Q) (t, 0) v := fun v => by
      rw [← hev.mfderiv_eq]
      exact (mfderiv_comp_apply _ hFd hd v).symm
    have haxis : (fun s : ℝ => arcMap jH P Q (s, 0)) = fun s : ℝ => arcMap j' P' Q' (s, 0) :=
      funext fun s => by
        unfold arcMap
        simp only [jH, map_zero, hD.1.1, hD.2.1.1, hD'.1.1, hD'.2.1.1, hH.apply_left,
          hH.apply_right]
    refine ⟨?_, ?_, ?_⟩
    · rw [hval _ ⟨ht.1.le, ht.2.le⟩]
      exact congrFun haxis t
    · rw [hchain, (mfderiv_arc_partial hdH).1, (mfderiv_arc_partial hd').1, haxis]
      rfl
    rw [hchain, (mfderiv_arc_partial hdH).2, (mfderiv_arc_partial hd').2]
    by_cases hmid : 1 / 4 ≤ t ∧ t ≤ 7 / 4
    · refine ⟨1, one_pos, ?_⟩
      rw [one_smul]
      suffices h : (fun z => arcMap jH P Q (t, z)) =ᶠ[𝓝 (0 : ℂ)]
          fun z => arcMap j' P' Q' (t, z) by rw [h.mfderiv_eq]; rfl
      filter_upwards [closedBall_mem_nhds (0 : ℂ) two_pos] with z hz
      have hz' : starRingEnd ℂ z ∈ closedBall (0 : ℂ) 2 := by simpa using hz
      unfold arcMap
      split
      · show j' t (H (timeProfile t) (P z)) = j' t (P' z)
        rw [timeProfile_of_ge hmid.1, (hH2 z hz).1]
      · show j' (2 - t) (H (timeProfile (2 - t)) (Q (starRingEnd ℂ z))) = _
        rw [timeProfile_of_ge (by linarith [hmid.2]), (hH2 _ hz').2]
    -- one side, below the top
    have side : ∀ (s : ℝ) (R R' : ℂ → S.surface.carrier) (x : S.points) (L : ℂ →L[ℝ] ℂ),
        s ∈ Ioo (0 : ℝ) 1 → IsMarkedDisc S x R → IsMarkedDisc S x R' → L 1 = 1 →
        (∀ r, H r x = x) →
        (∃ k > (0 : ℝ), pushAt (H (timeProfile s)) x (discPush R 1) = k • discPush R' 1) →
        ∃ k > (0 : ℝ), (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ (2 + 1)) (fun z => jH s (R (L z))) 0 (1 : ℂ) : E₃) =
          k • (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ (2 + 1)) (fun z => j' s (R' (L z))) 0 (1 : ℂ) : E₃) := by
      intro s R R' x L hs hR hR' hL1 hfix ⟨k, hk, hpush⟩
      refine ⟨k, hk, ?_⟩
      have hjs : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (j' s) x :=
        ((hjr' s hs x).mdifferentiableAt (by simp)).comp (x : S.surface.carrier)
          (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
      have hder : ∀ (f : S.surface.carrier → W'.carrier) (U : ℂ → S.surface.carrier),
          IsMarkedDisc S x U → MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) f x →
          (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ (2 + 1)) (fun z => f (U (L z))) 0 (1 : ℂ) : E₃) =
            mfderiv (𝓡 2) (𝓡∂ (2 + 1)) f x (discPush U 1) := by
        intro f U hU hf
        have h0 : L 0 = 0 := map_zero L
        have hUd : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 2) U (L 0) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) U (L 0)) :=
          ((hU.2.1 _).mdifferentiableAt (by simp)).hasMFDerivAt
        have hx : U (L 0) = x := by rw [h0, hU.1]
        have hfd : HasMFDerivAt (𝓡 2) (𝓡∂ (2 + 1)) f (U (L 0))
            (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) f (U (L 0))) := by rw [hx]; exact hf.hasMFDerivAt
        have e := (hfd.comp (0 : ℂ) (hUd.comp (0 : ℂ) L.hasFDerivAt.hasMFDerivAt)).mfderiv
        refine (congrArg (fun T => T (1 : ℂ)) e).trans ?_
        show mfderiv (𝓡 2) (𝓡∂ (2 + 1)) f (U (L 0))
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) U (L 0) (L 1)) = _
        rw [hL1, h0, hU.1]
        rfl
      have hHd : MDifferentiableAt (𝓡 2) (𝓡 2) (H (timeProfile s)) x :=
        (hH.contMDiff_stage _).mdifferentiableAt (by simp)
      have hjs' : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (j' s) (H (timeProfile s) x) := by
        rw [hfix]; exact hjs
      have e := mfderiv_comp_apply (x : S.surface.carrier) hjs' hHd (discPush R 1)
      rw [hder (jH s) R hR (hjs'.comp _ hHd), hder (j' s) R' hR' hjs]
      refine e.trans ?_
      rw [hfix]
      exact (congrArg (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j' s) (x : S.surface.carrier)) hpush).trans
        (map_smul _ k _)
    obtain ⟨hleft, hright⟩ : (∀ r, ∃ k > (0 : ℝ),
        pushAt (H r) p (discPush P 1) = k • discPush P' 1) ∧
        ∀ r, ∃ k > (0 : ℝ), pushAt (H r) q (discPush Q 1) = k • discPush Q' 1 :=
      ⟨fun r => (exists_pos_pushAt_discPush hD hD' hH r).1,
        fun r => (exists_pos_pushAt_discPush hD hD' hH r).2⟩
    rcases le_or_gt t 1 with h1 | h1
    · obtain ⟨k, hk, e⟩ := side t P P' p (ContinuousLinearMap.id ℝ ℂ)
        ⟨ht.1, h1.lt_of_ne fun h => hmid ⟨by rw [h]; norm_num, by rw [h]; norm_num⟩⟩
        hD.1 hD'.1 rfl hH.apply_left (hleft _)
      refine ⟨k, hk, ?_⟩
      rw [show (fun z => arcMap jH P Q (t, z)) = fun z => jH t (P z) from
          funext fun z => if_pos h1,
        show (fun z => arcMap j' P' Q' (t, z)) = fun z => j' t (P' z) from
          funext fun z => if_pos h1]
      exact e
    · obtain ⟨k, hk, e⟩ := side (2 - t) Q Q' q Complex.conjCLE.toContinuousLinearMap
        ⟨by linarith [ht.2], by linarith⟩ hD.2.1 hD'.2.1 (map_one (starRingEnd ℂ))
        hH.apply_right (hright _)
      refine ⟨k, hk, ?_⟩
      rw [show (fun z => arcMap jH P Q (t, z)) = fun z => jH (2 - t) (Q (starRingEnd ℂ z)) from
          funext fun z => if_neg (not_le.2 h1),
        show (fun z => arcMap j' P' Q' (t, z)) = fun z => j' (2 - t) (Q' (starRingEnd ℂ z)) from
          funext fun z => if_neg (not_le.2 h1)]
      exact e
  -- the verticals
  have hvert : ∀ x ∈ ({p, q}ᶜ : Set S.points), ∀ t ∈ Ioo (0 : ℝ) 1,
      F (j t x) = j' t x ∧
      (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F (j t x)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s x) t 1) : E₃) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j' s x) t 1 ∧
      ∀ v : E₂, (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F (j t x)
          (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j t) x v) : E₃) =
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j' t) x v := by
    intro x hx t ht
    have hxp : x ≠ p := fun h => hx (Or.inl h)
    have hxq : x ≠ q := fun h => hx (Or.inr h)
    have hfix := hH.eventually_fix x hxp hxq
    have hFd := hint (hjr t ht x) BoundarylessManifold.isInteriorPoint
    have hd := (hjr t ht x).mdifferentiableAt (by simp)
    have h₁ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s x) t :=
      hd.comp t (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    have h₂ : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (j t) x :=
      hd.comp (x : S.surface.carrier) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    refine ⟨by rw [hF t (Ioo_subset_Icc_self ht), hfix.self_of_nhds], ?_, fun v => ?_⟩
    · refine (mfderiv_comp_apply t hFd h₁ (1 : ℝ)).symm.trans ?_
      suffices h : (F ∘ fun s => j s x) =ᶠ[𝓝 t] fun s => j' s x by rw [h.mfderiv_eq]; rfl
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      show F (j s x) = j' s x
      rw [hF s (Ioo_subset_Icc_self hs), hfix.self_of_nhds]
    · refine (mfderiv_comp_apply (x : S.surface.carrier) hFd h₂ v).symm.trans ?_
      suffices h : (F ∘ j t) =ᶠ[𝓝 (x : S.surface.carrier)] j' t by rw [h.mfderiv_eq]; rfl
      filter_upwards [hfix] with y hy
      show F (j t y) = j' t y
      rw [hF t (Ioo_subset_Icc_self ht), hy]
  refine Prod.ext ?_ ?_
  · show _ '' ((_ ∪ _) ∪ _) = (_ ∪ _) ∪ _
    rw [image_union, image_union]
    refine congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) ?_ ?_) ?_
    · ext z
      constructor
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, t, ht, a, ha, b, hb, e, rfl⟩, rfl⟩
        obtain ⟨h₁, h₂, h₃⟩ := hvert x hx t ht
        refine ⟨_, ⟨x, hx, rfl⟩, t, ht, a, ha, b, hb, e, figurePoint_ext h₁ ?_ ?_ _⟩
        · exact (map_smul _ _ _).trans (congrArg (_ • ·) h₂)
        · exact (map_add _ _ _).trans (congrArg₂ (· + ·)
            ((map_smul _ _ _).trans (congrArg (b • ·) (h₃ _)))
            ((map_smul _ _ _).trans (congrArg (e • ·) h₂)))
      · rintro ⟨_, ⟨x, hx, rfl⟩, t, ht, a, ha, b, hb, e, rfl⟩
        obtain ⟨h₁, h₂, h₃⟩ := hvert x hx t ht
        refine ⟨_, ⟨_, ⟨x, hx, rfl⟩, t, ht, a, ha, b, hb, e, rfl⟩, figurePoint_ext h₁ ?_ ?_ _⟩
        · exact (map_smul _ _ _).trans (congrArg (_ • ·) h₂)
        · exact (map_add _ _ _).trans (congrArg₂ (· + ·)
            ((map_smul _ _ _).trans (congrArg (b • ·) (h₃ _)))
            ((map_smul _ _ _).trans (congrArg (e • ·) h₂)))
    · exact image_ribbons F (Ioc (0 : ℝ) (1 / 3)) id (fun _ => V) _ _ _ _ _ _
        fun t ht => harc t ⟨ht.1, by linarith [ht.2]⟩
    · exact image_ribbons F (Ico (2 / 3 : ℝ) 2) Neg.neg (fun _ => V') _ _ _ _ _ _
        fun t ht => harc t ⟨by linarith [ht.1], ht.2⟩
  · -- the coupon
    have hcoupon : ∀ u : RibbonGraphB.unitSquare,
        F (arcMap j P Q ((1 + (u : ℝ × ℝ).2) / 3, ((u : ℝ × ℝ).1 - 1 / 2 : ℝ) • Complex.I)) =
          arcMap j' P' Q' ((1 + (u : ℝ × ℝ).2) / 3, ((u : ℝ × ℝ).1 - 1 / 2 : ℝ) • Complex.I) := by
      intro u
      obtain ⟨⟨h1, h1'⟩, h2, h2'⟩ := u.2
      have hz : ((u : ℝ × ℝ).1 - 1 / 2 : ℝ) • Complex.I ∈ closedBall (0 : ℂ) 2 := by
        rw [mem_closedBall_zero_iff, norm_smul, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      unfold arcMap
      rw [if_pos (by linarith), if_pos (by linarith), hF _ ⟨by linarith, by linarith⟩,
        timeProfile_of_ge (by linarith), (hH2 _ hz).1]
    ext ⟨w, f⟩
    constructor
    · rintro ⟨⟨w₀, f₀⟩, ⟨hf, hw⟩, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      obtain ⟨ρ, hρ, hb, hm⟩ := hw
      exact ⟨hf, ρ, fun u => (congrArg F (hρ u)).trans (hcoupon (ρ u)), hb, hm⟩
    · rintro ⟨hf, ρ, hρ, hb, hm⟩
      refine ⟨(fun u => arcMap j P Q ((1 + (ρ u : ℝ × ℝ).2) / 3,
        ((ρ u : ℝ × ℝ).1 - 1 / 2 : ℝ) • Complex.I), f), ⟨hf, ρ, fun _ => rfl, hb, hm⟩,
        Prod.ext (funext fun u => (hcoupon (ρ u)).trans (hρ u).symm) rfl⟩

end FarTopology.ConformalBlocks.IsHandleMap

end
