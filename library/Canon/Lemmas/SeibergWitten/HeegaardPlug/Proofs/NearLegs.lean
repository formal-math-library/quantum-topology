/-
Monopoles near explicit pairs where nothing moves near their lines.
-/
import Canon.Lemmas.MonopoleFloer.Levels.GaugedMonopoles
import Canon.Lemmas.MonopoleFloer.Levels.Line
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DataGauges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DataMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearPaths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.RestingLegs

/-!
# Monopoles near explicit pairs on resting legs

A resting leg is a path of exact fields that begins at a place of a slide, where nothing moves near
the lines of a generator. The monopoles near the generator begin near an explicit pair. We show that
they stay near it on the whole leg.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_hasNearPaths_leg`
-/

open Filter FloerAnalysis HeegaardFloer Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexSurface SymmetricProductSpace Topology
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Properties of equal frames. -/
private theorem iff_of_frame_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {q : ∀ {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y},
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ → Prop}
    {e e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y} (h : e = e')
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) : q he ↔ q he' := by
  subst h
  rfl

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint)
  {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
include hD hz hF hcl hv hwind hm hm1 hw hA

/-- **Monopoles near explicit pairs** on a resting leg. The leg `D` begins at the place `s₂` of a
slide, and it rests near the compact set `B`. The set `B₀ ⊆ B` contains the calm points, moved by
the slide. -/
theorem exists_holds_hasNearPaths_leg : ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ (x : E.spinGenerators s) (x' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ),
    (∀ j, P j (x' j) ∈ SymmetricProductSpace.points x.1.1) → ∀ j (S : ℝ → Slide),
    HoldsForFineFields F w A P ν ε δ fun {n d _ _ _} η N => ∀ (G G₀ : ExactField (-o)) Q,
      N.IsStill η x' G → G₀.frame = N.frame → IsFieldPath Q G₀ → N.IsFitting Q.direction →
      Q.direction = m → (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
      -- the slide
      ∀ Θ K, N.IsSlide j (S d) Θ K → ∀ μ₁, (∀ t ∈ Icc (0 : ℝ) 1, (F n).IsVariant (A n) (K t) L μ₁) →
      ∀ s₁ ∈ Icc (0 : ℝ) 1, N.IsStillAt j (S d) K x.1.1 x' G s₁ → ∀ s₂ ∈ Icc (0 : ℝ) 1,
      -- the leg
      ∀ D : ℝ → ExactField (-o), IsMildPath D →
      ∀ μ₂, (∀ t ∈ Icc (0 : ℝ) 1, (F n).IsVariant (A n) (D t) L μ₂) →
      (D 0).frame = (K 0).frame → (D 0).field = (K s₂).field → ∀ B₀ B, IsCompact B →
      B₀ ⊆ B → (fun y => Θ s₂ ((Θ s₁).symm y)) '' N.calm x.1.1 x' j ⊆ interior B₀ →
      (∀ᶠ y in 𝓝ˢ B, ∀ t ∈ Icc (0 : ℝ) 1,
        (∀ i, (D t).frame i y = (D 0).frame i y) ∧ (D t).field y = (D 0).field y) →
      ∀ k : ℕ, k < T → (F n).HasNearPaths m ε₁ x.1.1 k D B₀ B := by
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  obtain ⟨ε₀, hε₀, hnear⟩ := exists_forall_energy_le_of_hasLabel hD hF hA.toIsShrinking hm hm1
  obtain ⟨ε₂, hε₂, hleg⟩ := exists_holds_exists_monopole_leg (s := s) hD hz hF hcl hv hwind hm hm1
    hw hA
  obtain ⟨δ₁, η₁, hδ₁, hη₁, hlines⟩ := AlignedField.SolvableSurface.exists_areLines (M := Y)
    (o := -o) (ι := E.inclusion) (L := L) hD
  refine ⟨min ε₀ ε₂, lt_min hε₀ hε₂, fun ε₁ hε₁ hfine x x' hx' j S => ?_⟩
  rw [lt_min_iff] at hε₁
  have hx : x.1.1 ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower) := ⟨x.1.2.2, x.1.2.1⟩
  have hsurf := (exists_solvableSurface_slide hD hF hcl hv hwind hA hw hx hx'
    (δ₁ := min δ₁ (1 / 10)) (η₁ := min η₁ (1 / 4)) (by positivity) (by positivity) j S).exists_scale
  have hn {p : ℕ → Prop} (hp : ∀ᶠ n in atTop, p n) :
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} _ _ => p n :=
    .of_eventually (hp.mono fun n hn _ => hn)
  refine (hsurf.and ((hA.holds_exists_page_eq hF hD hw hx hx').and
    ((hleg ε₁ hε₁.2 hfine x x' hx' j S).and (hn (hnear ε₁ hε₁.1 hfine))))).mono
      fun {n d H μ B₀} η N _ h G G₀ Q hG hG₀ hQ hfit hQm hs Θ K hK μ₁ hKv s₁ hs₁ hKG s₂ hs₂ D hDm μ₂
        hDv hDf hDF Q₀ B hB hQB hCQ hrest k hk => ?_
  obtain ⟨⟨σ, hsurf⟩, ⟨hd, hμ, hB₀, hε, hFA, hH, -⟩, hleg, hnear⟩ := h
  have hCB := hCQ.trans (interior_mono hQB)
  have hm0 (y : Y) : m y ≠ 0 := fun h => by simpa [h] using hm1 y
  replace hleg := hleg G G₀ Q hG hG₀ hQ hfit hQm hs Θ K hK μ₁ hKv s₁ hs₁ hKG s₂ hs₂ D hDm μ₂ hDv hDf
    hDF (hrest.filter_mono (nhdsSet_mono (hCB.trans interior_subset)))
  -- the spin-c structure
  let u₀ (y : Y) : TangentSpace (𝓡 3) y := G₀.vector (m y) y
  let u (y : Y) : TangentSpace (𝓡 3) y := (D 0).vector (m y) y
  have hdir₀ : direction N.isFrame u₀ = m := ExactField.direction_eq_of_frame_eq _ hG₀ hm1
  have hdir : direction (K 0).isFrame u = m := ExactField.direction_eq_of_frame_eq _ hDf hm1
  have hclass (t) (ht : SymmetricProductSpace.mk t = x.1.1) :
      IsGeneratorSpinClass E.upperBody E.lowerBody (fun i => E.inclusion ∘ E.upper i)
        (fun i => E.inclusion ∘ E.lower i) (E.inclusion (c.symm 0)) (E.inclusion ∘ t)
          (VectorFieldClass.mk u₀ (isRelativeVectorField_of_contMDiff (G₀.contMDiff_vector_comp hm)
            (G₀.vector_ne_zero hm1))) := by
    obtain ⟨t₀, hu, h1, h2⟩ := hQ.exists_isGeneratorSpinClass hs x.2
    have h3 : (fun z => G₀.vector (Q.direction z) z) = u₀ := funext fun z => by rw [hQm]
    obtain ⟨τ, rfl⟩ := (mk_eq_mk_iff t₀ t).1 (h1.trans ht.symm)
    simp only [h3] at h2
    rw [hz]
    exact SpinClass.isGeneratorSpinClass_comp_perm τ h2
  obtain ⟨Z, ζ, Γ, -, -, -, hΓ, κ, hκ, hsurf⟩ := hsurf u₀ (G₀.contMDiff_vector_comp hm)
    (G₀.vector_ne_zero hm1) (by rwa [hdir₀, ← hQm]) hclass G hG k hk Θ K hK hKv s₁ hs₁ hKG u
      (hdir.trans hdir₀.symm)
  obtain ⟨R, hR, hT, hzero, -⟩ := hsurf (fun _ => s₂) s₂ s₂ contDiff_const (.of_forall fun _ => rfl)
    (.of_forall fun _ => rfl) fun _ => ⟨hs₂, by simpa using hκ.le, by simpa using hκ.le⟩
  obtain ⟨-, s₀, hs₀, hRz⟩ := hzero s₂ fun _ => rfl
  replace hT := hT fun t => by simpa using hκ.le
  have hRG : R.field = fun _ => K s₂ := funext fun t => by
    rw [hR.field_eq, deriv_const, hΓ.eq_static]
  have hcore : H.core < B₀ := by
    linarith [H.le_radius 0 le_rfl, H.strictMono_radius.monotone (by linarith : 0 ≤ d + 1)]
  have hfine' := (hF.isFine_iff n).2 hfine
  have hshort : ∀ y ∈ (F n).short.image (F n).short.radius, ‖(F n).winding y‖ < 1 / 2 := by
    rwa [(hF.short_eq n).1, show (F n).short.image (F 0).short.radius = _ from
      image_congr fun p _ => (hF.short_eq n).2 p, hF.winding_eq n]
  have hKf := hK.frame_eq s₂
  have hlab (ς : ℝ) (hς : ς ∈ ({-1, 1} : Set ℝ)) : ∃ s, (F n).IsLabelSection (K s₂)
      (direction (K 0).isFrame u) x.1.1 k s ∧
        R.still.IsEndSection R.unit R.length R.σ ς (K s₂).field s := by
    rcases hς with rfl | rfl
    exacts [hR.exists_isLabelSection (-1, K s₂) (.inl rfl),
      hR.exists_isLabelSection (1, K s₂) (.inr rfl)]
  have hlab' (ς : ℝ) (hς : ς ∈ ({-1, 1} : Set ℝ)) : ∃ s, (F n).IsLabelSection (D 0) m x.1.1 k s ∧
      R.still.IsEndSection R.unit R.length R.σ ς (D 0).field s := by
    obtain ⟨s, h1, h2⟩ := hlab ς hς
    exact ⟨s, hdir ▸ h1.congr (hDf.trans hKf.symm) hDF, hDF ▸ h2⟩
  -- the part where nothing moves
  obtain ⟨O, hO, hBO, hDO⟩ := eventually_nhdsSet_iff_exists.1 hrest
  obtain ⟨hZO, hRO, hFO⟩ := hK.subset_of_image_calm_subset hμ hd hB₀ hH hshort hR.surface_eq
    hR.exists_isRayChart (hCB.trans (interior_subset.trans hBO))
  obtain ⟨hZQ, -, -⟩ := hK.subset_of_image_calm_subset hμ hd hB₀ hH hshort hR.surface_eq
    hR.exists_isRayChart hCQ
  -- the solutions near the lines
  obtain ⟨x₁, x₂, z, hz, -⟩ := hlines R (min_le_left _ _) (min_le_left _ _) hR.nonempty_surface
    hR.surface_subset hw hμ hcore ((D 0).vector_ne_zero hm1) ((D 0).contMDiff_vector_comp hm) hfine'
    (G₁' := K s₂) (G₂' := K s₂) ⟨hKf, rfl⟩ ⟨hKf, rfl⟩ (by
    rintro p (rfl | rfl)
    exacts [⟨⟨_, _, hKv s₂ hs₂⟩, hx, hlab _ (.inl rfl)⟩,
      ⟨⟨_, _, hKv s₂ hs₂⟩, hx, hlab _ (.inr rfl)⟩]) (fun _ => 1) fun _ => one_pos
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hC (W : ℝ → Y → Fin 3 → ℝ) (τ : ℝ → Y → Fin 3 → Fin 3 → ℝ) (hW : ∀ s, IsVacuumData
      (D s).isFrame (fun y => (D s).vector (m y) y) (D s).field (W s) (τ s)) :
      ∃ C₀ : ℝ, ∀ᶠ r in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, IsPath (D t).isFrame
        (fun y => (D t).vector (m y) y) (D t).field 0 r (fun _ => z) → ∀ z', IsSmoothField z' →
          (F n).HasLabel m ε₁ x.1.1 k z' → (∀ y, ‖z.2 y - z'.2 y‖ ≤ 1 / 16) →
            (F n).HasLabel m ε₁ x.1.1 k z ∧ VortexLine.energy (D t).isFrame
              (fun y => (D t).vector (m y) y) (fun y k => (D t).form y fun _ => (D t).frame k y)
                (W t) z ≤ C₀ := by
    obtain ⟨C₀, hC₀⟩ := hnear D hDm μ₂ hDv W τ hW
    exact ⟨C₀, hC₀.mono fun r hr t ht z hz => hr t ht z hz x.1.1 hx k hk⟩
  -- the size off the lines
  have hs₁ : (F n).IsLabelSection (D 0) m x.1.1 k s₀ := hdir ▸ hs₀.congr (hDf.trans hKf.symm) hDF
  have hs₁Q : {y | (D 0).field y = 0 ∨ s₀ y = 0} ⊆ interior Q₀ := fun y hy =>
    hZQ y (by rw [hRz]; exact hDF ▸ hy)
  obtain ⟨c₁, C, hc₁, hmass⟩ := hs₁.exists_eventually_datum hD hx hDm hDv hm hm1
    (fun t ht y hy => hDO y (hBO (hQB (interior_subset (hs₁Q (.inr hy))))) t ht) hs₁Q hfine' hC
  refine ⟨c₁, C, hc₁, fun K₀ τ₀ τ τ₁ hτ₀ hτ hτ1 hτ₁ => ?_⟩
  -- the monopoles for the first field
  choose W₀ τ' hW using fun t => (D t).exists_isVacuumData (n := fun _ => m)
    (hm.comp contMDiff_snd) fun _ => hm0
  obtain ⟨C₀, hC₀⟩ := hC (fun t => W₀ t 0) (fun t => τ' t 0) fun t => (hW t).1 0
  filter_upwards [hmass, hz.eventually_exists_isMonopolePath hT hRG hs₀ hRz hR.surface_subset
    (min_le_right _ _) (min_le_right _ _) hR.isRigidSurface hD hcore hH hshort hx hDm hDv
    (hDf.trans hKf.symm) hDF hm hm1 rfl hlab' hfine' K₀ hτ₀ (by linarith) hO
    (fun t ht y hy => hDO y hy t ht) hZO hRO hFO hB (fun y hy => interior_mono hQB (hZQ y hy)) hBO
    (τ₂ := 7 * τ) (by linarith) (by linarith) hτ₁ hC, hleg,
    hz.eventually_forall_exists_gaugeField_const hT hRG hs₀ hRz (min_le_right _ _)
      (min_le_right _ _) hR.isRigidSurface hD hcore hH hshort hx (hDv 0 h0) (hDf.trans hKf.symm) hDF
      (hDm.hasMildZeros 0 h0) hm hm1 rfl hlab' ((hW 0).1 0) hfine' C₀, hC₀, eventually_ge_atTop 1]
    with r h1 h2 h3 h4 h5 hr z₀ hz₀ hl v n' A' φ V hst hV hVz W _ _ X p hXm hp hXf hXr
  have hr0 : 0 < r := one_pos.trans_le hr
  have hr1 : 1 ≤ √r := Real.one_le_sqrt.2 hr
  -- the first monopole is a gauge transform of the end of the line
  have hz₁ : IsSmoothField (z₀.1, (√r)⁻¹ • z₀.2) :=
    ⟨hz₀.smooth.1, ((√r)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hz₀.smooth.2⟩
  obtain ⟨γ, hγ, h6, -⟩ := h4 z₀ ((iff_of_frame_eq (q := fun he => IsStationary he u
    (fun _ => (r • (K s₂).field, 0)) z₀) hDf _ _).1 (hDF ▸ hz₀)) hl
      (h5 0 h0 _ ((D 0).isPath_const_of_isStationary hr0 hz₀) _ hz₁ hl fun _ => by simp).2
  have h7 := gaugeField_inv_gaugeField (he := (K 0).isFrame) ((D 0).vector_ne_zero hm1) hγ z₀
  rw [h6] at h7
  -- a path of monopoles from it
  have hop : AreOpposite (X.frame (p 0)) (D 0).frame (X.datum (p 0)).field
      (fun y => (D 0).vector (m y) y) (X.datum (p 0)).perturbation
        fun _ => (r • (D 0).field, 0) := by
    subst hXm
    change AreOpposite _ _ _ _ (fun _ => (X.form (p 0), 0)) _
    rw [hXr 0 h0]
    exact ExactField.areOpposite_smul (hXf 0) X.direction r
  have hstat : IsStationary (X.isLocalFrameOn (p 0)) (X.datum (p 0)).field
      (X.datum (p 0)).perturbation (oppositeField z₀) := by
    refine ⟨⟨hz₀.smooth.1.neg, hz₀.smooth.2⟩, ?_⟩
    rw [hop.symm.gradient (D 0).isFrame (X.isLocalFrameOn (p 0)), hz₀.gradient_eq_zero]
    exact Prod.ext (neg_neg _) neg_zero
  obtain ⟨ζ', hζ'⟩ := h3 k hk (X.comp hp) hXf hXm hXr
  have h8 : X.IsMonopolePath p ((F n).labelSet m ε₁ r x.1.1 k) ζ' := hζ'
  obtain ⟨ξ, hξ, hξ0⟩ := h8.exists_apply_zero_eq hp.continuous.continuousOn
    (fun t _ z hz _ γ hγ => (F n).gaugeField_mem_labelSet hm hm1 (hXm ▸ funext fun y =>
      direction_sum_smul _ (by simpa only [dotProduct, ← sq, hXm] using hm1 y)) hz hγ)
    (x := oppositeField z₀) ⟨_, hz₁, hl, fun y => by simp [oppositeField]⟩ hstat
  have hVz₁ : IsNearbyEnd (K 0).frame (1 / 16) √r A' φ V z₀ :=
    { hDf ▸ hVz with
      norm_le := fun y => (hVz.norm_le y).trans
        (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
      windowMean_le := (hDf ▸ hVz.windowMean_le).trans
        (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)) }
  have hV₁ := ((iff_of_frame_eq (q := fun he => IsSlowlySmall he u (fun _ => v) (fun _ => n') τ √r
    (fun _ _ => 1) fun _ => V) hDf _ (K 0).isFrame).1 hV).mono (τ' := 7 * τ) (by linarith) hr1
  obtain ⟨ξ', U, h9, h10, h11, h12⟩ := h2 v n' A' φ V
    ((iff_of_frame_eq (q := fun he => IsMovingStart he u (fun _ => r • (K s₂).field) (fun _ => v)
      (fun _ => n') K₀ τ₀ √r (fun _ _ => 1) ![] (fun _ => A') fun _ => φ) hDf _ _).1 (hDF ▸ hst)) _
    (inv_mem_gaugeGroup hγ) (h7.symm ▸ hVz₁) X p hXm hp.continuous.continuousOn
    (fun t ht => ⟨hXf t, hXr t ht⟩) ξ hξ ⟨V, hVz.contMDiff, hV₁, fun y _ => by
      rw [hξ0, oppositeField_oppositeField, hVz.form_eq], fun y _ => by
      rw [hξ0, oppositeField_oppositeField, hVz.spinor_eq]⟩
  refine ⟨ξ', U, h9.trans hξ0, h10, h11, fun t ht => ⟨(iff_of_frame_eq (q := fun he =>
    IsNearbyOver he u v n' τ₁ √r A' φ B (U t) (oppositeField (ξ' t))) hDf _ _).2 (h12 t ht),
    h1 X (p t) hXm t ht (hXf t) (hXr t ht) (ξ' t) (h10.1 t ht).1 (h10.1 t ht).2.1.1.toIsStationary⟩⟩

end SeibergWitten.HeegaardPlug
