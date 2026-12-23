/-
Paths near one without low discs for the hat flavour have none, over nearby marked surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.HatDatum
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.NearbyLimits
import Canon.Lemmas.FurtherNotions.NearbyChoices.Convergence
import Canon.Lemmas.FurtherProofs.ContactClass.HatPerturbations.Proofs.Carried

/-!
# Low discs over nearby marked surfaces

Let a path over a marked surface have no low discs for the hat flavour.  Then the nearly symmetric
paths near it, over nearby marked surfaces, have none either.  Their data may vary: they need only
be the complex structure on one neighbourhood of the diagonal.

## Main results

* `RefinedNotions.SignedNaturality.hasNoLowDiscs_carried`: the condition is carried to nearby surfaces.
* `RefinedNotions.SignedNaturality.isSmooth_and_exists_nonneg_isDomain`: discs of pulled back paths.
* `RefinedNotions.SignedNaturality.exists_nhds_hasNoLowHatDiscs`: the condition is open.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.SymFamily
  FurtherTheory.FloerNaturality StatementNotions FurtherProofs.ContactClass
  FurtherProofs.FloerNaturality

noncomputable section

namespace RefinedNotions.SignedNaturality

section Carried

variable {D : PointedDiagram} {S : Set D.Generator} {z : D.Surface}
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {A : AnalyticData D} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : E → Type}
  [∀ a, TopologicalSpace (R a)] [∀ a, ChartedSpace ℂ (R a)] [∀ a, RiemannSurface (R a)]
  [∀ a, Nonempty (R a)] {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
    𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (R a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : R a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {a₀ a : E} {W : Set (SymmetricProductSpace D.Surface D.d)} {r : ℝ}

/-- **Paths without low discs are carried to such paths** over nearby surfaces. -/
theorem hasNoLowDiscs_carried
    (hlow : HasNoLowDiscs .hat (range ∘ D.lower) (range ∘ D.upper) z (Subtype.val '' S) J)
    (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W) (hWV : W ⊆ A.nearDiagonal)
    (hr : ball a₀ r ⊆ U) (ha : a ∈ ball a₀ r) (hh : IsOrientationPreservingOn (h a) univ) :
    HasNoLowDiscs .hat (range ∘ (D.pushforward (h a) hh).lower)
      (range ∘ (D.pushforward (h a) hh).upper) (h a z)
      (Subtype.val '' (D.pushGenerator (h a) hh '' S)) (pullbackPath (Φ a).symm J) := by
  rw [hasNoLowDiscs_hat_iff] at hlow ⊢
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ φ' μ hμ0 hμ hφ' u' hu' c
  obtain ⟨φ, rfl, u, hu, huΦ, -⟩ :=
    exists_mem_moduliSpace_of_carried (p := 2) hF hWV hr ha hh hu'
  have h1 := hlow x.1 ⟨x, hx, rfl⟩ y.1 ⟨y, hy, rfl⟩ φ μ hμ0
    ((D.isMaslovIndex_pushClass_iff (h a) hh x y φ μ).1 hμ) (isHatPiece_of_pushClass hφ') u hu
  refine Eq.trans ?_ (hu'.2.choose.1 StripPath.bottomPoint rfl)
  rw [← huΦ, ← huΦ, h1, h1]

end Carried

variable {D : PointedDiagram} {S : Set D.Generator} {m : Fin D.k}

/-- The condition on one marked surface, read on the image of another one. -/
theorem hasNoLowHatDiscs_of_pushforward (X Y : MarkedSurface D.Surface)
    (hh : IsOrientationPreservingOn (X.map.symm.trans Y.map) univ)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Y.Carrier D.d)}
    (hlow : HasNoLowDiscs .hat
      (range ∘ ((markedDiagram D X).pushforward (X.map.symm.trans Y.map) hh).lower)
      (range ∘ ((markedDiagram D X).pushforward (X.map.symm.trans Y.map) hh).upper)
      (X.map.symm.trans Y.map ((markedDiagram D X).w m))
      (Subtype.val '' ((markedDiagram D X).pushGenerator (X.map.symm.trans Y.map) hh ''
        (markedGenerator D X '' S))) J) : HasNoLowHatDiscs S m Y J := by
  have hc : ∀ c : Fin D.d → Circle → D.Surface,
      (range ∘ fun i => ⇑(X.map.symm.trans Y.map) ∘ (⇑X.map ∘ c i)) =
        range ∘ fun i => ⇑Y.map ∘ c i := fun c => funext fun i => congrArg range
    (funext fun t => congrArg Y.map (X.map.symm_apply_apply (c i t)))
  have hG : (Subtype.val '' ((markedDiagram D X).pushGenerator (X.map.symm.trans Y.map) hh ''
      (markedGenerator D X '' S)) : Set (SymmetricProductSpace Y.Carrier D.d)) =
      Subtype.val '' (markedGenerator D Y '' S) := by
    rw [image_image, image_image, image_image]
    exact image_congr fun x _ => pushGenerator_markedGenerator X Y hh x
  have hz : X.map.symm.trans Y.map ((markedDiagram D X).w m) = (markedDiagram D Y).w m :=
    congrArg Y.map (X.map.symm_apply_apply (D.w m))
  rw [hG, hz] at hlow
  have key : ∀ {a b a' b' : Fin D.d → Set Y.Carrier}, a = a' → b = b' →
      HasNoLowDiscs .hat a b ((markedDiagram D Y).w m)
        (Subtype.val '' (markedGenerator D Y '' S)) J →
      HasNoLowDiscs .hat a' b' ((markedDiagram D Y).w m)
        (Subtype.val '' (markedGenerator D Y '' S)) J := by
    rintro _ _ _ _ rfl rfl h
    exact h
  exact key (hc D.lower) (hc D.upper) hlow

variable {c : ℝ → MarkedSurface D.Surface} {A : AnalyticData D}
  {V : Set (SymmetricProductSpace D.Surface D.d)} {τ : ℝ → ℝ}
  {W : Set (SymmetricProductSpace (c 0).Carrier D.d)}
  {Φ : ∀ a, SymmetricProductSpace (c 0).Carrier D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
    𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (c (τ a)).Carrier D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : (c (τ a)).Carrier => TangentSpace 𝓘(ℝ, ℂ) x}

section Pulled

variable (hW : W ⊆ symmetricHomeomorph (c 0).map '' V)
  (hF : IsTrivialisedFamily (T := fun a => (c (τ a)).Carrier)
    (fun a => (c 0).map.symm.trans (c (τ a)).map) Φ (markedData (c 0) A).metric g' univ 0 W)

include hW hF

/-- A path that is the complex structure on the image of `V` is pulled back to one that is the
pulled back complex structure on the image of `V`. -/
theorem pullbackPath_eq_of_marked {t : ℝ} {q : SurfacePath D (c (τ t))}
    (hq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ symmetricHomeomorph (c (τ t)).map '' V, ∀ v : Fin D.d → ℂ,
      q s x v = Complex.I • v) : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ symmetricHomeomorph (c 0).map '' V,
    pullbackPath (Φ t) q s x =
      pullbackPath (Φ t) (complexStructurePath (SymmetricProductSpace (c (τ t)).Carrier D.d)) s x :=
  fun s hs x hx => by
  have hΦx : Φ t x ∈ symmetricHomeomorph (c (τ t)).map '' V := by
    rw [← image_image_marking V (c 0) (c (τ t)), ← (hF.isInducedOff hW (mem_univ t)).image_eq]
    exact mem_image_of_mem _ hx
  refine ContinuousLinearMap.ext fun v => mfderiv_injective (Φ t) x ?_
  rw [intertwines_pullbackPath, intertwines_pullbackPath]
  exact hq s hs _ hΦx _

/-- **Discs of a pulled back path.**  If a path of some data over a nearby marked surface is the
complex structure on the image of `V`, the discs of the path that it is pulled back to are smooth up
to the boundary, have exponential ends and have domains without negative coefficient. -/
theorem isSmooth_and_exists_nonneg_isDomain (hV : IsOpen V) (hVA : V ⊆ A.nearDiagonal) {t : ℝ}
    {A' : AnalyticData D} {q : SurfacePath D (c (τ t))} (hqA : (markedData (c (τ t)) A').IsPath q)
    (hq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ symmetricHomeomorph (c (τ t)).map '' V, ∀ v : Fin D.d → ℂ,
      q s x v = Complex.I • v) {x y : (markedDiagram D (c 0)).Generator}
    {φ : Cls (markedDiagram D (c 0)).lower (markedDiagram D (c 0)).upper x y}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (c 0).Carrier D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (pullbackPath (Φ t) q)
      (torus (range ∘ (markedDiagram D (c 0)).lower))
      (torus (range ∘ (markedDiagram D (c 0)).upper)) x.1 y.1 φ) :
    (IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
      HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1) ∧
    ∃ f, IsDomain (range ∘ (markedDiagram D (c 0)).lower)
        (range ∘ (markedDiagram D (c 0)).upper) φ f ∧
      ∀ p ∈ offCurves (range ∘ (markedDiagram D (c 0)).lower)
        (range ∘ (markedDiagram D (c 0)).upper), 0 ≤ f p := by
  have hWA : W ⊆ (markedData (c 0) A).nearDiagonal := by
    rw [nearDiagonal_markedData]
    exact hW.trans (image_mono hVA)
  have hoff : ∀ z ∉ W, Φ t z = symmetricHomeomorph ((c 0).map.symm.trans (c (τ t)).map) z := by
    intro z hz
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective z
    exact (hF.apply_of_notMem _ (mem_univ t) p hz).trans (symmetricMap_mk _ p).symm
  constructor
  · have hmaps : ∀ {e : Fin D.d → Circle → D.Surface},
        torus (range ∘ fun i => (c 0).map ∘ e i) ⊆
          torus (range ∘ (markedDiagram D (c 0)).lower) ∪
            torus (range ∘ (markedDiagram D (c 0)).upper) →
        MapsTo (Φ t) (torus (range ∘ fun i => (c 0).map ∘ e i))
          (torus (range ∘ fun i => (c (τ t)).map ∘ e i)) := by
      intro e he z hz
      rw [hoff z fun hzW => disjoint_left.1 (markedData (c 0) A).disjoint_closure
        (subset_closure (hWA hzW)) (he hz)]
      have h1 := (markedDiagram D (c 0)).mapsTo_push ((c 0).map.symm.trans (c (τ t)).map) _ hz
      have hc : (range ∘ fun i => ⇑((c 0).map.symm.trans (c (τ t)).map) ∘ (⇑(c 0).map ∘ e i)) =
          range ∘ fun i => ⇑(c (τ t)).map ∘ e i := funext fun i => congrArg range
        (funext fun s => congrArg (c (τ t)).map ((c 0).map.symm_apply_apply (e i s)))
      exact hc ▸ h1
    exact isSmoothUpToBoundary_and_hasExponentialEnds_of_intertwines (markedData (c (τ t)) A')
      (intertwines_pullbackPath (Φ t) q) hqA (hmaps subset_union_left) (hmaps subset_union_right)
      x.2 y.2 hu.2.1 hu.2.2.2
  · obtain ⟨-, ⟨-, -, -, -, -, hT, hg⟩, -⟩ := (markedData (c 0) A).exists_isNearlySymmetric
    obtain ⟨-, ⟨-, -, hV', hdiag', hBV', hT', -⟩, -⟩ :=
      (markedData (c 0) A').exists_isNearlySymmetric
    have hball : t ∈ ball (0 : ℝ) (|t| + 1) := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      exact lt_add_one _
    have hVo : IsOpen (symmetricHomeomorph (c 0).map '' V) :=
      (symmetricHomeomorph (c 0).map).isOpenMap V hV
    refine hF.exists_nonneg_isDomain (subset_univ _) hball
      (V := symmetricHomeomorph (c 0).map '' V ∪ (markedData (c 0) A').nearDiagonal)
      (fun k => ((markedDiagram D (c 0)).isClosed_circles k).1)
      (fun k => ((markedDiagram D (c 0)).isClosed_circles k).2)
      (markedData (c 0) A').meetsEveryRegion
      ⟨hVo.union hV', hdiag'.trans subset_union_right, hBV'.trans subset_union_right,
        disjoint_union_left.2 ⟨hT.mono_left ?_, hT'⟩, hg⟩ (hW.trans subset_union_left)
      (fun s hs z hz => ?_) hu
    · rw [nearDiagonal_markedData]
      exact image_mono hVA
    by_cases hzV : z ∈ symmetricHomeomorph (c 0).map '' V
    · exact pullbackPath_eq_of_marked hW hF hq s hs z hzV
    have hΦz : Φ t z ∈ (markedData (c (τ t)) A').nearDiagonal := by
      rw [hoff z fun h => hzV (hW h), nearDiagonal_markedData,
        ← image_image_marking A'.nearDiagonal (c 0) (c (τ t)), ← nearDiagonal_markedData (c 0) A']
      exact mem_image_of_mem _ (hz.resolve_left hzV)
    refine ContinuousLinearMap.ext fun v => mfderiv_injective (Φ t) z ?_
    rw [intertwines_pullbackPath, intertwines_pullbackPath]
    exact hqA.2.1 s hs _ hΦz _

end Pulled

/-- **Openness.**  Near a path without low discs for the hat flavour the paths of all data that are
the complex structure on the image of `V` have no low discs, either. -/
theorem exists_nhds_hasNoLowHatDiscs (hk : D.k = 1)
    (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S)
    (hanti : FlavourLevels.HasDomainAntichain D S) (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin D.d → D.Surface | ¬ Injective p} ⊆ V)
    (hVA : V ⊆ A.nearDiagonal) {J₀ : SurfacePath D (c 0)} (hJ₀ : (markedData (c 0) A).IsPath J₀)
    (hlow : HasNoLowHatDiscs S m (c 0) J₀) (hW : W ⊆ symmetricHomeomorph (c 0).map '' V)
    (hF : IsTrivialisedFamily (T := fun a => (c (τ a)).Carrier)
      (fun a => (c 0).map.symm.trans (c (τ a)).map) Φ (markedData (c 0) A).metric g' univ 0 W) :
    ∃ O ∈ 𝓝 J₀, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (A' : AnalyticData D) (q : SurfacePath D (c (τ t))),
      (markedData (c (τ t)) A').IsPath q →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ symmetricHomeomorph (c (τ t)).map '' V, ∀ v : Fin D.d → ℂ,
        q s x v = Complex.I • v) →
      pullbackPath (Φ t) q ∈ O → HasNoLowHatDiscs S m (c (τ t)) q := by
  have : CompactSpace (c 0).Carrier :=
    inferInstanceAs (CompactSpace (markedDiagram D (c 0)).Surface)
  have : CompactSpace (SymmetricProductSpace (c 0).Carrier D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let T : Set (SurfacePath D (c 0)) := PathSpace.smoothPaths (Fin D.d → ℂ) fun _ _ => univ
  have hT : ∀ {K : SurfacePath D (c 0)}, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) K → K ∈ T :=
    fun hK => ⟨(isAlmostComplexPath_iff_contDiffOn_coefficients.1 hK).2, fun _ _ _ => mem_univ _⟩
  let good : Set (ℝ × SurfacePath D (c 0)) := {i | ∃ (A' : AnalyticData D)
    (q : SurfacePath D (c (τ i.1))), (markedData (c (τ i.1)) A').IsPath q ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ symmetricHomeomorph (c (τ i.1)).map '' V, ∀ v : Fin D.d → ℂ,
        q s x v = Complex.I • v) ∧ pullbackPath (Φ i.1) q = i.2}
  have hcount : (𝓝[T] J₀).IsCountablyGenerated :=
    FurtherNotions.isCountablyGenerated_nhdsWithin_smoothPaths (hT hJ₀.1)
  have H : IsNearbyOn (D := markedDiagram D (c 0)) (R := fun a => (c (τ a)).Carrier)
      (symmetricHomeomorph (c 0).map '' V) Φ (Prod.fst : ℝ × SurfacePath D (c 0) → ℝ) Prod.snd 0 J₀
      ((𝓝 0 ×ˢ 𝓝[T] J₀) ⊓ 𝓟 good) := by
    have hgood : ∀ᶠ i in (𝓝 0 ×ˢ 𝓝[T] J₀) ⊓ 𝓟 good, i ∈ good :=
      mem_inf_of_right (mem_principal_self _)
    refine ⟨tendsto_fst.mono_left inf_le_left,
      (tendsto_snd.mono_left inf_le_left).mono_right nhdsWithin_le_nhds, ?_, ?_, ?_⟩ <;>
    filter_upwards [hgood] with ⟨t, P⟩ ⟨A', q, hqA, hq, hP⟩
    · exact hP ▸ (isAlmostComplexPath_iff (intertwines_pullbackPath (Φ t) q)).1 hqA.1
    · exact hP ▸ pullbackPath_eq_of_marked hW hF hq
    · exact fun x y φ u hu => isSmooth_and_exists_nonneg_isDomain hW hF hV hVA hqA hq (hP ▸ hu)
  have hVA' : symmetricHomeomorph (c 0).map '' V ⊆ (markedData (c 0) A).nearDiagonal := by
    rw [nearDiagonal_markedData]
    exact image_mono hVA
  have hev := H.eventually_hasNoLowDiscs (D := markedDiagram D (c 0)) hF hW
    ((symmetricHomeomorph (c 0).map).isOpenMap V hV) ?_ hVA' hJ₀ hk (isClassClosed_marked (c 0) hS)
    (hanti.pushforward (c 0).map (c 0).isOrientationPreservingOn
      fun _ => (markedGenerator D (c 0)).injective.mem_set_image.symm) hlow
  · rw [eventually_inf_principal, eventually_prod_iff] at hev
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := hev
    refine ⟨{P | P ∈ T → pb P}, eventually_nhdsWithin_iff.1 hpb,
      hpa.mono fun t ht A' q hqA hq hqO => ?_⟩
    have hac := (isAlmostComplexPath_iff (intertwines_pullbackPath (Φ t) q)).1 hqA.1
    have hh : IsOrientationPreservingOn ((c 0).map.symm.trans (c (τ t)).map) univ :=
      hF.isOrientationPreservingOn (mem_univ t)
        (markedData (c 0) A).toNearlySymmetricData.metric_mul_I
    have hball : t ∈ ball (0 : ℝ) (|t| + 1) := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      exact lt_add_one _
    have h1 := hasNoLowDiscs_carried (hab ht (hqO (hT hac)) ⟨A', q, hqA, hq, rfl⟩) hF
      (hW.trans hVA') (subset_univ _) hball hh
    rw [show pullbackPath (Φ t).symm (pullbackPath (Φ t) q) = q from transport_pullbackPath q] at h1
    exact hasNoLowHatDiscs_of_pushforward (c 0) (c (τ t)) hh h1
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨SymmetricProductSpace.mk ((c 0).map.symm ∘ p),
      hdiag ⟨_, fun h => hp h.of_comp, rfl⟩, ?_⟩
    refine (symmetricMap_mk _ _).trans (congrArg SymmetricProductSpace.mk ?_)
    exact funext fun k => (c 0).map.apply_symm_apply (p k)

end RefinedNotions.SignedNaturality
