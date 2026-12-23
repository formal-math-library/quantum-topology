/-
Open handlebodies with gradient-like fields.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.NodeFunction
import Canon.Lemmas.Manifold.FrameIdentification.OpenPiece
import Canon.Lemmas.Manifold3.Proofs.CollarRayChart
import Canon.Lemmas.Manifold3.Proofs.OpenHandlebodyExists

/-!
# Existence of gradient-like fields

Every family of attaching circles belongs to an open handlebody with a gradient-like field.  The
handlebody is the lower part of a flow, with the field of the flow.

## Main results

* `Manifold3.exists_collarHeight`: a function on the lower part that is the time near the surface.
* `Manifold3.exists_isHandlebodyField_collarLow`: the field of the flow is gradient-like.
* `Manifold3.exists_isHandlebodyField`: the handlebody and the field.
-/

open Set Function Filter Topology Canon
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

open FloerAnalysis

section MiddleSurface

variable {M : Canon.ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

/-- The lines of the collar are trajectories. -/
theorem isMIntegralCurve_collar (p : m.surface.carrier) :
    IsMIntegralCurve (I := 𝓡 3) (fun t => m.collar (p, t)) fun y => H.field y := by
  simpa only [m.flow_collar, add_zero] using H.isFlow.isIntegralCurve (m.collar (p, 0))

/-- A function on the lower part increases along the field, and is the time near the surface. -/
theorem exists_collarHeight : ∃ h : M.carrier → ℝ,
    (∀ x ∈ H.lowPart, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ h x) ∧
    (∀ x ∈ H.lowPart, H.field x ≠ 0 → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) h x (H.field x)) ∧
    (∀ p t, -1 ≤ t → h (m.collar (p, t)) = t) ∧
    ∀ x ∉ m.collar '' (univ ×ˢ Ici (-1)), h x < -1 := by
  obtain ⟨f, hf, hpos, -⟩ := FloerAnalysis.SpinClass.exists_function_cut m
  obtain ⟨B, hB⟩ := (isCompact_univ (X := M.carrier)).bddAbove_image hf.continuous.continuousOn
  set f₀ : M.carrier → ℝ := fun x => f x - (B + 2)
  have hf₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₀ := hf.sub contMDiff_const
  have hpos₀ (x) (hx : H.field x ≠ 0) : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f₀ x (H.field x) := by
    have h1 := (H.isFlow.hasDerivAt_comp (hf₀.mdifferentiable (by simp)) x 0).unique
      ((H.isFlow.hasDerivAt_comp (hf.mdifferentiable (by simp)) x 0).sub_const _)
    rw [H.isFlow.map_zero] at h1
    exact h1 ▸ hpos x hx
  have hle (x) : f₀ x ≤ -2 := by
    have : f x ≤ B := hB ⟨x, trivial, rfl⟩
    simp only [f₀]
    linarith
  set ρ : ℝ → ℝ := fun t => Real.smoothTransition (t + 2)
  have hρ : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  have hρ0 (t) (ht : t ≤ -2) : ρ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hρ1 (t) (ht : -1 ≤ t) : ρ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  set g : m.surface.carrier × ℝ → ℝ := fun z => ρ z.2 * z.2 + (1 - ρ z.2) * f₀ (m.collar z)
  set h : M.carrier → ℝ := extend m.collar g f₀
  have hcol (z) : h (m.collar z) = g z := m.injective.extend_apply g f₀ z
  have hoff (x) (hx : x ∉ range m.collar) : h x = f₀ x := extend_apply' g f₀ x hx
  have hnear : ∀ x ∈ H.lowPart, x ∉ range m.collar → h =ᶠ[𝓝 x] f₀ := fun x hx hxr => by
    have hxl : x ∈ H.lowGraph := (m.mem_lowGraph_union_highGraph_iff.2 hxr).resolve_right
      (m.isTame.notMem_highGraph ⟨x, hx⟩)
    filter_upwards [m.eventually_lt_of_mem_lowGraph hxl (-2)] with y hy
    by_cases hyr : y ∈ range m.collar
    · obtain ⟨⟨p, t⟩, rfl⟩ := hyr
      rw [hcol]
      simp [g, hρ0 t (hy p t rfl).le]
    · exact hoff y hyr
  have hgs : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ) ∞ g := by
    have h1 : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ) ∞ fun z : m.surface.carrier × ℝ => ρ z.2 :=
      hρ.contMDiff.comp contMDiff_snd
    exact (h1.mul contMDiff_snd).add
      ((contMDiff_const.sub h1).mul (hf₀.comp m.isLocalDiffeomorph.contMDiff))
  have hs : ∀ x ∈ H.lowPart, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ h x := fun x hx => by
    by_cases hxr : x ∈ range m.collar
    · refine (hgs.contMDiffAt.comp x (m.contMDiffAt_coords hxr)).congr_of_eventuallyEq ?_
      filter_upwards [m.isLocalDiffeomorph.isOpen_range.mem_nhds hxr] with y hy
      obtain ⟨z, rfl⟩ := hy
      simp [hcol]
    · exact (hf₀ x).congr_of_eventuallyEq (hnear x hx hxr)
  refine ⟨h, hs, fun x hx hx0 => ?_, fun p t ht => ?_, fun x hx => ?_⟩
  · by_cases hxr : x ∈ range m.collar
    · obtain ⟨⟨p, t⟩, rfl⟩ := hxr
      have h1 : HasDerivAt (fun s => h (m.collar (p, s)))
          (differential (𝓡 3) 𝓘(ℝ, ℝ) h (m.collar (p, t)) (H.field (m.collar (p, t)))) t := by
        have h2 : HasFDerivAt (fun s => h (m.collar (p, s)))
            ((differential (𝓡 3) 𝓘(ℝ, ℝ) h (m.collar (p, t))).comp
              ((1 : ℝ →L[ℝ] ℝ).smulRight (H.field (m.collar (p, t))))) t :=
          hasMFDerivAt_iff_hasFDerivAt.1 (((hs _ hx).mdifferentiableAt (by simp)).hasMFDerivAt.comp
            t (isMIntegralCurve_collar m p t))
        simpa using h2.hasDerivAt
      have h3 := hρ.differentiable (by simp) t |>.hasDerivAt
      have h4 := H.isFlow.hasDerivAt_comp (hf₀.mdifferentiable (by simp)) (m.collar (p, 0)) t
      simp only [m.flow_collar, add_zero] at h4
      have h5 := h1.unique (((h3.mul (hasDerivAt_id t)).add ((h3.const_sub 1).mul h4)
        ).congr_of_eventuallyEq (Eventually.of_forall fun s => hcol (p, s)))
      have h6 : 0 ≤ deriv ρ t * (t - f₀ (m.collar (p, t))) := by
        rcases lt_or_ge t (-2) with ht | ht
        · have h7 : ρ =ᶠ[𝓝 t] fun _ => 0 := by
            filter_upwards [Iio_mem_nhds ht] with s hs using hρ0 s (le_of_lt hs)
          simp [h7.deriv_eq]
        · have h7 : Monotone ρ := fun s s' h => Real.smoothTransition.monotone (by linarith)
          exact mul_nonneg h7.deriv_nonneg (by linarith [hle (m.collar (p, t))])
      have h8 : 0 < ρ t * 1 + (1 - ρ t) * differential (𝓡 3) 𝓘(ℝ, ℝ) f₀ (m.collar (p, t))
          (H.field (m.collar (p, t))) :=
        convex_Ioi (0 : ℝ) one_pos (hpos₀ _ hx0) (Real.smoothTransition.nonneg (t + 2))
          (sub_nonneg.2 (Real.smoothTransition.le_one (t + 2))) (add_sub_cancel _ _)
      rw [h5]
      simp only [id]
      linarith
    · rw [differential, (hnear x hx hxr).mfderiv_eq]
      exact hpos₀ x hx0
  · rw [hcol]
    simp [g, hρ1 t ht]
  · by_cases hxr : x ∈ range m.collar
    · obtain ⟨⟨p, t⟩, rfl⟩ := hxr
      have ht : t < -1 := not_le.1 fun h => hx ⟨(p, t), ⟨trivial, h⟩, rfl⟩
      rw [hcol]
      exact convex_Iio (-1 : ℝ) ht ((hle (m.collar (p, t))).trans_lt (by norm_num))
        (Real.smoothTransition.nonneg (t + 2))
        (sub_nonneg.2 (Real.smoothTransition.le_one (t + 2))) (add_sub_cancel _ _)
    · rw [hoff x hxr]
      linarith [hle x]

end MiddleSurface

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a : Fin d → Circle → S} {z : S}

/-- **The field of the lower part of a flow** is gradient-like. -/
theorem exists_isHandlebodyField_collarLow (ha : IsAttachingFamily a z)
    {M : Canon.ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)
    (Φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ m.surface.carrier) (q : Fin d ≃ H.zeros 1)
    (hq : ∀ i, Φ '' range (a i) = m.comingFrom (q i).1)
    (hk : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      fun x : S × ℝ => m.collarLow (Φ x.1, x.2)) :
    ∃ c e, IsHandlebodyField a z (fun x => m.collarLow (Φ x.1, x.2))
      (fun y : H.lowPart => H.field y) c e := by
  have hfix : ∀ {j p}, p ∈ H.zeros j → ∀ l : Filter ℝ, Tendsto (fun t => H.flow t p) l (𝓝 p) :=
    fun hp l => tendsto_const_nhds.congr fun t => (H.flow_zero_eq hp t).symm
  -- the zeros
  let c' : Option (Fin d) → M.carrier := fun i => i.elim H.source fun i => (q i).1
  have hc' : ∀ i, c' i ∈ H.zeros (i.elim 0 fun _ => 1)
    | none => H.mem_zeros_zero_iff.2 rfl
    | some i => (q i).2
  have hlow : ∀ i, c' i ∈ H.lowPart
    | none => H.source_mem_lowPart
    | some i => H.mem_lowPart_of_mem_lowGraph (.inr ⟨_, (q i).2, hfix (q i).2 _⟩)
  have hinj : Injective c'
    | none, none, _ => rfl
    | none, some i, h => absurd h.symm (H.ne_source_of_mem_zeros_one (q i).2)
    | some i, none, h => absurd h (H.ne_source_of_mem_zeros_one (q i).2)
    | some i, some j, h => congrArg some (q.injective (Subtype.ext h))
  have hzero : ∀ {x p : M.carrier}, x ∈ H.lowPart → Tendsto (fun t => H.flow t x) atBot (𝓝 p) →
      ∃ i, c' i = p := fun {x p} hx h => by
    rcases H.exists_tendsto_atBot_of_mem_lowPart hx with h' | ⟨p', hp', h'⟩
    · exact ⟨none, tendsto_nhds_unique h' h⟩
    · refine ⟨some (q.symm ⟨p', hp'⟩), ?_⟩
      simpa [c'] using tendsto_nhds_unique h' h
  -- the trajectories out of them
  let K : Option (Fin d) → Set m.surface.carrier :=
    fun i => i.elim {Φ z} fun i => m.comingFrom (q i).1
  have hz : Φ z ∈ m.comingFrom H.source := by
    rcases H.exists_tendsto_atBot_of_mem_lowPart (m.collar_mem_lowPart (Φ z, 0)) with h | ⟨p, hp, h⟩
    · simp only [← m.collar_eq_flow] at h
      exact h
    · obtain ⟨i, hi⟩ := q.surjective ⟨p, hp⟩
      obtain rfl : (q i).1 = p := congrArg Subtype.val hi
      simp only [← m.collar_eq_flow] at h
      obtain ⟨z', hz', h'⟩ := (hq i).ge h
      obtain rfl := Φ.injective h'
      exact absurd (mem_iUnion.2 ⟨i, hz'⟩) ha.2.2.2
  have hK : ∀ i, IsCompact (K i)
    | none => isCompact_singleton
    | some i => by
      show IsCompact (m.comingFrom (q i).1)
      exact hq i ▸ (isCompact_range (ha.1 i).isEmbedding.continuous).image Φ.continuous
  have hKc : ∀ i, ∀ p ∈ K i, p ∈ m.comingFrom (c' i) := by
    rintro (_ | i) p hp
    · obtain rfl := hp
      exact hz
    · exact hp
  have he : ∀ i, ∃ e, IsRayChart m.collar (fun y => H.field y) (K i) (c' i)
      (i.elim 0 fun _ => 1) e
    | none => exists_isRayChart_source m (H.mem_zeros_zero_iff.2 rfl) hz
    | some i => exists_isRayChart_saddle m (q i).2
  choose e he using he
  -- disjoint neighbourhoods of the trajectories
  have hlim : ∀ i, ∀ x ∈ insert (c' i) (m.collar '' (K i ×ˢ Iic 1)),
      Tendsto (fun t => H.flow t x) atBot (𝓝 (c' i)) := by
    rintro i _ (rfl | ⟨⟨p, t⟩, ⟨hp, -⟩, rfl⟩)
    · exact hfix (hc' i) _
    · rw [m.collar_eq_flow, H.toLinearZeroFlow.tendsto_atBot_flow_iff]
      simpa only [← m.collar_eq_flow] using
        (show Tendsto (fun t => m.collar (p, t)) atBot (𝓝 (c' i)) from hKc i p hp)
  obtain ⟨W, hW, hWd⟩ := Pairwise.exists_mem_filter_basis_of_disjoint
    (l := fun i => 𝓝ˢ (insert (c' i) (m.collar '' (K i ×ˢ Iic 1))))
    (fun i j hij => (SeparatedNhds.of_isCompact_isCompact
      ((he i).isCompact m.isLocalDiffeomorph.contMDiff.continuous (hK i))
      ((he j).isCompact m.isLocalDiffeomorph.contMDiff.continuous (hK j))
      (disjoint_left.2 fun x hx hx' => hij
        (hinj (tendsto_nhds_unique (hlim i x hx) (hlim j x hx'))))).disjoint_nhdsSet)
    fun i => hasBasis_nhdsSet _
  obtain ⟨h, hs, hpos, htime, hlt⟩ := exists_collarHeight m
  have hval (y : H.lowPart) : mfderiv (𝓡 3) (𝓡 3) (Subtype.val : H.lowPart → M.carrier) y =
      ContinuousLinearMap.id ℝ _ := Manifold.mfderiv_opens_subtype_val _ y
  refine ⟨fun i => ⟨c' i, hlow i⟩, fun i => ((e i).restr (W i)).subtypeRestr ⟨⟨c' i, hlow i⟩⟩,
    Manifold.contMDiff_opens_vectorField H.contMDiff_field, fun x => ?_, fun y hy => ?_,
    fun i => (he i).restr (f := Φ) ?_ (fun p t => rfl) _ (hW i).1 (hW i).2, fun i j hij => ?_,
    fun i p hp => ?_, fun y => h y, fun y => (hs y y.2).comp y (contMDiff_subtype_val y),
    fun y hy => ?_, fun p t ht => htime _ _ ht, fun y hy => hlt y fun ⟨x, hx, hxy⟩ => hy ?_⟩
  · have h1 := (((hk x).mdifferentiableAt (by simp)).hasMFDerivAt).comp x.2
      ((hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) x.1 x.2).prodMk (hasMFDerivAt_id x.2))
    have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : H.lowPart → M.carrier)
        (m.collarLow (Φ x.1, x.2)) :=
      (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
    have h3 := DFunLike.congr_fun (hasMFDerivAt_unique (h2.hasMFDerivAt.comp x.2 h1)
      (isMIntegralCurve_collar m (Φ x.1) x.2)) (1 : ℝ)
    rw [hval] at h3
    have h4 : (show EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (fun x : S × ℝ => m.collarLow (Φ x.1, x.2)) x
          ((0 : ℂ), (1 : ℝ))) = (1 : ℝ) • H.field (m.collar (Φ x.1, x.2)) := h3
    exact (h4.trans (one_smul ℝ _)).symm
  · obtain ⟨j, hj⟩ := H.exists_mem_zeros y hy
    obtain ⟨i, hi⟩ := hzero y.2 (hfix hj _)
    exact ⟨i, Subtype.ext hi⟩
  · rcases i with _ | i
    · rintro _ rfl
      rfl
    · exact fun p hp => (hq i).le ⟨p, hp, rfl⟩
  · refine disjoint_left.2 fun y hy hy' => ?_
    rw [OpenPartialHomeomorph.subtypeRestr_source, mem_preimage,
      OpenPartialHomeomorph.restr_source' _ _ (hW _).1] at hy hy'
    exact disjoint_left.1 (hWd hij) hy.2 hy'.2
  · obtain ⟨p', hp', h'⟩ := (hq i).ge (show Φ p ∈ m.comingFrom (q i).1 from
      (continuous_subtype_val.tendsto _).comp hp)
    exact Φ.injective h' ▸ hp'
  · have h1 := Published2.Links.Intersection.mfderiv_comp_opens_val (IA := 𝓡 3) (IN := 𝓘(ℝ, ℝ)) h
      H.lowPart y
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (H.field y)) h1).symm ▸
      hpos y y.2 hy
  · exact ⟨(Φ.symm x.1, x.2), ⟨trivial, hx.2⟩, Subtype.ext (by
      show m.collar (Φ (Φ.symm x.1), x.2) = y
      rw [Φ.apply_symm_apply, Prod.mk.eta, hxy])⟩

/-- **Handlebodies with gradient-like fields exist.** -/
theorem exists_isHandlebodyField (hS : _root_.Surface.IsOfType S d 0 0)
    (ha : IsAttachingFamily a z) (oS : Manifold.Orientation 𝓘(ℝ, ℂ) S) :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : T2Space V) (_ : SecondCountableTopology V)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) V) (_ : IsManifold (𝓡 3) ∞ V)
      (oV : Manifold.Orientation (𝓡 3) V) (k : S × ℝ → V) (w : ∀ y : V, TangentSpace (𝓡 3) y)
      (c : Option (Fin d) → V)
      (e : Option (Fin d) → OpenPartialHomeomorph V (EuclideanSpace ℝ (Fin 3))),
      IsOpenHandlebody oS oV a k ∧ IsHandlebodyField a z k w c e := by
  obtain ⟨M, H, m, Φ, q, oV, h, hq⟩ := exists_isOpenHandlebody_lowPart hS ha oS
  obtain ⟨c, e, he⟩ := exists_isHandlebodyField_collarLow ha m Φ q hq h.isLocalDiffeomorph
  exact ⟨H.lowPart, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oV,
    _, _, c, e, h, he⟩

end Manifold3
