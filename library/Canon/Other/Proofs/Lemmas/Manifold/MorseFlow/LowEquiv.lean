import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Regions
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleExtension
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Tame
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local

/-!
# Identifications of lower parts commuting with the flows

An identification of the lower parts of two flows with one source and one sink is a homeomorphism
commuting with the flows which is a diffeomorphism, preserving orientations, away from the
sources. A diffeomorphism of the punctured lower parts commuting with the flows always extends to
one: near a source every orbit is a ray, and a compact set of points coming from a source is
carried backwards uniformly into every neighbourhood of it.

## Main definitions

* `HeegaardFlow.source H`: the source;
* `HeegaardFlow.LowEquiv H₁ H₂`: identifications of the lower parts.

## Main results

* `HeegaardFlow.exists_lowEquiv`: the extension over the sources.
-/

noncomputable section

open Set Filter Real
open scoped Manifold ContDiff Topology

namespace Canon.HeegaardFlow

variable {M : ClosedOrientedManifold 3} (H : HeegaardFlow M)

/-- The source. -/
def source : M.carrier := (Finset.card_eq_one.1 H.card_zeros_zero).choose

/-- The source is the only zero of index zero. -/
theorem mem_zeros_zero_iff {x : M.carrier} : x ∈ H.zeros 0 ↔ x = H.source := by
  have h : H.zeros 0 = {H.source} := (Finset.card_eq_one.1 H.card_zeros_zero).choose_spec
  exact (congrArg (x ∈ ·) h).to_iff.trans Finset.mem_singleton

/-- The lower part is the complement of the upper graph. -/
theorem mem_lowPart_iff {x : M.carrier} : x ∈ H.lowPart ↔ x ∉ H.highGraph := by
  change x ∈ interior H.highGraphᶜ ↔ _
  rw [(LinearZeroFlow.isCompact_highGraph H.hasBranchesToExtrema).isClosed.isOpen_compl.interior_eq]
  rfl

/-- The lower graph lies in the lower part. -/
theorem mem_lowPart_of_mem_lowGraph {x : M.carrier} (hx : x ∈ H.lowGraph) : x ∈ H.lowPart :=
  H.mem_lowPart_iff.2
    (disjoint_left.1 (LinearZeroFlow.disjoint_lowGraph_highGraph H.hasBranchesToExtrema) hx)

/-- The source lies in the lower part. -/
theorem source_mem_lowPart : H.source ∈ H.lowPart :=
  H.mem_lowPart_of_mem_lowGraph (.inl (H.mem_zeros_zero_iff.2 rfl))

/-- The source is fixed by the flow. -/
theorem flow_source (t : ℝ) : H.flow t H.source = H.source :=
  H.flow_zero_eq (H.mem_zeros_zero_iff.2 rfl) t

/-- The lower part is invariant under the flow. -/
theorem flow_mem_lowPart_iff {x : M.carrier} (t : ℝ) :
    H.flow t x ∈ H.lowPart ↔ x ∈ H.lowPart := by
  rw [mem_lowPart_iff, mem_lowPart_iff, H.flow_mem_highGraph_iff]

/-- No other point flows to the source. -/
theorem flow_eq_source_iff {x : M.carrier} (t : ℝ) : H.flow t x = H.source ↔ x = H.source := by
  refine ⟨fun h => ?_, fun h => h ▸ H.flow_source t⟩
  rw [← H.isFlow.neg_apply t x, h, H.flow_source]

/-- The punctured lower part is invariant under the flow. -/
theorem flow_mem_punctured_iff {x : M.carrier} (t : ℝ) :
    H.flow t x ∈ (H.lowPart : Set M.carrier) \ {H.source} ↔
      x ∈ (H.lowPart : Set M.carrier) \ {H.source} := by
  simp [H.flow_mem_lowPart_iff, H.flow_eq_source_iff]

/-- In the lower part every orbit comes from the source or from a saddle of index one. -/
theorem exists_tendsto_atBot_of_mem_lowPart {x : M.carrier} (hx : x ∈ H.lowPart) :
    Tendsto (fun t => H.flow t x) atBot (𝓝 H.source) ∨
      ∃ q ∈ H.zeros 1, Tendsto (fun t => H.flow t x) atBot (𝓝 q) := by
  obtain ⟨p, hp, h⟩ :=
    LinearZeroFlow.exists_tendsto_atBot_of_notMem_highGraph (H.mem_lowPart_iff.1 hx)
  rcases hp with hp | hp
  · exact .inl (H.mem_zeros_zero_iff.1 hp ▸ h)
  · exact .inr ⟨p, hp, h⟩

/-- A saddle of index one is not the source. -/
theorem ne_source_of_mem_zeros_one {q : M.carrier} (hq : q ∈ H.zeros 1) : q ≠ H.source :=
  fun h => LinearZeroFlow.notMem_zeros_zero_of_mem_zeros_one hq (H.mem_zeros_zero_iff.2 h)

/-- Orbits starting near the source stay near it in the past. -/
theorem exists_mem_nhds_source_past {U : Set M.carrier} (hU : U ∈ 𝓝 H.source) :
    ∃ V ∈ 𝓝 H.source, ∀ y ∈ V, ∀ t ≤ 0, H.flow t y ∈ U := by
  obtain ⟨φ, hφ, r, hr, hsub⟩ := H.exists_chart_box (H.mem_zeros_zero_iff.2 (rfl : H.source = _))
  have hU' : φ.symm ⁻¹' U ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 3)) := by
    refine (φ.continuousAt_symm (hφ.map_center ▸ φ.map_source hφ.mem_source)).preimage_mem_nhds ?_
    rwa [← hφ.map_center, φ.left_inv hφ.mem_source]
  obtain ⟨ρ, hρ, hρU⟩ := exists_coordBox_subset (inter_mem hU' (coordBox_mem_nhds hr))
  refine ⟨φ.source ∩ φ ⁻¹' coordBox ρ, inter_mem (φ.open_source.mem_nhds hφ.mem_source)
    ((φ.continuousAt hφ.mem_source).preimage_mem_nhds
      (hφ.map_center ▸ coordBox_mem_nhds hρ)), ?_⟩
  rintro y ⟨hys, hy⟩ t ht
  have hmem : linFlow 0 t (φ y) ∈ coordBox ρ :=
    linFlow_mem_coordBox_of_zero (d := -1) (.inr rfl) hy
      (fun l hl => absurd (morseSign_eq_neg_one_iff.1 hl) (by omega)) (by linarith)
  rw [hφ.flow_eq H.isFlow H.contMDiff_field hsub hys (hρU hy).2 (hρU hmem).2]
  exact (hρU hmem).1

variable {M₁ M₂ : ClosedOrientedManifold 3}

/-- A homeomorphism of the lower parts commuting with the flows, carrying source to source, which
is an orientation-preserving diffeomorphism away from them. -/
structure LowEquiv (H₁ : HeegaardFlow M₁) (H₂ : HeegaardFlow M₂) where
  /-- The map. -/
  toFun : M₁.carrier → M₂.carrier
  /-- Its inverse. -/
  invFun : M₂.carrier → M₁.carrier
  mapsTo : MapsTo toFun H₁.lowPart H₂.lowPart
  mapsTo_inv : MapsTo invFun H₂.lowPart H₁.lowPart
  leftInvOn : LeftInvOn invFun toFun H₁.lowPart
  rightInvOn : LeftInvOn toFun invFun H₂.lowPart
  continuousOn : ContinuousOn toFun H₁.lowPart
  continuousOn_inv : ContinuousOn invFun H₂.lowPart
  map_source : toFun H₁.source = H₂.source
  isLocalDiffeomorphAt : ∀ x ∈ H₁.lowPart, x ≠ H₁.source →
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ toFun x
  isLocalDiffeomorphAt_inv : ∀ x ∈ H₂.lowPart, x ≠ H₂.source →
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ invFun x
  preservesOrientationAt : ∀ x ∈ H₁.lowPart, x ≠ H₁.source →
    PreservesOrientationAt M₁.orientation M₂.orientation toFun x
  map_flow : ∀ x ∈ H₁.lowPart, ∀ t, toFun (H₁.flow t x) = H₂.flow t (toFun x)

variable {H₁ : HeegaardFlow M₁} {H₂ : HeegaardFlow M₂}

section Puncture

variable {h : M₁.carrier → M₂.carrier} {h' : M₂.carrier → M₁.carrier}
  (hto : MapsTo h ((H₁.lowPart : Set M₁.carrier) \ {H₁.source})
    ((H₂.lowPart : Set M₂.carrier) \ {H₂.source}))
  (hto' : MapsTo h' ((H₂.lowPart : Set M₂.carrier) \ {H₂.source})
    ((H₁.lowPart : Set M₁.carrier) \ {H₁.source}))
  (hleft : LeftInvOn h' h ((H₁.lowPart : Set M₁.carrier) \ {H₁.source}))
  (hloc : ∀ x ∈ (H₁.lowPart : Set M₁.carrier) \ {H₁.source}, ContinuousAt h x)
  (hloc' : ∀ x ∈ (H₂.lowPart : Set M₂.carrier) \ {H₂.source}, ContinuousAt h' x)
  (hflow : ∀ x ∈ (H₁.lowPart : Set M₁.carrier) \ {H₁.source}, ∀ t,
    h (H₁.flow t x) = H₂.flow t (h x))
include hto hto' hleft hloc' hflow

/-- A map of the punctured lower parts commuting with the flows carries what comes from the
source to what comes from the source. -/
theorem tendsto_source_of_punctured {x : M₁.carrier}
    (hx : x ∈ (H₁.lowPart : Set M₁.carrier) \ {H₁.source})
    (hlim : Tendsto (fun t => H₁.flow t x) atBot (𝓝 H₁.source)) :
    Tendsto (fun t => H₂.flow t (h x)) atBot (𝓝 H₂.source) := by
  refine (H₂.exists_tendsto_atBot_of_mem_lowPart (hto hx).1).resolve_right ?_
  rintro ⟨q, hq, hq'⟩
  have hqmem : q ∈ (H₂.lowPart : Set M₂.carrier) \ {H₂.source} :=
    ⟨H₂.mem_lowPart_of_mem_lowGraph (.inr ⟨q, hq, by
      simp only [H₂.flow_zero_eq hq]; exact tendsto_const_nhds⟩),
      H₂.ne_source_of_mem_zeros_one hq⟩
  have h₁ : Tendsto (fun t => H₁.flow t x) atBot (𝓝 (h' q)) :=
    ((hloc' q hqmem).tendsto.comp hq').congr fun t => by
      change h' (H₂.flow t (h x)) = H₁.flow t x
      rw [← hflow x hx t, hleft ((H₁.flow_mem_punctured_iff t).2 hx)]
  exact (hto' hqmem).2 (tendsto_nhds_unique h₁ hlim)

include hloc in
/-- Extended by source to source, such a map is continuous at the source. -/
theorem tendsto_punctured_source : Tendsto h (𝓝[≠] H₁.source) (𝓝 H₂.source) := by
  refine fun U hU => ?_
  obtain ⟨V, hV, hVU⟩ := H₂.exists_mem_nhds_source_past hU
  obtain ⟨φ, hφ, r, hr, hsub⟩ := H₁.exists_chart_box (H₁.mem_zeros_zero_iff.2 (rfl : H₁.source = _))
  have hlow : φ.symm ⁻¹' H₁.lowPart ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 3)) := by
    refine (φ.continuousAt_symm (hφ.map_center ▸ φ.map_source hφ.mem_source)).preimage_mem_nhds
      (H₁.lowPart.isOpen.mem_nhds ?_)
    rw [← hφ.map_center, φ.left_inv hφ.mem_source]
    exact H₁.source_mem_lowPart
  obtain ⟨ρ, hρ, hρs⟩ := exists_coordBox_subset (inter_mem hlow (coordBox_mem_nhds hr))
  have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) ρ ⊆ coordBox ρ := fun y hy l =>
    (PiLp.norm_apply_le y l).trans (mem_closedBall_zero_iff.1 hy)
  have hcen : φ.symm (0 : EuclideanSpace ℝ (Fin 3)) = H₁.source := by
    rw [← hφ.map_center, φ.left_inv hφ.mem_source]
  -- the small sphere round the source
  set S := φ.symm '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ
  have hsph : ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ, y ∈ φ.target ∧
      φ.symm y ∈ (H₁.lowPart : Set M₁.carrier) \ {H₁.source} ∧
      Tendsto (fun t => H₁.flow t (φ.symm y)) atBot (𝓝 H₁.source) := fun y hy => by
    have hy' := hρs (hball (Metric.sphere_subset_closedBall hy))
    refine ⟨hsub hy'.2, ⟨hy'.1, fun e => ?_⟩,
      (hφ.tendsto_atBot_iff H₁.isFlow H₁.contMDiff_field hr hsub).2 ⟨0, ?_⟩⟩
    · have := φ.symm.injOn (show y ∈ φ.target from hsub hy'.2)
        (show (0 : EuclideanSpace ℝ (Fin 3)) ∈ φ.target from
          hφ.map_center ▸ φ.map_source hφ.mem_source) (e.trans hcen.symm)
      rw [mem_sphere_zero_iff_norm, this, norm_zero] at hy
      linarith
    · rw [H₁.isFlow.map_zero]
      exact ⟨φ.map_target (hsub hy'.2), by rw [φ.right_inv (hsub hy'.2)]; exact hy'.2,
        fun l hl => absurd (morseSign_eq_neg_one_iff.1 hl) (by omega)⟩
  have hcomp : IsCompact (h '' S) := by
    refine ((isCompact_sphere _ _).image_of_continuousOn
      (φ.continuousOn_symm.mono fun y hy => (hsph y hy).1)).image_of_continuousOn ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (hloc _ (hsph y hy).2.1).continuousWithinAt
  obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover (fun n : ℕ => H₂.flow (-n) ⁻¹' interior V)
    (fun n => isOpen_interior.preimage (H₂.isFlow.contMDiff_time _).continuous) (by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hlim := tendsto_source_of_punctured hto hto' hleft hloc' hflow (hsph y hy).2.1
      (hsph y hy).2.2
    exact mem_iUnion.2 ((hlim.comp (tendsto_neg_atTop_atBot.comp
      tendsto_natCast_atTop_atTop)).eventually
        (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hV))).exists)
  set T : ℝ := ((F.sup id : ℕ) : ℝ)
  have hT : ∀ z ∈ h '' S, ∀ s, T ≤ s → H₂.flow (-s) z ∈ U := fun z hz s hs => by
    obtain ⟨n, hn, hzn⟩ := mem_iUnion₂.1 (hF hz)
    have hle : (n : ℝ) ≤ s := (Nat.cast_le.2 (Finset.le_sup (f := id) hn)).trans hs
    rw [show -s = (n - s) + -(n : ℝ) by ring, H₂.isFlow.map_add]
    exact hVU _ (interior_subset hzn) _ (by linarith)
  have hnear : φ.source ∩ φ ⁻¹' Metric.ball 0 (exp (-T) * ρ) ∈ 𝓝 H₁.source :=
    inter_mem (φ.open_source.mem_nhds hφ.mem_source)
      ((φ.continuousAt hφ.mem_source).preimage_mem_nhds
      (hφ.map_center ▸ Metric.ball_mem_nhds _ (by positivity)))
  refine mem_map.2 (mem_of_superset
    (inter_mem (mem_nhdsWithin_of_mem_nhds hnear) self_mem_nhdsWithin) ?_)
  rintro x ⟨⟨hxs, hxb⟩, hx⟩
  set y := φ x
  have hy : ‖y‖ < exp (-T) * ρ := mem_ball_zero_iff.1 hxb
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 fun e => hx (by
    rw [mem_singleton_iff, ← φ.left_inv hxs, show φ x = 0 from e, hcen])
  set s := log (ρ / ‖y‖)
  have hs : T ≤ s := by
    refine (le_log_iff_exp_le (div_pos hρ hy0)).2 ((le_div_iff₀ hy0).2 ?_)
    calc exp T * ‖y‖ ≤ exp T * (exp (-T) * ρ) := mul_le_mul_of_nonneg_left hy.le (exp_nonneg _)
      _ = ρ := by rw [← mul_assoc, ← exp_add]; simp
  set u := (ρ / ‖y‖) • y
  have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg hρ.le,
      div_mul_cancel₀ _ hy0.ne']
  have hlin : linFlow 0 (-s) u = y := by
    ext l
    rw [linFlow_apply, morseSign_eq_one_iff.2 (Nat.zero_le _), one_mul, exp_neg,
      exp_log (div_pos hρ hy0)]
    simp only [u, PiLp.smul_apply, smul_eq_mul]
    field_simp
  have hTy : y ∈ coordBox ρ := fun l => by
    refine (PiLp.norm_apply_le y l).trans (hy.le.trans (mul_le_of_le_one_left hρ.le ?_))
    exact exp_le_one_iff.2 (neg_nonpos.2 (Nat.cast_nonneg _))
  have hxu : x = H₁.flow (-s) (φ.symm u) := by
    rw [hφ.flow_symm H₁.isFlow H₁.contMDiff_field hsub
      (hρs (hball (Metric.sphere_subset_closedBall hu))).2 (by rw [hlin]; exact (hρs hTy).2),
      hlin, φ.left_inv hxs]
  change h x ∈ U
  rw [hxu, hflow _ (hsph u hu).2.1]
  exact hT _ (mem_image_of_mem h (mem_image_of_mem _ hu)) s hs

end Puncture

/-- A diffeomorphism of the punctured lower parts commuting with the flows, preserving
orientations on a dense set, extends to an identification of the lower parts. -/
theorem exists_lowEquiv {h : M₁.carrier → M₂.carrier} {h' : M₂.carrier → M₁.carrier}
    (hto : MapsTo h ((H₁.lowPart : Set M₁.carrier) \ {H₁.source})
      ((H₂.lowPart : Set M₂.carrier) \ {H₂.source}))
    (hto' : MapsTo h' ((H₂.lowPart : Set M₂.carrier) \ {H₂.source})
      ((H₁.lowPart : Set M₁.carrier) \ {H₁.source}))
    (hleft : LeftInvOn h' h ((H₁.lowPart : Set M₁.carrier) \ {H₁.source}))
    (hright : LeftInvOn h h' ((H₂.lowPart : Set M₂.carrier) \ {H₂.source}))
    (hd : ∀ x ∈ (H₁.lowPart : Set M₁.carrier) \ {H₁.source},
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h x)
    (hd' : ∀ x ∈ (H₂.lowPart : Set M₂.carrier) \ {H₂.source},
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h' x)
    (hflow : ∀ x ∈ (H₁.lowPart : Set M₁.carrier) \ {H₁.source}, ∀ t,
      h (H₁.flow t x) = H₂.flow t (h x))
    {W : Set M₁.carrier} (hW : (H₁.lowPart : Set M₁.carrier) \ {H₁.source} ⊆ closure W)
    (hor : ∀ x ∈ W, x ∈ (H₁.lowPart : Set M₁.carrier) \ {H₁.source} →
      PreservesOrientationAt M₁.orientation M₂.orientation h x) :
    ∃ e : LowEquiv H₁ H₂, EqOn e.toFun h ((H₁.lowPart : Set M₁.carrier) \ {H₁.source}) := by
  classical
  have hflow' : ∀ x ∈ (H₂.lowPart : Set M₂.carrier) \ {H₂.source}, ∀ t,
      h' (H₂.flow t x) = H₁.flow t (h' x) := fun x hx t => by
    conv_lhs => rw [← hright hx, ← hflow _ (hto' hx) t,
      hleft ((H₁.flow_mem_punctured_iff t).2 (hto' hx))]
  set f := Function.update h H₁.source H₂.source
  set f' := Function.update h' H₂.source H₁.source
  have hf : ∀ {x}, x ≠ H₁.source → f x = h x := fun hx => Function.update_of_ne hx _ _
  have hf' : ∀ {x}, x ≠ H₂.source → f' x = h' x := fun hx => Function.update_of_ne hx _ _
  have ev : ∀ {x : M₁.carrier}, x ≠ H₁.source → f =ᶠ[𝓝 x] h := fun hx =>
    eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy => hf hy
  have ev' : ∀ {x : M₂.carrier}, x ≠ H₂.source → f' =ᶠ[𝓝 x] h' := fun hx =>
    eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy => hf' hy
  have hor' : ∀ x ∈ (H₁.lowPart : Set M₁.carrier) \ {H₁.source},
      PreservesOrientationAt M₁.orientation M₂.orientation h x := fun x hx => by
    refine PreservesOrientationAt.of_frequently ((hd x hx).contMDiffAt.of_le (by simp))
      (bijective_differential (hd x hx) (by simp)) ?_
    exact ((mem_closure_iff_frequently.1 (hW hx)).and_eventually
      ((H₁.lowPart.isOpen.sdiff isClosed_singleton).mem_nhds hx)).mono fun y hy => hor y hy.1 hy.2
  refine ⟨{
    toFun := f
    invFun := f'
    mapsTo := fun x hx => ?_
    mapsTo_inv := fun x hx => ?_
    leftInvOn := fun x hx => ?_
    rightInvOn := fun x hx => ?_
    continuousOn := fun x hx => ?_
    continuousOn_inv := fun x hx => ?_
    map_source := Function.update_self _ _ _
    isLocalDiffeomorphAt := fun x hx hne => (hd x ⟨hx, hne⟩).congr_of_eventuallyEq (ev hne)
    isLocalDiffeomorphAt_inv := fun x hx hne =>
      (hd' x ⟨hx, hne⟩).congr_of_eventuallyEq (ev' hne)
    preservesOrientationAt := fun x hx hne => (hor' x ⟨hx, hne⟩).congr (ev hne)
    map_flow := fun x hx t => ?_ }, fun x hx => hf hx.2⟩
  · by_cases hne : x = H₁.source
    · subst hne; simp only [f, Function.update_self]; exact H₂.source_mem_lowPart
    · rw [hf hne]; exact (hto ⟨hx, hne⟩).1
  · by_cases hne : x = H₂.source
    · subst hne; simp only [f', Function.update_self]; exact H₁.source_mem_lowPart
    · rw [hf' hne]; exact (hto' ⟨hx, hne⟩).1
  · by_cases hne : x = H₁.source
    · subst hne; simp [f, f']
    · rw [hf hne, hf' (hto ⟨hx, hne⟩).2, hleft ⟨hx, hne⟩]
  · by_cases hne : x = H₂.source
    · subst hne; simp [f, f']
    · rw [hf' hne, hf (hto' ⟨hx, hne⟩).2, hright ⟨hx, hne⟩]
  · refine ContinuousAt.continuousWithinAt ?_
    by_cases hne : x = H₁.source
    · subst hne
      exact continuousAt_update_same.2 (tendsto_punctured_source hto hto' hleft
        (fun y hy => (hd y hy).contMDiffAt.continuousAt)
        (fun y hy => (hd' y hy).contMDiffAt.continuousAt) hflow)
    · exact (hd x ⟨hx, hne⟩).contMDiffAt.continuousAt.congr (ev hne).symm
  · refine ContinuousAt.continuousWithinAt ?_
    by_cases hne : x = H₂.source
    · subst hne
      exact continuousAt_update_same.2 (tendsto_punctured_source hto' hto hright
        (fun y hy => (hd' y hy).contMDiffAt.continuousAt)
        (fun y hy => (hd y hy).contMDiffAt.continuousAt) hflow')
    · exact (hd' x ⟨hx, hne⟩).contMDiffAt.continuousAt.congr (ev' hne).symm
  · by_cases hne : x = H₁.source
    · subst hne; simp [f, H₁.flow_source, H₂.flow_source]
    · rw [hf hne, hf (fun e => hne ((H₁.flow_eq_source_iff t).1 e)), hflow x ⟨hx, hne⟩]

namespace LowEquiv

/-- The inverse identification. -/
def symm (e : LowEquiv H₁ H₂) : LowEquiv H₂ H₁ where
  toFun := e.invFun
  invFun := e.toFun
  mapsTo := e.mapsTo_inv
  mapsTo_inv := e.mapsTo
  leftInvOn := e.rightInvOn
  rightInvOn := e.leftInvOn
  continuousOn := e.continuousOn_inv
  continuousOn_inv := e.continuousOn
  map_source := by rw [← e.map_source, e.leftInvOn H₁.source_mem_lowPart]
  isLocalDiffeomorphAt := e.isLocalDiffeomorphAt_inv
  isLocalDiffeomorphAt_inv := e.isLocalDiffeomorphAt
  preservesOrientationAt x hx hne := by
    have hx' := e.mapsTo_inv hx
    have hne' : e.invFun x ≠ H₁.source := fun h => hne (by
      rw [← e.rightInvOn hx, h, e.map_source])
    have he : e.invFun ∘ e.toFun =ᶠ[𝓝 (e.invFun x)] id :=
      eventually_of_mem (H₁.lowPart.isOpen.mem_nhds hx') e.leftInvOn
    have := (e.preservesOrientationAt _ hx' hne').of_comp_right
      ((preservesOrientationAt_id (o := M₁.orientation) (e.invFun x)).congr he)
      ((e.rightInvOn hx).symm ▸ ((e.isLocalDiffeomorphAt_inv x hx hne).mdifferentiableAt (by simp)))
      ((e.isLocalDiffeomorphAt _ hx' hne').mdifferentiableAt (by simp))
    rwa [e.rightInvOn hx] at this
  map_flow x hx t := by
    conv_lhs => rw [← e.rightInvOn hx, ← e.map_flow _ (e.mapsTo_inv hx) t,
      e.leftInvOn ((H₁.flow_mem_lowPart_iff t).2 (e.mapsTo_inv hx))]

end LowEquiv

end Canon.HeegaardFlow
