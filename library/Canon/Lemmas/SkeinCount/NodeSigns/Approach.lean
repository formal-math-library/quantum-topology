/-
Lemmas only: curves near a given one, as points of a space and as bare maps.
-/
import Canon.Lemmas.BareCurves.Distance.NearImmersion
import Canon.Lemmas.BareCurves.Distance.Surfaces
import Canon.Lemmas.BareCurves.Node.NearPoints
import Canon.Lemmas.SkeinCount.BareTerm
import Canon.Lemmas.SkeinCount.LocalWeights
import Canon.Lemmas.SkeinCount.Smoothing.Domain
import Canon.Lemmas.SkeinCount.Stability.C1Filter

/-!
# Curves near a given one

In a space of curves with a topology of smooth convergence away from nodes, the holomorphic curves
near an immersed one are also near it as bare maps: after reparametrisation they are close to it off
a finite set, and nearly conformal.

## Main results

* `SkeinsOnBranes.tendsC1_of_tendsto_c1Filter`: convergence with the first derivatives.
* `SkeinsOnBranes.HasCurveTopology.eventually_mem_around`: the holomorphic curves near a given one.
-/

open BareCurves Filter Manifold FurtherProofs.OoguriVafa Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace SkeinsOnBranes

section C1

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace H Y] [IsManifold I 1 Y] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F' H'} {Z : Type*} [TopologicalSpace Z]
  [ChartedSpace H' Z] [IsManifold J 1 Z]

/-- The maps close to `u` in the first derivatives over a neighbourhood of a point tend to `u` there
with their first derivatives. -/
theorem tendsC1_of_tendsto_c1Filter {u : Y → Z} (hu : ContMDiff I J 1 u) {R : Set Y} {p : Y}
    (hp : R ∈ 𝓝 p) {κ : Type*} {l : Filter κ} {f : κ → Y → Z}
    (hf : Tendsto f l (c1Filter I J u R)) : TendsC1 I J l f u {p} := by
  have : LocallyCompactSpace (TangentBundle I Y) :=
    Manifold.locallyCompact_of_finiteDimensional I.tangent
  rintro ξ rfl V hV
  obtain ⟨V', hVV, hV', hξ⟩ := mem_nhds_iff.1 hV
  obtain ⟨K, hK, hξK, hKV⟩ := exists_compact_subset ((isOpen_interior.preimage
    (FiberBundle.continuous_proj F (TangentSpace I))).inter (hV'.preimage
      (hu.continuous_tangentMap le_rfl))) ⟨mem_interior_iff_mem_nhds.2 hp, hξ⟩
  exact mem_map.2 (mem_of_superset (prod_mem_prod (hf (eventually_c1Filter_tangentMap_mem hK
    (fun v hv => interior_subset (hKV hv).1) (hV'.preimage continuous_snd) fun v hv => (hKV hv).2))
      (mem_interior_iff_mem_nhds.1 hξK)) fun q hq => hVV (hq.1 q.2 hq.2))

end C1

/-- The bare maps that tend to a given one, off a finite set. -/
private theorem hasBasis_approach {X : Type} [TopologicalSpace X] {L : Set X} (u : BareMap L)
    (P : Finset u.carrier) :
    (u.approach P).HasBasis (fun q : Set u.carrier × Set (u.carrier × X) × ℝ =>
      (IsOpen q.1 ∧ ↑P ⊆ q.1) ∧ (IsOpen q.2.1 ∧ ∀ p, (p, u.toFun p) ∈ q.2.1) ∧ 0 < q.2.2)
      fun q => {w | BareMap.IsCloseOff q.1 q.2.1 q.2.2 w.2} := by
  have h : u.approach P = ⨅ q ∈ {q : Set u.carrier × Set (u.carrier × X) × ℝ |
      (IsOpen q.1 ∧ ↑P ⊆ q.1) ∧ (IsOpen q.2.1 ∧ ∀ p, (p, u.toFun p) ∈ q.2.1) ∧ 0 < q.2.2},
      𝓟 {w | BareMap.IsCloseOff q.1 q.2.1 q.2.2 w.2} :=
    le_antisymm (le_iInf₂ fun q hq => le_principal_iff.2
      (BareMap.eventually_isCloseOff hq.1.1 hq.1.2 hq.2.1.1 hq.2.1.2 hq.2.2))
      (le_iInf₂ fun W hW => le_iInf₂ fun U hU => le_iInf₂ fun δ hδ =>
        iInf₂_le (W, U, δ) ⟨hW, hU, hδ⟩)
  rw [h]
  refine hasBasis_biInf_principal ?_ ⟨(univ, univ, 1), by simp⟩
  rintro ⟨W, V, δ⟩ ⟨hW, hV, hδ⟩ ⟨W', V', δ'⟩ ⟨hW', hV', hδ'⟩
  have key {W W' : Set u.carrier} {V V' : Set (u.carrier × X)} {δ δ' : ℝ} (hW : W' ⊆ W)
      (hV : V' ⊆ V) (hδ : δ' ≤ δ) {w : Σ v : BareMap L, u.carrier → v.carrier}
      (hw : BareMap.IsCloseOff W' V' δ' w.2) : BareMap.IsCloseOff W V δ w.2 := by
    obtain ⟨⟨O, hO, he, hh⟩, h1, h2⟩ := hw.mono hW
    exact ⟨⟨O, hO, he, hh.mono hδ⟩, fun p hp => hV (h1 p hp), fun q hq =>
      (h2 q hq).imp fun p hp => ⟨hp.1, hV hp.2⟩⟩
  exact ⟨(W ∩ W', V ∩ V', min δ δ'), ⟨⟨hW.1.inter hW'.1, subset_inter hW.2 hW'.2⟩,
    ⟨hV.1.inter hV'.1, fun p => ⟨hV.2 p, hV'.2 p⟩⟩, lt_min hδ hδ'⟩,
    fun w => key inter_subset_left inter_subset_left (min_le_left _ _),
    fun w => key inter_subset_right inter_subset_right (min_le_right _ _)⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {Ω : Type*}
  [TopologicalSpace Ω] {curve : Ω → NodalMap E X} {L : Set X} {J : ℝ → EndoField E X} {t₀ : ℝ}

/-- The holomorphic curves near an immersed one are close to it off its nodes, and nearly
conformal. -/
private theorem eventually_isCloseOff (h : HasCurveTopology curve) (hJ : IsSmoothFamily J t₀)
    {c₀ : Ω} (hL : MapsTo (curve c₀).toFun ((𝓡∂ 2).boundary (curve c₀).carrier) L)
    (hc : (curve c₀).IsBare) (hu : ((curve c₀).bareMap hL hc).IsHolomorphic fun _ => J t₀)
    (hi : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (curve c₀).toFun p))
    {W : Set (curve c₀).carrier} (hW : IsOpen W)
    (hnode : (curve c₀).toFun ⁻¹' ((curve c₀).toFun '' (curve c₀).overNodes) ⊆ W)
    {Γ : Set ((curve c₀).carrier × X)} (hΓ : IsOpen Γ) (hΓu : ∀ p, (p, (curve c₀).toFun p) ∈ Γ)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ q in 𝓝 t₀ ×ˢ 𝓝 c₀,
      ∀ (hL' : MapsTo (curve q.2).toFun ((𝓡∂ 2).boundary (curve q.2).carrier) L)
        (hc' : (curve q.2).IsBare), ((curve q.2).bareMap hL' hc').IsHolomorphic (fun _ => J q.1) →
          ∃ ψ, BareMap.IsCloseOff (u := (curve c₀).bareMap hL hc) (v := (curve q.2).bareMap hL' hc')
            W Γ δ ψ := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) 𝓘(ℝ, E)
  set u := (curve c₀).toFun
  have huc : Continuous u := (curve c₀).contMDiff_toFun.continuous
  -- neighbourhoods of the nodes
  let G : Set X := {x | ∃ p ∈ W, (p, x) ∈ Γ} ∩ (u '' Wᶜ)ᶜ
  have hG : IsOpen G := by
    refine IsOpen.inter ?_ (hW.isClosed_compl.isCompact.image huc).isClosed.isOpen_compl
    rw [show {x | ∃ p ∈ W, (p, x) ∈ Γ} = ⋃ p ∈ W, (p, ·) ⁻¹' Γ by ext; simp]
    exact isOpen_biUnion fun p _ => hΓ.preimage (by fun_prop)
  have hNG : u '' (curve c₀).overNodes ⊆ G := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨p, hnode ⟨p, hp, rfl⟩, hΓu p⟩, fun ⟨r, hr, hrp⟩ => hr (hnode ⟨p, hp, hrp.symm⟩)⟩
  have hN : IsCompact (u '' (curve c₀).overNodes) :=
    ((curve c₀).finite_overNodes.image u).isCompact
  obtain ⟨U', hU', hNU', hU'G, -⟩ := exists_open_between_and_isCompact_closure hN hG hNG
  obtain ⟨U, hU, hNU, hUU', -⟩ := exists_open_between_and_isCompact_closure hN hU' hNU'
  have hK : IsCompact (u ⁻¹' U'ᶜ) := (hU'.isClosed_compl.preimage huc).isCompact
  -- the part outside `U'` of the maps near `c₀`
  have h1 : Tendsto Prod.snd (𝓝 t₀ ×ˢ c1Filter (𝓡∂ 2) 𝓘(ℝ, E) u (u ⁻¹' Uᶜ))
      (c1Filter (𝓡∂ 2) 𝓘(ℝ, E) u (u ⁻¹' Uᶜ)) := tendsto_snd
  have h2 : ∀ p ∈ u ⁻¹' U'ᶜ, TendsC1 (𝓡∂ 2) 𝓘(ℝ, E)
      (𝓝 t₀ ×ˢ c1Filter (𝓡∂ 2) 𝓘(ℝ, E) u (u ⁻¹' Uᶜ)) Prod.snd u {p} := fun p hp =>
    tendsC1_of_tendsto_c1Filter ((curve c₀).contMDiff_toFun.of_le (by simp)) (mem_of_superset
      ((isClosed_closure.isOpen_compl.preimage huc).mem_nhds fun h => hp (hUU' h))
        fun q hq h => hq (subset_closure h)) h1
  have hJt : ∀ᶠ t in 𝓝 t₀, IsAlmostComplexStructure (J t) := by
    obtain ⟨O, hO, hO', -⟩ := hJ
    exact mem_of_superset hO hO'
  have h3 := hK.mem_prod_nhdsSet_of_forall fun p hp => eventually_isConformalUpTo hJ tendsto_fst
    (h2 p hp) (hi p) (fun b => curveDeriv_turn_of_isHolomorphic hJt.self_of_nhds hu p b)
      (r := min δ 1) ⟨by positivity, min_le_right _ _⟩
  have h4 := eventually_prod_principal_iff.1 (prod_mono le_rfl principal_le_nhdsSet h3)
  have h5 : ∀ᶠ f in c1Filter (𝓡∂ 2) 𝓘(ℝ, E) u (u ⁻¹' Uᶜ), ∀ p ∈ u ⁻¹' U'ᶜ, (p, f p) ∈ Γ := by
    refine (eventually_c1Filter_tangentMap_mem (I := 𝓡∂ 2) (J := 𝓘(ℝ, E))
      (K := (fun p => ⟨p, 0⟩) '' (u ⁻¹' U'ᶜ)) (N := {v | (v.1.proj, v.2.proj) ∈ Γ})
      (hK.image (Bundle.Trivialization.continuous_zeroSection ℝ)) ?_ (hΓ.preimage ?_) ?_).mono
        fun f hf p hp => hf _ (mem_image_of_mem _ hp)
    · rintro _ ⟨p, hp, rfl⟩ h
      exact hp (hUU' (subset_closure h))
    · exact ((FiberBundle.continuous_proj _ _).comp continuous_fst).prodMk
        ((FiberBundle.continuous_proj _ _).comp continuous_snd)
    · rintro _ ⟨p, hp, rfl⟩
      exact hΓu p
  obtain ⟨T, hT, A, hA, hTA⟩ := mem_prod_iff.1 ((h4.and (tendsto_snd.eventually h5)).and
    (tendsto_fst.eventually hJt))
  filter_upwards [prod_mem_prod hT (h.eventually_exists_reparam_mapsTo c₀ hU
    (fun p q hpq => hNU ⟨p, ⟨_, hpq, Sym2.mem_mk_left p q⟩, rfl⟩)
    (isClosed_closure.preimage huc).isCompact hG (fun p hp => hU'G hp) hA)]
      with q ⟨hqT, hq⟩ hL' hc' hv
  obtain ⟨-, V, ψ, hV, hRV, hψ, hinj, hp, hPq, hmaps, hrest⟩ := hq
  set v := (curve q.2).toFun
  obtain ⟨⟨h6, h7⟩, hJq⟩ := hTA (mk_mem_prod hqT hPq)
  let O : Opens (curve c₀).carrier :=
    ⟨u ⁻¹' (closure U')ᶜ, isClosed_closure.isOpen_compl.preimage huc⟩
  have hOK : ∀ p ∈ O, p ∈ u ⁻¹' U'ᶜ := fun p hp h => hp (subset_closure h)
  have hOV : ∀ p ∈ O, p ∈ V := fun p hp => hRV fun h => hOK p hp (hUU' (subset_closure h))
  have hWO : ∀ p ∉ W, p ∈ O := fun p hp h => (hU'G h).2 ⟨p, hp, rfl⟩
  have hψO : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun p : O => ψ p :=
    hψ.comp_contMDiff contMDiff_subtype_val fun p => hOV p p.2
  have hψd (p : O) : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ψ p :=
    (hψ.contMDiffAt (hV.mem_nhds (hOV p p.2))).mdifferentiableAt (by simp)
  have hd (p : O) : surfaceDeriv (fun p : O => ψ p) p = surfaceDeriv ψ p := by
    have h8 := mfderiv_comp p (hψd p)
      ((contMDiff_subtype_val (n := ∞) p).mdifferentiableAt (by simp))
    rwa [mfderiv_opens_subtype_val] at h8
  refine ⟨ψ, ⟨O, hWO, ?_, ?_⟩, fun p hp => h7 p (hOK p (hWO p hp)), fun z hz => ?_⟩
  · have hl : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ fun p : O => ψ p := fun p => by
      obtain ⟨B, hB, -⟩ := (hp p (hOV p p.2)).1
      refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hψO ?_
        (.of_forall fun y hy => ?_)
      · change Function.Bijective (surfaceDeriv (fun p : O => ψ p) p)
        rw [hd p]
        exact (funext hB : ⇑B = surfaceDeriv ψ p) ▸ B.bijective
      · rw [ModelWithCorners.boundary_open] at hy
        exact (hp y (hOV y y.2)).2.1 hy
    exact hl.isLocalHomeomorph.isOpenEmbedding_of_injective fun x y hxy =>
      Subtype.ext (hinj (hOV x x.2) (hOV y y.2) hxy)
  · have := borderedRiemannSurface_opens O
    refine (isHolomorphicUpTo_of_isConformalUpTo hψO (fun p hpi => ?_) (r := min δ 1)
      ⟨by positivity, min_le_right _ _⟩ fun p => hd p ▸ h6 p (hOK p p.2)
        (curveDeriv v (ψ p)) _ (fun b => ?_) fun b => ?_).mono (min_le_left _ _)
    · rw [ModelWithCorners.interior_open] at hpi
      rw [← (𝓡∂ 2).compl_boundary] at hpi ⊢
      exact fun h8 => hpi ((hp p (hOV p p.2)).2.2 h8)
    · exact curveDeriv_turn_of_isHolomorphic hJq hv (ψ p) b
    · have h8 := mfderiv_comp (p : (curve c₀).carrier)
        ((curve q.2).contMDiff_toFun.mdifferentiable (by simp) (ψ p)) (hψd p)
      exact (DFunLike.congr_fun h8 b).symm
  · by_cases hzV : z ∈ ψ '' V
    · obtain ⟨p, hpV, rfl⟩ := hzV
      have hpW : p ∈ W := by_contra fun h => hz ⟨p, h, rfl⟩
      by_cases hpU : u p ∈ U'
      · exact (hmaps ⟨subset_closure hpU, hpV⟩).1
      · exact ⟨p, hpW, h7 p hpU⟩
    · exact (hU'G (subset_closure (hUU' (subset_closure (hrest ⟨z, hzV, rfl⟩))))).1

/-- **The holomorphic curves near an immersed one** in a space of curves are near it as bare
maps. -/
theorem HasCurveTopology.eventually_mem_around (h : HasCurveTopology curve)
    (hJ : IsSmoothFamily J t₀) {c₀ : Ω}
    (hL : MapsTo (curve c₀).toFun ((𝓡∂ 2).boundary (curve c₀).carrier) L)
    (hc : (curve c₀).IsBare) (hu : ((curve c₀).bareMap hL hc).IsHolomorphic fun _ => J t₀)
    (hi : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (curve c₀).toFun p))
    {F : Set (ℝ × BareMap L)} (hF : F ∈ around t₀ ((curve c₀).bareMap hL hc)) :
    ∀ᶠ q in 𝓝 t₀ ×ˢ 𝓝 c₀,
      ∀ (hL' : MapsTo (curve q.2).toFun ((𝓡∂ 2).boundary (curve q.2).carrier) L)
        (hc' : (curve q.2).IsBare), ((curve q.2).bareMap hL' hc').IsHolomorphic (fun _ => J q.1) →
          (q.1, (curve q.2).bareMap hL' hc') ∈ F := by
  have hP : ((curve c₀).toFun ⁻¹' ((curve c₀).toFun '' (curve c₀).overNodes)).Finite :=
    ((curve c₀).finite_overNodes.image _).preimage' fun x _ =>
      finite_apply_eq ((curve c₀).contMDiff_toFun.mdifferentiable (by simp)) hi x
  obtain ⟨T, hT, A, hA, hTA⟩ := mem_prod_iff.1 (Supplements.eventually_approach
    (R := fun t v => (t, v) ∈ F) (fun Q => mem_map.1 (mem_iSup.1 hF Q)) hP.toFinset)
  obtain ⟨⟨W, Γ, δ⟩, ⟨⟨hW, hPW⟩, ⟨hΓ, hΓu⟩, hδ⟩, hWA⟩ := (hasBasis_approach _ _).mem_iff.1 hA
  filter_upwards [eventually_isCloseOff h hJ hL hc hu hi hW
    (hP.coe_toFinset.symm.subset.trans hPW) hΓ hΓu hδ, prod_mem_prod hT univ_mem]
      with q hq hqT hL' hc' hv
  obtain ⟨ψ, hψ⟩ := hq hL' hc' hv
  exact hTA (mk_mem_prod (b := ⟨_, ψ⟩) hqT.1 (hWA hψ))

end SkeinsOnBranes
