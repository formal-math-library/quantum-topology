/-
The signed chain hits of a curve off an open set are stable.
-/
import Canon.Lemmas.Manifold.CrossingPersistence
import Canon.Lemmas.SkeinCount.Stability.BoundaryHit
import Canon.Lemmas.SkeinCount.Stability.C1Filter

/-!
# Stability of the signed chain hits

Let `u` be transverse to a brane outside a set mapped into an open set `O`, without interior hit
of the chain on the frontier of `O`.  For maps near `u` in the first derivatives over a compact
region `R` around `u ⁻¹' Oᶜ`, with boundary on the nearby Lagrangians, the weighted signed count
of the interior hits off `O` is that of `u`.

## Main results

* `SkeinsOnBranes.NodalMap.chainHits`: the count.
* `SkeinsOnBranes.NodalMap.eventually_chainHits_eq`: its stability.
-/

open scoped Manifold Topology ContDiff
open Set Filter Function Manifold Module

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} (u : NodalMap E X) (B : BraneFamily σ IM M)

namespace NodalMap

/-- The weighted signed count of the interior points in `R` of the map `h` which are sent off `O`
to the chain at time `s`. -/
def chainHits (h : u.carrier → X) (s : ℝ) (R : Set u.carrier) (O : Set X) : ℤ :=
  ∑ᶠ x ∈ {x : u.carrier × B.Chain |
      x.1 ∈ (𝓡∂ 2).interior u.carrier ∧ x.1 ∈ R ∧ h x.1 ∉ O},
    B.chainWeight x.2 * intersectionSign u.orientation B.chainOrientation B.ambientOrientation
      h (B.chainMap s) x.1 x.2

variable {Λ : Type*} {l : Filter Λ} {s : Λ → ℝ} {s₀ : ℝ} {h : Λ → u.carrier → X}
  {R : Set u.carrier} {O : Set X}

/-- The hits of nearby maps lie near the hits of the curve. -/
theorem eventually_hit_mem (hs : Tendsto s l (𝓝 s₀)) (hR : IsCompact R) (hO : IsOpen O)
    (h₀ : ∀ q ∈ R, Tendsto (fun p : Λ × u.carrier => h p.1 p.2) (l ×ˢ 𝓝[R] q) (𝓝 (u.toFun q)))
    {G : Set (u.carrier × B.Chain)} (hG : IsOpen G)
    (hlim : ∀ x : u.carrier × B.Chain, x.1 ∈ R → u.toFun x.1 = B.chainMap s₀ x.2 →
      u.toFun x.1 ∉ O → x ∈ G) :
    ∀ᶠ a in l, ∀ x : u.carrier × B.Chain, x.1 ∈ R → h a x.1 = B.chainMap (s a) x.2 →
      h a x.1 ∉ O → x ∈ G := by
  by_contra hev
  set bad := {a | ¬ ∀ x : u.carrier × B.Chain, x.1 ∈ R → h a x.1 = B.chainMap (s a) x.2 →
    h a x.1 ∉ O → x ∈ G} with hbad
  have hne : (l ⊓ 𝓟 bad).NeBot := frequently_mem_iff_neBot.1 (not_eventually.1 hev)
  have : Nonempty (u.carrier × B.Chain) := by
    obtain ⟨a, ha⟩ := hne.nonempty_of_mem (mem_inf_of_right (mem_principal_self bad))
    obtain ⟨x, -⟩ := not_forall.1 ha
    exact ⟨x⟩
  have hex : ∀ a, ∃ x : u.carrier × B.Chain, a ∈ bad →
      x.1 ∈ R ∧ h a x.1 = B.chainMap (s a) x.2 ∧ h a x.1 ∉ O ∧ x ∉ G := fun a => by
    by_cases ha : a ∈ bad
    · obtain ⟨x, hx⟩ := not_forall.1 ha
      simp only [Classical.not_imp] at hx
      exact ⟨x, fun _ => hx⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h ha⟩
  choose x hx using hex
  set U := Ultrafilter.of (l ⊓ 𝓟 bad) with hUdef
  have hUle : (U : Filter Λ) ≤ l ⊓ 𝓟 bad := Ultrafilter.of_le _
  have hUl : (U : Filter Λ) ≤ l := hUle.trans inf_le_left
  have hUbad : ∀ᶠ a in (U : Filter Λ), a ∈ bad := hUle (mem_inf_of_right (mem_principal_self _))
  obtain ⟨q, hq, hqlim⟩ := hR.ultrafilter_le_nhds (U.map fun a => (x a).1)
    (le_principal_iff.2 (hUbad.mono fun a ha => (hx a ha).1))
  have hxq : Tendsto (fun a => (x a).1) (U : Filter Λ) (𝓝[R] q) :=
    tendsto_nhdsWithin_iff.2 ⟨hqlim, hUbad.mono fun a ha => (hx a ha).1⟩
  have hhq : Tendsto (fun a => h a (x a).1) (U : Filter Λ) (𝓝 (u.toFun q)) :=
    (h₀ q hq).comp ((tendsto_id'.2 hUl).prodMk hxq)
  have hqO : u.toFun q ∉ O := fun hc =>
    have hev := hUbad.and (hhq.eventually (hO.mem_nhds hc))
    let ⟨a, ha, ha'⟩ := hev.exists
    (hx a ha).2.2.1 ha'
  have hval : Tendsto (fun p : ℝ × B.Chain => (p.1, B.chainMap p.1 p.2))
      (U.map fun a => (s a, (x a).2) : Ultrafilter (ℝ × B.Chain)) (𝓝 (s₀, u.toFun q)) := by
    rw [Ultrafilter.coe_map, tendsto_map'_iff]
    refine Tendsto.congr' (hUbad.mono fun a ha => ?_)
      ((hs.mono_left hUl).prodMk_nhds hhq)
    exact Prod.ext rfl (hx a ha).2.1
  obtain ⟨⟨t, w⟩, htw, hle⟩ := (isProperMap_iff_ultrafilter.1 B.isProperMap_chainMap).2 hval
  obtain ⟨rfl, hw⟩ := Prod.mk.inj htw
  have hxlim : Tendsto x (U : Filter Λ) (𝓝 (q, w)) :=
    hxq.mono_right nhdsWithin_le_nhds |>.prodMk_nhds
      ((continuous_snd.tendsto (t, w)).comp (show Tendsto (fun a => (s a, (x a).2)) U _ from hle))
  obtain ⟨a, ha, ha'⟩ :=
    (hUbad.and (hxlim.eventually (hG.mem_nhds (hlim (q, w) hq hw.symm hqO)))).exists
  exact (hx a ha).2.2.2 ha'

omit [FiniteDimensional ℝ E] in
/-- The curve is constant as a family. -/
theorem tendstoC1At_const (q : u.carrier) :
    TendstoC1At (𝓡∂ 2) 𝓘(ℝ, E) (𝓝 (0 : ℝ)) (fun _ => u.toFun) u.toFun q :=
  tendstoC1At_slice (G := fun (_ : ℝ) => u.toFun) (n := ∞)
    (u.contMDiff_toFun.comp contMDiff_snd) (by simp) 0 q

variable {Z : Set u.carrier}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- Near a hit off `O` of a transverse curve, the interior hits of nearby maps are a single one
with the same sign, or none for a boundary hit. -/
theorem exists_nhds_eventually_hit (hdim : finrank ℝ E = 6) (hs : Tendsto s l (𝓝 s₀))
    (htr : u.IsTransverseOff B s₀ Z) (hhol : u.IsHolomorphicOn J ((𝓡∂ 2).boundary _))
    (hJt : (σ s₀).IsTamed J) (hJc : B.IsCompatible s₀ J)
    (hZ : ∀ p ∈ Z, u.toFun p ∈ O) {x₀ : u.carrier × B.Chain}
    (hh : TendstoC1At (𝓡∂ 2) 𝓘(ℝ, E) l h u.toFun x₀.1) (hR : R ∈ 𝓝 x₀.1)
    (hbd : ∀ᶠ a in l, MapsTo (h a) ((𝓡∂ 2).boundary u.carrier ∩ R) (range (B.map (s a))))
    (hx₀ : u.toFun x₀.1 = B.chainMap s₀ x₀.2) (hxO : u.toFun x₀.1 ∉ O)
    {U : Set (u.carrier × B.Chain)} (hU : U ∈ 𝓝 x₀) :
    ∃ W : Set (u.carrier × B.Chain), IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
      (x₀.1 ∈ (𝓡∂ 2).boundary u.carrier → ∀ᶠ a in l, ∀ y ∈ W,
        h a y.1 = B.chainMap (s a) y.2 → y.1 ∈ (𝓡∂ 2).boundary u.carrier) ∧
      (x₀.1 ∈ (𝓡∂ 2).interior u.carrier → ∀ᶠ a in l, ∃ y ∈ W,
        h a y.1 = B.chainMap (s a) y.2 ∧ (∀ z ∈ W, h a z.1 = B.chainMap (s a) z.2 → z = y) ∧
        intersectionSign u.orientation B.chainOrientation B.ambientOrientation (h a)
            (B.chainMap (s a)) y.1 y.2 =
          intersectionSign u.orientation B.chainOrientation B.ambientOrientation u.toFun
            (B.chainMap s₀) x₀.1 x₀.2) := by
  have hnZ : x₀.1 ∉ Z := fun hc => hxO (hZ _ hc)
  rcases ModelWithCorners.isInteriorPoint_or_isBoundaryPoint (I := 𝓡∂ 2) x₀.1 with hi | hb
  · have hnb : x₀.1 ∉ (𝓡∂ 2).boundary u.carrier := fun hc =>
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (I := 𝓡∂ 2) x₀.1).1 hi hc
    obtain ⟨hnL, hsurj⟩ := htr.2.2 x₀.1 ⟨hi, hnZ⟩
    have hw : x₀.2 ∉ range B.boundaryParam := by
      rintro ⟨m, hm⟩
      refine hnL ⟨Sum.elim id id m, ?_⟩
      rw [hx₀, ← hm, B.chainMap_boundaryParam]
    have hwi : (𝓡∂ 4).IsInteriorPoint x₀.2 :=
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (I := 𝓡∂ 4) x₀.2).2
        fun hc => hw (B.isBoundary.2.2.1 ▸ hc)
    have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)) = finrank ℝ E := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, hdim]
    have hbij : Bijective (sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) u.toFun (B.chainMap s₀) x₀.1 x₀.2) :=
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 (hsurj x₀.2 hx₀),
        hsurj x₀.2 hx₀⟩
    obtain ⟨W, hWo, hxW, hWU, hW⟩ := hh.exists_nhds_eventually_existsUnique
      (B.tendstoC1At_chainMap hs x₀.2) hi hwi hx₀ hbij u.orientation B.chainOrientation
      B.ambientOrientation (U := U) hU
    exact ⟨W, hWo, hxW, hWU, fun hc => absurd hc hnb, fun _ => hW⟩
  · have hw : x₀.2 ∈ range B.boundaryParam := (htr.2.1 _ ⟨hb, hnZ⟩).1.2.2 _ hx₀.symm
    have hev := eventually_chain_hit_mem_boundary u B hs hh hR hbd hb htr.1 hJt hJc
      (hhol _ hb) ((htr.2.1 _ ⟨hb, hnZ⟩).2) hw hx₀
    obtain ⟨pa, hpa, pz, hpz, hp⟩ := eventually_prod_iff.1 hev
    rw [← nhds_prod_eq] at hpz
    obtain ⟨W, hWsub, hWo, hxW⟩ := mem_nhds_iff.1 (inter_mem hpz hU)
    refine ⟨W, hWo, hxW, hWsub.trans inter_subset_right, fun _ => ?_, fun hi => ?_⟩
    · filter_upwards [hpa] with a ha y hy
      exact hp ha (hWsub hy).1
    · exact absurd hb
        ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (I := 𝓡∂ 2) x₀.1).1 hi)

/-- A transverse curve has only finitely many interior hits in a compact region off `O`. -/
theorem finite_interior_hits (hdim : finrank ℝ E = 6)
    (htr : u.IsTransverseOff B s₀ Z) (hhol : u.IsHolomorphicOn J ((𝓡∂ 2).boundary _))
    (hJt : (σ s₀).IsTamed J) (hJc : B.IsCompatible s₀ J)
    (hZ : ∀ p ∈ Z, u.toFun p ∈ O) (hR : IsCompact R) (hO : IsOpen O) [T2Space X] :
    IsCompact {x : u.carrier × B.Chain |
        x.1 ∈ R ∧ u.toFun x.1 = B.chainMap s₀ x.2 ∧ u.toFun x.1 ∉ O} ∧
      {x : u.carrier × B.Chain | x.1 ∈ (𝓡∂ 2).interior u.carrier ∧ x.1 ∈ R ∧
        u.toFun x.1 = B.chainMap s₀ x.2 ∧ u.toFun x.1 ∉ O}.Finite := by
  set H := {x : u.carrier × B.Chain |
    x.1 ∈ R ∧ u.toFun x.1 = B.chainMap s₀ x.2 ∧ u.toFun x.1 ∉ O} with hH
  have hu := u.contMDiff_toFun.continuous
  have hc : Continuous (B.chainMap s₀) :=
    B.contMDiff_chainMap.continuous.comp (continuous_const.prodMk continuous_id)
  have hK : IsCompact (Prod.snd '' ((fun p : ℝ × B.Chain => (p.1, B.chainMap p.1 p.2)) ⁻¹'
      ({s₀} ×ˢ (u.toFun '' R)))) :=
    (B.isProperMap_chainMap.isCompact_preimage (isCompact_singleton.prod (hR.image hu))).image
      continuous_snd
  have hHc : IsCompact H := by
    refine IsCompact.of_isClosed_subset (hR.prod hK) ?_ fun x hx => ⟨hx.1, ?_⟩
    · exact (hR.isClosed.preimage continuous_fst).inter
        ((isClosed_eq (hu.comp continuous_fst) (hc.comp continuous_snd)).inter
          (hO.isClosed_compl.preimage (hu.comp continuous_fst)))
    · exact ⟨(s₀, x.2), ⟨rfl, x.1, hx.1, hx.2.1⟩, rfl⟩
  refine ⟨hHc, ?_⟩
  have key : ∀ x ∈ H, ∃ W : Set (u.carrier × B.Chain), IsOpen W ∧ x ∈ W ∧
      ∀ y ∈ W, y.1 ∈ (𝓡∂ 2).interior u.carrier → u.toFun y.1 = B.chainMap s₀ y.2 → y = x := by
    intro x hx
    obtain ⟨W, hWo, hxW, -, hb, hi⟩ := exists_nhds_eventually_hit u B (s := fun _ : ℝ => s₀)
      (l := 𝓝 (0 : ℝ)) (h := fun _ => u.toFun) hdim tendsto_const_nhds htr hhol hJt hJc hZ
      (tendstoC1At_const u x.1) univ_mem (Eventually.of_forall fun _ =>
      htr.1.mono_left inter_subset_left) hx.2.1 hx.2.2 (U := univ) univ_mem
    refine ⟨W, hWo, hxW, fun y hy hyi hy' => ?_⟩
    rcases ModelWithCorners.isInteriorPoint_or_isBoundaryPoint (I := 𝓡∂ 2) x.1 with hxi | hxb
    · obtain ⟨z, -, -, hz, -⟩ := (hi hxi).self_of_nhds
      exact (hz y hy hy').trans (hz x hxW hx.2.1).symm
    · exact absurd ((hb hxb).self_of_nhds y hy hy')
        ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (I := 𝓡∂ 2) y.1).1 hyi)
  choose! W hWo hxW hW using key
  obtain ⟨t, htH, htc⟩ := hHc.elim_nhds_subcover W fun x hx => (hWo x hx).mem_nhds (hxW x hx)
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (htc hy.2)
  rw [hW x (htH x hx) y hyx hy.1 hy.2.2.1]
  exact hx

/-- **Stability of the chain hits.**  Maps near a transverse curve, with boundary on the nearby
Lagrangians, have its weighted signed number of interior hits off `O`. -/
theorem eventually_chainHits_eq [T2Space X] (hdim : finrank ℝ E = 6)
    (hs : Tendsto s l (𝓝 s₀)) (htr : u.IsTransverseOff B s₀ Z)
    (hhol : u.IsHolomorphicOn J ((𝓡∂ 2).boundary _)) (hJt : (σ s₀).IsTamed J)
    (hJc : B.IsCompatible s₀ J)
    (hZ : ∀ p ∈ Z, u.toFun p ∈ O) (hR : IsCompact R) (hO : IsOpen O)
    (hRO : u.toFun ⁻¹' Oᶜ ⊆ interior R)
    (hfr : ∀ p ∈ (𝓡∂ 2).interior u.carrier, ∀ w, u.toFun p = B.chainMap s₀ w →
      u.toFun p ∉ frontier O)
    (h₀ : ∀ q ∈ R, Tendsto (fun p : Λ × u.carrier => h p.1 p.2) (l ×ˢ 𝓝[R] q) (𝓝 (u.toFun q)))
    (h₁ : ∀ q ∈ interior R, TendstoC1At (𝓡∂ 2) 𝓘(ℝ, E) l h u.toFun q)
    (hbd : ∀ᶠ a in l, MapsTo (h a) ((𝓡∂ 2).boundary u.carrier ∩ R) (range (B.map (s a)))) :
    ∀ᶠ a in l, chainHits u B (h a) (s a) R O = chainHits u B u.toFun s₀ R O := by
  obtain ⟨hHc, hIfin⟩ := finite_interior_hits u B hdim htr hhol hJt hJc hZ hR hO
  set H := {x : u.carrier × B.Chain |
    x.1 ∈ R ∧ u.toFun x.1 = B.chainMap s₀ x.2 ∧ u.toFun x.1 ∉ O} with hH
  set I₀ := {x : u.carrier × B.Chain | x.1 ∈ (𝓡∂ 2).interior u.carrier ∧ x.1 ∈ R ∧
    u.toFun x.1 = B.chainMap s₀ x.2 ∧ u.toFun x.1 ∉ O} with hI₀
  have hIH : I₀ ⊆ H := fun x hx => hx.2
  have hint : ∀ x ∈ H, x.1 ∈ interior R := fun x hx => hRO hx.2.2
  obtain ⟨V, hV, hVd⟩ := hIfin.t2_separation
  -- a good neighbourhood of each interior hit
  have keyI : ∀ x ∈ I₀, ∃ W : Set (u.carrier × B.Chain), IsOpen W ∧ x ∈ W ∧ W ⊆ V x ∧
      ∀ᶠ a in l, ∃ y ∈ W, (y.1 ∈ (𝓡∂ 2).interior u.carrier ∧ y.1 ∈ R ∧ h a y.1 ∉ O) ∧
        h a y.1 = B.chainMap (s a) y.2 ∧ (∀ z ∈ W, h a z.1 = B.chainMap (s a) z.2 → z = y) ∧
        B.chainWeight y.2 * intersectionSign u.orientation B.chainOrientation B.ambientOrientation
            (h a) (B.chainMap (s a)) y.1 y.2 =
          B.chainWeight x.2 * intersectionSign u.orientation B.chainOrientation
            B.ambientOrientation u.toFun (B.chainMap s₀) x.1 x.2 := by
    intro x hx
    have hxi := hint x (hIH hx)
    have hout : (closure O)ᶜ ∈ 𝓝 (u.toFun x.1) := by
      refine isClosed_closure.isOpen_compl.mem_nhds fun hc => hfr x.1 hx.1 x.2 hx.2.2.1 ?_
      rw [hO.frontier_eq]
      exact ⟨hc, hx.2.2.2⟩
    obtain ⟨pa, hpa, pq, hpq, hpp⟩ :=
      eventually_prod_iff.1 ((h₁ x.1 hxi).tendsto.eventually hout)
    obtain ⟨W, hWo, hxW, hWU, -, hW⟩ := exists_nhds_eventually_hit u B hdim hs htr hhol hJt hJc hZ
      (h₁ x.1 hxi) (mem_interior_iff_mem_nhds.1 hxi) hbd hx.2.2.1 hx.2.2.2
      (U := V x ∩ ((interior R ∩ (𝓡∂ 2).interior u.carrier ∩ {q | pq q}) ×ˢ
        {w | B.chainWeight w = B.chainWeight x.2}))
      (inter_mem ((hV x).2.mem_nhds (hV x).1) (prod_mem_nhds
        (inter_mem (inter_mem (isOpen_interior.mem_nhds hxi)
          (((𝓡∂ 2).isOpen_interior (n := 1) one_ne_zero).mem_nhds hx.1)) hpq)
        ((B.chainWeight.isLocallyConstant.isOpen_fiber _).mem_nhds rfl)))
    refine ⟨W, hWo, hxW, hWU.trans inter_subset_left, ?_⟩
    filter_upwards [hW hx.1, hpa] with a ⟨y, hy, hyc, hyu, hys⟩ ha
    have hyU := (hWU hy).2
    refine ⟨y, hy, ⟨hyU.1.1.2, interior_subset hyU.1.1.1,
      fun hc => hpp ha hyU.1.2 (subset_closure hc)⟩, hyc, hyu, ?_⟩
    rw [hys, show B.chainWeight y.2 = B.chainWeight x.2 from hyU.2]
  choose! W hWo hxW hWV hW using keyI
  -- and of each boundary hit
  have keyB : ∀ x ∈ H, x ∉ I₀ → ∃ G : Set (u.carrier × B.Chain), IsOpen G ∧ x ∈ G ∧
      ∀ᶠ a in l, ∀ y ∈ G, h a y.1 = B.chainMap (s a) y.2 →
        y.1 ∈ (𝓡∂ 2).boundary u.carrier := by
    intro x hx hxI
    obtain ⟨G, hGo, hxG, -, hG, -⟩ := exists_nhds_eventually_hit u B hdim hs htr hhol hJt hJc hZ
      (h₁ x.1 (hint x hx)) (mem_interior_iff_mem_nhds.1 (hint x hx)) hbd hx.2.1 hx.2.2
      (U := univ) univ_mem
    refine ⟨G, hGo, hxG, hG ?_⟩
    rcases ModelWithCorners.isInteriorPoint_or_isBoundaryPoint (I := 𝓡∂ 2) x.1 with hi | hb
    · exact absurd ⟨hi, hx⟩ hxI
    · exact hb
  choose! G hGo hxG hG using keyB
  obtain ⟨t, htH, htc⟩ := (hHc.diff (isOpen_biUnion hWo)).elim_nhds_subcover G
    fun x hx => (hGo x hx.1 fun hc => hx.2 (mem_biUnion hc (hxW x hc))).mem_nhds
      (hxG x hx.1 fun hc => hx.2 (mem_biUnion hc (hxW x hc)))
  have hcover := eventually_hit_mem u B hs hR hO h₀
    (G := (⋃ x ∈ I₀, W x) ∪ ⋃ x ∈ t, G x)
    ((isOpen_biUnion hWo).union (isOpen_biUnion fun x hx =>
      hGo x (htH x hx).1 fun hc => (htH x hx).2 (mem_biUnion hc (hxW x hc))))
    fun x hxR hxc hxO => by
      by_cases hxu : x ∈ ⋃ z ∈ I₀, W z
      · exact Or.inl hxu
      · exact Or.inr (htc ⟨⟨hxR, hxc, hxO⟩, hxu⟩)
  have hGall : ∀ᶠ a in l, ∀ x ∈ t, ∀ y ∈ G x, h a y.1 = B.chainMap (s a) y.2 →
      y.1 ∈ (𝓡∂ 2).boundary u.carrier :=
    t.finite_toSet.eventually_all.2 fun x hx =>
      hG x (htH x hx).1 fun hc => (htH x hx).2 (mem_biUnion hc (hxW x hc))
  filter_upwards [hcover, hGall, hIfin.eventually_all.2 hW] with a hc hg hw
  choose! ξ hξW hξS hξc hξu hξv using hw
  set Za := {x : u.carrier × B.Chain | x.1 ∈ (𝓡∂ 2).interior u.carrier ∧ x.1 ∈ R ∧
    h a x.1 = B.chainMap (s a) x.2 ∧ h a x.1 ∉ O}
  have hbij : BijOn ξ I₀ Za := by
    refine ⟨fun x hx => ⟨(hξS x hx).1, (hξS x hx).2.1, hξc x hx, (hξS x hx).2.2⟩,
      fun x hx y hy hxy => ?_, fun y hy => ?_⟩
    · by_contra hne
      exact Set.disjoint_left.1 (hVd hx hy hne) (hWV x hx (hξW x hx))
        (hxy ▸ hWV y hy (hξW y hy))
    · rcases hc y hy.2.1 hy.2.2.1 hy.2.2.2 with hyW | hyG
      · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hyW
        exact ⟨x, hx, (hξu x hx y hyx hy.2.2.1).symm⟩
      · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hyG
        exact absurd (hg x hx y hyx hy.2.2.1)
          ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (I := 𝓡∂ 2) y.1).1 hy.1)
  have hsupp : ∀ (f : u.carrier → X) (t : ℝ), chainHits u B f t R O =
      ∑ᶠ x ∈ {x : u.carrier × B.Chain | x.1 ∈ (𝓡∂ 2).interior u.carrier ∧ x.1 ∈ R ∧
        f x.1 = B.chainMap t x.2 ∧ f x.1 ∉ O}, B.chainWeight x.2 *
        intersectionSign u.orientation B.chainOrientation B.ambientOrientation
          f (B.chainMap t) x.1 x.2 := fun f t =>
    finsum_mem_inter_support_eq' _ _ _ fun x hx =>
      ⟨fun hm => ⟨hm.1, hm.2.1, (intersectionSign_ne_zero_iff.1 (right_ne_zero_of_mul hx)).1,
        hm.2.2⟩, fun hm => ⟨hm.1, hm.2.1, hm.2.2.2⟩⟩
  rw [hsupp, hsupp]
  exact (finsum_mem_eq_of_bijOn ξ hbij fun x hx => (hξv x hx).symm).symm

end NodalMap

end SkeinsOnBranes
