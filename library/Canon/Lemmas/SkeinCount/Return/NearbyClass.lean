/-
The class of a curve near a nodal one, relative to the points off the curve where the chain
comes back.
-/
import Canon.Geometry.SkeinCount.CurveSpace
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.SkeinCount.Return.Collapse
import Canon.Lemmas.SkeinCount.Return.OffReturn
import Canon.Lemmas.SkeinCount.Return.Track
import Canon.Lemmas.SkeinCount.Stability.C1Filter

/-!
# The class of nearby curves

A curve near a nodal one `c₀` is close to it off the nodes, after a reparametrisation, and is
otherwise near the images of the nodes.  So the two have the same class relative to the points of
the Lagrangians to which the chain does not come back, if the boundary of `c₀` is there.

## Main results

* `SkeinsOnBranes.HasCurveTopology.eventually_exists_graph`: nearby curves have nearby graphs.
* `SkeinsOnBranes.HasCurveTopology.eventually_hasClass_offReturn`: they have the same class.
-/

open AlgebraicTopology Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {Ω : Type*} [TopologicalSpace Ω] {curve : Ω → NodalMap E X}

/-- **Nearby curves near the graph.**  In a space of curves, let `U` be open around the nodes of
`c₀`.  Every curve near `c₀` has, after a reparametrisation over an open set containing the part
outside `U`, its graph in a given neighbourhood of that of `c₀`, and the rest of it lies in `U`. -/
theorem HasCurveTopology.eventually_exists_graph (h : HasCurveTopology curve) (c₀ : Ω) {U : Set X}
    (hU : IsOpen U) (hnodes : ∀ p q, s(p, q) ∈ (curve c₀).nodes → (curve c₀).toFun p ∈ U)
    {O : Set ((curve c₀).carrier × X)} (hO : IsOpen O) (hv : ∀ p, (p, (curve c₀).toFun p) ∈ O) :
    ∀ᶠ c in 𝓝 c₀, ∃ (V : Set (curve c₀).carrier) (ψ : (curve c₀).carrier → (curve c).carrier),
      IsOpen V ∧ (curve c₀).toFun ⁻¹' Uᶜ ⊆ V ∧ ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ψ V ∧ InjOn ψ V ∧
      (∀ p ∈ V, (curve c₀).orientation.PreservesAt (curve c).orientation ψ p ∧
        (p ∈ (𝓡∂ 2).boundary (curve c₀).carrier ↔ ψ p ∈ (𝓡∂ 2).boundary (curve c).carrier)) ∧
      (∀ p ∈ V, (p, (curve c).toFun (ψ p)) ∈ O) ∧ (curve c).toFun '' (ψ '' V)ᶜ ⊆ U := by
  let ζ : (curve c₀).carrier → TangentBundle (𝓡∂ 2) (curve c₀).carrier := fun p => ⟨p, 0⟩
  have hK : IsCompact (range ζ) := isCompact_range (Bundle.Trivialization.continuous_zeroSection ℝ)
  let N : Set (TangentBundle (𝓡∂ 2) (curve c₀).carrier × TangentBundle 𝓘(ℝ, E) X) :=
    (fun q => (q.1.proj, q.2.proj)) ⁻¹' O
  have hN : IsOpen N := hO.preimage (((FiberBundle.continuous_proj _ _).comp continuous_fst).prodMk
    ((FiberBundle.continuous_proj _ _).comp continuous_snd))
  obtain ⟨L, hL, hLc⟩ := exists_finset_boxes ((curve c₀).contMDiff_toFun.of_le (by simp)) hK hN
    (by rintro _ ⟨p, rfl⟩; exact hv p)
  let g : Fin L.card → Set (TangentBundle (𝓡∂ 2) (curve c₀).carrier) ×
    Set (TangentBundle 𝓘(ℝ, E) X) := fun j => (L.equivFin.symm j).1
  filter_upwards [h.2 c₀ U hU hnodes L.card (fun j => (g j).1) (fun j => (g j).2)
    fun j => hL _ (L.equivFin.symm j).2] with c ⟨V, ψ, hV, hsub, hψ, hinj, hp, hj, hrest⟩
  refine ⟨V, ψ, hV, hsub, hψ, hinj, hp, fun p hpV => ?_, hrest⟩
  obtain ⟨b, hb, hpb, hbN⟩ := hLc (ζ p) ⟨p, rfl⟩
  have h1 := hj (L.equivFin ⟨b, hb⟩) (ζ p)
  simp only [g, Equiv.symm_apply_apply] at h1
  exact hbN (a := (ζ p, _)) ⟨hpb, h1 hpb hpV⟩

variable [FiniteDimensional ℝ E] [T2Space X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}

/-- **Nearby curves have the same class relative to the points off `γ`.**  The boundary of the
curve `c₀`, and the nodes which lie on the Lagrangian, are at points off `γ`.  Then so are the
boundaries of the curves near `c₀` at nearby times, and their classes are that of `c₀`. -/
theorem HasCurveTopology.eventually_hasClass_offReturn (h : HasCurveTopology curve) {c₀ : Ω}
    {s₀ : ℝ} (hb : ∀ p ∈ (𝓡∂ 2).boundary (curve c₀).carrier,
      ((curve c₀).toFun p, s₀) ∈ B.offReturn)
    (hn : ∀ p q, s(p, q) ∈ (curve c₀).nodes → (curve c₀).toFun p ∈ range (B.map s₀) →
      ((curve c₀).toFun p, s₀) ∈ B.offReturn) :
    ∀ᶠ q : ℝ × Ω in 𝓝 (s₀, c₀),
      MapsTo (curve q.2).toFun ((𝓡∂ 2).boundary (curve q.2).carrier) (range (B.map q.1)) →
      (∀ p ∈ (𝓡∂ 2).boundary (curve q.2).carrier, ((curve q.2).toFun p, q.1) ∈ B.offReturn) ∧
      ∀ A, SkeinCount.HasClass B.offReturn (fun p => ((curve q.2).toFun p, q.1)) A →
        SkeinCount.HasClass B.offReturn (fun p => ((curve c₀).toFun p, s₀)) A := by
  set v := curve c₀
  have hv : Continuous v.toFun := v.contMDiff_toFun.continuous
  have hvs : Continuous fun p => (v.toFun p, s₀) := hv.prodMk continuous_const
  have hbc : IsClosed ((𝓡∂ 2).boundary v.carrier) :=
    ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
  let D : Set v.carrier := {p | ∃ q, s(p, q) ∈ v.nodes}
  have hD : D.Finite := by
    have hfin : ∀ z : Sym2 v.carrier, {p | p ∈ z}.Finite := Sym2.ind fun a b =>
      (toFinite {a, b}).subset fun p hp => Sym2.mem_iff.1 hp
    refine (v.nodes.finite_toSet.biUnion fun z _ => hfin z).subset fun p hp => ?_
    obtain ⟨q, hq⟩ := hp
    exact mem_iUnion₂.2 ⟨s(p, q), hq, Sym2.mem_mk_left p q⟩
  -- a neighbourhood of the boundary and of the nodes
  obtain ⟨N', _, _, _, i, hi, hir⟩ := B.exists_track_eq_range
  let _ : ChartedSpace (E × ℝ) (X × ℝ) := (inferInstance : ChartedSpace (ModelProd E ℝ) (X × ℝ))
  have : IsManifold 𝓘(ℝ, E × ℝ) ∞ (X × ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact (inferInstance : IsManifold (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞ (X × ℝ))
  have hLi : B.offReturn ⊆ range i := hir ▸ fun q ⟨m, hm, _⟩ => ⟨m, hm⟩
  have hLc : IsClosed (range i \ B.offReturn) := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun q hq => ?_)
    by_cases hqi : q ∈ range i
    · have hqL : q ∈ B.offReturn := by_contra fun h => hq ⟨hqi, h⟩
      filter_upwards [BraneFamily.eventually_mem_offReturn hqL] with q' hq' h'
      exact h'.2 (hq' (hir ▸ h'.1))
    · filter_upwards [hi.isClosed_range.isOpen_compl.mem_nhds hqi] with q' hq' h'
      exact hq' h'.1
  obtain ⟨Y, hY, hKY, hYL, hYr⟩ := exists_homologousRel_open (E × ℝ) (ℝ × EuclideanSpace ℝ (Fin 3))
    hi hLi hLc (hbc.isCompact.image hvs) (image_subset_iff.2 hb) (hD.image fun p => (v.toFun p, s₀))
    (by rintro _ ⟨p, ⟨q, hq⟩, rfl⟩ hx; exact hn p q hq (hir.subset hx))
  -- neighbourhoods of the nodes in `X` and in the domain
  have hYs : IsOpen {x : X | (x, s₀) ∈ Y} := hY.preimage (by fun_prop)
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  obtain ⟨U', hU'c, hDU', hU'Y⟩ := exists_compact_between (hD.image v.toFun).isCompact hYs
    (image_subset_iff.2 fun p hp => hKY (Or.inr ⟨p, hp, rfl⟩))
  have hU' : interior U' ⊆ U' := interior_subset
  obtain ⟨W, hW, hCW, hWY⟩ := normal_exists_closure_subset
    (hbc.union (hU'c.isClosed.preimage hv)) (hY.preimage hvs)
    (union_subset (fun p hp => hKY (Or.inl ⟨p, hp, rfl⟩)) fun p hp => hU'Y hp)
  -- short paths between nearby curves
  obtain ⟨N, Γ, hN, hKN, hΓ, hΓ1, hΓx⟩ := BareCurves.exists_shortPaths E (isCompact_range hv)
  let path : ((v.carrier × X) × ℝ) × unitInterval → X × ℝ := fun q =>
    (Γ ((v.toFun q.1.1.1, q.1.1.2), q.2), (1 - (q.2 : ℝ)) * s₀ + q.2 * q.1.2)
  let N₁ : Set ((v.carrier × X) × ℝ) := (fun q => (v.toFun q.1.1, q.1.2)) ⁻¹' N
  have hN₁ : IsOpen N₁ := hN.preimage (by fun_prop)
  have hpath : ContinuousOn path (N₁ ×ˢ univ) := by
    refine (hΓ.comp (Continuous.continuousOn (by fun_prop)) fun q hq => ⟨hq.1, trivial⟩).prodMk
      (Continuous.continuousOn (by fun_prop))
  let Z : Set ((v.carrier × X) × ℝ) := {q | ∀ t, (q, t) ∈ N₁ ×ˢ univ ∩ path ⁻¹' Y}
  have hZ : IsOpen Z := BareCurves.isOpen_setOf_forall_mem
    (hpath.isOpen_inter_preimage (hN₁.prod isOpen_univ) hY)
  obtain ⟨O₁, S₁, hO₁, hS₁, hWO₁, hsS₁, hOS₁⟩ := generalized_tube_lemma
    (isClosed_closure.isCompact.image (continuous_id.prodMk hv)) (isCompact_singleton (x := s₀)) hZ
    (by
      rintro ⟨_, s⟩ ⟨⟨p, hp, rfl⟩, rfl⟩ t
      have hpN : (v.toFun p, v.toFun p) ∈ N := hKN _ (mem_range_self p)
      refine ⟨⟨hpN, trivial⟩, ?_⟩
      have e : path (((p, v.toFun p), s), t) = (v.toFun p, s) :=
        Prod.ext (hΓx _ _ hpN) (by show (1 - (t : ℝ)) * s + t * s = s; ring)
      exact (congrArg (· ∈ Y) e).mpr (hWY hp))
  obtain ⟨O₂, S₂, hO₂, hS₂, hUO₂, hsS₂, hOS₂⟩ := generalized_tube_lemma hU'c
    (isCompact_singleton (x := s₀)) hY (by rintro ⟨x, _⟩ ⟨hx, rfl⟩; exact hU'Y hx)
  have hc := h.eventually_exists_graph c₀ isOpen_interior
    (fun p q hpq => hDU' (mem_image_of_mem v.toFun ⟨q, hpq⟩))
    (O := (fun q => (v.toFun q.1, q.2)) ⁻¹' N ∩ (Prod.fst ⁻¹' (closure W)ᶜ ∪ O₁))
    ((hN.preimage (by fun_prop)).inter
      ((isClosed_closure.isOpen_compl.preimage continuous_fst).union hO₁))
    fun p => ⟨hKN _ (mem_range_self p), (em (p ∈ closure W)).symm.imp_right fun hp =>
      hWO₁ ⟨p, hp, rfl⟩⟩
  filter_upwards [((hS₁.inter hS₂).eventually_mem ⟨hsS₁ rfl, hsS₂ rfl⟩).prod_nhds hc]
  rintro ⟨s, c⟩ ⟨⟨hs1, hs2⟩, hc⟩ hu
  dsimp only at hc hu ⊢
  generalize curve c = u at hc hu ⊢
  obtain ⟨V, ψ, hV, hUV, hψ, hψi, hψp, hψO, hrest⟩ := hc
  have hY1 : ∀ p ∈ V, p ∈ closure W → ∀ t, path (((p, u.toFun (ψ p)), s), t) ∈ Y :=
    fun p hp hpW t => (hOS₁ ⟨(hψO p hp).2.resolve_left (not_not.2 hpW), hs1⟩ t).2
  have hY2 : ∀ p ∈ V, p ∈ closure W → (u.toFun (ψ p), s) ∈ Y := fun p hp hpW => by
    have e : path (((p, u.toFun (ψ p)), s), 1) = (u.toFun (ψ p), s) :=
      Prod.ext (hΓ1 _ (hψO p hp).1).2 (by simp [path])
    exact e ▸ hY1 p hp hpW 1
  have hY3 : ∀ q ∉ ψ '' V, (u.toFun q, s) ∈ Y := fun q hq =>
    hOS₂ ⟨hUO₂ (hU' (hrest ⟨q, hq, rfl⟩)), hs2⟩
  have hbY : ∀ q ∈ (𝓡∂ 2).boundary u.carrier, (u.toFun q, s) ∈ Y := fun q hq => by
    by_cases hqV : q ∈ ψ '' V
    · obtain ⟨p, hp, rfl⟩ := hqV
      exact hY2 p hp (subset_closure (hCW (Or.inl ((hψp p hp).2.2 hq))))
    · exact hY3 q hqV
  refine ⟨fun q hq => hYL ⟨hbY q hq, hir ▸ hu hq⟩, fun A hA => ?_⟩
  obtain ⟨hus, hu', z, hz, rfl⟩ := SkeinCount.hasClass_iff.1 hA
  obtain ⟨y, hy⟩ := Manifold.exists_isFundamentalCycle_surface
    (SkeinCount.BorderedRiemannSurface.orientation v.carrier)
  have hov : v.orientation = SkeinCount.BorderedRiemannSurface.orientation v.carrier :=
    Manifold.Orientation.ext v.orientation_eq
  have hou : u.orientation = SkeinCount.BorderedRiemannSurface.orientation u.carrier :=
    Manifold.Orientation.ext u.orientation_eq
  -- the part of the domain off the nodes
  have hAV : ∀ p ∉ W, p ∈ V := fun p hp => hUV fun h => hp (hCW (Or.inr (hU' h)))
  let V' : Opens v.carrier := ⟨V, hV⟩
  let A' : Set V' := {p | (p : v.carrier) ∉ W}
  have hA' : IsCompact A' := by
    refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    convert hW.isClosed_compl.isCompact using 1
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · exact fun hp => ⟨⟨p, hAV p hp⟩, hp, rfl⟩
  have hAi : ∀ p ∈ A', (𝓡∂ 2).IsInteriorPoint p := fun p hp =>
    ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint (p : v.carrier)).resolve_right fun h =>
      hp (hCW (Or.inl h))
  obtain ⟨ν, hν, hν'⟩ := Manifold.exists_forall_isLocalCycleAt
    (v.orientation.restrictOpens V') finrank_euclideanSpace_fin hA' hAi
  let ι : C(V', v.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(V', u.carrier) := ⟨fun p => ψ p, hψ.continuousOn.comp_continuous
    continuous_subtype_val fun p => p.2⟩
  have hι : ∀ p : V', MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ι p := fun p =>
    (contMDiff_subtype_val (n := ∞) p).mdifferentiableAt (by simp)
  have hιo : ∀ p : V', (v.orientation.restrictOpens V').PreservesAt v.orientation ι p :=
    v.orientation.restrictOpens_preserves V'
  have hψd : ∀ p : V', MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ψ (ι p) := fun p =>
    (hψ.contMDiffAt (hV.mem_nhds p.2)).mdifferentiableAt (by simp)
  have hvy : HomologousRel Y (singularChainPush 2 ⟨_, hvs⟩ (singularChainPush 2 ι ν))
      (singularChainPush 2 ⟨_, hvs⟩ y) :=
    HomologousRel.push ⟨_, hvs⟩ (S := W) (T := Y) (fun p hp => hWY (subset_closure hp))
      (homologousRel_push (f := ι) Subtype.val_injective hAi (fun p _ => ⟨hι p, hιo p⟩) hW
        (subset_union_left.trans hCW) (fun p hp => not_not.1 hp)
          (fun q hq => ⟨⟨q, hAV q hq⟩, hq, rfl⟩) hν hν' (hov ▸ hy))
  have huz : HomologousRel Y (singularChainPush 2 ⟨_, hus⟩ (singularChainPush 2 f ν))
      (singularChainPush 2 ⟨_, hus⟩ z) := by
    refine HomologousRel.push ⟨_, hus⟩ (S := (fun p => (u.toFun p, s)) ⁻¹' Y) (fun p hp => hp)
      (homologousRel_push (f := f) (fun p p' h => Subtype.ext (hψi p.2 p'.2 h)) hAi
        (fun p _ => ⟨(hψd p).comp p (hι p), Manifold.Orientation.PreservesAt.comp (g := ψ)
          (hψp p p.2).1 (hιo p) (hψd p) (hι p)⟩) (hY.preimage hus) hbY
            (fun p hp => hY2 p p.2 (subset_closure (not_not.1 hp))) (fun q hq => ?_) hν hν'
              (hou ▸ hz))
    obtain ⟨p, hp, rfl⟩ : q ∈ ψ '' V := by_contra fun h => hq (hY3 q h)
    exact ⟨⟨p, hp⟩, fun hpW => hq (hY2 p hp (subset_closure hpW)), rfl⟩
  have hF : HomologousRel Y (singularChainPush 2 ⟨_, hvs⟩ (singularChainPush 2 ι ν))
      (singularChainPush 2 ⟨_, hus⟩ (singularChainPush 2 f ν)) := by
    let G : C(unitInterval × V', X × ℝ) := ⟨fun q => path (((q.2, u.toFun (f q.2)), s), q.1),
      hpath.comp_continuous ((((continuous_subtype_val.comp continuous_snd).prodMk
        ((u.contMDiff_toFun.continuous.comp f.continuous).comp continuous_snd)).prodMk
          continuous_const).prodMk continuous_fst) fun q => ⟨(hψO q.2 q.2.2).1, trivial⟩⟩
    have h0 : homotopySlice G 0 = (⟨_, hvs⟩ : C(_, _)).comp ι := ContinuousMap.ext fun p =>
      Prod.ext (hΓ1 _ (hψO p p.2).1).1 (by simp [path, G, homotopySlice])
    have h1 : homotopySlice G 1 = (⟨_, hus⟩ : C(_, _)).comp f := ContinuousMap.ext fun p =>
      Prod.ext (hΓ1 _ (hψO p p.2).1).2 (by simp [path, G, homotopySlice])
    rw [← singularChainPush_comp, ← singularChainPush_comp, ← h0, ← h1]
    exact BareCurves.homologousRel_homotopySlice G (B := A'ᶜ)
      (fun p hp t => hY1 p p.2 (subset_closure (not_not.1 hp)) t) hν
  refine SkeinCount.hasClass_iff.2 ⟨hvs, hb, y, hy, ?_⟩
  exact relChainClass_eq_of_homologousRel (SkeinCount.push_mem hus hu' hz)
    (hYr _ _ (SkeinCount.push_mem hus hu' hz) (SkeinCount.push_mem hvs hb hy)
      ((huz.symm.trans hF.symm).trans hvy))

end SkeinsOnBranes
