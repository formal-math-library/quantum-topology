/-
Occurrence of graphs in one another: forms, parameters and stars.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Restrict
import Canon.Lemmas.Links5.Proofs.StringNet.PLPath

/-!
# What graphs have in common outside a set

A piecewise-linear graph and its topological form have the same occurrences in others, and new
parameters on the edges change none of them. Where a graph occurs in a second one, outside a closed
set, its edges and its stars are piecewise linear when those of the second are.

## Main results

* `Links5.StringNet.exists_eq_topData`: graph data without boundary points.
* `Links5.StringNet.isPLNear_of_occursOutside`, `Links5.StringNet.hasPLStar_of_occursOutside`:
  piecewise linearity is inherited.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation IsEmbeddedDisc GraphData unitSquare
  openUnitSquare)
open BordismPresentation.StringNets (squareCentre isEmbeddedDisc_comp IsStar.shrink
  isPiece_unitSquare interior_unitSquare squareCentre_mem)

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- Graph data without boundary points are those of the piecewise-linear setting. -/
theorem exists_eq_topData [TopologicalSpace S]
    (G : Canon.StringNet.GraphData (∅ : Canon.StringNet.BoundaryValue S C)) :
    ∃ D : GraphData C S, G = topData D := by
  obtain ⟨nV, nE, vertex, edge, source, target, colour, halfEdges, vertexColour⟩ := G
  have h : ∀ e, ∃ v, target e = .inl v := fun e => by
    rcases target e with v | b
    exacts [⟨v, rfl⟩, b.elim0]
  choose t ht using h
  obtain rfl : target = fun e => Sum.inl (t e) := funext ht
  exact ⟨⟨nV, nE, vertex, edge, source, t, colour, halfEdges, fun v =>
    vertexColour v ≫ eqToHom (lineObj_eq _).symm⟩, by simp [topData, toEnds]⟩

/-- Colours of vertices agree when they do after the identification of the two products. -/
theorem eq_of_comp_toEnds {L L' : List (C × Bool)} (e : L = L')
    {f : 𝟙_ C ⟶ BordismPresentation.StringNet.lineObj L}
    {f' : 𝟙_ C ⟶ BordismPresentation.StringNet.lineObj L'}
    (h : (f ≫ toEnds L) ≫ eqToHom (congrArg (Canon.endsObject id) e) = f' ≫ toEnds L') :
    f ≫ eqToHom (congrArg BordismPresentation.StringNet.lineObj e) = f' := by
  subst e
  rw [eqToHom_refl, Category.comp_id]
  exact (cancel_mono (eqToHom (lineObj_eq L))).1 (by simpa [toEnds] using h)

/-- What occurs topologically occurs. -/
theorem occursOutside_of_topData [TopologicalSpace S] {D D' : GraphData C S} {K : Set S}
    (h : (topData D).OccursOutside (topData D') K) : D.OccursOutside D' K :=
  ⟨h.1, fun v hv =>
    let ⟨v', h1, he, h2, h3⟩ := h.2 v hv
    ⟨v', h1, he, eq_of_comp_toEnds he h2, h3⟩⟩

/-- What occurs occurs topologically. -/
theorem occursOutside_topData [TopologicalSpace S] {D D' : GraphData C S} {K : Set S}
    (h : D.OccursOutside D' K) : (topData D).OccursOutside (topData D') K :=
  ⟨h.1, fun v hv => by
    obtain ⟨v', h1, he, h2, h3⟩ := h.2 v hv
    refine ⟨v', h1, he, ?_, h3⟩
    have key : ∀ {L L' : List (C × Bool)} (e : L = L')
        {f : 𝟙_ C ⟶ BordismPresentation.StringNet.lineObj L}
        {f' : 𝟙_ C ⟶ BordismPresentation.StringNet.lineObj L'},
        f ≫ eqToHom (congrArg BordismPresentation.StringNet.lineObj e) = f' →
          (f ≫ toEnds L) ≫ eqToHom (congrArg (Canon.endsObject id) e) = f' ≫ toEnds L' := by
      rintro L _ rfl f f' rfl
      simp
    exact key he h2⟩

section Time

variable {D : GraphData C S} {φ : Fin D.numEdges → ℝ → ℝ}

/-- New parameters on the edges, seen from a half-edge. -/
theorem exists_germ_comp (hφ : ∀ e, IsTimeChange (φ e)) (a : Fin D.numEdges × Bool) :
    ∃ ψ, IsTimeChange ψ ∧ ∀ t,
      GraphData.germ { D with edge := fun e => D.edge e ∘ φ e } a t = D.germ a (ψ t) := by
  obtain ⟨e, _ | _⟩ := a
  · refine ⟨fun t => 1 - φ e (1 - t), ⟨fun x hx y hy hxy => ?_, ?_, by simp [(hφ e).one], by
      simp [(hφ e).zero]⟩, fun t => ?_⟩
    · exact sub_lt_sub_left ((hφ e).strictMonoOn ⟨by linarith [hy.2], by linarith [hy.1]⟩
        ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)) 1
    · exact continuousOn_const.sub ((hφ e).continuousOn.comp (by fun_prop) fun t ht =>
        ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    · simp [GraphData.germ]
  · exact ⟨φ e, hφ e, fun t => rfl⟩

/-- New parameters on the edges change nothing that a graph has in common with others. -/
theorem agreeOutside_comp (hφ : ∀ e, IsTimeChange (φ e)) (K : Set S) :
    D.AgreeOutside { D with edge := fun e => D.edge e ∘ φ e } K := by
  choose χ hχ hχφ using fun e => (hφ e).exists_inverse
  have hsub : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → Icc a b ⊆ Icc 0 1 :=
    fun ha hb => Icc_subset_Icc ha.1 hb.2
  refine ⟨⟨fun e a ha b hb _ _ => ⟨e, χ e, rfl, (hχ e).strictMonoOn.mono (hsub ha hb),
      (hχ e).continuousOn.mono (hsub ha hb), (hχ e).mapsTo.mono_left (hsub ha hb), fun t ht =>
        congrArg (D.edge e) (hχφ e t (hsub ha hb ht))⟩,
      fun v _ => ⟨v, rfl, rfl, by simp, fun i a ha => ⟨a, ha, 1, by simp, ?_⟩⟩⟩,
    ⟨fun e a ha b hb _ _ => ⟨e, φ e, rfl, (hφ e).strictMonoOn.mono (hsub ha hb),
      (hφ e).continuousOn.mono (hsub ha hb), (hφ e).mapsTo.mono_left (hsub ha hb), fun _ _ => rfl⟩,
      fun v _ => ⟨v, rfl, rfl, by simp, fun i a ha => ⟨a, ha, 1, by simp, ?_⟩⟩⟩⟩
  · obtain ⟨ψ, hψ, hg⟩ := exists_germ_comp hφ a
    obtain ⟨ξ, hξ, hξψ⟩ := hψ.exists_inverse
    exact ⟨ξ, hξ.zero, hξ.strictMonoOn, hξ.continuousOn, hξ.mapsTo, fun t ht =>
      (hg _).trans (congrArg (D.germ a) (hξψ t ht))⟩
  · obtain ⟨ψ, hψ, hg⟩ := exists_germ_comp hφ a
    exact ⟨ψ, hψ.zero, hψ.strictMonoOn, hψ.continuousOn, hψ.mapsTo, fun t _ => (hg t).symm⟩

end Time

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {D D' : GraphData C S} {K : Set S}

/-- **An edge is piecewise linear where it occurs in a piecewise-linear graph.** -/
theorem isPLNear_of_occursOutside (hK : IsClosed K) (h : D.OccursOutside D' K)
    (hpl : ∀ e, IsPLBetween (D'.edge e) 0 1) {e : Fin D.numEdges}
    (hc : ContinuousOn (D.edge e) (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hte : D.edge e t ∉ K) : IsPLNear (D.edge e) t := by
  obtain ⟨a, b, hab, hn, hs⟩ := exists_Icc_mem_nhdsWithin ht
    (hc t ht (hK.isOpen_compl.mem_nhds hte))
  have ha := left_mem_Icc.2 hab.le
  have hb := right_mem_Icc.2 hab.le
  obtain ⟨e', ψ, -, hm, hψ, hI, he⟩ := h.1 e a (hs ha).1 b (hs hb).1 hab fun r hr => (hs hr).2
  exact ⟨a, b, hab, hn, fun r hr => (hs hr).1, (((hpl e').mono (hI ha).1 (hm ha hb hab)
    (hI hb).2).comp hab.le hm hψ).congr fun r hr => (he r hr).symm⟩

variable {σ : SurfaceOrientation S} {U : Set S}

/-- A disc shrunk towards its centre is a disc. -/
theorem isEmbeddedDisc_homothety {g : ℂ → S} (hg : IsEmbeddedDisc σ U g) {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    IsEmbeddedDisc σ U fun w => g (squareCentre + r • (w - squareCentre)) :=
  isEmbeddedDisc_comp hg (R := fun w => squareCentre + r • (w - squareCentre)) (by fun_prop)
    (fun w w' e => sub_left_injective (smul_right_injective ℂ hr.1.ne' (add_right_injective _ e)))
    (fun w hw => isPiece_unitSquare.convex.add_smul_sub_mem
      (BordismPresentation.StringNets.openUnitSquare_subset squareCentre_mem) hw
      (Ioc_subset_Icc_self hr))
    (fun w hw => by
      rw [← interior_unitSquare] at hw ⊢
      exact isPiece_unitSquare.convex.interior.add_smul_sub_mem
        BordismPresentation.StringNets.squareCentre_mem_interior hw (Ioc_subset_Icc_self hr))
    (BordismPresentation.StringNets.isSignedAffineSelectionAt_coneMap
      BordismPresentation.StringNets.isPositiveConeMap_id hr.1 squareCentre squareCentre)

/-- **A vertex has a piecewise-linear star where it occurs in a piecewise-linear graph.** -/
theorem hasPLStar_of_occursOutside [T2Space S] (hK : IsClosed K) (h : D.OccursOutside D' K)
    (hstar : ∀ v, D'.vertex v ∉ K → HasPLStar σ U D' v) (hi : Injective D.vertex)
    (hc : ∀ e, ContinuousOn (D.edge e) (Icc 0 1)) {v : Fin D.numVertices} (hv : D.vertex v ∉ K) :
    HasPLStar σ U D v := by
  obtain ⟨v', hv', he, -, hg⟩ := h.2 v hv
  obtain ⟨g, hgd, hs⟩ := hstar v' (hv' ▸ hv)
  have hlen : (D'.halfEdges v').length = (D.halfEdges v).length := by
    simpa [GraphData.ends] using (congrArg List.length he).symm
  rw [hlen] at hs
  set q : List ℂ := (List.range (D.halfEdges v).length).map fun i =>
    ⟨(i + 1 : ℝ) / ((D.halfEdges v).length + 1), 0⟩ with hq
  have hc0 : squareCentre ∈ unitSquare :=
    BordismPresentation.StringNets.openUnitSquare_subset squareCentre_mem
  -- small discs avoid the set
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ w ∈ unitSquare,
      g (squareCentre + r • (w - squareCentre)) ∉ K := by
    obtain ⟨ε, hε, -, hεK⟩ := BordismPresentation.StringNets.exists_isEmbeddedDisc_homothety hgd
      (hK.isOpen_compl.mem_nhds (show g squareCentre ∈ Kᶜ from hs.2.2.2.1 ▸ hv' ▸ hv))
    filter_upwards [Ioc_mem_nhdsGT hε.1] with r hr w hw
    have := (hεK (squareCentre + (r / ε) • (w - squareCentre))
      (isPiece_unitSquare.convex.add_smul_sub_mem hc0 hw ⟨div_nonneg hr.1.le hε.1.le,
        (div_le_one hε.1).2 hr.2⟩)).2
    rwa [add_sub_cancel_left, smul_smul, mul_div_cancel₀ _ hε.1.ne'] at this
  -- short half-edges occur in the other graph
  have hleg : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range (D.halfEdges v).length, ∀ a z,
      (D.halfEdges v)[i]? = some a → q[i]? = some z → ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧
        StrictMonoOn ψ (Icc 0 1) ∧ ContinuousOn ψ (Icc 0 1) ∧ MapsTo ψ (Icc 0 1) (Icc 0 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, D.germ a (ψ t) =
          g (squareCentre + r • (((1 - t : ℝ) * squareCentre + (t : ℝ) * z) - squareCentre)) := by
    rw [eventually_all_finset]
    intro i hi'
    have hi := Finset.mem_range.1 hi'
    obtain ⟨a', ha', ε, hε, ψ, h0, hm, hψ, hI, hge⟩ := hg i _ (List.getElem?_eq_getElem hi)
    obtain ⟨z₀, hz₀⟩ : ∃ z₀, q[i]? = some z₀ :=
      ⟨_, List.getElem?_eq_getElem (by simpa [hq] using hi)⟩
    obtain ⟨χ, χ0, χm, χc, χI, hχ⟩ := hs.2.2.2.2.1 i a' z₀ ha' hz₀
    have hlim : Tendsto χ (𝓝[>] 0) (𝓝 0) := by
      have := (χc 0 (left_mem_Icc.2 zero_le_one)).tendsto
      rw [χ0] at this
      exact this.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT one_pos)
        Ioo_subset_Icc_self))
    have hψε : 0 < ψ ε := h0 ▸ hm (left_mem_Icc.2 hε.1.le) (right_mem_Icc.2 hε.1.le) hε.1
    filter_upwards [hlim.eventually_lt_const hψε, Ioc_mem_nhdsGT one_pos] with r hr hr1 a z ha hz
    obtain rfl := Option.some_inj.1 ((List.getElem?_eq_getElem hi).symm.trans ha)
    obtain rfl := Option.some_inj.1 (hz₀.symm.trans hz)
    have hrI : MapsTo (fun t => r * t) (Icc 0 1) (Icc 0 1) := fun t ht =>
      ⟨mul_nonneg hr1.1.le ht.1, mul_le_one₀ hr1.2 ht.1 ht.2⟩
    have hsub := intermediate_value_Icc hε.1.le hψ
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, χ (r * t) ∈ Icc (ψ 0) (ψ ε) := fun t ht =>
      ⟨h0.le.trans (χI (hrI ht)).1, (χm.monotoneOn (hrI ht) (Ioc_subset_Icc_self hr1)
        (mul_le_of_le_one_right hr1.1.le ht.2)).trans hr.le⟩
    have hin : ∀ t ∈ Icc (0 : ℝ) 1, invFunOn ψ (Icc 0 ε) (χ (r * t)) ∈ Icc 0 ε ∧
        ψ (invFunOn ψ (Icc 0 ε) (χ (r * t))) = χ (r * t) := fun t ht =>
      ⟨invFunOn_mem (hsub (hmem t ht)), invFunOn_eq (hsub (hmem t ht))⟩
    refine ⟨fun t => invFunOn ψ (Icc 0 ε) (χ (r * t)), ?_, fun t ht t' ht' htt => ?_, ?_,
      fun t ht => ⟨(hin t ht).1.1, (hin t ht).1.2.trans hε.2⟩, fun t ht => ?_⟩
    · refine hm.injOn (hin 0 (left_mem_Icc.2 zero_le_one)).1 (left_mem_Icc.2 hε.1.le) ?_
      rw [(hin 0 (left_mem_Icc.2 zero_le_one)).2, mul_zero, χ0, h0]
    · refine (hm.lt_iff_lt (hin t ht).1 (hin t' ht').1).1 ?_
      rw [(hin t ht).2, (hin t' ht').2]
      exact χm (hrI ht) (hrI ht') (mul_lt_mul_of_pos_left htt hr1.1)
    · exact ((BordismPresentation.StringNets.continuousOn_invFunOn_of_isCompact isCompact_Icc hψ
        hm.injOn).mono hsub).comp (χc.comp (by fun_prop) hrI) hmem
    · rw [← hge _ (hin t ht).1, (hin t ht).2, hχ _ (hrI ht)]
      congr 1
      simp only [Complex.real_smul]
      push_cast
      ring
  obtain ⟨r, hr, hrK, hrl⟩ := ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc 0 1 from
    Ioc_mem_nhdsGT one_pos).and (hsmall.and hleg)).exists
  have hs' := IsStar.shrink hgd.injOn hs
    (fun z hz => isPiece_unitSquare.frontier_subset (hs.2.1 z hz)) hr
  have hout : ∀ {x}, x ∈ (fun w => g (squareCentre + r • (w - squareCentre))) '' unitSquare →
      x ∉ K := by
    rintro _ ⟨w, hw, rfl⟩
    exact hrK w hw
  refine ⟨_, isEmbeddedDisc_homothety hgd hr, hs'.1, hs'.2.1, by simp, hv'.symm.trans hs'.2.2.2.1,
    fun i a z ha hz => hrl i (Finset.mem_range.2 (List.getElem?_eq_some_iff.1 ha).1) a z ha hz,
    fun w hw => ?_, fun e t ht hm => ?_⟩
  · obtain ⟨w', hw', -⟩ := h.2 w (hout hw)
    obtain rfl := hs'.2.2.2.2.2.1 w' (hw' ▸ hw)
    exact hi (hw'.symm.trans hv')
  · obtain ⟨a, b, hab, hn, hab'⟩ := exists_Icc_mem_nhdsWithin ht
      (hc e t ht (hK.isOpen_compl.mem_nhds (hout hm)))
    obtain ⟨e', ψ, -, -, -, hI, hte⟩ := h.1 e a (hab' (left_mem_Icc.2 hab.le)).1 b
      (hab' (right_mem_Icc.2 hab.le)).1 hab fun r hr => (hab' hr).2
    have htI : t ∈ Icc a b := mem_of_mem_nhdsWithin ht hn
    rw [← hte t htI] at hm ⊢
    exact hs'.2.2.2.2.2.2 e' _ (hI htI) hm

end Links5.StringNet
