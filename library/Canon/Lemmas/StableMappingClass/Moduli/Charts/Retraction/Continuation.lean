/-
Maps of model curves that respect a family of covers are continued along connected sets.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.CoverFamily
import Canon.Lemmas.StableMappingClass.Moduli.Charts.LocalInjective
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.Patches

/-!
# Continuation of maps of model curves

A map of model curves that respects the functions of a family of covers and is close to the
identity at one point of a connected compact set of the core, off the poles, is close to it on the
whole set: as the parameters tend to `0` the functions tend to `f`, which is injective near every
point of the core, so the points where the map is close form an open and closed set.

## Main definitions

* `CoverDiscs.TendsToCore`: maps of model curves tend to the identity at a point of the core.

## Main results

* `CoverDiscs.IsCoverFamily.continuousAt_coreValue`.
* `CoverDiscs.Normalises.exists_compact_separating`, `CoverDiscs.IsCoverFamily.eventually_continue`,
  `CoverDiscs.tendsToCore_of_continue`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C) {f : C.carrier → ℂ}
  {P : Finset C.carrier} {r : ℂ} {V : Type} {α : Type*}

/-- Maps of model curves tend to the identity at a point of the core: points of the core near it
go to points of the core near it. -/
def TendsToCore (l : Filter α) {w w' : α → Param F.crit C.nodes n} (hw : ∀ a, ‖w a‖ < 1 / 8)
    (hw' : ∀ a, ‖w' a‖ < 1 / 8)
    (e : ∀ a, F.Carrier (w a) (hw a) → F.Carrier (w' a) (hw' a)) (x : C.carrier) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ N ∈ 𝓝 x, ∀ᶠ a in l, ∀ y : F.core, (y : C.carrier) ∈ N →
    ∃ y' : F.core, (y' : C.carrier) ∈ U ∧
      e a (F.ofCore _ (hw a) y) = F.ofCore _ (hw' a) y'

/-- On the core the core value is the value of the function. -/
theorem coreValue_apply
    (G : ∀ (q : Param F.crit C.nodes n × V) (hq : ‖q.1‖ < 1 / 8), F.Carrier q.1 hq → ℂ)
    {q : Param F.crit C.nodes n × V} (hq : ‖q.1‖ < 1 / 8) (x : F.core) :
    F.coreValue G q x = G q hq (F.ofCore q.1 hq x) :=
  dif_pos ⟨hq, x.2⟩

variable {F}

/-- Off the poles, `f` tells the points of the core apart near a compact set. -/
theorem Normalises.exists_compact_separating (hF : F.Normalises f P r) {K : Set C.carrier}
    (hK : IsCompact K) (hKc : K ⊆ F.core) (hKP : Disjoint K (P : Set C.carrier)) :
    ∃ S : Set (C.carrier × C.carrier), IsCompact S ∧
      S ⊆ ((F.core : Set C.carrier) \ P) ×ˢ ((F.core : Set C.carrier) \ P) ∧
      (∀ z ∈ K, S ∈ 𝓝 (z, z)) ∧ ∀ p ∈ S, f p.1 = f p.2 → p.1 = p.2 := by
  have := ChartedSpace.locallyCompactSpace ℂ C.carrier
  have hloc : ∀ z ∈ K, ∃ N ∈ 𝓝 z, IsCompact N ∧ N ⊆ (F.core : Set C.carrier) \ P ∧ InjOn f N := by
    intro z hz
    obtain ⟨U, hU, hinj⟩ := hF.exists_nhds_injOn ⟨z, hKc hz⟩
    obtain ⟨N, hN, hNsub, hNc⟩ := local_compact_nhds (inter_mem hU
      ((F.core.isOpen.sdiff P.finite_toSet.isClosed).mem_nhds
        ⟨hKc hz, disjoint_left.1 hKP hz⟩))
    exact ⟨N, hN, hNc, hNsub.trans inter_subset_right,
      hinj.mono (hNsub.trans inter_subset_left)⟩
  choose! N hN hNc hNsub hinj using hloc
  obtain ⟨T, hT, hcov⟩ := hK.elim_nhds_subcover (fun z => interior (N z))
    fun z hz => interior_mem_nhds.2 (hN z hz)
  refine ⟨⋃ z ∈ T, N z ×ˢ N z,
    T.finite_toSet.isCompact_biUnion fun z hz => (hNc z (hT z hz)).prod (hNc z (hT z hz)),
    iUnion₂_subset fun z hz => prod_mono (hNsub z (hT z hz)) (hNsub z (hT z hz)),
    fun z hz => ?_, fun p hp he => ?_⟩
  · obtain ⟨z', hz', hzz⟩ := mem_iUnion₂.1 (hcov hz)
    exact mem_of_superset (prod_mem_nhds (mem_interior_iff_mem_nhds.1 hzz)
      (mem_interior_iff_mem_nhds.1 hzz))
      (subset_biUnion_of_mem (u := fun z => N z ×ˢ N z) (show z' ∈ (T : Set C.carrier) from hz'))
  · obtain ⟨z, hz, h₁, h₂⟩ := mem_iUnion₂.1 hp
    exact hinj z (hT z hz) h₁ h₂ he

variable [NormedAddCommGroup V] [NormedSpace ℂ V]
  {G : ∀ (q : Param F.crit C.nodes n × V) (hq : ‖q.1‖ < 1 / 8), F.Carrier q.1 hq → ℂ}
  {O : Set (Param F.crit C.nodes n × V)} {pole : P → V → C.carrier}

/-- The core values are jointly continuous at the origin, off the poles. -/
theorem IsCoverFamily.continuousAt_coreValue (hG : F.IsCoverFamily f P r pole G O)
    {x : C.carrier} (hx : x ∈ F.core) (hxP : x ∉ P) :
    ContinuousAt (uncurry (F.coreValue G)) (0, x) := by
  have hd := (hG.differentiableAt 0 hG.zero_mem x hx fun p hp => hxP (by
    rw [← hp, Prod.snd_zero, hG.pole_zero]
    exact p.2)).continuousAt
  have hc : ContinuousAt (fun a : (Param F.crit C.nodes n × V) × C.carrier =>
      (a.1, chartAt ℂ x a.2)) (0, x) :=
    continuousAt_fst.prodMk (((chartAt ℂ x).continuousAt (mem_chart_source ℂ x)).comp'
      continuousAt_snd)
  refine (hd.comp_of_eq hc rfl).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually_mem ((chartAt ℂ x).open_source.mem_nhds
    (mem_chart_source ℂ x) : _)] with a ha
  simp [uncurry, (chartAt ℂ x).left_inv ha]

variable {l : Filter α} {q : α → Param F.crit C.nodes n × V} {w : α → Param F.crit C.nodes n}
  {hw : ∀ a, ‖w a‖ < 1 / 8} {hq : ∀ a, ‖(q a).1‖ < 1 / 8}
  {e : ∀ a, F.Carrier (w a) (hw a) → F.Carrier (q a).1 (hq a)}

/-- **Continuation.**  Maps that respect the functions and are close to the identity at one point
of a preconnected compact set of the core, off the poles, are close to it on the set, however close
one asks. -/
theorem IsCoverFamily.eventually_continue (hG : F.IsCoverFamily f P r pole G O)
    {K : Set C.carrier} (hK : IsCompact K) (hKc : IsPreconnected K)
    (hKcore : K ⊆ F.core) {S : Set (C.carrier × C.carrier)}
    (hS : IsCompact S)
    (hSsub : S ⊆ ((F.core : Set C.carrier) \ P) ×ˢ ((F.core : Set C.carrier) \ P))
    (hsep : ∀ p ∈ S, f p.1 = f p.2 → p.1 = p.2)
    (hq0 : Tendsto q l (𝓝 0)) (hec : ∀ᶠ a in l, Continuous (e a))
    (hcomm : ∀ᶠ a in l, ∀ y, G (q a) (hq a) (e a y) = F.coverFun f r (w a) (hw a) y)
    {z₀ : C.carrier} (hz₀ : z₀ ∈ K)
    (hseed : ∀ᶠ a in l, ∃ y : F.core, (z₀, (y : C.carrier)) ∈ S ∧
      e a (F.ofCore _ (hw a) ⟨z₀, hKcore hz₀⟩) = F.ofCore _ (hq a) y)
    {W : Set (C.carrier × C.carrier)} (hW : ∀ z ∈ K, W ∈ 𝓝 (z, z))
    (hSK : ∀ z ∈ K, S ∈ 𝓝 (z, z)) :
    ∀ᶠ a in l, ∀ x : F.core, (x : C.carrier) ∈ K → ∃ y : F.core,
      ((x : C.carrier), (y : C.carrier)) ∈ W ∧
        e a (F.ofCore _ (hw a) x) = F.ofCore _ (hq a) y := by
  obtain ⟨W', hW'⟩ : ∃ W', W' = interior (W ∩ S) := ⟨_, rfl⟩
  have hdiag : ∀ z ∈ K, (z, z) ∈ W' := fun z hz =>
    hW' ▸ mem_interior_iff_mem_nhds.2 (inter_mem (hW z hz) (hSK z hz))
  -- off the diagonal the functions do not match
  have hbad : ∀ᶠ b in 𝓝 (0 : Param F.crit C.nodes n × V),
      ∀ p ∈ (S ∩ K ×ˢ univ) \ W', F.coreValue G b p.2 ≠ f p.1 := by
    refine ((hS.inter_right (hK.isClosed.prod isClosed_univ)).diff
      (hW' ▸ isOpen_interior)).eventually_forall_of_forall_eventually fun p hp => ?_
    obtain ⟨⟨hpS, hpK, -⟩, hpW⟩ := hp
    have hne : F.coreValue G 0 p.2 ≠ f p.1 := fun h => hpW (by
      rw [hG.coreValue_zero (hSsub hpS).2.1] at h
      convert hdiag p.1 hpK using 1
      exact Prod.ext rfl (hsep p hpS h.symm).symm)
    have h1 : ContinuousAt (fun a : (Param F.crit C.nodes n × V) × C.carrier × C.carrier =>
        F.coreValue G a.1 a.2.2) (0, p) :=
      (hG.continuousAt_coreValue (hSsub hpS).2.1 (hSsub hpS).2.2).comp'
        (f := fun a : (Param F.crit C.nodes n × V) × C.carrier × C.carrier => (a.1, a.2.2))
        (x := (0, p)) (by fun_prop)
    have h2 : ContinuousAt (fun a : (Param F.crit C.nodes n × V) × C.carrier × C.carrier =>
        f a.2.1) (0, p) := by
      refine ContinuousAt.comp' (g := f) ?_ (by fun_prop)
      exact (hG.continuousAt_coreValue (hSsub hpS).1.1 (hSsub hpS).1.2).comp'
        (f := fun y : C.carrier => ((0 : Param F.crit C.nodes n × V), y)) (x := p.1) (by fun_prop)
        |>.congr_of_eventuallyEq (eventually_of_mem (F.core.isOpen.mem_nhds (hSsub hpS).1.1)
          fun y hy => (hG.coreValue_zero hy).symm)
    exact h1.tendsto.prodMk_nhds h2.tendsto |>.eventually
      (isClosed_diagonal.isOpen_compl.mem_nhds hne)
  filter_upwards [hq0.eventually hbad, hseed, hec, hcomm] with a ha hsa hca hga
  -- the core in the two curves
  let E : C.carrier → F.Carrier (q a).1 (hq a) := fun x => e a (F.corePatch _ (hw a) x)
  let E' : C.carrier → F.Carrier (q a).1 (hq a) := F.corePatch _ (hq a)
  have hE : ∀ x : F.core, E x = e a (F.ofCore _ (hw a) x) := fun x =>
    congrArg (e a) (F.corePatch_apply _ (hw a) x.2)
  have hE' : ∀ x : F.core, E' x = F.ofCore _ (hq a) x := fun x =>
    F.corePatch_apply _ (hq a) x.2
  have hval : ∀ p ∈ S ∩ K ×ˢ univ, E p.1 = E' p.2 → p ∈ W' := by
    intro p hp he
    by_contra hpW
    refine ha p ⟨hp, hpW⟩ ?_
    rw [F.coreValue_apply G (hq a) ⟨p.2, (hSsub hp.1).2.1⟩, ← hE' ⟨p.2, _⟩, ← he,
      hE ⟨p.1, (hSsub hp.1).1.1⟩, hga, coverFun_ofCore]
  have := F.t2Space_carrier _ (hq a)
  have hEc : ContinuousOn E F.core := hca.comp_continuousOn
    ((F.corePatch _ (hw a)).continuousOn.mono (F.source_corePatch _ (hw a)).ge)
  have hE'c : ContinuousOn E' F.core :=
    (F.corePatch _ (hq a)).continuousOn.mono (F.source_corePatch _ (hq a)).ge
  -- the closed set of points that go near themselves
  obtain ⟨A, hA⟩ : ∃ A, A = Prod.fst '' {p | p ∈ S ∩ K ×ˢ univ ∧ E p.1 = E' p.2} := ⟨_, rfl⟩
  have hAc : IsClosed A := by
    have hSK' : IsCompact (S ∩ K ×ˢ (univ : Set C.carrier)) :=
      hS.inter_right (hK.isClosed.prod isClosed_univ)
    refine hA ▸ ((hSK'.of_isClosed_subset ?_ fun p hp => hp.1).image continuous_fst).isClosed
    exact IsClosed.isClosed_eq hSK'.isClosed
      (hEc.comp continuousOn_fst fun p hp => (hSsub hp.1).1.1)
      (hE'c.comp continuousOn_snd fun p hp => (hSsub hp.1).2.1)
  -- it is open in `K`
  obtain ⟨A', hA'⟩ : ∃ A', A' = interior {x | ∃ y, (x, y) ∈ W' ∧ E x = E' y} := ⟨_, rfl⟩
  have hsub : K ∩ A ⊆ A' := by
    rintro x ⟨hxK, hxA⟩
    rw [hA] at hxA
    obtain ⟨p, ⟨hp, he⟩, rfl⟩ := hxA
    have hpW := hval p hp he
    obtain ⟨O₁, hO₁, O₂, hO₂, hprod⟩ := mem_nhds_prod_iff.1 ((hW' ▸ isOpen_interior :
      IsOpen W').mem_nhds hpW)
    have hop : E' '' O₂ ∈ 𝓝 (E p.1) := by
      rw [he]
      exact (F.corePatch _ (hq a)).image_mem_nhds
        ((F.source_corePatch _ (hq a)).ge (hSsub hp.1).2.1) hO₂
    rw [hA', mem_interior_iff_mem_nhds]
    filter_upwards [hO₁, (hEc.continuousAt (F.core.isOpen.mem_nhds (hKcore hxK))).preimage_mem_nhds
      hop] with x h₁ h₂
    obtain ⟨y, hy, hxy⟩ := h₂
    exact ⟨y, hprod ⟨h₁, hy⟩, hxy.symm⟩
  have hKA : K ⊆ A := by
    by_contra hne
    obtain ⟨x₁, hx₁, hx₁A⟩ := not_subset.1 hne
    obtain ⟨y₀, hy₀, he₀⟩ := hsa
    have hz₀A : z₀ ∈ A := hA ▸ ⟨(z₀, (y₀ : C.carrier)), ⟨⟨hy₀, hz₀, trivial⟩, by
      rw [hE ⟨z₀, hKcore hz₀⟩, he₀, hE']⟩, rfl⟩
    obtain ⟨x, hxK, hxA', hxA⟩ := hKc A' Aᶜ (hA' ▸ isOpen_interior) hAc.isOpen_compl
      (fun x hx => (em (x ∈ A)).imp (fun h => hsub ⟨hx, h⟩) id) ⟨z₀, hz₀, hsub ⟨hz₀, hz₀A⟩⟩
      ⟨x₁, hx₁, hx₁A⟩
    rw [hA'] at hxA'
    obtain ⟨y, hy, he⟩ := interior_subset hxA'
    exact hxA (hA ▸ ⟨(x, y), ⟨⟨(interior_subset (hW' ▸ hy)).2, hxK, trivial⟩, he⟩, rfl⟩)
  intro x hx
  have hxA := hKA hx
  rw [hA] at hxA
  obtain ⟨⟨x', y⟩, ⟨hp, he⟩, rfl : x' = (x : C.carrier)⟩ := hxA
  refine ⟨⟨y, (hSsub hp.1).2.1⟩, (interior_subset (hW' ▸ hval _ hp he)).1, ?_⟩
  rw [← hE, ← hE']
  exact he

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
/-- Maps close to the identity on a compact set tend to it at the inner points. -/
theorem tendsToCore_of_continue {K : Set C.carrier}
    (h : ∀ W : Set (C.carrier × C.carrier), (∀ z ∈ K, W ∈ 𝓝 (z, z)) →
      ∀ᶠ a in l, ∀ x : F.core, (x : C.carrier) ∈ K → ∃ y : F.core,
        ((x : C.carrier), (y : C.carrier)) ∈ W ∧
          e a (F.ofCore _ (hw a) x) = F.ofCore _ (hq a) y)
    {x : C.carrier} (hx : K ∈ 𝓝 x) : F.TendsToCore l hw hq e x := by
  intro U hU
  have := ChartedSpace.locallyCompactSpace ℂ C.carrier
  obtain ⟨N, hN, hNsub, hNc⟩ := local_compact_nhds (inter_mem (interior_mem_nhds.2 hU) hx)
  refine ⟨N, hN, (h ((Nᶜ ×ˢ univ) ∪ univ ×ˢ interior U) fun z _ => ?_).mono
    fun a ha y hy => ?_⟩
  · refine ((hNc.isClosed.isOpen_compl.prod isOpen_univ).union
      (isOpen_univ.prod isOpen_interior)).mem_nhds ?_
    by_cases hz : z ∈ N
    exacts [Or.inr ⟨trivial, (hNsub hz).1⟩, Or.inl ⟨hz, trivial⟩]
  · obtain ⟨y', hy', he⟩ := ha y (hNsub hy).2
    refine ⟨y', hy'.elim (fun h => absurd hy h.1) fun h => interior_subset h.2, he⟩

end StableMappingClass.Moduli.CoverDiscs
