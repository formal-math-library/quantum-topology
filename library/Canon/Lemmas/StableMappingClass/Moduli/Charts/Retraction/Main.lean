/-
The retraction of a family of covers onto the model covers.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.ContourMap.Identify
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Inner
import Canon.Lemmas.StableMappingClass.Moduli.Charts.IsoClasses
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Retraction.Identity
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Retraction.Near

/-!
# Retraction

A member of a family of covers near the origin is the cover by a model curve, read through an
isomorphism of curves near the identity, and the parameter of that model curve is the contour
parameter of the member.  Recognition of curves by their covers and limits of isomorphisms along
subsequences are hypotheses.

## Main results

* `CoverDiscs.IsCoverFamily.eventually_contourParam_eq`: isomorphisms tending to the identity
  which respect the functions change the parameters to the contour parameters.
* `CoverDiscs.exists_subseq_tendsTo_id`, `CoverDiscs.IsCoverFamily.eventually_exists_retraction`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C} {f : C.carrier → ℂ}
  {P : Finset C.carrier} {r : ℂ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {G : ∀ (q : Param F.crit C.nodes n × V) (hq : ‖q.1‖ < 1 / 8), F.Carrier q.1 hq → ℂ}
  {O : Set (Param F.crit C.nodes n × V)} {pole : P → V → C.carrier}
  {h : ∀ (v : Param F.crit C.nodes n) (hv : ‖v‖ < 1 / 8), C.carrier → F.Carrier v hv}

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
/-- An isomorphism of model curves takes the branches of kept nodes to branches of kept nodes. -/
theorem exists_keptNode_of_isNodalIso {hN : ∃ f P r, F.Normalises f P r}
    {v v' : Param F.crit C.nodes n} {hv : ‖v‖ < 1 / 8} {hv' : ‖v'‖ < 1 / 8}
    {e : RiemannSurface.Biholomorph (F.curve v hN hv).carrier (F.curve v' hN hv').carrier}
    (he : IsNodalIso _ _ e) (k : Fin C.nodes) (hk : (v.2.1 k).2 = 0) (b : Bool) :
    ∃ k' b', (v'.2.1 k').2 = 0 ∧
      e.toEquiv (F.specialPoint v hv (.inr (k, b))) = F.specialPoint v' hv' (.inr (k', b')) := by
  classical
  obtain ⟨σ, hσ⟩ := he.exists_equiv
  obtain ⟨a, ha⟩ := (F.keptEquiv v).surjective ⟨k, hk⟩
  have h1 : F.node v hv a =
      (F.specialPoint v hv (.inr (k, false)), F.specialPoint v hv (.inr (k, true))) := by
    simp [node, ha]
  rcases hσ a with h | h <;>
    change F.node v' hv' (σ a) = (e.toEquiv _, e.toEquiv _) at h <;>
    simp only [show (F.curve v hN hv).node a = _ from h1, node] at h <;>
    cases b
  exacts [⟨_, _, (F.keptEquiv v' (σ a)).2, (congrArg Prod.fst h).symm⟩,
    ⟨_, _, (F.keptEquiv v' (σ a)).2, (congrArg Prod.snd h).symm⟩,
    ⟨_, _, (F.keptEquiv v' (σ a)).2, (congrArg Prod.snd h).symm⟩,
    ⟨_, _, (F.keptEquiv v' (σ a)).2, (congrArg Prod.fst h).symm⟩]

/-- **The parameters are the contour parameters.**  Isomorphisms of model curves that carry the
functions of a family to the covers and tend to the identity have as parameters, eventually, the
contour parameters of the family. -/
theorem IsCoverFamily.eventually_contourParam_eq (hG : F.IsCoverFamily f P r pole G O)
    (hF : F.Normalises f P r)
    (hh : ∀ᶠ v in 𝓝 0, ∀ hv, ∀ x : F.core, (x : C.carrier) ∈ F.testSet (3 / 2) →
      h v hv x = F.ofCore v hv x)
    {α : Type*} {l : Filter α} {q : α → Param F.crit C.nodes n × V}
    {w : α → Param F.crit C.nodes n} {hq : ∀ a, ‖(q a).1‖ < 1 / 8} {hw : ∀ a, ‖w a‖ < 1 / 8}
    (hq0 : Tendsto q l (𝓝 0)) (hw0 : Tendsto w l (𝓝 0))
    (e : ∀ a, RiemannSurface.Biholomorph (F.curve (w a) ⟨f, P, r, hF⟩ (hw a)).carrier
      (F.curve (q a).1 ⟨f, P, r, hF⟩ (hq a)).carrier)
    (he : ∀ᶠ a in l, IsNodalIso _ _ (e a))
    (hcomm : ∀ᶠ a in l, ∀ p, G (q a) (hq a) ((e a).toEquiv p) = F.coverFun f r (w a) (hw a) p)
    (hiso : ∀ x ∉ C.branchSet ∪ range C.mark, ∀ U ∈ 𝓝 x, ∃ N ∈ 𝓝 x, ∀ᶠ a in l,
      MapsTo (fun y => (e a).toEquiv (h (w a) (hw a) y)) N (h (q a).1 (hq a) '' U)) :
    ∀ᶠ a in l, F.contourParam f r (F.coreValue G) (q a) = w a := by
  have := C.compactSpace
  let d : ∀ a, F.Carrier (w a) (hw a) → F.Carrier (q a).1 (hq a) := fun a => (e a).toEquiv
  have hnear : ∀ x : F.core, F.TendsToCore l hw hq d x :=
    hG.tendsToCore_of_tendsTo hF (d := d) hh hq0 hw0
      (Eventually.of_forall fun a => (biholHomeomorph (e a)).continuous) hcomm hiso
  -- the rims
  have hrim : ∀ᶠ a in l, ∀ s, ∃ x : F.core, (x : C.carrier) ∈ F.collar s ∧
      d a (F.rimPoint (w a) (hw a) s) = F.ofCore (q a).1 (hq a) x := by
    refine eventually_all.2 fun s => ?_
    have hmem : (F.coord (.inl s)).symm (5 / 4) ∈ F.collar s :=
      F.symm_mem_collar (by norm_num) (by norm_num)
    obtain ⟨N, hN, hev⟩ := hnear ⟨_, F.collar_subset_core s hmem⟩ (F.collar s)
      ((F.isOpen_collar s).mem_nhds hmem)
    exact hev.mono fun a ha => ha _ (mem_of_mem_nhds hN)
  -- the points off the discs of radius `11/8` are values at points of the outer core
  obtain ⟨R, hR⟩ : ∃ R, R = {x : C.carrier | ∀ s : Cut F.crit C.nodes,
      x ∉ (F.coord (.inl s)).symm '' ball 0 (11 / 8)} := ⟨_, rfl⟩
  have hRc : IsCompact R := by
    refine IsClosed.isCompact (hR ▸ ?_)
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => (F.isOpen_image_symm _ isOpen_ball (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by norm_num)))).isClosed_compl
  obtain ⟨U, hU⟩ : ∃ U, U = {x : C.carrier | ∀ s : Cut F.crit C.nodes,
      x ∉ (F.coord (.inl s)).symm '' closedBall 0 (5 / 4)} := ⟨_, rfl⟩
  have hUo : IsOpen U := by
    rw [hU]
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun s =>
      (F.isCompact_closedDisc _ (by norm_num)).isClosed.isOpen_compl
  have hRU : R ⊆ U := by
    rw [hR, hU]
    exact fun x hx s hs => hx s (image_mono (closedBall_subset_ball (by norm_num)) hs)
  have hUout : U ⊆ F.outerCore := by
    rw [hU]
    exact fun x hx s hs => hx s (image_mono ball_subset_closedBall hs)
  have hout : ∀ᶠ a in l, ∀ x : F.core, (x : C.carrier) ∈ R →
      ∃ y : F.core, (y : C.carrier) ∈ F.outerCore ∧
        d a (F.ofCore (w a) (hw a) y) = F.ofCore (q a).1 (hq a) x := by
    have hloc : ∀ x ∈ R, ∃ N ∈ 𝓝 x, ∀ᶠ a in l, ∀ y : F.core, (y : C.carrier) ∈ N →
        ∃ y' : F.core, (y' : C.carrier) ∈ U ∧
          d a (F.ofCore (w a) (hw a) y') = F.ofCore (q a).1 (hq a) y := fun x hx =>
      eventually_exists_preimage (Eventually.of_forall fun a =>
        ⟨(biholHomeomorph (e a)).isOpenMap, (biholHomeomorph (e a)).continuous⟩)
        (S := univ) (fun y _ => hnear y)
        ⟨x, F.outerCore_subset_core (hUout (hRU hx))⟩ univ_mem (hUo.mem_nhds (hRU hx))
    choose! N hN hev using hloc
    obtain ⟨T, hT, hcov⟩ := hRc.elim_nhds_subcover N hN
    filter_upwards [T.finite_toSet.eventually_all.2 fun x hx => hev x (hT x hx)] with a ha y hy
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hcov hy)
    obtain ⟨y', hy', hye⟩ := ha x hx y hxy
    exact ⟨y', hUout hy', hye⟩
  have h32 : ∀ᶠ v in 𝓝 (0 : Param F.crit C.nodes n), ‖v‖ < 1 / 32 :=
    (continuous_norm.tendsto' _ _ norm_zero).eventually (gt_mem_nhds (by norm_num))
  filter_upwards [he, hcomm, hrim, hout, hq0.eventually (hG.isOpen.mem_nhds hG.zero_mem),
    ((continuous_fst.tendsto' _ _ rfl).comp hq0).eventually h32, hw0.eventually h32]
    with a hea hca hra hoa hqO hq32 hw32
  let φ := biholHomeomorph (e a)
  exact contourParam_eq hF hG hqO hq32 hw32 φ (e a).mdifferentiable_toFun
    (e a).mdifferentiable_invFun ⟨fun x hx => hoa x (hR ▸ hx), hra⟩ hca
    (fun i => (hea.2 i).symm) (exists_keptNode_of_isNodalIso hea)

/-- **Limits near the identity are the identity.**  Isomorphisms of model curves that tend to the
identity near a point of every component tend to it along a subsequence. -/
theorem exists_subseq_tendsTo_id (hF : F.Normalises f P r)
    (hh : ∀ᶠ v in 𝓝 0, ∀ hv, ∀ x : F.core, (x : C.carrier) ∈ F.testSet (3 / 2) →
      h v hv x = F.ofCore v hv x)
    (hinj : ∀ K, IsCompact K → Disjoint K (C.branchSet ∪ range C.mark) →
      ∀ᶠ v in 𝓝 0, ∀ hv, InjOn (h v hv) K)
    (hlim : ∀ (p p' : ℕ → Param F.crit C.nodes n) (hp : ∀ k, ‖p k‖ < 1 / 8)
      (hp' : ∀ k, ‖p' k‖ < 1 / 8)
      (e : ∀ k, RiemannSurface.Biholomorph (F.curve (p k) ⟨f, P, r, hF⟩ (hp k)).carrier
        (F.curve (p' k) ⟨f, P, r, hF⟩ (hp' k)).carrier),
      Tendsto p atTop (𝓝 0) → Tendsto p' atTop (𝓝 0) → (∀ k, IsNodalIso _ _ (e k)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ γ ∈ automorphisms C, ∀ x ∉ C.branchSet ∪ range C.mark,
        ∀ U ∈ 𝓝 (γ x), ∃ N ∈ 𝓝 x, ∀ᶠ k in atTop, MapsTo
          (fun y => (e (φ k)).toEquiv (h (p (φ k)) (hp (φ k)) y)) N
          (h (p' (φ k)) (hp' (φ k)) '' U))
    {p p' : ℕ → Param F.crit C.nodes n} {hp : ∀ k, ‖p k‖ < 1 / 8} {hp' : ∀ k, ‖p' k‖ < 1 / 8}
    (e : ∀ k, RiemannSurface.Biholomorph (F.curve (p k) ⟨f, P, r, hF⟩ (hp k)).carrier
      (F.curve (p' k) ⟨f, P, r, hF⟩ (hp' k)).carrier)
    (hp0 : Tendsto p atTop (𝓝 0)) (hp'0 : Tendsto p' atTop (𝓝 0))
    (he : ∀ k, IsNodalIso _ _ (e k))
    (hseed : ∀ x : C.carrier, ∃ z, x ∈ connectedComponent z ∧ ∀ᶠ y in 𝓝 z, y ∈ F.testSet (3 / 2) ∧
      F.TendsToCore atTop hp hp' (fun k => (e k).toEquiv) y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ x ∉ C.branchSet ∪ range C.mark, ∀ U ∈ 𝓝 x, ∃ N ∈ 𝓝 x,
      ∀ᶠ k in atTop, MapsTo (fun y => (e (φ k)).toEquiv (h (p (φ k)) (hp (φ k)) y)) N
        (h (p' (φ k)) (hp' (φ k)) '' U) := by
  obtain ⟨φ, hφ, γ, hγ, hl⟩ := hlim p p' hp hp' e hp0 hp'0 he
  refine ⟨φ, hφ, ?_⟩
  suffices hid : ∀ x, γ x = x by
    intro x hx U hU
    exact hl x hx U (by rwa [hid x])
  obtain ⟨ε, -, rfl⟩ := mem_automorphisms.1 hγ
  intro x
  have hTc := F.testSet_subset_core (ρ := 3 / 2) (by norm_num)
  obtain ⟨z, hz, hev⟩ := hseed x
  refine apply_eq_of_eventuallyEq (g := id) ε.mdifferentiable_toFun mdifferentiable_id ?_ hz
  filter_upwards [hev] with y ⟨hyT, hy⟩
  by_contra hne
  have hys := F.notMem_branch_mark_of_mem_testSet hyT
  obtain ⟨K₁, K₂, hK₁, hK₂, hd, hKc, hKs⟩ := exists_disjoint_compact_nhds
    (notMem_special_of_mem_automorphisms hγ hys) hys hne
  obtain ⟨N₁, hN₁, hev₁⟩ := hl y hys K₁ hK₁
  obtain ⟨N₂, hN₂, hev₂⟩ := hy (K₂ ∩ F.testSet (3 / 2))
    (inter_mem hK₂ ((F.isOpen_testSet (ρ := 3 / 2) (by norm_num)).mem_nhds hyT))
  have hp0' := hp0.comp hφ.tendsto_atTop
  have hp'0' := hp'0.comp hφ.tendsto_atTop
  obtain ⟨k, ⟨hk₁, hk₂⟩, ⟨hh₁, hh₂⟩, hk₃⟩ := ((hev₁.and (hφ.tendsto_atTop.eventually hev₂)).and
    (((hp0'.eventually hh).and (hp'0'.eventually hh)).and
      (hp'0'.eventually (hinj _ hKc hKs)))).exists
  obtain ⟨u, hu, hue⟩ := hk₁ (mem_of_mem_nhds hN₁)
  obtain ⟨y', ⟨hy'K, hy'T⟩, hy'e⟩ :=
    hk₂ ⟨y, hTc hyT⟩ (mem_of_mem_nhds hN₂)
  exact disjoint_left.1 hd hu (hk₃ (hp' (φ k)) (Or.inl hu) (Or.inr hy'K) (hue.trans
    ((congrArg (e (φ k)).toEquiv (hh₁ (hp (φ k)) ⟨y, hTc hyT⟩ hyT)).trans
      (hy'e.trans (hh₂ (hp' (φ k)) y' hy'T).symm))) ▸ hy'K)

/-- Every component has test points that are not poles. -/
theorem exists_testPoint_mem_component (hF : F.Normalises f P r) (x : C.carrier) :
    ∃ z ∈ connectedComponent x, z ∈ F.testSet (3 / 2) ∧ z ∉ P := by
  by_cases hx : x ∈ F.testSet (3 / 2)
  · have := ChartedSpace.locallyConnectedSpace ℂ C.carrier
    set c := chartAt ℂ x
    have hW : ∀ᶠ u in 𝓝 (c x),
        (u ∈ c.target ∧ c.symm u ∈ connectedComponent x) ∧ c.symm u ∈ F.testSet (3 / 2) :=
      ((c.open_target.eventually_mem (mem_chart_target ℂ x)).and
        ((c.tendsto_symm (mem_chart_source ℂ x)).eventually_mem
          (isOpen_connectedComponent.mem_nhds mem_connectedComponent))).and
        ((c.tendsto_symm (mem_chart_source ℂ x)).eventually_mem
          ((F.isOpen_testSet (ρ := 3 / 2) (by norm_num)).mem_nhds hx))
    obtain ⟨z, ⟨u, ⟨⟨-, hu₁⟩, hu₂⟩, rfl⟩, hzP⟩ :=
      (((infinite_of_mem_nhds _ hW).image (c.symm.injOn.mono fun u hu => hu.1.1)).sdiff
        P.finite_toSet).nonempty
    exact ⟨_, hu₁, hu₂, hzP⟩
  · obtain ⟨s, z, hz, rfl⟩ : ∃ s, x ∈ (F.coord s).symm '' closedBall 0 (3 / 2) := by
      by_contra hn
      exact hx fun s hs => hn ⟨s, hs⟩
    refine ⟨(F.coord s).symm (7 / 4), ?_, F.symm_mem_testSet (by norm_num) (by norm_num),
      fun hP => hF.pole_notMem _ hP s ⟨_, by norm_num, rfl⟩⟩
    refine ((convex_closedBall (0 : ℂ) 2).isPreconnected.image _ ((F.coord s).continuousOn_symm.mono
      (F.closedBall_subset s))).subset_connectedComponent
        ⟨z, closedBall_subset_closedBall (by norm_num) hz, rfl⟩ ⟨7 / 4, by norm_num, rfl⟩

/-- **A closeness that starts a continuation.**  There is a neighbourhood of the diagonal such
that maps which respect the functions and are that close to the identity, off small discs at the
marks, tend to it near a point of every component. -/
theorem IsCoverFamily.exists_seed_nhds (hG : F.IsCoverFamily f P r pole G O)
    (hF : F.Normalises f P r)
    (hh : ∀ᶠ v in 𝓝 0, ∀ hv, ∀ x : F.core, (x : C.carrier) ∈ F.testSet (3 / 2) →
      h v hv x = F.ofCore v hv x) :
    ∃ W : Set (C.carrier × C.carrier), IsOpen W ∧ (∀ x, (x, x) ∈ W) ∧
      ∀ {q : ℕ → Param F.crit C.nodes n × V} {w : ℕ → Param F.crit C.nodes n}
        {hq : ∀ m, ‖(q m).1‖ < 1 / 8} {hw : ∀ m, ‖w m‖ < 1 / 8}
        (d : ∀ m, F.Carrier (w m) (hw m) → F.Carrier (q m).1 (hq m)), Tendsto q atTop (𝓝 0) →
        (∀ m, Continuous (d m)) →
        (∀ m p, G (q m) (hq m) (d m p) = F.coverFun f r (w m) (hw m) p) →
        (∀ m, ∀ x : F.core, (∀ i, (x : C.carrier) ∉ (F.coord (.inr i)).symm '' ball 0 1) →
          ∃ y, ((x : C.carrier), y) ∈ W ∧ h (q m).1 (hq m) y = d m (F.ofCore (w m) (hw m) x)) →
        ∀ x : C.carrier, ∃ z', x ∈ connectedComponent z' ∧ ∀ᶠ y in 𝓝 z', y ∈ F.testSet (3 / 2) ∧
          F.TendsToCore atTop hw hq d y := by
  classical
  have := C.compactSpace
  have := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  have hTo := F.isOpen_testSet (ρ := 3 / 2) (by norm_num)
  have hTc := F.testSet_subset_core (ρ := 3 / 2) (by norm_num)
  -- one point in each component, with a small connected compact neighbourhood
  have hz : ∀ x : C.carrier, ∃ (z : C.carrier) (K : Set C.carrier),
      z ∈ connectedComponent x ∧ IsCompact K ∧ IsPreconnected K ∧ K ∈ 𝓝 z ∧
        K ⊆ F.testSet (3 / 2) \ P := fun x => by
    obtain ⟨z, hzx, hzT, hzP⟩ := exists_testPoint_mem_component hF x
    set c := chartAt ℂ z
    obtain ⟨ρ, hρ, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
      (c.open_target.mem_nhds (c.map_source (mem_chart_source ℂ z)))
      ((c.tendsto_symm (mem_chart_source ℂ z)).eventually_mem
        ((hTo.sdiff P.finite_toSet.isClosed).mem_nhds ⟨hzT, hzP⟩)))
    have hcont := c.continuousOn_symm.mono fun u hu => (hsub hu).1
    refine ⟨z, c.symm '' closedBall (c z) ρ, hzx,
      (isCompact_closedBall _ _).image_of_continuousOn hcont,
      (convex_closedBall _ _).isPreconnected.image _ hcont, ?_,
      image_subset_iff.2 fun u hu => (hsub hu).2⟩
    exact mem_of_superset ((c.isOpen_image_symm_of_subset_target isOpen_ball
      (ball_subset_closedBall.trans fun u hu => (hsub hu).1)).mem_nhds
        ⟨c z, mem_ball_self hρ, c.left_inv (mem_chart_source ℂ z)⟩)
      (image_mono ball_subset_closedBall)
  choose z K hzx hKc hKconn hKz hKT using hz
  choose S hS hSsub hSK hsep using fun x =>
    hF.exists_compact_separating (hKc x) ((hKT x).trans sdiff_subset |>.trans hTc)
      (disjoint_left.2 fun _ hy => (hKT x hy).2)
  obtain ⟨X, hX⟩ := isCompact_univ.elim_finite_subcover (fun x : C.carrier => connectedComponent x)
    (fun _ => isOpen_connectedComponent) fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩
  -- close enough at those points
  obtain ⟨Z, hZ⟩ : ∃ Z : C.carrier → Set C.carrier,
      ∀ x, Z x = interior {y | (z x, y) ∈ S x} ∩ F.testSet (3 / 2) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Set (C.carrier × C.carrier),
      W = ⋂ x ∈ X, ({z x}ᶜ ×ˢ univ ∪ univ ×ˢ Z x) := ⟨_, rfl⟩
  have hWo : IsOpen W := hW ▸ isOpen_biInter_finset fun x _ =>
    (isOpen_compl_singleton.prod isOpen_univ).union
      (isOpen_univ.prod (hZ x ▸ isOpen_interior.inter hTo))
  have hWd : ∀ x, (x, x) ∈ W := fun y => hW ▸ mem_iInter₂.2 fun x _ => by
    by_cases hy : y = z x
    · refine Or.inr ⟨trivial, ?_⟩
      rw [hy, hZ]
      exact ⟨mem_interior_iff_mem_nhds.2
        ((Continuous.prodMk_right (z x)).continuousAt.preimage_mem_nhds
          (hSK x (z x) (mem_of_mem_nhds (hKz x)))), (hKT x (mem_of_mem_nhds (hKz x))).1⟩
    · exact Or.inl ⟨hy, trivial⟩
  refine ⟨W, hWo, hWd, ?_⟩
  intro q w hq hw d hq0 hec hc h4 x
  obtain ⟨x₀, hx₀, hxx₀⟩ := mem_iUnion₂.1 (hX (mem_univ x))
  refine ⟨z x₀, by rwa [connectedComponent_eq (hzx x₀)] at hxx₀, ?_⟩
  have hzK := mem_of_mem_nhds (hKz x₀)
  have hKcore := (hKT x₀).trans sdiff_subset |>.trans hTc
  have hoff : ∀ i, z x₀ ∉ (F.coord (.inr i)).symm '' ball 0 1 := fun i hi =>
    (hKT x₀ hzK).1 (.inr i) (image_mono (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by norm_num))) hi)
  have hstart : ∀ᶠ m in atTop, ∃ y : F.core, (z x₀, (y : C.carrier)) ∈ S x₀ ∧
      d m (F.ofCore _ (hw m) ⟨z x₀, hKcore hzK⟩) = F.ofCore _ (hq m) y := by
    filter_upwards [((continuous_fst.tendsto' _ _ rfl).comp hq0).eventually hh] with m hm
    obtain ⟨y, hy, hye⟩ := h4 m ⟨z x₀, hKcore hzK⟩ hoff
    have hy' := mem_iInter₂.1 (hW ▸ hy) x₀ hx₀
    rcases hy' with ⟨hne', -⟩ | ⟨-, hyZ⟩
    · exact absurd rfl hne'
    rw [hZ] at hyZ
    refine ⟨⟨y, hTc hyZ.2⟩, interior_subset (s := {y' | (z x₀, y') ∈ S x₀}) hyZ.1, ?_⟩
    exact hye.symm.trans (hm (hq m) ⟨y, hTc hyZ.2⟩ hyZ.2)
  filter_upwards [interior_mem_nhds.2 (hKz x₀)] with y hy
  refine ⟨(hKT x₀ (interior_subset hy)).1, tendsToCore_of_continue (fun W' hW' => ?_)
    (mem_interior_iff_mem_nhds.1 hy)⟩
  exact hG.eventually_continue (hKc x₀) (hKconn x₀) hKcore (hS x₀) (hSsub x₀) (hsep x₀) hq0
    (Eventually.of_forall hec)
    (Eventually.of_forall hc) hzK hstart hW' (hSK x₀)

/-- **The retraction.**  Near the origin every member of the family is, through an isomorphism of
curves near the identity at given test points, the cover by the model curve whose parameter is its
contour parameter. -/
theorem IsCoverFamily.eventually_exists_retraction (hG : F.IsCoverFamily f P r pole G O)
    (hF : F.Normalises f P r)
    (hh : ∀ᶠ v in 𝓝 0, ∀ hv, ∀ x : F.core, (x : C.carrier) ∈ F.testSet (3 / 2) →
      h v hv x = F.ofCore v hv x)
    (hinj : ∀ K, IsCompact K → Disjoint K (C.branchSet ∪ range C.mark) →
      ∀ᶠ v in 𝓝 0, ∀ hv, InjOn (h v hv) K)
    (hlim : ∀ (p p' : ℕ → Param F.crit C.nodes n) (hp : ∀ k, ‖p k‖ < 1 / 8)
      (hp' : ∀ k, ‖p' k‖ < 1 / 8)
      (e : ∀ k, RiemannSurface.Biholomorph (F.curve (p k) ⟨f, P, r, hF⟩ (hp k)).carrier
        (F.curve (p' k) ⟨f, P, r, hF⟩ (hp' k)).carrier),
      Tendsto p atTop (𝓝 0) → Tendsto p' atTop (𝓝 0) → (∀ k, IsNodalIso _ _ (e k)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ γ ∈ automorphisms C, ∀ x ∉ C.branchSet ∪ range C.mark,
        ∀ U ∈ 𝓝 (γ x), ∃ N ∈ 𝓝 x, ∀ᶠ k in atTop, MapsTo
          (fun y => (e (φ k)).toEquiv (h (p (φ k)) (hp (φ k)) y)) N
          (h (p' (φ k)) (hp' (φ k)) '' U))
    (hrec : ∀ W : Set (C.carrier × C.carrier), IsOpen W → (∀ x, (x, x) ∈ W) →
      ∀ U ∈ 𝓝 (0 : Param F.crit C.nodes n), ∀ η > (0 : ℝ),
      ∀ᶠ q : Param F.crit C.nodes n × V in 𝓝[≠] 0, ∀ hq : ‖q.1‖ < 1 / 8,
        ∃ w ∈ U, ∃ (hw : ‖w‖ < 1 / 8) (e : RiemannSurface.Biholomorph
          (F.curve w ⟨f, P, r, hF⟩ hw).carrier (F.curve q.1 ⟨f, P, r, hF⟩ hq).carrier),
          IsNodalIso _ _ e ∧ (∀ p, G q hq (e.toEquiv p) = F.coverFun f r w hw p) ∧
          ∀ x : F.core, (∀ i, (x : C.carrier) ∉ (F.coord (.inr i)).symm '' ball 0 η) →
            ∃ y, ((x : C.carrier), y) ∈ W ∧ h q.1 hq y = e.toEquiv (F.ofCore w hw x))
    (T : Finset (C.carrier × Set C.carrier))
    (hT : ∀ t ∈ T, t.1 ∉ C.branchSet ∪ range C.mark ∧ t.2 ∈ 𝓝 t.1) :
    ∀ᶠ q : Param F.crit C.nodes n × V in 𝓝 0, ∀ hq : ‖q.1‖ < 1 / 8,
      ∃ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8) (e : RiemannSurface.Biholomorph
        (F.curve w ⟨f, P, r, hF⟩ hw).carrier (F.curve q.1 ⟨f, P, r, hF⟩ hq).carrier),
        F.contourParam f r (F.coreValue G) q = w ∧ IsNodalIso _ _ e ∧
        (∀ p, G q hq (e.toEquiv p) = F.coverFun f r w hw p) ∧
        ∀ t ∈ T, e.toEquiv (h w hw t.1) ∈ h q.1 hq '' t.2 := by
  by_contra hne
  rw [not_eventually] at hne
  simp only [not_forall] at hne
  obtain ⟨W, hWo, hWd, hWseed⟩ := hG.exists_seed_nhds hF hh
  -- a sequence of bad members with their recognised curves
  have hseq : ∀ m : ℕ, ∃ (q : Param F.crit C.nodes n × V) (hq : ‖q.1‖ < 1 / 8)
      (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8) (e : RiemannSurface.Biholomorph
        (F.curve w ⟨f, P, r, hF⟩ hw).carrier (F.curve q.1 ⟨f, P, r, hF⟩ hq).carrier),
      (¬ ∃ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8) (e : RiemannSurface.Biholomorph
        (F.curve w ⟨f, P, r, hF⟩ hw).carrier (F.curve q.1 ⟨f, P, r, hF⟩ hq).carrier),
        F.contourParam f r (F.coreValue G) q = w ∧ IsNodalIso _ _ e ∧
        (∀ p, G q hq (e.toEquiv p) = F.coverFun f r w hw p) ∧
        ∀ t ∈ T, e.toEquiv (h w hw t.1) ∈ h q.1 hq '' t.2) ∧
      ‖q‖ < 1 / (m + 1 : ℝ) ∧ ‖w‖ < 1 / (m + 1 : ℝ) ∧ IsNodalIso _ _ e ∧
      (∀ p, G q hq (e.toEquiv p) = F.coverFun f r w hw p) ∧
      ∀ x : F.core, (∀ i, (x : C.carrier) ∉ (F.coord (.inr i)).symm '' ball 0 1) →
        ∃ y, ((x : C.carrier), y) ∈ W ∧ h q.1 hq y = e.toEquiv (F.ofCore w hw x) := by
    intro m
    have hm : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
    have hrec' := eventually_nhdsWithin_iff.1
      (hrec W hWo hWd (ball 0 (1 / (m + 1 : ℝ))) (ball_mem_nhds _ hm) 1 one_pos)
    obtain ⟨q, ⟨hq, hbad⟩, hqm, hqrec, hqO⟩ := (hne.and_eventually
      ((isOpen_ball.eventually_mem (mem_ball_self (x := (0 : Param F.crit C.nodes n × V)) hm)).and
        (hrec'.and (hG.isOpen.eventually_mem hG.zero_mem)))).exists
    rw [mem_ball_zero_iff] at hqm
    refine ⟨q, hq, ?_⟩
    by_cases hq' : q = 0
    · subst hq'
      have h32 : ‖(0 : Param F.crit C.nodes n)‖ < 1 / 32 := by rw [norm_zero]; norm_num
      have hcomm : ∀ p, G 0 hq p = F.coverFun f r 0 hq p := fun p =>
        congrFun (hG.apply_zero 0 hG.zero_mem hq) p
      refine absurd ⟨0, hq, biholRefl _, ?_, isNodalIso_refl _, hcomm, fun t ht =>
        ⟨t.1, mem_of_mem_nhds (hT t ht).2, rfl⟩⟩ hbad
      let φ := biholHomeomorph
        (biholRefl (F.curve (0 : Param F.crit C.nodes n) ⟨f, P, r, hF⟩ hq).carrier)
      exact contourParam_eq hF hG hqO h32 h32 φ mdifferentiable_id mdifferentiable_id
        ⟨fun x hx => ⟨x, fun s hs => hx s (image_mono (ball_subset_ball (by norm_num)) hs), rfl⟩,
          fun s => ⟨_, F.symm_mem_collar (by norm_num) (by norm_num), rfl⟩⟩ hcomm (fun i => rfl)
        (exists_keptNode_of_isNodalIso (hN := ⟨f, P, r, hF⟩) (isNodalIso_refl _))
    · obtain ⟨w, hwU, hw, e, he, hc, h4⟩ := hqrec hq' hq
      exact ⟨w, hw, e, hbad, hqm, mem_ball_zero_iff.1 hwU, he, hc, h4⟩
  choose q hq w hw e hbad hqm hwm he hc h4 using hseq
  have hq0 : Tendsto q atTop (𝓝 0) :=
    squeeze_zero_norm (fun m => (hqm m).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hw0 : Tendsto w atTop (𝓝 0) :=
    squeeze_zero_norm (fun m => (hwm m).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hq10 : Tendsto (fun m => (q m).1) atTop (𝓝 0) :=
    (continuous_fst.tendsto' _ _ rfl).comp hq0
  have hseed := hWseed (fun m => (e m).toEquiv) hq0
    (fun m => (biholHomeomorph (e m)).continuous) hc h4
  obtain ⟨φ, hφ, hl⟩ := exists_subseq_tendsTo_id hF hh hinj hlim e hw0 hq10 he hseed
  have hpar := hG.eventually_contourParam_eq hF hh (q := fun k => q (φ k))
    (w := fun k => w (φ k)) (hq0.comp hφ.tendsto_atTop) (hw0.comp hφ.tendsto_atTop)
    (fun k => e (φ k)) (Eventually.of_forall fun k => he _) (Eventually.of_forall fun k => hc _) hl
  have htests : ∀ᶠ k in atTop, ∀ t ∈ T,
      (e (φ k)).toEquiv (h (w (φ k)) (hw (φ k)) t.1) ∈ h (q (φ k)).1 (hq (φ k)) '' t.2 := by
    refine T.finite_toSet.eventually_all.2 fun t ht => ?_
    obtain ⟨N, hN, hev⟩ := hl t.1 (hT t ht).1 t.2 (hT t ht).2
    exact hev.mono fun k hk => hk (mem_of_mem_nhds hN)
  obtain ⟨k, hk₁, hk₂⟩ := (hpar.and htests).exists
  exact hbad (φ k) ⟨w (φ k), hw (φ k), e (φ k), hk₁, he _, hc _, hk₂⟩

end StableMappingClass.Moduli.CoverDiscs
