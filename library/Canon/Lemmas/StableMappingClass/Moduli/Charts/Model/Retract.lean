/-
The retraction of the model family and its rigidity, in linear coordinates.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.IsoLimit
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.LimitMap
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.ParameterMap
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Normalised.Family
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Retraction.Rigidity
import Canon.Lemmas.StableMappingClass.Moduli.Charts.SliceData

/-!
# The retraction of the model family

In linear coordinates the model curve at a changed parameter is, by an isomorphism near the
identity, the model curve at the parameter, and isomorphisms tending to the identity change the
parameters by that change: the cover of the target, pulled back to the source, is the member of
the normalised family with poles at the preimages of the poles and the values it takes at the
test points.

## Main results

* `IsNodalIso.comp_mem_polarFunctions`: functions with simple poles pull back along isomorphisms.
* `CoverDiscs.IsFamilyDomain.exists_member`: the cover of a nearby model curve, read through an
  isomorphism near the identity, is a member of the normalised family.
* `CoverDiscs.IsCoverFamily.exists_retract`, `CoverDiscs.IsCoverFamily.exists_rigid`: the fields
  `retract` and `rigid` of `IsSliceData`.
-/

open Set Metric Filter Topology Function Asymptotics
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ}

/-- **Functions with simple poles pull back along isomorphisms of curves.** -/
theorem IsNodalIso.comp_mem_polarFunctions {C D : StableNodalCurve g n}
    {e : RiemannSurface.Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e) {ι : Type*}
    {q : ι → C.carrier} {G : D.carrier → ℂ}
    (hG : G ∈ polarFunctions D.node fun j => e.toEquiv (q j)) :
    G ∘ e.toEquiv ∈ polarFunctions C.node q := by
  refine ⟨hG.1.comp e.mdifferentiable_toFun.mdifferentiableOn fun x hx => ?_, hG.2.1,
    fun j => ?_, fun k => ?_⟩
  · rintro ⟨j, hj⟩
    exact hx ⟨j, e.toEquiv.injective hj⟩
  · obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = (biholHomeomorph e).toOpenPartialHomeomorph.trans
        (chartAt ℂ (e.toEquiv (q j))) := ⟨_, rfl⟩
    have hψm : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier := by
      have hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ψ ψ.source := by
        rw [hψ]
        exact ((contMDiffOn_of_mem_maximalAtlas (n := ω)
          (IsManifold.chart_mem_maximalAtlas _)).mdifferentiableOn (by simp)).comp
          e.mdifferentiable_toFun.mdifferentiableOn fun y hy => hy.2
      exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
        (contMDiffOn_omega_of_mdifferentiableOn ψ.open_source hd)
        (contMDiffOn_omega_of_mdifferentiableOn ψ.open_target
          (mdifferentiableOn_symm_of_holomorphic hd))
    have hne : Tendsto e.toEquiv (𝓝[≠] q j) (𝓝[≠] (e.toEquiv (q j))) :=
      tendsto_nhdsWithin_iff.2 ⟨(e.mdifferentiable_toFun.continuous.tendsto _).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun y hy => e.toEquiv.injective.ne hy⟩
    have h1 := (polarFunctions.isBigO_coordinate (IsManifold.chart_mem_maximalAtlas (q j)) hψm
      (mem_chart_source ℂ (q j))
      (by rw [hψ]; exact ⟨mem_univ _, mem_chart_source ℂ _⟩)).mul
      (isBigO_refl (fun x => G (e.toEquiv x)) _)
    refine h1.trans (((hG.2.2.1 j).comp_tendsto hne).congr_left fun x => ?_)
    rw [hψ]
    rfl
  · obtain ⟨σ, hσ⟩ := he.exists_equiv
    have h := hG.2.2.2 (σ k)
    rcases hσ k with h' | h' <;> rw [h'] at h
    exacts [h, h.symm]

namespace CoverDiscs

variable {C : StableNodalCurve g n} {F : CoverDiscs C} {f : C.carrier → ℂ}
  {P : Finset C.carrier} {r : ℂ}

/-- Near the origin the parameter of a point of `ℂ^m` is small. -/
theorem tendsto_familyParam : Tendsto F.familyParam (𝓝 0) (𝓝 0) :=
  (F.paramEquiv.continuous.tendsto' 0 0 (map_zero _)).congr'
    (F.eventually_familyParam.mono fun _ ha => ha.symm)

section Curves

variable (hN : ∃ f P r, F.Normalises f P r)
  {H : ∀ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8), C.carrier → F.Carrier w hw}
  (hH : ∀ r, 0 < r → r ≤ 1 / 2 → ∀ ε > (0 : ℝ), ∀ᶠ w in 𝓝 0, ∀ (hw : ‖w‖ < 1 / 8)
    (D : StableNodalCurve g n) (e : F.Carrier w hw ≃ₜ D.carrier)
    (ι : Fin D.nodes ≃ F.keptNode w), F.IsModelCurve w hw D e ι →
      IsNearlyWithinBy F.isModelCurve_base.modelCoord r ε D fun x => e (H w hw x))

include hH

/-- The model curves at small parameters are nearly within `C`, eventually. -/
theorem eventually_isNearlyWithinBy_curve {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : {w : Param F.crit C.nodes n // ‖w‖ < 1 / 8} in 𝓝 ⟨0, F.norm_zero_lt⟩,
      IsNearlyWithinBy F.isModelCurve_base.modelCoord ρ ε (F.curve a.1 hN a.2) (H a.1 a.2) := by
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (hH (min ρ (1 / 2)) (lt_min hρ.1 one_half_pos) (min_le_right _ _) ε hε)] with a ha
  have h : IsNearlyWithinBy F.isModelCurve_base.modelCoord (min ρ (1 / 2)) ε
      (F.curve a.1 hN a.2) (H a.1 a.2) :=
    ha a.2 (F.curve a.1 hN a.2) (Homeomorph.refl _) (F.keptEquiv a.1) (isModelCurve_curve hN _)
  exact h.of_le F.isModelCurve_base.isCoordinateSystem_modelCoord (lt_min hρ.1 one_half_pos)
    (min_le_left _ _) hρ.2

include hN in
/-- The maps into the model curves are eventually injective on compact sets of smooth points. -/
theorem eventually_injOn_curve (K : Set C.carrier) (hK : IsCompact K)
    (hKs : Disjoint K (C.branchSet ∪ range C.mark)) :
    ∀ᶠ v in 𝓝 0, ∀ hv : ‖v‖ < 1 / 8, InjOn (H v hv) K := by
  have h := eventually_injOn F.isModelCurve_base.isCoordinateSystem_modelCoord
    (D := fun a : {w : Param F.crit C.nodes n // ‖w‖ < 1 / 8} => F.curve a.1 hN a.2)
    (h := fun a => H a.1 a.2)
    (fun _ hρ _ hε => eventually_isNearlyWithinBy_curve hN hH hρ hε) hK hKs
  replace h := eventually_comap.1 (h.filter_mono (nhds_subtype _ _).ge)
  exact h.mono fun v hv hv' => hv ⟨v, hv'⟩ rfl

/-- Isomorphisms between model curves at parameters tending to zero tend to automorphisms along
subsequences. -/
theorem exists_subseq_tendsTo_curve (p p' : ℕ → Param F.crit C.nodes n)
    (hp : ∀ k, ‖p k‖ < 1 / 8) (hp' : ∀ k, ‖p' k‖ < 1 / 8)
    (e : ∀ k, RiemannSurface.Biholomorph (F.curve (p k) hN (hp k)).carrier
      (F.curve (p' k) hN (hp' k)).carrier)
    (hp0 : Tendsto p atTop (𝓝 0)) (hp'0 : Tendsto p' atTop (𝓝 0))
    (he : ∀ k, IsNodalIso _ _ (e k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ γ ∈ automorphisms C, ∀ x ∉ C.branchSet ∪ range C.mark,
      ∀ U ∈ 𝓝 (γ x), ∃ N ∈ 𝓝 x, ∀ᶠ k in atTop, MapsTo
        (fun y => (e (φ k)).toEquiv (H (p (φ k)) (hp (φ k)) y)) N
        (H (p' (φ k)) (hp' (φ k)) '' U) :=
  exists_subseq_tendsToIso F.isModelCurve_base.isCoordinateSystem_modelCoord
    (D := fun a : {w : Param F.crit C.nodes n // ‖w‖ < 1 / 8} => F.curve a.1 hN a.2)
    (h := fun a => H a.1 a.2)
    (fun _ hρ _ hε => eventually_isNearlyWithinBy_curve hN hH hρ hε)
    (fun k => ⟨p k, hp k⟩) (fun k => ⟨p' k, hp' k⟩) e (tendsto_subtype_rng.2 hp0)
    (tendsto_subtype_rng.2 hp'0) he

end Curves

variable {H : ∀ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8), C.carrier → F.Carrier w hw}

/-- **Members of the normalised family.**  If isomorphisms of model curves at parameters tending to
zero tend to the identity, the covers of the targets, read on the sources, are eventually members
of the normalised family with displacements tending to zero. -/
theorem IsFamilyDomain.exists_member {M : ℕ} {y : Fin M → C.carrier} {O : Set (FamilyParam F P M)}
    (hdom : IsFamilyDomain F f P r y O) (hF : F.Normalises f P r) (hf0 : ∀ p ∈ P, f p = 0)
    (heq : ∀ w hw, ∀ x ∈ F.testSet (3 / 2), H w hw x = F.corePoint w hw x)
    {u u' : ℕ → Param F.crit C.nodes n} {hu : ∀ k, ‖u k‖ < 1 / 8} {hu' : ∀ k, ‖u' k‖ < 1 / 8}
    (e : ∀ k, RiemannSurface.Biholomorph (F.curve (u k) ⟨f, P, r, hF⟩ (hu k)).carrier
      (F.curve (u' k) ⟨f, P, r, hF⟩ (hu' k)).carrier)
    (hu0 : Tendsto u atTop (𝓝 0)) (hu'0 : Tendsto u' atTop (𝓝 0))
    (he : ∀ k, IsNodalIso _ _ (e k))
    (hiso : ∀ x ∉ C.branchSet ∪ range C.mark, ∀ U ∈ 𝓝 x, ∃ N ∈ 𝓝 x, ∀ᶠ k in atTop,
      MapsTo (fun z => (e k).toEquiv (H (u k) (hu k) z)) N (H (u' k) (hu' k) '' U)) :
    ∃ v : ℕ → (P → ℂ) × (Fin M → ℂ), Tendsto v atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ x,
      F.normalisedFamily f P y (u k, v k) (hu k) x =
        F.coverFun f r (u' k) (hu' k) ((e k).toEquiv x) := by
  classical
  let d : ∀ k, F.Carrier (u k) (hu k) → F.Carrier (u' k) (hu' k) := fun k => (e k).toEquiv
  have hh : ∀ᶠ v in 𝓝 0, ∀ hv, ∀ x : F.core, (x : C.carrier) ∈ F.testSet (3 / 2) →
      H v hv x = F.ofCore v hv x := Eventually.of_forall fun v hv x hx =>
    (heq v hv x hx).trans (F.corePoint_eq hv x.2)
  have hnear : ∀ {x}, x ∈ F.testSet (3 / 2) → F.TendsToCore atTop hu hu' d x := fun hx =>
    tendsToCore_of_mem_testSet (e := d) hh hu0 hu'0 hiso hx
  have hTo : IsOpen (F.testSet (3 / 2)) := F.isOpen_testSet (by norm_num)
  have hTc : F.testSet (3 / 2) ⊆ F.core := F.testSet_subset_core (by norm_num)
  have hpT : ∀ p : P, (p : C.carrier) ∈ F.testSet (3 / 2) := fun p =>
    F.testSet_anti (by norm_num : (3 / 2 : ℝ) ≤ 2) fun s => hF.pole_notMem p p.2 s
  -- the preimages of the poles tend to the poles
  let π : ℕ → P → C.carrier := fun k p =>
    if h : ∃ z : F.core, d k (F.ofCore (u k) (hu k) z) =
        F.ofCore (u' k) (hu' k) ⟨p, hF.mem_core p.2⟩
      then (h.choose : C.carrier) else (p : C.carrier)
  have hπ : ∀ (p : P), ∀ U ∈ 𝓝 (p : C.carrier), ∀ᶠ k in atTop, ∃ z : F.core,
      (z : C.carrier) ∈ U ∧ (z : C.carrier) = π k p ∧
        d k (F.ofCore (u k) (hu k) z) = F.ofCore (u' k) (hu' k) ⟨p, hF.mem_core p.2⟩ := by
    intro p U hU
    obtain ⟨N, hN, hev⟩ := eventually_exists_preimage (e := d)
      (Eventually.of_forall fun k =>
        ⟨(biholHomeomorph (e k)).isOpenMap, (biholHomeomorph (e k)).continuous⟩)
      (S := F.testSet (3 / 2)) (fun x hx => hnear hx) ⟨p, hF.mem_core p.2⟩
      (hTo.mem_nhds (hpT p)) hU
    filter_upwards [hev] with k hk
    obtain ⟨z, hzU, hz⟩ := hk ⟨p, hF.mem_core p.2⟩ (mem_of_mem_nhds hN)
    have hex : ∃ z : F.core, d k (F.ofCore (u k) (hu k) z) =
        F.ofCore (u' k) (hu' k) ⟨p, hF.mem_core p.2⟩ := ⟨z, hz⟩
    refine ⟨z, hzU, ?_, hz⟩
    simp only [π, dif_pos hex]
    exact congrArg Subtype.val ((F.model _ (hu k)).inl_injective
      ((e k).toEquiv.injective (hz.trans hex.choose_spec.symm)))
  have hπt : ∀ p : P, Tendsto (fun k => π k p) atTop (𝓝 (p : C.carrier)) := fun p U hU =>
    (hπ p U hU).mono fun k ⟨z, hzU, hzπ, _⟩ => show π k p ∈ U from hzπ ▸ hzU
  obtain ⟨v, hv⟩ : ∃ v : ℕ → (P → ℂ) × (Fin M → ℂ), v = fun k =>
      (fun p : P => chartAt ℂ (p : C.carrier) (π k p) - chartAt ℂ (p : C.carrier) p,
        fun i => F.coverFun f r (u' k) (hu' k) (d k (F.corePoint (u k) (hu k) (y i))) - f (y i)) :=
    ⟨_, rfl⟩
  have hv0 : Tendsto v atTop (𝓝 0) := by
    rw [hv]
    refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun p => ?_) (tendsto_pi_nhds.2 fun i => ?_)
    · simpa using (((chartAt ℂ (p : C.carrier)).continuousAt (mem_chart_source ℂ _)).tendsto.comp
        (hπt p)).sub_const (chartAt ℂ (p : C.carrier) p)
    suffices h : Tendsto (fun k => F.coverFun f r (u' k) (hu' k)
        (d k (F.corePoint (u k) (hu k) (y i)))) atTop (𝓝 (f (y i))) by
      simpa using h.sub_const (f (y i))
    intro S hS
    have hyP : y i ∉ P := fun hP => hdom.pole_ne 0 hdom.zero_mem ⟨_, hP⟩ i (by
      rw [Prod.snd_zero, movedPole_zero])
    obtain ⟨N, hN, hev⟩ := hnear (hdom.testPoint_mem i) (f ⁻¹' S)
      ((hF.mdifferentiableAt _ hyP).continuousAt hS)
    show ∀ᶠ k in atTop, F.coverFun f r (u' k) (hu' k) (d k (F.corePoint (u k) (hu k) (y i))) ∈ S
    filter_upwards [hev] with k hk
    obtain ⟨z, hz, hzd⟩ := hk ⟨y i, hTc (hdom.testPoint_mem i)⟩ (mem_of_mem_nhds hN)
    rw [F.corePoint_eq (hu k) (hTc (hdom.testPoint_mem i)), hzd, coverFun_ofCore]
    exact hz
  refine ⟨v, hv0, ?_⟩
  filter_upwards [(hu0.prodMk_nhds hv0).eventually (hdom.isOpen.mem_nhds hdom.zero_mem),
    eventually_all.2 fun p : P => hπ p _ ((chartAt ℂ (p : C.carrier)).open_source.mem_nhds
      (mem_chart_source ℂ _))] with k hkO hkπ
  have hpole : ∀ p, d k (F.polePoint P (u k, v k) (hu k) p) = F.corePoint (u' k) (hu' k) p := by
    intro p
    obtain ⟨z, hzc, hzπ, hz⟩ := hkπ p
    have hm : movedPole P p (v k) = z := by
      simp [movedPole, hv, ← hzπ, (chartAt ℂ (p : C.carrier)).left_inv hzc]
    rw [polePoint, hm, F.corePoint_eq (hu k) z.2, F.corePoint_eq (hu' k) (hF.mem_core p.2)]
    exact hz
  have hmem : F.IsNormalisedMember f P y (u k, v k) (hu k)
      (F.coverFun f r (u' k) (hu' k) ∘ d k) := by
    refine ⟨(he k).comp_mem_polarFunctions (q := F.polePoint P (u k, v k) (hu k)) ?_, fun i => ?_⟩
    · have hfun : (fun p => d k (F.polePoint P (u k, v k) (hu k) p)) =
          fun p : P => F.corePoint (u' k) (hu' k) p := funext hpole
      show F.coverFun f r (u' k) (hu' k) ∈ polarFunctions (F.node (u' k) (hu' k))
        fun p => d k (F.polePoint P (u k, v k) (hu k) p)
      rw [hfun]
      exact hF.coverFun_mem_polarFunctions hf0 (hu' k)
    · simp [hv]
  exact fun x => (congrFun (hdom.eq_of_member _ hkO (hu k) _ hmem) x).symm

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {pole : P → V → C.carrier}
  {G : ∀ (q : Param F.crit C.nodes n × V) (hq : ‖q.1‖ < 1 / 8), F.Carrier q.1 hq → ℂ}
  {O : Set (Param F.crit C.nodes n × V)} {m : ℕ}

/-- **Retraction along the changed parameters.**  The model curve at a changed parameter is
isomorphic to that at the parameter, near the identity. -/
theorem IsCoverFamily.exists_retract (hG : F.IsCoverFamily f P r pole G O)
    (hF : F.Normalises f P r) (eV : (Fin m → ℂ) ≃L[ℂ] V)
    (hH : ∀ r, 0 < r → r ≤ 1 / 2 → ∀ ε > (0 : ℝ), ∀ᶠ w in 𝓝 0, ∀ (hw : ‖w‖ < 1 / 8)
      (D : StableNodalCurve g n) (e : F.Carrier w hw ≃ₜ D.carrier)
      (ι : Fin D.nodes ≃ F.keptNode w), F.IsModelCurve w hw D e ι →
        IsNearlyWithinBy F.isModelCurve_base.modelCoord r ε D fun x => e (H w hw x))
    (heq : ∀ w hw, ∀ x ∈ F.testSet (3 / 2), H w hw x = F.corePoint w hw x)
    (hrec : ∀ W : Set (C.carrier × C.carrier), IsOpen W → (∀ x, (x, x) ∈ W) →
      ∀ U ∈ 𝓝 (0 : Param F.crit C.nodes n), ∀ η > (0 : ℝ),
      ∀ᶠ q : Param F.crit C.nodes n × V in 𝓝[≠] 0, ∀ hq : ‖q.1‖ < 1 / 8,
        ∃ w ∈ U, ∃ (hw : ‖w‖ < 1 / 8) (e : RiemannSurface.Biholomorph
          (F.curve w ⟨f, P, r, hF⟩ hw).carrier (F.curve q.1 ⟨f, P, r, hF⟩ hq).carrier),
          IsNodalIso _ _ e ∧ (∀ p, G q hq (e.toEquiv p) = F.coverFun f r w hw p) ∧
          ∀ x : F.core, (∀ i, (x : C.carrier) ∉ (F.coord (.inr i)).symm '' ball 0 η) →
            ∃ y, ((x : C.carrier), y) ∈ W ∧ H q.1 hq y = e.toEquiv (F.ofCore w hw x)) :
    ∀ T : Finset (C.carrier × Set C.carrier), (∀ t ∈ T, t.1 ∈ F.testSet (3 / 2) ∧ t.2 ∈ 𝓝 t.1) →
      ∀ᶠ q in 𝓝 (0 : (Fin F.paramDim → ℂ) × (Fin m → ℂ)),
        ∃ e, IsNodalIso (F.curveFamily ⟨f, P, r, hF⟩
            (F.coordinateMap eV (F.contourParam f r (F.coreValue G)) q))
            (F.curveFamily ⟨f, P, r, hF⟩ q.1) e ∧
          ∀ t ∈ T, Carries (D := F.curveFamily ⟨f, P, r, hF⟩)
            (fun a => H (F.familyParam a) (F.norm_familyParam_lt a)) e t.1 t.2 := by
  intro T hT
  have hfst : Tendsto Prod.fst (𝓝 (0 : (Fin F.paramDim → ℂ) × (Fin m → ℂ))) (𝓝 0) :=
    continuous_fst.tendsto' _ _ rfl
  have hq : Tendsto (fun q : (Fin F.paramDim → ℂ) × (Fin m → ℂ) => (F.familyParam q.1, eV q.2))
      (𝓝 0) (𝓝 0) := (tendsto_familyParam.comp hfst).prodMk_nhds
    ((eV.continuous.comp continuous_snd).tendsto' 0 0 (map_zero eV))
  filter_upwards [hq.eventually (hG.eventually_exists_retraction hF
      (Eventually.of_forall fun v hv x hx => (heq v hv x hx).trans (F.corePoint_eq hv x.2))
      (eventually_injOn_curve ⟨f, P, r, hF⟩ hH) (exists_subseq_tendsTo_curve ⟨f, P, r, hF⟩ hH)
      hrec T fun t ht => ⟨F.notMem_branch_mark_of_mem_testSet (hT t ht).1, (hT t ht).2⟩),
    hfst.eventually F.eventually_familyParam] with q hret hq1
  obtain ⟨w, hw, e, hc, he, -, ht⟩ := hret (F.norm_familyParam_lt q.1)
  have hΛ : F.familyParam (F.coordinateMap eV (F.contourParam f r (F.coreValue G)) q) = w := by
    have hp : F.paramEquiv (F.coordinateMap eV (F.contourParam f r (F.coreValue G)) q) = w := by
      rw [coordinateMap, ContinuousLinearEquiv.apply_symm_apply, ← hq1, hc]
    rw [F.familyParam_eq (hp.symm ▸ hw), hp]
  have key : ∀ u hu, w = u → ∃ e : RiemannSurface.Biholomorph
      (F.curve u ⟨f, P, r, hF⟩ hu).carrier
      (F.curve (F.familyParam q.1) ⟨f, P, r, hF⟩ (F.norm_familyParam_lt q.1)).carrier,
      IsNodalIso _ _ e ∧ ∀ t ∈ T, e.toEquiv (H u hu t.1) ∈
        H (F.familyParam q.1) (F.norm_familyParam_lt q.1) '' t.2 := by
    rintro u hu rfl
    exact ⟨e, he, ht⟩
  exact key _ (F.norm_familyParam_lt _) hΛ.symm

/-- **Rigidity of the model family.**  Isomorphisms of the model family tending to the identity
change the parameters by the contour parameters of the normalised family. -/
theorem IsCoverFamily.exists_rigid {M : ℕ} {y : Fin M → C.carrier}
    {O O' : Set (FamilyParam F P M)}
    (hG : F.IsCoverFamily f P r (movedPole P) (F.normalisedFamily f P y) O)
    (hdom : IsFamilyDomain F f P r y O') (hF : F.Normalises f P r) (hf0 : ∀ p ∈ P, f p = 0)
    (eV : (Fin m → ℂ) ≃L[ℂ] (P → ℂ) × (Fin M → ℂ))
    (hH : ∀ r, 0 < r → r ≤ 1 / 2 → ∀ ε > (0 : ℝ), ∀ᶠ w in 𝓝 0, ∀ (hw : ‖w‖ < 1 / 8)
      (D : StableNodalCurve g n) (e : F.Carrier w hw ≃ₜ D.carrier)
      (ι : Fin D.nodes ≃ F.keptNode w), F.IsModelCurve w hw D e ι →
        IsNearlyWithinBy F.isModelCurve_base.modelCoord r ε D fun x => e (H w hw x))
    (heq : ∀ w hw, ∀ x ∈ F.testSet (3 / 2), H w hw x = F.corePoint w hw x) :
    ∀ (p p' : ℕ → Fin F.paramDim → ℂ) (e : ∀ k, RiemannSurface.Biholomorph
      (F.curveFamily ⟨f, P, r, hF⟩ (p k)).carrier (F.curveFamily ⟨f, P, r, hF⟩ (p' k)).carrier),
      Tendsto p atTop (𝓝 0) → Tendsto p' atTop (𝓝 0) →
      (∀ k, IsNodalIso (F.curveFamily ⟨f, P, r, hF⟩ (p k))
        (F.curveFamily ⟨f, P, r, hF⟩ (p' k)) (e k)) →
      TendsToIso atTop (D := F.curveFamily ⟨f, P, r, hF⟩)
        (fun a => H (F.familyParam a) (F.norm_familyParam_lt a)) (p := p) (p' := p')
        (fun k => ⇑(e k).toEquiv) id →
      ∃ v : ℕ → Fin m → ℂ, Tendsto v atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
        F.coordinateMap eV (F.contourParam f r (F.coreValue (F.normalisedFamily f P y)))
            (p k, v k) = p' k ∧
          (v k = 0 → p k = p' k → ∀ x, HEq ((e k).toEquiv x) x) := by
  intro p p' e hp hp' he hiso
  obtain ⟨v, hv0, hmem⟩ := hdom.exists_member hF hf0 heq (u := fun k => F.familyParam (p k))
    (u' := fun k => F.familyParam (p' k)) (hu := fun k => F.norm_familyParam_lt _)
    (hu' := fun k => F.norm_familyParam_lt _) e (tendsto_familyParam.comp hp)
    (tendsto_familyParam.comp hp') he hiso
  have hrig := hG.eventually_rigid hF
    (Eventually.of_forall fun v hv x hx => (heq v hv x hx).trans (F.corePoint_eq hv x.2))
    (eventually_injOn_curve ⟨f, P, r, hF⟩ hH) (exists_subseq_tendsTo_curve ⟨f, P, r, hF⟩ hH)
    (hp := fun k => F.norm_familyParam_lt (p k)) (hp' := fun k => F.norm_familyParam_lt (p' k))
    (tendsto_familyParam.comp hp) (tendsto_familyParam.comp hp') hv0 e he hiso hmem
  refine ⟨fun k => eV.symm (v k),
    (eV.symm.continuous.tendsto' 0 0 (map_zero _)).comp hv0, ?_⟩
  filter_upwards [hrig, hp.eventually F.eventually_familyParam,
    hp'.eventually F.eventually_familyParam] with k hk h₁ h₂
  refine ⟨?_, fun hv hpp => hk.2 ?_ (congrArg F.familyParam hpp)⟩
  · rw [coordinateMap, ContinuousLinearEquiv.apply_symm_apply, ← h₁, hk.1, h₂,
      ContinuousLinearEquiv.symm_apply_apply]
  · simpa using congrArg eV hv

end CoverDiscs

end StableMappingClass.Moduli
