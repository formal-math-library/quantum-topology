/-
The model curves converge to the curve as the parameters tend to zero.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.ModelBase
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Perturbation.NearlyWithin
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Transport
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.Continuity
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Curve

/-!
# The limit of the model curves

One family of maps from `C` to the model curves puts these, as the parameters tend to `0`, nearly
within `C` outside every radius and up to every bound.  It is the identity on the core away from
the cuts and marks, carries marks to marks and is the biholomorphism at `0`, so the model curves
converge to `C` along every filter on the parameters tending to `0`.

## Main results

* `exists_nat_tendsto_atTop`: a diagonal choice.
* `IsCurveLimit.comp_tendsto`: convergence pulls back along filters.
* `CoverDiscs.exists_limitMap`: the family of maps.
* `CoverDiscs.isCurveLimit_limitMap`: the convergence.
* `CoverDiscs.isPoleFamily_ofCore`: points of the core tending to given points tend to them.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- **A diagonal choice.**  If for each number a property holds eventually, then it holds
eventually for numbers tending to infinity, along a filter with a positive function tending to
zero. -/
theorem exists_nat_tendsto_atTop {α : Type*} {l : Filter α} {η : α → ℝ}
    (hη : Tendsto η l (𝓝[>] 0)) {P : α → ℕ → Prop} (h : ∀ M, ∀ᶠ a in l, P a M) :
    ∃ m : α → ℕ, Tendsto m l atTop ∧ ∀ᶠ a in l, P a (m a) := by
  classical
  refine ⟨fun a => Nat.findGreatest (P a) ⌊(η a)⁻¹⌋₊, tendsto_atTop.2 fun M => ?_,
    (h 0).mono fun a ha => Nat.findGreatest_spec (Nat.zero_le _) ha⟩
  filter_upwards [h M, (tendsto_inv_nhdsGT_zero.comp hη).eventually_ge_atTop (M : ℝ)] with a ha hM
  exact Nat.le_findGreatest (Nat.le_floor hM) ha

section Comp

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {α β : Type*} {Y : α → Type*}
  [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)] {κ : Type*} {κ' : α → Type*}
  {l : Filter α} {l' : Filter β} {h : ∀ a, X → Y a} {node : κ → X × X}
  {nodeY : ∀ a, κ' a → Y a × Y a} {B : Set X}

/-- Convergence pulls back along a map of filters. -/
theorem IsCurveLimit.comp_tendsto (H : IsCurveLimit l node nodeY h B) {φ : β → α}
    (hφ : Tendsto φ l' l) : IsCurveLimit l' node (fun b => nodeY (φ b)) (fun b => h (φ b)) B where
  finite_special := H.finite_special
  node_mem := H.node_mem
  exists_coordinates x hx := by
    obtain ⟨z, r, ψ, hxz, hz⟩ := H.exists_coordinates x hx
    exact ⟨z, r, fun b => ψ (φ b), hxz, hz.mem_atlas, hz.pos, hz.subset_target,
      hφ.eventually hz.eventually_chart, fun u hu => hφ.eventually (hz.tendsto u hu)⟩
  eventually_injOn K hK hd := hφ.eventually (H.eventually_injOn K hK hd)
  eventually_connected := hφ.eventually H.eventually_connected
  exists_neck k V₀ h₀ V₁ h₁ := by
    obtain ⟨R₀, R₁, hR₀, hR₁, hn₀, hn₁, hs₀, hs₁, hN⟩ := H.exists_neck k V₀ h₀ V₁ h₁
    exact ⟨R₀, R₁, hR₀, hR₁, hn₀, hn₁, hs₀, hs₁, fun K hK hKB hK₀ hK₁ =>
      hφ.eventually (hN K hK hKB hK₀ hK₁)⟩

end Comp

namespace CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)

/-- Every model curve at zero is isomorphic to `C` by the composite with the base. -/
theorem exists_isNodalIso_base {hw : ‖(0 : Param F.crit C.nodes n)‖ < 1 / 8}
    {D : StableNodalCurve g n} {e : F.Carrier 0 hw ≃ₜ D.carrier}
    {ι : Fin D.nodes ≃ F.keptNode 0} (hD : F.IsModelCurve 0 hw D e ι) :
    ∃ γ : RiemannSurface.Biholomorph C.carrier D.carrier, IsNodalIso C D γ ∧
      ∀ x, γ.toEquiv x = e (F.baseHomeomorph.symm x) := by
  have := F.riemannSurface_carrier 0 hw
  have hC := F.isModelCurve_base
  have hinv : ∀ {E : StableNodalCurve g n} {f : F.Carrier 0 hw ≃ₜ E.carrier},
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f → MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f.symm := fun {E f} hf x =>
    (mdifferentiableOn_symm_of_holomorphic (π := f.toOpenPartialHomeomorph)
      hf.mdifferentiableOn).mdifferentiableAt univ_mem
  let γ : RiemannSurface.Biholomorph C.carrier D.carrier :=
    { toEquiv := (F.baseHomeomorph.symm.trans e).toEquiv
      mdifferentiable_toFun := hD.holomorphic.comp (hinv hC.holomorphic)
      mdifferentiable_invFun := hC.holomorphic.comp (hinv hD.holomorphic) }
  have hγ : ∀ x, γ.toEquiv x = e (F.baseHomeomorph.symm x) := fun x => rfl
  have hinvol : ∀ y, γ.toEquiv (F.baseHomeomorph y) = e y := fun y => by
    rw [hγ, F.baseHomeomorph.symm_apply_apply]
  refine ⟨γ, ⟨?_, fun i => by rw [hD.mark_eq, hC.mark_eq, hinvol]⟩, hγ⟩
  rw [StableNodalCurve.nodePairs, StableNodalCurve.nodePairs, ← range_comp,
    ← (ι.trans F.baseNodes.symm).surjective.range_comp]
  refine congrArg range (funext fun l => ?_)
  have hl : F.baseNodes (F.baseNodes.symm (ι l)) = ι l := F.baseNodes.apply_symm_apply _
  simp only [comp_apply, Equiv.trans_apply, Sym2.map_mk, hC.node_eq, hD.node_eq, hl, hinvol]

/-- **The family of maps.**  As the parameters tend to zero the model curves are nearly within `C`
outside every radius, up to every bound, by maps which are the identity on the core off the inner
halves of the collars and the unit discs at the marks, carry the marks to the marks and are, at
zero, the inverse of the biholomorphism onto `C`. -/
theorem exists_limitMap :
    ∃ H : ∀ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8), C.carrier → F.Carrier w hw,
      (∀ r, 0 < r → r ≤ 1 / 2 → ∀ ε > (0 : ℝ), ∀ᶠ w in 𝓝 0, ∀ (hw : ‖w‖ < 1 / 8)
        (D : StableNodalCurve g n) (e : F.Carrier w hw ≃ₜ D.carrier)
        (ι : Fin D.nodes ≃ F.keptNode w), F.IsModelCurve w hw D e ι →
          IsNearlyWithinBy F.isModelCurve_base.modelCoord r ε D fun x => e (H w hw x)) ∧
      (∀ᶠ w in 𝓝 0, ∀ hw : ‖w‖ < 1 / 8, (∀ (x : C.carrier) (hx : x ∈ F.core),
        (∀ s, x ∈ F.collar s → 5 / 4 ≤ ‖F.coord (.inl s) x‖) → (∀ i, x ∉ F.markDisc i) →
          H w hw x = F.ofCore w hw ⟨x, hx⟩) ∧ ∀ i, H w hw (C.mark i) = F.markPoint w hw i) ∧
      H 0 F.norm_zero_lt = F.baseHomeomorph.symm := by
  classical
  have := C.compactSpace
  set z := F.isModelCurve_base.modelCoord
  let P : Param F.crit C.nodes n → ℕ → Prop := fun w M =>
    ∃ G Φ, F.IsModelMove 0 w (1 / (M + 3)) (1 / (M + 1)) G Φ
  have hP : ∀ M : ℕ, ∀ᶠ w in 𝓝[≠] (0 : Param F.crit C.nodes n), P w M := fun M =>
    (eventually_isModelMove F.norm_zero_lt (by positivity)
      (by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith) (by positivity)).filter_mono
        nhdsWithin_le_nhds
  have hη : Tendsto (fun w : Param F.crit C.nodes n => ‖w‖) (𝓝[≠] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_norm_zero.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun w hw => norm_pos_iff.2 hw⟩
  obtain ⟨m, hm, hPm⟩ := exists_nat_tendsto_atTop hη hP
  let Good : ∀ w hw, ℕ → (C.carrier → F.Carrier w hw) → Prop := fun w hw M h =>
    (∀ r : ℝ, 1 / ((M : ℝ) + 3) < r → r ≤ 1 / 2 → ∀ (D : StableNodalCurve g n)
      (e : F.Carrier w hw ≃ₜ D.carrier) (ι : Fin D.nodes ≃ F.keptNode w),
      F.IsModelCurve w hw D e ι → IsNearlyWithinBy z r (1 / ((M : ℝ) + 1)) D fun x => e (h x)) ∧
    (∀ (x : C.carrier) (hx : x ∈ F.core), (∀ s, x ∈ F.collar s → 5 / 4 ≤ ‖F.coord (.inl s) x‖) →
      (∀ i, x ∉ F.markDisc i) → h x = F.ofCore w hw ⟨x, hx⟩) ∧
    ∀ i, h (C.mark i) = F.markPoint w hw i
  have hmark₀ : ∀ i, F.baseHomeomorph.symm (C.mark i) = F.markPoint 0 F.norm_zero_lt i :=
    fun i => by rw [F.baseHomeomorph.symm_apply_eq]; exact F.isModelCurve_base.mark_eq i
  have hcore₀ : ∀ (x : C.carrier) (hx : x ∈ F.core),
      F.baseHomeomorph.symm x = F.ofCore 0 F.norm_zero_lt ⟨x, hx⟩ := fun x hx => by
    rw [F.baseHomeomorph.symm_apply_eq, F.baseHomeomorph_ofCore]
  have hzero : ∀ M, Good 0 F.norm_zero_lt M F.baseHomeomorph.symm := by
    refine fun M => ⟨fun r hr hr' D e ι hD => ?_, fun x hx _ _ => hcore₀ x hx, hmark₀⟩
    obtain ⟨γ, hγ, hγe⟩ := F.exists_isNodalIso_base hD
    have h := (isNearlyWithinBy_id F.isModelCurve_base.isCoordinateSystem_modelCoord
      ((show (0 : ℝ) < 1 / (M + 3) by positivity).trans hr)
      (hr'.trans (by norm_num)) (ε := 1 / ((M : ℝ) + 1)) (by positivity)).comp_iso hγ
    convert h using 1
    exact funext fun x => (hγe x).symm
  have hex : ∀ w hw, ∃ h : C.carrier → F.Carrier w hw,
      (∀ h₀ : w = 0, h ≍ (F.baseHomeomorph.symm : C.carrier → _) ∧ ∀ M, Good w hw M h) ∧
      (w ≠ 0 → P w (m w) → Good w hw (m w) h) := by
    intro w hw
    by_cases h₀ : w = 0
    · subst h₀
      exact ⟨_, fun _ => ⟨HEq.rfl, hzero⟩, fun h => absurd rfl h⟩
    by_cases hPw : P w (m w)
    · obtain ⟨G, Φ, hM⟩ := hPw
      refine ⟨fun x => F.modelMap 0 F.norm_zero_lt w hw G Φ (F.baseHomeomorph.symm x),
        fun h => absurd h h₀, fun _ _ => ⟨fun r hr hr' D e ι hD =>
          hM.isNearlyWithinBy F.isModelCurve_base hD hr hr', fun x hx hs hmk => ?_, fun i => ?_⟩⟩
      · simp only [hcore₀ x hx]
        exact hM.modelMap_ofCore hx hs hmk
      · obtain ⟨hsub, hdis⟩ := F.markDisc_subset i
        have hdisc : (F.coord (.inr i)).symm 0 ∈ F.markDisc i :=
          ⟨0, mem_closedBall_self zero_le_one, rfl⟩
        simp only [hmark₀, (F.specialPoint_markPoint_eq _ _).2]
        refine (hM.modelMap_core (hsub hdisc)
          fun s hs => absurd hs (disjoint_left.1 (hdis s) hdisc)).trans ?_
        exact congrArg _ (hM.core_mark i)
    · exact ⟨fun _ => F.ofPiece w hw (F.somePiece w hw), fun h => absurd h h₀,
        fun _ h => absurd h hPw⟩
  choose H hH₀ hH using hex
  have hkey : ∀ Q : ∀ w, ‖w‖ < 1 / 8 → Prop, ∀ M₀ : ℕ,
      (∀ w hw M, M₀ ≤ M → Good w hw M (H w hw) → Q w hw) →
        ∀ᶠ w in 𝓝 0, ∀ hw, Q w hw := by
    intro Q M₀ hQ
    have h := (hPm.and (hm.eventually_ge_atTop M₀))
    rw [eventually_nhdsWithin_iff] at h
    filter_upwards [h] with w hw' hw
    by_cases h₀ : w = 0
    · exact hQ w hw M₀ le_rfl ((hH₀ w hw h₀).2 M₀)
    · exact hQ w hw _ (hw' h₀).2 (hH w hw h₀ (hw' h₀).1)
  refine ⟨H, fun r hr hr' ε hε => ?_, hkey _ 0 fun _ _ _ _ h => h.2,
    eq_of_heq (hH₀ 0 F.norm_zero_lt rfl).1⟩
  obtain ⟨M₁, hM₁⟩ := exists_nat_one_div_lt hr
  obtain ⟨M₂, hM₂⟩ := exists_nat_one_div_lt hε
  refine hkey (fun w hw => ∀ D e ι, F.IsModelCurve w hw D e ι → _) (max M₁ M₂)
    fun w hw M hM h D e ι hD => (h.1 r ?_ hr' D e ι hD).mono ?_
  · refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) hM₁
    have : (M₁ : ℝ) ≤ M := by exact_mod_cast (le_max_left _ _).trans hM
    linarith
  · refine (one_div_le_one_div_of_le (by positivity) ?_).trans hM₂.le
    have : (M₂ : ℝ) ≤ M := by exact_mod_cast (le_max_right _ _).trans hM
    linarith

/-- **The model curves converge to `C`** along every filter on the parameters tending to zero. -/
theorem isCurveLimit_limitMap (hN : ∃ f P r, F.Normalises f P r)
    {H : ∀ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8), C.carrier → F.Carrier w hw}
    (hH : ∀ r, 0 < r → r ≤ 1 / 2 → ∀ ε > (0 : ℝ), ∀ᶠ w in 𝓝 0, ∀ (hw : ‖w‖ < 1 / 8)
      (D : StableNodalCurve g n) (e : F.Carrier w hw ≃ₜ D.carrier)
      (ι : Fin D.nodes ≃ F.keptNode w), F.IsModelCurve w hw D e ι →
        IsNearlyWithinBy F.isModelCurve_base.modelCoord r ε D fun x => e (H w hw x))
    (hH₀ : H 0 F.norm_zero_lt = F.baseHomeomorph.symm) {α : Type*} {l : Filter α}
    {wf : α → {w : Param F.crit C.nodes n // ‖w‖ < 1 / 8}}
    (hwf : Tendsto wf l (𝓝 ⟨0, F.norm_zero_lt⟩)) :
    IsCurveLimit l C.node (fun a => F.node (wf a).1 (wf a).2) (fun a => H (wf a).1 (wf a).2)
      (C.branchSet ∪ range C.mark) := by
  classical
  have := C.compactSpace
  let W := {w : Param F.crit C.nodes n // ‖w‖ < 1 / 8}
  let z₀ : W := ⟨0, F.norm_zero_lt⟩
  have := fun a : W => F.riemannSurface_carrier a.1 a.2
  suffices h : IsCurveLimit (𝓝 z₀) C.node (fun a : W => F.node a.1 a.2)
      (fun a : W => H a.1 a.2) (C.branchSet ∪ range C.mark) from h.comp_tendsto hwf
  set z := F.isModelCurve_base.modelCoord
  let D : W → StableNodalCurve g n := fun a => F.curve a.1 hN a.2
  let P : W → ℕ → Prop := fun a M =>
    IsNearlyWithinBy z (1 / ((M : ℝ) + 3)) (1 / ((M : ℝ) + 1)) (D a) (H a.1 a.2)
  have hP : ∀ M, ∀ᶠ a in 𝓝 z₀, P a M := fun M => by
    have h := hH (1 / ((M : ℝ) + 3)) (by positivity)
      (by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith) (1 / ((M : ℝ) + 1))
      (by positivity)
    filter_upwards [(continuous_subtype_val.tendsto z₀).eventually h] with a ha
    exact ha a.2 _ _ _ (isModelCurve_curve hN a.2)
  have hη : Tendsto (fun a : W => ‖a.1‖) (𝓝[≠] z₀) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(tendsto_norm_zero.comp
      (continuous_subtype_val.tendsto z₀)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun a ha => norm_pos_iff.2 fun h => ha (Subtype.ext h)⟩
  obtain ⟨m, hm, hPm⟩ := exists_nat_tendsto_atTop hη fun M =>
    (hP M).filter_mono nhdsWithin_le_nhds
  -- the parameters away from zero, and a copy of zero for each radius
  let p : W ⊕ ℕ → W := Sum.elim id fun _ => z₀
  let M : W ⊕ ℕ → ℕ := Sum.elim m id
  let L : Filter (W ⊕ ℕ) := map Sum.inl (𝓝[≠] z₀) ⊔ map Sum.inr atTop
  have hM : Tendsto M L atTop :=
    tendsto_sup.2 ⟨tendsto_map'_iff.2 hm, tendsto_map'_iff.2 tendsto_id⟩
  have hDL : ∀ᶠ b in L, P (p b) (M b) :=
    eventually_sup.2 ⟨eventually_map.2 hPm,
      eventually_map.2 (Eventually.of_forall fun k => (hP k).self_of_nhds)⟩
  have hdesc : ∀ Q : W → Prop, (∀ᶠ b in L, Q (p b)) → ∀ᶠ a in 𝓝 z₀, Q a := fun Q hQ => by
    obtain ⟨h₁, h₂⟩ := eventually_sup.1 hQ
    have h₁ := eventually_nhdsWithin_iff.1 (eventually_map.1 h₁)
    obtain ⟨k, hk⟩ := (eventually_map.1 h₂).exists
    filter_upwards [h₁] with a ha
    exact (eq_or_ne a z₀).elim (fun h => h ▸ hk) ha
  have hlim : Tendsto (fun b => (1 / ((M b : ℝ) + 3))) L (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun b => mem_Ioi.2 (by positivity)⟩
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hM))
  have hβ := isCurveLimit_of_isNearlyWithinBy
    F.isModelCurve_base.isCoordinateSystem_modelCoord hlim
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hM) (D := fun b => D (p b))
    (h := fun b => H (p b).1 (p b).2) hDL
  have hB : range (Sum.elim (toNodalCurve C).branch C.mark) = C.branchSet ∪ range C.mark := by
    rw [Sum.elim_range, ← toNodalCurve_branchSet]
    rfl
  rw [hB] at hβ
  refine ⟨hβ.finite_special, hβ.node_mem, fun x hx => ?_,
    fun K hK hd => hdesc _ (hβ.eventually_injOn K hK hd), hdesc _ hβ.eventually_connected,
    fun k V₀ h₀ V₁ h₁ => ?_⟩
  · obtain ⟨c, R, φ, hxc, hc⟩ := hβ.exists_coordinates x hx
    let φ₀ : OpenPartialHomeomorph (F.Carrier z₀.1 z₀.2) ℂ :=
      F.baseHomeomorph.toOpenPartialHomeomorph.trans c
    let ψ : ∀ a : W, OpenPartialHomeomorph (F.Carrier a.1 a.2) ℂ := fun a =>
      if h : a = z₀ then h ▸ φ₀ else φ (Sum.inl a)
    have hψ₀ : ψ z₀ = φ₀ := by simp [ψ]
    have hψ : ∀ a, a ≠ z₀ → ψ a = φ (Sum.inl a) := fun a ha => dif_neg ha
    refine ⟨c, R, ψ, hxc, hc.mem_atlas, hc.pos, hc.subset_target, ?_, fun u hu => ?_⟩
    · have hne := eventually_nhdsWithin_iff.1 (eventually_map.1
        (eventually_sup.1 hc.eventually_chart).1)
      filter_upwards [hne] with a ha
      by_cases h : a = z₀
      · subst h
        rw [hψ₀]
        have hatlas : φ₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (F.Carrier z₀.1 z₀.2) := by
          have hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ₀ φ₀.source :=
            (((contMDiffOn_of_mem_maximalAtlas hc.mem_atlas).mdifferentiableOn (by simp)).comp
              (F.mdifferentiable_baseMap).mdifferentiableOn fun y hy => hy.2)
          exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
            (contMDiffOn_omega_of_mdifferentiableOn φ₀.open_source hd)
            (contMDiffOn_omega_of_mdifferentiableOn φ₀.open_target
              (mdifferentiableOn_symm_of_holomorphic hd))
        refine ⟨hatlas, fun v hv => ?_, fun v hv => ?_, ?_⟩
        · rw [hH₀]
          refine ⟨mem_univ _, ?_⟩
          change F.baseHomeomorph (F.baseHomeomorph.symm (c.symm v)) ∈ c.source
          rw [F.baseHomeomorph.apply_symm_apply]
          exact c.map_target (hc.subset_target (ball_subset_closedBall hv))
        · exact ⟨hc.subset_target
            (ball_subset_closedBall (ball_subset_ball (half_le_self hc.pos.le) hv)), mem_univ _⟩
        · rw [hH₀]
          rintro _ ⟨v, hv, rfl⟩
          exact ⟨c.symm v, ⟨v, ball_subset_ball (half_le_self hc.pos.le) hv, rfl⟩, rfl⟩
      · rw [hψ a h]
        exact ha h
    · have hne := eventually_nhdsWithin_iff.1 (eventually_map.1
        (eventually_sup.1 (hc.tendsto u hu)).1)
      filter_upwards [hne] with a ha v hv
      by_cases h : a = z₀
      · subst h
        have : ψ z₀ (H z₀.1 z₀.2 (c.symm v)) = v := by
          rw [hψ₀, hH₀]
          change c (F.baseHomeomorph (F.baseHomeomorph.symm (c.symm v))) = v
          rw [F.baseHomeomorph.apply_symm_apply,
            c.right_inv (hc.subset_target (ball_subset_closedBall hv))]
        simp only [this]
        exact refl_mem_uniformity hu
      · rw [hψ a h]
        exact ha h v hv
  · obtain ⟨R₀, R₁, hR₀, hR₁, hn₀, hn₁, hs₀, hs₁, hneck⟩ := hβ.exists_neck k V₀ h₀ V₁ h₁
    exact ⟨R₀, R₁, hR₀, hR₁, hn₀, hn₁, hs₀, hs₁, fun K hK hKB hK₀ hK₁ =>
      hdesc _ (hneck K hK hKB hK₀ hK₁)⟩

/-- Points of the core tending to points off the closed discs of radius `3 / 2` tend to these on
the model curves. -/
theorem isPoleFamily_ofCore
    {H : ∀ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8), C.carrier → F.Carrier w hw}
    (hH : ∀ᶠ w in 𝓝 0, ∀ hw : ‖w‖ < 1 / 8, (∀ (x : C.carrier) (hx : x ∈ F.core),
      (∀ s, x ∈ F.collar s → 5 / 4 ≤ ‖F.coord (.inl s) x‖) → (∀ i, x ∉ F.markDisc i) →
        H w hw x = F.ofCore w hw ⟨x, hx⟩) ∧ ∀ i, H w hw (C.mark i) = F.markPoint w hw i)
    {α : Type*} {l : Filter α} {wf : α → {w : Param F.crit C.nodes n // ‖w‖ < 1 / 8}}
    (hwf : Tendsto wf l (𝓝 ⟨0, F.norm_zero_lt⟩)) {ι : Type*} {p : ι → C.carrier}
    (hp : ∀ j s, p j ∉ (F.coord s).symm '' closedBall 0 (3 / 2)) {q : α → ι → F.core}
    (hq : ∀ j, Tendsto (fun a => (q a j : C.carrier)) l (𝓝 (p j))) :
    IsPoleFamily l (fun a => H (wf a).1 (wf a).2) p
      fun a j => F.ofCore (wf a).1 (wf a).2 (q a j) := by
  intro j V hV
  have hfar : ∀ᶠ x in 𝓝 (p j), ∀ s, x ∉ (F.coord s).symm '' closedBall 0 (3 / 2) :=
    eventually_all.2 fun s =>
      (F.isCompact_closedDisc s (by norm_num)).isClosed.isOpen_compl.mem_nhds (hp j s)
  filter_upwards [((continuous_subtype_val.tendsto _).comp hwf).eventually hH,
    (hq j).eventually hV, (hq j).eventually hfar] with a ha hV' hfar'
  refine ⟨(q a j : C.carrier), hV', ?_⟩
  refine (ha (wf a).2).1 _ (q a j).2 (fun s hs => ?_) fun i hi => ?_
  · obtain ⟨-, -, -, h₄⟩ := F.mem_collar hs
    by_contra h
    exact hfar' (.inl s) ⟨_, mem_closedBall_zero_iff.2 (by linarith), h₄⟩
  · exact hfar' (.inr i)
      (image_mono (closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 3 / 2)) hi)

end CoverDiscs

end StableMappingClass.Moduli
