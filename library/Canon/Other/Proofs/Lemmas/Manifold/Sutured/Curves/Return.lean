import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscSuperset
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Bigon
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.FlatZero
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# A return to a lifted zero curve gives a bigon

Upstairs in a simply connected covering of a surface an arc leaves a component of the zeros of a
function with flat zeros and returns to it without meeting the zeros in between, and it projects
injectively. The part of the component between its ends then projects injectively too, as a
translate of the arc would otherwise have to cross the disc that they bound. So downstairs the two
arcs form a null-homotopic simple closed curve, and the surface has a bigon.

## Main results

* `Canon.Sutured.exists_hasBigon_of_return`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Real

namespace Canon.Sutured

variable {X : Type*} [TopologicalSpace X] {U : Type*} [TopologicalSpace U]

/-- Two arcs with common ends in a simply connected space whose images form a simple closed curve
bound a disc. -/
private theorem exists_isDiscMap_of_arcs [SimplyConnectedSpace X] [T2Space U]
    (hU : HasPlaneCharts U) {f : X → U} (hf : Continuous f) {a b : ℝ → X}
    (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1))
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (hai : InjOn (f ∘ a) (Icc 0 1))
    (hbi : InjOn (f ∘ b) (Icc 0 1))
    (hab : ∀ t ∈ Ioo (0 : ℝ) 1, f (a t) ∉ (f ∘ b) '' Icc 0 1) :
    ∃ G : ℂ → U, IsDiscMap G ∧
      G '' sphere 0 1 = (f ∘ a) '' Icc 0 1 ∪ (f ∘ b) '' Icc 0 1 := by
  classical
  set γ : ℝ → X := fun t => if t ≤ 1 / 2 then a (2 * t) else b (2 - 2 * t)
  have hγc : ContinuousOn γ (Icc 0 1) := by
    refine ContinuousOn.if (fun t ht => ?_) ?_ ?_
    · obtain ⟨-, ht⟩ := ht
      rw [show {a : ℝ | a ≤ 1 / 2} = Iic (1 / 2) from rfl, frontier_Iic] at ht
      rw [mem_singleton_iff.1 ht]
      norm_num
      exact h1
    · rw [show {a : ℝ | a ≤ 1 / 2} = Iic (1 / 2) from rfl, closure_Iic]
      exact ha.comp (by fun_prop) fun t ht =>
        ⟨by linarith [ht.1.1], by linarith [mem_Iic.1 ht.2]⟩
    · rw [show {a : ℝ | ¬a ≤ 1 / 2} = Ioi (1 / 2) by ext; simp, closure_Ioi]
      exact hb.comp (by fun_prop) fun t ht =>
        ⟨by linarith [ht.1.2], by linarith [mem_Ici.1 ht.2]⟩
  have hγ0 : γ 0 = a 0 := by simp [γ]
  have hγ1 : γ 1 = a 0 := by
    simp only [γ, show ¬(1 : ℝ) ≤ 1 / 2 by norm_num, if_false]
    norm_num [h0]
  let P : Path (a 0) (a 0) :=
    { toFun := fun t => γ t
      continuous_toFun := hγc.comp_continuous continuous_subtype_val fun t => t.2
      source' := hγ0
      target' := hγ1 }
  set Γ : ℂ → X := fun z => if h : ‖z‖ = 1 then P.circleCurve ⟨z, mem_sphere_zero_iff_norm.2 h⟩
    else a 0
  have hΓ : ∀ u : Circle, Γ u = P.circleCurve u := fun u => by
    simp only [Γ, dif_pos (Circle.norm_coe u)]
    rfl
  have hΓc : ContinuousOn Γ (sphere 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact P.circleCurve.continuous.congr fun u => (hΓ u).symm
  have hpar : ∀ z ∈ sphere (0 : ℂ) 1, ∃ t ∈ Ico (0 : ℝ) 1,
      (z = Circle.exp (2 * π * t)) ∧ Γ z = γ t := fun z hz => by
    obtain ⟨x, hx, hxz⟩ := exists_exp_pi_mul_eq (⟨z, hz⟩ : Circle)
    have e : π * x = 2 * π * (x / 2) := by ring
    have ht : x / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hz' : z = (Circle.exp (π * x) : ℂ) := (congrArg Subtype.val hxz).symm
    refine ⟨x / 2, ⟨ht.1, by linarith [hx.2]⟩, e ▸ hz', ?_⟩
    rw [hz', hΓ, e]
    exact P.circleCurve_exp ⟨x / 2, ht⟩
  obtain ⟨F, hF, hFΓ⟩ := exists_continuousOn_closedBall_eqOn_sphere hΓc
  have hinj : InjOn (f ∘ F) (sphere 0 1) := fun z hz w hw e => by
    simp only [comp_apply, hFΓ hz, hFΓ hw] at e
    obtain ⟨s, hs, rfl, hzs⟩ := hpar z hz
    obtain ⟨t, ht, rfl, hwt⟩ := hpar w hw
    rw [hzs, hwt] at e
    have mixed : ∀ {s t : ℝ}, s ∈ Ico (0 : ℝ) 1 → t ∈ Ico (0 : ℝ) 1 → s ≤ 1 / 2 → ¬t ≤ 1 / 2 →
        f (γ s) ≠ f (γ t) := fun {s t} hs ht hsh hth e => by
      simp only [γ, if_pos hsh, if_neg hth] at e
      have hsI : 2 * s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
      have htI : 2 - 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [not_le.1 hth]⟩
      rcases eq_or_ne (2 * s) 0 with h | h
      · rw [h, h0] at e
        linarith [hbi (left_mem_Icc.2 zero_le_one) htI e, ht.2]
      rcases eq_or_ne (2 * s) 1 with h' | h'
      · rw [h', h1] at e
        linarith [hbi (right_mem_Icc.2 zero_le_one) htI e, not_le.1 hth]
      · exact hab _ ⟨lt_of_le_of_ne hsI.1 (Ne.symm h), lt_of_le_of_ne hsI.2 h'⟩
          ⟨_, htI, e.symm⟩
    suffices s = t by rw [this]
    by_cases hsh : s ≤ 1 / 2 <;> by_cases hth : t ≤ 1 / 2
    · simp only [γ, if_pos hsh, if_pos hth] at e
      linarith [hai ⟨by linarith [hs.1], by linarith⟩ ⟨by linarith [ht.1], by linarith⟩ e]
    · exact absurd e (mixed hs ht hsh hth)
    · exact absurd e.symm (mixed ht hs hth hsh)
    · simp only [γ, if_neg hsh, if_neg hth] at e
      linarith [hbi ⟨by linarith [hs.2], by linarith [not_le.1 hsh]⟩
        ⟨by linarith [ht.2], by linarith [not_le.1 hth]⟩ e]
  obtain ⟨G, hG, hGs⟩ := exists_isDiscMap_of_injOn_sphere hU (hf.comp_continuousOn hF) hinj
  refine ⟨G, hG, hGs.trans ?_⟩
  rw [image_congr fun z hz => show (f ∘ F) z = (f ∘ Γ) z from congrArg f (hFΓ hz)]
  have hval : ∀ t ∈ Icc (0 : ℝ) 1, Γ (Circle.exp (2 * π * t)) = γ t := fun t ht =>
    (hΓ _).trans (P.circleCurve_exp ⟨t, ht⟩)
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨t, ht, -, hzt⟩ := hpar z hz
    rw [comp_apply, hzt]
    by_cases hth : t ≤ 1 / 2
    · exact .inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, by
        simp only [γ, if_pos hth, comp_apply]⟩
    · exact .inr ⟨2 - 2 * t, ⟨by linarith [ht.2], by linarith [not_le.1 hth]⟩, by
        simp only [γ, if_neg hth, comp_apply]⟩
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · refine ⟨_, mem_sphere_zero_iff_norm.2 (Circle.norm_coe (Circle.exp (2 * π * (s / 2)))), ?_⟩
      rw [comp_apply, hval _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
      simp only [γ, if_pos (show s / 2 ≤ 1 / 2 by linarith [hs.2]), comp_apply,
        mul_div_cancel₀ s two_ne_zero]
    · refine ⟨_, mem_sphere_zero_iff_norm.2 (Circle.norm_coe (Circle.exp (2 * π * (1 - s / 2)))),
        ?_⟩
      rw [comp_apply, hval _ ⟨by linarith [hs.2], by linarith [hs.1]⟩]
      rcases eq_or_lt_of_le hs.2 with h | h
      · rw [h]
        norm_num [γ, h1]
      · simp only [γ, show ¬(1 - s / 2 ≤ 1 / 2) by linarith, if_false,
          show 2 - 2 * (1 - s / 2) = s by ring, comp_apply]

variable {q : X → ℝ}

/-- Where a closed set has no negative point, the negative sides along a connected set of zeros lie
in one of two open sets that cover the complement. -/
private theorem side_dichotomy (hq : IsFlatZero q) {C I E : Set X} (hI : IsOpen I) (hE : IsOpen E)
    (hd : Disjoint I E) (hcover : Cᶜ ⊆ I ∪ E) (hC : ∀ y ∈ C, 0 ≤ q y) {M : Set X}
    (hM : IsPreconnected M) (hM0 : ∀ z ∈ M, q z = 0) :
    (∀ z ∈ M, ∀ᶠ y in 𝓝 z, q y < 0 → y ∈ I) ∨ ∀ z ∈ M, ∀ᶠ y in 𝓝 z, q y < 0 → y ∈ E := by
  set u := interior {y : X | q y < 0 → y ∈ I}
  set v := interior {y : X | q y < 0 → y ∈ E}
  have hcov : M ⊆ u ∪ v := fun z hz => by
    obtain ⟨W, hWo, hzW, -, hW, -, -, -⟩ := hq.exists_sides (hM0 z hz) univ_mem
    have hsub : W ∩ {y | q y < 0} ⊆ I ∪ E := fun y hy =>
      hcover fun hyC => (hC y hyC).not_gt hy.2
    rcases hW.subset_or_subset hI hE hd hsub with h | h
    · exact .inl (interior_maximal (fun y hy hy0 => h ⟨hy, hy0⟩) hWo hzW)
    · exact .inr (interior_maximal (fun y hy hy0 => h ⟨hy, hy0⟩) hWo hzW)
  have hdis : M ∩ (u ∩ v) = ∅ := eq_empty_iff_forall_notMem.2 fun z ⟨hz, hzu, hzv⟩ => by
    obtain ⟨W, -, -, hWV, -, -, hcl, -⟩ := hq.exists_sides (hM0 z hz)
      ((isOpen_interior.inter isOpen_interior).mem_nhds ⟨hzu, hzv⟩ : u ∩ v ∈ 𝓝 z)
    obtain ⟨y, hyW, hy0⟩ := (closure_nonempty_iff.1 ⟨z, hcl⟩)
    exact disjoint_left.1 hd (interior_subset (hWV hyW).1 hy0) (interior_subset (hWV hyW).2 hy0)
  rcases isPreconnected_iff_subset_of_disjoint.1 hM u v isOpen_interior isOpen_interior hcov hdis
    with h | h
  · exact .inl fun z hz => mem_interior_iff_mem_nhds.1 (h hz)
  · exact .inr fun z hz => mem_interior_iff_mem_nhds.1 (h hz)

variable [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- The interior and exterior of a disc cover the complement of its rim. -/
private theorem disc_sides (hX : HasPlaneCharts X) {D : ℂ → X} (hD : IsDiscMap D) :
    IsOpen (D '' ball 0 1) ∧ IsOpen (D '' closedBall 0 1)ᶜ ∧
      Disjoint (D '' ball 0 1) (D '' closedBall 0 1)ᶜ ∧
      (D '' sphere 0 1)ᶜ ⊆ D '' ball 0 1 ∪ (D '' closedBall 0 1)ᶜ := by
  refine ⟨hD.isOpen_image_ball hX, hD.isCompact_image.isClosed.isOpen_compl,
    disjoint_compl_right.mono_left (image_mono ball_subset_closedBall), fun y hy => ?_⟩
  by_cases h : y ∈ D '' closedBall 0 1
  · obtain ⟨z, hz, rfl⟩ := h
    rcases (mem_closedBall_zero_iff.1 hz).eq_or_lt with h' | h'
    · exact absurd (mem_image_of_mem D (mem_sphere_zero_iff_norm.2 h')) hy
    · exact .inl (mem_image_of_mem D (mem_ball_zero_iff.2 h'))
  · exact .inr h

/-- A compact component of flat zeros projects injectively: a translation keeping it would keep
the disc that it bounds and so have a fixed point. -/
private theorem injOn_of_isCompact_component (hX : HasPlaneCharts X) (hq : Continuous q)
    (hflat : IsFlatZero q) {p : X → U} (hp : IsCoveringMap p)
    (hpq : ∀ x y, p x = p y → q x = q y) {x₀ : X} (hx₀ : q x₀ = 0)
    (hcpt : IsCompact (connectedComponent (⟨x₀, hx₀⟩ : q ⁻¹' {0}))) :
    InjOn p (Subtype.val '' connectedComponent (⟨x₀, hx₀⟩ : q ⁻¹' {0})) := by
  classical
  set κ := connectedComponent (⟨x₀, hx₀⟩ : q ⁻¹' {0})
  set C : Set X := Subtype.val '' κ
  have := hflat.hasArcs.locallyConnectedSpace
  rintro x ⟨x', hx', rfl⟩ y ⟨y', hy', rfl⟩ exy
  by_contra hne
  obtain ⟨h, hh⟩ := exists_deckTransformation_apply_eq hp exy.symm
  have hfree : ∀ z, h.1 z ≠ z := fun z hz => hne (by
    have := hp.eq_of_comp_eq h.1.continuous continuous_id (funext fun w => h.2 w) z hz
    rw [← hh]
    exact (congrFun this (x' : X)).symm)
  have hhq : ∀ z, q (h.1 z) = q z := fun z => hpq _ _ (h.2 z)
  have hCc : IsPreconnected C :=
    isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have hC0 : ∀ z ∈ C, q z = 0 := fun z ⟨w, _, e⟩ => e ▸ w.2
  have hCh : h.1 '' C = C := by
    have hZ : h.1 '' (q ⁻¹' {0}) = q ⁻¹' {0} := by
      rw [h.1.image_eq_preimage_symm]
      ext z
      show q (h.1.symm z) = 0 ↔ q z = 0
      rw [← hhq (h.1.symm z), h.1.apply_symm_apply]
    have hx0 : C = connectedComponentIn (q ⁻¹' {0}) x' := by
      rw [connectedComponentIn_eq_image x'.2, ← connectedComponent_eq hx']
    rw [hx0, h.1.image_connectedComponentIn x'.2, hZ,
      show h.1 (x' : X) = y' from hh]
    have hy0 : (y' : X) ∈ connectedComponentIn (q ⁻¹' {0}) x' := hx0 ▸ mem_image_of_mem _ hy'
    exact (connectedComponentIn_eq hy0).symm
  -- the component is the rim of a disc
  have hCspace : CompactSpace κ := isCompact_iff_compactSpace.1 hcpt
  have : ConnectedSpace κ := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hA : HasArcs κ := fun z => by
    obtain ⟨g, hg, t₀, ht₀⟩ := hflat.hasArcs z.1
    have hmem : ∀ t, g t ∈ κ := fun t => by
      rw [show κ = connectedComponent z.1 from connectedComponent_eq z.2]
      exact (isPreconnected_range hg.continuous).subset_connectedComponent ⟨t₀, ht₀⟩ ⟨t, rfl⟩
    exact ⟨fun t => ⟨g t, hmem t⟩,
      IsOpenEmbedding.of_comp (fun t => (⟨g t, hmem t⟩ : κ))
        isOpen_connectedComponent.isOpenEmbedding_subtypeVal hg, t₀, Subtype.ext ht₀⟩
  obtain ⟨e⟩ := hA.nonempty_homeomorph_circle
  set γ : ℂ → X := fun z =>
    if hz : ‖z‖ = 1 then ((e.symm ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ : κ) : q ⁻¹' {0}).1 else x₀
  have hγe : ∀ u : Circle, γ u = ((e.symm u : κ) : q ⁻¹' {0}).1 := fun u => by
    simp only [γ, dif_pos (Circle.norm_coe u)]
    rfl
  have hγc : ContinuousOn γ (sphere 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (continuous_subtype_val.comp e.symm.continuous)).congr
      fun u => (hγe u).symm
  obtain ⟨F, hF, hFγ⟩ := exists_continuousOn_closedBall_eqOn_sphere hγc
  have hFi : InjOn F (sphere 0 1) := fun z hz w hw e' => by
    rw [hFγ hz, hFγ hw, hγe ⟨z, hz⟩, hγe ⟨w, hw⟩] at e'
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext (Subtype.ext e')))
  obtain ⟨D, hD, hDs⟩ := exists_isDiscMap_of_injOn_sphere hX hF hFi
  have hDC : D '' sphere 0 1 = C := by
    rw [hDs, image_congr fun z hz => hFγ hz]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      show γ z ∈ C
      rw [show γ z = _ from hγe ⟨z, hz⟩]
      exact mem_image_of_mem _ (e.symm _).2
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨(e ⟨w, hw⟩ : ℂ), mem_sphere_zero_iff_norm.2 (Circle.norm_coe _), ?_⟩
      exact (hγe _).trans (by rw [e.symm_apply_apply])
  obtain ⟨hIo, hEo, hdis, hcov⟩ := disc_sides hX hD
  rw [hDC] at hcov
  set I := D '' ball 0 1
  have hxC : (x' : X) ∈ C := mem_image_of_mem _ hx'
  have hxI : (x' : X) ∈ closure I := by
    obtain ⟨z, hz, ez⟩ := hDC.symm.subset hxC
    exact ez ▸ hD.mem_closure_image_ball (mem_sphere_zero_iff_norm.1 hz).le
  -- one side along the component lies in the inside
  obtain ⟨s, hs, hsI⟩ : ∃ s : X → ℝ, (s = q ∨ s = fun z => -q z) ∧
      ∀ z ∈ C, ∀ᶠ w in 𝓝 z, s w < 0 → w ∈ I := by
    rcases side_dichotomy hflat hIo hEo hdis hcov (fun z hz => (hC0 z hz).ge) hCc hC0 with h | h
    · exact ⟨q, .inl rfl, h⟩
    rcases side_dichotomy hflat.neg hIo hEo hdis hcov (fun z hz => by simp [hC0 z hz]) hCc
      (fun z hz => by simp [hC0 z hz]) with h' | h'
    · exact ⟨_, .inr rfl, h'⟩
    exfalso
    obtain ⟨O, hO, hOκ⟩ := isOpen_induced_iff.1
      (isOpen_connectedComponent (x := (⟨x₀, hx₀⟩ : q ⁻¹' {0})))
    obtain ⟨w, ⟨⟨hwO, hw1⟩, hw2⟩, hwI⟩ := mem_closure_iff_nhds.1 hxI _
      (inter_mem (inter_mem (hO.mem_nhds (show (x' : X) ∈ O from hOκ.symm.subset hx'))
        (h _ hxC)) (h' _ hxC))
    rcases lt_trichotomy (q w) 0 with hw | hw | hw
    · exact disjoint_left.1 hdis hwI (hw1 hw)
    · have hwC : w ∈ C :=
        ⟨⟨w, hw⟩, hOκ.subset (show (⟨w, hw⟩ : q ⁻¹' {0}) ∈ Subtype.val ⁻¹' O from hwO), rfl⟩
      obtain ⟨z, hz, ez⟩ := hDC.symm.subset hwC
      obtain ⟨z', hz', ez'⟩ := hwI
      rw [hD.injOn (sphere_subset_closedBall hz) (ball_subset_closedBall hz') (ez.trans ez'.symm)]
        at hz
      exact (mem_ball_zero_iff.1 hz').ne (mem_sphere_zero_iff_norm.1 hz)
    · exact disjoint_left.1 hdis hwI (hw2 (by linarith))
  have hsh : ∀ z, s (h.1 z) = s z := fun z => by rcases hs with rfl | rfl <;> simp [hhq]
  have hsflat : IsFlatZero s := by rcases hs with rfl | rfl; exacts [hflat, hflat.neg]
  have hs0 : ∀ z ∈ C, s z = 0 := fun z hz => by rcases hs with rfl | rfl <;> simp [hC0 z hz]
  have hhI : h.1 '' I ⊆ I := by
    have hsub : h.1 '' I ⊆ I ∪ (D '' closedBall 0 1)ᶜ := by
      rintro _ ⟨w, hw, rfl⟩
      refine hcov fun hC' => ?_
      obtain ⟨z, hz, e'⟩ := hCh.symm.subset hC'
      rw [h.1.injective e'] at hz
      obtain ⟨c, hc, ec⟩ := hDC.symm.subset hz
      obtain ⟨c', hc', ec'⟩ := hw
      rw [hD.injOn (sphere_subset_closedBall hc) (ball_subset_closedBall hc') (ec.trans ec'.symm)]
        at hc
      exact (mem_ball_zero_iff.1 hc').ne (mem_sphere_zero_iff_norm.1 hc)
    refine ((convex_ball (0 : ℂ) 1).isPreconnected.image _
      (hD.continuousOn.mono ball_subset_closedBall)).image _ h.1.continuous.continuousOn
      |>.subset_left_of_subset_union hIo hEo hdis hsub ?_
    obtain ⟨W, -, -, hWV, -, -, hcl, -⟩ := hsflat.exists_sides (hs0 _ hxC)
      (inter_mem (hsI _ hxC) (h.1.continuous.continuousAt (hsI _ (hCh.subset
        (mem_image_of_mem _ hxC)))))
    obtain ⟨w, hwW, hw0⟩ := closure_nonempty_iff.1 ⟨_, hcl⟩
    exact ⟨h.1 w, ⟨mem_image_of_mem _ ((hWV hwW).1 hw0),
      (hWV hwW).2 (show s (h.1 w) < 0 by rwa [hsh])⟩⟩
  have hcl : closure I ⊆ D '' closedBall 0 1 :=
    closure_minimal (image_mono ball_subset_closedBall) hD.isCompact_image.isClosed
  have hmaps : MapsTo h.1 (D '' closedBall 0 1) (D '' closedBall 0 1) := by
    rintro _ ⟨z, hz, rfl⟩
    exact hcl (closure_mono hhI (image_closure_subset_closure_image h.1.continuous
      (mem_image_of_mem _ (hD.mem_closure_image_ball (mem_closedBall_zero_iff.1 hz)))))
  obtain ⟨z, hz, hfix⟩ := exists_fixedPoint_closedBall
    (F := fun z => invFunOn D (closedBall 0 1) (h.1 (D z)))
    ((continuousOn_invFunOn (isCompact_closedBall _ _) hD.continuousOn hD.injOn).comp
      (h.1.continuous.comp_continuousOn hD.continuousOn) fun z hz =>
        hmaps (mem_image_of_mem D hz))
    fun z hz => invFunOn_mem (hmaps (mem_image_of_mem D hz))
  exact hfree (D z) ((invFunOn_eq (hmaps (mem_image_of_mem D hz))).symm.trans (congrArg D hfix))

/-- A point of a noncompact component of a space with arcs lies in one arc with any other. -/
private theorem exists_arc_pair {Z : Type*} [TopologicalSpace Z] [T2Space Z] (hZ : HasArcs Z)
    {x : Z} (hnc : ¬ IsCompact (connectedComponent x)) {y : Z} (hy : y ∈ connectedComponent x) :
    ∃ G : ℝ → Z, IsOpenEmbedding G ∧ x ∈ range G ∧ y ∈ range G := by
  have := hZ.locallyConnectedSpace
  set S := {w : Z | ∃ G : ℝ → Z, IsOpenEmbedding G ∧ x ∈ range G ∧ w ∈ range G}
  refine (show connectedComponent x ⊆ S from ?_) hy
  have hSo : IsOpen S := isOpen_iff_forall_mem_open.2 fun w ⟨G, hG, hxG, hwG⟩ =>
    ⟨range G, fun v hv => ⟨G, hG, hxG, hv⟩, hG.isOpen_range, hwG⟩
  have hSc : IsClosed S := isClosed_of_closure_subset fun w hw => by
    obtain ⟨g, hg, tw, rfl⟩ := hZ w
    obtain ⟨v, hvr, G, hG, hxG, hvG⟩ := mem_closure_iff_nhds.1 hw _
      (hg.isOpen_range.mem_nhds ⟨tw, rfl⟩)
    obtain ⟨tx, htx⟩ := hxG
    obtain ⟨tv, htv⟩ := hvG
    obtain ⟨sv, hsv⟩ := hvr
    obtain ⟨G', hG', hsub⟩ := hZ.exists_arc_superset_of_isCompact
      (K := G '' uIcc tx tv ∪ g '' uIcc sv tw)
      ((isCompact_uIcc.image hG.continuous).union (isCompact_uIcc.image hg.continuous))
      (IsPreconnected.union' ⟨v, ⟨tv, right_mem_uIcc, htv⟩, ⟨sv, left_mem_uIcc, hsv⟩⟩
        (isPreconnected_Icc.image _ hG.continuous.continuousOn)
        (isPreconnected_Icc.image _ hg.continuous.continuousOn))
      (.inl ⟨tx, left_mem_uIcc, htx⟩) hnc
    exact ⟨G', hG', hsub (.inl ⟨tx, left_mem_uIcc, htx⟩), hsub (.inr ⟨tw, right_mem_uIcc, rfl⟩)⟩
  obtain ⟨g, hg, hxg⟩ := hZ x
  exact IsClopen.connectedComponent_subset ⟨hSc, hSo⟩ ⟨g, hg, hxg, hxg⟩

omit [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- An arc parametrised from one of its points to another. -/
private theorem exists_affine {G : ℝ → q ⁻¹' {0}} (hG : IsOpenEmbedding G) (α β : ℝ)
    (hne : α ≠ β) : ContinuousOn (fun t : ℝ => (G (α + t * (β - α)) : X)) (Icc 0 1) ∧
      InjOn (fun t : ℝ => (G (α + t * (β - α)) : X)) (Icc 0 1) := by
  refine ⟨(continuous_subtype_val.comp (hG.continuous.comp (by fun_prop))).continuousOn,
    fun s _ t _ e => ?_⟩
  have h := hG.injective (Subtype.ext e)
  exact mul_right_cancel₀ (sub_ne_zero.2 hne.symm) (add_left_cancel h)

/-- A return in a simply connected covering to a component of flat zeros gives a bigon, in the
case in which the function is positive along the way. -/
private theorem hasBigon_of_positive_return [T2Space U] (hU : HasPlaneCharts U)
    (hX : HasPlaneCharts X) {p : X → U} (hp : IsCoveringMap p) {Q : U → ℝ} (hQ : Continuous Q)
    (hflat : IsFlatZero Q) {a : ℝ → X} (ha : ContinuousOn a (Icc 0 1))
    (hai : InjOn (p ∘ a) (Icc 0 1)) (h0 : Q (p (a 0)) = 0)
    (hmem : a 1 ∈ connectedComponentIn ((Q ∘ p) ⁻¹' {0}) (a 0))
    (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < Q (p (a t))) :
    HasBigon univ ((p ∘ a) '' Icc 0 1) (Q ⁻¹' {0}) := by
  classical
  set q : X → ℝ := Q ∘ p
  have hqc : Continuous q := hQ.comp hp.continuous
  have hqf : IsFlatZero q := hflat.comp_isLocalHomeomorph hp.isLocalHomeomorph
  set Z := q ⁻¹' {0}
  have hx : a 0 ∈ Z := h0
  rw [connectedComponentIn_eq_image hx] at hmem
  obtain ⟨⟨z₁, hz₁⟩, hz₁κ, rfl : z₁ = a 1⟩ := hmem
  set κ := connectedComponent (⟨a 0, hx⟩ : Z)
  have hends : a 0 ≠ a 1 := fun e => zero_ne_one (α := ℝ)
    (hai (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) (congrArg p e))
  -- an arc in the component that projects injectively gives the bigon
  have finish : ∀ b : ℝ → X, ContinuousOn b (Icc 0 1) → MapsTo b (Icc 0 1) Z →
      InjOn (p ∘ b) (Icc 0 1) → a 0 = b 0 → a 1 = b 1 →
      HasBigon univ ((p ∘ a) '' Icc 0 1) (Q ⁻¹' {0}) := fun b hb hbZ hbi e0 e1 => by
    have hab : ∀ t ∈ Ioo (0 : ℝ) 1, p (a t) ∉ (p ∘ b) '' Icc 0 1 := fun t ht ⟨s, hs, e⟩ =>
      (hpos t ht).ne' ((congrArg Q e).symm.trans (hbZ hs))
    obtain ⟨G, hG, hGs⟩ := exists_isDiscMap_of_arcs hU hp.continuous ha hb e0 e1 hai hbi hab
    obtain ⟨g, hg, -⟩ := exists_isBigon_of_arcs hG (hp.continuous.comp_continuousOn ha)
      (hp.continuous.comp_continuousOn hb) hai hbi (congrArg p e0) (congrArg p e1) hab hGs.symm
    exact ⟨g, hg.mono subset_rfl (by rintro _ ⟨s, hs, rfl⟩; exact hbZ hs), mapsTo_univ _ _⟩
  have hA := hqf.hasArcs
  by_cases hcpt : IsCompact κ
  · -- a circle
    have hinj := injOn_of_isCompact_component hX hqc hqf hp
      (fun x y e => congrArg Q e) h0 hcpt
    have hCspace : CompactSpace κ := isCompact_iff_compactSpace.1 hcpt
    have : ConnectedSpace κ := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    have := hA.locallyConnectedSpace
    have hκA : HasArcs κ := fun z => by
      obtain ⟨g, hg, t₀, ht₀⟩ := hA z.1
      have hm : ∀ t, g t ∈ κ := fun t => by
        rw [show κ = connectedComponent z.1 from connectedComponent_eq z.2]
        exact (isPreconnected_range hg.continuous).subset_connectedComponent ⟨t₀, ht₀⟩ ⟨t, rfl⟩
      exact ⟨fun t => ⟨g t, hm t⟩, IsOpenEmbedding.of_comp (fun t => (⟨g t, hm t⟩ : κ))
        isOpen_connectedComponent.isOpenEmbedding_subtypeVal hg, t₀, Subtype.ext ht₀⟩
    obtain ⟨e⟩ := hκA.nonempty_homeomorph_circle
    set c₀ : κ := ⟨⟨a 0, hx⟩, mem_connectedComponent⟩
    set c₁ : κ := ⟨⟨a 1, hz₁⟩, hz₁κ⟩
    obtain ⟨s₀, hs₀, he₀⟩ := exists_exp_pi_mul_eq (e c₀)
    obtain ⟨s₁, hs₁, he₁⟩ := exists_exp_pi_mul_eq (e c₁)
    have hs01 : s₀ ≠ s₁ := fun h => hends (by
      have : c₀ = c₁ := e.injective (by rw [← he₀, ← he₁, h])
      exact congrArg (fun c : κ => ((c : Z) : X)) this)
    refine finish (fun t => ((e.symm (Circle.exp (π * (s₀ + t * (s₁ - s₀)))) : κ) : Z))
      (by fun_prop) (fun t _ => Subtype.coe_prop _) (fun u hu v hv h => ?_)
      (by simp [he₀, c₀]) (by simp [he₁, c₁])
    have h' := e.symm.injective (Subtype.ext (Subtype.ext
      (hinj (mem_image_of_mem _ (Subtype.coe_prop _)) (mem_image_of_mem _ (Subtype.coe_prop _)) h)))
    rw [Circle.exp_eq_exp] at h'
    obtain ⟨m, hm⟩ := h'
    have hd : (u - v) * (s₁ - s₀) = 2 * m := by
      have := Real.pi_pos
      nlinarith
    have h1 : |u - v| ≤ 1 := abs_le.2 ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
    have h2 : |s₁ - s₀| < 2 :=
      abs_lt.2 ⟨by linarith [hs₀.2, hs₁.1], by linarith [hs₀.1, hs₁.2]⟩
    have h3 : |(2 : ℝ) * m| < 2 := by
      rw [← hd, abs_mul]
      nlinarith [abs_nonneg (u - v), abs_nonneg (s₁ - s₀)]
    have hm0 : m = 0 := by
      have h4 : |(2 * m : ℤ)| < 2 := by exact_mod_cast h3
      have := abs_lt.1 h4
      omega
    rw [hm0, Int.cast_zero, mul_zero, mul_eq_zero] at hd
    exact sub_eq_zero.1 (hd.resolve_right (sub_ne_zero.2 hs01.symm))
  -- a line
  obtain ⟨G, hG, ⟨α, hα⟩, ⟨β, hβ⟩⟩ := exists_arc_pair hA hcpt hz₁κ
  have hαβ : α ≠ β := fun e => hends (by rw [← e, hα] at hβ; exact congrArg Subtype.val hβ)
  obtain ⟨hbc, hbi⟩ := exists_affine hG α β hαβ
  by_cases hinj : InjOn (p ∘ fun t : ℝ => (G (α + t * (β - α)) : X)) (Icc 0 1)
  · exact finish _ hbc (fun t _ => (G _).2) hinj (by simp [hα]) (by simp [hβ])
  simp only [InjOn, not_forall] at hinj
  obtain ⟨v₁, hv₁, v₂, hv₂, hv, hvne⟩ := hinj
  exfalso
  obtain ⟨h, hh⟩ := exists_deckTransformation_apply_eq hp hv.symm
  set u₁ := α + v₁ * (β - α)
  set u₂ := α + v₂ * (β - α)
  have hune : u₁ ≠ u₂ := fun e =>
    hvne (mul_right_cancel₀ (sub_ne_zero.2 hαβ.symm) (add_left_cancel e))
  have hu : ∀ v ∈ Icc (0 : ℝ) 1, α + v * (β - α) ∈ uIcc α β := fun v hv => by
    rcases le_total α β with h' | h'
    · rw [uIcc_of_le h']
      constructor <;> nlinarith [hv.1, hv.2]
    · rw [uIcc_of_ge h']
      constructor <;> nlinarith [hv.1, hv.2]
  have hhG : h.1 (G u₁ : X) = G u₂ := hh
  have hfree : ∀ z, h.1 z ≠ z := fun z hz => hune (hG.injective (Subtype.ext (by
    rw [← hhG]
    exact (congrFun (hp.eq_of_comp_eq h.1.continuous continuous_id (funext fun w => h.2 w) z hz)
      (G u₁ : X)).symm)))
  have hhq : ∀ z, q (h.1 z) = q z := fun z => congrArg Q (h.2 z)
  let hZh : Z → Z := fun z => ⟨h.1 z, (hhq z).trans z.2⟩
  let hZs : Z → Z := fun z => ⟨h.1.symm z, by
    show q (h.1.symm z) = 0
    rw [← hhq, h.1.apply_symm_apply]
    exact z.2⟩
  have hcont : Continuous hZh := (h.1.continuous.comp continuous_subtype_val).subtype_mk _
  have hconts : Continuous hZs := (h.1.symm.continuous.comp continuous_subtype_val).subtype_mk _
  set K₁ := G '' uIcc α β
  have hK₁ : IsPreconnected K₁ := isPreconnected_Icc.image _ hG.continuous.continuousOn
  have hu₁ : G u₁ ∈ K₁ := mem_image_of_mem _ (hu _ hv₁)
  have hu₂ : G u₂ ∈ K₁ := mem_image_of_mem _ (hu _ hv₂)
  have hmid : G u₁ ∈ hZs '' K₁ := ⟨G u₂, hu₂, Subtype.ext (by
    show h.1.symm (G u₂ : X) = G u₁
    rw [← hhG, h.1.symm_apply_apply])⟩
  obtain ⟨G', hG', hsub⟩ := hA.exists_arc_superset_of_isCompact
    (K := hZs '' K₁ ∪ (K₁ ∪ hZh '' K₁))
    (((isCompact_uIcc.image hG.continuous).image hconts).union
      ((isCompact_uIcc.image hG.continuous).union
        ((isCompact_uIcc.image hG.continuous).image hcont)))
    ((hK₁.image _ hconts.continuousOn).union (G u₁) hmid (.inl hu₁)
      (hK₁.union (G u₂) hu₂ ⟨G u₁, hu₁, Subtype.ext hhG⟩ (hK₁.image _ hcont.continuousOn)))
    (x := G α) (.inr (.inl (mem_image_of_mem _ left_mem_uIcc)))
    (by rwa [hα])
  set e' := hG'.toOpenPartialHomeomorph G'
  have he't : e'.target = range G' := by simp [e']
  set ψ₀ : Z → ℝ := fun z => e'.symm z
  have hψ₀ : ∀ z ∈ range G', G' (ψ₀ z) = z := fun z hz => e'.right_inv (he't ▸ hz)
  have hψ₀c : ContinuousOn ψ₀ (range G') := he't ▸ e'.continuousOn_symm
  have hmapsG : MapsTo G (uIcc α β) (range G') := fun u hu =>
    hsub (.inr (.inl (mem_image_of_mem _ hu)))
  -- the sign with which the second arc runs along the first
  obtain ⟨ε, hε, hmono⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (ε * ψ₀ (G α) < ε * ψ₀ (G β)) := by
    have hne : ψ₀ (G α) ≠ ψ₀ (G β) := fun e => hαβ (hG.injective (by
      rw [← hψ₀ _ (hmapsG left_mem_uIcc), e, hψ₀ _ (hmapsG right_mem_uIcc)]))
    rcases hne.lt_or_gt with h' | h'
    · exact ⟨1, .inl rfl, by linarith⟩
    · exact ⟨-1, .inr rfl, by linarith⟩
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  set H : ℝ → Z := fun t => G' (ε * t)
  set ψ : Z → ℝ := fun z => ε * ψ₀ z
  have hHψ : ∀ z ∈ range G', H (ψ z) = z := fun z hz => by
    simp only [H, ψ, ← mul_assoc, hε2, one_mul]
    exact hψ₀ z hz
  have hψH : ∀ t, ψ (H t) = t := fun t => by
    simp only [H, ψ, ψ₀]
    rw [show e'.symm (G' (ε * t)) = ε * t from e'.left_inv (by simp [e']), ← mul_assoc, hε2,
      one_mul]
  have hHc : Continuous H := hG'.continuous.comp (continuous_const.mul continuous_id)
  have hψc : ContinuousOn ψ (range G') := continuousOn_const.mul hψ₀c
  set A := ψ (G α)
  set B := ψ (G β)
  have hAB : A < B := hmono
  have hψi : InjOn (ψ ∘ G) (uIcc α β) := fun u hu v hv e => hG.injective (by
    rw [← hHψ _ (hmapsG hu), show ψ (G u) = ψ (G v) from e, hHψ _ (hmapsG hv)])
  have hψGc : ContinuousOn (ψ ∘ G) (uIcc α β) :=
    hψc.comp hG.continuous.continuousOn hmapsG
  have himage : (ψ ∘ G) '' uIcc α β = Icc A B := by
    refine Subset.antisymm ?_ (by
      have h' := (isPreconnected_Icc.image _ hψGc).Icc_subset
        (mem_image_of_mem _ left_mem_uIcc) (mem_image_of_mem _ right_mem_uIcc)
      exact h')
    rintro _ ⟨u, hu', rfl⟩
    rcases le_total α β with h' | h'
    · rw [uIcc_of_le h'] at hu' hψi hψGc
      have hm : StrictMonoOn (ψ ∘ G) (Icc α β) := (hψGc.strictMonoOn_of_injOn_Icc h' hAB.le hψi)
      exact ⟨hm.monotoneOn (left_mem_Icc.2 h') hu' hu'.1,
        hm.monotoneOn hu' (right_mem_Icc.2 h') hu'.2⟩
    · rw [uIcc_of_ge h'] at hu' hψi hψGc
      have hm : StrictAntiOn (ψ ∘ G) (Icc β α) := (hψGc.strictAntiOn_of_injOn_Icc h' hAB.le hψi)
      exact ⟨hm.antitoneOn hu' (right_mem_Icc.2 h') hu'.2,
        hm.antitoneOn (left_mem_Icc.2 h') hu' hu'.1⟩
  have hH₁ : ∀ t ∈ Icc A B, H t ∈ K₁ := fun t ht => by
    obtain ⟨u, hu', rfl⟩ := himage.symm.subset ht
    rw [comp_apply, hHψ _ (hmapsG hu')]
    exact mem_image_of_mem _ hu'
  have hψmem : ∀ z ∈ K₁, ψ z ∈ Icc A B := by
    rintro _ ⟨u, hu', rfl⟩
    exact himage.subset ⟨u, hu', rfl⟩
  -- the translation read on the arc
  set φ : ℝ → ℝ := fun t => ψ (hZh (H t))
  have hφmaps : MapsTo (fun t => hZh (H t)) (Icc A B) (range G') := fun t ht =>
    hsub (.inr (.inr (mem_image_of_mem _ (hH₁ t ht))))
  have hφc : ContinuousOn φ (Icc A B) := hψc.comp (hcont.comp hHc).continuousOn hφmaps
  have hHφ : ∀ t ∈ Icc A B, H (φ t) = hZh (H t) := fun t ht => hHψ _ (hφmaps ht)
  have hφne : ∀ t ∈ Icc A B, φ t ≠ t := fun t ht e => hfree (H t : X) (by
    have := hHφ t ht
    rw [e] at this
    exact (congrArg Subtype.val this).symm)
  have hφi : InjOn φ (Icc A B) := fun s hs t ht e => by
    have h' : hZh (H s) = hZh (H t) := by rw [← hHφ s hs, e, hHφ t ht]
    have h'' : H s = H t := Subtype.ext (h.1.injective (congrArg Subtype.val h'))
    rw [← hψH s, h'', hψH]
  set w₁ := ψ (G u₁)
  set w₂ := ψ (G u₂)
  have hw₁ : w₁ ∈ Icc A B := hψmem _ hu₁
  have hw₂ : w₂ ∈ Icc A B := hψmem _ hu₂
  have hφw : φ w₁ = w₂ := by
    simp only [φ, w₁]
    rw [hHψ _ (hmapsG (hu _ hv₁)), show hZh (G u₁) = G u₂ from Subtype.ext hhG]
  have hHA : (H A : X) = a 0 :=
    congrArg Subtype.val ((hHψ _ (hmapsG left_mem_uIcc)).trans hα)
  have hHB : (H B : X) = a 1 :=
    congrArg Subtype.val ((hHψ _ (hmapsG right_mem_uIcc)).trans hβ)
  -- no return can be translated along the component
  have key : ∀ (F : ℝ → ℝ) (g : X ≃ₜ X), ContinuousOn F (Icc A B) → InjOn F (Icc A B) →
      (∀ t ∈ Icc A B, F t ≠ t) → (∃ w ∈ Icc A B, F w ∈ Icc A B ∧ w < F w) →
      (∀ t ∈ Icc A B, g (H t : X) = H (F t)) → (∀ z, q (g z) = q z) →
      (∀ z, p (g z) = p z) → False := by
    intro F g hFc hFi hFne ⟨w, hw, hFw, hwlt⟩ hgF hgq hgp
    have hgt : ∀ t ∈ Icc A B, t < F t := fun t ht => by
      by_contra hle
      obtain ⟨s, hs, he⟩ := (isPreconnected_uIcc (a := t) (b := w)).intermediate_value₂
        left_mem_uIcc right_mem_uIcc (hFc.mono (uIcc_subset_Icc ht hw))
        (continuousOn_id' _) (not_lt.1 hle) hwlt.le
      exact hFne s (uIcc_subset_Icc ht hw hs) he
    have hAI : A ∈ Icc A B := left_mem_Icc.2 hAB.le
    have hBI : B ∈ Icc A B := right_mem_Icc.2 hAB.le
    have hm : StrictMonoOn F (Icc A B) := by
      rcases hFc.strictMonoOn_of_injOn_Icc' hAB.le hFi with hm | hm
      · exact hm
      · exfalso
        linarith [hm.antitoneOn hw hBI hw.2, hgt B hBI, hFw.2]
    have hFA : A < F A := hgt A hAI
    have hFAB : F A < B := by
      refine lt_of_le_of_ne ((hm.monotoneOn hAI hw hw.1).trans hFw.2) fun e => ?_
      have h1 := hgp (H A : X)
      rw [hgF A hAI, e] at h1
      rw [hHA, hHB] at h1
      exact zero_ne_one (α := ℝ)
        (hai (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h1.symm)
    have hFB : B < F B := hgt B hBI
    set b : ℝ → X := fun t => (H (A + t * (B - A)) : X)
    have hbi : InjOn b (Icc 0 1) := fun s _ t _ e => by
      have e' := congrArg ψ (Subtype.ext e : H (A + s * (B - A)) = H (A + t * (B - A)))
      rw [hψH, hψH] at e'
      exact mul_right_cancel₀ (sub_ne_zero.2 hAB.ne') (add_left_cancel e')
    have hab : ∀ t ∈ Ioo (0 : ℝ) 1, id (a t) ∉ (id ∘ b) '' Icc 0 1 := fun t ht ⟨s, _, e⟩ =>
      (hpos t ht).ne' ((congrArg q e).symm.trans (H _).2)
    obtain ⟨D, hD, hDs⟩ := exists_isDiscMap_of_arcs (f := id) hX continuous_id ha
      (show ContinuousOn b (Icc 0 1) from
        (continuous_subtype_val.comp (hHc.comp (by fun_prop))).continuousOn) (by simp [b, hHA])
      (by simp [b, hHB]) (fun s hs t ht e => hai hs ht (congrArg p e)) hbi hab
    rw [id_comp, id_comp] at hDs
    obtain ⟨hIo, hEo, hdis, hcov⟩ := disc_sides hX hD
    set C := D '' sphere 0 1
    set I := D '' ball 0 1
    have hCq : ∀ y ∈ C, 0 ≤ q y := by
      rw [show C = _ from hDs]
      rintro y (⟨t, ht, rfl⟩ | ⟨t, -, rfl⟩)
      · rcases eq_or_ne t 0 with rfl | h1
        · exact h0.ge
        rcases eq_or_ne t 1 with rfl | h2
        · exact (show q (a 1) = 0 from hz₁).ge
        exact (hpos t ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), lt_of_le_of_ne ht.2 h2⟩).le
      · exact (H _).2.ge
    set M : Set X := Subtype.val '' κ
    have hMc : IsPreconnected M :=
      isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    have hM0 : ∀ z ∈ M, q z = 0 := fun z ⟨w, _, e⟩ => e ▸ w.2
    have hout : ¬ M ⊆ D '' closedBall 0 1 := fun hsub => hcpt (by
      have h1 : IsCompact (Subtype.val ⁻¹' (D '' closedBall 0 1) : Set Z) :=
        (IsClosedEmbedding.subtypeVal (isClosed_singleton.preimage hqc)).isCompact_preimage
          hD.isCompact_image
      exact h1.of_isClosed_subset isClosed_connectedComponent fun z hz =>
        hsub (mem_image_of_mem _ hz))
    have hneg : ∀ z ∈ M, ∀ᶠ y in 𝓝 z, q y < 0 → y ∈ (D '' closedBall 0 1)ᶜ := by
      refine (side_dichotomy hqf hIo hEo hdis hcov hCq hMc hM0).resolve_left fun hI => ?_
      obtain ⟨z, hzM, hzD⟩ := not_subset.1 hout
      obtain ⟨W, -, -, hWV, -, -, hcl, -⟩ := hqf.exists_sides (hM0 z hzM)
        (inter_mem (hEo.mem_nhds hzD) (hI z hzM))
      obtain ⟨y, hy, hy0⟩ := closure_nonempty_iff.1 ⟨z, hcl⟩
      exact disjoint_left.1 hdis ((hWV hy).2 hy0) (hWV hy).1
    have hHM : ∀ t, (H t : X) ∈ M := fun t => mem_image_of_mem _
      ((isPreconnected_range hHc).subset_connectedComponent (show (⟨a 0, hx⟩ : Z) ∈ range H from
        ⟨A, Subtype.ext hHA⟩) (mem_range_self t))
    -- inside the disc near the translated start
    set z : X := (H (F A) : X)
    obtain ⟨O, hO, hOimg⟩ := isOpen_induced_iff.1
      ((show IsOpenEmbedding H from hG'.comp (Homeomorph.mulLeft₀ ε
        (by rcases hε with rfl | rfl <;> norm_num)).isOpenEmbedding).isOpenMap _
          (isOpen_Ioo (a := A) (b := B)))
    have hza : z ∉ a '' Icc 0 1 := by
      rintro ⟨t, ht, e⟩
      have hzero : q (a t) = 0 := by rw [e]; exact (H _).2
      rcases eq_or_ne t 0 with rfl | h1
      · exact hFA.ne ((hψH A).symm.trans ((congrArg ψ (Subtype.ext (hHA.trans e))).trans (hψH _)))
      rcases eq_or_ne t 1 with rfl | h2
      · exact hFAB.ne ((hψH _).symm.trans
          ((congrArg ψ (Subtype.ext (e.symm.trans hHB.symm))).trans (hψH B)))
      exact (hpos t ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), lt_of_le_of_ne ht.2 h2⟩).ne' hzero
    have hzC : z ∈ C := hDs.symm.subset (.inr ⟨(F A - A) / (B - A),
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one₀ (by linarith)).2 (by linarith)⟩,
      by show (H (A + _ * (B - A)) : X) = _; rw [div_mul_cancel₀ _ (sub_ne_zero.2 hAB.ne'),
        add_sub_cancel]⟩)
    obtain ⟨W, hWo, hzW, hWV, -, hWp, -, hclp⟩ := hqf.exists_sides (H (F A)).2
      (inter_mem (inter_mem ((isCompact_Icc.image_of_continuousOn ha).isClosed.isOpen_compl.mem_nhds
        hza) (hO.mem_nhds (show H (F A) ∈ Subtype.val ⁻¹' O from
          hOimg ▸ mem_image_of_mem H ⟨hFA, hFAB⟩))) (hneg z (hHM _)))
    have hnotC : ∀ y ∈ I, y ∉ C := fun y ⟨c, hc, ec⟩ ⟨c', hc', ec'⟩ => by
      rw [hD.injOn (sphere_subset_closedBall hc') (ball_subset_closedBall hc) (ec'.trans ec.symm)]
        at hc'
      exact (mem_ball_zero_iff.1 hc).ne (mem_sphere_zero_iff_norm.1 hc')
    have hWI : W ∩ {y | 0 < q y} ⊆ I := by
      have hsub : W ∩ {y | 0 < q y} ⊆ I ∪ (D '' closedBall 0 1)ᶜ := fun y hy => hcov fun hyC => by
        rcases hDs.subset hyC with hyA | ⟨t, -, e⟩
        · exact (hWV hy.1).1.1 hyA
        · exact (show 0 < q y from hy.2).ne' (by rw [← e]; exact (H _).2)
      refine hWp.subset_left_of_subset_union hIo hEo hdis hsub ?_
      have hzI : z ∈ closure I := by
        obtain ⟨c, hc, ec⟩ := hzC
        exact ec ▸ hD.mem_closure_image_ball (mem_sphere_zero_iff_norm.1 hc).le
      obtain ⟨y, hyW, hyI⟩ := mem_closure_iff.1 hzI W hWo hzW
      refine ⟨y, ⟨hyW, ?_⟩, hyI⟩
      rcases lt_trichotomy (q y) 0 with hy | hy | hy
      · exact absurd ((hWV hyW).2 hy) fun h' => h' (image_mono ball_subset_closedBall hyI)
      · exfalso
        have hmem : (⟨y, hy⟩ : Z) ∈ H '' Ioo A B := hOimg ▸ (hWV hyW).1.2
        obtain ⟨t, ht, et⟩ := hmem
        refine hnotC y hyI (hDs.symm.subset (.inr ⟨(t - A) / (B - A),
          ⟨div_nonneg (by linarith [ht.1]) (by linarith),
            (div_le_one₀ (by linarith)).2 (by linarith [ht.2])⟩, ?_⟩))
        show (H (A + _ * (B - A)) : X) = _
        rw [div_mul_cancel₀ _ (sub_ne_zero.2 hAB.ne'), add_sub_cancel, et]
      · exact hy
    -- the translated arc is inside
    have hga : ∀ t ∈ Ioo (0 : ℝ) 1, g (a t) ∈ I ∪ (D '' closedBall 0 1)ᶜ := fun t ht =>
      hcov fun hC' => by
        have hpos' : 0 < q (g (a t)) := by rw [hgq]; exact hpos t ht
        rcases hDs.subset hC' with ⟨s, hs, e⟩ | ⟨s, -, e⟩
        · have hst : s = t := hai hs (Ioo_subset_Icc_self ht) ((congrArg p e).trans (hgp _))
          subst hst
          have hid := hp.eq_of_comp_eq g.continuous continuous_id (funext hgp) (a s) e.symm
          exact hFne A hAI ((hψH (F A)).symm.trans ((congrArg ψ
            (Subtype.ext ((hgF A hAI).symm.trans (congrFun hid (H A : X))))).trans (hψH A)))
        · exact hpos'.ne' (e ▸ (H _).2)
    have hgI : (fun t => g (a t)) '' Ioo 0 1 ⊆ I := by
      refine (isPreconnected_Ioo.image _ (g.continuous.comp_continuousOn
        (ha.mono Ioo_subset_Icc_self))).subset_left_of_subset_union hIo hEo hdis
        (by rintro _ ⟨t, ht, rfl⟩; exact hga t ht) ?_
      have htend : Tendsto (fun t => g (a t)) (𝓝[>] 0) (𝓝 z) := by
        have h1 : ContinuousWithinAt (fun t => g (a t)) (Ioi 0) 0 :=
          ((g.continuous.comp_continuousOn ha) 0
            (left_mem_Icc.2 zero_le_one)).mono_of_mem_nhdsWithin
            (Icc_mem_nhdsGT_of_mem ⟨le_rfl, zero_lt_one⟩)
        have h2 := h1.tendsto
        rwa [show g (a 0) = z by rw [← hHA, hgF A hAI]] at h2
      obtain ⟨t, htW, ht⟩ := ((htend.eventually (hWo.mem_nhds hzW)).and
        (Ioo_mem_nhdsGT zero_lt_one)).exists
      exact ⟨g (a t), mem_image_of_mem _ ht,
        hWI ⟨htW, show 0 < q (g (a t)) by rw [hgq]; exact hpos t ht⟩⟩
    have hga1 : g (a 1) ∈ closure I := by
      refine closure_mono hgI (ContinuousWithinAt.mem_closure_image
        ((g.continuous.comp_continuousOn ha 1 (right_mem_Icc.2 zero_le_one)).mono
          Ioo_subset_Icc_self) ?_)
      rw [closure_Ioo zero_ne_one]
      exact right_mem_Icc.2 zero_le_one
    rw [← hHB, hgF B hBI] at hga1
    have hnC : (H (F B) : X) ∉ C := fun hC' => by
      rcases hDs.subset hC' with ⟨s, hs, e⟩ | ⟨s, hs, e⟩
      · have hzero : q (a s) = 0 := by rw [e]; exact (H _).2
        rcases eq_or_ne s 0 with rfl | h1
        · have h' := congrArg ψ (Subtype.ext (hHA.trans e) : H A = H (F B))
          rw [hψH, hψH] at h'
          linarith
        rcases eq_or_ne s 1 with rfl | h2
        · have h' := congrArg ψ (Subtype.ext (hHB.trans e) : H B = H (F B))
          rw [hψH, hψH] at h'
          linarith
        exact (hpos s ⟨lt_of_le_of_ne hs.1 (Ne.symm h1), lt_of_le_of_ne hs.2 h2⟩).ne' hzero
      · have h' := congrArg ψ (Subtype.ext e : H (A + s * (B - A)) = H (F B))
        rw [hψH, hψH] at h'
        nlinarith [hs.2]
    have hI' : (H (F B) : X) ∈ I := (hcov hnC).resolve_right fun h' =>
      h' ((closure_minimal (image_mono ball_subset_closedBall) hD.isCompact_image.isClosed) hga1)
    obtain ⟨W', -, -, hW'V, -, -, hcl', -⟩ := hqf.exists_sides (H (F B)).2
      (inter_mem (hIo.mem_nhds hI') (hneg _ (hHM _)))
    obtain ⟨y, hy, hy0⟩ := closure_nonempty_iff.1 ⟨_, hcl'⟩
    exact (hW'V hy).2 hy0 (image_mono ball_subset_closedBall (hW'V hy).1)
  rcases lt_or_gt_of_ne (show w₁ ≠ w₂ from fun e => hφne _ hw₁ (hφw.trans e.symm)) with hlt | hgt
  · exact key φ h.1 hφc hφi hφne ⟨w₁, hw₁, hφw ▸ hw₂, hφw ▸ hlt⟩
      (fun t ht => (congrArg Subtype.val (hHφ t ht)).symm) hhq fun z => h.2 z
  · set φs : ℝ → ℝ := fun t => ψ (hZs (H t))
    have hmaps : MapsTo (fun t => hZs (H t)) (Icc A B) (range G') := fun t ht =>
      hsub (.inl (mem_image_of_mem _ (hH₁ t ht)))
    have hHφs : ∀ t ∈ Icc A B, H (φs t) = hZs (H t) := fun t ht => hHψ _ (hmaps ht)
    have hsp : ∀ z, p (h.1.symm z) = p z := fun z => by
      rw [← h.2 (h.1.symm z), h.1.apply_symm_apply]
    refine key φs h.1.symm (hψc.comp (hconts.comp hHc).continuousOn hmaps) ?_ ?_
      ⟨w₂, hw₂, ?_, ?_⟩ (fun t ht => (congrArg Subtype.val (hHφs t ht)).symm)
      (fun z => congrArg Q (hsp z)) hsp
    · intro s hs t ht e
      have h' : hZs (H s) = hZs (H t) := by rw [← hHφs s hs, e, hHφs t ht]
      rw [← hψH s, (Subtype.ext (h.1.symm.injective (congrArg Subtype.val h')) : H s = H t), hψH]
    · intro t ht e
      have h' := congrArg Subtype.val (hHφs t ht)
      rw [e] at h'
      exact hfree (h.1.symm (H t : X)) (by rw [h.1.apply_symm_apply]; exact h')
    all_goals
      have hw : φs w₂ = w₁ := by
        simp only [φs, w₂]
        rw [hHψ _ (hmapsG (hu _ hv₂)), show hZs (G u₂) = G u₁ from Subtype.ext (by
          show h.1.symm (G u₂ : X) = G u₁
          rw [← hhG, h.1.symm_apply_apply])]
      rw [hw]
    exacts [hw₁, hgt]

omit [T2Space X] in
/-- In a simply connected covering of a surface, an arc that leaves a component of flat zeros,
returns to it without meeting the zeros on the way and projects injectively gives a bigon. -/
theorem exists_hasBigon_of_return [T2Space U] (hU : HasPlaneCharts U) {p : X → U}
    (hp : IsCoveringMap p) {Q : U → ℝ} (hQ : Continuous Q) (hflat : IsFlatZero Q) {a : ℝ → X}
    (ha : ContinuousOn a (Icc 0 1)) (hai : InjOn (p ∘ a) (Icc 0 1)) (h0 : Q (p (a 0)) = 0)
    (hmem : a 1 ∈ connectedComponentIn ((Q ∘ p) ⁻¹' {0}) (a 0))
    (hne : ∀ t ∈ Ioo (0 : ℝ) 1, Q (p (a t)) ≠ 0) :
    HasBigon univ ((p ∘ a) '' Icc 0 1) (Q ⁻¹' {0}) := by
  have := t2Space_of_isCoveringMap hp
  have hX : HasPlaneCharts X := fun x => by
    obtain ⟨φ, hφx, rfl⟩ := hp.isLocalHomeomorph x
    obtain ⟨e, he⟩ := hU (φ x)
    exact ⟨φ.trans e, hφx, he⟩
  have hc : ContinuousOn (fun t => Q (p (a t))) (Ioo 0 1) :=
    (hQ.comp hp.continuous).comp_continuousOn (ha.mono Ioo_subset_Icc_self)
  by_cases hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < Q (p (a t))
  · exact hasBigon_of_positive_return hU hX hp hQ hflat ha hai h0 hmem hpos
  push Not at hpos
  obtain ⟨t₀, ht₀, hle⟩ := hpos
  have hneg : ∀ t ∈ Ioo (0 : ℝ) 1, Q (p (a t)) < 0 := fun t ht => by
    by_contra h
    obtain ⟨s, hs, e⟩ := isPreconnected_Ioo.intermediate_value₂ ht₀ ht hc continuousOn_const
      hle (not_lt.1 h)
    exact hne s hs e
  have e1 : (fun u => -Q u) ⁻¹' {0} = Q ⁻¹' {0} := by ext; simp
  have e2 : ((fun u => -Q u) ∘ p) ⁻¹' {0} = (Q ∘ p) ⁻¹' {0} := by ext; simp
  rw [← e1]
  exact hasBigon_of_positive_return hU hX hp hQ.neg hflat.neg ha hai (by simp [h0]) (e2 ▸ hmem)
    fun t ht => neg_pos.2 (hneg t ht)

end Canon.Sutured
