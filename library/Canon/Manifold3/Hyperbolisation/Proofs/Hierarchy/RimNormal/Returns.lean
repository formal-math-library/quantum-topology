/-
Arcs of the boundary that return to a lifted surface.
-/
import Canon.Bridge.Proofs.Surface.ReturningArc
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.CuspLines
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.Disc

/-!
# Returning arcs and shortcuts

Suppose that an arc of the boundary with its interior off the surface that is homotopic into it
closes up with an arc of the rim to a circle null-homotopic in the boundary. Then bigons along the
boundary join one lifted rim, and a shortcut along the frontier of the cusp part cuts off a disc
of the boundary between an arc of the frontier and an arc of the rim, free of the surface inside.

## Main definitions

* `Manifold3.Hyperbolisation.HasReturningArcs S B`.

## Main results

* `Manifold3.Hyperbolisation.HasReturningArcs.hasRimBigons`
* `Manifold3.Hyperbolisation.injOn_comp_of_shortcut`: a shortcut does not go round a circle.
* `Manifold3.Hyperbolisation.exists_bigon_of_shortcut`: the disc of a shortcut.
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Real unitInterval

namespace Manifold3.Hyperbolisation

variable {M : Type} [TopologicalSpace M]

/-- An arc of `B` with its interior off `S` that is homotopic into `S` closes up with an arc of
`S ∩ B` to a loop null-homotopic in `B`. -/
def HasReturningArcs (S B : Set M) : Prop :=
  ∀ (a b : B) (δ : Path a b), Injective δ → (∀ t, (δ t : M) ∈ S → t = 0 ∨ t = 1) →
    (a : M) ∈ S → (b : M) ∈ S →
    (∃ γ : Path (a : M) b, range γ ⊆ S ∧ (δ.map continuous_subtype_val).Homotopic γ) →
      ∃ β : Path b a, Injective β ∧ (∀ t, (β t : M) ∈ S) ∧ (δ.trans β).Homotopic (Path.refl a)

variable {W : Type} [TopologicalSpace W] {p : W → M}

/-- A stretch over `B` between two points of one lifted surface gives a returning arc. -/
theorem HasReturningArcs.exists_arcs {S B : Set M} (h : HasReturningArcs S B)
    [LocallyPathConnectedSpace S] (hp : Canon.IsUniversalCover p) {Γ : ℝ → W} (hΓ : Continuous Γ)
    {t t' : ℝ} (htt' : t < t') (hinj : InjOn (p ∘ Γ) (Icc t t'))
    (hB : MapsTo Γ (Icc t t') (p ⁻¹' B)) (hfree : ∀ u ∈ Ioo t t', p (Γ u) ∉ S)
    (ht : p (Γ t) ∈ S) (ht' : Γ t' ∈ connectedComponentIn (p ⁻¹' S) (Γ t)) :
    ∃ (a b : B) (δ : Path a b) (β : Path b a) (δ' : Path (Γ t) (Γ t')),
      (∀ s, p (δ' s) = δ s) ∧ Injective δ ∧ Injective β ∧
      (∀ s, ∃ u ∈ Icc t t', (δ s : M) = p (Γ u)) ∧ (∀ s, (δ s : M) ∈ S → s = 0 ∨ s = 1) ∧
      (∀ s, (β s : M) ∈ S) ∧ (δ.trans β).Homotopic (Path.refl a) := by
  have := hp.simplyConnectedSpace
  have hpc := hp.isCoveringMap.continuous
  let u : I → ℝ := fun s => t + s * (t' - t)
  have hu : ∀ s, u s ∈ Icc t t' := fun s => by
    constructor <;> simp only [u] <;> nlinarith [s.2.1, s.2.2, htt']
  have hui : Injective u := fun s s' hs => Subtype.ext <| by
    simpa [u, sub_ne_zero.2 htt'.ne'] using hs
  have hu0 : u 0 = t := by simp [u]
  have hu1 : u 1 = t' := by simp [u]
  let δ' : Path (Γ t) (Γ t') := ⟨⟨fun s => Γ (u s), by fun_prop⟩, by simp [hu0], by simp [hu1]⟩
  let δ : Path (⟨p (Γ t), hB (left_mem_Icc.2 htt'.le)⟩ : B)
      ⟨p (Γ t'), hB (right_mem_Icc.2 htt'.le)⟩ :=
    ⟨⟨fun s => ⟨p (Γ (u s)), hB (hu s)⟩, by fun_prop⟩, Subtype.ext (by simp [hu0]),
      Subtype.ext (by simp [hu1])⟩
  have hδi : Injective δ := fun s s' hs =>
    hui (hinj (hu s) (hu s') (congrArg Subtype.val hs :))
  have hend : ∀ s, (δ s : M) ∈ S → s = 0 ∨ s = 1 := fun s hs => by
    by_contra! hne
    refine hfree (u s) ⟨(hu s).1.lt_of_ne fun h' => hne.1 (hui (h'.symm.trans hu0.symm)),
      (hu s).2.lt_of_ne fun h' => hne.2 (hui (h'.trans hu1.symm))⟩ hs
  -- a path in the lifted surface
  have : LocallyPathConnectedSpace (p ⁻¹' S) := Canon.locallyPathConnectedSpace_of_isLocalHomeomorph
    (hp.isCoveringMap.restrictPreimage S).isLocalHomeomorph
  have hj : JoinedIn (p ⁻¹' S) (Γ t) (Γ t') := by
    have hw : Γ t ∈ p ⁻¹' S := ht
    obtain ⟨z, hz, hzt⟩ := (connectedComponentIn_eq_image hw).le ht'
    rw [← pathComponent_eq_connectedComponent] at hz
    obtain ⟨γ⟩ := hz
    exact ⟨(γ.map continuous_subtype_val).cast rfl hzt.symm, fun s => (γ s).2⟩
  obtain ⟨γ, hγ⟩ := hj
  have hhom : (δ.map continuous_subtype_val).Homotopic (γ.map hpc) := by
    obtain ⟨F⟩ := (SimplyConnectedSpace.paths_homotopic δ' γ).map ⟨p, hpc⟩
    exact ⟨F.cast (Path.ext rfl) (Path.ext rfl)⟩
  obtain ⟨β, hβi, hβS, hnull⟩ := h _ _ δ hδi hend ht (connectedComponentIn_subset _ _ ht' :)
    ⟨γ.map hpc, range_subset_iff.2 fun s => hγ s, hhom⟩
  exact ⟨_, _, δ, β, δ', fun s => rfl, hδi, hβi, fun s => ⟨u s, hu s, rfl⟩, hend, hβS, hnull⟩

/-- **Bigons join one lifted rim.** -/
theorem HasReturningArcs.hasRimBigons {S B : Set M} (h : HasReturningArcs S B)
    [LocallyPathConnectedSpace S] : HasRimBigons S B := by
  intro W _ p hp Γ hΓ t t' htt' hinj hB hfree ht ht'
  obtain ⟨a, b, δ, β, δ', hδ', -, -, -, -, hβS, hnull⟩ :=
    h.exists_arcs hp hΓ htt' hinj hB hfree ht ht'
  have hcp := hp.isCoveringMap
  let η : C(I, M) := ⟨fun s => β s, by fun_prop⟩
  have hη0 : η 0 = p (Γ t') := by
    have := hδ' 1
    simp only [δ'.target, δ.target] at this
    simp [η, this]
  set β' := hcp.liftPath η (Γ t') hη0
  have hl : ∀ s, p (β' s) = β s := congrFun (hcp.liftPath_lifts η (Γ t') hη0)
  let βp : Path (Γ t') (β' 1) := ⟨β', hcp.liftPath_zero .., rfl⟩
  let l : C(I, M) := ⟨fun s => ((δ.trans β) s : M), by fun_prop⟩
  have hl0 : l 0 = p (Γ t) := by
    have := hδ' 0
    simp only [δ'.source, δ.source] at this
    simp [l, this]
  have hΛ : (δ'.trans βp : C(I, W)) = hcp.liftPath l (Γ t) hl0 :=
    (hcp.eq_liftPath_iff' hl0).2 ⟨funext fun s => by
      show p ((δ'.trans βp) s) = ((δ.trans β) s : M)
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs with hs
      exacts [hδ' _, hl _], (δ'.trans βp).source⟩
  have ha : (a : M) = p (Γ t) := by simpa [l] using hl0
  have h1 := hcp.liftPath_apply_one_eq_of_homotopicRel
    (γ₀ := l) (γ₁ := ContinuousMap.const I (a : M))
    (show l.HomotopicRel (ContinuousMap.const I (a : M)) {0, 1} from by
      obtain ⟨F⟩ := hnull.map ⟨Subtype.val, continuous_subtype_val⟩
      exact ⟨ContinuousMap.HomotopyRel.cast F (ContinuousMap.ext fun s => rfl)
        (ContinuousMap.ext fun s => rfl)⟩)
    (Γ t) hl0 (by simp [ha])
  have hconst : ContinuousMap.const I (Γ t) =
      hcp.liftPath (ContinuousMap.const I (a : M)) (Γ t) (by simp [ha]) :=
    (hcp.eq_liftPath_iff' (γ := ContinuousMap.const I (a : M)) (e := Γ t) (by simp [ha])).2
      ⟨funext fun _ => ha.symm, rfl⟩
  rw [← hΛ, ← hconst] at h1
  have hend : β' 1 = Γ t := (δ'.trans βp).target.symm.trans h1
  exact (isPreconnected_range β'.continuous).subset_connectedComponentIn
    (F := p ⁻¹' (S ∩ B)) ⟨1, hend⟩
    (by rintro _ ⟨s, rfl⟩; rw [mem_preimage, hl]; exact ⟨hβS s, (β s).2⟩) ⟨0, hcp.liftPath_zero ..⟩

variable [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]

/-- **A shortcut does not go round a circle.** -/
theorem injOn_comp_of_shortcut
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
    {C : Canon.TwoSidedCut M} {Q : Set M} (hF : IsFrontierCrossing C Q)
    (hp : Canon.IsUniversalCover p) {Γ : ℝ → W} (hΓ : Continuous Γ) {t t' : ℝ} (htt' : t < t')
    (hinj : InjOn Γ (Icc t t')) (hQ : MapsTo Γ (Icc t t') (p ⁻¹' Q))
    (hfree : ∀ u ∈ Ioo t t', p (Γ u) ∉ C.surface) (ht : p (Γ t) ∈ C.surface)
    (ht' : Γ t' ∈ connectedComponentIn (p ⁻¹' C.surface) (Γ t)) :
    InjOn (p ∘ Γ) (Icc t t') := by
  classical
  have hcp := hp.isCoveringMap
  have := Canon.locallyPathConnectedSpace_of_isLocalHomeomorph hcp.isLocalHomeomorph
  obtain ⟨e, he, her, U, hU, hQU⟩ := hF.circle (p (Γ t)) (hQ (left_mem_Icc.2 htt'.le))
  let cl : ℝ → ℝ := fun x => (projIcc t t' htt'.le x : ℝ)
  have hcl : ∀ x, cl x ∈ Icc t t' := fun x => (projIcc t t' htt'.le x).2
  have hclid : ∀ x ∈ Icc t t', cl x = x := fun x hx => by simp [cl, projIcc_of_mem _ hx]
  have hrange : ∀ x, p (Γ (cl x)) ∈ range e := fun x =>
    her.ge ((isPreconnected_Icc.image (p ∘ Γ) (hcp.continuous.comp hΓ).continuousOn
      ).subset_connectedComponentIn ⟨t, left_mem_Icc.2 htt'.le, rfl⟩
      (image_subset_iff.2 fun s hs => hQ hs) ⟨cl x, hcl x, rfl⟩)
  -- the angle along the stretch, and the lift of the circle through it
  let g : C(ℝ, Circle) := ⟨fun x => he.toHomeomorph.symm ⟨p (Γ (cl x)), hrange x⟩,
    he.toHomeomorph.symm.continuous.comp
      ((hcp.continuous.comp (hΓ.comp (by fun_prop))).subtype_mk _)⟩
  have hge : ∀ x, e (g x) = p (Γ (cl x)) := fun x =>
    congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨p (Γ (cl x)), hrange x⟩)
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (g t)
  obtain ⟨τ, ⟨-, hτ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g t θ hθ
  have hτe : ∀ x, e (Circle.exp (τ x)) = p (Γ (cl x)) := fun x => by
    rw [show Circle.exp (τ x) = g x from congrFun hτ x, hge]
  obtain ⟨F, ⟨hF0, hF'⟩, -⟩ := hcp.existsUnique_continuousMap_lifts
    ⟨fun x => e (Circle.exp x), by fun_prop⟩ (τ t) (Γ t)
    (show p (Γ t) = e (Circle.exp (τ t)) by rw [hτe, hclid t (left_mem_Icc.2 htt'.le)])
  have hFe : ∀ x, p (F x) = e (Circle.exp x) := congrFun hF'
  have hFτ : ∀ x ∈ Icc t t', F (τ x) = Γ x := fun x hx => by
    have h := congrFun (hcp.eq_of_comp_eq (g₁ := fun y => F (τ y)) (g₂ := fun y => Γ (cl y))
      (by fun_prop) (hΓ.comp (by fun_prop)) (funext fun y => by simp [hFe, hτe]) t
      (by simp [hF0, hclid t (left_mem_Icc.2 htt'.le)])) x
    simpa [hclid x hx] using h
  have hτi : InjOn τ (Icc t t') := fun x hx y hy hxy =>
    hinj hx hy (by rw [← hFτ x hx, ← hFτ y hy, hxy])
  -- the ends of the interval of angles
  set l := min (τ t) (τ t')
  set r := max (τ t) (τ t')
  have hends : ∀ x, x = l ∨ x = r → p (F x) ∈ C.surface ∧
      F x ∈ connectedComponentIn (p ⁻¹' C.surface) (Γ t) := by
    intro x hx
    have : x = τ t ∨ x = τ t' := by
      rcases hx with rfl | rfl
      exacts [min_choice _ _, max_choice _ _]
    rcases this with rfl | rfl
    · rw [hFτ t (left_mem_Icc.2 htt'.le)]
      exact ⟨ht, mem_connectedComponentIn ht⟩
    · rw [hFτ t' (right_mem_Icc.2 htt'.le)]
      exact ⟨connectedComponentIn_subset (p ⁻¹' C.surface) _ ht', ht'⟩
  have hmap : ∀ x ∈ Icc t t', τ x ∈ Icc l r := fun x hx => by
    rcases τ.continuous.continuousOn.strictMonoOn_of_injOn_Icc' htt'.le hτi with hm | hm
    · exact ⟨(min_le_left _ _).trans (hm.monotoneOn (left_mem_Icc.2 htt'.le) hx hx.1),
        (hm.monotoneOn hx (right_mem_Icc.2 htt'.le) hx.2).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (hm.antitoneOn hx (right_mem_Icc.2 htt'.le) hx.2),
        (hm.antitoneOn (left_mem_Icc.2 htt'.le) hx hx.1).trans (le_max_left _ _)⟩
  have hin : ∀ x ∈ Ioo l r, p (F x) ∉ C.surface := fun x hx hxS => by
    obtain ⟨y, hy, hyx⟩ := intermediate_value_uIcc (a := t) (b := t') τ.continuous.continuousOn
      (Ioo_subset_Icc_self hx)
    rw [uIcc_of_le htt'.le] at hy
    have hne : y ≠ t ∧ y ≠ t' := by
      constructor <;> rintro rfl <;> rw [← hyx] at hx
      · rcases le_total (τ y) (τ t') with h | h
        · exact hx.1.ne' (min_eq_left h).symm
        · exact hx.2.ne (max_eq_left h).symm
      · rcases le_total (τ t) (τ y) with h | h
        · exact hx.2.ne (max_eq_right h).symm
        · exact hx.1.ne' (min_eq_right h).symm
    rw [← hyx, hFτ y hy] at hxS
    exact hfree y ⟨hy.1.lt_of_ne hne.1.symm, hy.2.lt_of_ne hne.2⟩ hxS
  suffices hlen : r - l < 2 * π by
    intro x hx y hy hxy
    refine hτi hx hy ?_
    have he' : e (Circle.exp (τ x)) = e (Circle.exp (τ y)) := by
      rw [hτe, hτe, hclid x hx, hclid y hy]; exact hxy
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (he.injective he')
    have h1 := hmap x hx
    have h2 := hmap y hy
    have hk1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos, h1.2, h2.1]
    have hk2 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos, h1.1, h2.2]
    have : k < 1 := by exact_mod_cast hk1
    have : -1 < k := by exact_mod_cast hk2
    obtain rfl : k = 0 := by omega
    simpa using hk
  by_contra! hlen
  have hexp : ∀ x, p (F (x + 2 * π)) = p (F x) := fun x => by
    rw [hFe, hFe, Circle.periodic_exp x]
  have hr : r = l + 2 * π := by
    refine le_antisymm ?_ (by linarith)
    by_contra! hlt
    refine hin (l + 2 * π) ⟨by linarith [Real.pi_pos], hlt⟩ ?_
    rw [hexp]
    exact (hends l (Or.inl rfl)).1
  -- one crossing on the circle, but the stretch returns from the same side
  obtain ⟨side, hside, hnear⟩ := C.exists_lifted_sides hp (Γ t) hloc
    (hp.pieceAt (Γ t) C.surface (Γ t) ht)
  have hT := C.connectedComponentIn_preimage_surface hp (Γ t) ht
  have hn : ∀ x, x = l ∨ x = r → ∀ᶠ z in 𝓝 (F x), ∀ hz : p z ∈ range C.collar,
      p z ∉ C.surface → (side z ↔ 0 < C.height z hz) := fun x hx => hnear _ (hT ▸ (hends x hx).2)
  have hFQ : ∀ x, p (F x) ∈ Q := fun x => (hQU.le ⟨Circle.exp x, (hFe x).symm⟩).1
  have hcross := C.sides_of_both_sides hcp.continuous (hn l (Or.inl rfl)) F.continuous he hFe hU
    hQU (hends l (Or.inl rfl)).1 hF.finite (hF.both_sides _ ⟨hFQ l, (hends l (Or.inl rfl)).1⟩)
  have hsL : ∀ᶠ s in 𝓝[<] l, s + 2 * π ∈ Ioo l r ∧ p (F s) ∈ range C.collar ∧
      p (F s) ∉ C.surface ∧ (∀ hz : p (F s) ∈ range C.collar, p (F s) ∉ C.surface →
        (side (F s) ↔ 0 < C.height (F s) hz)) ∧
      (∀ hz : p (F (s + 2 * π)) ∈ range C.collar, p (F (s + 2 * π)) ∉ C.surface →
        (side (F (s + 2 * π)) ↔ 0 < C.height (F (s + 2 * π)) hz)) := by
    have h1 : ∀ᶠ s in 𝓝[<] l, s + 2 * π ∈ Ioo l r := by
      filter_upwards [Ioo_mem_nhdsLT (show l - 2 * π < l by linarith [Real.pi_pos])] with s hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hadd : Tendsto (fun s => F (s + 2 * π)) (𝓝 l) (𝓝 (F r)) := by
      rw [hr]
      exact (F.continuous.comp (continuous_id.add continuous_const)).tendsto l
    filter_upwards [h1, ((hcp.continuous.comp F.continuous).continuousAt.eventually
      (C.isOpenEmbedding.isOpen_range.eventually_mem (C.surface_subset_range
        (hends l (Or.inl rfl)).1))).filter_mono nhdsWithin_le_nhds,
      (F.continuous.continuousAt.eventually (hn l (Or.inl rfl))).filter_mono nhdsWithin_le_nhds,
      (hadd.eventually (hn r (Or.inr rfl))).filter_mono nhdsWithin_le_nhds] with s hs hsR hs1 hs2
    exact ⟨hs, hsR, fun h => hin _ hs (by rw [hexp]; exact h), hs1, hs2⟩
  obtain ⟨s, hs, hst⟩ := Filter.nonempty_of_mem (inter_mem hsL hcross)
  obtain ⟨hsI, hsR, hsS, hs1, hs2⟩ := hs
  obtain ⟨x, hx, hne⟩ := Filter.nonempty_of_mem
    (inter_mem (Ioo_mem_nhdsGT (show l < r by linarith [Real.pi_pos])) hst)
  refine hne ?_
  have hconst : side (F x) ↔ side (F (s + 2 * π)) := side_eq_of_forall_notMem hside F.continuous
    isPreconnected_Ioo (fun y hy hy' => hin y hy (connectedComponentIn_subset (p ⁻¹' C.surface)
      (Γ t) (hT.symm ▸ hy'))) hx hsI
  rw [hconst, hs2 (by rw [hexp]; exact hsR) (by rw [hexp]; exact hsS), hs1 hsR hsS]
  simp only [Canon.TwoSidedCut.height, hexp]

/-- **The disc of a shortcut**: an arc of the frontier and an arc of the rim bound a disc of the
boundary that is free of the rim inside. -/
theorem exists_bigon_of_shortcut
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
    {C : Canon.TwoSidedCut M} [LocallyPathConnectedSpace C.surface] {B Q : Set M}
    (hC : IsRimmedCut C B) (hQB : Q ⊆ B) (hF : IsFrontierCrossing C Q)
    (hret : HasReturningArcs C.surface B) (hX : Canon.HasPlaneCharts B)
    (hnot : ¬ HasNoShortcut C.surface Q) :
    ∃ (G : ℂ → B) (a b : B) (δ : Path a b) (β : Path b a),
      Canon.IsDiscMap G ∧ G '' sphere 0 1 = range δ ∪ range β ∧
      Disjoint (G '' ball 0 1) (Subtype.val ⁻¹' C.surface) ∧ Injective δ ∧ Injective β ∧
      (∀ s, (δ s : M) ∈ Q) ∧ (∀ s, (δ s : M) ∈ C.surface → s = 0 ∨ s = 1) ∧
      ∀ s, (β s : M) ∈ C.surface := by
  simp only [HasNoShortcut, not_forall, not_not] at hnot
  obtain ⟨W, _, p, hp, Γ, hΓ, t, t', htt', hinj, hQ, hfree, ht, ht'⟩ := hnot
  obtain ⟨a, b, δ, β, -, -, hδi, hβi, hδΓ, hend, hβS, hnull⟩ := hret.exists_arcs hp hΓ htt'
    (injOn_comp_of_shortcut hloc hF hp hΓ htt' hinj hQ hfree ht ht')
    (fun u hu => hQB (hQ hu)) hfree ht ht'
  have hcomp : ∀ x : B, (x : M) ∈ C.surface → ∃ f : Circle → B, IsEmbedding f ∧
      range f = connectedComponentIn (Subtype.val ⁻¹' C.surface) x := by
    intro x hx
    obtain ⟨e, he, her, -⟩ := hC.circle x ⟨hx, x.2⟩
    have heB : ∀ u, e u ∈ C.surface ∩ B := fun u =>
      connectedComponentIn_subset _ _ (her.le (mem_range_self u))
    have hxe : x ∈ range fun u => (⟨e u, (heB u).2⟩ : B) := by
      obtain ⟨u, hu⟩ := her.ge (mem_connectedComponentIn (F := C.surface ∩ B) ⟨hx, x.2⟩)
      exact ⟨u, Subtype.ext hu⟩
    refine ⟨fun u => ⟨e u, (heB u).2⟩, he.codRestrict B _, Subset.antisymm
      ((isPreconnected_range (e.continuous.subtype_mk _)).subset_connectedComponentIn hxe
        (range_subset_iff.2 fun u => (heB u).1)) fun y hy => ?_⟩
    obtain ⟨u, hu⟩ : (y : M) ∈ range e := her.ge <|
      (isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn
        ).subset_connectedComponentIn ⟨x, mem_connectedComponentIn hx, rfl⟩
        (image_subset_iff.2 fun z hz => by
          exact ⟨connectedComponentIn_subset (Subtype.val ⁻¹' C.surface) _ hz, z.2⟩)
        ⟨y, hy, rfl⟩
    exact ⟨u, Subtype.ext hu⟩
  have hdisc : ∀ G : ℂ → B, Canon.IsDiscMap G → ∀ x ∈ Subtype.val ⁻¹' C.surface,
      ¬ connectedComponentIn (Subtype.val ⁻¹' C.surface) x ⊆ G '' closedBall 0 1 := by
    intro G hG x hx hsub
    obtain ⟨f, hf, hfr⟩ := hcomp x hx
    let D : C(closedBall (0 : ℂ) 1, B) :=
      ⟨fun z => G z, hG.continuousOn.domRestrict⟩
    have hDe : IsEmbedding D := (Continuous.isClosedEmbedding D.continuous
      fun z z' h => Subtype.ext (hG.injOn z.2 z'.2 h)).isEmbedding
    have hr : ∀ u, f u ∈ range D := fun u => by
      obtain ⟨z, hz, he⟩ := hsub (hfr.le (mem_range_self u))
      exact ⟨⟨z, hz⟩, he⟩
    let d : C(Circle, closedBall (0 : ℂ) 1) :=
      ⟨fun u => hDe.toHomeomorph.symm ⟨f u, hr u⟩,
        hDe.toHomeomorph.symm.continuous.comp (hf.continuous.subtype_mk _)⟩
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    refine hC.essential ⟨f, hf.continuous⟩ hf (fun u =>
      connectedComponentIn_subset _ _ (hfr.le (mem_range_self u)) :) ?_
    have hDd : D.comp d = ⟨f, hf.continuous⟩ := ContinuousMap.ext fun u =>
      congrArg Subtype.val (hDe.toHomeomorph.apply_symm_apply ⟨f u, hr u⟩)
    rw [← hDd]
    exact ((id_nullhomotopic _).comp_left d).comp_right D
  obtain ⟨G, hG, hGs, hGd⟩ := Surface.exists_disc_of_returning_arc hX hcomp hdisc δ β hδi hβi
    (fun s hs => by
      rcases hend s hs with rfl | rfl
      exacts [Or.inl δ.source, Or.inr δ.target])
    (range_subset_iff.2 hβS) hnull
  refine ⟨G, a, b, δ, β, hG, hGs, hGd, hδi, hβi, fun s => ?_, hend, hβS⟩
  obtain ⟨u, hu, he⟩ := hδΓ s
  exact he ▸ hQ hu

end Manifold3.Hyperbolisation

end
