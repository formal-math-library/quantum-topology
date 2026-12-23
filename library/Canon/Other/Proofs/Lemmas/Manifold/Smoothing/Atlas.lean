import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.RegularOnCompact
import Mathlib.Topology.Separation.Hausdorff

/-!
# A smooth neighbourhood of a compact set in a three-manifold

Where handles can be straightened, a compact set of points at which a Hausdorff space is locally
three-dimensional Euclidean space has an open neighbourhood with a smooth structure, and this can
be asked to extend a given one near a compact set: the charts of a finite cover are added one by
one, each made regular first where it meets the compact set kept so far.

## Main results

* `Canon.Smoothing.exists_isManifold_of_charts`: compatible charts give a smooth structure;
* `Canon.Smoothing.exists_smoothNeighbourhood`.
-/

noncomputable section

open Set Filter Topology Metric TopologicalSpace
open scoped Manifold ContDiff

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M]

/-- Compatible charts covering an open set give it a smooth structure in which they are local
diffeomorphisms. -/
theorem exists_isManifold_of_charts {W : Opens M} (A : Set (OpenPartialHomeomorph M E3))
    (hcov : ∀ x ∈ W, ∃ e ∈ A, x ∈ e.source)
    (hA : ∀ e ∈ A, ∀ e' ∈ A, ∀ y ∈ e.target, e.symm y ∈ e'.source →
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (e' ∘ e.symm) y) :
    ∃ _ : ChartedSpace E3 W, IsManifold (𝓡 3) ∞ W ∧ ∀ x : W, ∀ e ∈ A, (x : M) ∈ e.source →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun z : W => e z) x := by
  choose e he hex using hcov
  let cs : ChartedSpace E3 W :=
    { atlas := {c | ∃ (h : Nonempty W) (d : OpenPartialHomeomorph M E3),
        d ∈ A ∧ c = (W.openPartialHomeomorphSubtypeCoe h).trans d}
      chartAt := fun x => (W.openPartialHomeomorphSubtypeCoe ⟨x⟩).trans (e x x.2)
      mem_chart_source := fun x => ⟨mem_univ x, hex x x.2⟩
      chart_mem_atlas := fun x => ⟨⟨x⟩, _, he x x.2, rfl⟩ }
  have : IsManifold (𝓡 3) ∞ W := by
    refine isManifold_of_contDiffOn (𝓡 3) ∞ W ?_
    rintro _ _ ⟨h, d, hd, rfl⟩ ⟨_, d', hd', rfl⟩ y hy
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
      preimage_id] at hy ⊢
    obtain ⟨⟨hyt, hyW⟩, -, hys⟩ := hy
    have hval : ∀ z ∈ ((W.openPartialHomeomorphSubtypeCoe h).trans d).target,
        ((((W.openPartialHomeomorphSubtypeCoe h).trans d).symm z : W) : M) = d.symm z := fun z hz =>
      (W.openPartialHomeomorphSubtypeCoe h).right_inv hz.2
    refine ((hA d hd d' hd' y hyt ?_).contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    · rw [← hval y ⟨hyt, hyW⟩]
      exact hys
    · filter_upwards [((W.openPartialHomeomorphSubtypeCoe h).trans d).open_target.mem_nhds
        ⟨hyt, hyW⟩] with z hz
      exact congrArg d' (hval z hz)
  refine ⟨cs, this, fun x d hd hx => ?_⟩
  exact isLocalDiffeomorphAt_of_mem_atlas (c := (W.openPartialHomeomorphSubtypeCoe ⟨x⟩).trans d)
    (show ∃ (h : Nonempty W) (d' : OpenPartialHomeomorph M E3), d' ∈ A ∧
      (W.openPartialHomeomorphSubtypeCoe ⟨x⟩).trans d =
        (W.openPartialHomeomorphSubtypeCoe h).trans d' from ⟨⟨x⟩, d, hd, rfl⟩) ⟨mem_univ x, hx⟩

/-- Two charts of a smooth manifold differ by a smooth map. -/
theorem contMDiffAt_chartAt_comp_symm {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N]
    [IsManifold (𝓡 3) ∞ N] {x x' : N} {y : E3} (hy : y ∈ (chartAt E3 x).target)
    (hy' : (chartAt E3 x).symm y ∈ (chartAt E3 x').source) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (chartAt E3 x' ∘ (chartAt E3 x).symm) y :=
  (isLocalDiffeomorphAt_of_mem_atlas (chart_mem_atlas E3 x') hy').contMDiffAt.comp y
    (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hy)

variable [T2Space M]

/-- One chart is added to a smooth open set: on a neighbourhood of a compact subset of the open
set and of a compact part of the chart there is a smooth structure which agrees with the given
one near the former. -/
theorem exists_smooth_extend_chart (H : ∀ k ≤ 3, HandleStraightens k) (W : Opens M)
    [ChartedSpace E3 W] [IsManifold (𝓡 3) ∞ W] (φ : OpenPartialHomeomorph M E3) {B : Set E3}
    (hB : IsCompact B) (hBt : B ⊆ φ.target) {C : Set M} (hC : IsCompact C) (hCW : C ⊆ W) :
    ∃ (W' : Opens M) (_ : ChartedSpace E3 W'), IsManifold (𝓡 3) ∞ W' ∧ C ⊆ W' ∧
      φ.symm '' B ⊆ W' ∧ ∃ (V : Opens W) (g : V → W'), (∀ z : W, (z : M) ∈ C → z ∈ V) ∧
        (∀ z, (g z : M) = z) ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g := by
  classical
  set C₀ : Set E3 := B ∩ φ.symm ⁻¹' C
  have hC₀ : IsCompact C₀ := hB.of_isClosed_subset
    ((φ.continuousOn_symm.mono hBt).preimage_isClosed_of_isClosed hB.isClosed hC.isClosed)
    inter_subset_left
  set Ω : Set E3 := φ.target ∩ φ.symm ⁻¹' W
  have hΩ : IsOpen Ω := φ.continuousOn_symm.isOpen_inter_preimage φ.open_target W.isOpen
  obtain ⟨η, hη, hηΩ⟩ := hC₀.exists_cthickening_subset_open hΩ
    fun y hy => ⟨hBt hy.1, hCW hy.2⟩
  -- the chart is corrected by `τ`, which is regular where the kept set may be met
  obtain ⟨τ, ⟨D, hDt, hDeq⟩, hdist, hreg⟩ : ∃ τ : E3 ≃ₜ E3,
      (∃ D : Set E3, D ⊆ φ.target ∧ EqOn τ id Dᶜ) ∧ (∀ y, dist (τ y) y ≤ η) ∧
      ∀ y ∈ cthickening η C₀, ∃ f : E3 → W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y ∧
        (fun z => (f z : M)) =ᶠ[𝓝 y] fun z => φ.symm (τ z) := by
    by_cases hne : Nonempty W
    · let e := φ.symm.trans (W.openPartialHomeomorphSubtypeCoe hne).symm
      have hes : e.source = Ω := by
        ext y
        simp [e, Ω]
      obtain ⟨τ, ⟨D, hD, hDs, hDeq⟩, hdist, hreg⟩ :=
        exists_regular_near H e hC₀.cthickening (hηΩ.trans hes.ge) hη
      refine ⟨τ, ⟨D, fun y hy => (hes.le (hDs hy)).1, hDeq⟩, hdist,
        fun y hy => ⟨e ∘ τ, hreg hy, ?_⟩⟩
      have hyΩ : τ y ∈ e.source := by
        by_cases hyD : y ∈ D
        · by_contra h
          have : τ (τ y) = τ y := hDeq fun hh => h (hDs hh)
          exact h (by rw [τ.injective this]; exact hDs hyD)
        · rw [show τ y = y from hDeq hyD]
          exact hes.ge (hηΩ hy)
      filter_upwards [τ.continuous.continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds hyΩ)] with z hz
      exact (W.openPartialHomeomorphSubtypeCoe hne).right_inv hz.2
    · refine ⟨.refl _, ⟨∅, empty_subset _, fun _ _ => rfl⟩,
        fun y => by simp [hη.le], fun y hy => absurd ⟨⟨φ.symm y, (hηΩ hy).2⟩⟩ hne⟩
  set Φ := φ.trans τ.symm.toOpenPartialHomeomorph
  have hτt : ∀ y, y ∈ φ.target → τ y ∈ φ.target := fun y hy => by
    by_cases hyD : y ∈ D
    · by_contra h
      have : τ (τ y) = τ y := hDeq fun hh => h (hDt hh)
      exact h (by rw [τ.injective this]; exact hy)
    · rwa [show τ y = y from hDeq hyD]
  let R : Set E3 := {y | ∃ f : E3 → W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y ∧
    (fun z => (f z : M)) =ᶠ[𝓝 y] fun z => Φ.symm z}
  have hR : IsOpen R := isOpen_iff_mem_nhds.2 fun y ⟨f, hf, hfe⟩ => by
    filter_upwards [(isOpen_regularSet f).mem_nhds hf, hfe.eventuallyEq_nhds] with z hz hze
    exact ⟨f, hz, hze⟩
  let G : Set M := Φ.source ∩ Φ ⁻¹' R
  have hG : IsOpen G := Φ.continuousOn.isOpen_inter_preimage Φ.open_source hR
  have hB' : IsCompact (φ.symm '' B) := hB.image_of_continuousOn (φ.continuousOn_symm.mono hBt)
  have hBs : φ.symm '' B ⊆ Φ.source := by
    rintro _ ⟨b, hb, rfl⟩
    simpa [Φ, OpenPartialHomeomorph.trans_source] using φ.map_target (hBt hb)
  have hCB : C ∩ φ.symm '' B ⊆ G := by
    rintro _ ⟨hpC, b, hb, rfl⟩
    refine ⟨hBs (mem_image_of_mem _ hb), ?_⟩
    have hΦ : Φ (φ.symm b) = τ.symm b := by simp [Φ, φ.right_inv (hBt hb)]
    rw [mem_preimage, hΦ]
    obtain ⟨f, hf, hfe⟩ := hreg (τ.symm b) (mem_cthickening_of_dist_le _ b η C₀ ⟨hb, hpC⟩ (by
      have := hdist (τ.symm b)
      rwa [τ.apply_symm_apply, dist_comm] at this))
    exact ⟨f, hf, hfe⟩
  obtain ⟨O₁, O₂, hO₁, hO₂, hCO, hBO, hdis⟩ := SeparatedNhds.of_isCompact_isCompact
    (hC.diff hG) (hB'.diff hG)
    (disjoint_left.2 fun p hp hp' => hp.2 (hCB ⟨hp.1, hp'.1⟩))
  let W₀ : Opens M := ⟨(W : Set M) ∩ (O₁ ∪ G), W.isOpen.inter (hO₁.union hG)⟩
  let U₀ : Opens M := ⟨Φ.source ∩ (O₂ ∪ G), Φ.open_source.inter (hO₂.union hG)⟩
  have hoverlap : ∀ p ∈ W₀, p ∈ U₀ → p ∈ G := fun p hp hp' =>
    hp.2.elim (fun h₁ => hp'.2.elim (fun h₂ => absurd h₂ (disjoint_left.1 hdis h₁)) id) id
  let old : W → OpenPartialHomeomorph M E3 := fun x =>
    ((W.openPartialHomeomorphSubtypeCoe ⟨x⟩).symm.trans (chartAt E3 x)).restrOpen W₀ W₀.isOpen
  have hold : ∀ (x : W) (z : W), (z : M) ∈ (old x).source →
      old x z = chartAt E3 x z ∧ z ∈ (chartAt E3 x).source := fun x z hz => by
    have hz' : (W.openPartialHomeomorphSubtypeCoe ⟨x⟩).symm (z : M) = z :=
      (W.openPartialHomeomorphSubtypeCoe ⟨x⟩).left_inv (mem_univ z)
    refine ⟨congrArg (chartAt E3 x) hz', ?_⟩
    exact (congrArg (· ∈ (chartAt E3 x).source) hz').mp hz.1.2
  have hold' : ∀ (x z : W), z ∈ (chartAt E3 x).source → (z : M) ∈ W₀ →
      (z : M) ∈ (old x).source := fun x z hz hz₀ =>
    ⟨⟨by simp, (congrArg (· ∈ (chartAt E3 x).source)
      ((W.openPartialHomeomorphSubtypeCoe ⟨x⟩).left_inv (mem_univ z))).mpr hz⟩, hz₀⟩
  let new := Φ.restrOpen U₀ U₀.isOpen
  let A : Set (OpenPartialHomeomorph M E3) := range old ∪ {new}
  let W' : Opens M := W₀ ⊔ U₀
  let V₀ : Opens W := ⟨(Subtype.val : W → M) ⁻¹' W₀, W₀.isOpen.preimage continuous_subtype_val⟩
  have hcov : ∀ p ∈ W', ∃ e ∈ A, p ∈ e.source := by
    rintro p (hp | hp)
    · exact ⟨old ⟨p, hp.1⟩, .inl (mem_range_self _),
        hold' ⟨p, hp.1⟩ ⟨p, hp.1⟩ (mem_chart_source E3 _) hp⟩
    · exact ⟨new, .inr rfl, hp.1, hp⟩
  -- the transition from the new chart to an old one is a local diffeomorphism
  have hmixed : ∀ (x : W), ∀ y ∈ new.target, new.symm y ∈ (old x).source →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (old x ∘ new.symm) y := by
    intro x y hy hys
    have hpU : Φ.symm y ∈ U₀ := (new.map_target hy).2
    obtain ⟨f, hf, hfe⟩ := (hoverlap _ hys.2 hpU).2
    rw [show Φ (new.symm y) = y from Φ.right_inv hy.1] at hf hfe
    have hfy : (f y : M) = new.symm y := hfe.eq_of_nhds
    have hfs : ∀ᶠ z in 𝓝 y, (f z : M) ∈ (old x).source :=
      (continuous_subtype_val.continuousAt.comp hf.contMDiffAt.continuousAt).preimage_mem_nhds
        ((old x).open_source.mem_nhds (show (f y : M) ∈ (old x).source by rwa [hfy]))
    refine (hf.comp (K := 𝓡 3) (P := E3) (isLocalDiffeomorphAt_of_mem_atlas (chart_mem_atlas E3 x)
      (hold x (f y) hfs.self_of_nhds).2)).congr_of_eventuallyEq ?_
    filter_upwards [hfe, hfs] with z hz hzs
    show old x (Φ.symm z) = chartAt E3 x (f z)
    rw [← hz]
    exact (hold x (f z) hzs).1
  have hA : ∀ e ∈ A, ∀ e' ∈ A, ∀ y ∈ e.target, e.symm y ∈ e'.source →
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (e' ∘ e.symm) y := by
    rintro e (⟨x, rfl⟩ | rfl) e' (⟨x', rfl⟩ | rfl) y hy hys
    · have hyW : (old x).symm y ∈ W := (hys.2 : (old x).symm y ∈ W₀).1
      set z : W := (chartAt E3 x).symm y
      have hyt : y ∈ (chartAt E3 x).target := hy.1.1
      have hzval : ∀ w ∈ (old x).target, ((chartAt E3 x).symm w : M) = (old x).symm w :=
        fun w _ => rfl
      refine (contMDiffAt_chartAt_comp_symm hyt
        (hold x' z (hzval y hy ▸ hys)).2).congr_of_eventuallyEq ?_
      filter_upwards [((old x).open_target.mem_nhds hy),
          (old x).continuousAt_symm hy |>.preimage_mem_nhds ((old x').open_source.mem_nhds hys)]
          with w hw hw'
      exact (hold x' _ (hzval w hw ▸ hw')).1
    · -- from an old chart to the new one
      have hp := (old x).map_target hy
      have h := hmixed x (new ((old x).symm y)) (new.map_source hys) (by rwa [new.left_inv hys])
      have hy' : (old x ∘ new.symm) (new ((old x).symm y)) = y := by
        simp [new.left_inv hys, (old x).right_inv hy]
      have hid : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ((new ∘ (old x).symm) ∘ (old x ∘ new.symm))
          (new ((old x).symm y)) := by
        refine ((Diffeomorph.refl (𝓡 3) E3 ∞).isLocalDiffeomorph _).congr_of_eventuallyEq ?_
        filter_upwards [new.open_target.mem_nhds (new.map_source hys),
          (new.continuousAt_symm (new.map_source hys)).preimage_mem_nhds
            ((old x).open_source.mem_nhds (by rwa [new.left_inv hys]))] with w hw hw'
        simp [(old x).left_inv hw', new.right_inv hw]
      exact hy' ▸ (h.of_comp_right hid).contMDiffAt
    · exact (hmixed x' y hy hys).contMDiffAt
    · refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [new.open_target.mem_nhds hy] with w hw
      exact new.right_inv hw
  obtain ⟨cs', hmfd, hLD⟩ := exists_isManifold_of_charts (W := W') A hcov hA
  refine ⟨W', cs', hmfd, fun p hp => .inl ⟨hCW hp, ?_⟩, fun p hp => .inr ⟨hBs hp, ?_⟩,
    V₀, fun z => ⟨z.1.1, .inl z.2⟩, fun z hz => ⟨z.2, ?_⟩, fun _ => rfl, fun z => ?_⟩
  · exact (em (p ∈ G)).symm.imp (fun h => hCO ⟨hp, h⟩) id
  · exact (em (p ∈ G)).symm.imp (fun h => hBO ⟨hp, h⟩) id
  · exact (em ((z : M) ∈ G)).symm.imp (fun h => hCO ⟨hz, h⟩) id
  · have hzs : ∀ w : V₀, (w : W) ∈ (chartAt E3 (z : W)).source →
        (((w : W) : M)) ∈ (old (z : W)).source := fun w hw => hold' _ _ hw w.2
    refine (hLD ⟨z.1.1, .inl z.2⟩ (old (z : W)) (.inl (mem_range_self _))
      (hzs z (mem_chart_source E3 _))).of_comp (g := fun w : V₀ => (⟨w.1.1, .inl w.2⟩ : W'))
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).continuousAt ?_
    refine ((V₀.isLocalDiffeomorph_val z).comp (K := 𝓡 3) (P := E3)
      (isLocalDiffeomorphAt_of_mem_atlas (chart_mem_atlas E3 (z : W))
        (mem_chart_source E3 _))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((chartAt E3 (z : W)).open_source.mem_nhds (mem_chart_source E3 _))] with w hw
    exact (hold _ _ (hzs w hw)).1

/-- Where handles can be straightened, a compact set of points with Euclidean neighbourhoods in a
Hausdorff space has an open neighbourhood with a smooth structure which extends, near a given
compact set, that of an open embedded smooth manifold. -/
theorem exists_smoothNeighbourhood (H : ∀ k ≤ 3, HandleStraightens k) {P : Type*}
    [TopologicalSpace P] [ChartedSpace E3 P] [IsManifold (𝓡 3) ∞ P] {j : P → M}
    (hj : IsOpenEmbedding j) {K : Set P} (hK : IsCompact K) {C : Set M} (hC : IsCompact C)
    (hchart : ∀ x ∈ C, ∃ φ : OpenPartialHomeomorph M E3, x ∈ φ.source) :
    ∃ (W : Opens M) (_ : ChartedSpace E3 W), IsManifold (𝓡 3) ∞ W ∧ C ⊆ W ∧
      ∃ (V : Opens P) (g : V → W), K ⊆ V ∧ (∀ x, (g x : M) = j x) ∧
        IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g := by
  classical
  choose φ hφ using fun x : C => hchart x x.2
  have hr : ∀ x : C, ∃ r > 0, closedBall (φ x x.1) r ⊆ (φ x).target := fun x =>
    nhds_basis_closedBall.mem_iff.1 ((φ x).open_target.mem_nhds ((φ x).map_source (hφ x)))
  choose r hr0 hrt using hr
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover
    (fun x : C => (φ x).source ∩ φ x ⁻¹' ball (φ x x.1) (r x))
    (fun x => (φ x).continuousOn.isOpen_inter_preimage (φ x).open_source isOpen_ball)
    fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hφ _, mem_ball_self (hr0 _)⟩
  let Z : C → Set M := fun x => (φ x).symm '' closedBall (φ x x.1) (r x)
  suffices key : ∀ t : Finset C, ∃ (W : Opens M) (_ : ChartedSpace E3 W), IsManifold (𝓡 3) ∞ W ∧
      (⋃ x ∈ t, Z x) ⊆ W ∧ ∃ (V : Opens P) (g : V → W), K ⊆ V ∧ (∀ x, (g x : M) = j x) ∧
        IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g by
    obtain ⟨W, cs, hmfd, hZ, hV⟩ := key t
    refine ⟨W, cs, hmfd, fun p hp => hZ ?_, hV⟩
    obtain ⟨x, hxt, hps, hpb⟩ := mem_iUnion₂.1 (ht hp)
    exact mem_iUnion₂.2 ⟨x, hxt, φ x p, ball_subset_closedBall hpb, (φ x).left_inv hps⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    -- the embedded manifold itself
    let W : Opens M := ⟨range j, hj.isOpen_range⟩
    let A : Set (OpenPartialHomeomorph M E3) :=
      range fun p : P => (haveI : Nonempty P := ⟨p⟩; hj.toOpenPartialHomeomorph j).symm.trans
        (chartAt E3 p)
    have hsymm : ∀ (_ : Nonempty P) (q : P), (hj.toOpenPartialHomeomorph j).symm (j q) = q :=
      fun _ q => hj.toOpenPartialHomeomorph_left_inv j
    have hcov : ∀ x ∈ W, ∃ e ∈ A, x ∈ e.source := by
      rintro _ ⟨p, rfl⟩
      have : Nonempty P := ⟨p⟩
      refine ⟨_, mem_range_self p, ?_, ?_⟩
      · simp
      · exact (congrArg (· ∈ (chartAt E3 p).source) (hsymm _ p)).mpr (mem_chart_source E3 p)
    obtain ⟨cs, hmfd, hLD⟩ := exists_isManifold_of_charts A hcov (by
      rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩ y ⟨hy, -⟩ hys
      have : Nonempty P := ⟨p⟩
      have hys' : (chartAt E3 p).symm y ∈ (chartAt E3 p').source := by
        have := hys.2
        simpa [hsymm] using this
      refine (contMDiffAt_chartAt_comp_symm hy hys').congr_of_eventuallyEq
        (Eventually.of_forall fun z => ?_)
      simp [hsymm])
    refine ⟨W, cs, hmfd, by simp, ⊤, fun x => ⟨j x, mem_range_self _⟩, fun x _ => trivial,
      fun _ => rfl, fun x => ?_⟩
    have : Nonempty P := ⟨x⟩
    have hx : j x ∈ (((hj.toOpenPartialHomeomorph j).symm.trans (chartAt E3 (x : P)))).source :=
      ⟨by simp, (congrArg (· ∈ (chartAt E3 (x : P)).source) (hsymm _ x)).mpr
        (mem_chart_source E3 _)⟩
    refine (hLD ⟨j x, mem_range_self _⟩ _ (mem_range_self (x : P)) hx).of_comp
      (g := fun z : (⊤ : Opens P) => (⟨j z, mem_range_self _⟩ : W))
      ((hj.continuous.comp continuous_subtype_val).subtype_mk _).continuousAt ?_
    refine (((⊤ : Opens P).isLocalDiffeomorph_val x).comp (K := 𝓡 3) (P := E3)
      (isLocalDiffeomorphAt_of_mem_atlas (chart_mem_atlas E3 (x : P))
        (mem_chart_source E3 _))).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp [hsymm]
  | @insert a t _ ih =>
    obtain ⟨W, cs, hmfd, hZ, V, g, hKV, hgj, hg⟩ := ih
    have hjK : j '' K ⊆ W := by
      rintro _ ⟨p, hp, rfl⟩
      exact hgj ⟨p, hKV hp⟩ ▸ (g ⟨p, hKV hp⟩).2
    have hCt : IsCompact ((j '' K) ∪ ⋃ x ∈ t, Z x) := (hK.image hj.continuous).union
      (t.isCompact_biUnion fun x _ => (isCompact_closedBall _ _).image_of_continuousOn
        ((φ x).continuousOn_symm.mono (hrt x)))
    obtain ⟨W', cs', hmfd', hCW', hBW', V', g', hV', hg'v, hg'⟩ :=
      exists_smooth_extend_chart H W (φ a) (isCompact_closedBall _ _) (hrt a) hCt
        (union_subset hjK hZ)
    have hgc : Continuous g := continuous_iff_continuousAt.2 fun x =>
      (hg x).contMDiffAt.continuousAt
    let V'' : Opens P := ⟨Subtype.val '' (g ⁻¹' V'),
      V.isOpen.isOpenMap_subtype_val _ (V'.isOpen.preimage hgc)⟩
    have hmem : ∀ x : V'', ∃ h : (x : P) ∈ V, g ⟨x, h⟩ ∈ V' := fun x => by
      obtain ⟨w, hw, hwx⟩ := x.2
      exact ⟨hwx ▸ w.2, (congrArg (fun v : V => g v ∈ V') (Subtype.ext hwx)).mp hw⟩
    choose hxV hxV' using hmem
    refine ⟨W', cs', hmfd', ?_, V'', fun x => g' ⟨g ⟨x, hxV x⟩, hxV' x⟩, fun p hp => ?_,
      fun x => by rw [hg'v, hgj], fun x => ?_⟩
    · rw [Finset.set_biUnion_insert]
      exact union_subset hBW' (subset_union_right.trans hCW')
    · refine ⟨⟨p, hKV hp⟩, hV' _ (.inl ⟨p, hp, (hgj ⟨p, hKV hp⟩).symm⟩), rfl⟩
    · have h₁ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun y : V'' => (⟨y, hxV y⟩ : V)) x :=
        (V.isLocalDiffeomorph_val _).of_comp (continuous_subtype_val.subtype_mk _).continuousAt
          (V''.isLocalDiffeomorph_val x)
      have h₂ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
          (fun y : V'' => (⟨g ⟨y, hxV y⟩, hxV' y⟩ : V')) x :=
        (V'.isLocalDiffeomorph_val _).of_comp
          ((hgc.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _).continuousAt
          (h₁.comp (K := 𝓡 3) (P := W) (hg _))
      exact h₂.comp (K := 𝓡 3) (P := W') (hg' _)

end Canon.Smoothing

end
