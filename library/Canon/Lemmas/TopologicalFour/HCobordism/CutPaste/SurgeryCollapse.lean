/-
The collapse of a surgery on circles which bound flat discs.
-/
import Canon.Lemmas.TopologicalFour.HCobordism.CutPaste.DiscCollapse
import Canon.Lemmas.TopologicalFour.HCobordism.Handles.CircleSurgery

/-!
# Surgery on circles bounding flat discs

Let `X` be the surgery of `M` on the circles of the tubes `τ j`, and suppose that there are
disjoint open embeddings `Ψ j : ℂ × ℂ → M` in which, near the circle, the tube is the standard
tube `stdTube k` of the unit circle of the axis: its first fibre coordinate points into the unit
disc and the two others turn `k` times.  Then `X` collapses to `M`: the belt sphere and the
sphere which consists of a disc of the handle and the flat disc form one piece, and off the
pieces the collapse is a diffeomorphism.

## Main definitions and results

* `TopologicalFour.CutPaste.stdTube`: the standard tubes.
* `TopologicalFour.CutPaste.surgeryPiece`: the piece of a circle, `handleDisc` its part in the
  handle.
* `TopologicalFour.CutPaste.exists_isSmoothCollapse_surgery`: the collapse.
-/

open Function Set Metric Filter TopologicalFour.HCobordism
open scoped Manifold ContDiff Topology

noncomputable section

namespace TopologicalFour.CutPaste

/-- The first fibre vector of a tube. -/
def inwardVector : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The standard tube of the unit circle of the axis, with `k` turns. -/
def stdTube (k : ℤ) (p : TubeModel) : ℂ × ℂ :=
  ((1 - p.2 0) • (p.1 : ℂ), ((p.1 ^ k : Circle) : ℂ) * (p.2 1 + p.2 2 * Complex.I))

theorem stdTube_zero (k : ℤ) (u : Circle) : stdTube k (u, 0) = ((u : ℂ), 0) := by
  simp [stdTube]

theorem stdTube_inward (k : ℤ) (u : Circle) (r : ℝ) :
    stdTube k (u, r • (inwardVector : EuclideanSpace ℝ (Fin 3))) = ((1 - r) • (u : ℂ), 0) := by
  simp [stdTube, inwardVector]

theorem continuous_stdTube (k : ℤ) : Continuous (stdTube k) := by
  have hu : Continuous fun u : Circle => ((u ^ k : Circle) : ℂ) :=
    continuous_subtype_val.comp (continuous_zpow k)
  have h1 : Continuous fun p : TubeModel => (1 - p.2 0) • (p.1 : ℂ) := by fun_prop
  have h2 : Continuous fun p : TubeModel => ((p.2 1 : ℝ) : ℂ) + (p.2 2 : ℝ) * Complex.I := by
    fun_prop
  exact h1.prodMk ((hu.comp continuous_fst).mul h2)

theorem exists_smul_circle (z : ℂ) : ∃ u : Circle, z = ‖z‖ • (u : ℂ) := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨1, by simp⟩
  · exact ⟨⟨‖z‖⁻¹ • z, by simp [Submonoid.unitSphere, hz]⟩, by simp [hz]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M]
  {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace H X] [IsManifold I 1 X] {ι : Type*}
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I X}
  {τ : ι → TubeModel → M} {σ : ι → HandleModel → X} {i : X → M} {Ψ : ι → ℂ × ℂ → M}

/-- The belt sphere of a handle and what lies over the flat disc of its circle. -/
def surgeryPiece (σ : ι → HandleModel → X) (i : X → M) (Ψ : ι → ℂ × ℂ → M) (j : ι) : Set X :=
  σ j '' ({0} ×ˢ univ) ∪ (beltSet σ)ᶜ ∩ i ⁻¹' (Ψ j '' flatDisc)

omit [IsManifold I 1 M] [IsManifold I 1 X] [ChartedSpace H M] [ChartedSpace H X] [T2Space M]
  [T2Space X] [TopologicalSpace M] [TopologicalSpace X] in
theorem beltSet_subset_iUnion : beltSet σ ⊆ ⋃ j, surgeryPiece σ i Ψ j :=
  iUnion_mono fun _ => subset_union_left

omit [T2Space X] [T2Space M] in
/-- Over the flat disc near the circle lies the disc `(z, inwardVector)` of the handle. -/
theorem handleDisc_of_germ (h : IsCircleSurgery o o' τ σ i) {k : ι → ℤ} {δ : ℝ}
    (hgerm : ∀ j u x, ‖x‖ ≤ δ → τ j (u, x) = Ψ j (stdTube (k j) (u, x))) (j : ι) {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ δ) (u : Circle) :
    i (σ j (r • (u : ℂ), inwardVector)) = Ψ j ((1 - r) • (u : ℂ), 0) := by
  rw [h.apply_handle j u inwardVector r hr, hgerm j u _ (by
    rwa [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere, mul_one]), stdTube_inward]

omit [T2Space M] in
/-- A piece is the belt, a disc of the handle and the part of the flat disc away from the
circle. -/
theorem isCompact_surgeryPiece [Finite ι] (h : IsCircleSurgery o o' τ σ i) {k : ι → ℤ} {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hΨ : ∀ j, Continuous (Ψ j)) (hinj : ∀ j k p q, Ψ j p = Ψ k q → j = k ∧ p = q)
    (hgerm : ∀ j u x, ‖x‖ ≤ δ → τ j (u, x) = Ψ j (stdTube (k j) (u, x))) (j : ι) :
    IsCompact (surgeryPiece σ i Ψ j) := by
  classical
  have hτ0 : ∀ l u, τ l (u, 0) = Ψ l ((u : ℂ), 0) := fun l u => by
    rw [hgerm l u 0 (by simpa using hδ.le), stdTube_zero]
  set D := Ψ j '' (closedBall (0 : ℂ) (1 - δ) ×ˢ {0}) with hD
  have hDcore : D ⊆ (coreSet τ)ᶜ := by
    rintro _ ⟨⟨z, w⟩, ⟨hz, -⟩, rfl⟩ hc
    obtain ⟨l, ⟨u, x⟩, ⟨-, rfl⟩, e⟩ := mem_iUnion.1 hc
    rw [hτ0] at e
    obtain ⟨-, e⟩ := hinj _ _ _ _ e
    rw [← (Prod.ext_iff.1 e).1, mem_closedBall_zero_iff, Circle.norm_coe] at hz
    linarith
  have : Nonempty X := ⟨σ j (0, inwardVector)⟩
  set g := invFunOn i (beltSet σ)ᶜ
  have hgm : ∀ y ∈ (coreSet τ)ᶜ, g y ∈ (beltSet σ)ᶜ := fun y hy =>
    invFunOn_mem (h.bijOn.surjOn hy)
  have hgi : ∀ y ∈ (coreSet τ)ᶜ, i (g y) = y := fun y hy => invFunOn_eq (h.bijOn.surjOn hy)
  have hg : ContinuousOn g D := fun y hy => by
    have hl := h.localDiffeo ⟨g y, hgm y (hDcore hy)⟩
    obtain ⟨e, he, hie⟩ := hl
    have he' : y ∈ e.target := by
      rw [← hgi y (hDcore hy), hie he]; exact e.map_source he
    have hes : e.symm y = g y := by
      have h' : e.symm (e (g y)) = g y := e.left_inv he
      rwa [← hie he, hgi y (hDcore hy)] at h'
    have hbo : IsOpen (beltSet σ)ᶜ :=
      (isCompact_beltSet fun l => (h.handle l).contMDiff.continuous).isClosed.isOpen_compl
    have hc : ContinuousAt e.symm y :=
      (e.contMDiffOn_invFun.continuousOn).continuousAt (e.open_target.mem_nhds he')
    refine ContinuousWithinAt.congr_of_eventuallyEq hc.continuousWithinAt ?_ hes.symm
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (e.open_target.mem_nhds he'),
      nhdsWithin_le_nhds (hc.preimage_mem_nhds (by rw [hes]; exact hbo.mem_nhds (hgm y (hDcore hy))))]
      with y' hy' hy't hy'b
    exact h.bijOn.injOn (hgm y' (hDcore hy')) hy'b
      ((hgi y' (hDcore hy')).trans ((hie (e.map_target hy't)).trans (e.right_inv hy't)).symm)
  have hDc : IsCompact D :=
    ((isCompact_closedBall 0 _).prod isCompact_singleton).image (hΨ j)
  have hcont := (h.handle j).contMDiff.continuous
  have key : surgeryPiece σ i Ψ j = σ j '' ({0} ×ˢ univ) ∪
      σ j '' (closedBall 0 δ ×ˢ {inwardVector}) ∪ g '' D := by
    ext x
    constructor
    · rintro (hx | ⟨hxb, ⟨z, w⟩, hzw, he⟩)
      · exact Or.inl (Or.inl hx)
      obtain ⟨hz, rfl⟩ := mem_flatDisc.1 hzw
      simp only at hz
      have hcore : i x ∉ coreSet τ := h.bijOn.mapsTo hxb
      by_cases hzd : ‖z‖ ≤ 1 - δ
      · exact Or.inr ⟨i x, he ▸ ⟨(z, 0), ⟨mem_closedBall_zero_iff.2 hzd, rfl⟩, rfl⟩,
          h.bijOn.injOn (hgm _ hcore) hxb (hgi _ hcore)⟩
      · obtain ⟨u, hu⟩ := exists_smul_circle z
        have hz1 : ‖z‖ < 1 := hz.lt_of_ne fun e1 => hcore (mem_iUnion.2
          ⟨j, (u, 0), ⟨trivial, rfl⟩, by rw [hτ0, ← he, hu, e1, one_smul]⟩)
        refine Or.inl (Or.inr ⟨((1 - ‖z‖) • (u : ℂ), inwardVector), ⟨mem_closedBall_zero_iff.2 ?_,
          rfl⟩, h.bijOn.injOn ?_ hxb ?_⟩)
        · rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith)]; linarith
        · exact h.handle_notMem_beltSet (smul_ne_zero (sub_ne_zero.2 hz1.ne') (Circle.coe_ne_zero u))
        · rw [handleDisc_of_germ h hgerm j (by linarith) (by linarith), sub_sub_cancel, ← hu, he]
    · rintro ((hx | ⟨⟨z, v⟩, ⟨hz, rfl⟩, rfl⟩) | ⟨y, hy, rfl⟩)
      · exact Or.inl hx
      · rcases eq_or_ne z 0 with rfl | hz0
        · exact Or.inl (mem_image_of_mem _ ⟨rfl, trivial⟩)
        · obtain ⟨u, hu⟩ := exists_smul_circle z
          refine Or.inr ⟨h.handle_notMem_beltSet hz0, ((1 - ‖z‖) • (u : ℂ), 0), mem_flatDisc.2
            ⟨?_, rfl⟩, ?_⟩
          · rw [mem_closedBall_zero_iff] at hz
            rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith)]
            linarith [norm_nonneg z]
          · conv_rhs => rw [hu]
            exact (handleDisc_of_germ h hgerm j (norm_pos_iff.2 hz0)
              (mem_closedBall_zero_iff.1 hz) u).symm
      · refine Or.inr ⟨hgm y (hDcore hy), ?_⟩
        obtain ⟨⟨z, w⟩, ⟨hz, rfl⟩, rfl⟩ := hy
        exact ⟨(z, 0), mem_flatDisc.2 ⟨(mem_closedBall_zero_iff.1 hz).trans (by linarith), rfl⟩,
          (hgi _ (hDcore ⟨(z, 0), ⟨hz, rfl⟩, rfl⟩)).symm⟩
  rw [key]
  exact (((isCompact_singleton.prod isCompact_univ).image hcont).union
    (((isCompact_closedBall 0 δ).prod isCompact_singleton).image hcont)).union
      (hDc.image_of_continuousOn hg)

/-- A surgery on circles which bound flat discs collapses to the manifold: each piece consists of
the belt sphere and the sphere over the disc, and off compact neighbourhoods of the discs the
collapse is the map of the surgery. -/
theorem exists_isSmoothCollapse_surgery [Finite ι] (h : IsCircleSurgery o o' τ σ i) {k : ι → ℤ}
    (hΨ : ∀ j, IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I ∞ (Ψ j))
    (hinj : ∀ j k p q, Ψ j p = Ψ k q → j = k ∧ p = q) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hgerm : ∀ j u x, ‖x‖ ≤ δ → τ j (u, x) = Ψ j (stdTube (k j) (u, x))) :
    ∃ c : X → M, IsSmoothCollapse o' o (surgeryPiece σ i Ψ) c ∧
      ∀ x ∉ beltSet σ, i x ∉ (⋃ j, Ψ j '' closedBall 0 2) → c x = i x := by
  classical
  obtain ⟨d, hd, hdΨ, hdout⟩ := exists_isSmoothCollapse_discs o hΨ hinj
  let c : X → M := fun x => if hx : ∃ j, x ∈ σ j '' ({0} ×ˢ univ) then Ψ hx.choose 0 else d (i x)
  have hcb : ∀ j v, c (σ j (0, v)) = Ψ j 0 := fun j v => by
    have hx : ∃ l, σ j (0, v) ∈ σ l '' ({0} ×ˢ univ) := ⟨j, (0, v), ⟨rfl, trivial⟩, rfl⟩
    obtain ⟨q, -, hq⟩ := hx.choose_spec
    simp only [c, dif_pos hx, (h.handle_eq _ _ _ _ hq).1]
  have hci : ∀ x ∉ beltSet σ, c x = d (i x) := fun x hx => dif_neg fun ⟨j, hj⟩ =>
    hx (mem_iUnion.2 ⟨j, hj⟩)
  have hdisc : ∀ j, ∀ x ∈ surgeryPiece σ i Ψ j, c x = Ψ j 0 := by
    rintro j x (⟨⟨z, v⟩, ⟨rfl, -⟩, rfl⟩ | ⟨hx, p, hp, he⟩)
    · exact hcb j v
    · rw [hci x hx, ← he, hdΨ, discPull_of_mem hp]
  have hoff : ∀ x, x ∉ (⋃ j, surgeryPiece σ i Ψ j) →
      x ∉ beltSet σ ∧ i x ∉ ⋃ j, Ψ j '' flatDisc := fun x hx => by
    have hb : x ∉ beltSet σ := fun hb => hx (beltSet_subset_iUnion hb)
    refine ⟨hb, fun hd' => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hd'
    exact hx (mem_iUnion.2 ⟨j, Or.inr ⟨hb, hj⟩⟩)
  have hbo : IsOpen (beltSet σ)ᶜ :=
    (isCompact_beltSet fun l => (h.handle l).contMDiff.continuous).isClosed.isOpen_compl
  have hnear : ∀ x ∉ beltSet σ, c =ᶠ[𝓝 x] d ∘ i := fun x hx =>
    (hbo.eventually_mem hx).mono hci
  have hint : ∀ j v, I.IsInteriorPoint (σ j v) := fun j v =>
    ((h.handle j v).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  refine ⟨c, ⟨⟨continuous_iff_continuousAt.2 fun x => ?_, fun y => ?_, fun x y => ?_⟩,
    fun j => isCompact_surgeryPiece h hδ hδ' (fun l => (hΨ l).contMDiff.continuous) hinj hgerm j,
    ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩, fun x hx hx' => by rw [hci x hx, hdout _ hx']⟩
  · by_cases hx : x ∈ beltSet σ
    · obtain ⟨j, ⟨z, v⟩, ⟨hz, -⟩, rfl⟩ := mem_iUnion.1 hx
      obtain rfl : z = 0 := hz
      have hG : ContinuousAt (fun p : HandleModel => c (σ j p)) (0, v) := by
        rw [ContinuousAt, hcb, _root_.tendsto_nhds]
        intro O hO h0
        have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ q ∈ (univ : Set (Circle × sphere
            (0 : EuclideanSpace ℝ (Fin 3)) 1)),
            Ψ j (discPull (stdTube (k j) (q.1, r • (q.2 : EuclideanSpace ℝ (Fin 3))))) ∈ O := by
          refine isCompact_univ.eventually_forall_of_forall_eventually fun q _ => ?_
          have hc' : Continuous fun a : ℝ × Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
              Ψ j (discPull (stdTube (k j) (a.2.1, a.1 • (a.2.2 : EuclideanSpace ℝ (Fin 3))))) :=
            (hΨ j).contMDiff.continuous.comp (contDiff_discPull.continuous.comp
              ((continuous_stdTube (k j)).comp (by fun_prop)))
          refine hc'.continuousAt.eventually_mem (hO.mem_nhds ?_)
          simpa [stdTube_zero, discPull_of_mem (p := ((q.1 : ℂ), 0))
            (mem_flatDisc.2 ⟨by simp [Circle.norm_coe], rfl⟩)] using h0
        have ht : Tendsto (fun p : HandleModel => ‖p.1‖) (𝓝 (0, v)) (𝓝 0) :=
          Continuous.tendsto' (by fun_prop) _ _ (by simp)
        filter_upwards [ht.eventually hev, ht.eventually (eventually_le_nhds hδ)] with ⟨z, v'⟩ hzO hzd
        rcases eq_or_ne z 0 with rfl | hz0
        · simpa [hcb] using h0
        obtain ⟨u, hu⟩ := exists_smul_circle z
        have hpos := norm_pos_iff.2 hz0
        have hval : c (σ j (z, v')) =
            Ψ j (discPull (stdTube (k j) (u, ‖z‖ • (v' : EuclideanSpace ℝ (Fin 3))))) := by
          rw [hci _ (h.handle_notMem_beltSet hz0)]
          conv_lhs => rw [hu, h.apply_handle j u v' _ hpos]
          rw [hgerm j u _ (by simpa [norm_smul] using hzd), hdΨ]
        simpa only [mem_preimage, hval] using hzO (u, v') trivial
      have hG' : Tendsto c (map (σ j) (𝓝 (0, v))) (𝓝 (c (σ j (0, v)))) :=
        tendsto_map'_iff.2 hG.tendsto
      exact hG'.mono_left ((h.handle j).isOpenMap.nhds_le (0, v))
    · refine ContinuousAt.congr ?_ (hnear x hx).symm
      exact hd.continuous.continuousAt.comp (h.localDiffeo ⟨x, hx⟩).contMDiffAt.continuousAt
  · obtain ⟨w, rfl⟩ := hd.surjective y
    by_cases hw : w ∈ coreSet τ
    · obtain ⟨j, ⟨u, x⟩, ⟨-, rfl⟩, rfl⟩ := mem_iUnion.1 hw
      refine ⟨σ j (0, inwardVector), ?_⟩
      rw [hcb, hgerm j u 0 (by simpa using hδ.le), stdTube_zero, hdΨ,
        discPull_of_mem (mem_flatDisc.2 ⟨by simp [Circle.norm_coe], rfl⟩)]
    · obtain ⟨x, hx, rfl⟩ := h.bijOn.surjOn hw
      exact ⟨x, hci x hx⟩
  · constructor
    · intro e
      by_cases hx : x ∈ ⋃ l, surgeryPiece σ i Ψ l <;>
        by_cases hy : y ∈ ⋃ l, surgeryPiece σ i Ψ l
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        obtain ⟨l, hl⟩ := mem_iUnion.1 hy
        rw [hdisc j x hj, hdisc l y hl] at e
        exact Or.inr ⟨j, hj, (hinj _ _ _ _ e).1 ▸ hl⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        obtain ⟨hyb, hyd⟩ := hoff y hy
        rw [hdisc j x hj, hci y hyb, show Ψ j 0 = d (Ψ j 0) by
          rw [hdΨ, discPull_of_mem (by simp [mem_flatDisc])]] at e
        exact absurd (hd.eq_of_apply_eq hyd e.symm ▸ mem_iUnion.2 ⟨j, 0, by simp [mem_flatDisc],
          rfl⟩) hyd
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
        obtain ⟨hxb, hxd⟩ := hoff x hx
        rw [hdisc j y hj, hci x hxb, show Ψ j 0 = d (Ψ j 0) by
          rw [hdΨ, discPull_of_mem (by simp [mem_flatDisc])]] at e
        exact absurd (hd.eq_of_apply_eq hxd e ▸ mem_iUnion.2 ⟨j, 0, by simp [mem_flatDisc],
          rfl⟩) hxd
      · obtain ⟨hxb, hxd⟩ := hoff x hx
        obtain ⟨hyb, hyd⟩ := hoff y hy
        rw [hci x hxb, hci y hyb] at e
        exact Or.inl (h.bijOn.injOn hxb hyb (hd.eq_of_apply_eq hxd e))
    · rintro (rfl | ⟨j, hj, hl⟩)
      · rfl
      · rw [hdisc j x hj, hdisc j y hl]
  · rintro j x (⟨v, -, rfl⟩ | ⟨hx, p, -, he⟩)
    · exact hint j v
    · exact ((h.localDiffeo ⟨x, hx⟩).isInteriorPoint_iff (by simp)).2
        (he ▸ ((hΨ j p).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint)
  · intro j x hx
    rw [hdisc j x hx]
    exact ((hΨ j 0).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  · obtain ⟨hxb, hxd⟩ := hoff x hx
    exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp I M
      (h.localDiffeo ⟨x, hxb⟩) (hd.isLocalDiffeomorphAt _ hxd)) (hnear x hxb).symm
  · obtain ⟨hxb, hxd⟩ := hoff x hx
    exact ((hd.preservesAt _ hxd).comp (h.preservesAt x hxb)
      ((hd.isLocalDiffeomorphAt _ hxd).contMDiffAt.mdifferentiableAt (by simp))
      ((h.localDiffeo ⟨x, hxb⟩).contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq
        (hnear x hxb).symm

end TopologicalFour.CutPaste

end
