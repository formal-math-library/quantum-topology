/-
The steps of the pair on a middle level of genus two.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.Setting
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.Kampen
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.PuncturedBand
import Canon.Lemmas.Surface.PlaneChartsCurve
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.RegularExterior
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Position
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.Adjacent
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.Band
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.Central
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.Commutative
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.Slide

/-!
# The steps of the pair on a middle level

On a middle level of genus two whose sides have free groups of rank two the two sides are free
sides of the level off the curve, the pushoff of a carried regular fibre is central there, and
the theorem of van Kampen holds in kernel form across the band of the level; so killing the
circles of two discs leaves a commutative group, and the band step holds on both sides.

## Main results

* `Manifold3.SeifertIsotopy.isCommutativeOff_level`
* `Manifold3.SeifertIsotopy.exists_band_disc_middle`
* `Manifold3.SeifertIsotopy.exists_isPair_middle`: the pair from the discs and the grid.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M]

/-- A loop in an embedded disc of a set is null in the set. -/
theorem homotopic_refl_of_mem_disc {A D : Set M} {L : Set M} (hD : IsSideDisc L A D) {c : Set M}
    (hc : c ⊆ D) (y : A) (q : Path y y) (hq : ∀ t, (q t : M) ∈ c) :
    q.Homotopic (Path.refl y) := by
  obtain ⟨e⟩ := hD.1.1.nonempty_homeomorph
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace D := e.contractibleSpace
  have hy : (y : M) ∈ D := by simpa using hc (hq 0)
  let q' : Path (⟨y, hy⟩ : D) ⟨y, hy⟩ :=
    { toFun := fun t => ⟨q t, hc (hq t)⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have h := (SimplyConnectedSpace.paths_homotopic q' (Path.refl _)).map
    (ContinuousMap.inclusion hD.2)
  exact Path.Homotopic.of_forall_eq (p' := q'.map (ContinuousMap.inclusion hD.2).continuous)
    (q' := (Path.refl (⟨y, hy⟩ : D)).map (ContinuousMap.inclusion hD.2).continuous)
    (fun t => rfl) (fun t => rfl) h

/-- In a connected space the first of two closed sets that cover and meet in a connected set is
preconnected. -/
theorem isPreconnected_of_isConnected_inter [PreconnectedSpace M] {A A' : Set M}
    (hA : IsClosed A) (hA' : IsClosed A') (hu : A ∪ A' = univ) (hi : IsConnected (A ∩ A')) :
    IsPreconnected A := by
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro P Q hP hQ hsub hdis
  have key : ∀ P Q : Set M, IsClosed P → IsClosed Q → A ⊆ P ∪ Q → A ∩ (P ∩ Q) = ∅ →
      A ∩ A' ⊆ P → A ⊆ P := by
    intro P Q hP hQ hsub hdis hAP y hy
    have hu' : (univ : Set M) ⊆ (A' ∪ A ∩ P) ∪ A ∩ Q := fun z _ => by
      rcases hu.symm.subset (mem_univ z) with hz | hz
      · rcases hsub hz with hz' | hz'
        exacts [Or.inl (Or.inr ⟨hz, hz'⟩), Or.inr ⟨hz, hz'⟩]
      · exact Or.inl (Or.inl hz)
    have hd : univ ∩ ((A' ∪ A ∩ P) ∩ (A ∩ Q)) = ∅ := by
      refine subset_empty_iff.1 fun z ⟨_, hz, hzA, hzQ⟩ => ?_
      exact hdis.subset ⟨hzA, hz.elim (fun h => hAP ⟨hzA, h⟩) And.right, hzQ⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_univ _ _
        (hA'.union (hA.inter hP)) (hA.inter hQ) hu' hd with h | h
    · exact (h (mem_univ y)).elim (fun h' => hAP ⟨hy, h'⟩) And.right
    · obtain ⟨z, hz⟩ := hi.nonempty
      exact (hdis.subset ⟨hz.1, hAP hz, (h (mem_univ z)).2⟩).elim
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hi.isPreconnected P Q hP hQ
      (inter_subset_left.trans hsub)
      (subset_empty_iff.1 ((inter_subset_inter_left _ inter_subset_left).trans hdis.subset)) with
    h | h
  · exact Or.inl (key P Q hP hQ hsub hdis h)
  · exact Or.inr (key Q P hQ hP (by rwa [union_comm]) (by rwa [inter_comm Q]) h)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]

omit [T2Space M] [CompactSpace M] in
/-- The side below a regular level with connected level is path connected. -/
theorem isPathConnected_sublevel {h : M → ℝ} {t : ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hc : IsConnected (h ⁻¹' {t})) :
    IsPathConnected (h ⁻¹' Iic t) := by
  have hA : IsPreconnected (h ⁻¹' Iic t) := by
    refine isPreconnected_of_isConnected_inter (A' := h ⁻¹' Ici t)
      (isClosed_Iic.preimage hh.continuous) (isClosed_Ici.preimage hh.continuous) ?_ ?_
    · rw [← preimage_union, Iic_union_Ici, preimage_univ]
    · rw [← preimage_inter, Iic_inter_Ici, Icc_self]
      exact hc
  have : ConnectedSpace (h ⁻¹' Iic t) := isConnected_iff_connectedSpace.1
    ⟨hc.nonempty.mono (preimage_mono fun x hx => le_of_eq hx), hA⟩
  obtain ⟨_, -⟩ := exists_chartedSpace_side hh hreg
  have : LocallyPathConnectedSpace (EuclideanHalfSpace 3) := by
    have : Convex ℝ {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ x 0} :=
      convex_halfSpace_ge ⟨fun x y => rfl, fun a x => rfl⟩ 0
    exact this.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (h ⁻¹' Iic t) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) _
  exact isPathConnected_iff_pathConnectedSpace.2
    (pathConnectedSpace_iff_connectedSpace.2 inferInstance)

variable {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  {B : SeifertBlocks o α β a b} {hβ : ∀ i, 0 < β i} {I : SeifertSymbol} {ε : ℝ}

/-- A carried regular fibre is an essential simple loop. -/
theorem exists_essential_carried_core (hI : I.IsNormalised)
    (hB : (B.fibration hβ).HasInvariants o I) (hsmall : I.IsSmallBase)
    {W : (B.fibration hβ).FibredTube} (hW : W.α = 1) (g : M ≃ₜ M) {γ : Set M}
    (hγ : γ = g '' W.core) :
    ∃ e : C(Circle, M), Injective e ∧ range e = γ ∧ ¬e.Nullhomotopic := by
  refine ⟨(g : C(M, M)).comp (SeifertFibration.coreLoop W),
    g.injective.comp (SeifertFibration.injective_coreLoop W), ?_, fun hn => ?_⟩
  · rw [ContinuousMap.coe_comp, range_comp, SeifertFibration.range_coreLoop, hγ]
    rfl
  · refine SeifertFibration.not_nullhomotopic_coreLoop_regular hI hB hsmall W hW ?_
    have := hn.comp_right (g.symm : C(M, M))
    rwa [← ContinuousMap.comp_assoc, show (g.symm : C(M, M)).comp (g : C(M, M)) =
      ContinuousMap.id M from ContinuousMap.ext g.symm_apply_apply,
      ContinuousMap.id_comp] at this

/-- **Killing the circles of two discs leaves a commutative group, on a middle level.** -/
theorem isCommutativeOff_level (hI : I.IsNormalised) (hB : (B.fibration hβ).HasInvariants o I)
    (hsmall : I.IsSmallBase) (hs : B.IsSweep ε) {W : (B.fibration hβ).FibredTube} (hW : W.α = 1)
    (g : M ≃ₜ M) {t : ℝ}
    (ht : t ∈ Ioo (SeifertBlocks.Sweep.lowSaddle ε) (SeifertBlocks.Sweep.highSaddle ε))
    {L A₀ A₁ γ : Set M} (hL : L = B.height ε ⁻¹' {t}) (hA₀ : A₀ = B.height ε ⁻¹' Iic t)
    (hA₁ : A₁ = B.height ε ⁻¹' Ici t) (hγ : γ = g '' W.core) (hsub : γ ⊆ L)
    (hpow : IsProperPowerCurve A₀ γ) (hgenus : GenusTwoSides (B.height ε) t)
    {p : Set M × Set M} (hp : p ∈ ({(A₀, A₁), (A₁, A₀)} : Set (Set M × Set M))) {m m' : Set M}
    (hm : IsSideDisc L p.1 m) (hmc : IsPreconnected (L \ m)) (hmγ : Disjoint m γ)
    (hm' : IsSideDisc L p.2 m') (hm'c : IsPreconnected (L \ m')) (hm'γ : Disjoint m' γ) :
    IsCommutativeOff (L \ γ) (m ∩ L) (m' ∩ L) := by
  subst hL hA₀ hA₁
  set h := B.height ε with hh'
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h := B.contMDiff_height ε
  obtain ⟨h1, -, h3⟩ := hs.values_ordered
  obtain ⟨δ, Θ, hΘ, -, hreg'⟩ :=
    hs.exists_isBandFlow (t := t) ⟨h1.trans ht.1, ht.2.trans h3⟩ ht.1.ne' ht.2.ne
  have hreg : ∀ x, h x = t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0 := fun x hx =>
    hreg' x (show |h x - t| ≤ δ by rw [hx, sub_self, abs_zero]; exact hΘ.pos.le)
  -- the curve
  have hess := exists_essential_carried_core hI hB hsmall hW g hγ
  have hγc : IsClosed γ := by
    obtain ⟨e, -, he, -⟩ := hess
    exact he ▸ (isCompact_range e.continuous).isClosed
  have htype := hgenus.isOfType
  have hLc : IsConnected (h ⁻¹' {t}) :=
    isConnected_iff_connectedSpace.2 htype.connectedSpace
  -- the two sides
  have hneg : ∀ x, -h x = -t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => -h z) x ≠ 0 := fun x hx => by
    rw [show (fun z => -h z) = -h from rfl, mfderiv_neg]
    exact neg_ne_zero.2 (hreg x (neg_inj.1 hx))
  have hIci : h ⁻¹' Ici t = (fun z => -h z) ⁻¹' Iic (-t) := by ext; simp
  have side₀ : IsFreeSide (h ⁻¹' {t}) γ (h ⁻¹' Iic t) :=
    { subset := preimage_mono fun x hx => le_of_eq hx
      isPathConnected := isPathConnected_sublevel hh hreg hLc
      free := hgenus.free_lo
      surjective := hgenus.surjective_lo
      ker_le := ker_map_le_ker_map_compl hΘ hh.continuous hsub hγc (fun _ hy => hy)
        (fun _ hy => hy.1) _ _ }
  have side₁ : IsFreeSide (h ⁻¹' {t}) γ (h ⁻¹' Ici t) :=
    { subset := preimage_mono fun x hx => ge_of_eq hx
      isPathConnected := by
        rw [hIci]
        refine isPathConnected_sublevel hh.neg hneg ?_
        convert hLc using 1
        ext; simp
      free := hgenus.free_hi
      surjective := hgenus.surjective_hi
      ker_le := ker_map_le_ker_map_compl hΘ.neg hh.continuous.neg
        (fun y hy => by simpa using hsub hy) hγc (fun _ hy => neg_le_neg hy)
        (fun _ hy => by simpa using hy.1) _ _ }
  have hcentral := hasCentralPushoff_of_level hI hB hsmall hs hW g hγ ht hsub hpow
  -- the level off the curve is path connected
  have cut : ∀ {A D : Set M}, IsSideDisc (h ⁻¹' {t}) A D → IsPreconnected (h ⁻¹' {t} \ D) →
      Disjoint D γ → ∃ Ψ b, UnrolledPosition (h ⁻¹' {t}) (h ⁻¹' {t} \ γ) (D ∩ h ⁻¹' {t}) cutData Ψ ∧
        IsCuffBand (h ⁻¹' {t}) γ cutData Ψ b :=
    fun hD hDc hDγ => exists_unrolledPosition htype hD.1 hDc hDγ hsub hess
  have hFc : IsPathConnected (h ⁻¹' {t} \ γ) := by
    obtain ⟨Ψ, -, hΨ, -⟩ := cut hm hmc hmγ
    have hset : gridStrips = cutData.holesᶜ :=
      Set.ext fun _ => mem_gridStrips_iff_notMem_holes
    rw [← hΨ.image_eq, ← hset]
    exact IsTorusUnrolling.isPathConnected_gridStrips.image' (hΨ.continuousOn.mono hset.subset)
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  rcases hp with rfl | rfl
  · exact isCommutativeOff_of_sides side₀ side₁ hcentral (cut hm hmc hmγ) (cut hm' hm'c hm'γ)
      (homotopic_refl_of_mem_disc hm inter_subset_left)
      (homotopic_refl_of_mem_disc hm' inter_subset_left)
      fun x G _ ψ ψ' hagree => ker_map_compl_le_ker_comp hΘ hh.continuous hsub hγc subset_rfl
        subset_rfl rfl hFc _ _ _ x ψ ψ' hagree
  · exact isCommutativeOff_of_sides side₁ side₀ hcentral (cut hm hmc hmγ) (cut hm' hm'c hm'γ)
      (homotopic_refl_of_mem_disc hm inter_subset_left)
      (homotopic_refl_of_mem_disc hm' inter_subset_left)
      fun x G _ ψ ψ' hagree => ker_map_compl_le_ker_comp (A' := h ⁻¹' Iic t) hΘ.neg
        hh.continuous.neg (fun y hy => by simpa using hsub hy) hγc hIci.symm.subset
        (fun y hy => by simpa using hy) (by ext; simp [h]) hFc _ _ _ x ψ ψ' hagree

omit [ConnectedSpace M] in
/-- **The band, on a middle level**, with the curve passing its circle. -/
theorem exists_band_disc_middle (hs : B.IsSweep ε) {t : ℝ}
    (ht : t ∈ Ioo (SeifertBlocks.Sweep.lowSaddle ε) (SeifertBlocks.Sweep.highSaddle ε))
    {L A₀ A₁ γ : Set M} (hL : L = B.height ε ⁻¹' {t}) (hA₀ : A₀ = B.height ε ⁻¹' Iic t)
    (hA₁ : A₁ = B.height ε ⁻¹' Ici t) (hsub : γ ⊆ L)
    (hess : ∃ e : C(Circle, M), Injective e ∧ range e = γ ∧ ¬e.Nullhomotopic)
    (htype : Surface.IsOfType ↥L 2 0 0) {p : Set M × Set M} (hp : p ∈ ({(A₀, A₁), (A₁, A₀)} : Set (Set M × Set M))) {n n' : Set M}
    (hn : IsSideDisc L p.1 n) (hnc : IsPreconnected (L \ n)) (hnγ : Disjoint n γ)
    (hn' : IsSideDisc L p.2 n') (hn'γ : Disjoint n' γ) {g : GridData} {Ψ : ℝ × ℝ → M}
    (hΨ : GridPosition L (L \ γ) (n ∩ L) (n' ∩ L) g Ψ) (hg : g.IsSideBySide) :
    ∃ D, IsSideDisc L p.2 D ∧ Disjoint D γ ∧ IsVerticalPair L n D ∧ (n ∩ D ∩ L).ncard = 2 ∧
      IsPassable L D γ := by
  subst hA₀ hA₁
  obtain ⟨h1, -, h3⟩ := hs.values_ordered
  obtain ⟨δ, Θ, hΘ, -, hreg'⟩ :=
    hs.exists_isBandFlow (t := t) ⟨h1.trans ht.1, ht.2.trans h3⟩ ht.1.ne' ht.2.ne
  have hreg : ∀ x, B.height ε x = t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (B.height ε) x ≠ 0 := fun x hx =>
    hreg' x (by rw [hx, sub_self, abs_zero]; exact hΘ.pos.le)
  obtain ⟨_, b, -, hb⟩ := exists_unrolledPosition htype hn.1 hnc hnγ hsub hess
  obtain ⟨e₀, he₀, hmid⟩ := hb.exists_openBand (hL ▸ hasPlaneCharts_level (B.contMDiff_height ε) hreg)
  obtain ⟨e, hei, he, hen⟩ := hess
  let e' : C(Circle, ↥L) := ⟨fun u => ⟨e u, hsub (he.subset (mem_range_self u))⟩, by fun_prop⟩
  have hcharts : Port.HasPlaneCharts ↥L :=
    hL ▸ hasPlaneCharts_level (B.contMDiff_height ε) hreg
  have hbound : ∀ C : Set ↥L, Surface.IsContractibleCurve C → Surface.BoundsDisk C :=
    fun _ hC => hC.boundsDisk_of_hasPlaneCharts hcharts
  have hen' : ¬e'.Nullhomotopic := fun hh =>
    hen (hh.comp_right (⟨Subtype.val, continuous_subtype_val⟩ : C(↥L, M)))
  have hneg : ∀ x, -B.height ε x = -t →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => -B.height ε z) x ≠ 0 := fun x hx => by
    rw [show (fun z => -B.height ε z) = -B.height ε from rfl, mfderiv_neg]
    exact neg_ne_zero.2 (hreg x (neg_inj.1 hx))
  have hL' : L = (fun z => -B.height ε z) ⁻¹' {-t} := hL.trans (by ext; simp)
  have hIci : B.height ε ⁻¹' Ici t = (fun z => -B.height ε z) ⁻¹' Iic (-t) := by ext; simp
  -- the curve passes the ellipse
  have hpass : ∀ {h' : M → ℝ} {t' : ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h' →
      (∀ x, h' x = t' → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h' x ≠ 0) → L = h' ⁻¹' {t'} → n ⊆ h' ⁻¹' Iic t' →
      ∀ {D : Set M} {Λ : AddSubgroup (ℤ × ℤ)} {Φ : ℝ × ℝ → M},
        GridPosition L (L \ γ) (n ∩ L) (n' ∩ L) (bandData Λ) Φ →
        (∀ x ∈ γ, connectedComponentIn (L \ D) x ⊆ γ ∪ Φ '' bandInner Λ) → IsPassable L D γ :=
    fun hh' hreg' hL'' hnA _ _ _ hΦ hsubD _ x hx => by
      obtain ⟨k, hk, hkL, hkd⟩ := exists_pass_band hΦ hh' hreg' hL'' hsub he₀ hmid
        ⟨e, hei, he, hen⟩ hn.1.1 hnA hnγ
      exact ⟨k, hk, hkL, hkd.mono_right (hsubD x hx)⟩
  rcases hp with rfl | rfl
  · rw [hIci] at hn' ⊢
    obtain ⟨D, hD, hDγ, hv, h2, Λ, Φ, hΦ, hsubD⟩ := exists_band_disc_level
      (B.contMDiff_height ε).neg hneg hL' hcharts hbound hsub e' he hen' hn.1.1 hnc hn' hnγ hn'γ
      hΨ hg
    exact ⟨D, hD, hDγ, hv, h2, hpass (B.contMDiff_height ε) hreg hL hn.2 hΦ hsubD⟩
  · obtain ⟨D, hD, hDγ, hv, h2, Λ, Φ, hΦ, hsubD⟩ := exists_band_disc_level
      (B.contMDiff_height ε) hreg hL hcharts hbound hsub e' he hen' hn.1.1 hnc hn' hnγ hn'γ hΨ hg
    exact ⟨D, hD, hDγ, hv, h2,
      hpass (B.contMDiff_height ε).neg hneg hL' (hn.2.trans hIci.le) hΦ hsubD⟩

/-- **The pair on a middle level, from the discs and the grid.** -/
theorem exists_isPair_middle (hI : I.IsNormalised) (hB : (B.fibration hβ).HasInvariants o I)
    (hsmall : I.IsSmallBase) (hs : B.IsSweep ε) {W : (B.fibration hβ).FibredTube} (hW : W.α = 1)
    (g : M ≃ₜ M) {t : ℝ}
    (ht : t ∈ Ioo (SeifertBlocks.Sweep.lowSaddle ε) (SeifertBlocks.Sweep.highSaddle ε))
    {L A₀ A₁ γ : Set M} (hL : L = B.height ε ⁻¹' {t}) (hA₀ : A₀ = B.height ε ⁻¹' Iic t)
    (hA₁ : A₁ = B.height ε ⁻¹' Ici t) (hγ : γ = g '' W.core) (hsub : γ ⊆ L)
    (hpow : IsProperPowerCurve A₀ γ) (hgenus : GenusTwoSides (B.height ε) t)
    (hdisc : ∀ p ∈ ({(A₀, A₁), (A₁, A₀)} : Set (Set M × Set M)),
      ∃ m, IsSideDisc L p.1 m ∧ IsPreconnected (L \ m) ∧ Disjoint m γ)
    (hgrid : ∀ p ∈ ({(A₀, A₁), (A₁, A₀)} : Set (Set M × Set M)), ∀ m m',
      IsSideDisc L p.1 m → IsPreconnected (L \ m) → Disjoint m γ →
      IsSideDisc L p.2 m' → IsPreconnected (L \ m') → Disjoint m' γ →
      IsCommutativeOff (L \ γ) (m ∩ L) (m' ∩ L) →
      ∃ n n', IsSideDisc L p.1 n ∧ IsPreconnected (L \ n) ∧ Disjoint n γ ∧
        IsSideDisc L p.2 n' ∧ IsPreconnected (L \ n') ∧ Disjoint n' γ ∧
        ∃ gd Ψ, GridPosition L (L \ γ) (n ∩ L) (n' ∩ L) gd Ψ) :
    ∃ D D', IsPair L A₀ A₁ D D' ∧ Disjoint (D ∪ D') γ ∧ IsPassable L D γ ∧
      IsPassable L D' γ := by
  have hess : ∃ e : C(Circle, M), Injective e ∧ range e = γ ∧ ¬e.Nullhomotopic :=
    exists_essential_carried_core hI hB hsmall hW g hγ
  exact exists_isPair_of_steps A₀ A₁ rfl hdisc
    (fun p h m m' h₁ h₂ h₃ h₄ h₅ h₆ =>
      isCommutativeOff_level hI hB hsmall hs hW g ht hL hA₀ hA₁ hγ hsub hpow hgenus h
        h₁ h₂ h₃ h₄ h₅ h₆)
    hgrid
    (fun p _ n n' h₁ _ h₃ h₄ _ h₆ hcomm gd Ψ hΨ =>
      isSideBySide_or_transpose_of_isSideDisc h₁ h₃ h₄ h₆ hcomm hΨ)
    (fun p h n n' h₁ h₂ h₃ h₄ _ h₆ gd Ψ hΨ hg =>
      exists_band_disc_middle hs ht hL hA₀ hA₁ hsub hess (hL ▸ hgenus.isOfType) h h₁ h₂ h₃ h₄ h₆
        hΨ hg)

end Manifold3.SeifertIsotopy

end
