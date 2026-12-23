/-
A fibration with the fibres of a fibred solid torus on its boundary is isotopic to it there
relative to the boundary.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.BaseLift
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.CappedRegion
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.DiscBase
import Canon.Lemmas.FundamentalGroup.CircleProduct
import Canon.Lemmas.Manifold3.SeifertFibred.TubeSection
import Canon.Lemmas.Manifold3.SeifertIsotopy.RestrictBase
import Canon.Lemmas.Manifold3.SeifertIsotopy.TorusRegular
import Canon.Lemmas.Manifold3.SeifertIsotopy.TorusStraighten
import Canon.Lemmas.Surface.SideCollar
import Canon.Lemmas.Topology.SurfaceHomogeneous
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.TubeOverDisc
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.SolidTorus

/-!
# Rigidity of fibred solid tori

Let a fibration have, on the boundary torus of a fibred solid torus of another one, the same
fibres.  The inside of the solid torus is then a union of its fibres, and its image in the space of
fibres is an open disc: every loop there lifts to the solid torus, where it is pushed to the
boundary.  The group of the inside being cyclic, at most one fibre there is exceptional, so the
solid torus is a fibred one of the second fibration too.  Straightened on the boundary, the two
differ by a homeomorphism fixed there, which is isotopic to the identity relative to the boundary.

## Main results

* `Manifold3.SeifertIsotopy.exists_fibredTube_of_boundary`
* `Manifold3.SeifertIsotopy.exists_isIsotopicToIdRel_rel_iff_of_boundary`
-/

open Set Function Topology Metric
open scoped Manifold unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] {S S₁ : SeifertFibration M}

variable [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The open part of a tube is dense in it. -/
theorem closure_openPart_eq_range (W : S.FibredTube) : closure W.openPart = range W.toFun := by
  rw [SeifertFibration.FibredTube.openPart, W.isClosedEmbedding.closure_image_eq]
  refine (congrArg _ (eq_univ_of_forall fun z => ?_)).trans image_univ
  have hball : ∀ w : ℂ, w ∈ closedBall (0 : ℂ) 1 →
      w ∈ closure (((↑) : closedBall (0 : ℂ) 1 → ℂ) '' {x | ‖(x : ℂ)‖ < 1}) := by
    intro w hw
    have : ((↑) : closedBall (0 : ℂ) 1 → ℂ) '' {x | ‖(x : ℂ)‖ < 1} = ball 0 1 := by
      ext v
      simp only [mem_image, mem_ofPred_eq, mem_ball_zero_iff]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx, fun hv => ⟨⟨v, mem_closedBall_zero_iff.2 hv.le⟩, hv, rfl⟩⟩
    rwa [this, closure_ball _ one_ne_zero]
  rw [show {x : closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ < 1} =
    {x : closedBall (0 : ℂ) 1 | ‖(x : ℂ)‖ < 1} ×ˢ univ from Set.ext fun x => by simp,
    closure_prod_eq, closure_univ]
  exact ⟨closure_subtype.2 (hball _ z.1.2), trivial⟩

omit [T2Space M] in
/-- The boundary of a tube is in the closure of the outside. -/
theorem range_diff_openPart_subset_closure (W : S.FibredTube) :
    range W.toFun \ W.openPart ⊆ closure (range W.toFun)ᶜ := by
  rintro x ⟨hx, hxo⟩
  rw [closure_compl, mem_compl_iff]
  intro hi
  refine hxo ⟨_, norm_fst_lt_one_of_boundary_eq_empty
    TopManifold.boundary_eq_empty_of_chartedSpace
    W.isClosedEmbedding.isEmbedding.toHomeomorph.symm isOpen_interior interior_subset hi, ?_⟩
  exact congrArg Subtype.val
    (W.isClosedEmbedding.isEmbedding.toHomeomorph.apply_symm_apply ⟨x, hx⟩)

omit [T2Space M] in
/-- A tube whose boundary has the fibres of a second fibration is a union of fibres of it, and so
is its open part. -/
theorem saturated_of_boundary (W : S.FibredTube)
    (hbd : ∀ x ∈ range W.toFun \ W.openPart, ∀ y, S.fibres x y ↔ S₁.fibres x y) :
    (∀ x ∈ W.openPart, ∀ y, S₁.fibres.r x y → y ∈ W.openPart) ∧
      ∀ x ∈ range W.toFun, ∀ y, S₁.fibres.r x y → y ∈ range W.toFun := by
  have hB : ∀ x ∈ range W.toFun \ W.openPart, ∀ y, S₁.fibres.r x y →
      y ∈ range W.toFun \ W.openPart := fun x hx y h => by
    have h' := (hbd x hx y).2 h
    refine ⟨W.mem_range_of_rel _ _ h' hx.1, fun hy => hx.2 ?_⟩
    exact W.mem_openPart_of_rel hy (S.fibres.symm h')
  have hO : ∀ x ∈ W.openPart, ∀ y, S₁.fibres.r x y → y ∈ W.openPart := by
    intro x hx y h
    refine IsPreconnected.subset_left_of_subset_union (s := {z | S₁.fibres.r z x}) W.isOpen_openPart
      W.isClosedEmbedding.isClosed_range.isOpen_compl ?_ (fun z hz => ?_)
      ⟨x, S₁.fibres.refl x, hx⟩ (S₁.isConnected_fibre x).isPreconnected (S₁.fibres.symm h)
    · exact disjoint_compl_right.mono_left (image_subset_range _ _)
    · by_contra hz'
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hz'
      exact (hB z ⟨hz'.2, hz'.1⟩ x hz).2 hx
  refine ⟨hO, fun x hx y h => ?_⟩
  by_cases hxo : x ∈ W.openPart
  · exact image_subset_range _ _ (hO x hxo y h)
  · exact (hB x ⟨hx, hxo⟩ y h).1

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] in
/-- The points of the boundary are those of the boundary torus. -/
theorem boundaryPoint_mem (W : S.FibredTube) (a : Circle × Circle) :
    W.boundaryPoint a ∈ range W.toFun \ W.openPart :=
  ⟨mem_range_self _, fun h => by
    have h' := W.toFun_mem_openPart_iff.1 h
    simp [Circle.norm_coe] at h'⟩

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The boundary is the image of the boundary torus. -/
theorem range_diff_openPart_subset_range_boundaryPoint (W : S.FibredTube) :
    range W.toFun \ W.openPart ⊆ range W.boundaryPoint := by
  rintro _ ⟨⟨z, rfl⟩, hz⟩
  have h1 : ‖(z.1 : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 z.1.2)
    (not_lt.1 fun h => hz (W.toFun_mem_openPart_iff.2 h))
  exact ⟨(⟨z.1, mem_sphere_zero_iff_norm.2 h1⟩, z.2), rfl⟩

omit [T2Space M] in
/-- The inside of the tube lies over an open set bounded by a curve of regular points, outside of
which lie points arbitrarily near the curve. -/
theorem exists_region_of_boundary (W : S.FibredTube)
    (hbd : ∀ x ∈ range W.toFun \ W.openPart, ∀ y, S.fibres x y ↔ S₁.fibres x y) :
    ∃ U : Set (Quotient S₁.fibres), IsOpen U ∧ S₁.fibreMk ⁻¹' U = W.openPart ∧
      S₁.fibreMk ⁻¹' closure U = range W.toFun ∧ Surface.IsSimpleClosedCurve (frontier U) ∧
      frontier U ⊆ closure (closure U)ᶜ ∧ frontier U ⊆ S₁.regularPart := by
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  have := S₁.t2Space_fibreSpace
  obtain ⟨hsatO, hsatR⟩ := saturated_of_boundary W hbd
  have hO : IsOpen W.openPart := W.isOpen_openPart
  set U : Set (Quotient S₁.fibres) := S₁.fibreMk '' W.openPart with hUdef
  have hU : IsOpen U := S₁.isOpenMap_fibreMk _ hO
  have hpreU : S₁.fibreMk ⁻¹' U = W.openPart := Subset.antisymm
    (fun x ⟨y, hy, e⟩ => hsatO y hy x (S₁.fibreMk_eq_iff.1 e)) (subset_preimage_image _ _)
  have hprecl : S₁.fibreMk ⁻¹' closure U = range W.toFun := by
    rw [S₁.isOpenMap_fibreMk.preimage_closure_eq_closure_preimage S₁.continuous_fibreMk, hpreU,
      closure_openPart_eq_range]
  have hprefr : S₁.fibreMk ⁻¹' frontier U = range W.toFun \ W.openPart := by
    rw [hU.frontier_eq, preimage_sdiff, hprecl, hpreU]
  have hTrel : ∀ a b, S₁.fibres (W.boundaryPoint a) (W.boundaryPoint b) ↔
      ∃ θ : Circle, b = (θ ^ W.p * a.1, θ ^ (W.α : ℤ) * a.2) := fun a b => by
    rw [← hbd _ (boundaryPoint_mem W a)]
    refine (W.rel_toFun_iff _ _).trans (exists_congr fun θ => ?_)
    simp [Prod.ext_iff, Subtype.ext_iff, solidTorusAct_fst, solidTorusAct_snd, Circle.ext_iff]
  have hTc : Continuous W.boundaryPoint := W.isClosedEmbedding.continuous.comp (by fun_prop)
  have hTi : Injective W.boundaryPoint := fun a b h => by
    have h' := W.isClosedEmbedding.injective h
    simp only [Prod.ext_iff, Subtype.ext_iff] at h'
    exact Prod.ext (Circle.ext h'.1) h'.2
  have hTreg : ∀ a, S₁.fibreMk (W.boundaryPoint a) ∈ S₁.regularPart :=
    mem_regularPart_of_fibredTorus hM W.isCoprime (Int.natCast_ne_zero.2 W.α_pos.ne') hTc hTi
      hTrel fun a y h => range_diff_openPart_subset_range_boundaryPoint W
        ⟨hsatR _ (boundaryPoint_mem W a).1 y h,
          fun hy => (boundaryPoint_mem W a).2 (hsatO y hy _ (S₁.fibres.symm h))⟩
  have hfrsub : frontier U ⊆ range (S₁.fibreMk ∘ W.boundaryPoint) := fun b hb => by
    obtain ⟨x, rfl⟩ := S₁.fibreMk_surjective b
    obtain ⟨a, rfl⟩ := range_diff_openPart_subset_range_boundaryPoint W (hprefr.subset hb)
    exact ⟨a, rfl⟩
  refine ⟨U, hU, hpreU, hprecl, ?_, fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨m, n, hmn⟩ := W.isCoprime
    let γ : Circle → Quotient S₁.fibres :=
      fun t => S₁.fibreMk (W.boundaryPoint (t ^ n, t ^ (-m)))
    have hγc : Continuous γ :=
      S₁.continuous_fibreMk.comp (hTc.comp ((continuous_zpow n).prodMk (continuous_zpow (-m))))
    -- the invariant of a fibre of the torus
    let inv : Circle × Circle → Circle := fun a => a.1 ^ (W.α : ℤ) * a.2 ^ (-W.p)
    have hinv : ∀ t : Circle, inv (t ^ n, t ^ (-m)) = t := fun t => by
      simp only [inv]
      rw [← zpow_mul, ← zpow_mul, ← zpow_add, neg_mul_neg, add_comm, hmn, zpow_one]
    have hconst : ∀ θ a, inv (θ ^ W.p * a.1, θ ^ (W.α : ℤ) * a.2) = inv a := fun θ a => by
      simp only [inv]
      rw [mul_zpow, mul_zpow, mul_mul_mul_comm, ← zpow_mul, ← zpow_mul, ← zpow_add,
        show W.p * (W.α : ℤ) + (W.α : ℤ) * -W.p = 0 by ring, zpow_zero, one_mul]
    have hγ : ∀ a, γ (inv a) = S₁.fibreMk (W.boundaryPoint a) := fun a => by
      refine S₁.fibreMk_eq_iff.2 ((hTrel _ _).2 ⟨a.1 ^ m * a.2 ^ n, ?_⟩)
      refine Prod.ext ?_ ?_
      · simp only [inv, mul_zpow, ← zpow_mul]
        rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add,
          show n * W.p + -W.p * n = 0 by ring, zpow_zero, mul_one,
          show m * W.p + (W.α : ℤ) * n = m * W.p + n * W.α by ring, hmn, zpow_one]
      · simp only [inv, mul_zpow, ← zpow_mul]
        rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add,
          show m * (W.α : ℤ) + (W.α : ℤ) * -m = 0 by ring, zpow_zero, one_mul,
          show n * (W.α : ℤ) + -W.p * -m = m * W.p + n * W.α by ring, hmn, zpow_one]
    refine ⟨γ, (hγc.isClosedEmbedding fun s t h => ?_).isEmbedding, ?_⟩
    · obtain ⟨θ, hθ⟩ := (hTrel _ _).1 (S₁.fibreMk_eq_iff.1 h)
      exact ((hinv t).symm.trans ((congrArg inv hθ).trans
        ((hconst θ _).trans (hinv s)))).symm
    · refine Subset.antisymm (range_subset_iff.2 fun t => hprefr.superset (boundaryPoint_mem W _))
        fun b hb => ?_
      obtain ⟨a, rfl⟩ := hfrsub hb
      exact ⟨_, hγ a⟩
  · obtain ⟨x, rfl⟩ := S₁.fibreMk_surjective b
    show x ∈ S₁.fibreMk ⁻¹' closure (closure U)ᶜ
    rw [S₁.isOpenMap_fibreMk.preimage_closure_eq_closure_preimage S₁.continuous_fibreMk,
      preimage_compl, hprecl]
    exact range_diff_openPart_subset_closure W (hprefr.subset hb)
  · obtain ⟨a, rfl⟩ := hfrsub hb
    exact hTreg a


omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A loop in the open part of a tube moves to a circle about the core. -/
theorem exists_homotopic_circle (W : S.FibredTube) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {x₀ : W.openPart} (hx₀ : (x₀ : M) = W.toFun
      (⟨(r : ℂ), mem_closedBall_zero_iff.2 (by simp [abs_of_nonneg hr0, hr1.le])⟩, 1))
    (δ : Path x₀ x₀) :
    ∃ δ' : Path x₀ x₀, δ.Homotopic δ' ∧ ∀ s, ∃ z : closedBall (0 : ℂ) 1 × Circle,
      ‖(z.1 : ℂ)‖ = r ∧ W.toFun z = δ' s := by
  let Ψ := W.isClosedEmbedding.isEmbedding.toHomeomorph
  let L : I → closedBall (0 : ℂ) 1 × Circle := fun s =>
    Ψ.symm ⟨(δ s : M), image_subset_range _ _ (δ s).2⟩
  have hLc : Continuous L := Ψ.symm.continuous.comp
    ((continuous_subtype_val.comp δ.continuous).subtype_mk _)
  have hWL : ∀ s, W.toFun (L s) = δ s := fun s =>
    congrArg Subtype.val (Ψ.apply_symm_apply ⟨(δ s : M), image_subset_range _ _ (δ s).2⟩)
  have hL1 : ∀ s, ‖((L s).1 : ℂ)‖ < 1 := fun s =>
    W.toFun_mem_openPart_iff.1 ((hWL s).symm ▸ (δ s).2)
  have hmix : ∀ t s : I, ‖((1 - (t : ℝ) : ℝ) : ℂ) * (L s).1 + ((t : ℝ) : ℂ) * (r : ℂ)‖ < 1 :=
    fun t s => by
    refine (norm_add_le _ _).trans_lt ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
      abs_of_nonneg t.2.1, abs_of_nonneg (sub_nonneg.2 t.2.2)]
    nlinarith [mul_le_mul_of_nonneg_left (hL1 s).le (sub_nonneg.2 t.2.2), hL1 s, t.2.1, t.2.2]
  let G : C(I × I, W.openPart) := ⟨fun q => ⟨W.toFun
    (⟨_, mem_closedBall_zero_iff.2 (hmix q.1 q.2).le⟩, (L q.2).2),
    W.toFun_mem_openPart_iff.2 (hmix q.1 q.2)⟩,
    (W.isClosedEmbedding.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hend : ∀ s : I, (s = 0 ∨ s = 1) → ∀ t, G (t, s) = x₀ := fun s hs t => by
    have hL : L s = (⟨(r : ℂ), mem_closedBall_zero_iff.2
        (by simp [abs_of_nonneg hr0, hr1.le])⟩, 1) := by
      refine W.isClosedEmbedding.injective ?_
      rw [hWL, ← hx₀]
      rcases hs with rfl | rfl <;> simp
    refine Subtype.ext ((congrArg W.toFun (Prod.ext (Subtype.ext ?_) ?_)).trans hx₀.symm)
    · simp only [hL]
      push_cast
      ring
    · simp [hL]
  let δ' : Path x₀ x₀ :=
    ⟨⟨fun s => G (1, s), by fun_prop⟩, hend 0 (.inl rfl) 1, hend 1 (.inr rfl) 1⟩
  have h0 : ∀ s, G (0, s) = δ s := fun s => Subtype.ext (by
    rw [← hWL s]
    exact congrArg W.toFun (Prod.ext (Subtype.ext (by simp)) rfl))
  refine ⟨δ', ⟨{
    toFun := G
    continuous_toFun := G.continuous
    map_zero_left := h0
    map_one_left := fun s => rfl
    prop' := fun t s hs => by
      rcases hs with rfl | rfl
      · exact (hend 0 (.inl rfl) t).trans δ.source.symm
      · exact (hend 1 (.inr rfl) t).trans δ.target.symm }⟩, fun s => ⟨_, ?_, rfl⟩⟩
  show ‖((1 - (1 : ℝ) : ℝ) : ℂ) * (L s).1 + ((1 : ℝ) : ℂ) * (r : ℂ)‖ = r
  simp [abs_of_nonneg hr0]

variable [CompactSpace M]

omit [T2Space M] in
/-- The inside of the tube lies over an open disc with regular boundary and at most one exceptional
point. -/
theorem exists_discChart_of_boundary (W : S.FibredTube)
    (hbd : ∀ x ∈ range W.toFun \ W.openPart, ∀ y, S.fibres x y ↔ S₁.fibres x y) :
    ∃ j : ℂ → Quotient S₁.fibres, IsOpenEmbedding j ∧
      S₁.fibreMk ⁻¹' (j '' closedBall 0 1) = range W.toFun ∧
      S₁.fibreMk ⁻¹' (j '' ball 0 1) = W.openPart ∧
      (∀ v, ‖v‖ = 1 → j v ∈ S₁.regularPart) ∧
      (j '' ball 0 1 \ S₁.regularPart).Subsingleton := by
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  have := S₁.t2Space_fibreSpace
  have : CompactSpace (Quotient S₁.fibres) := Quotient.compactSpace
  obtain ⟨U, hU, hpreU, hprecl, hcurve, hout, hKreg⟩ := exists_region_of_boundary W hbd
  obtain ⟨c, hc, hfr, hcU⟩ :=
    Surface.exists_sideCollar (S₁.exists_plane_chart hM) hU hcurve hout
  -- a circle near the boundary
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ z : closedBall (0 : ℂ) 1 × Circle,
      r ≤ ‖(z.1 : ℂ)‖ → S₁.fibreMk (W.toFun z) ∈ range c := by
    have hlt : ∀ z : closedBall (0 : ℂ) 1 × Circle, S₁.fibreMk (W.toFun z) ∉ range c →
        ‖(z.1 : ℂ)‖ < 1 := fun z hz => by
      by_contra h
      have hfz : S₁.fibreMk (W.toFun z) ∈ frontier U := by
        rw [hU.frontier_eq]
        exact ⟨hprecl.superset (mem_range_self z), fun h' =>
          h (W.toFun_mem_openPart_iff.1 (hpreU.subset h'))⟩
      obtain ⟨u, hu⟩ := hfr.superset hfz
      exact hz ⟨_, hu⟩
    rcases eq_empty_or_nonempty {z : closedBall (0 : ℂ) 1 × Circle |
        S₁.fibreMk (W.toFun z) ∉ range c} with h | h
    · exact ⟨0, le_rfl, one_pos, fun z _ =>
        by_contra fun hz => eq_empty_iff_forall_notMem.1 h z hz⟩
    · obtain ⟨z₀, hz₀, hmax⟩ := (hc.isOpen_range.isClosed_compl.preimage
        (S₁.continuous_fibreMk.comp W.isClosedEmbedding.continuous)).isCompact.exists_isMaxOn h
        (f := fun z => ‖(z.1 : ℂ)‖) (by fun_prop)
      refine ⟨(‖(z₀.1 : ℂ)‖ + 1) / 2, by positivity, by linarith [hlt _ hz₀],
        fun z hz => by_contra fun hz' => ?_⟩
      have h' : ‖(z.1 : ℂ)‖ ≤ ‖(z₀.1 : ℂ)‖ := hmax hz'
      linarith [hlt _ hz₀]
  obtain ⟨hsatO, -⟩ := saturated_of_boundary W hbd
  have hO : IsOpen W.openPart := W.isOpen_openPart
  let x₀ : W.openPart := ⟨W.toFun
    (⟨(r : ℂ), mem_closedBall_zero_iff.2 (by simp [abs_of_nonneg hr0, hr1.le])⟩, 1),
    W.toFun_mem_openPart_iff.2 (by simp [abs_of_nonneg hr0, hr1])⟩
  set S₀ := S₁.restrict W.openPart hO hsatO
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) W.openPart :=
    inferInstanceAs (ChartedSpace _ (⟨W.openPart, hO⟩ : TopologicalSpace.Opens M))
  obtain ⟨ι, hι, hιr, hιmk, hιreg⟩ := exists_restrict_baseEmbedding S₁ hO hsatO
  have hUeq : S₁.fibreMk '' W.openPart = U := by
    rw [← hpreU, image_preimage_eq _ S₁.fibreMk_surjective]
  let E : Quotient S₀.fibres ≃ₜ U :=
    hι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (hιr.trans hUeq))
  have hE : ∀ x, (E (S₀.fibreMk x) : Quotient S₁.fibres) = S₁.fibreMk x := hιmk
  have hUc : IsPathConnected U := by
    rw [← hUeq]
    refine IsPathConnected.image ?_ S₁.continuous_fibreMk
    rw [← W.range_openTube]
    exact isPathConnected_range W.isTube_openTube.isOpenEmbedding.continuous
  have hloop : ∀ γ : Path (E (S₀.fibreMk x₀)) (E (S₀.fibreMk x₀)),
      ∃ δ : Path (E (S₀.fibreMk x₀)) (E (S₀.fibreMk x₀)), γ.Homotopic δ ∧
        ∀ t, (δ t : Quotient S₁.fibres) ∈ range c := by
    intro γ
    obtain ⟨δ, hδ⟩ := S₀.exists_loop_lift TopManifold.boundary_eq_empty_of_chartedSpace x₀
      ((γ.map E.symm.continuous).cast (E.symm_apply_apply _).symm (E.symm_apply_apply _).symm)
    obtain ⟨δ', hhom, hδ'⟩ := exists_homotopic_circle W hr0 hr1 rfl δ
    refine ⟨(δ'.map S₀.continuous_fibreMk).map E.continuous, ?_, fun s => ?_⟩
    · have h1 := (((hhom.map ⟨_, S₀.continuous_fibreMk⟩).symm.trans hδ).symm).map
        ⟨_, E.continuous⟩
      convert h1 using 1
      · rfl
      · rfl
      · exact Path.ext (funext fun s => (E.apply_symm_apply _).symm)
    · obtain ⟨z, hz, hzs⟩ := hδ' s
      simp only [Path.map_coe, Function.comp_apply, hE, ← hzs]
      exact hr _ hz.ge
  obtain ⟨j, hj, hjcl, hjop⟩ := exists_discChart_of_loops (S₁.exists_plane_chart hM) hU hUc hc hfr
    hcU (E (S₀.fibreMk x₀))
    (by rw [hE]; exact hr _ (by simp [abs_of_nonneg hr0])) hloop
  refine ⟨j, hj, by rw [hjcl, hprecl], by rw [hjop, hpreU], fun v hv => hKreg ?_, ?_⟩
  · rw [hU.frontier_eq]
    refine ⟨hjcl.subset ⟨v, mem_closedBall_zero_iff.2 hv.le, rfl⟩, fun hu => ?_⟩
    obtain ⟨w, hw, e⟩ := hjop.superset hu
    rw [hj.injective e, mem_ball_zero_iff] at hw
    linarith
  -- the group of the inside is cyclic
  rw [hjop]
  have : LocallyPathConnectedSpace W.openPart :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) W.openPart
  let eT : W.openPart ≃ₜ Circle × ℂ := ((Homeomorph.setCongr W.range_openTube).symm.trans
    W.isTube_openTube.isOpenEmbedding.isEmbedding.toHomeomorph.symm).trans
    (Homeomorph.prodComm ℂ Circle)
  have hcyc : ∀ x : W.openPart, IsCyclic (FundamentalGroup W.openPart x) := fun x =>
    isCyclic_of_surjective (FundamentalGroup.homeoCircleProdEquiv eT x).symm.toMonoidHom
      (FundamentalGroup.homeoCircleProdEquiv eT x).symm.surjective
  let η : U ≃ₜ ℂ := (Homeomorph.setCongr hjop).symm.trans
    ((hj.isEmbedding.homeomorphImage (ball 0 1)).symm.trans
      (Homeomorph.unitBall (E := ℂ)).symm)
  have h := S₀.subsingleton_compl_regularPart TopManifold.boundary_eq_empty_of_chartedSpace hcyc
    (E.trans η)
  intro a ha b hb
  have hmem : ∀ u : U, (u : Quotient S₁.fibres) ∉ S₁.regularPart → E.symm u ∈ S₀.regularPartᶜ :=
    fun u hu hreg => hu (by
      rw [← E.apply_symm_apply u]
      exact hιreg _ hreg)
  exact congrArg Subtype.val (E.symm.injective
    (h (hmem ⟨a, ha.1⟩ ha.2) (hmem ⟨b, hb.1⟩ hb.2)))


omit [T2Space M] in
/-- The inside of the tube lies over the unit disc of a chart in which all points but the origin
are regular. -/
theorem exists_disc_of_boundary (W : S.FibredTube)
    (hbd : ∀ x ∈ range W.toFun \ W.openPart, ∀ y, S.fibres x y ↔ S₁.fibres x y) :
    ∃ K : ℂ → Quotient S₁.fibres, IsOpenEmbedding K ∧
      (∀ v, v ≠ 0 → K v ∈ S₁.regularPart) ∧
      S₁.fibreMk ⁻¹' (K '' closedBall 0 1) = range W.toFun ∧
      S₁.fibreMk ⁻¹' (K '' ball 0 1) = W.openPart := by
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  have : CompactSpace (Quotient S₁.fibres) := Quotient.compactSpace
  obtain ⟨j, hj, hjcl, hjop, hsphere, hsub⟩ := exists_discChart_of_boundary W hbd
  obtain ⟨v₀, hv₀, hreg₀⟩ : ∃ v₀ ∈ ball (0 : ℂ) 1,
      ∀ v ∈ ball (0 : ℂ) 1, v ≠ v₀ → j v ∈ S₁.regularPart := by
    rcases eq_empty_or_nonempty (j '' ball 0 1 \ S₁.regularPart) with h | ⟨b, hb⟩
    · exact ⟨0, mem_ball_self one_pos, fun v hv _ => by_contra fun hn =>
        eq_empty_iff_forall_notMem.1 h _ ⟨⟨v, hv, rfl⟩, hn⟩⟩
    · obtain ⟨v₀, hv₀, rfl⟩ := hb.1
      exact ⟨v₀, hv₀, fun v hv hne => by_contra fun hn =>
        hne (hj.injective (hsub ⟨⟨v, hv, rfl⟩, hn⟩ hb))⟩
  obtain ⟨h, -, hfix, h0⟩ := SurfaceHomogeneous.exists_homeo_apply_eq isOpen_ball
    (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self one_pos) hv₀
  have hball : ∀ v, h v ∈ ball (0 : ℂ) 1 ↔ v ∈ ball (0 : ℂ) 1 := fun v => by
    refine ⟨fun hv => by_contra fun hn => hn (hfix v hn ▸ hv), fun hv => by_contra fun hn => ?_⟩
    exact hn (by rwa [h.injective (hfix _ hn)])
  -- no other exceptional point near the disc
  have hfin := ((S₁.finite_compl_regularPart_inter hM isCompact_univ).preimage
    hj.injective.injOn).image (fun v => ‖v‖)
  obtain ⟨R, hR, hRreg⟩ : ∃ R : ℝ, 1 < R ∧ ∀ v, 1 < ‖v‖ → ‖v‖ < R → j v ∈ S₁.regularPart := by
    obtain ⟨R, hR1, hR2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (nhdsWithin_le_nhds ((hfin.sdiff (t := {1})).isClosed.isOpen_compl.mem_nhds
        (show (1 : ℝ) ∈ _ᶜ by simp)))
    exact ⟨R, hR1, fun v h1 h2 => by_contra fun hn =>
      hR2 ⟨h1, h2⟩ ⟨⟨v, ⟨mem_univ _, hn⟩, rfl⟩, h1.ne'⟩⟩
  -- the plane is pressed into the disc of radius `R`
  let g : ℝ → ℝ := fun t => (R - (R - 1) / max 1 t) / max 1 t
  let T : ℂ → ℂ := fun v => (g ‖v‖ : ℂ) * v
  have hne : ∀ t : ℝ, max 1 t ≠ 0 := fun t => (one_pos.trans_le (le_max_left _ _)).ne'
  have hgc : Continuous g := by fun_prop (disch := exact hne)
  have hTc : Continuous T := by fun_prop
  have hfrac : ∀ a : ℝ, 1 < a → 0 < (R - 1) / a ∧ (R - 1) / a < R - 1 := fun a ha =>
    ⟨div_pos (by linarith) (by linarith), div_lt_self (by linarith) ha⟩
  have hTid : ∀ v, ‖v‖ ≤ 1 → T v = v := fun v hv => by simp [T, g, max_eq_left hv]
  have hTn : ∀ v, 1 < ‖v‖ → ‖T v‖ = R - (R - 1) / ‖v‖ := fun v hv => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simp only [g, max_eq_right hv.le]
    rw [abs_of_pos (div_pos (by linarith [hfrac _ hv]) (by linarith)),
      div_mul_cancel₀ _ (by linarith)]
  have hTR : ∀ v, 1 < ‖v‖ → 1 < ‖T v‖ ∧ ‖T v‖ < R := fun v hv => by
    rw [hTn v hv]
    constructor <;> linarith [hfrac _ hv]
  have hmono : ∀ a b : ℂ, ‖a‖ < ‖b‖ → ‖T a‖ < ‖T b‖ := fun a b hab => by
    by_cases ha : ‖a‖ ≤ 1 <;> by_cases hb : ‖b‖ ≤ 1
    · rwa [hTid a ha, hTid b hb]
    · rw [hTid a ha]
      linarith [hTR b (not_le.1 hb)]
    · linarith
    · rw [hTn a (not_le.1 ha), hTn b (not_le.1 hb)]
      have := div_lt_div_of_pos_left (show 0 < R - 1 by linarith) (by linarith) hab
      linarith
  have hTinj : Injective T := fun a b hab => by
    have hn : ‖a‖ = ‖b‖ := le_antisymm
      (not_lt.1 fun hlt => (hmono b a hlt).ne (by rw [hab]))
      (not_lt.1 fun hlt => (hmono a b hlt).ne (by rw [hab]))
    by_cases ha : ‖a‖ ≤ 1
    · rwa [hTid a ha, hTid b (hn ▸ ha)] at hab
    · have h1 := hTR a (not_le.1 ha)
      simp only [T, ← hn] at hab
      refine mul_left_cancel₀ (fun h0' => ?_) hab
      simp only [T, h0', zero_mul, norm_zero] at h1
      linarith
  have hTe : IsOpenEmbedding T := .of_continuous_injective_isOpenMap hTc hTinj fun V hV =>
    Complex.isOpen_image_of_continuousOn_of_injOn hV hTc.continuousOn hTinj.injOn
  have himg : ∀ s : Set ℂ, s ⊆ closedBall 0 1 → (∀ v, h v ∈ s ↔ v ∈ s) →
      j ∘ h ∘ T '' s = j '' s := fun s hs hhs => by
    ext b
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨_, (hhs v).2 hv, by simp [hTid v (mem_closedBall_zero_iff.1 (hs hv))]⟩
    · rintro ⟨v, hv, rfl⟩
      have hv' : h.symm v ∈ s := (hhs _).1 (by rwa [h.apply_symm_apply])
      exact ⟨h.symm v, hv', by simp [hTid _ (mem_closedBall_zero_iff.1 (hs hv'))]⟩
  refine ⟨j ∘ h ∘ T, hj.comp (h.isOpenEmbedding.comp hTe), fun v hv => ?_, ?_, ?_⟩
  · show j (h (T v)) ∈ _
    rcases lt_trichotomy ‖v‖ 1 with hlt | heq | hgt
    · rw [hTid v hlt.le]
      exact hreg₀ _ ((hball _).2 (mem_ball_zero_iff.2 hlt)) fun e =>
        hv (h.injective (e.trans h0.symm))
    · rw [hTid v heq.le, hfix v (by simp [heq])]
      exact hsphere v heq
    · obtain ⟨h1, h2⟩ := hTR v hgt
      rw [hfix _ (by simp [h1.le])]
      exact hRreg _ h1 h2
  · rw [himg _ subset_rfl fun v => ?_, hjcl]
    by_cases hv : v ∈ ball (0 : ℂ) 1
    · exact iff_of_true (ball_subset_closedBall ((hball v).2 hv)) (ball_subset_closedBall hv)
    · rw [hfix v hv]
  · rw [himg _ ball_subset_closedBall hball, hjop]

/-- **The solid torus in the second fibration.** A fibred solid torus whose boundary has the
fibres of a second fibration is the range of a fibred solid torus of that one. -/
theorem exists_fibredTube_of_boundary (W : S.FibredTube)
    (hbd : ∀ x ∈ range W.toFun \ W.openPart, ∀ y, S.fibres x y ↔ S₁.fibres x y) :
    ∃ W₁ : S₁.FibredTube, range W₁.toFun = range W.toFun ∧ W₁.openPart = W.openPart := by
  obtain ⟨K, hK, hreg, hcl, hop⟩ := exists_disc_of_boundary W hbd
  obtain ⟨W₁, h1, h2⟩ := exists_fibredTube_disc hK hreg
  exact ⟨W₁, h1.trans hcl, h2.trans hop⟩

/-- A homeomorphism of the model that fixes the boundary gives one of the space, isotopic to the
identity relative to the outside of the open part. -/
theorem exists_isIsotopicToIdRel_openPart_compl (W : S.FibredTube)
    (χ : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle)
    (hχ : ∀ z, ‖(z.1 : ℂ)‖ = 1 → χ z = z) :
    ∃ g : M ≃ₜ M, Canon.IsIsotopicToIdRel W.openPartᶜ g ∧
      ∀ z, g (W.toFun z) = W.toFun (χ z) := by
  classical
  -- the extension to the open solid torus
  let ext : (closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle) →
      Circle × ℂ → Circle × ℂ := fun k q =>
    if hq : ‖q.2‖ ≤ 1 then ((k (⟨q.2, mem_closedBall_zero_iff.2 hq⟩, q.1)).2,
      ((k (⟨q.2, mem_closedBall_zero_iff.2 hq⟩, q.1)).1 : ℂ)) else q
  have hin : ∀ k (z : closedBall (0 : ℂ) 1 × Circle),
      ext k (z.2, z.1) = ((k z).2, ((k z).1 : ℂ)) :=
    fun k z => dif_pos (mem_closedBall_zero_iff.1 z.1.2)
  have hout : ∀ k q, (∀ z, ‖(z.1 : ℂ)‖ = 1 → k z = z) → 1 ≤ ‖q.2‖ → ext k q = q := by
    intro k q hk hq
    by_cases h : ‖q.2‖ ≤ 1
    · simp only [ext, dif_pos h, hk (⟨q.2, mem_closedBall_zero_iff.2 h⟩, q.1) (le_antisymm h hq)]
    · exact dif_neg h
  have hχ' : ∀ z, ‖(z.1 : ℂ)‖ = 1 → χ.symm z = z := fun z hz => by
    rw [χ.symm_apply_eq, hχ z hz]
  have hinv : ∀ k, LeftInverse (ext k.symm) (ext k) := fun k q => by
    by_cases h : ‖q.2‖ ≤ 1
    · obtain ⟨z, rfl⟩ : ∃ z : closedBall (0 : ℂ) 1 × Circle, (z.2, (z.1 : ℂ)) = q :=
        ⟨(⟨q.2, mem_closedBall_zero_iff.2 h⟩, q.1), rfl⟩
      rw [hin, hin, k.symm_apply_apply]
    · simp [ext, h]
  have hcont : ∀ k, (∀ z, ‖(z.1 : ℂ)‖ = 1 → k z = z) → Continuous (ext k) := by
    intro k hk
    rw [← continuousOn_univ, show (univ : Set (Circle × ℂ)) =
      {q | ‖q.2‖ ≤ 1} ∪ {q | 1 ≤ ‖q.2‖} from Set.ext fun q => by simp [le_total]]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr fun q hq => hout k q hk hq)
      (isClosed_le continuous_snd.norm continuous_const)
      (isClosed_le continuous_const continuous_snd.norm)
    rw [continuousOn_iff_continuous_domRestrict]
    let m : {q : Circle × ℂ | ‖q.2‖ ≤ 1} → closedBall (0 : ℂ) 1 × Circle :=
      fun q => (⟨q.1.2, mem_closedBall_zero_iff.2 q.2⟩, q.1.1)
    have hm : Continuous m := by fun_prop
    have hkm := k.continuous.comp hm
    exact ((continuous_snd.comp hkm).prodMk (continuous_subtype_val.comp
      (continuous_fst.comp hkm))).congr fun q => (hin k (m q)).symm
  let f : Circle × ℂ ≃ₜ Circle × ℂ :=
    { toFun := ext χ
      invFun := ext χ.symm
      left_inv := hinv χ
      right_inv := hinv χ.symm
      continuous_toFun := hcont χ hχ
      continuous_invFun := hcont χ.symm hχ' }
  obtain ⟨φ, hφ, hφf⟩ := (SpineCalculus.isIsotopicToIdRel_solidTorus f fun q hq =>
    hout χ q hχ hq).exists_subtype (h := fun q => 1 - ‖q.2‖) (by fun_prop) fun q hq => by
      rw [mem_ofPred_eq] at hq ⊢
      linarith
  let e : {q : Circle × ℂ // 0 ≤ 1 - ‖q.2‖} ≃ₜ range W.toFun :=
    ({ toFun := fun q => (⟨q.1.2, mem_closedBall_zero_iff.2 (sub_nonneg.1 q.2)⟩, q.1.1)
       invFun := fun z => ⟨(z.2, z.1), sub_nonneg.2 (mem_closedBall_zero_iff.1 z.1.2)⟩
       left_inv := fun q => rfl
       right_inv := fun z => rfl
       continuous_toFun := by fun_prop
       continuous_invFun := by fun_prop } :
      {q : Circle × ℂ // 0 ≤ 1 - ‖q.2‖} ≃ₜ closedBall (0 : ℂ) 1 × Circle).trans
      W.isClosedEmbedding.isEmbedding.toHomeomorph
  let k : range W.toFun ≃ₜ range W.toFun := e.symm.trans (φ.trans e)
  have hk : ∀ z, (k ⟨W.toFun z, mem_range_self z⟩ : M) = W.toFun (χ z) := fun z => by
    let q : {q : Circle × ℂ // 0 ≤ 1 - ‖q.2‖} :=
      ⟨(z.2, z.1), sub_nonneg.2 (mem_closedBall_zero_iff.1 z.1.2)⟩
    have hq : e.symm ⟨W.toFun z, mem_range_self z⟩ = q := e.injective (by
      rw [e.apply_symm_apply]; rfl)
    show (e (φ (e.symm ⟨W.toFun z, mem_range_self z⟩)) : M) = _
    rw [hq]
    refine congrArg W.toFun ?_
    have hv : (φ q : Circle × ℂ) = ((χ z).2, ((χ z).1 : ℂ)) := (hφf q).trans (hin χ z)
    exact Prod.ext (Subtype.ext (congrArg Prod.snd hv)) (congrArg Prod.fst hv :)
  have hfix : ∀ (x : M) (hx : x ∈ range W.toFun), x ∉ W.openPart → k ⟨x, hx⟩ = ⟨x, hx⟩ := by
    rintro _ ⟨z, rfl⟩ hz
    refine Subtype.ext ((hk z).trans (congrArg W.toFun (hχ z ?_)))
    exact le_antisymm (mem_closedBall_zero_iff.1 z.1.2)
      (not_lt.1 fun h => hz (W.toFun_mem_openPart_iff.2 h))
  have hS := W.isClosedEmbedding.isClosed_range
  have hT : IsClosed W.openPartᶜ := W.isOpen_openPart.isClosed_compl
  have hu : range W.toFun ∪ W.openPartᶜ = univ := eq_univ_of_forall fun x =>
    (em (x ∈ W.openPart)).imp (fun h => image_subset_range _ _ h) id
  obtain ⟨g, hgk, hgT⟩ := Canon.exists_homeomorph_paste hS hT hu hu k (Homeomorph.refl _)
    (fun x hx hx' => congrArg Subtype.val (hfix x hx hx')) fun x hx => by
      have h1 : k (k x) = k x := hfix _ (k x).2 hx
      rw [← k.injective h1]
      exact hx
  refine ⟨g, SpineCalculus.isIsotopicToIdRel_of_closedPiece hS hT hu
    (A := e '' (Subtype.val ⁻¹' {q : Circle × ℂ | 1 ≤ ‖q.2‖})) (fun x hx => ?_) (hφ.conj e) hgk
    fun x hx => hgT ⟨x, hx⟩, fun z => (hgk ⟨_, mem_range_self z⟩).trans (hk z)⟩
  obtain ⟨_, z, rfl⟩ := x
  refine ⟨⟨(z.2, z.1), sub_nonneg.2 (mem_closedBall_zero_iff.1 z.1.2)⟩, ?_, rfl⟩
  exact not_lt.1 fun h => hx (W.toFun_mem_openPart_iff.2 h)

/-- **Rigidity of fibred solid tori.** Fibrations with the same fibres on the boundary of a
fibred solid torus of the first differ there by an isotopy relative to the boundary. -/
theorem exists_isIsotopicToIdRel_rel_iff_of_boundary (W : S.FibredTube)
    (S₁ : SeifertFibration M)
    (hbd : ∀ x ∈ range W.toFun \ W.openPart, ∀ y, S.fibres x y ↔ S₁.fibres x y) :
    ∃ g : M ≃ₜ M, Canon.IsIsotopicToIdRel W.openPartᶜ g ∧
      ∀ x ∈ range W.toFun, ∀ y, S.fibres x y ↔ S₁.fibres (g x) (g y) := by
  obtain ⟨W₁, hr, ho⟩ := exists_fibredTube_of_boundary W hbd
  let e := W.isClosedEmbedding.isEmbedding.toHomeomorph
  let ψ : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle :=
    (W₁.isClosedEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)).trans e.symm
  have hψ : ∀ z, W.toFun (ψ z) = W₁.toFun z := fun z =>
    congrArg Subtype.val (e.apply_symm_apply _)
  have hn : ∀ z : closedBall (0 : ℂ) 1 × Circle, ‖(z.1 : ℂ)‖ = 1 ↔ ¬‖(z.1 : ℂ)‖ < 1 := fun z =>
    ⟨fun h => h.not_lt, fun h => le_antisymm (mem_closedBall_zero_iff.1 z.1.2) (not_lt.1 h)⟩
  have hψbd : ∀ z, ‖((ψ z).1 : ℂ)‖ = 1 ↔ ‖(z.1 : ℂ)‖ = 1 := fun z => by
    rw [hn, hn, ← W.toFun_mem_openPart_iff, ← W₁.toFun_mem_openPart_iff, hψ, ho]
  obtain ⟨Φ, hΦbd, hΦ⟩ := exists_fibrewise_eq_on_boundary W.isCoprime W₁.isCoprime
    (Int.natCast_ne_zero.2 W.α_pos.ne') (Int.natCast_ne_zero.2 W₁.α_pos.ne') ψ hψbd
    fun y z hy _ => by
      rw [← W₁.comap_fibres, ← W.comap_fibres]
      show S₁.fibres (W₁.toFun y) (W₁.toFun z) ↔ S.fibres (W.toFun (ψ y)) (W.toFun (ψ z))
      rw [hψ, hψ]
      refine (hbd _ ⟨hr ▸ mem_range_self y, ?_⟩ _).symm
      rw [← ho, W₁.toFun_mem_openPart_iff, hy]
      exact lt_irrefl _
  obtain ⟨g, hg, hgW⟩ := exists_isIsotopicToIdRel_openPart_compl W (Φ.symm.trans ψ) fun z hz => by
    have hz' : ‖((ψ.symm z).1 : ℂ)‖ = 1 := (hψbd _).1 (by rwa [ψ.apply_symm_apply])
    have hΦz : Φ.symm z = ψ.symm z := by
      rw [Φ.symm_apply_eq, hΦbd _ hz', ψ.apply_symm_apply]
    rw [Homeomorph.trans_apply, hΦz, ψ.apply_symm_apply]
  refine ⟨g, hg, ?_⟩
  rintro _ ⟨a, rfl⟩ y
  by_cases hy : y ∈ range W.toFun
  · obtain ⟨b, rfl⟩ := hy
    rw [hgW, hgW]
    show _ ↔ S₁.fibres (W.toFun (ψ (Φ.symm a))) (W.toFun (ψ (Φ.symm b)))
    rw [hψ, hψ]
    have h1 := hΦ (Φ.symm a) (Φ.symm b)
    rw [Φ.apply_symm_apply, Φ.apply_symm_apply, ← W.comap_fibres, ← W₁.comap_fibres] at h1
    exact h1.symm
  · refine iff_of_false (fun h => hy (W.mem_range_of_rel _ _ h (mem_range_self a))) fun h => hy ?_
    have hgy : g y = y := by
      obtain ⟨F, -, -, h1, hA⟩ := hg
      exact (Prod.ext_iff.1 ((h1 y).symm.trans
        (hA 1 y fun h' => hy (image_subset_range _ _ h')))).2
    rw [← hgy]
    exact (saturated_of_boundary W hbd).2 _ (by rw [hgW]; exact mem_range_self _) _ h


end Manifold3.SeifertIsotopy

end
