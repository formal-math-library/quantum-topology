/-
Chains that generate the local homology at a point of a chart.
-/
import Canon.Lemmas.AlgebraicTopology.LocalDetectionChart
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Duality.OrientationGenerator
import Canon.Lemmas.Manifold.ChartSign

/-!
# Generation of the local homology

A chain generates the local homology at a point if its boundary misses the point and every chain
whose boundary misses the point is a multiple of it relative to the complement.  Near a point of a
chart a chain is, relative to the complement of each point, one multiple of one generator, so on a
preconnected open set of such points generation holds everywhere or nowhere; it is kept by maps
that are embeddings near the point.

## Main results

* `FarTopology.Rho.GeneratesAt`: the notion.
* `FarTopology.Rho.GeneratesAt.of_isPreconnected`: it spreads over preconnected open sets.
* `FarTopology.Rho.GeneratesAt.push`: it is kept by local embeddings.
-/

open CategoryTheory Simplicial Opposite Set Topology AlgebraicTopology
open Module (finrank)

noncomputable section

namespace FarTopology.Rho

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- The chain `z` generates the local homology at `x`: its boundary misses `x` and every chain
whose boundary misses `x` is homologous to a multiple of it relative to the complement of `x`. -/
def GeneratesAt (z : singularChain X n) (x : X) : Prop :=
  singularChainBoundary X n z ∈ singularChainsIn X {x}ᶜ (n - 1) ∧
    ∀ c : singularChain X n, singularChainBoundary X n c ∈ singularChainsIn X {x}ᶜ (n - 1) →
      ∃ m : ℤ, HomologousRel {x}ᶜ c (m • z)

/-- A chain homologous to a generating one, with boundary off the point, generates. -/
theorem GeneratesAt.of_homologousRel {z z' : singularChain X n} {x : X} (hz : GeneratesAt z x)
    (h : HomologousRel {x}ᶜ z z')
    (hb : singularChainBoundary X n z' ∈ singularChainsIn X {x}ᶜ (n - 1)) : GeneratesAt z' x :=
  ⟨hb, fun c hc => (hz.2 c hc).imp fun m hm => hm.trans (h.zsmul m)⟩

/-- A unit multiple of a generating chain generates. -/
theorem GeneratesAt.zsmul {z : singularChain X n} {x : X} (hz : GeneratesAt z x) {u : ℤ}
    (hu : IsUnit u) : GeneratesAt (u • z) x := by
  refine ⟨?_, fun c hc => ?_⟩
  · rw [map_zsmul]
    exact zsmul_mem hz.1 u
  · obtain ⟨m, hm⟩ := hz.2 c hc
    refine ⟨m * u, ?_⟩
    rwa [smul_smul, mul_assoc, Int.isUnit_mul_self hu, mul_one]

variable [T2Space X] {d : ℕ}

omit [T2Space X] in
/-- A simplex that generates the local homology gives a generating chain. -/
theorem generatesAt_single {x : X} {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌}
    (hσ : IsLocalGenerator x σ)
    (hb : singularChainBoundary X n (Finsupp.single σ 1) ∈ singularChainsIn X {x}ᶜ (n - 1)) :
    GeneratesAt (Finsupp.single σ (1 : ℤ)) x :=
  ⟨hb, fun c hc => (hσ.2 c hc).imp fun m hm => by rwa [Finsupp.smul_single, smul_eq_mul, mul_one]⟩

/-- **Near a point of a chart a chain is one multiple of one free generator.** -/
theorem exists_nhds_generator {x : X}
    (hx : ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (d + 1))), x ∈ e.source)
    (z : singularChain X (d + 1))
    (hz : singularChainBoundary X (d + 1) z ∈ singularChainsIn X {x}ᶜ d) :
    ∃ N ∈ 𝓝 x, ∃ (z₀ : singularChain X (d + 1)) (m : ℤ), ∀ y ∈ N, GeneratesAt z₀ y ∧
      (∀ k : ℤ, HomologousRel {y}ᶜ (k • z₀) 0 → k = 0) ∧
        singularChainBoundary X (d + 1) z ∈ singularChainsIn X {y}ᶜ d ∧
          HomologousRel {y}ᶜ z (m • z₀) := by
  obtain ⟨e, hex⟩ := hx
  obtain ⟨N₀, hN₀, hN₀e, z₀, hb₀, hor⟩ :=
    exists_nhds_isOrientationCycleAt_of_eqOn (π := ⇑e) hex fun _ _ => rfl
  have hS := (isOpen_setOf_mem_singularChainsIn_compl_singleton
    (singularChainBoundary X (d + 1) z)).mem_nhds hz
  have hn : e.target ∩ e.symm ⁻¹' (interior N₀ ∩
      {y | singularChainBoundary X (d + 1) z ∈ singularChainsIn X {y}ᶜ d}) ∈ 𝓝 (e x) := by
    refine Filter.inter_mem (e.open_target.mem_nhds (e.map_source hex))
      ((e.continuousAt_symm (e.map_source hex)).preimage_mem_nhds ?_)
    rw [e.left_inv hex]
    exact Filter.inter_mem (interior_mem_nhds.2 hN₀) hS
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hn
  set K : Set X := e.symm '' Metric.closedBall (e x) r with hKdef
  have hxK : x ∈ K := ⟨e x, Metric.mem_closedBall_self hr.le, e.left_inv hex⟩
  have hKN : K ⊆ interior N₀ ∩
      {y | singularChainBoundary X (d + 1) z ∈ singularChainsIn X {y}ᶜ d} := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hsub hq).2
  obtain ⟨m, hm⟩ := (hor x (mem_of_mem_nhds hN₀)).1.exists_homologousRel_zsmul d.succ_ne_zero z hz
  have hbK : singularChainBoundary X (d + 1) (m • z₀ - z) ∈ singularChainsIn X Kᶜ d := by
    rw [map_sub, map_zsmul]
    refine sub_mem (zsmul_mem (singularChainsIn_mono (compl_subset_compl.2
      (hKN.trans (inter_subset_left.trans interior_subset))) _ hb₀) _) ?_
    refine (mem_singularChainsIn_iff _).2 fun σ hσ t ht => ?_
    exact (mem_singularChainsIn_iff _).1 (hKN ht).2 σ hσ t rfl
  have hK : HomologousRel Kᶜ (m • z₀ - z) 0 := by
    refine homologousRel_compl_zero_of_convex_chart e.open_target e.continuousOn_symm e.symm.injOn
      (fun U hU hUo => e.symm.isOpen_image_of_subset_source hUo hU) (isCompact_closedBall _ _)
      (convex_closedBall _ _) (fun q hq => (hsub hq).1) _ hbK hxK ?_
    obtain ⟨w, u, hu, hw⟩ := hm
    exact ⟨-w, -u, neg_mem hu, by rw [map_neg, hw]; abel⟩
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e x) r, (e.isOpen_inter_preimage
    Metric.isOpen_ball).mem_nhds ⟨hex, Metric.mem_ball_self hr⟩, z₀, m, ?_⟩
  rintro y ⟨hy, hyr⟩
  have hyK : y ∈ K := ⟨e y, Metric.ball_subset_closedBall hyr, e.left_inv hy⟩
  have hyN : y ∈ N₀ := interior_subset (hKN hyK).1
  refine ⟨⟨singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 hyN)) _ hb₀,
    fun c hc => (hor y hyN).1.exists_homologousRel_zsmul d.succ_ne_zero c hc⟩,
    fun k hk => (hor y hyN).1.eq_zero_of_homologousRel_zsmul d.succ_ne_zero hk, (hKN hyK).2,
    (HomologousRel.of_sub hK).mono (compl_subset_compl.2 (singleton_subset_iff.2 hyK))⟩

omit [T2Space X] in
/-- A multiple of a free generator generates exactly when the factor is a unit. -/
theorem generatesAt_iff_isUnit {z z₀ : singularChain X n} {x : X} {m : ℤ}
    (h₀ : GeneratesAt z₀ x) (hfree : ∀ k : ℤ, HomologousRel {x}ᶜ (k • z₀) 0 → k = 0)
    (hb : singularChainBoundary X n z ∈ singularChainsIn X {x}ᶜ (n - 1))
    (h : HomologousRel {x}ᶜ z (m • z₀)) : GeneratesAt z x ↔ IsUnit m := by
  refine ⟨fun hz => ?_, fun hu => (h₀.zsmul hu).of_homologousRel h.symm hb⟩
  obtain ⟨l, hl⟩ := hz.2 z₀ h₀.1
  have h1 := (hl.trans (h.zsmul l)).add (HomologousRel.refl {x}ᶜ (-((l * m) • z₀)))
  rw [smul_smul, add_neg_cancel,
    show z₀ + -((l * m) • z₀) = (1 - l * m) • z₀ by module] at h1
  have h2 := hfree _ h1
  exact IsUnit.of_mul_eq_one l (by linarith)

/-- No non-zero multiple of a generating chain at a point of a chart vanishes relative to the
complement of the point. -/
theorem GeneratesAt.eq_zero_of_homologousRel {z : singularChain X (d + 1)} {x : X}
    (hz : GeneratesAt z x)
    (hx : ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (d + 1))), x ∈ e.source)
    {k : ℤ} (hk : HomologousRel {x}ᶜ (k • z) 0) : k = 0 := by
  obtain ⟨N, hN, z₀, m, h⟩ := exists_nhds_generator hx z hz.1
  obtain ⟨h₀, hfree, hb, hm⟩ := h x (mem_of_mem_nhds hN)
  have hu := (generatesAt_iff_isUnit h₀ hfree hb hm).1 hz
  have h1 := hfree (k * m) (by rw [mul_smul]; exact (hm.zsmul k).symm.trans hk)
  exact (mul_eq_zero.1 h1).resolve_right hu.ne_zero

/-- Two chains generating at a point of a chart differ by a unit. -/
theorem GeneratesAt.exists_unit {z z' : singularChain X (d + 1)} {x : X}
    (hz : GeneratesAt z x) (hz' : GeneratesAt z' x)
    (hx : ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (d + 1))), x ∈ e.source) :
    ∃ u : ℤ, IsUnit u ∧ HomologousRel {x}ᶜ z' (u • z) := by
  obtain ⟨m, hm⟩ := hz.2 z' hz'.1
  exact ⟨m, (generatesAt_iff_isUnit hz (fun k hk => hz.eq_zero_of_homologousRel hx hk) hz'.1
    hm).1 hz', hm⟩

/-- **Generation spreads**: on a preconnected open set of points of charts which the boundary of a
chain misses, generation at one point gives generation at every point. -/
theorem GeneratesAt.of_isPreconnected {U : Set X} (hU : IsPreconnected U)
    (hchart : ∀ y ∈ U, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (d + 1))),
      y ∈ e.source)
    {z : singularChain X (d + 1)}
    (hb : singularChainBoundary X (d + 1) z ∈ singularChainsIn X Uᶜ d) {x : X} (hxU : x ∈ U)
    (hx : GeneratesAt z x) {y : X} (hyU : y ∈ U) : GeneratesAt z y := by
  have hbU : ∀ y ∈ U, singularChainBoundary X (d + 1) z ∈ singularChainsIn X {y}ᶜ d :=
    fun y hy => singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 hy)) _ hb
  have key : ∀ y ∈ U, ∀ᶠ y' in 𝓝 y, GeneratesAt z y' ↔ GeneratesAt z y := by
    intro y hy
    obtain ⟨N, hN, z₀, m, h⟩ := exists_nhds_generator (hchart y hy) z (hbU y hy)
    have hiff : ∀ y' ∈ N, GeneratesAt z y' ↔ IsUnit m := fun y' hy' =>
      generatesAt_iff_isUnit (h y' hy').1 (h y' hy').2.1 (h y' hy').2.2.1 (h y' hy').2.2.2
    filter_upwards [hN] with y' hy'
    rw [hiff y' hy', hiff y (mem_of_mem_nhds hN)]
  classical
  have := hU.constant (f := fun y => decide (GeneratesAt z y))
    (fun y hy => ContinuousAt.continuousWithinAt (tendsto_nhds_of_eventually_eq (by
      filter_upwards [key y hy] with y' hy'
      simp [hy']))) hxU hyU
  simpa [hx] using this

/-- **Generation is kept by local embeddings**: let `f` be continuous and an open embedding on
the source of a chart at `x`, with `x` alone over `f x`.  If `z` generates at `x`, then its image
generates at `f x`. -/
theorem GeneratesAt.push {Y : Type} [TopologicalSpace Y] [T2Space Y] {f : C(X, Y)} {x : X}
    {e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (d + 1)))} (hx : x ∈ e.source)
    (hf : IsOpenEmbedding (e.source.domRestrict f)) (hfx : f ⁻¹' {f x} ⊆ {x})
    {z : singularChain X (d + 1)} (hz : GeneratesAt z x) :
    GeneratesAt (singularChainPush (d + 1) f z) (f x) := by
  obtain ⟨b, hb, hgen⟩ := exists_stdSimplex_point_forall_isLocalGenerator d
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target (e x) (e.map_source hx)
  obtain ⟨w, -, hsub⟩ := exists_basis_simplexAround_subset_ball
    (by simp : finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) d.succ_ne_zero (e x)
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis.orientation hr b
  set a := simplexAround (e x) w b
  have ha : ∀ t, SingularSimplex.affine a t ∈ e.target := fun t => hball (hsub t)
  have hw : ∀ i, w i = a i.succ - a 0 := fun i => (simplexAround_succ_sub (e x) w b i).symm
  have h₀ : SingularSimplex.affine a b = e x :=
    sum_smul_simplexAround (e x) w (stdSimplex.sum_eq_one b)
  have hσ := hgen e.continuousOn_symm e.symm.injOn
    (fun U hU hUo => e.symm.isOpen_image_of_subset_source hUo hU) a ha w hw
  have hg' : ContinuousOn (f ∘ e.symm) e.target :=
    f.continuous.comp_continuousOn e.continuousOn_symm
  have hmem : ∀ q ∈ e.target, e.symm q ∈ e.source := fun q hq => e.map_target hq
  have hinj' : InjOn (f ∘ e.symm) e.target := fun q hq q' hq' h => e.symm.injOn hq hq'
    (congrArg Subtype.val (hf.injective (a₁ := ⟨_, hmem q hq⟩) (a₂ := ⟨_, hmem q' hq'⟩) h))
  have hσ' := hgen hg' hinj' (fun U hU hUo => by
    have h1 : IsOpen (Subtype.val ⁻¹' (e.symm '' U) : Set e.source) :=
      (e.symm.isOpen_image_of_subset_source hUo hU).preimage continuous_subtype_val
    have h2 : e.source.domRestrict f '' (Subtype.val ⁻¹' (e.symm '' U)) = (f ∘ e.symm) '' U := by
      rw [image_comp]
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, hq, rfl⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        exact ⟨⟨_, hmem q (hU hq)⟩, ⟨q, hq, rfl⟩, rfl⟩
    rw [← h2]
    exact hf.isOpenMap _ h1) a ha w hw
  rw [h₀] at hσ hσ'
  rw [e.left_inv hx] at hσ
  simp only [Function.comp_apply, e.left_inv hx] at hσ'
  set σ := affineSimplexOn e.continuousOn_symm a ha
  have hpush : singularChainPush (d + 1) f (Finsupp.single σ 1) =
      Finsupp.single (affineSimplexOn hg' a ha) (1 : ℤ) := by
    rw [singularChainPush_single]
    rfl
  have hbσ : singularChainBoundary X (d + 1) (Finsupp.single σ 1) ∈ singularChainsIn X {x}ᶜ d :=
    singularChainBoundary_single_affineSimplexOn_mem e.continuousOn_symm a ha 1
      fun t ht hgt => by
        have h2 : SingularSimplex.affine a t = e x := e.symm.injOn (ha t) (e.map_source hx)
          ((mem_singleton_iff.1 hgt).trans (e.left_inv hx).symm)
        obtain ⟨k, hk⟩ := ht
        rw [affine_injective_of_basis _ w hw (h2.trans h₀.symm)] at hk
        exact (hb k).ne' hk
  have hmaps : MapsTo f ({x}ᶜ : Set X) ({f x}ᶜ : Set Y) := fun p hp h => hp (hfx h)
  have hbpush : ∀ c : singularChain X (d + 1),
      singularChainBoundary X (d + 1) c ∈ singularChainsIn X {x}ᶜ d →
      singularChainBoundary Y (d + 1) (singularChainPush (d + 1) f c) ∈
        singularChainsIn Y {f x}ᶜ d := fun c hc => by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ _ hmaps hc
  obtain ⟨u, -, hu⟩ := hz.exists_unit (generatesAt_single hσ hbσ) ⟨e, hx⟩
  refine ⟨hbpush z hz.1, fun c hc => ?_⟩
  obtain ⟨l, hl⟩ := hσ'.2 c hc
  refine ⟨l * u, ?_⟩
  obtain ⟨w', v, hv, hw'⟩ := hu
  have h3 : HomologousRel {f x}ᶜ (singularChainPush (d + 1) f (Finsupp.single σ (1 : ℤ)))
      (u • singularChainPush (d + 1) f z) := by
    refine ⟨singularChainPush (d + 1 + 1) f w', singularChainPush (d + 1) f v,
      singularChainPush_mem_singularChainsIn _ _ hmaps hv, ?_⟩
    rw [singularChainBoundary_singularChainPush]
    exact (congrArg (singularChainPush (d + 1) f) hw').trans (by simp only [map_sub, map_zsmul])
  rw [mul_smul]
  refine hl.trans ?_
  have h4 := h3.zsmul l
  rwa [hpush, Finsupp.smul_single, smul_eq_mul, mul_one] at h4

end FarTopology.Rho
