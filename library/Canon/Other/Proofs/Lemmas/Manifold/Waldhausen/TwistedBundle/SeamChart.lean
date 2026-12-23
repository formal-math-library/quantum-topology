import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.SeamColours
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.Plane.ArcStraightening
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Subpath

/-!
# Charts of the paint along the seam

The paint of a carving is a surface, in which the seam is straight and has one colour on either
side. So two points of one component of a colour less a closed set are the ends of an arc there
that stays off the seam between its ends.

## Main results

* `Canon.Carving.exists_seamChart`
* `Canon.Carving.exists_arc_offSeam`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped unitInterval

namespace Canon

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- An injective path from `u` to `y` that meets a set in its ends at most, followed by a segment
in a closed set that holds `y` but not `u`, gives such a path from `u` to a point of the closed
set: up to its first point there and on by a segment. -/
private theorem exists_arc_step {X : Type*} [TopologicalSpace X] {s D G : Set X} (hD : IsClosed D)
    (hDG : D ⊆ G)
    (hseg : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → (a ∉ s ∨ b ∉ s) →
      ∃ c : Path a b, Injective c ∧ (∀ t, c t ∈ D) ∧ ∀ t, t ≠ 0 → t ≠ 1 → c t ∉ s)
    {u y z : X} (hu : u ∉ D) (hy : y ∈ D) (hys : y ∉ s) (hz : z ∈ D) {γ : Path u y}
    (hγ : Injective γ) (hγG : ∀ t, γ t ∈ G) (hγs : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ s) :
    ∃ δ : Path u z, Injective δ ∧ (∀ t, δ t ∈ G) ∧ ∀ t, t ≠ 0 → t ≠ 1 → δ t ∉ s := by
  obtain ⟨t, ht, hmin⟩ := (hD.preimage γ.continuous).isCompact.exists_isLeast
    ⟨1, show γ 1 ∈ D from γ.target.symm ▸ hy⟩
  have hne0 : t ≠ 0 := fun h => hu (γ.source ▸ (h ▸ ht : γ 0 ∈ D))
  have ht0 : 0 < (t : ℝ) := unitInterval.coe_pos.2 (unitInterval.pos_iff_ne_zero.2 hne0)
  have hts : γ t ∉ s := by
    rcases eq_or_ne t 1 with rfl | h1
    · rwa [γ.target]
    · exact hγs t hne0 h1
  let d : Path u (γ t) := (γ.subpath 0 t).cast γ.source.symm rfl
  have hd : ∀ p : I, ∃ w : I, d p = γ w ∧ (w : ℝ) = p * t := fun p =>
    ⟨_, rfl, by simp [Set.Icc.convexComb, mul_comm]⟩
  have hdi : Injective d := fun p q h => by
    obtain ⟨a, ha, ha'⟩ := hd p
    obtain ⟨b, hb, hb'⟩ := hd q
    obtain rfl := hγ (ha ▸ hb ▸ h)
    exact Subtype.ext (mul_right_cancel₀ ht0.ne' (ha' ▸ hb'))
  have hdG : ∀ p, d p ∈ G := fun p => by
    obtain ⟨a, ha, -⟩ := hd p
    exact ha ▸ hγG a
  have hds : ∀ p, p ≠ 0 → d p ∉ s := fun p hp => by
    obtain ⟨a, ha, ha'⟩ := hd p
    rw [ha]
    rcases eq_or_ne a t with rfl | hat
    · exact hts
    have hpt : (p : ℝ) * t ≤ t := mul_le_of_le_one_left t.2.1 p.2.2
    refine hγs a (fun h => hp (Subtype.ext ?_)) (fun h => hat (Subtype.ext ?_))
    · rw [h] at ha'
      simpa [ht0.ne'] using ha'.symm
    · rw [h] at ha' ⊢
      simp at ha' ⊢
      linarith [t.2.2]
  rcases eq_or_ne (γ t) z with rfl | htz
  · exact ⟨d, hdi, hdG, fun p hp _ => hds p hp⟩
  obtain ⟨c, hc, hcD, hcs⟩ := hseg _ ht z hz htz (Or.inl hts)
  have hcross : ∀ p q, d p = c q → q = 0 := fun p q h => by
    obtain ⟨a, ha, ha'⟩ := hd p
    have hle : (t : ℝ) ≤ a := hmin (show γ a ∈ D from ha ▸ h ▸ hcD q)
    have hat : a = t := Subtype.ext (le_antisymm
      (ha' ▸ mul_le_of_le_one_left t.2.1 p.2.2) hle)
    exact hc (h.symm.trans (ha.trans ((congrArg γ hat).trans c.source.symm)))
  refine ⟨d.trans c, fun p q h => ?_, fun p => ?_, fun p hp hp1 => ?_⟩
  · simp only [Path.trans_apply] at h
    split_ifs at h with h₁ h₂ h₂
    · exact Subtype.ext (by simpa using congrArg Subtype.val (hdi h))
    · have := congrArg Subtype.val (hcross _ _ h)
      simp at this
      exact (h₂ (by linarith)).elim
    · have := congrArg Subtype.val (hcross _ _ h.symm)
      simp at this
      exact (h₁ (by linarith)).elim
    · exact Subtype.ext (by simpa using congrArg Subtype.val (hc h))
  · simp only [Path.trans_apply]
    split_ifs
    exacts [hdG _, hDG (hcD _)]
  · simp only [Path.trans_apply]
    split_ifs with h₁
    · refine hds _ fun h => hp (Subtype.ext ?_)
      simpa using congrArg Subtype.val h
    · refine hcs _ (fun h => h₁ ?_) fun h => hp1 (Subtype.ext ?_)
      · have := congrArg Subtype.val h
        simp at this
        linarith
      · have := congrArg Subtype.val h
        simp at this
        show (p : ℝ) = 1
        linarith

namespace Carving

variable {W : Type} [TopologicalSpace W] {K : Carving W}

private theorem seam_subset_paint : K.seam ⊆ K.paint := fun _ h => .inl (K.seam_subset_outer h)

/-- A point of the paint has a chart by the plane in the paint. -/
private theorem exists_paintChart {x : W} (hx : x ∈ K.paint) :
    ∃ ψ : ℂ → W, IsEmbedding ψ ∧ ψ 0 = x ∧ range ψ ⊆ K.paint ∧ range ψ ∈ 𝓝[K.paint] x := by
  have hb := K.slabsInBody'.boundary_eq
  obtain ⟨y, hy, rfl⟩ := hb.ge hx
  obtain ⟨e, he⟩ : (⟨y, hy⟩ : manifoldBoundary 3 K.body) ∈
      manifoldInterior 2 (manifoldBoundary 3 K.body) :=
    K.slabsInBody.isManifold.manifoldInterior_boundary_eq_univ ▸ mem_univ _
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source he)
  let L : ℂ ≃ₜ E2 := Complex.orthonormalBasisOneI.repr.toHomeomorph
  let f := (OpenPartialHomeomorph.univBall (e ⟨y, hy⟩) δ).trans e.symm
  have hfs : f.source = univ := by
    simp only [f, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.univBall_source,
      univ_inter, OpenPartialHomeomorph.symm_source, eq_univ_iff_forall, mem_preimage]
    intro v
    refine hball ?_
    rw [← OpenPartialHomeomorph.univBall_target (e ⟨y, hy⟩) hδ]
    exact OpenPartialHomeomorph.map_source _
      (by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ _)
  have hf := (f.isOpenEmbedding hfs).comp L.isOpenEmbedding
  have hf0 : f (L 0) = (⟨y, hy⟩ : manifoldBoundary 3 K.body) := by
    simp [f, L, OpenPartialHomeomorph.univBall_apply_zero, e.left_inv he]
  have hj : IsEmbedding fun z : manifoldBoundary 3 K.body => (z.1.1 : W) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hjr : range (fun z : manifoldBoundary 3 K.body => (z.1.1 : W)) = K.paint := by
    rw [← hb]
    ext w
    exact ⟨fun ⟨z, hz⟩ => ⟨z.1, z.2, hz⟩, fun ⟨z, hz, hzw⟩ => ⟨⟨z, hz⟩, hzw⟩⟩
  refine ⟨fun z => (f (L z)).1.1, hj.comp hf.isEmbedding, by simp only [hf0],
    fun _ ⟨z, hz⟩ => hjr ▸ ⟨_, hz⟩, ?_⟩
  rw [← hjr, ← show ((⟨y, hy⟩ : manifoldBoundary 3 K.body).1.1 : W) = y.1 from rfl,
    ← hj.map_nhds_eq, mem_map]
  exact mem_of_superset (hf.isOpen_range.mem_nhds ⟨0, hf0⟩) fun z ⟨v, hv⟩ =>
    ⟨v, congrArg (fun z : manifoldBoundary 3 K.body => (z.1.1 : W)) hv⟩

variable [T2Space W]

/-- A point of the seam has a chart of the paint in which the seam is the real axis. -/
private theorem exists_straightChart {x : W} (hx : x ∈ K.seam) :
    ∃ φ : ℂ → W, IsEmbedding φ ∧ φ 0 = x ∧ range φ ⊆ K.paint ∧ range φ ∈ 𝓝[K.paint] x ∧
      ∀ z, φ z ∈ K.seam ↔ z.im = 0 := by
  obtain ⟨ψ, hψ, hψ0, hψp, hψn⟩ := exists_paintChart (seam_subset_paint hx)
  obtain ⟨g, hgc, hgi, hg0, hgs, hev⟩ := K.exists_seamArc hx
  obtain ⟨V, hV, hVo, hxV⟩ := _root_.eventually_nhds_iff.1 hev
  -- a stretch of the seam in the chart
  obtain ⟨ε, hε, hε1, hin⟩ : ∃ ε > 0, ε < 1 ∧ ∀ s ∈ Icc (-ε) ε, g s ∈ range ψ ∧ g s ∈ V := by
    have h0 : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) one_pos
    have hg : Tendsto g (𝓝 0) (𝓝[K.paint] x) := tendsto_nhdsWithin_iff.2
      ⟨hg0 ▸ (hgc.continuousAt h0),
        mem_of_superset h0 fun s hs => seam_subset_paint (hgs (mem_image_of_mem g hs))⟩
    obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.1 ((hg.eventually hψn).and
      (hg.eventually (nhdsWithin_le_nhds (hVo.mem_nhds hxV))))
    refine ⟨min (r / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num),
      fun s hs => hsub ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact ((abs_le.2 hs).trans (min_le_left _ _)).trans_lt (half_lt_self hr)
  have hlin : ∀ s ∈ Icc (0 : ℝ) 1, (2 * s - 1) * ε ∈ Icc (-ε) ε := fun s hs => by
    constructor <;> nlinarith [hs.1, hs.2]
  have hεI : Icc (-ε) ε ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (by linarith) hε1.le
  let c : ℝ → ℂ := fun s => invFun ψ (g ((2 * s - 1) * ε))
  have hcψ : ∀ s ∈ Icc (0 : ℝ) 1, ψ (c s) = g ((2 * s - 1) * ε) := fun s hs =>
    invFun_eq (hin _ (hlin s hs)).1
  have hcc : ContinuousOn c (Icc 0 1) := hψ.continuousOn_iff.2
    ((hgc.comp (by fun_prop) fun s hs => hεI (hlin s hs)).congr hcψ)
  have hci : InjOn c (Icc 0 1) := fun s hs t ht h => by
    have h' := congrArg ψ h
    rw [hcψ s hs, hcψ t ht] at h'
    linarith [mul_right_cancel₀ hε.ne' (hgi (hεI (hlin s hs)) (hεI (hlin t ht)) h')]
  -- the seam away from the stretch
  set R : Set W := K.seam ∩ Vᶜ ∪ g '' (Icc (-1) (-ε) ∪ Icc ε 1)
  have hR : IsClosed R := (K.isClosed_seam.inter hVo.isClosed_compl).union
    ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn (hgc.mono
      (union_subset (Icc_subset_Icc_right (by linarith))
        (Icc_subset_Icc_left (by linarith))))).isClosed
  have hdis : Disjoint (ψ ⁻¹' R) (c '' Icc (1 / 4 : ℝ) (3 / 4)) := by
    rw [disjoint_right]
    rintro _ ⟨s, hs, rfl⟩ hm
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [mem_preimage, hcψ s hs'] at hm
    rcases hm with ⟨-, hm⟩ | ⟨t, ht, he⟩
    · exact hm (hin _ (hlin s hs')).2
    · obtain rfl := hgi (ht.elim (fun h => Icc_subset_Icc_right (by linarith) h)
        fun h => Icc_subset_Icc_left (by linarith) h) (hεI (hlin s hs')) he
      rcases ht with ht | ht <;> nlinarith [ht.1, ht.2, hs.1, hs.2]
  obtain ⟨e, hec, hei, heR, he⟩ := exists_disc_subarc hcc hci (by norm_num) (by norm_num)
    (by norm_num) (hR.preimage hψ.continuous) hdis
  let U : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univUnitBall
  have hUb : ∀ z, U z ∈ closedBall (0 : ℂ) 1 := fun z =>
    ball_subset_closedBall (U.map_source (mem_univ z))
  have hUim : ∀ z, (U z).im = 0 ↔ z.im = 0 := fun z => by
    simp only [U, OpenPartialHomeomorph.univUnitBall_apply, Complex.smul_im, smul_eq_mul,
      mul_eq_zero, inv_eq_zero, Real.sqrt_eq_zero', not_le.2 (show 0 < 1 + ‖z‖ ^ 2 by positivity),
      false_or]
  let f : ℂ → ℂ := fun z => e (U z)
  have hfc : Continuous f := hec.comp_continuous
    (continuousOn_univ.1 U.continuousOn) hUb
  have hfi : Injective f := fun a b h => U.injOn (mem_univ a) (mem_univ b) (hei (hUb a) (hUb b) h)
  have hf : IsOpenEmbedding f := IsOpenEmbedding.of_continuous_injective_isOpenMap hfc hfi
    fun O hO => isOpen_image_of_continuousOn_injOn hO hfc.continuousOn hfi.injOn
  have hf0 : f 0 = 0 := hψ.injective <| by
    have h0 : U 0 = ((0 : ℝ) : ℂ) := by simp [U, OpenPartialHomeomorph.univUnitBall_apply]
    show ψ (e (U 0)) = ψ 0
    rw [h0, heR 0 (by norm_num), hcψ _ (by norm_num), hψ0, ← hg0]
    norm_num
  refine ⟨ψ ∘ f, hψ.comp hf.isEmbedding, by simp [hf0, hψ0],
    (range_comp_subset_range f ψ).trans hψp, ?_, fun z => ⟨fun hm => ?_, fun h0 => ?_⟩⟩
  · have h1 : range (ψ ∘ f) ∈ 𝓝[range ψ] x := by
      rw [← hψ0, ← hψ.map_nhds_eq, mem_map]
      exact mem_of_superset (hf.isOpen_range.mem_nhds ⟨0, hf0⟩) fun w ⟨v, hv⟩ =>
        ⟨v, congrArg ψ hv⟩
    exact nhdsWithin_le_of_mem hψn h1
  · obtain ⟨hnR, hc⟩ := he _ (hUb z)
    refine (hUim z).1 (hc ?_)
    have hzV : ψ (f z) ∈ V := by_contra fun h => hnR (Or.inl ⟨hm, h⟩)
    obtain ⟨t, ht, htz⟩ := hV _ hzV hm
    obtain ⟨ht1, ht2⟩ : -ε < t ∧ t < ε := by
      by_contra h
      refine hnR (Or.inr ⟨t, ?_, htz⟩)
      rcases lt_or_ge (-ε) t with h1 | h1
      · exact Or.inr ⟨le_of_not_gt fun h2 => h ⟨h1, h2⟩, ht.2⟩
      · exact Or.inl ⟨ht.1, h1⟩
    have hs : (1 + t / ε) / 2 ∈ Icc (0 : ℝ) 1 := by
      have h1 : -1 ≤ t / ε := by rw [le_div_iff₀ hε]; linarith
      have h2 : t / ε ≤ 1 := by rw [div_le_one hε]; linarith
      constructor <;> linarith
    refine ⟨_, hs, hψ.injective ?_⟩
    rw [hcψ _ hs]
    convert htz using 2
    field_simp
    ring
  · have him := (hUim z).2 h0
    have hre : U z = ((U z).re : ℂ) := Complex.ext (by simp) (by simp [him])
    have hr : (U z).re ∈ Icc (-1 : ℝ) 1 :=
      abs_le.1 ((Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 (hUb z)))
    show ψ (e (U z)) ∈ K.seam
    rw [hre, heR _ hr, hcψ _ (by constructor <;> nlinarith [hr.1, hr.2])]
    exact hgs (mem_image_of_mem g (hεI (hlin _ (by constructor <;> nlinarith [hr.1, hr.2]))))

variable [CompactSpace W]

/-- A point of the seam has a chart of the paint in which the outer colour is the closed upper
half plane and the sides of the band are the closed lower one. -/
theorem exists_seamChart (hW : IsTopologicalManifoldWithBoundary 3 W) {x : W} (hx : x ∈ K.seam) :
    ∃ φ : ℂ → W, IsEmbedding φ ∧ φ 0 = x ∧ range φ ⊆ K.paint ∧ range φ ∈ 𝓝[K.paint] x ∧
      (∀ z, φ z ∈ K.seam ↔ z.im = 0) ∧ (∀ z, φ z ∈ K.outer ↔ 0 ≤ z.im) ∧
      ∀ z, φ z ∈ K.bandSides ↔ z.im ≤ 0 := by
  obtain ⟨φ, hφ, hφ0, hφp, hφn, hs⟩ := exists_straightChart hx
  have hside : ∀ H : Set ℂ, Convex ℝ H → (∀ z ∈ H, z.im ≠ 0) →
      φ '' H ⊆ K.outer ∨ φ '' H ⊆ K.bandSides := fun H hH hne =>
    isPreconnected_iff_subset_of_disjoint_closed.1
      (hH.isPreconnected.image φ hφ.continuous.continuousOn) _ _ K.isClosed_outer
      K.isClosed_bandSides ((image_subset_range _ _).trans hφp) (eq_empty_of_forall_notMem
        fun w ⟨⟨z, hz, hzw⟩, hw⟩ => hne z hz ((hs z).1 (by
          rw [hzw, ← K.outer_inter_bandSides]; exact hw)))
  have hboth : ∀ A : Set W, x ∈ closure (A \ K.seam) → A ⊆ K.paint →
      ∃ z, z.im ≠ 0 ∧ φ z ∈ A := fun A hA hAp => by
    obtain ⟨O, hO, hxO, hsub⟩ := mem_nhdsWithin.1 hφn
    obtain ⟨w, hwO, hwA, hws⟩ := _root_.mem_closure_iff.1 hA O hO hxO
    obtain ⟨z, rfl⟩ := hsub ⟨hwO, hAp hwA⟩
    exact ⟨z, fun h => hws ((hs z).2 h), hwA⟩
  obtain ⟨a, ha, haB⟩ := hboth _ (closure_mono (sdiff_subset_sdiff_right seam_subset_outer)
    (mem_closure_bandSides_diff hx)) subset_union_right
  obtain ⟨b, hb, hbO⟩ := hboth _ (closure_mono (sdiff_subset_sdiff_right seam_subset_bandSides)
    (mem_closure_outer_diff hx)) subset_union_left
  have hnot : ∀ z, z.im ≠ 0 → φ z ∈ K.outer → φ z ∉ K.bandSides := fun z hz h h' =>
    hz ((hs z).1 (K.outer_inter_bandSides ▸ ⟨h, h'⟩))
  have hout : ∀ {z}, z.im = 0 → φ z ∈ K.outer ∧ φ z ∈ K.bandSides := fun h =>
    ⟨K.seam_subset_outer ((hs _).2 h), K.seam_subset_bandSides ((hs _).2 h)⟩
  -- both colours are next to `x`, so the half planes differ
  have key : ∀ ψ : ℂ → W, (∀ z, ψ z = φ z) ∨ (∀ z, ψ z = φ (starRingEnd ℂ z)) →
      (∀ z, 0 < z.im → ψ z ∈ K.outer) → (∀ z, z.im < 0 → ψ z ∈ K.bandSides) →
      (∀ z, ψ z ∈ K.outer ↔ 0 ≤ z.im) ∧ ∀ z, ψ z ∈ K.bandSides ↔ z.im ≤ 0 := by
    intro ψ hψ hup hdown
    have h0 : ∀ z, z.im = 0 → ψ z ∈ K.outer ∧ ψ z ∈ K.bandSides := fun z hz => by
      rcases hψ with h | h <;> rw [h] <;> exact hout (by simp [hz])
    have hn : ∀ z, z.im ≠ 0 → ψ z ∈ K.outer → ψ z ∉ K.bandSides := fun z hz => by
      rcases hψ with h | h <;> rw [h] <;> exact hnot _ (by simp [hz])
    refine ⟨fun z => ⟨fun h => ?_, fun h => ?_⟩, fun z => ⟨fun h => ?_, fun h => ?_⟩⟩
    · by_contra! hlt
      exact hn z hlt.ne h (hdown z hlt)
    · exact h.eq_or_lt.elim (fun h => (h0 z h.symm).1) (hup z)
    · by_contra! hlt
      exact hn z hlt.ne' (hup z hlt) h
    · exact h.eq_or_lt.elim (fun h => (h0 z h).2) (hdown z)
  rcases hside _ (convex_halfSpace_im_gt 0) (fun z hz => ne_of_gt hz) with hu | hu <;>
    rcases hside _ (convex_halfSpace_im_lt 0) (fun z hz => ne_of_lt hz) with hd | hd
  · exact (ha.lt_or_gt.elim (fun h => hnot a ha (hd (mem_image_of_mem φ h)) haB)
      fun h => hnot a ha (hu (mem_image_of_mem φ h)) haB).elim
  · exact ⟨φ, hφ, hφ0, hφp, hφn, hs, key φ (Or.inl fun _ => rfl)
      (fun z hz => hu (mem_image_of_mem φ hz)) fun z hz => hd (mem_image_of_mem φ hz)⟩
  · let C : ℂ ≃ₜ ℂ := Complex.conjLIE.toHomeomorph
    refine ⟨φ ∘ C, hφ.comp C.isEmbedding, by simp [C, hφ0],
      (range_comp_subset_range _ _).trans hφp, by rwa [C.surjective.range_comp],
      fun z => (hs _).trans (by simp [C]), key (φ ∘ C) (Or.inr fun z => by simp [C])
        (fun z hz => hd (mem_image_of_mem φ ?_)) fun z hz => hu (mem_image_of_mem φ ?_)⟩
    · show (C z).im < 0
      simp [C, hz]
    · show 0 < (C z).im
      simp [C, hz]
  · exact (hb.lt_or_gt.elim (fun h => hnot b hb hbO (hd (mem_image_of_mem φ h)))
      fun h => hnot b hb hbO (hu (mem_image_of_mem φ h))).elim

/-- A colour has round each of its points a closed cell off a given closed set, in which two
points, not both on the seam, are the ends of an arc that is off the seam between them. -/
private theorem exists_cell (hW : IsTopologicalManifoldWithBoundary 3 W) {X F : Set W}
    (hX : X = K.outer ∨ X = K.bandSides) (hF : IsClosed F) {p : W} (hp : p ∈ X \ F) :
    ∃ U D : Set W, IsOpen U ∧ p ∈ U ∧ IsClosed D ∧ D ⊆ X \ F ∧ U ∩ X ⊆ D ∧
      ∀ a ∈ D, ∀ b ∈ D, a ≠ b → (a ∉ K.seam ∨ b ∉ K.seam) →
        ∃ c : Path a b, Injective c ∧ (∀ t, c t ∈ D) ∧ ∀ t, t ≠ 0 → t ≠ 1 → c t ∉ K.seam := by
  have hXp : X ⊆ K.paint := by
    rcases hX with rfl | rfl
    exacts [subset_union_left, subset_union_right]
  obtain ⟨ψ, hψ, hψ0, hψn, c₀, c₁, hev⟩ : ∃ ψ : ℂ → W, IsEmbedding ψ ∧ ψ 0 = p ∧
      range ψ ∈ 𝓝[K.paint] p ∧ ∃ c₀ c₁ : ℝ, ∀ᶠ z in 𝓝 (0 : ℂ),
        (ψ z ∈ X ↔ 0 ≤ c₀ + c₁ * z.im) ∧ (ψ z ∈ K.seam ↔ c₀ + c₁ * z.im = 0) := by
    by_cases hs : p ∈ K.seam
    · obtain ⟨φ, h1, h2, -, h4, h5, h6, h7⟩ := exists_seamChart hW hs
      rcases hX with rfl | rfl
      · exact ⟨φ, h1, h2, h4, 0, 1, .of_forall fun z => ⟨by simp [h6 z], by simp [h5 z]⟩⟩
      · exact ⟨φ, h1, h2, h4, 0, -1, .of_forall fun z => ⟨by simp [h7 z], by simp [h5 z]⟩⟩
    obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_paintChart (hXp hp.1)
    refine ⟨ψ, h1, h2, h4, 1, 0, ?_⟩
    obtain ⟨Y, hY, hcov, hpY⟩ : ∃ Y, IsClosed Y ∧ K.paint ⊆ X ∪ Y ∧ p ∉ Y := by
      rcases hX with rfl | rfl
      · exact ⟨_, K.isClosed_bandSides, subset_rfl,
          fun h => hs (K.outer_inter_bandSides ▸ ⟨hp.1, h⟩)⟩
      · exact ⟨_, K.isClosed_outer, (union_comm _ _).subset,
          fun h => hs (K.outer_inter_bandSides ▸ ⟨h, hp.1⟩)⟩
    filter_upwards [h1.continuous.continuousAt.preimage_mem_nhds (x := (0 : ℂ))
      (hY.isOpen_compl.inter K.isClosed_seam.isOpen_compl |>.mem_nhds (h2 ▸ ⟨hpY, hs⟩))]
      with z hz
    simpa using ⟨(hcov (h3 (mem_range_self z))).resolve_right hz.1, hz.2⟩
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hev.and (hψ.continuous.continuousAt.preimage_mem_nhds
      (hF.isOpen_compl.mem_nhds (hψ0 ▸ hp.2))))
  let lev : ℂ → ℝ := fun z => c₀ + c₁ * z.im
  set B : Set ℂ := closedBall 0 r ∩ {z | 0 ≤ lev z}
  obtain ⟨O, hO, hpO, hOsub⟩ := mem_nhdsWithin.1
    (show ψ '' ball 0 r ∈ 𝓝[K.paint] p from nhdsWithin_le_of_mem hψn <| by
      rw [← hψ0, ← hψ.map_nhds_eq]
      exact image_mem_map (ball_mem_nhds _ hr))
  refine ⟨O, ψ '' B, hO, hpO, (((isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (by fun_prop))).image hψ.continuous).isClosed, ?_, ?_, ?_⟩
  · rintro _ ⟨z, ⟨hz, hlev⟩, rfl⟩
    exact ⟨(hball hz).1.1.2 hlev, (hball hz).2⟩
  · rintro w ⟨hwO, hwX⟩
    obtain ⟨z, hz, rfl⟩ := hOsub ⟨hwO, hXp hwX⟩
    exact ⟨z, ⟨ball_subset_closedBall hz, (hball (ball_subset_closedBall hz)).1.1.1 hwX⟩, rfl⟩
  rintro _ ⟨a, ⟨ha, hleva⟩, rfl⟩ _ ⟨b, ⟨hb, hlevb⟩, rfl⟩ hne hor
  let s : I → ℂ := fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b
  have hlevs : ∀ t : I, lev (s t) = (1 - (t : ℝ)) * lev a + t * lev b := fun t => by
    simp [lev, s]
    ring
  have hsB : ∀ t, s t ∈ B := fun t =>
    ⟨(convex_closedBall (0 : ℂ) r) ha hb (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _), by
      show 0 ≤ lev (s t)
      rw [hlevs]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) hleva) (mul_nonneg t.2.1 hlevb)⟩
  refine ⟨{ toFun := fun t => ψ (s t)
            continuous_toFun := hψ.continuous.comp (by fun_prop)
            source' := congrArg ψ (by simp [s])
            target' := congrArg ψ (by simp [s]) }, fun t t' h => ?_,
    fun t => mem_image_of_mem ψ (hsB t), fun t ht0 ht1 hm => ?_⟩
  · have h' : ((t : ℝ) - t') • (b - a) = 0 := by
      have := hψ.injective h
      simp only [s] at this
      linear_combination (norm := module) this
    exact (smul_eq_zero.1 h').elim (fun h => Subtype.ext (sub_eq_zero.1 h))
      fun h => absurd (congrArg ψ (sub_eq_zero.1 h).symm) hne
  · have h0 : lev (s t) = 0 := (hball (hsB t).1).1.2.1 hm
    rw [hlevs] at h0
    have htp : 0 < (t : ℝ) := unitInterval.coe_pos.2 (unitInterval.pos_iff_ne_zero.2 ht0)
    have htq : 0 < 1 - (t : ℝ) := sub_pos.2 (lt_of_le_of_ne t.2.2 fun h => ht1 (Subtype.ext h))
    rcases hor with h | h
    · have : 0 < lev a := hleva.lt_of_ne fun e => h ((hball ha).1.2.2 e.symm)
      nlinarith [mul_pos htq this, mul_nonneg htp.le hlevb]
    · have : 0 < lev b := hlevb.lt_of_ne fun e => h ((hball hb).1.2.2 e.symm)
      nlinarith [mul_pos htp this, mul_nonneg htq.le hleva]

/-- Two points of one component of a colour less a closed set are the ends of an arc there that
is off the seam between them. -/
theorem exists_arc_offSeam (hW : IsTopologicalManifoldWithBoundary 3 W) {X F : Set W}
    (hX : X = K.outer ∨ X = K.bandSides) (hF : IsClosed F) {u v : W} (hne : u ≠ v)
    (hv : v ∈ connectedComponentIn (X \ F) u) :
    ∃ γ : Path u v, Injective γ ∧ (∀ t, γ t ∈ X \ F) ∧ ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ K.seam := by
  have hu : u ∈ X \ F := connectedComponentIn_nonempty_iff.1 ⟨v, hv⟩
  have hdense : ∀ p ∈ X, p ∈ closure (X \ K.seam) := fun p hp => by
    by_cases hs : p ∈ K.seam
    · rcases hX with rfl | rfl
      exacts [closure_mono (sdiff_subset_sdiff_right seam_subset_bandSides)
          (mem_closure_outer_diff hs),
        closure_mono (sdiff_subset_sdiff_right seam_subset_outer) (mem_closure_bandSides_diff hs)]
    · exact subset_closure ⟨hp, hs⟩
  let Arc (z : W) : Prop :=
    ∃ γ : Path u z, Injective γ ∧ (∀ t, γ t ∈ X \ F) ∧ ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ K.seam
  set A : Set W := {z | (z ∈ X \ F ∧ z ∉ K.seam) ∧ (z = u ∨ Arc z)}
  have hstep : ∀ {U D : Set W}, IsClosed D → D ⊆ X \ F → U ∩ X ⊆ D →
      (∀ a ∈ D, ∀ b ∈ D, a ≠ b → (a ∉ K.seam ∨ b ∉ K.seam) →
        ∃ c : Path a b, Injective c ∧ (∀ t, c t ∈ D) ∧ ∀ t, t ≠ 0 → t ≠ 1 → c t ∉ K.seam) →
      ∀ y ∈ A, y ∈ U → ∀ z ∈ D, (z ∉ K.seam ∨ u ∉ D) → z = u ∨ Arc z := by
    intro U D hD hDX hUD hseg y hyA hyU z hz hor
    rcases eq_or_ne z u with h | hzu
    · exact Or.inl h
    refine Or.inr ?_
    by_cases huD : u ∈ D
    · obtain ⟨c, hc, hcD, hcs⟩ := hseg u huD z hz hzu.symm
        (Or.inr (hor.resolve_right (not_not.2 huD)))
      exact ⟨c, hc, fun t => hDX (hcD t), hcs⟩
    have hy : y ∈ D := hUD ⟨hyU, hyA.1.1.1⟩
    obtain ⟨γ, hγ, hγG, hγs⟩ := hyA.2.resolve_left fun h => huD (h ▸ hy)
    exact exists_arc_step hD hDX hseg huD hy hyA.1.2 hz hγ hγG hγs
  set B : Set ↥(X \ F) := Subtype.val ⁻¹' closure A
  have hB : IsClopen B := by
    refine ⟨isClosed_closure.preimage continuous_subtype_val, isOpen_iff_mem_nhds.2 fun p hp => ?_⟩
    obtain ⟨U, D, hU, hpU, hD, hDX, hUD, hseg⟩ := exists_cell hW hX hF p.2
    obtain ⟨y, hyU, hyA⟩ := _root_.mem_closure_iff.1 hp U hU hpU
    refine mem_of_superset ((hU.preimage continuous_subtype_val).mem_nhds hpU) fun q hq =>
      _root_.mem_closure_iff.2 fun O hO hqO => ?_
    obtain ⟨w, ⟨hwO, hwU⟩, hwX, hws⟩ :=
      _root_.mem_closure_iff.1 (hdense q q.2.1) (O ∩ U) (hO.inter hU) ⟨hqO, hq⟩
    exact ⟨w, hwO, ⟨hDX (hUD ⟨hwU, hwX⟩), hws⟩,
      hstep hD hDX hUD hseg y hyA hyU w (hUD ⟨hwU, hwX⟩) (Or.inl hws)⟩
  have huB : (⟨u, hu⟩ : ↥(X \ F)) ∈ B := by
    by_cases hus : u ∈ K.seam
    · refine _root_.mem_closure_iff.2 fun O hO huO => ?_
      obtain ⟨U, D, hU, huU, hD, hDX, hUD, hseg⟩ := exists_cell hW hX hF hu
      obtain ⟨w, ⟨hwO, hwU⟩, hwX, hws⟩ :=
        _root_.mem_closure_iff.1 (hdense u hu.1) (O ∩ U) (hO.inter hU) ⟨huO, huU⟩
      have hwD : w ∈ D := hUD ⟨hwU, hwX⟩
      have hwu : u ≠ w := fun h => hws (h ▸ hus)
      obtain ⟨c, hc, hcD, hcs⟩ := hseg u (hUD ⟨huU, hu.1⟩) w hwD hwu (Or.inr hws)
      exact ⟨w, hwO, ⟨hDX hwD, hws⟩, Or.inr ⟨c, hc, fun t => hDX (hcD t), hcs⟩⟩
    · exact subset_closure ⟨⟨hu, hus⟩, Or.inl rfl⟩
  have hvA : v ∈ closure A := by
    rw [connectedComponentIn_eq_image hu] at hv
    obtain ⟨v', hv', rfl⟩ := hv
    exact hB.connectedComponent_subset huB hv'
  have hvX : v ∈ X \ F := connectedComponentIn_subset _ _ hv
  obtain ⟨U, D, hU, hvU, hD, hDX, hUD, hseg⟩ := exists_cell hW hX (hF.union isClosed_singleton)
    (show v ∈ X \ (F ∪ {u}) from ⟨hvX.1, fun h => h.elim hvX.2 hne.symm⟩)
  obtain ⟨y, hyU, hyA⟩ := _root_.mem_closure_iff.1 hvA U hU hvU
  exact (hstep hD (hDX.trans fun _ h => ⟨h.1, fun hF => h.2 (Or.inl hF)⟩) hUD hseg y hyA hyU v
    (hUD ⟨hvU, hvX.1⟩) (Or.inr fun h => (hDX h).2 (Or.inr rfl))).resolve_left hne.symm

end Carving

end Canon

end
