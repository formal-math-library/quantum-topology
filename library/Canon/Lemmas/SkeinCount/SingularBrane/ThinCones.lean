/-
Chains near a Lagrangian in thin cones round given covectors.
-/
import Canon.Lemmas.Manifold.RelativeSmoothing
import Canon.Lemmas.Manifold.TransverseChains
import Canon.Lemmas.SkeinCount.SingularBrane

/-!
# Chains in thin cones

Let a neighbourhood of a Lagrangian be identified with one of the zero section of its cotangent
bundle, and let `V` be an open cone of covectors that contains those of a given field `α`.  A chain
near the multiples of `α` is pushed off the Lagrangian by adding small multiples of `α`; it stays in
`V` meanwhile.

## Main results

* `SkeinsOnBranes.CotangentTube.exists_push`: the homotopy.
* `SkeinsOnBranes.CotangentTube.exists_eq_add_boundary`: the chain is one in `V` up to the boundary
  of a chain in `V` and the Lagrangian.
-/

open AlgebraicTopology Bundle Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

/-- The sums of multiples of a section and of the vectors of a vector bundle are continuous. -/
theorem Bundle.continuous_smul_add_smul {B F : Type*} {V : B → Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [TopologicalSpace B]
    [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
    [VectorBundle ℝ F V] {α : ∀ b, V b} (hα : Continuous fun b => TotalSpace.mk' F b (α b)) :
    Continuous fun q : (ℝ × ℝ) × TotalSpace F V =>
      TotalSpace.mk' F q.2.1 (q.1.1 • α q.2.1 + q.1.2 • q.2.2) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  have hp : Continuous fun q : (ℝ × ℝ) × TotalSpace F V => q.2.1 :=
    (FiberBundle.continuous_proj F V).comp continuous_snd
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hp.continuousAt, ?_⟩
  let e := trivializationAt F V q.2.1
  have h1 : ContinuousAt (fun q : (ℝ × ℝ) × TotalSpace F V => (e q.2).2) q :=
    ((FiberBundle.continuousAt_totalSpace F (fun q : (ℝ × ℝ) × TotalSpace F V => q.2)).1
      continuous_snd.continuousAt).2
  have h2 : ContinuousAt (fun q : (ℝ × ℝ) × TotalSpace F V =>
      (e (TotalSpace.mk' F q.2.1 (α q.2.1))).2) q :=
    ((FiberBundle.continuousAt_totalSpace F fun q : (ℝ × ℝ) × TotalSpace F V =>
      TotalSpace.mk' F q.2.1 (α q.2.1)).1 (hα.comp hp).continuousAt).2
  refine ((continuousAt_fst.fst.smul h2).add (continuousAt_fst.snd.smul h1)).congr ?_
  filter_upwards [hp.continuousAt.eventually
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt F V q.2.1))] with r hr
  have h3 := e.linear ℝ hr
  exact ((h3.map_add _ _).trans (congrArg₂ _ (h3.map_smul _ _) (h3.map_smul _ _))).symm

namespace SkeinsOnBranes

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ F HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]

/-- A set of covectors is a **cone** if it contains the positive multiples of its elements. -/
def IsCone (V : Set (Manifold.CotangentBundle IM M)) : Prop :=
  ∀ p ∈ V, ∀ s : ℝ, 0 < s → ⟨p.1, s • p.2⟩ ∈ V

/-- The covectors `p` in a cone `V` such that all sums of multiples of `p` and of the covectors `α`
lie in `V`. -/
def innerCone (V : Set (Manifold.CotangentBundle IM M)) (α : ∀ m : M, TangentSpace IM m →L[ℝ] ℝ) :
    Set (Manifold.CotangentBundle IM M) :=
  {p | ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b → ⟨p.1, a • α p.1 + b • p.2⟩ ∈ V}

variable {V : Set (Manifold.CotangentBundle IM M)} {α : ∀ m : M, TangentSpace IM m →L[ℝ] ℝ}

theorem innerCone_subset : innerCone V α ⊆ V := fun p hp => by
  simpa using hp 0 1 le_rfl zero_le_one (by norm_num)

theorem add_smul_mem_innerCone {p : Manifold.CotangentBundle IM M} (hp : p ∈ innerCone V α) {s : ℝ}
    (hs : 0 ≤ s) : ⟨p.1, p.2 + s • α p.1⟩ ∈ innerCone V α := fun a b ha hb hab => by
  have h := hp (a + b * s) b (by positivity) hb (by nlinarith [mul_nonneg hb hs])
  convert h using 2
  simp only
  module

theorem smul_mem_innerCone (hα : ∀ m, ⟨m, α m⟩ ∈ V) (hV : IsCone V) (m : M) {s : ℝ} (hs : 0 < s) :
    ⟨m, s • α m⟩ ∈ innerCone V α := fun a b ha hb hab => by
  have h := hV _ (hα m) (a + b * s) (by
    rcases ha.eq_or_lt with rfl | ha
    · exact add_pos_of_nonneg_of_pos le_rfl (mul_pos (by simpa using hab) hs)
    · positivity)
  convert h using 2
  simp only
  module

theorem isCone_innerCone : IsCone (innerCone V α) := fun p hp s hs a b ha hb hab => by
  have h := hp a (b * s) ha (by positivity) (by
    rcases hb.eq_or_lt with rfl | hb
    · simpa using hab
    · positivity)
  rwa [mul_smul] at h

theorem mem_innerCone (hα : ∀ m, ⟨m, α m⟩ ∈ V) (hV : IsCone V) (m : M) :
    ⟨m, α m⟩ ∈ innerCone V α := by
  simpa using smul_mem_innerCone hα hV m one_pos

variable [IsManifold IM ∞ M]

theorem isOpen_innerCone (hV : IsOpen V) (hV' : IsCone V)
    (hα : Continuous fun m => (⟨m, α m⟩ : Manifold.CotangentBundle IM M)) :
    IsOpen (innerCone V α) := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  have h1 : ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc (0 : ℝ) 1, ⟨q.1, (1 - t) • α q.1 + t • q.2⟩ ∈ V := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have h2 : Continuous fun z : Manifold.CotangentBundle IM M × ℝ =>
        (⟨z.1.1, (1 - z.2) • α z.1.1 + z.2 • z.1.2⟩ : Manifold.CotangentBundle IM M) :=
      (Bundle.continuous_smul_add_smul hα).comp (((continuous_const.sub continuous_snd).prodMk
        continuous_snd).prodMk continuous_fst)
    exact h2.continuousAt.eventually (hV.mem_nhds (hp _ _ (sub_nonneg.2 ht.2) ht.1 (by simp)))
  filter_upwards [h1] with q hq a b ha hb hab
  have h2 := hV' _ (hq (b / (a + b)) ⟨by positivity, (div_le_one hab).2 (by linarith)⟩) _ hab
  convert h2 using 2
  simp only
  rw [smul_add, smul_smul, smul_smul, mul_sub, mul_div_cancel₀ _ hab.ne', mul_one,
    add_sub_cancel_right]

/-- An open cone that contains the zero of a fibre contains the fibre. -/
theorem mem_of_zero_mem (hV : IsOpen V) (hV' : IsCone V) {m : M} (hm : ⟨m, 0⟩ ∈ V)
    (v : TangentSpace IM m →L[ℝ] ℝ) : ⟨m, v⟩ ∈ V := by
  have h1 : Continuous fun s : ℝ => (⟨m, s • v⟩ : Manifold.CotangentBundle IM M) :=
    (FiberBundle.continuous_totalSpaceMk (F →L[ℝ] ℝ)
      (fun x : M => TangentSpace IM x →L[ℝ] Bundle.Trivial M ℝ x) m).comp
      (continuous_id.smul continuous_const)
  have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (⟨m, s • v⟩ : Manifold.CotangentBundle IM M) ∈ V :=
    (h1.continuousAt.eventually (hV.mem_nhds (by simpa using hm))).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, hs, hs0⟩ := (h2.and self_mem_nhdsWithin).exists
  have h3 := hV' _ hs s⁻¹ (inv_pos.2 hs0)
  simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt hs0)] using h3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X} {i : M → X}
  (T : CotangentTube σ IM i) {k : ℕ}

/-- The identification of a neighbourhood of the Lagrangian is an open embedding. -/
theorem CotangentTube.isOpenEmbedding : IsOpenEmbedding fun p : T.domain => T.toFun p := by
  have h := T.isLocalDiffeomorphOn.isLocalHomeomorphOn
  refine .of_continuous_injective_isOpenMap ?_ T.injOn.injective ?_
  · exact T.isLocalDiffeomorphOn.contMDiffOn.continuousOn.domRestrict
  · refine isOpenMap_iff_nhds_le.2 fun p => ?_
    rw [← h.map_nhds_eq p.2,
      ← map_nhds_subtype_coe_eq_nhds p.2 (T.isOpen_domain.mem_nhds p.2), map_map]
    rfl

theorem CotangentTube.isOpen_image (hV : IsOpen V) : IsOpen (T.toFun '' (T.domain ∩ V)) := by
  have h := T.isOpenEmbedding.isOpenMap _ (hV.preimage continuous_subtype_val)
  rwa [← Subtype.image_preimage_val, image_image]

variable [FiniteDimensional ℝ E] [T2Space X] [SigmaCompactSpace X]

/-- **The push off the Lagrangian** along the covectors `α`: a proper homotopy of the manifold which
adds small multiples of `α` near the Lagrangian. -/
theorem CotangentTube.exists_push (hi : IsClosed (range i))
    {α : ∀ m : M, TangentSpace IM m →L[ℝ] ℝ}
    (hα : Continuous fun m => (⟨m, α m⟩ : Manifold.CotangentBundle IM M)) :
    ∃ (G : C(unitInterval × X, X)) (χ : X → ℝ), IsProperMap G ∧ (∀ x, G (0, x) = x) ∧
      (∀ x, 0 ≤ χ x) ∧ (∀ m, 0 < χ (i m)) ∧ ∀ p ∈ T.domain, ∀ t : unitInterval,
        (⟨p.1, p.2 + (t * χ (T.toFun p)) • α p.1⟩ : Manifold.CotangentBundle IM M) ∈ T.domain ∧
          G (t, T.toFun p) = T.toFun ⟨p.1, p.2 + (t * χ (T.toFun p)) • α p.1⟩ := by
  classical
  have hT := T.isOpenEmbedding
  let A (q : ℝ × Manifold.CotangentBundle IM M) : Manifold.CotangentBundle IM M :=
    ⟨q.2.1, q.2.2 + q.1 • α q.2.1⟩
  have hA : Continuous A := ((Bundle.continuous_smul_add_smul hα).comp
    ((continuous_fst.prodMk (continuous_const (y := (1 : ℝ)))).prodMk continuous_snd)).congr
      fun q => by simp [A, add_comm]
  have hA0 (p : Manifold.CotangentBundle IM M) : A (0, p) = p := by simp [A]
  obtain ⟨O, hO, hdiag, hOp⟩ := Manifold.exists_isOpen_isProperMap (E := E) (F := .id X)
    isProperMap_id
  let Ω : Set X := range fun p : T.domain => T.toFun p
  have hΩ : IsOpen Ω := hT.isOpen_range
  have hiΩ : range i ⊆ Ω := by
    rintro _ ⟨m, rfl⟩
    exact ⟨⟨⟨m, 0⟩, T.zero_mem_domain m⟩, T.apply_zero m⟩
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  obtain ⟨O₁, hO₁, hiO, hOΩ⟩ := normal_exists_closure_subset hi hΩ hiΩ
  -- the covectors that may be moved by `s`
  let good (q : ℝ × Manifold.CotangentBundle IM M) : Prop :=
    A q ∈ T.domain ∧ (T.toFun q.2, T.toFun (A q)) ∈ O
  have hgood {p : Manifold.CotangentBundle IM M} (hp : p ∈ T.domain) :
      ∀ᶠ q in 𝓝 (0, p), good q := by
    have h1 : A (0, p) ∈ T.domain := (hA0 p).symm ▸ hp
    have hTc {p : Manifold.CotangentBundle IM M} (hp : p ∈ T.domain) : ContinuousAt T.toFun p :=
      T.isLocalDiffeomorphOn.contMDiffOn.continuousOn.continuousAt (T.isOpen_domain.mem_nhds hp)
    refine (hA.continuousAt.eventually (T.isOpen_domain.mem_nhds h1)).and ?_
    refine (((hTc hp).comp continuousAt_snd).prodMk
      ((hTc h1).comp hA.continuousAt)).eventually (hO.mem_nhds ?_)
    simpa [hA0] using hdiag (T.toFun p)
  obtain ⟨χ, hχ, hχP, hχ0, -⟩ := Manifold.exists_contMDiff_small_eq_zero_iff (IA := 𝓘(ℝ, E))
    hO₁.isClosed_compl (P := fun x r => ∀ p ∈ T.domain, T.toFun p = x → x ∈ closure O₁ →
      ∀ s, 0 ≤ s → s ≤ r → good (s, p))
    (fun x r s hs h p hp hpx hx t ht hts => h p hp hpx hx t ht (hts.trans hs)) fun x => by
      by_cases hx : x ∈ closure O₁
      · obtain ⟨p, rfl⟩ := hOΩ hx
        obtain ⟨U, hU, N, hN, hUN⟩ := mem_nhds_prod_iff.1 (hgood p.2)
        obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
        refine ⟨r, hr, ?_⟩
        have h2 : (fun p : T.domain => T.toFun p) '' (Subtype.val ⁻¹' N) ∈ 𝓝 (T.toFun p) :=
          hT.isOpenMap.image_mem_nhds (continuous_subtype_val.continuousAt hN)
        filter_upwards [h2] with y hy p' hp' hpy _ s hs hsr
        obtain ⟨p'', hp'', rfl⟩ := hy
        have h3 : p' = p'' := T.injOn hp' p''.2 hpy
        exact hUN ⟨hrU (by simpa [abs_of_nonneg hs] using hsr), h3 ▸ hp''⟩
      · exact ⟨1, one_pos, (isClosed_closure.isOpen_compl.eventually_mem hx).mono
          fun y hy p hp hpy hy' => (hy hy').elim⟩
  have hg {p : Manifold.CotangentBundle IM M} (hp : p ∈ T.domain) (t : unitInterval) :
      good (t * χ (T.toFun p), p) := by
    by_cases h : T.toFun p ∈ O₁
    · exact (hχP _).2 p hp rfl (subset_closure h) _ (mul_nonneg t.2.1 (hχP _).1)
        (mul_le_of_le_one_left (hχP _).1 t.2.2)
    · rw [(hχ0 _).2 h, mul_zero]
      exact (hgood hp).self_of_nhds
  let G (q : unitInterval × X) : X :=
    if h : q.2 ∈ Ω then T.toFun (A (q.1 * χ q.2, h.choose)) else q.2
  have hG {p : Manifold.CotangentBundle IM M} (hp : p ∈ T.domain) (t : unitInterval) :
      G (t, T.toFun p) = T.toFun (A (t * χ (T.toFun p), p)) := by
    have h : T.toFun p ∈ Ω := ⟨⟨p, hp⟩, rfl⟩
    simp only [G, dif_pos h]
    rw [T.injOn h.choose.2 hp h.choose_spec]
  have hG' {x : X} (hx : x ∉ O₁) (t : unitInterval) : G (t, x) = x := by
    by_cases h : x ∈ Ω
    · obtain ⟨p, rfl⟩ := h
      simp only [hG p.2, (hχ0 _).2 hx, mul_zero, hA0]
    · exact dif_neg h
  have hGc : Continuous G := by
    refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
    by_cases hx : x ∈ Ω
    · obtain ⟨p, rfl⟩ := hx
      have h1 : IsOpenEmbedding (Prod.map id fun p : T.domain => T.toFun p :
        unitInterval × T.domain → unitInterval × X) := IsOpenEmbedding.id.prodMap hT
      refine (h1.continuousAt_iff (x := (t, p))).1 (Continuous.continuousAt ?_)
      have h2 : Continuous fun q : unitInterval × T.domain => A (q.1 * χ (T.toFun q.2), q.2) :=
        hA.comp (((continuous_subtype_val.comp continuous_fst).mul
          (hχ.continuous.comp (hT.continuous.comp continuous_snd))).prodMk
            (continuous_subtype_val.comp continuous_snd))
      exact (T.isLocalDiffeomorphOn.contMDiffOn.continuousOn.comp_continuous h2 fun q =>
        (hg q.2.2 q.1).1).congr fun q => (hG q.2.2 q.1).symm
    · refine continuousAt_snd.congr ?_
      filter_upwards [continuousAt_snd.eventually
        (isClosed_closure.isOpen_compl.mem_nhds fun h => hx (hOΩ h))] with q hq
      exact (hG' (fun h => hq (subset_closure h)) q.1).symm
  refine ⟨⟨G, hGc⟩, χ, hOp _ fun q => ?_, fun x => ?_, fun x => (hχP x).1,
    fun m => (hχP _).1.lt_of_ne' ((hχ0 _).not.2 (notMem_compl_iff.2 (hiO (mem_range_self m)))),
    fun p hp t => ⟨(hg hp t).1, hG hp t⟩⟩
  · by_cases h : q.2 ∈ Ω
    · obtain ⟨p, hp⟩ := h
      have h1 := (hg p.2 q.1).2
      rw [← hG p.2] at h1
      dsimp only at hp h1
      rwa [hp] at h1
    · rw [show (⟨G, hGc⟩ : C(unitInterval × X, X)) q = q.2 from dif_neg h]
      exact hdiag q.2
  · by_cases h : x ∈ Ω
    · obtain ⟨p, rfl⟩ := h
      exact (hG p.2 0).trans (by simp [hA0])
    · exact dif_neg h

/-- **Chains near the rays are pushed off the Lagrangian.**  A chain in the Lagrangian and the inner
cone, whose boundary is off the Lagrangian or in the cone, is one in the cone up to a boundary. -/
theorem CotangentTube.exists_eq_add_boundary (hi : IsClosed (range i))
    (hα : Continuous fun m => (⟨m, α m⟩ : Manifold.CotangentBundle IM M)) (hV : IsOpen V)
    (hV' : IsCone V) (hαV : ∀ m, ⟨m, α m⟩ ∈ V) {z : locallyFiniteChains X (k + 1)}
    (hz : z ∈ locallyFiniteChainsIn (T.toFun '' {p ∈ T.domain | p.2 = 0 ∨ p ∈ innerCone V α})
      (k + 1))
    (hz' : locallyFiniteBoundary k z ∈
      locallyFiniteChainsIn ((range i)ᶜ ∪ T.toFun '' (T.domain ∩ V)) k) :
    ∃ y ∈ locallyFiniteChainsIn (T.toFun '' (T.domain ∩ V)) (k + 1),
      ∃ b ∈ locallyFiniteChainsIn (T.toFun '' {p ∈ T.domain | p.2 = 0 ∨ p ∈ V}) (k + 2),
        z = y + locallyFiniteBoundary (k + 1) b := by
  obtain ⟨G, χ, hG, hG0, hχ, hχi, hGT⟩ := T.exists_push hi hα
  have h1 := locallyFiniteBoundary_prism k hG z
  rw [locallyFinitePush_eq_self (isProperMap_homotopySlice hG 0) hG0] at h1
  -- the points of the boundary are covectors in the cone
  have h2 : ∀ s, (locallyFiniteBoundary k z).1 s ≠ 0 → ∀ t, ∃ p ∈ T.domain,
      T.toFun p = SingularSimplex.toMap s t ∧ (p ∈ innerCone V α ∨ p.2 = 0 ∧ p ∈ V) := by
    intro s hs t
    obtain ⟨p, ⟨hp, h0 | hp'⟩, h⟩ := locallyFiniteBoundary_mem hz s hs t
    · obtain ⟨m, v⟩ := p
      obtain rfl : v = 0 := h0
      obtain h2 | ⟨q, ⟨hq, hqV⟩, h2⟩ := hz' s hs t
      · exact (h2 (h ▸ ⟨m, (T.apply_zero m).symm⟩)).elim
      · exact ⟨_, hp, h, .inr ⟨rfl, T.injOn hq hp (h2.trans h.symm) ▸ hqV⟩⟩
    · exact ⟨p, hp, h, .inl hp'⟩
  refine ⟨locallyFinitePush (k + 1) (isProperMap_homotopySlice hG 1) z -
    locallyFinitePrism k hG (locallyFiniteBoundary k z), sub_mem (locallyFinitePush_mem _ ?_ hz) ?_,
    -locallyFinitePrism (k + 1) hG z, neg_mem (extendChainMap_mem _ (fun w hw =>
      prismOperator_mem_singularChainsIn G (k + 1) ?_ hw) hz), ?_⟩
  · rintro _ ⟨p, ⟨hp, hp'⟩, rfl⟩
    refine ⟨_, ⟨(hGT p hp 1).1, innerCone_subset (α := α) ?_⟩, ((hGT p hp 1).2).symm⟩
    obtain h0 | hp' := hp'
    · obtain ⟨m, v⟩ := p
      obtain rfl : v = 0 := h0
      rw [T.apply_zero, zero_add]
      exact smul_mem_innerCone hαV hV' m (mul_pos one_pos (hχi m))
    · exact add_smul_mem_innerCone hp' (mul_nonneg zero_le_one (hχ _))
  · refine extendChainMap_mem _ (S := {x | ∃ p ∈ T.domain, T.toFun p = x ∧
      (p ∈ innerCone V α ∨ p.2 = 0 ∧ p ∈ V)}) (fun w hw =>
        prismOperator_mem_singularChainsIn G k ?_ hw) h2
    rintro _ ⟨p, hp, rfl, hp'⟩ t
    refine ⟨_, ⟨(hGT p hp t).1, ?_⟩, ((hGT p hp t).2).symm⟩
    obtain hp' | ⟨h0, hp'⟩ := hp'
    · exact innerCone_subset (add_smul_mem_innerCone hp' (mul_nonneg t.2.1 (hχ _)))
    · exact mem_of_zero_mem hV hV' (by rwa [← h0]) _
  · rintro _ ⟨p, ⟨hp, hp'⟩, rfl⟩ t
    refine ⟨_, ⟨(hGT p hp t).1, ?_⟩, ((hGT p hp t).2).symm⟩
    obtain h0 | hp' := hp'
    · obtain ⟨m, v⟩ := p
      obtain rfl : v = 0 := h0
      rw [T.apply_zero, zero_add]
      rcases (mul_nonneg t.2.1 (hχ (i m))).eq_or_lt with h | h
      · exact .inl (by rw [← h, zero_smul])
      · exact .inr (innerCone_subset (smul_mem_innerCone hαV hV' m h))
    · exact .inr (innerCone_subset (add_smul_mem_innerCone hp' (mul_nonneg t.2.1 (hχ _))))
  · rw [map_neg]
    linear_combination (norm := abel) h1

end SkeinsOnBranes
