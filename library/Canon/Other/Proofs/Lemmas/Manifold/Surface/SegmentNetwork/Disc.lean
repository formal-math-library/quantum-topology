import Canon.Other.Proofs.Lemmas.Analysis.FiniteLevelSets
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# A disc round the vertices of a network

In a connected surface without boundary finitely many points lie in one embedded plane. So do
the ends and meeting points of finitely many segments, and a generic circle round them cuts the
segments transversally: outside it they are finitely many disjoint arcs between points of the
circle.

## Main definitions

* `Canon.CircleCut`: the plane, the circle and the arcs outside it.

## Main results

* `Canon.exists_plane_containing_real`, `Canon.exists_plane_containing`: finitely many points lie
  in one plane, and may be put on its real axis;
* `Canon.exists_circleCut`: the cut.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]

/-- Finitely many points of a connected surface lie on the real axis of one embedded plane. -/
theorem exists_plane_containing_real [ConnectedSpace X] {Z : Set X} (hZ : Z.Finite) :
    ∃ D : ℂ → X, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ D ∧ Injective D ∧
      Z ⊆ range fun t : ℝ => D t := by
  set L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  induction Z, hZ using Set.Finite.induction_on with
  | empty =>
    obtain ⟨c, hc, hemb, -, -⟩ := exists_modelSpace_embedding_subset
      (E := EuclideanSpace ℝ (Fin 2)) isOpen_univ (mem_univ (Classical.arbitrary X))
    exact ⟨c ∘ L, fun p => (L.toDiffeomorph.isLocalDiffeomorph p).comp (K := 𝓡 2) (P := X) (hc _),
      hemb.injective.comp L.injective, empty_subset _⟩
  | @insert z Z hz hZ ih =>
    obtain ⟨D, hD, hi, hsub⟩ := ih
    obtain ⟨b, hb⟩ : ∃ b : ℝ, D b ∉ Z := by
      by_contra hn
      push Not at hn
      exact infinite_range_of_injective (hi.comp Complex.ofReal_injective)
        (hZ.subset (range_subset_iff.2 hn))
    obtain ⟨g, hg, hgz⟩ := exists_isIsotopicToIdIn_apply_eq (n := 2) hZ.isClosed.isOpen_compl
      (isPreconnected_compl_finite (E := EuclideanSpace ℝ (Fin 2))
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) hZ) hz hb
    obtain ⟨φ, rfl⟩ := hg.exists_diffeomorph
    refine ⟨φ.symm ∘ D, fun p => (hD p).comp (K := 𝓡 2) (P := X) (φ.symm.isLocalDiffeomorph _),
      φ.symm.injective.comp hi, insert_subset ⟨b, ?_⟩ fun y hy => ?_⟩
    · show φ.symm (D b) = z
      rw [← hgz, φ.symm_apply_apply]
    · obtain ⟨a, rfl⟩ := hsub hy
      refine ⟨a, ?_⟩
      show φ.symm (D a) = D a
      conv_lhs => rw [← hg.apply_of_notMem (x := D a) (not_not.2 hy)]
      exact φ.symm_apply_apply _

/-- Finitely many points of a connected surface lie in one embedded plane. -/
theorem exists_plane_containing [ConnectedSpace X] {Z : Set X} (hZ : Z.Finite) :
    ∃ D : ℂ → X, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ D ∧ Injective D ∧ Z ⊆ range D :=
  have ⟨D, hD, hi, hsub⟩ := exists_plane_containing_real hZ
  ⟨D, hD, hi, hsub.trans (range_comp_subset_range _ D)⟩

/-- A plane with a circle in it, all of `P` inside, and arcs of segments outside the circle that
start and end transversally on it at distinct points and with the inside cover the segments. -/
structure CircleCut (G : Set (ChartSegment X)) (P : Set X) where
  /-- The plane. -/
  plane : ℂ → X
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ plane
  injective_plane : Injective plane
  /-- A point of the circle off the segments. -/
  base : ℂ
  base_ne_zero : base ≠ 0
  base_notMem : plane base ∉ ChartSegment.carriers G
  subset_ball : P ⊆ plane '' ball 0 ‖base‖
  /-- The number of arcs. -/
  numArcs : ℕ
  /-- The segment of an arc. -/
  segment : Fin numArcs → ChartSegment X
  segment_mem : ∀ q, segment q ∈ G
  /-- The parameters of the ends, `false` for the start. -/
  endTime : Fin numArcs → Bool → ℝ
  endTime_mem : ∀ q b, endTime q b ∈ Icc (0 : ℝ) 1
  endTime_lt : ∀ q, endTime q false < endTime q true
  outside : ∀ q, ∀ t ∈ Ioo (endTime q false) (endTime q true),
    (segment q).point t ∉ plane '' closedBall 0 ‖base‖
  /-- The ends in the plane. -/
  endPoint : Fin numArcs → Bool → ℂ
  norm_endPoint : ∀ q b, ‖endPoint q b‖ = ‖base‖
  plane_endPoint : ∀ q b, plane (endPoint q b) = (segment q).point (endTime q b)
  endPoint_injective : Injective fun a : Fin numArcs × Bool => endPoint a.1 a.2
  deriv_start : ∀ q,
    0 < deriv (fun t => ‖invFun plane ((segment q).point t)‖ ^ 2) (endTime q false)
  deriv_end : ∀ q,
    deriv (fun t => ‖invFun plane ((segment q).point t)‖ ^ 2) (endTime q true) < 0
  arcs_disjoint : Pairwise fun q q' => Disjoint
    ((segment q).point '' Icc (endTime q false) (endTime q true))
    ((segment q').point '' Icc (endTime q' false) (endTime q' true))
  covers : ChartSegment.carriers G ⊆ plane '' ball 0 ‖base‖ ∪
    ⋃ q, (segment q).point '' Icc (endTime q false) (endTime q true)

/-- Finitely many segments with finitely many meetings are cut by a circle as above round any
given finite set. -/
theorem exists_circleCut [ConnectedSpace X] {G : Set (ChartSegment X)} (hG : G.Finite)
    (hmeet : ∀ s ∈ G, ∀ t ∈ G, s ≠ t → (s.carrier ∩ t.carrier).Finite) {P : Set X}
    (hP : P.Finite) : Nonempty (CircleCut G P) := by
  classical
  set Z : Set X := P ∪ (⋃ s ∈ G, {s.point 0, s.point 1}) ∪
    ⋃ s ∈ G, ⋃ t ∈ G \ {s}, s.carrier ∩ t.carrier with hZdef
  have hZ : Z.Finite := (hP.union (hG.biUnion fun s _ => by simp)).union
    (hG.biUnion fun s hs => (hG.subset sdiff_subset).biUnion fun t ht =>
      hmeet s hs t ht.1 (Ne.symm ht.2))
  obtain ⟨D, hD, hi, hZD⟩ := exists_plane_containing hZ
  have hDc : Continuous D := hD.contMDiff.continuous
  set N : ChartSegment X → ℝ → ℝ := fun s t => ‖invFun D (s.point t)‖ ^ 2
  have hopen : ∀ s : ChartSegment X, IsOpen (s.point ⁻¹' range D) := fun s =>
    hD.isOpen_range.preimage s.contMDiff_point.continuous
  have hNs : ∀ s : ChartSegment X, ContDiffOn ℝ ∞ (N s) (s.point ⁻¹' range D) := fun s =>
    (((contMDiffOn_invFun_of_isLocalDiffeomorph hD hi).comp s.contMDiff_point.contMDiffOn
      subset_rfl).contDiffOn).norm_sq ℝ
  -- a generic radius
  have hnull : ∀ s : ChartSegment X,
      MeasureTheory.volume (N s '' {t | t ∈ s.point ⁻¹' range D ∧ deriv (N s) t = 0}) = 0 := by
    refine fun s => MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
      MeasureTheory.volume (f' := fun _ => 0) (fun t ⟨ht, h0⟩ => ?_) fun t _ => ?_
    · have := (((hNs s).contDiffAt ((hopen s).mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
      rw [h0] at this
      simpa using this.hasFDerivAt.hasFDerivWithinAt
    · simp [ContinuousLinearMap.det]
  obtain ⟨R, hR⟩ := ((hZ.preimage hi.injOn).isCompact.image continuous_norm).bddAbove
  obtain ⟨v, ⟨hv, hgen⟩⟩ : ∃ v : ℝ, v ∈ Ioi ((|R| + 1) ^ 2) ∧ ∀ s ∈ G, ∀ t ∈ s.point ⁻¹' range D,
      N s t = v → deriv (N s) t ≠ 0 := by
    by_contra hn
    push Not at hn
    have hsub : Ioi ((|R| + 1) ^ 2) ⊆
        ⋃ s ∈ G, N s '' {t | t ∈ s.point ⁻¹' range D ∧ deriv (N s) t = 0} := fun v hv => by
      obtain ⟨s, hs, t, ht, hNv, h0⟩ := hn v hv
      exact mem_iUnion₂.2 ⟨s, hs, t, ⟨ht, h0⟩, hNv⟩
    have h0 := MeasureTheory.measure_mono_null hsub
      ((MeasureTheory.measure_biUnion_null_iff hG.countable).2 fun s _ => hnull s)
    simp at h0
  have hv0 : 0 ≤ v := le_of_lt ((by positivity : (0 : ℝ) ≤ (|R| + 1) ^ 2).trans_lt hv)
  set r := Real.sqrt v
  have hr2 : r ^ 2 = v := Real.sq_sqrt hv0
  have hr : |R| + 1 < r := Real.lt_sqrt (by positivity) |>.2 hv
  have hr0 : 0 < r := lt_of_le_of_lt (by positivity) hr
  have hZball : Z ⊆ D '' ball 0 r := fun z hz => by
    obtain ⟨a, rfl⟩ := hZD hz
    refine ⟨a, mem_ball_zero_iff.2 ?_, rfl⟩
    linarith [hR (mem_image_of_mem norm (show a ∈ D ⁻¹' Z from hz)), le_abs_self R]
  have hinside : ∀ (s : ChartSegment X) t, s.point t ∈ D '' ball 0 r ↔
      s.point t ∈ range D ∧ N s t < r ^ 2 := fun s t => by
    constructor
    · rintro ⟨a, ha, he⟩
      refine ⟨⟨a, he⟩, ?_⟩
      show ‖invFun D (s.point t)‖ ^ 2 < r ^ 2
      rw [← he, leftInverse_invFun hi a]
      exact pow_lt_pow_left₀ (mem_ball_zero_iff.1 ha) (norm_nonneg _) two_ne_zero
    · rintro ⟨⟨a, he⟩, hN⟩
      refine ⟨a, mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 hr0.le ?_), he⟩
      simpa [N, ← he, leftInverse_invFun hi a] using hN
  have hsphere : ∀ (s : ChartSegment X) t, s.point t ∈ D '' sphere 0 r ↔
      s.point t ∈ range D ∧ N s t = r ^ 2 := fun s t => by
    constructor
    · rintro ⟨a, ha, he⟩
      refine ⟨⟨a, he⟩, ?_⟩
      show ‖invFun D (s.point t)‖ ^ 2 = r ^ 2
      rw [← he, leftInverse_invFun hi a, mem_sphere_zero_iff_norm.1 ha]
    · rintro ⟨⟨a, he⟩, hN⟩
      refine ⟨a, mem_sphere_zero_iff_norm.2 ((pow_left_inj₀ (norm_nonneg _) hr0.le two_ne_zero).1
        ?_), he⟩
      simpa [N, ← he, leftInverse_invFun hi a] using hN
  -- the crossings with the circle
  set F : ChartSegment X → Set ℝ := fun s => Icc 0 1 ∩ s.point ⁻¹' (D '' sphere 0 r)
  have hFd : ∀ s ∈ G, ∀ t ∈ F s, deriv (N s) t ≠ 0 := fun s hs t ht =>
    hgen s hs t ((hsphere s t).1 ht.2).1 (((hsphere s t).1 ht.2).2.trans hr2)
  have hFfin : ∀ s ∈ G, (F s).Finite := fun s hs => by
    refine (finite_setOf_of_forall_eventually_not
      (p := fun t => s.point t ∈ D '' sphere 0 r) isCompact_Icc fun t ht => ?_)
    by_cases h : s.point t ∈ D '' sphere 0 r
    · have hd := (((hNs s).contDiffAt ((hopen s).mem_nhds ((hsphere s t).1 h).1)).differentiableAt
        (by simp)).hasDerivAt.eventually_ne (c := r ^ 2) (hFd s hs t ⟨ht, h⟩)
      exact hd.mono fun u hu h' => hu ((hsphere s u).1 h').2
    · exact eventually_nhdsWithin_of_eventually_nhds
        ((((isCompact_sphere _ _).image hDc).isClosed.preimage
          s.contMDiff_point.continuous).isOpen_compl.eventually_mem h)
  have hFo : ∀ s ∈ G, ∀ t ∈ F s, t ∈ Ioo (0 : ℝ) 1 := fun s hs t ht => by
    have hend : ∀ z ∈ ({s.point 0, s.point 1} : Set X), z ∉ D '' sphere 0 r := fun z hz hzs => by
      obtain ⟨a, ha, rfl⟩ := hZball (.inl (.inr (mem_iUnion₂.2 ⟨s, hs, hz⟩)))
      obtain ⟨b, hb, hab⟩ := hzs
      rw [hi hab] at hb
      exact (mem_ball_zero_iff.1 ha).ne (mem_sphere_zero_iff_norm.1 hb)
    exact ⟨ht.1.1.lt_of_ne fun h => hend _ (.inl rfl) (h ▸ ht.2),
      ht.1.2.lt_of_ne fun h => hend _ (.inr rfl) (h ▸ ht.2)⟩
  -- the arcs
  set Out : ChartSegment X → ℝ × ℝ → Prop := fun s p => p.1 ∈ F s ∧ p.2 ∈ F s ∧ p.1 < p.2 ∧
    Disjoint (Ioo p.1 p.2) (F s) ∧ Disjoint (s.point '' Ioo p.1 p.2) (D '' closedBall 0 r)
  set A : Set (ChartSegment X × ℝ × ℝ) := {e | e.1 ∈ G ∧ Out e.1 e.2}
  have hA : A.Finite := (hG.biUnion fun s hs => ((finite_singleton s).prod
    ((hFfin s hs).prod (hFfin s hs)))).subset fun e he =>
      mem_iUnion₂.2 ⟨e.1, he.1, rfl, he.2.1, he.2.2.1⟩
  have : Fintype A := hA.fintype
  set eA : Fin (Fintype.card A) → ChartSegment X × ℝ × ℝ := fun q => ((Fintype.equivFin A).symm q).1
  have heA : ∀ q, eA q ∈ A := fun q => ((Fintype.equivFin A).symm q).2
  set T : Fin (Fintype.card A) → Bool → ℝ := fun q b => bif b then (eA q).2.2 else (eA q).2.1
  have hT : ∀ q b, T q b ∈ F (eA q).1 := fun q b => by
    cases b
    exacts [(heA q).2.1, (heA q).2.2.1]
  choose V hV hVeq using fun q b => (hT q b).2
  -- outside a piece of the segment the square of the norm is larger
  have hsign : ∀ e ∈ A, 0 < deriv (N e.1) e.2.1 ∧ deriv (N e.1) e.2.2 < 0 := by
    rintro ⟨s, a, b⟩ ⟨hs, ha, hb, hab, hF', hout⟩
    simp only at hab hF' hout ⊢
    have hge : ∀ t ∈ Ioo a b, s.point t ∈ range D → r ^ 2 < N s t := fun t ht hd => by
      rcases lt_trichotomy (N s t) (r ^ 2) with h | h | h
      · exact absurd (image_mono ball_subset_closedBall ((hinside s t).2 ⟨hd, h⟩))
          (disjoint_left.1 hout ⟨t, ht, rfl⟩)
      · exact absurd (image_mono sphere_subset_closedBall ((hsphere s t).2 ⟨hd, h⟩))
          (disjoint_left.1 hout ⟨t, ht, rfl⟩)
      · exact h
    constructor
    · have hda := ((hsphere s a).1 ha.2)
      have hd := (((hNs s).contDiffAt ((hopen s).mem_nhds hda.1)).differentiableAt
        (by simp)).hasDerivAt
      refine lt_of_le_of_ne (le_of_not_gt fun hneg => ?_) (hFd s hs a ha).symm
      have hev := ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi a) (lt_irrefl a)).1
        hd.hasDerivWithinAt).eventually (Iio_mem_nhds hneg)
      obtain ⟨t, ⟨ht, hsl⟩, hd'⟩ := ((Filter.Eventually.and
        (Ioo_mem_nhdsGT hab : Ioo a b ∈ 𝓝[>] a) hev).and
        (nhdsWithin_le_nhds ((hopen s).mem_nhds hda.1))).exists
      have := hge t ht hd'
      simp only [slope_def_field] at hsl
      rw [div_neg_iff] at hsl
      rcases hsl with ⟨-, h⟩ | ⟨h, -⟩ <;> linarith [ht.1, hda.2]
    · have hdb := ((hsphere s b).1 hb.2)
      have hd := (((hNs s).contDiffAt ((hopen s).mem_nhds hdb.1)).differentiableAt
        (by simp)).hasDerivAt
      refine lt_of_le_of_ne (le_of_not_gt fun hpos => ?_) (hFd s hs b hb)
      have hev := ((hasDerivWithinAt_iff_tendsto_slope' (s := Iio b) (lt_irrefl b)).1
        hd.hasDerivWithinAt).eventually (Ioi_mem_nhds hpos)
      obtain ⟨t, ⟨ht, hsl⟩, hd'⟩ := ((Filter.Eventually.and
        (Ioo_mem_nhdsLT hab : Ioo a b ∈ 𝓝[<] b) hev).and
        (nhdsWithin_le_nhds ((hopen s).mem_nhds hdb.1))).exists
      have := hge t ht hd'
      simp only [slope_def_field] at hsl
      rw [div_pos_iff] at hsl
      rcases hsl with ⟨-, h⟩ | ⟨h, -⟩ <;> linarith [ht.2, hdb.2]
  have hVinj : Injective fun p : Fin (Fintype.card A) × Bool => V p.1 p.2 := by
    rintro ⟨q, b⟩ ⟨q', b'⟩ h
    have hp : (eA q).1.point (T q b) = (eA q').1.point (T q' b') := by
      rw [← hVeq q b, ← hVeq q' b', show V q b = V q' b' from h]
    by_cases hs : (eA q).1 = (eA q').1
    swap
    · obtain ⟨a, ha, hae⟩ := hZball (.inr (mem_iUnion₂.2 ⟨_, (heA q).1, mem_iUnion₂.2 ⟨_,
        ⟨(heA q').1, Ne.symm hs⟩, ⟨_, (hT q b).1, rfl⟩, _, (hT q' b').1, hp.symm⟩⟩))
      rw [← hVeq q b] at hae
      rw [hi hae] at ha
      exact absurd (mem_sphere_zero_iff_norm.1 (hV q b)) (mem_ball_zero_iff.1 ha).ne
    rw [← hs] at hp
    have ht : T q b = T q' b' := (eA q).1.injective_point hp
    obtain ⟨h1, h1'⟩ := hsign _ (heA q)
    obtain ⟨h2, h2'⟩ := hsign _ (heA q')
    rw [← hs] at h2 h2'
    cases b <;> cases b' <;> simp only [T, cond_true, cond_false] at ht
    rotate_left
    · rw [ht] at h1; linarith
    · rw [ht] at h1'; linarith
    rotate_right
    all_goals
      have he : eA q = eA q' := by
        refine Prod.ext hs (Prod.ext ?_ ?_)
        all_goals
          obtain ⟨-, ha, hb, hab, hF₁, -⟩ := heA q
          obtain ⟨-, ha', hb', hab', hF₂, -⟩ := heA q'
          rw [← hs] at ha' hb' hF₂
          first
            | exact ht
            | (refine le_antisymm (le_of_not_gt fun hlt => ?_) (le_of_not_gt fun hlt => ?_)
               all_goals first
                 | exact disjoint_left.1 hF₁ ⟨by linarith, hlt⟩ hb'
                 | exact disjoint_left.1 hF₂ ⟨by linarith, hlt⟩ hb
                 | exact disjoint_left.1 hF₁ ⟨hlt, by linarith⟩ ha'
                 | exact disjoint_left.1 hF₂ ⟨hlt, by linarith⟩ ha)
      exact Prod.ext ((Fintype.equivFin A).symm.injective (Subtype.ext he)) rfl
  obtain ⟨base, hbase, hbG⟩ : ∃ a ∈ sphere (0 : ℂ) r, D a ∉ ChartSegment.carriers G := by
    by_contra hn
    push Not at hn
    have hinf : (sphere (0 : ℂ) r).Infinite := by
      refine Infinite.mono (image_subset_iff.2 fun x hx => ?_)
        ((Ioo_infinite (neg_lt_self hr0)).image
          (f := fun x : ℝ => (⟨x, Real.sqrt (r ^ 2 - x ^ 2)⟩ : ℂ))
          fun x _ y _ h => congrArg Complex.re h)
      have h2 : x ^ 2 ≤ r ^ 2 := sq_le_sq' hx.1.le hx.2.le
      rw [mem_preimage, mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_mk,
        Real.mul_self_sqrt (by linarith), show x * x + (r ^ 2 - x ^ 2) = r ^ 2 by ring,
        Real.sqrt_sq hr0.le]
    refine hinf ((hG.biUnion fun s hs => ((hFfin s hs).image s.point).preimage hi.injOn).subset
      fun a ha => ?_)
    obtain ⟨s, hs, t, ht, hst⟩ := ChartSegment.mem_carriers.1 (hn a ha)
    exact mem_iUnion₂.2 ⟨s, hs, t, ⟨ht, a, ha, hst.symm⟩, hst⟩
  have hb : ‖base‖ = r := mem_sphere_zero_iff_norm.1 hbase
  refine ⟨{
    plane := D
    isLocalDiffeomorph := hD
    injective_plane := hi
    base := base
    base_ne_zero := by rw [← norm_pos_iff, hb]; exact hr0
    base_notMem := hbG
    subset_ball := by rw [hb]; exact fun z hz => hZball (.inl (.inl hz))
    numArcs := Fintype.card A
    segment := fun q => (eA q).1
    segment_mem := fun q => (heA q).1
    endTime := T
    endTime_mem := fun q b => (hT q b).1
    endTime_lt := fun q => (heA q).2.2.2.1
    outside := fun q t ht => by
      rw [hb]
      exact disjoint_left.1 (heA q).2.2.2.2.2 ⟨t, ht, rfl⟩
    endPoint := V
    norm_endPoint := fun q b => by rw [hb]; exact mem_sphere_zero_iff_norm.1 (hV q b)
    plane_endPoint := hVeq
    endPoint_injective := hVinj
    deriv_start := fun q => (hsign _ (heA q)).1
    deriv_end := fun q => (hsign _ (heA q)).2
    arcs_disjoint := fun q q' hne => disjoint_left.2 ?_
    covers := ?_ }⟩
  · -- different segments meet inside only, and pieces of one segment are at distinct ends
    rintro x ⟨t, ht, rfl⟩ ⟨t', ht', he⟩
    have hoff : (eA q).1.point t ∉ D '' ball 0 r := by
      rcases ht.1.eq_or_lt with h | h
      · rw [← h, ← hVeq q false]
        rintro ⟨a, ha, hae⟩
        rw [hi hae] at ha
        exact (mem_ball_zero_iff.1 ha).ne (mem_sphere_zero_iff_norm.1 (hV q false))
      rcases ht.2.eq_or_lt with h' | h'
      · rw [h', ← hVeq q true]
        rintro ⟨a, ha, hae⟩
        rw [hi hae] at ha
        exact (mem_ball_zero_iff.1 ha).ne (mem_sphere_zero_iff_norm.1 (hV q true))
      · exact fun h'' => disjoint_left.1 (heA q).2.2.2.2.2 ⟨t, ⟨h, h'⟩, rfl⟩
          (image_mono ball_subset_closedBall h'')
    by_cases hs : (eA q).1 = (eA q').1
    swap
    · exact hoff (hZball (.inr (mem_iUnion₂.2 ⟨_, (heA q).1, mem_iUnion₂.2 ⟨_,
        ⟨(heA q').1, Ne.symm hs⟩, ⟨t, ⟨(hT q false).1.1.trans ht.1, ht.2.trans (hT q true).1.2⟩,
          rfl⟩, t', ⟨(hT q' false).1.1.trans ht'.1, ht'.2.trans (hT q' true).1.2⟩, he⟩⟩)))
    rw [← hs] at he
    obtain rfl : t' = t := (eA q).1.injective_point he
    -- an end of one piece is not inside the other
    have hgap : ∀ q q', (eA q).1 = (eA q').1 → ∀ b, T q b ∉ Ioo (T q' false) (T q' true) :=
      fun q q' hs b hb => disjoint_left.1 (heA q').2.2.2.2.1 hb (hs ▸ hT q b)
    have h1 := hgap q q' hs false
    have h2 := hgap q q' hs true
    have h3 := hgap q' q hs.symm false
    have h4 := hgap q' q hs.symm true
    have hne' : ∀ b b', T q b ≠ T q' b' := fun b b' h => hne (congrArg Prod.fst
      (hVinj (a₁ := (q, b)) (a₂ := (q', b')) (hi ((hVeq q b).trans
        ((congrArg (eA q).1.point h).trans ((congrArg (fun s => ChartSegment.point s (T q' b'))
          hs).trans (hVeq q' b').symm))))))
    have n1 := hne' false false
    have n2 := hne' false true
    have n3 := hne' true false
    simp only [mem_Ioo, not_and_or, not_lt] at h1 h2 h3 h4
    have hlt := (heA q).2.2.2.1
    have hlt' := (heA q').2.2.2.1
    simp only [T, cond_true, cond_false] at h1 h2 h3 h4 n1 n2 n3 ht ht'
    obtain ⟨hl, hu⟩ := ht
    obtain ⟨hl', hu'⟩ := ht'
    rcases lt_or_gt_of_ne n1 with h | h
    · rcases h3 with h' | h'
      · linarith
      · exact absurd (le_antisymm (hl'.trans hu) h') (fun e => n3 e.symm)
    · rcases h1 with h' | h'
      · linarith
      · exact absurd (le_antisymm (hl.trans hu') h') n2
  rw [hb]
  intro x hx
  obtain ⟨s, hs, t, ht, rfl⟩ := ChartSegment.mem_carriers.1 hx
  by_cases hball : s.point t ∈ D '' ball 0 r
  · exact .inl hball
  -- points outside the closed disc lie on arcs, and the others are limits of such points
  set C : Set ℝ := ⋃ q ∈ {q | (eA q).1 = s}, Icc (T q false) (T q true)
  have hC : IsClosed C := (Set.toFinite _).isClosed_biUnion fun q _ => isClosed_Icc
  suffices htC : t ∈ C by
    obtain ⟨q, hq, hqt⟩ := mem_iUnion₂.1 htC
    exact .inr (mem_iUnion.2 ⟨q, t, hqt, congrFun (congrArg ChartSegment.point hq) t⟩)
  have hout : ∀ u ∈ Icc (0 : ℝ) 1, s.point u ∉ D '' closedBall 0 r → u ∈ C := fun u hu hu' => by
    set Fs := (hFfin s hs).toFinset
    have hmem : ∀ v, v ∈ Fs ↔ v ∈ F s := fun v => (hFfin s hs).mem_toFinset
    have huF : u ∉ F s := fun h => hu' (image_mono sphere_subset_closedBall h.2)
    have hbetween : ∀ v, v ∈ ({0, 1} : Set ℝ) → ∃ w ∈ F s, w ∈ uIcc v u := fun v hv => by
      by_contra hn
      push Not at hn
      have hv01 : v ∈ Icc (0 : ℝ) 1 := by rcases hv with rfl | rfl <;> simp
      have hc : IsPreconnected (s.point '' uIcc v u) :=
        isPreconnected_uIcc.image _ s.contMDiff_point.continuous.continuousOn
      have hin : s.point v ∈ D '' ball 0 r :=
        hZball (.inl (.inr (mem_iUnion₂.2 ⟨s, hs, by rcases hv with rfl | rfl <;> simp⟩)))
      have hcov : s.point '' uIcc v u ⊆ D '' ball 0 r ∪ (D '' closedBall 0 r)ᶜ := by
        rintro _ ⟨w, hw, rfl⟩
        by_contra h
        rw [mem_union, not_or, mem_compl_iff, not_not] at h
        obtain ⟨a, ha, hae⟩ := h.2
        refine hn w ⟨uIcc_subset_Icc hv01 hu hw, a, ?_, hae⟩ hw
        exact mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 ha)
          (le_of_not_gt fun hlt => h.1 ⟨a, mem_ball_zero_iff.2 hlt, hae⟩))
      rcases hc.subset_or_subset (hD.isOpenMap _ isOpen_ball)
        ((isCompact_closedBall _ _).image hDc).isClosed.isOpen_compl
        (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) hcov with h | h
      · exact hu' (image_mono ball_subset_closedBall (h (mem_image_of_mem _ right_mem_uIcc)))
      · exact h (mem_image_of_mem _ left_mem_uIcc) (image_mono ball_subset_closedBall hin)
    obtain ⟨w₀, hw₀, hw₀'⟩ := hbetween 0 (.inl rfl)
    obtain ⟨w₁, hw₁, hw₁'⟩ := hbetween 1 (.inr rfl)
    rw [uIcc_of_le hu.1] at hw₀'
    rw [uIcc_of_ge hu.2] at hw₁'
    have hl : (Fs.filter (· < u)).Nonempty := ⟨w₀, Finset.mem_filter.2
      ⟨(hmem _).2 hw₀, hw₀'.2.lt_of_ne fun h => huF (h ▸ hw₀)⟩⟩
    have hr' : (Fs.filter (u < ·)).Nonempty := ⟨w₁, Finset.mem_filter.2
      ⟨(hmem _).2 hw₁, hw₁'.1.lt_of_ne fun h => huF (h.symm ▸ hw₁)⟩⟩
    obtain ⟨ha, hau⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hl)
    obtain ⟨hb', hub⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hr')
    set a := (Fs.filter (· < u)).max' hl
    set b := (Fs.filter (u < ·)).min' hr'
    rw [hmem] at ha hb'
    have hgap : Disjoint (Ioo a b) (F s) := disjoint_left.2 fun v hv hvF => by
      rcases lt_trichotomy v u with h | h | h
      · exact not_le.2 hv.1 (Finset.le_max' _ v (Finset.mem_filter.2 ⟨(hmem v).2 hvF, h⟩))
      · exact huF (h ▸ hvF)
      · exact not_le.2 hv.2 (Finset.min'_le _ v (Finset.mem_filter.2 ⟨(hmem v).2 hvF, h⟩))
    have hdis : Disjoint (s.point '' Ioo a b) (D '' closedBall 0 r) := by
      have hc : IsPreconnected (s.point '' Ioo a b) :=
        isPreconnected_Ioo.image _ s.contMDiff_point.continuous.continuousOn
      have hcov : s.point '' Ioo a b ⊆ D '' ball 0 r ∪ (D '' closedBall 0 r)ᶜ := by
        rintro _ ⟨v, hv, rfl⟩
        by_contra h
        rw [mem_union, not_or, mem_compl_iff, not_not] at h
        obtain ⟨c, hc, hce⟩ := h.2
        refine disjoint_left.1 hgap hv ⟨⟨ha.1.1.trans hv.1.le, hv.2.le.trans hb'.1.2⟩, c, ?_, hce⟩
        exact mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hc)
          (le_of_not_gt fun hlt => h.1 ⟨c, mem_ball_zero_iff.2 hlt, hce⟩))
      rcases hc.subset_or_subset (hD.isOpenMap _ isOpen_ball)
        ((isCompact_closedBall _ _).image hDc).isClosed.isOpen_compl
        (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) hcov with h | h
      · exact absurd (image_mono ball_subset_closedBall (h ⟨u, ⟨hau, hub⟩, rfl⟩)) hu'
      · exact disjoint_compl_left.mono_left h
    have hmemA : (s, a, b) ∈ A := ⟨hs, ha, hb', hau.trans hub, hgap, hdis⟩
    refine mem_iUnion₂.2 ⟨Fintype.equivFin A ⟨_, hmemA⟩, ?_, ?_⟩
    · show (eA _).1 = s
      simp [eA]
    · show u ∈ Icc (T _ false) (T _ true)
      simp only [T, eA, Equiv.symm_apply_apply, cond_false, cond_true]
      exact ⟨hau.le, hub.le⟩
  by_cases hclosed : s.point t ∈ D '' closedBall 0 r
  swap
  · exact hout t ht hclosed
  obtain ⟨a, ha, hae⟩ := hclosed
  have htF : t ∈ F s := ⟨ht, a, mem_sphere_zero_iff_norm.2 (le_antisymm
    (mem_closedBall_zero_iff.1 ha)
    (le_of_not_gt fun hlt => hball ⟨a, mem_ball_zero_iff.2 hlt, hae⟩)), hae⟩
  have hd := (((hNs s).contDiffAt ((hopen s).mem_nhds ⟨a, hae⟩)).differentiableAt
    (by simp)).hasDerivAt
  have hNt : N s t = r ^ 2 := ((hsphere s t).1 htF.2).2
  rw [← hC.closure_eq, mem_closure_iff_frequently]
  have hnear : ∀ᶠ u in 𝓝 t, u ∈ Icc (0 : ℝ) 1 ∧ s.point u ∈ range D :=
    Filter.Eventually.and (Icc_mem_nhds (hFo s hs t htF).1 (hFo s hs t htF).2)
      ((hopen s).mem_nhds ⟨a, hae⟩)
  have key : ∀ u, u ∈ Icc (0 : ℝ) 1 ∧ s.point u ∈ range D → r ^ 2 < N s u → u ∈ C :=
    fun u hu hlt => hout u hu.1 fun ⟨c, hc, hce⟩ => by
      have : N s u ≤ r ^ 2 := by
        simp only [N, ← hce, leftInverse_invFun hi c]
        exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hc) 2
      linarith
  rcases lt_or_gt_of_ne (hFd s hs t htF) with h | h
  · refine Frequently.filter_mono ?_ (nhdsWithin_le_nhds (s := Iio t))
    refine Eventually.frequently ?_
    filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin,
      ((hasDerivWithinAt_iff_tendsto_slope' (s := Iio t) (lt_irrefl t)).1
        hd.hasDerivWithinAt).eventually (Iio_mem_nhds h)]
      with u hu (hut : u < t) hsl
    simp only [slope_def_field, div_neg_iff] at hsl
    refine key u hu ?_
    rcases hsl with ⟨h', -⟩ | ⟨-, h'⟩ <;> linarith
  · refine Frequently.filter_mono ?_ (nhdsWithin_le_nhds (s := Ioi t))
    refine Eventually.frequently ?_
    filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin,
      ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi t) (lt_irrefl t)).1
        hd.hasDerivWithinAt).eventually (Ioi_mem_nhds h)]
      with u hu (hut : t < u) hsl
    simp only [slope_def_field, div_pos_iff] at hsl
    refine key u hu ?_
    rcases hsl with ⟨h', -⟩ | ⟨-, h'⟩ <;> linarith

end Canon
