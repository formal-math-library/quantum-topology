import Canon.Bordism.Higher.SubmanifoldSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseInverse
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Submanifolds near a given one

A closed submanifold `N` is near `M`, on a compact set, when it is there the image of an embedding
of `M` close to the inclusion. The pairs of `N` and the embedding form a space in which only the
pair of `M` and its inclusion is not isolated. Over this space the submanifolds near a point of `M`
are the values of one smooth family of sections.
-/

open Set Filter HigherBord
open scoped ContDiff Topology Nat

noncomputable section

namespace Links5.SubmanifoldSpace

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

/-- Near its point `e` the set `N` consists of the values of a smooth section of `π`. -/
def IsGraphAt {T : Submodule ℝ E} (π : E →L[ℝ] T) (N : Set E) (e : E) : Prop :=
  ∃ (B : Set T) (σ : T → E), IsOpen B ∧ ContDiffOn ℝ ∞ σ B ∧ (∀ t ∈ B, σ t ∈ N ∧ π (σ t) = t) ∧
    ∀ᶠ e' in 𝓝 e, e' ∈ N → π e' ∈ B ∧ σ (π e') = e'

/-- A closed submanifold together with a map from the closed submanifold `M`. -/
structure Nearby (M : ClosedSubmanifold (univ : Set E) d) where
  /-- The submanifold. -/
  sub : ClosedSubmanifold (univ : Set E) d
  /-- The map. -/
  emb : M.1 → E

namespace Nearby

variable {M : ClosedSubmanifold (univ : Set E) d}

/-- The submanifold `M` with its inclusion. -/
def base (M : ClosedSubmanifold (univ : Set E) d) : Nearby M := ⟨M, (↑)⟩

/-- The submanifolds that agree on `K` with the image of the map, an embedding of `M` within `ε` of
the inclusion to order `k`. So they lie in the basic neighbourhood `M.basicNhd K k fun _ => ε`. -/
def basicNhd (M : ClosedSubmanifold (univ : Set E) d) (K : Set E) (k : ℕ) (ε : ℝ) :
    Set (Nearby M) :=
  {q | IsEmbeddingInto M.1 univ q.emb ∧ IsNearInclusion M.1 k (fun _ => ε) q.emb ∧
    q.sub.1 ∩ K = range q.emb ∩ K}

/-- Agreement on a larger compact set, to higher order and within a smaller distance is stronger. -/
theorem basicNhd_mono {K K' : Set E} {k k' : ℕ} {ε ε' : ℝ} (hK : K ⊆ K') (hk : k ≤ k')
    (hε : ε' ≤ ε) : basicNhd M K' k' ε' ⊆ basicNhd M K k ε := by
  rintro q ⟨he, hn, hq⟩
  refine ⟨he, fun x => ?_, ?_⟩
  · obtain ⟨g, hg, hgj, hb⟩ := hn x
    exact ⟨g, hg, hgj, fun i hi => (hb i (hi.trans hk)).trans_le hε⟩
  · rw [← inter_eq_right.2 hK, ← inter_assoc, ← inter_assoc, hq]

/-- The submanifold `M` with its inclusion lies in each basic neighbourhood. -/
theorem base_mem_basicNhd (K : Set E) (k : ℕ) {ε : ℝ} (hε : 0 < ε) : base M ∈ basicNhd M K k ε := by
  refine ⟨⟨.subtypeVal, subset_univ _, fun x => ⟨id, contDiff_id, .of_forall fun _ => rfl,
    fun v _ hv => by simpa using hv⟩⟩, fun x => ⟨0, contDiff_const, .of_forall fun y => ?_,
    fun i _ => ?_⟩, ?_⟩
  · simp [base]
  · rw [show (0 : E → E) = fun _ => 0 from rfl, iteratedFDeriv_fun_zero]
    simpa using hε
  · simp [base]

/-- The pairs other than that of `M` and its inclusion are isolated; that pair has the basic
neighbourhoods for compact sets. -/
instance : TopologicalSpace (Nearby M) where
  IsOpen s := base M ∈ s → ∃ (K : Set E) (k : ℕ) (ε : ℝ), IsCompact K ∧ 0 < ε ∧ basicNhd M K k ε ⊆ s
  isOpen_univ _ := ⟨∅, 0, 1, isCompact_empty, one_pos, subset_univ _⟩
  isOpen_inter s t hs ht h := by
    obtain ⟨K, k, ε, hK, hε, hsub⟩ := hs h.1
    obtain ⟨K', k', ε', hK', hε', hsub'⟩ := ht h.2
    exact ⟨K ∪ K', max k k', min ε ε', hK.union hK', lt_min hε hε', subset_inter
      ((basicNhd_mono subset_union_left (le_max_left _ _) (min_le_left _ _)).trans hsub)
      ((basicNhd_mono subset_union_right (le_max_right _ _) (min_le_right _ _)).trans hsub')⟩
  isOpen_sUnion S hS := by
    rintro ⟨s, hs, hb⟩
    obtain ⟨K, k, ε, hK, hε, hsub⟩ := hS s hs hb
    exact ⟨K, k, ε, hK, hε, hsub.trans (subset_sUnion_of_mem hs)⟩

/-- A set of pairs is open when it contains a basic neighbourhood of the inclusion as soon as it
contains the inclusion. -/
theorem isOpen_iff {s : Set (Nearby M)} : IsOpen s ↔ (base M ∈ s → ∃ (K : Set E) (k : ℕ) (ε : ℝ),
    IsCompact K ∧ 0 < ε ∧ basicNhd M K k ε ⊆ s) := Iff.rfl

/-- The basic neighbourhoods form a basis of neighbourhoods of the inclusion. -/
theorem mem_nhds_base {s : Set (Nearby M)} : s ∈ 𝓝 (base M) ↔ ∃ (K : Set E) (k : ℕ) (ε : ℝ),
    IsCompact K ∧ 0 < ε ∧ basicNhd M K k ε ⊆ s := by
  constructor
  · intro h
    obtain ⟨t, hts, ht, hb⟩ := mem_nhds_iff.1 h
    obtain ⟨K, k, ε, hK, hε, hsub⟩ := isOpen_iff.1 ht hb
    exact ⟨K, k, ε, hK, hε, hsub.trans hts⟩
  · rintro ⟨K, k, ε, hK, hε, hsub⟩
    exact mem_of_superset (IsOpen.mem_nhds (isOpen_iff.2 fun _ => ⟨K, k, ε, hK, hε, subset_rfl⟩)
      (base_mem_basicNhd K k hε)) hsub

/-- The basic neighbourhoods are neighbourhoods. -/
theorem basicNhd_mem_nhds {K : Set E} (hK : IsCompact K) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    basicNhd M K k ε ∈ 𝓝 (base M) :=
  mem_nhds_base.2 ⟨K, k, ε, hK, hε, subset_rfl⟩

/-- The basic neighbourhoods are open. -/
theorem isOpen_basicNhd {K : Set E} (hK : IsCompact K) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsOpen (basicNhd M K k ε) :=
  isOpen_iff.2 fun _ => ⟨K, k, ε, hK, hε, subset_rfl⟩

/-- A pair other than that of `M` and its inclusion is isolated. -/
theorem nhds_of_ne {q : Nearby M} (hq : q ≠ base M) : 𝓝 q = pure q :=
  le_antisymm (le_pure_iff.2 (IsOpen.mem_nhds (isOpen_iff.2 fun h => absurd h.symm hq) rfl))
    (pure_le_nhds q)

/-- The map of the submanifold, extended by the identity. -/
def ext (q : Nearby M) (e : E) : E := by
  classical exact if h : e ∈ M.1 then q.emb ⟨e, h⟩ else e

/-- On `M` the extended map is the map of the submanifold. -/
theorem ext_of_mem (q : Nearby M) (x : M.1) : q.ext x = q.emb x := by
  simp [ext]

/-- The extended map of the inclusion is the identity. -/
@[simp]
theorem ext_base (e : E) : (base M).ext e = e := by
  unfold ext base
  split_ifs <;> rfl

/-- A point of a submanifold near `M` is near the point of `M` that is moved to it. -/
theorem exists_emb_eq {K : Set E} {k : ℕ} {ε : ℝ} {q : Nearby M} (hq : q ∈ basicNhd M K k ε) {e : E}
    (he : e ∈ q.sub.1) (heK : e ∈ K) : ∃ x : M.1, q.emb x = e ∧ dist (x : E) e < ε := by
  obtain ⟨x, rfl⟩ : e ∈ range q.emb := (hq.2.2 ▸ ⟨he, heK⟩ : e ∈ range q.emb ∩ K).1
  obtain ⟨g, -, hgx, hgb⟩ := hq.2.1 x
  have h := hgb 0 k.zero_le
  rw [norm_iteratedFDeriv_zero, hgx.self_of_nhds, ← dist_eq_norm, dist_comm] at h
  exact ⟨x, rfl, h⟩

section Smooth

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
/-- Near each point of a parametrised part of `M`, the moved parametrisation differs from the first
one by a composite with a small smooth map. -/
theorem exists_displacement {K : Set E} {k : ℕ} {ε : ℝ} {q : Nearby M} (hq : q ∈ basicNhd M K k ε)
    {B : Set F} (hB : IsOpen B) {σ : F → E} (hσ : ContinuousOn σ B) (hM : ∀ t ∈ B, σ t ∈ M.1)
    {t : F} (ht : t ∈ B) :
    ∃ g : E → E, ContDiff ℝ ∞ g ∧ (∀ i ≤ k, ‖iteratedFDeriv ℝ i g (σ t)‖ < ε) ∧
      ∀ᶠ t' in 𝓝 t, q.ext (σ t') = σ t' + g (σ t') := by
  obtain ⟨g, hg, hgq, hb⟩ := hq.2.1 ⟨σ t, hM t ht⟩
  refine ⟨g, hg, hb, ?_⟩
  obtain ⟨W, hW, hWg⟩ := mem_nhds_subtype M.1 ⟨σ t, hM t ht⟩ _ |>.1 hgq
  filter_upwards [hB.mem_nhds ht, (hσ.continuousAt (hB.mem_nhds ht)) hW] with t' ht' hW'
  have h : g (σ t') = q.emb ⟨σ t', hM t' ht'⟩ - σ t' := hWg (a := ⟨σ t', hM t' ht'⟩) hW'
  rw [h, add_sub_cancel]
  exact q.ext_of_mem ⟨σ t', hM t' ht'⟩

/-- Finitely many functions continuous at a point have a common bound near it. -/
theorem exists_eventually_norm_le {α : Type*} [TopologicalSpace α] {t : α} {G : ℕ → Type*}
    [∀ j, SeminormedAddCommGroup (G j)] {f : ∀ j, α → G j} (hf : ∀ j, ContinuousAt (f j) t)
    {i : ℕ} : ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ t' in 𝓝 t, ∀ j ≤ i, ‖f j t'‖ ≤ D := by
  refine ⟨1 + ∑ j ∈ Finset.range (i + 1), (‖f j t‖ + 1),
    le_add_of_nonneg_right (by positivity), ?_⟩
  refine (eventually_all_finite (Set.finite_Iic i)).2 fun j hj => ?_
  refine ((hf j).norm.eventually_lt_const ?_).mono fun _ => le_of_lt
  have := Finset.single_le_sum (f := fun j => ‖f j t‖ + 1) (fun j _ => by positivity)
    (Finset.mem_range_succ_iff.2 hj)
  linarith

/-- The moved parametrisations of a part of `M` form a family smooth along fibres. -/
theorem isSmoothAlongFibres_ext {K : Set E} (hK : IsCompact K) {B : Set F} (hB : IsOpen B)
    {σ : F → E} (hσ : ContDiffOn ℝ ∞ σ B) (hM : ∀ t ∈ B, σ t ∈ M.1) :
    Canon.Bordism.IsSmoothAlongFibres (fun z : F × Nearby M => z.2.ext (σ z.1))
      (B ×ˢ basicNhd M K 0 1) := by
  have hs : ∀ z ∈ B ×ˢ basicNhd M K 0 1, ContDiffAt ℝ ∞ (fun t => z.2.ext (σ t)) z.1 := by
    rintro ⟨t, q⟩ ⟨ht, hq⟩
    obtain ⟨g, hg, -, he⟩ := exists_displacement hq hB hσ.continuousOn hM ht
    have hσt : ContDiffAt ℝ ∞ σ t := hσ.contDiffAt (hB.mem_nhds ht)
    exact (hσt.add (hg.contDiffAt.comp t hσt)).congr_of_eventuallyEq he
  refine ⟨hs, fun i => ?_⟩
  rintro ⟨t, q⟩ ⟨ht, hq⟩
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hqb : q = base M
  · subst hqb
    obtain ⟨D, hD1, hD⟩ : ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ t' in 𝓝 t, ∀ j ≤ i, ‖iteratedFDeriv ℝ j σ t'‖ ≤ D :=
      exists_eventually_norm_le fun j =>
        (hσ.contDiffAt (hB.mem_nhds ht)).continuousAt_iteratedFDeriv (mod_cast le_top)
    have hc : Tendsto (fun z : F × Nearby M => iteratedFDeriv ℝ i σ z.1) (𝓝 (t, base M))
        (𝓝 (iteratedFDeriv ℝ i σ t)) :=
      ((hσ.contDiffAt (hB.mem_nhds ht)).continuousAt_iteratedFDeriv (mod_cast le_top)).tendsto.comp
        continuousAt_fst
    rw [ContinuousAt]
    simp only [ext_base]
    refine tendsto_of_tendsto_of_dist hc (Metric.tendsto_nhds.2 fun η hη => ?_)
    obtain ⟨ε, hε, hεη⟩ : ∃ ε : ℝ, 0 < ε ∧ i ! * ε * D ^ i < η := by
      have h0 : Tendsto (fun ε : ℝ => i ! * ε * D ^ i) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun ε : ℝ => i ! * ε * D ^ i := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      obtain ⟨ε, h, h'⟩ := ((h0.eventually_lt_const hη).and self_mem_nhdsWithin).exists
      exact ⟨ε, h', h⟩
    rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod (inter_mem (hB.mem_nhds ht) hD) (basicNhd_mem_nhds hK i hε)]
    rintro ⟨t', q⟩ ⟨⟨ht', hDt'⟩, hq'⟩
    obtain ⟨g, hg, hb, he⟩ := exists_displacement hq' hB hσ.continuousOn hM ht'
    have hσt : ContDiffAt ℝ ∞ σ t' := hσ.contDiffAt (hB.mem_nhds ht')
    have h1 : iteratedFDeriv ℝ i (fun t => q.ext (σ t)) t' =
        iteratedFDeriv ℝ i σ t' + iteratedFDeriv ℝ i (g ∘ σ) t' := by
      rw [(EventuallyEq.iteratedFDeriv ℝ he i).eq_of_nhds]
      exact iteratedFDeriv_add_apply (hσt.of_le (mod_cast le_top))
        ((hg.contDiffAt.comp t' hσt).of_le (mod_cast le_top))
    have h2 : ‖iteratedFDeriv ℝ i (g ∘ σ) t'‖ ≤ i ! * ε * D ^ i := by
      have := norm_iteratedFDerivWithin_comp_le (hg.contDiffOn (s := univ)) hσ (n := i)
        (mod_cast le_top) uniqueDiffOn_univ hB.uniqueDiffOn (mapsTo_univ _ _) ht' (C := ε) (D := D)
        (fun j hj => by rw [iteratedFDerivWithin_univ]; exact (hb j hj).le)
        (fun j hj hji => by
          rw [iteratedFDerivWithin_of_isOpen j hB ht']
          exact (hDt' j hji).trans (le_self_pow₀ hD1 (by omega)))
      rwa [iteratedFDerivWithin_of_isOpen i hB ht'] at this
    simp only [h1, dist_self_add_right, dist_zero_right, norm_norm]
    exact h2.trans_lt hεη
  · rw [ContinuousAt, nhds_prod_eq, nhds_of_ne hqb, prod_pure, tendsto_map'_iff]
    exact (hs (t, q) ⟨ht, hq⟩).continuousAt_iteratedFDeriv (mod_cast le_top)

/-- Where `M` consists of the values of a smooth section, the submanifolds near `M` are the values
of a family of sections smooth along fibres. -/
theorem exists_section [FiniteDimensional ℝ E] {T : Submodule ℝ E} {π : E →L[ℝ] T} {e : E}
    (he : e ∈ M.1) (hg : IsGraphAt π M.1 e) :
    ∃ (O : Set (T × Nearby M)) (σ : T × Nearby M → E), IsOpen O ∧
      Canon.Bordism.IsSmoothAlongFibres σ O ∧ (∀ z ∈ O, σ z ∈ z.2.sub.1 ∧ π (σ z) = z.1) ∧
      ∀ᶠ z : E × Nearby M in 𝓝 (e, base M),
        z.1 ∈ z.2.sub.1 → (π z.1, z.2) ∈ O ∧ σ (π z.1, z.2) = z.1 := by
  obtain ⟨B, σ, hB, hσ, hval, huniq⟩ := hg
  have hK : IsCompact (Metric.closedBall e 1) := isCompact_closedBall e 1
  set U := B ×ˢ basicNhd M (Metric.closedBall e 1) 0 1
  have hU : IsOpen U := hB.prod (isOpen_basicNhd hK 0 one_pos)
  let f : T × Nearby M → E := fun z => z.2.ext (σ z.1)
  have hf : Canon.Bordism.IsSmoothAlongFibres f U :=
    isSmoothAlongFibres_ext hK hB hσ fun t ht => (hval t ht).1
  have hh : Canon.Bordism.IsSmoothAlongFibres (fun z => π (f z)) U := hf.comp_left π
  obtain ⟨heB, hσe⟩ := huniq.self_of_nhds he
  have hqU : (π e, base M) ∈ U := ⟨heB, base_mem_basicNhd _ _ one_pos⟩
  have hd : ((ContinuousLinearEquiv.refl ℝ T : T ≃L[ℝ] T) : T →L[ℝ] T) =
      Canon.Bordism.fibreDeriv (fun z => π (f z)) (π e, base M) := by
    refine ((hasFDerivAt_id (π e)).congr_of_eventuallyEq ?_).fderiv.symm
    filter_upwards [hB.mem_nhds heB] with t ht
    simp [f, (hval t ht).2]
  obtain ⟨G, hqG, hGU, hG, hGs⟩ := hh.exists_openPartialHomeomorph hU hqU _ hd
  have hG2 : ∀ y ∈ G.target, (G.symm y).2 = y.2 ∧ π (f (G.symm y)) = y.1 := fun y hy => by
    have := G.right_inv hy
    rw [hG _ (G.map_target hy)] at this
    exact Prod.ext_iff.1 this |>.symm
  have hmk : ∀ y ∈ G.target, ((G.symm y).1, y.2) = G.symm y := fun y hy =>
    Prod.ext rfl (hG2 y hy).1.symm
  have hs : Canon.Bordism.IsSmoothAlongFibres (fun y => f ((G.symm y).1, y.2)) G.target :=
    hf.comp hGs G.open_target hU fun y hy => by
      simpa only [hmk y hy] using hGU (G.map_target hy)
  refine ⟨G.target ∩ (fun y => f ((G.symm y).1, y.2)) ⁻¹' Metric.ball e 1,
    fun y => f ((G.symm y).1, y.2), hs.continuousOn.isOpen_inter_preimage G.open_target
      Metric.isOpen_ball, hs.mono inter_subset_left, ?_, ?_⟩
  · rintro y ⟨hy, hye⟩
    obtain ⟨hB', hc⟩ := hGU (G.map_target hy)
    simp only [mem_preimage, hmk y hy] at hye ⊢
    refine ⟨?_, (hG2 y hy).2⟩
    have : f (G.symm y) ∈ range (G.symm y).2.emb ∩ Metric.closedBall e 1 :=
      ⟨⟨⟨_, (hval _ hB').1⟩, ((G.symm y).2.ext_of_mem ⟨_, (hval _ hB').1⟩).symm⟩,
        Metric.ball_subset_closedBall hye⟩
    rw [← hc.2.2, (hG2 y hy).1] at this
    exact this.1
  · have hev : ∀ᶠ x : E × Nearby M in 𝓝 e ×ˢ 𝓝 (base M),
        (x.1 ∈ M.1 → π x.1 ∈ B ∧ σ (π x.1) = x.1) ∧ (π x.1, x.2) ∈ G.source := by
      rw [← nhds_prod_eq]
      have h1 : Tendsto Prod.fst (𝓝 (e, base M)) (𝓝 e) := continuousAt_fst
      have h2 : ContinuousAt (fun x : E × Nearby M => (π x.1, x.2)) (e, base M) := by fun_prop
      exact (h1.eventually huniq).and (h2.eventually (G.open_source.mem_nhds hqG))
    obtain ⟨p, hp, p', hp', hpp⟩ := eventually_prod_iff.1 hev
    obtain ⟨r, hr, hrp⟩ := Metric.mem_nhds_iff.1 hp
    have hr' : 0 < min (r / 2) 1 := by positivity
    rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod (Metric.ball_mem_nhds e hr')
      (inter_mem hp' (basicNhd_mem_nhds hK 0 hr'))]
    rintro ⟨e', q⟩ ⟨he', hq', hqc⟩ hmem
    have he1 : e' ∈ Metric.ball e 1 := Metric.ball_subset_ball (min_le_right _ _) he'
    obtain ⟨x, hxe : q.emb x = e', hx⟩ :=
      exists_emb_eq hqc hmem (Metric.ball_subset_closedBall he1)
    subst hxe
    replace hx : (x : E) ∈ Metric.ball e r := by
      have h1 := dist_triangle (x : E) (q.emb x) e
      have h2 : dist (q.emb x) e < min (r / 2) 1 := he'
      have h3 := min_le_left (r / 2) 1
      exact Metric.mem_ball.2 (by linarith)
    obtain ⟨hxu, hxs⟩ := hpp (hrp hx) hq'
    obtain ⟨hxB, hσx⟩ := hxu x.2
    have hfx : f (π x, q) = q.emb x := by
      show q.ext (σ (π x)) = _
      rw [hσx, q.ext_of_mem]
    have hGx : G (π x, q) = (π (q.emb x), q) := by rw [hG _ hxs, hfx]
    have hsymm : G.symm (π (q.emb x), q) = (π x, q) := by rw [← hGx, G.left_inv hxs]
    refine ⟨⟨hGx ▸ G.map_source hxs, ?_⟩, ?_⟩
    · simpa only [mem_preimage, hsymm, hfx] using he1
    · simpa only [hsymm] using hfx

end Smooth

end Nearby

end Links5.SubmanifoldSpace
