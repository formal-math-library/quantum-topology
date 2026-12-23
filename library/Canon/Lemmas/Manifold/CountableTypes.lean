/-
Compact manifolds of one dimension have countably many smooth types.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Manifold.ModelChange
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Smooth types of compact manifolds

An embedded compact manifold of a Euclidean space is a smooth retract of an open set.  If another
compact manifold of the same dimension is embedded with points and chords near those of the first,
the retraction is a diffeomorphism between them.  The points and chords form a compact set of a
space with a countable basis, so that there are countably many smooth types.

## Main results

* `Manifold.exists_nat_forall_diffeomorph`: the smooth types are countable.
* `Manifold.exists_nat_forall_preserves`: so are those of oriented manifolds.
-/

open Filter Function Metric Module Set TopologicalSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace Manifold

/-- Compact sets in given open sets fall into countably many classes, each of which lies in the open
sets of all its members. -/
theorem exists_nat_forall_subset {X Z : Type*} [TopologicalSpace Z] [SecondCountableTopology Z]
    {K W : X → Set Z} (hK : ∀ x, IsCompact (K x)) (hW : ∀ x, IsOpen (W x)) (h : ∀ x, K x ⊆ W x) :
    ∃ c : X → ℕ, ∀ x x', c x = c x' → K x ⊆ W x' := by
  have hT (x) : ∃ T : {T : Set (Set Z) | T.Finite ∧ T ⊆ countableBasis Z},
      K x ⊆ ⋃₀ T.1 ∧ ⋃₀ T.1 ⊆ W x := by
    obtain ⟨T, hT, hTf, hTK⟩ := (hK x).elim_finite_subcover_image
      (b := {B ∈ countableBasis Z | B ⊆ W x}) (c := id)
      (fun B hB => isOpen_of_mem_countableBasis hB.1) fun z hz => by
        obtain ⟨B, hB, hzB, hBW⟩ := (isBasis_countableBasis Z).exists_subset_of_mem_open (h x hz)
          (hW x)
        exact mem_biUnion (x := B) ⟨hB, hBW⟩ hzB
    exact ⟨⟨T, hTf, fun B hB => (hT hB).1⟩, by rwa [sUnion_eq_biUnion],
      sUnion_subset fun B hB => (hT hB).2⟩
  choose T hKT hTW using hT
  have := (countable_ofPred_finite_subset (countable_countableBasis Z)).to_subtype
  obtain ⟨e, he⟩ := exists_injective_nat {T : Set (Set Z) | T.Finite ∧ T ⊆ countableBasis Z}
  exact ⟨fun x => e (T x), fun x x' hx => (hKT x).trans (he hx ▸ hTW x')⟩

/-- Classes of the members of countably many subsets give classes of all members. -/
theorem exists_nat_forall_of_countable {X : Type*} {R : X → X → Prop} {P : ℕ → X → Prop}
    (hP : ∀ x, ∃ k, P k x)
    (h : ∀ k, ∃ c : {x // P k x} → ℕ, ∀ x x', c x = c x' → R x.1 x'.1) :
    ∃ c : X → ℕ, ∀ x x', c x = c x' → R x x' := by
  choose k hk using hP
  choose c hc using h
  refine ⟨fun x => Nat.pair (k x) (c (k x) ⟨x, hk x⟩), fun x x' h => ?_⟩
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 h
  have h3 (l) (hl : k x' = l) : c (k x') ⟨x', hk x'⟩ = c l ⟨x', hl ▸ hk x'⟩ := by
    subst hl
    rfl
  exact hc (k x) _ _ (h2.trans (h3 _ h1.symm))

section Chords

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The pairs of points of a set with the directions of the lines through them, and the limits of
these. -/
def chords (A : Set V) : Set (V × V × V) :=
  closure ((fun p : V × V => (p.1, p.2, ‖p.1 - p.2‖⁻¹ • (p.1 - p.2))) '' A ×ˢ A)

/-- The chords of a compact set form a compact set. -/
theorem isCompact_chords [FiniteDimensional ℝ V] {A : Set V} (hA : IsCompact A) :
    IsCompact (chords A) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  refine (hA.prod (hA.prod (isCompact_closedBall (0 : V) 1))).closure_of_subset ?_
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨hp.1, hp.2, mem_closedBall_zero_iff.2 ?_⟩
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one

/-- The triples near which `R` is defined on `U` and nearly preserves differences of points. -/
def steady (U : Set V) (R : V → V) : Set (V × V × V) :=
  interior {p | p.1 ∈ U ∧ p.2.1 ∈ U ∧ (‖p.1 - p.2.1‖ • p.2.2 = p.1 - p.2.1 →
    2 * ‖R p.1 - R p.2.1 - (p.1 - p.2.1)‖ ≤ ‖p.1 - p.2.1‖)}

/-- A map that is the identity on a closed set nearly preserves the differences of points whose
chords are near those of the set. -/
theorem chords_subset_steady {A U : Set V} (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U)
    {R : V → V} (hR : ContDiffOn ℝ 1 R U) (hRA : ∀ a ∈ A, R a = a) : chords A ⊆ steady U R := by
  intro q hq
  obtain ⟨h1, h2⟩ : q.1 ∈ A ∧ q.2.1 ∈ A := by
    refine closure_minimal (t := {q : V × V × V | q.1 ∈ A ∧ q.2.1 ∈ A}) ?_
      ((hA.preimage continuous_fst).inter
        (hA.preimage (continuous_fst.comp continuous_snd))) hq
    rintro _ ⟨p, hp, rfl⟩
    exact hp
  have hc1 : Tendsto (fun p : V × V × V => p.1) (𝓝 q) (𝓝 q.1) := continuous_fst.tendsto q
  have hc2 : Tendsto (fun p : V × V × V => p.2.1) (𝓝 q) (𝓝 q.2.1) :=
    (continuous_fst.comp continuous_snd).tendsto q
  refine mem_interior_iff_mem_nhds.2 ((hc1.eventually_mem (hU.mem_nhds (hAU h1))).and
    ((hc2.eventually_mem (hU.mem_nhds (hAU h2))).and ?_))
  by_cases h : q.1 = q.2.1
  · have hs := ((hR.contDiffAt (hU.mem_nhds (hAU h1))).hasStrictFDerivAt one_ne_zero).isLittleO
    set D := fderiv ℝ R q.1
    have hn (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p : V × V × V in 𝓝 q,
        ‖R p.1 - R p.2.1 - D (p.1 - p.2.1)‖ ≤ ε * ‖p.1 - p.2.1‖ := by
      have h3 := hc1.prodMk_nhds hc2
      rw [← h] at h3
      exact h3.eventually (hs.def hε)
    have hD : D q.2.2 = q.2.2 := by
      rw [← sub_eq_zero, ← norm_le_zero_iff]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      refine (isClosed_le (f := fun p : V × V × V => ‖D p.2.2 - p.2.2‖) (by fun_prop)
        (continuous_const (y := ε))).mem_of_frequently_of_tendsto
        (((mem_closure_iff_frequently.1 hq).and_eventually (hn ε hε)).mono ?_) tendsto_id
      rintro _ ⟨⟨p, hp, rfl⟩, h3⟩
      simp only [hRA _ hp.1, hRA _ hp.2] at h3
      simp only [id, mem_ofPred_eq, map_smul, ← smul_sub, norm_smul, norm_inv, norm_norm]
      rw [norm_sub_rev] at h3
      rcases (norm_nonneg (p.1 - p.2)).eq_or_lt with h4 | h4
      · rw [← h4, inv_zero, zero_mul]
        exact hε.le
      · rwa [inv_mul_le_iff₀ h4, mul_comm]
    have hD' : ∀ᶠ p : V × V × V in 𝓝 q, ‖D p.2.2 - p.2.2‖ < 1 / 4 := by
      have h3 : Tendsto (fun p : V × V × V => ‖D p.2.2 - p.2.2‖) (𝓝 q) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) _ _ (by rw [hD, sub_self, norm_zero])
      exact h3.eventually_lt_const (by norm_num)
    filter_upwards [hn (1 / 4) (by norm_num), hD'] with p h3 h4 h5
    have h6 : ‖D (p.1 - p.2.1) - (p.1 - p.2.1)‖ ≤ 1 / 4 * ‖p.1 - p.2.1‖ := by
      rw [← h5, map_smul, ← smul_sub, norm_smul, norm_norm, h5, mul_comm]
      exact mul_le_mul_of_nonneg_right h4.le (norm_nonneg _)
    have h7 := norm_sub_le_norm_sub_add_norm_sub (R p.1 - R p.2.1) (D (p.1 - p.2.1)) (p.1 - p.2.1)
    linarith
  · have hR' {a : V} (ha : a ∈ A) : ContinuousAt R a :=
      (hR.contDiffAt (hU.mem_nhds (hAU ha))).continuousAt
    have h3 : Tendsto (fun p : V × V × V => ‖p.1 - p.2.1‖ -
        2 * ‖R p.1 - R p.2.1 - (p.1 - p.2.1)‖) (𝓝 q) (𝓝 ‖q.1 - q.2.1‖) := by
      have h4 := (hc1.sub hc2).norm.sub (((((hR' h1).tendsto.comp hc1).sub
        ((hR' h2).tendsto.comp hc2)).sub (hc1.sub hc2)).norm.const_mul 2)
      rwa [hRA _ h1, hRA _ h2, sub_self, norm_zero, mul_zero, sub_zero] at h4
    filter_upwards [h3.eventually_const_lt (norm_pos_iff.2 (sub_ne_zero.2 h))] with p h4 _
    exact sub_nonneg.1 h4.le

/-- The derivatives of maps are comparable when their differences are. -/
theorem norm_apply_le_of_norm_sub_le {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F : E → V} {F' : E →L[ℝ] V} {G : E → W}
    {G' : E →L[ℝ] W} {x : E} (hF : HasFDerivAt F F' x) (hG : HasFDerivAt G G' x) {C : ℝ}
    (h : ∀ᶠ y in 𝓝 x, ‖F y - F x‖ ≤ C * ‖G y - G x‖) (v : E) : ‖F' v‖ ≤ C * ‖G' v‖ := by
  have hc : Tendsto (fun t : ℝ => ‖t‖) atTop atTop := tendsto_norm_atTop_atTop
  refine le_of_tendsto_of_tendsto (hF.lim v hc).norm ((hG.lim v hc).norm.const_mul C) ?_
  have h1 : Tendsto (fun t : ℝ => x + t⁻¹ • v) atTop (𝓝 x) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const v).const_add x
  filter_upwards [h1.eventually h] with t ht
  rw [norm_smul, norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg t)

end Chords

section Nearby

variable {n N : ℕ} {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [ConnectedSpace M] [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M'] [IsManifold (𝓡 n) ∞ M'] [CompactSpace M']
  [Nonempty M']

/-- **Nearby embedded manifolds are diffeomorphic.** -/
theorem exists_diffeomorph_of_chords_subset {ι : M → EuclideanSpace ℝ (Fin N)}
    (hι : ContMDiff (𝓡 n) (𝓡 N) ∞ ι) {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {r : EuclideanSpace ℝ (Fin N) → M} (hr : ContMDiffOn (𝓡 N) (𝓡 n) ∞ r U)
    {ι' : M' → EuclideanSpace ℝ (Fin N)} (hι' : ContMDiff (𝓡 n) (𝓡 N) ∞ ι') (hi : Injective ι')
    (hd : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 N) ι' x)) (h : chords (range ι') ⊆ steady U (ι ∘ r)) :
    Nonempty (M' ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M) := by
  have h1 (x y) : ι' x ∈ U ∧ 2 * ‖ι (r (ι' x)) - ι (r (ι' y)) - (ι' x - ι' y)‖ ≤
      ‖ι' x - ι' y‖ := by
    obtain ⟨h2, -, h3⟩ := interior_subset (h (subset_closure (mem_image_of_mem _
      (mk_mem_prod (mem_range_self x) (mem_range_self y)))))
    refine ⟨h2, h3 ?_⟩
    rcases eq_or_ne (ι' x - ι' y) 0 with h4 | h4
    · simp [h4]
    · exact smul_inv_smul₀ (norm_ne_zero_iff.2 h4) _
  have hf : ContMDiff (𝓡 n) (𝓡 n) ∞ (r ∘ ι') := fun x =>
    (hr.contMDiffAt (hU.mem_nhds (h1 x x).1)).comp x (hι' x)
  have hfi : Injective (r ∘ ι') := fun x y hxy => hi (by
    have h2 := (h1 x y).2
    rw [show r (ι' x) = r (ι' y) from hxy, sub_self, zero_sub, norm_neg] at h2
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith)))
  have hfd (x) : Bijective (mfderiv (𝓡 n) (𝓡 n) (r ∘ ι') x) := by
    let D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderiv (𝓡 n) (𝓡 n) (r ∘ ι') x
    let B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N) := mfderiv (𝓡 n) (𝓡 N) ι' x
    let B' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      mfderiv (𝓡 n) (𝓡 N) ι (r (ι' x))
    have hc {g : M' → EuclideanSpace ℝ (Fin N)} {g'} (hg : HasMFDerivAt (𝓡 n) (𝓡 N) g x g') :
        HasFDerivAt (g ∘ (extChartAt (𝓡 n) x).symm) g' (extChartAt (𝓡 n) x x) := by
      refine HasFDerivWithinAt.hasFDerivAt (s := univ) ?_ univ_mem
      simpa [writtenInExtChartAt, chartAt_self_eq] using hg.2
    have h2 := hc (hι'.mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := hc ((hι.mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      (hf.mdifferentiableAt (by simp)).hasMFDerivAt)
    have hD : Injective D := by
      refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
      have h4 := norm_apply_le_of_norm_sub_le (h3.sub h2) h2 (C := 1 / 2) (.of_forall fun y => by
        have h5 := (h1 ((extChartAt (𝓡 n) x).symm y)
          ((extChartAt (𝓡 n) x).symm (extChartAt (𝓡 n) x x))).2
        rw [← sub_sub_sub_comm] at h5
        simp only [Pi.sub_apply, comp_apply] at h5 ⊢
        linarith) v
      change ‖B' (D v) - B v‖ ≤ 1 / 2 * ‖B v‖ at h4
      rw [hv, map_zero, zero_sub, norm_neg] at h4
      exact hd x ((norm_le_zero_iff.1 (by linarith) : B v = 0).trans (map_zero B).symm)
    exact ⟨hD, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hD⟩
  have hl : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (r ∘ ι') := fun x =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) (BoundarylessManifold.isInteriorPoint' x)
      (.of_forall hf) (hfd x)
  refine ⟨hl.diffeomorphOfBijective ⟨hfi, range_eq_univ.1 (IsClopen.eq_univ
    ⟨(isCompact_range hf.continuous).isClosed, hl.isOpen_range⟩ (range_nonempty _))⟩⟩

end Nearby

/-- The smooth types of compact connected manifolds with charts in a Euclidean space. -/
theorem exists_nat_forall_diffeomorph_euclidean {X : Type*} {n : ℕ} (M : X → Type*)
    [∀ x, TopologicalSpace (M x)] [∀ x, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M x)]
    [∀ x, IsManifold (𝓡 n) ∞ (M x)] [∀ x, CompactSpace (M x)] [∀ x, T2Space (M x)]
    [∀ x, ConnectedSpace (M x)] :
    ∃ c : X → ℕ, ∀ x x', c x = c x' → Nonempty (M x ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M x') := by
  refine exists_nat_forall_of_countable
    (fun x => exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M x)) fun N => ?_
  choose ι hι hemb hd using fun x : {x // ∃ ι : M x → EuclideanSpace ℝ (Fin N),
    ContMDiff (𝓡 n) (𝓡 N) ∞ ι ∧ IsClosedEmbedding ι ∧
      ∀ y, Injective (mfderiv (𝓡 n) (𝓡 N) ι y)} => x.2
  choose U r hU hr hιU hrι using fun x =>
    exists_smooth_retraction_of_embedding (hι x) (hemb x).injective (hd x)
  obtain ⟨c, hc⟩ := exists_nat_forall_subset (K := fun x => chords (range (ι x)))
    (W := fun x => steady (U x) (ι x ∘ r x))
    (fun x => isCompact_chords (isCompact_range (hι x).continuous)) (fun x => isOpen_interior)
    fun x => chords_subset_steady (hemb x).isClosed_range (hU x) (range_subset_iff.2 (hιU x))
      ((contMDiffOn_iff_contDiffOn.1 ((hι x).comp_contMDiffOn (hr x))).of_le (by simp)) (by
        rintro _ ⟨y, rfl⟩
        exact congrArg (ι x) (hrι x y))
  exact ⟨c, fun x x' h => exists_diffeomorph_of_chords_subset (hι x') (hU x') (hr x') (hι x)
    (hemb x).injective (hd x) (hc x x' h)⟩

section Types

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : X → Type*) [∀ x, TopologicalSpace (M x)] [∀ x, ChartedSpace E (M x)]
  [∀ x, IsManifold 𝓘(ℝ, E) ∞ (M x)] [∀ x, CompactSpace (M x)] [∀ x, T2Space (M x)]
  [∀ x, ConnectedSpace (M x)]

/-- **Compact connected manifolds have countably many smooth types.** -/
theorem exists_nat_forall_diffeomorph :
    ∃ c : X → ℕ, ∀ x x', c x = c x' → Nonempty (M x ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M x') := by
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := toEuclidean
  let ψ := L.toHomeomorph.toOpenPartialHomeomorph
  have h1 : ContMDiffOn 𝓘(ℝ, E) (𝓡 (finrank ℝ E)) ∞ ψ ψ.source :=
    L.contDiff.contMDiff.contMDiffOn
  have h2 : ContMDiffOn (𝓡 (finrank ℝ E)) 𝓘(ℝ, E) ∞ ψ.symm ψ.target :=
    L.symm.contDiff.contMDiff.contMDiffOn
  have h3 (x) (y : M x) : chartAt E y y ∈ ψ.source := mem_univ _
  have := fun x => ModelChange.isManifold 𝓘(ℝ, E) (𝓡 (finrank ℝ E)) h1 h2 (M x) (h3 x)
  obtain ⟨c, hc⟩ := exists_nat_forall_diffeomorph_euclidean (n := finrank ℝ E)
    fun x => ModelChange ψ (M x) (h3 x)
  let Φ (x) := ModelChange.diffeomorph 𝓘(ℝ, E) (𝓡 (finrank ℝ E)) h1 h2 (M x) (h3 x)
  exact ⟨c, fun x x' h => (hc x x' h).map fun φ => ((Φ x).trans φ).trans (Φ x').symm⟩

variable {M}

/-- **Compact connected oriented manifolds have countably many smooth types.** -/
theorem exists_nat_forall_preserves (o : ∀ x, Orientation 𝓘(ℝ, E) (M x)) :
    ∃ c : X → ℕ, ∀ x x', c x = c x' →
      ∃ φ : M x ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M x', (o x).Preserves (o x') φ := by
  classical
  obtain ⟨c, hc⟩ := exists_nat_forall_diffeomorph (E := E) M
  refine exists_nat_forall_of_countable (P := fun k x => c x = k) (fun x => ⟨c x, rfl⟩) fun k => ?_
  rcases isEmpty_or_nonempty {x // c x = k} with h | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ => 0, fun x => h.elim x⟩
  have ho (x : {x // c x = k}) : ∃ φ : M x₀ ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M x,
      (o x₀).Preserves (o x) φ ∨ (o x₀).Preserves (-o x) φ := by
    obtain ⟨φ⟩ := hc x₀ x (x₀.2.trans x.2.symm)
    obtain ⟨y⟩ : Nonempty (M x₀) := inferInstance
    have h1 (o' : Orientation 𝓘(ℝ, E) (M x)) (h : (o x₀).PreservesAt o' φ y) :
        (o x₀).Preserves o' φ := fun z =>
      h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
        (fun z _ => φ.isLocalDiffeomorph z) (mem_univ y) (mem_univ z)
    exact ⟨φ, (Orientation.preservesAt_or_neg (o x₀) (o x)
      (φ.mfderivToContinuousLinearEquiv (by simp) y).bijective).imp (h1 _) (h1 _)⟩
  choose φ hφ using ho
  refine ⟨fun x => if (o x₀).Preserves (o x) (φ x) then 1 else 0, fun x x' h =>
    ⟨(φ x).symm.trans (φ x'), ?_⟩⟩
  by_cases h1 : (o x₀).Preserves (o x) (φ x) <;> by_cases h2 : (o x₀).Preserves (o x') (φ x') <;>
    simp only [h1, h2, if_true, if_false, one_ne_zero, zero_ne_one] at h
  · exact h1.diffeomorph_symm.diffeomorph_trans h2
  · exact Orientation.preserves_neg_neg_iff.1 (((hφ x).resolve_left
      h1).diffeomorph_symm.diffeomorph_trans ((hφ x').resolve_left h2))

end Types

end Manifold

end
