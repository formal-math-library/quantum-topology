import Canon.Lemmas.Topology.BranchedCover.BranchingCylinder
import Canon.Lemmas.Topology.BranchedCover.PowerMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Branching indices: shrinking charts, and uniqueness

* `HasBranchingIndex.of_charts`: any two charts in which a map is `(z, t) ↦ (z ^ m, t)` and the
  branch set is the axis give the branching index at the points on the axis.
* `HasBranchingIndex.image_source`: the neighbourhood of `p x` is the image of that of `x`.
* `Supplements.eq_of_hasIndexOfBranching`, `HasBranchingIndex.unique`: the index at a point is
  determined by the map, as the number of preimages near the point of a nearby point off the branch
  set.
* `HasSmoothBranchingIndex.hasBranchingIndex`: forgetting smoothness.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace HasBranchingIndex

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {B : Set X} {x : M}
  {m n : ℕ}

/-- **The local form**: a map that is `(z, t) ↦ (z ^ m, t)` in charts in which `B` is the axis is a
branched covering near the point. -/
theorem iff_charts : HasBranchingIndex F p B x m ↔ 0 < m ∧
    ∃ (e : OpenPartialHomeomorph M (ℂ × F)) (e' : OpenPartialHomeomorph X (ℂ × F)),
      x ∈ e.source ∧ e.target = branchingCylinder ∧ e'.target = branchingCylinder ∧
        MapsTo p e.source e'.source ∧ e x = (0, 0) ∧
        (∀ y ∈ e.source, e' (p y) = ((e y).1 ^ m, (e y).2)) ∧
        ∀ y ∈ e'.source, y ∈ B ↔ (e' y).1 = 0 := by
  refine ⟨fun ⟨hm, e, e', h, _, hx, h1, h2, h3⟩ => ⟨hm, e, e', hx, h1, h2, h, h3⟩,
    fun ⟨hm, e, e', hx, h1, h2, h, h0, hf, hB⟩ => ⟨hm, e, e', h, ?_, hx, h1, h2, h0, hf, hB⟩⟩
  have h3 : e.target = (fun q : ℂ × F => (q.1 ^ m, q.2)) ⁻¹' branchingCylinder := by
    ext q
    simp [h1, mem_branchingCylinder_iff, pow_lt_one_iff_of_nonneg, hm.ne']
  exact (isBranchedCovering_restrictPreimage_pow hm isOpen_branchingCylinder).of_homeomorph
    (e.toHomeomorphSourceTarget.trans (Homeomorph.setCongr h3))
    (e'.toHomeomorphSourceTarget.trans (Homeomorph.setCongr h2)) (fun y => Subtype.ext (hf y y.2))
    fun y => hB y y.2

/-- Charts in which `p` is `(z, t) ↦ (z ^ m, t)`, and `B` is the axis, give the branching index `m`
at each point on the axis. -/
theorem of_charts (hm : 0 < m) {e : OpenPartialHomeomorph M (ℂ × F)}
    {e' : OpenPartialHomeomorph X (ℂ × F)} (hx : x ∈ e.source) (hx0 : (e x).1 = 0)
    (hmaps : MapsTo p e.source e'.source)
    (hf : ∀ y ∈ e.source, e' (p y) = ((e y).1 ^ m, (e y).2))
    (hB : ∀ y ∈ e'.source, y ∈ B ↔ (e' y).1 = 0) : HasBranchingIndex F p B x m := by
  set t₀ := (e x).2 with ht₀
  have hex : e x = (0, t₀) := Prod.ext hx0 rfl
  have h1 : (0, t₀) ∈ e.target := hex ▸ e.map_source hx
  have h2 : (0, t₀) ∈ e'.target := by
    have h := e'.map_source (hmaps hx)
    rwa [hf x hx, hx0, zero_pow hm.ne'] at h
  obtain ⟨r, hr, hrC, hA1, hA1'⟩ := exists_axisScale_mem hm (e.open_target.mem_nhds h1)
    (e'.open_target.mem_nhds h2)
  set A := axisScale (r : ℂ) hrC r hr.ne' t₀ with hA
  set A' := axisScale ((r : ℂ) ^ m) (pow_ne_zero _ hrC) r hr.ne' t₀ with hA'
  set C := (branchingCylinder : Set (ℂ × F))
  let E := ((A.toOpenPartialHomeomorph.restrOpen C isOpen_branchingCylinder).trans e.symm).symm
  let E' := ((A'.toOpenPartialHomeomorph.restrOpen C isOpen_branchingCylinder).trans e'.symm).symm
  have hET : E.target = C := by
    ext q
    simp only [E, OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.restrOpen_source, Homeomorph.toOpenPartialHomeomorph_source,
      univ_inter, mem_inter_iff, mem_preimage]
    exact ⟨fun h => h.1, fun h => ⟨h, hA1 q h⟩⟩
  have hET' : E'.target = C := by
    ext q
    simp only [E', OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.restrOpen_source, Homeomorph.toOpenPartialHomeomorph_source,
      univ_inter, mem_inter_iff, mem_preimage]
    exact ⟨fun h => h.1, fun h => ⟨h, hA1' q h⟩⟩
  have hES : ∀ y, y ∈ E.source ↔ y ∈ e.source ∧ A.symm (e y) ∈ C := by
    intro y
    simp [E]
  have hES' : ∀ y, y ∈ E'.source ↔ y ∈ e'.source ∧ A'.symm (e' y) ∈ C := by
    intro y
    simp [E']
  have hEv : ∀ y, E y = A.symm (e y) := fun y => rfl
  have hEv' : ∀ y, E' y = A'.symm (e' y) := fun y => rfl
  have key : ∀ q : ℂ × F, A'.symm ((A q).1 ^ m, (A q).2) = (q.1 ^ m, q.2) := by
    intro q
    rw [A'.symm_apply_eq]
    simp [hA, hA', axisScale_apply, mul_pow]
  have hstep : ∀ y ∈ e.source, E' (p y) = ((E y).1 ^ m, (E y).2) := by
    intro y hy
    rw [hEv', hEv, hf y hy, ← key (A.symm (e y)), A.apply_symm_apply]
  have hEx : E x = (0, 0) := by
    rw [hEv, A.symm_apply_eq, hex]
    simp [hA, axisScale_apply]
  refine iff_charts.2 ⟨hm, E, E', (hES x).2 ⟨hx, ?_⟩, hET, hET', fun y hy => ?_, hEx,
    fun y hy => hstep y ((hES y).1 hy).1, fun y hy => ?_⟩
  · rw [← hEv, hEx]
    exact zero_mem_branchingCylinder
  · obtain ⟨hy1, hy2⟩ := (hES y).1 hy
    refine (hES' _).2 ⟨hmaps hy1, ?_⟩
    rw [← hEv', hstep y hy1]
    rw [← hEv] at hy2
    obtain ⟨h1, h2⟩ := mem_branchingCylinder_iff.1 hy2
    exact mem_branchingCylinder_iff.2
      ⟨by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h1 hm.ne', h2⟩
  · rw [hB y ((hES' y).1 hy).1, hEv']
    have h : ∀ q : ℂ × F, (A' q).1 = 0 ↔ q.1 = 0 := fun q => by
      simp [hA', axisScale_apply, hr.ne']
    rw [← h (A'.symm (e' y)), A'.apply_symm_apply]

/-- The branching index is positive. -/
protected theorem pos (h : HasBranchingIndex F p B x m) : 0 < m :=
  h.1

/-- A point with a branching index lies over the branch set. -/
theorem mem (h : HasBranchingIndex F p B x m) : p x ∈ B := by
  obtain ⟨hm, e, e', hx, -, -, hmaps, hex, hf, hB⟩ := iff_charts.1 h
  rw [hB _ (hmaps hx), hf x hx, hex]
  simp [hm.ne']

/-- The neighbourhood of `p x` is the image of the neighbourhood of `x`. -/
theorem image_source (h : HasBranchingIndex F p B x m) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ p x ∈ V ∧ p '' U = V := by
  obtain ⟨hm, e, e', hx, het, het', hmaps, -, hf, -⟩ := iff_charts.1 h
  refine ⟨e.source, e'.source, e.open_source, e'.open_source, hx, hmaps hx,
    Subset.antisymm hmaps.image_subset fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := mem_branchingCylinder_iff.1 (het' ▸ e'.map_source hv)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (e' v).1 hm
  have hzt : (z, (e' v).2) ∈ e.target := by
    rw [het]
    refine mem_branchingCylinder_iff.2 ⟨?_, h2⟩
    have h3 : ‖z‖ ^ m < 1 := by rw [← norm_pow, hz]; exact h1
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg z) hm.ne').1 h3
  refine ⟨e.symm (z, (e' v).2), e.map_target hzt, e'.injOn (hmaps (e.map_target hzt)) hv ?_⟩
  rw [hf _ (e.map_target hzt), e.right_inv hzt]
  exact Prod.ext hz rfl

/-- The branching index is the number of sheets near the point: there are a neighbourhood of `x` and
one of `p x` such that every point of the second outside `B` has exactly `m` preimages in the
first. -/
theorem exists_ncard_preimage (h : HasBranchingIndex F p B x m) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ p x ∈ V ∧ MapsTo p U V ∧
      ∀ v ∈ V, v ∉ B → (U ∩ p ⁻¹' {v}).ncard = m := by
  classical
  obtain ⟨hm, e, e', hx, het, het', hmaps, -, hf, hB⟩ := iff_charts.1 h
  refine ⟨e.source, e'.source, e.open_source, e'.open_source, hx, hmaps hx, hmaps,
    fun v hv hvB => ?_⟩
  set w := (e' v).1 with hw
  have hw0 : w ≠ 0 := fun h0 => hvB ((hB v hv).2 h0)
  obtain ⟨h1, h2⟩ := mem_branchingCylinder_iff.1 (het' ▸ e'.map_source hv)
  have hmem : ∀ z : ℂ, z ^ m = w → (z, (e' v).2) ∈ e.target := fun z hz => by
    rw [het]
    refine mem_branchingCylinder_iff.2 ⟨?_, h2⟩
    have h3 : ‖z‖ ^ m < 1 := by rw [← norm_pow, hz]; exact h1
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg z) hm.ne').1 h3
  have heq : e.source ∩ p ⁻¹' {v} =
      (fun z => e.symm (z, (e' v).2)) '' ((Polynomial.nthRoots m w).toFinset : Set ℂ) := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_image, Finset.mem_coe,
      Multiset.mem_toFinset, Polynomial.mem_nthRoots hm]
    constructor
    · rintro ⟨hy, rfl⟩
      refine ⟨(e y).1, (congrArg Prod.fst (hf y hy)).symm, ?_⟩
      rw [show (e' (p y)).2 = (e y).2 by rw [hf y hy], Prod.mk.eta, e.left_inv hy]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨e.map_target (hmem z hz), e'.injOn (hmaps (e.map_target (hmem z hz))) hv ?_⟩
      rw [hf _ (e.map_target (hmem z hz)), e.right_inv (hmem z hz), hz]
  have hinj : InjOn (fun z => e.symm (z, (e' v).2))
      ((Polynomial.nthRoots m w).toFinset : Set ℂ) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hm] at ha hb
    exact congrArg Prod.fst (e.symm.injOn (hmem a ha) (hmem b hb) hab)
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [heq, hinj.ncard_image, ncard_coe_finset,
    Multiset.toFinset_card_of_nodup (hζ.nthRoots_nodup hw0), hζ.card_nthRoots,
    if_pos (IsAlgClosed.exists_pow_nat_eq w hm)]

/-- Near a point with the branching index `m` a point off the branch set has at least `m` preimages,
and near a point with the branching index `n` at most `n`. -/
theorem le (h : HasBranchingIndex F p B x m) (h' : HasBranchingIndex F p B x n) : m ≤ n := by
  obtain ⟨hm, e, e', hx, het, -, hmaps, hex, hf, hB⟩ := iff_charts.1 h
  obtain ⟨hn, f, f', hxf, -, -, hmapsf, -, hff, hBf⟩ := iff_charts.1 h'
  have hc : ContinuousAt e.symm (0, 0) := by
    have := e.continuousAt_symm (hex ▸ e.map_source hx)
    exact this
  have hnhds : e.symm ⁻¹' (e.source ∩ f.source) ∩ e.target ∈ nhds ((0 : ℂ), (0 : F)) := by
    refine Filter.inter_mem (hc.preimage_mem_nhds ?_) (e.open_target.mem_nhds ?_)
    · rw [← hex, e.left_inv hx]
      exact (e.open_source.inter f.open_source).mem_nhds ⟨hx, hxf⟩
    · rw [het]
      exact zero_mem_branchingCylinder
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  set ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  set c : ℂ := ((ε / 2 : ℝ) : ℂ)
  have hc0 : c ≠ 0 := by simp [c, hε.ne']
  set g : Fin m → M := fun i => e.symm (c * ζ ^ (i : ℕ), 0)
  have hgball : ∀ i : Fin m, (c * ζ ^ (i : ℕ), (0 : F)) ∈ Metric.ball ((0 : ℂ), (0 : F)) ε := by
    intro i
    have : ‖c * ζ ^ (i : ℕ)‖ = ε / 2 := by
      rw [norm_mul, norm_pow, hζ.norm'_eq_one hm.ne', one_pow, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, this, dist_self, max_lt_iff]
    exact ⟨by linarith, hε⟩
  have hg : ∀ i, g i ∈ e.source ∧ g i ∈ f.source ∧ e (g i) = (c * ζ ^ (i : ℕ), 0) := fun i =>
    ⟨(hball (hgball i)).1.1, (hball (hgball i)).1.2, e.right_inv (hball (hgball i)).2⟩
  have hpow : ∀ i : Fin m, (c * ζ ^ (i : ℕ)) ^ m = c ^ m := fun i => by
    rw [mul_pow, ← pow_mul, mul_comm (i : ℕ) m, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  have hsame : ∀ i, p (g i) = p (g ⟨0, hm⟩) := fun i =>
    e'.injOn (hmaps (hg i).1) (hmaps (hg _).1)
      (by rw [hf _ (hg i).1, hf _ (hg _).1, (hg i).2.2, (hg _).2.2, hpow, hpow])
  set w := (f' (p (g ⟨0, hm⟩))).1
  have hw : w ≠ 0 := by
    intro hw
    have h1 : p (g ⟨0, hm⟩) ∈ B := (hBf _ (hmapsf (hg _).2.1)).2 hw
    rw [hB _ (hmaps (hg _).1), hf _ (hg _).1, (hg _).2.2, hpow] at h1
    exact pow_ne_zero _ hc0 h1
  have hroot : ∀ i, (f (g i)).1 ^ n = w ∧ (f (g i)).2 = (f' (p (g ⟨0, hm⟩))).2 := fun i => by
    have := hff _ (hg i).2.1
    rw [hsame i] at this
    exact ⟨(congrArg Prod.fst this).symm, (congrArg Prod.snd this).symm⟩
  have hinj : Function.Injective fun i => (f (g i)).1 := fun i j hij => by
    have h1 : g i = g j := f.injOn (hg i).2.1 (hg j).2.1
      (Prod.ext hij ((hroot i).2.trans (hroot j).2.symm))
    have h2 := congrArg e h1
    rw [(hg i).2.2, (hg j).2.2] at h2
    exact Fin.ext (hζ.pow_inj i.2 j.2 (mul_left_cancel₀ hc0 (Prod.mk.inj h2).1))
  calc m = (Finset.univ.image fun i => (f (g i)).1).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    _ ≤ (Polynomial.nthRoots n w).toFinset.card := by
        refine Finset.card_le_card fun z hz => ?_
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
        rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]
        exact (hroot i).1
    _ ≤ n := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n w)

/-- The branching index at a point is determined by the map. -/
theorem unique (h : HasBranchingIndex F p B x m) (h' : HasBranchingIndex F p B x n) : m = n :=
  le_antisymm (le h h') (le h' h)

end HasBranchingIndex

/-- **The index of branching does not depend on the branch set**: a map that has an index of
branching at a point over two sets has the same index over both. -/
theorem Supplements.eq_of_hasIndexOfBranching {M X : Type*} [TopologicalSpace M]
    [TopologicalSpace X] {p : M → X} {B B' : Set X} {x : M} {m n : ℕ}
    (h : HasIndexOfBranching p B x m) (h' : HasIndexOfBranching p B' x n) : m = n := by
  obtain ⟨V, _, -, -, hV, hxV, rfl, -, -, hcard⟩ := h.2.2 univ Filter.univ_mem
  obtain ⟨V₁, _, hm, hV₁V, hV₁, hxV₁, rfl, -, hp₁, hcard₁⟩ := h'.2.2 V (hV.mem_nhds hxV)
  obtain ⟨V₂, _, _, hV₂V₁, hV₂, hxV₂, rfl, -, hp₂, hcard₂⟩ := h.2.2 V₁ (hV₁.mem_nhds hxV₁)
  have hfib (v : V₁) : (connectedComponentIn (p ⁻¹' V₁) x ∩ p ⁻¹' {v.1}).ncard =
      Nat.card (hm.restrict p _ V₁ ⁻¹' {v}) := by
    rw [Nat.card_coe_set_eq, ← ncard_image_of_injective _ Subtype.val_injective]
    refine congrArg ncard (Set.ext fun y => ⟨fun ⟨hy, hyv⟩ => ⟨⟨y, hy⟩, Subtype.ext hyv, rfl⟩, ?_⟩)
    rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, congrArg Subtype.val hy⟩
  -- near a point off the second branch set the number of sheets is constant
  obtain ⟨_, hS, -, -, ⟨v₁, hv₁, hv₁B⟩, -⟩ := hp₁.exists_isConnected_diff ⟨p x, hxV₁⟩
    ((hV₂.preimage continuous_subtype_val).mem_nhds hxV₂)
  obtain ⟨hI, U, hv₁U, hU, h2⟩ := hp₁.isCoveringMapOn v₁ hv₁B
  -- so it can be read at a point off the first
  obtain ⟨_, hT, -, -, ⟨v, hv, hvB⟩, -⟩ := hp₂.exists_isConnected_diff ⟨v₁, hS hv₁⟩
    ((hU.preimage (continuous_inclusion hV₂V₁)).mem_nhds hv₁U)
  have h3 := (IsEvenlyCovered.fiberHomeomorph ⟨hI, U, hT hv, hU, h2⟩).toEquiv
  have h4 := hfib (inclusion hV₂V₁ v)
  rw [← Nat.card_congr h3, ← hfib, hcard₁ v₁ v₁.2 hv₁B] at h4
  have h5 := hcard v (hV₁V (hV₂V₁ v.2)) hvB
  have h6 := hcard₂ v v.2 hvB
  have hfin : (connectedComponentIn (p ⁻¹' V) x ∩ p ⁻¹' {v.1}).Finite :=
    finite_of_ncard_pos (h5 ▸ h.1)
  refine le_antisymm ?_ ?_
  · rw [← h6, ← h4]
    exact ncard_le_ncard (inter_subset_inter_left _ (connectedComponentIn_mono x
      (preimage_mono hV₂V₁))) (hfin.subset (inter_subset_inter_left _
        (connectedComponentIn_mono x (preimage_mono hV₁V))))
  · rw [← h5, ← h4]
    exact ncard_le_ncard (inter_subset_inter_left _ (connectedComponentIn_mono x
      (preimage_mono hV₁V))) hfin

/-- The index of branching at a point is determined by the map. -/
theorem HasIndexOfBranching.unique {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    {p : M → X} {B : Set X} {x : M} {m n : ℕ} (h : HasIndexOfBranching p B x m)
    (h' : HasIndexOfBranching p B x n) : m = n :=
  Supplements.eq_of_hasIndexOfBranching h h'

/-- A smooth branching index is a branching index. -/
theorem HasSmoothBranchingIndex.hasBranchingIndex {E E' H H' M X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace X]
    [ChartedSpace H' X] [IsManifold J ∞ X] {p : M → X}
    {B : Set X} {x : M} {m : ℕ} (h : HasSmoothBranchingIndex F I J p B x m) :
    HasBranchingIndex F p B x m := by
  obtain ⟨hm, e, e', h⟩ := h
  exact HasBranchingIndex.iff_charts.2 ⟨hm, e.toOpenPartialHomeomorph, e'.toOpenPartialHomeomorph, h⟩
