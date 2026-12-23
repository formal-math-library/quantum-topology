/-
The skein relation at a crossing of regular cores, with the two smoothings named and the cores
unchanged away from the crossing; removal of all crossings away from a closed set.
-/
import Canon.Lemmas.Skein.CoreFraming
import Canon.Lemmas.Skein.CoreTwist
import Canon.Lemmas.Skein.Fibred.Reparam
import Canon.Lemmas.Skein.Fibred.Resolve
import Canon.Lemmas.Skein.Fibred.StandardNear
import Canon.Lemmas.Skein.OpensRestrict

/-!
# Resolving crossings of cores, locally

Let `p : M → F` be a fibred map from an oriented three-manifold (`Skein.Fibred.IsFibred`) and `c`
a core system with regular shadows.  `Skein.Fibred.exists_coreSpan_le_sup_of_crossing` resolves a
crossing of the shadows: the span of the framed links with cores `c` lies in the sum of the spans
for two core systems with fewer crossings.  This file keeps track of where the new cores are.

The spans are cyclic (`Skein.Fibred.coreSpan_eq_span_singleton`) and `A` is a unit, so each of
the three spans of a crossing and its two smoothings lies in the sum of the other two.

## Main results

* `Skein.Fibred.IsStandardCores.crossingSet_subset`: a core system whose points are those of `c`
  outside the ball of a standard crossing and lie in the horizontal plane of the chart inside
  has its crossings among the other crossings of `c`.
* `Skein.Fibred.IsStandardCores.exists_smoothing_cores`: the core systems of the two smoothings
  of a standard crossing, with their points, their crossings and the three inclusions of spans.
* `Skein.Fibred.exists_smoothing_cores_near`: the two smoothings of a given crossing, with the
  same points as `c` over the complement of a compact subset of a given neighbourhood of the
  crossing.
* `Skein.Fibred.coreSpan_le_of_forall_crossingSet_eq_empty`: a submodule which contains the
  spans of all core systems without crossings that have the points of `c` over a neighbourhood
  of a closed set `G`, off which the crossings of `c` lie, contains the span of `c`.
* `Skein.Fibred.IsCoreSystem.exists_local_reparam`: where the points of a core system `c'` are
  points of a core system `c`, the curves of `c'` are locally curves of `c` in another parameter.
* `Skein.Fibred.IsCoreSystem.deriv_comp_ne_zero_of_forall`: hence a function with nonzero
  derivative along `c` has nonzero derivative along `c'` there.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Fibred

open Skein.KauffmanSphere (zeroArcs inftyArcs)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- **The crossings after a standard crossing is replaced by flat arcs.**  Let the core system
`c` be standard at a crossing in the fibre chart `φ`, and let `c'` be a core system whose points
are the points of `c` outside the image of the standard ball together with points `φ q`, `q` in
the standard ball and in a set `C` of the horizontal plane of the chart.  Then every crossing of
the shadows of `c'` is a crossing of the shadows of `c` other than the crossing of the chart. -/
theorem IsStandardCores.crossingSet_subset {o : Manifold.Orientation I M} {p : M → F} {n : ℕ}
    {c : Fin n → ℝ → M} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 3) → M} {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}
    (hst : IsStandardCores o p c e φ i₁ i₂ t₁ c₁ t₂ c₂) (hc : IsCoreSystem I c) {n' : ℕ}
    {c' : Fin n' → ℝ → M} (hc' : IsCoreSystem I c') {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : ∀ q ∈ C, q 2 = 0)
    (hcore : ∀ x, (∃ i s, c' i s = x) ↔
      ((∃ i s, c i s = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (C ∩ standardBall)) :
    crossingSet p c' ⊆ crossingSet p c \ {p (φ 0)} := by
  have hφ := hst.chart
  -- the points of the old cores over the shadow of the ball lie in the image of the ball
  have hcol : ∀ i₀ s₀ (q : EuclideanSpace ℝ (Fin 3)), q ∈ standardBall →
      p (c i₀ s₀) = p (φ q) → c i₀ s₀ ∈ φ '' standardBall := by
    intro i₀ s₀ q hq hpq
    have h0 : |q 0| ≤ 3 := hq 0
    have h1 : |q 1| ≤ 3 := hq 1
    have hhill : ∀ x : ℝ, |hill x| ≤ 3 := fun x =>
      abs_le.2 ⟨by linarith [hill_nonneg x], by linarith [hill_le_one x]⟩
    rcases hst.column i₀ s₀ q (by linarith) (by linarith) hpq with ⟨-, h⟩ | ⟨-, h⟩
    · refine ⟨_, fun k => ?_, h.symm⟩
      fin_cases k
      · simpa using h0
      · simp
      · simpa using hhill (q 0)
    · refine ⟨_, fun k => ?_, h.symm⟩
      fin_cases k
      · simp
      · simpa using h1
      · simpa using hhill (q 1)
  -- two different points of the new cores with the same shadow lie outside the image of the ball
  have hpair : ∀ x x' : M, (∃ i s, c' i s = x) → (∃ i s, c' i s = x') → p x = p x' → x ≠ x' →
      (∃ i s, c i s = x) ∧ x ∉ φ '' standardBall := by
    intro x x' hx hx' hsh hne
    rcases (hcore x).1 hx with h | ⟨q, ⟨hqC, hq⟩, rfl⟩
    · exact h
    · exfalso
      rcases (hcore x').1 hx' with ⟨⟨j₀, s₀, rfl⟩, hout⟩ | ⟨q', ⟨hq'C, -⟩, rfl⟩
      · exact hout (hcol j₀ s₀ q hq hsh.symm)
      · apply hne
        have hsh' : Reidemeister.shadowL q = Reidemeister.shadowL q' := by
          rw [← hφ.chart_proj, ← hφ.chart_proj, hsh]
        rw [Reidemeister.eq_of_shadowL_eq_of_heightL_eq hsh' (by simp [hC q hqC, hC q' hq'C])]
  rintro y ⟨i, j, s, s', hi, hj, hne⟩
  have hne' : c' i s ≠ c' j s' := fun h => hne (hc'.apply_eq_apply_iff.1 h)
  have hsh : p (c' i s) = p (c' j s') := hi.trans hj.symm
  obtain ⟨⟨i₀, s₀, h0⟩, hout⟩ := hpair _ _ ⟨i, s, rfl⟩ ⟨j, s', rfl⟩ hsh hne'
  obtain ⟨⟨j₀, s₀', h0'⟩, -⟩ := hpair _ _ ⟨j, s', rfl⟩ ⟨i, s, rfl⟩ hsh.symm hne'.symm
  refine ⟨⟨i₀, j₀, s₀, s₀', by rw [h0]; exact hi, by rw [h0']; exact hj,
    fun h => hne' (by rw [← h0, ← h0']; exact hc.apply_eq_apply_iff.2 h)⟩, fun hy => ?_⟩
  apply hout
  rw [← h0]
  refine hcol i₀ s₀ 0 (fun k => by simp) ?_
  rw [h0, hi]
  exact hy

/-- **The core systems of the two smoothings of a standard crossing.**  Let the core system `c`
of the oriented three-manifold `M`, with regular shadows under the fibred map `p`, be standard at
a crossing in the fibre chart `φ`.  There are two core systems `d₀` and `d₁` with regular
shadows, the cores of the two smoothings: the points of `d₀` are the points of `c` outside the
image of the standard ball together with the two arcs of the `0`-smoothing in the ball, those of
`d₁` the same with the arcs of the `∞`-smoothing; the crossings of their shadows are crossings of
the shadows of `c` other than the crossing of the chart; and each of the three spans of the
framed links with cores `c`, `d₀`, `d₁` lies in the sum of the other two. -/
theorem IsStandardCores.exists_smoothing_cores [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsFibred o p)
    (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ}
    {c : Fin n → ℝ → M} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 3) → M} {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}
    (hst : IsStandardCores o p c e φ i₁ i₂ t₁ c₁ t₂ c₂) (hc : IsCoreSystem I c)
    (hreg : IsRegularOver o p c univ) :
    ∃ (n₀ : ℕ) (d₀ : Fin n₀ → ℝ → M) (n₁ : ℕ) (d₁ : Fin n₁ → ℝ → M),
      IsCoreSystem I d₀ ∧ IsCoreSystem I d₁ ∧
      IsRegularOver o p d₀ univ ∧ IsRegularOver o p d₁ univ ∧
      (∀ x, (∃ i s, d₀ i s = x) ↔
        ((∃ i s, c i s = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (zeroArcs ∩ standardBall)) ∧
      (∀ x, (∃ i s, d₁ i s = x) ↔
        ((∃ i s, c i s = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (inftyArcs ∩ standardBall)) ∧
      crossingSet p d₀ ⊆ crossingSet p c \ {p (φ 0)} ∧
      crossingSet p d₁ ⊆ crossingSet p c \ {p (φ 0)} ∧
      coreSpan o R A c ≤ coreSpan o R A d₀ ⊔ coreSpan o R A d₁ ∧
      coreSpan o R A d₀ ≤ coreSpan o R A c ⊔ coreSpan o R A d₁ ∧
      coreSpan o R A d₁ ≤ coreSpan o R A c ⊔ coreSpan o R A d₀ := by
  obtain ⟨b, hb, hbc⟩ := hc.exists_isBandFamily hE
  obtain ⟨n₀, b₀, n₁, b₁, L₀, L₁, hb₀, hb₁, hL₀, hL₁, hcore₀, hcore₁, hreg₀, hreg₁, -, -, hrel⟩ :=
    hst.exists_smoothings hp R A hc hreg hb hbc (L := ⟨bandSet b, n, b, hb, rfl⟩) rfl
  have hd₀ : IsCoreSystem I fun i s => b₀ i (s, 0) := isCoreSystem_of_isBandFamily hb₀
  have hd₁ : IsCoreSystem I fun i s => b₁ i (s, 0) := isCoreSystem_of_isBandFamily hb₁
  have hspan := coreSpan_eq_span_singleton o hE R A hb hbc
    (L := ⟨bandSet b, n, b, hb, rfl⟩) rfl
  have hspan₀ := coreSpan_eq_span_singleton o hE R A hb₀ (c := fun i s => b₀ i (s, 0))
    (fun _ _ => rfl) hL₀
  have hspan₁ := coreSpan_eq_span_singleton o hE R A hb₁ (c := fun i s => b₁ i (s, 0))
    (fun _ _ => rfl) hL₁
  set x := SkeinModule.mk o R A (⟨bandSet b, n, b, hb, rfl⟩ : FramedLink I M) with hx
  set y := SkeinModule.mk o R A L₀ with hy
  set z := SkeinModule.mk o R A L₁ with hz
  have hAinv : ((A⁻¹ : Rˣ) : R) * (A : R) = 1 := Units.inv_mul A
  have hAinv' : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := Units.mul_inv A
  -- the two smoothings in terms of the crossing and the other smoothing
  have hy' : y = ((A⁻¹ : Rˣ) : R) • x - (((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • z := by
    rw [hrel, smul_add, smul_smul, smul_smul, hAinv, one_smul, add_sub_cancel_right]
  have hz' : z = (A : R) • x - ((A : R) * (A : R)) • y := by
    rw [hrel, smul_add, smul_smul, smul_smul, hAinv', one_smul, add_sub_cancel_left]
  have hzC : ∀ q ∈ zeroArcs, q 2 = 0 := fun q hq => hq.1
  have hiC : ∀ q ∈ inftyArcs, q 2 = 0 := fun q hq => hq.1
  refine ⟨n₀, fun i s => b₀ i (s, 0), n₁, fun i s => b₁ i (s, 0), hd₀, hd₁, hreg₀, hreg₁,
    hcore₀, hcore₁, hst.crossingSet_subset hc hd₀ hzC hcore₀,
    hst.crossingSet_subset hc hd₁ hiC hcore₁, ?_, ?_, ?_⟩
  · rw [hspan, hspan₀, hspan₁, Submodule.span_singleton_le_iff_mem, hrel]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self y)))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z)))
  · rw [hspan, hspan₀, hspan₁, Submodule.span_singleton_le_iff_mem, hy']
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z)))
  · rw [hspan, hspan₀, hspan₁, Submodule.span_singleton_le_iff_mem, hz']
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)))

/-- The closed square of side `6` about the origin of the plane is compact. -/
theorem isCompact_square_three :
    IsCompact {v : EuclideanSpace ℝ (Fin 2) | |v 0| ≤ 3 ∧ |v 1| ≤ 3} := by
  have h : {v : EuclideanSpace ℝ (Fin 2) | |v 0| ≤ 3 ∧ |v 1| ≤ 3} =
      (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹' (Set.pi univ fun _ => Icc (-3) 3) := by
    ext v
    constructor
    · rintro ⟨h0, h1⟩ k -
      fin_cases k
      · exact abs_le.1 h0
      · exact abs_le.1 h1
    · intro h
      exact ⟨abs_le.2 (h 0 (mem_univ _)), abs_le.2 (h 1 (mem_univ _))⟩
  rw [h]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)

/-- **The two smoothings of a given crossing, near the crossing.**  Let `c` be a core system of
the oriented three-manifold `M` with regular shadows under the fibred map `p`, let `y₀` be a
crossing of the shadows and `U` a neighbourhood of `y₀`.  There are a compact subset `K` of `U`
and two core systems `d₀`, `d₁` with regular shadows such that: over the complement of `K` the
points of `d₀` and of `d₁` are the points of `c`; the crossings of their shadows are crossings of
the shadows of `c` other than `y₀`; and each of the three spans of the framed links with cores
`c`, `d₀`, `d₁` lies in the sum of the other two. -/
theorem exists_smoothing_cores_near [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsFibred o p) (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R]
    (A : Rˣ) {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    (hreg : IsRegularOver o p c univ) {y₀ : F} (hy : y₀ ∈ crossingSet p c) {U : Set F}
    (hU : U ∈ 𝓝 y₀) :
    ∃ (K : Set F) (n₀ : ℕ) (d₀ : Fin n₀ → ℝ → M) (n₁ : ℕ) (d₁ : Fin n₁ → ℝ → M),
      IsCompact K ∧ K ⊆ U ∧ IsCoreSystem I d₀ ∧ IsCoreSystem I d₁ ∧
      IsRegularOver o p d₀ univ ∧ IsRegularOver o p d₁ univ ∧
      (∀ x, p x ∉ K → ((∃ i s, d₀ i s = x) ↔ ∃ i s, c i s = x)) ∧
      (∀ x, p x ∉ K → ((∃ i s, d₁ i s = x) ↔ ∃ i s, c i s = x)) ∧
      crossingSet p d₀ ⊆ crossingSet p c \ {y₀} ∧ crossingSet p d₁ ⊆ crossingSet p c \ {y₀} ∧
      coreSpan o R A c ≤ coreSpan o R A d₀ ⊔ coreSpan o R A d₁ ∧
      coreSpan o R A d₀ ≤ coreSpan o R A c ⊔ coreSpan o R A d₁ ∧
      coreSpan o R A d₁ ≤ coreSpan o R A c ⊔ coreSpan o R A d₀ := by
  obtain ⟨e, φ, i₁, i₂, t₁, c₁, t₂, c₂, hst, hy₀, hnear⟩ :=
    exists_isStandardCores_near hp hc hreg hy hU
  have hφ := hst.chart
  obtain ⟨n₀, d₀, n₁, d₁, hd₀, hd₁, hreg₀, hreg₁, hcore₀, hcore₁, hsub₀, hsub₁, h1, h2, h3⟩ :=
    hst.exists_smoothing_cores hp hE R A hc hreg
  -- the crossing of the chart is the given crossing
  have hzero : p (φ 0) = y₀ := by
    have hover := hst.strand_over 0 (by norm_num)
    rw [mul_zero, add_zero] at hover
    rw [← hy₀, hover, hφ.proj, hφ.proj]
    simp
  -- the shadow of the ball lies in the image of the square
  have hball : ∀ q ∈ standardBall,
      p (φ q) ∈ e.symm '' {v : EuclideanSpace ℝ (Fin 2) | |v 0| ≤ 3 ∧ |v 1| ≤ 3} := by
    intro q hq
    refine ⟨!₂[q 0, q 1], ⟨hq 0, hq 1⟩, ?_⟩
    rw [hφ.proj]
  have hpts : ∀ {C : Set (EuclideanSpace ℝ (Fin 3))} {m : ℕ} {d : Fin m → ℝ → M},
      (∀ x, (∃ i s, d i s = x) ↔
        ((∃ i s, c i s = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (C ∩ standardBall)) →
      ∀ x, p x ∉ e.symm '' {v : EuclideanSpace ℝ (Fin 2) | |v 0| ≤ 3 ∧ |v 1| ≤ 3} →
        ((∃ i s, d i s = x) ↔ ∃ i s, c i s = x) := by
    intro C m d hcore x hx
    have hout : x ∉ φ '' standardBall := by
      rintro ⟨q, hq, rfl⟩
      exact hx (hball q hq)
    rw [hcore x]
    constructor
    · rintro (h | ⟨q, ⟨-, hq⟩, rfl⟩)
      · exact h.1
      · exact absurd ⟨q, hq, rfl⟩ hout
    · exact fun h => Or.inl ⟨h, hout⟩
  refine ⟨e.symm '' {v : EuclideanSpace ℝ (Fin 2) | |v 0| ≤ 3 ∧ |v 1| ≤ 3}, n₀, d₀, n₁, d₁,
    hφ.isCompact_symm_image isCompact_square_three, ?_, hd₀, hd₁, hreg₀, hreg₁, hpts hcore₀,
    hpts hcore₁, hzero ▸ hsub₀, hzero ▸ hsub₁, h1, h2, h3⟩
  rintro _ ⟨v, ⟨hv0, hv1⟩, rfl⟩
  have h := hnear !₂[v 0, v 1, 0] (by simpa using hv0.trans (by norm_num))
    (by simpa using hv1.trans (by norm_num))
  rw [hφ.proj] at h
  convert h using 2
  ext k
  fin_cases k <;> rfl

/-- **Removing the crossings away from a closed set.**  Let `c` be a core system of the oriented
three-manifold `M` with regular shadows under the fibred map `p`, and let `G` be a closed subset
of the base which contains no crossing of the shadows.  Let `S` be a submodule of the skein
module which contains the classes of the framed links on every core system `c'` with regular
shadows without crossings that has, over some neighbourhood of `G`, the same points as `c`.
Then `S` contains the classes of the framed links with cores `c`: the crossings are resolved one
at a time, each in a neighbourhood which does not meet `G`. -/
theorem coreSpan_le_of_forall_crossingSet_eq_empty [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsFibred o p)
    (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (A : Rˣ) {G : Set F}
    (hG : IsClosed G) (S : Submodule R (SkeinModule o R A)) {n : ℕ} {c : Fin n → ℝ → M}
    (hc : IsCoreSystem I c) (hreg : IsRegularOver o p c univ)
    (hoff : Disjoint (crossingSet p c) G)
    (hS : ∀ (n' : ℕ) (c' : Fin n' → ℝ → M), IsCoreSystem I c' → IsRegularOver o p c' univ →
      crossingSet p c' = ∅ →
      (∃ W : Set F, IsOpen W ∧ G ⊆ W ∧
        ∀ x, p x ∈ W → ((∃ i s, c' i s = x) ↔ ∃ i s, c i s = x)) →
      coreSpan o R A c' ≤ S) :
    coreSpan o R A c ≤ S := by
  -- induction on the number of crossings
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (crossingSet p c).ncard = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing n c with
  | _ N ih =>
    have hfin := hreg.finite_crossingSet hp hc
    rcases (crossingSet p c).eq_empty_or_nonempty with h0 | ⟨y₀, hy₀⟩
    · exact hS n c hc hreg h0 ⟨univ, isOpen_univ, subset_univ _, fun x _ => Iff.rfl⟩
    · have hyG : y₀ ∉ G := fun h => Set.disjoint_left.1 hoff hy₀ h
      obtain ⟨K, n₀, d₀, n₁, d₁, hK, hKU, hd₀, hd₁, hreg₀, hreg₁, hpts₀, hpts₁, hsub₀, hsub₁,
        hle, -, -⟩ := exists_smoothing_cores_near hp hE R A hc hreg hy₀ (hG.isOpen_compl.mem_nhds hyG)
      have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
      have hGK : G ⊆ Kᶜ := fun x hx hxK => hKU hxK hx
      have hlt : ∀ {m : ℕ} {d : Fin m → ℝ → M}, crossingSet p d ⊆ crossingSet p c \ {y₀} →
          (crossingSet p d).ncard < N := by
        intro m d hsub
        rw [← hN]
        exact Set.ncard_lt_ncard
          ⟨fun y hy => (hsub hy).1, fun h => (hsub (h hy₀)).2 rfl⟩ hfin
      have hstep : ∀ {m : ℕ} {d : Fin m → ℝ → M}, IsCoreSystem I d → IsRegularOver o p d univ →
          (∀ x, p x ∉ K → ((∃ i s, d i s = x) ↔ ∃ i s, c i s = x)) →
          crossingSet p d ⊆ crossingSet p c \ {y₀} → coreSpan o R A d ≤ S := by
        intro m d hd hregd hpts hsub
        refine ih _ (hlt hsub) hd hregd
          (Set.disjoint_left.2 fun y hy => Set.disjoint_left.1 hoff (hsub hy).1) ?_ rfl
        rintro n' c' hc' hreg' h0' ⟨W, hW, hGW, hWpts⟩
        refine hS n' c' hc' hreg' h0' ⟨W ∩ Kᶜ, hW.inter hKo, subset_inter hGW hGK, ?_⟩
        rintro x ⟨hxW, hxK⟩
        rw [hWpts x hxW, hpts x hxK]
      exact hle.trans (sup_le (hstep hd₀ hreg₀ hpts₀ hsub₀) (hstep hd₁ hreg₁ hpts₁ hsub₁))

/-! ### Core systems with the same points over an open set -/

/-- **A local change of parameter.**  Let `c` and `c'` be core systems, and let `W` be an open
subset of the manifold in which every point of `c'` is a point of `c`.  Then near every parameter
at which a curve of `c'` lies in `W`, this curve is a curve of `c` run through with another
parameter: `c' j s = c i (θ s)` for `s` near `s₀`, with `θ` smooth and `θ' (s₀) ≠ 0`. -/
theorem IsCoreSystem.exists_local_reparam [T2Space M] {n n' : ℕ} {c : Fin n → ℝ → M}
    {c' : Fin n' → ℝ → M} (hc : IsCoreSystem I c) (hc' : IsCoreSystem I c') {W : Set M}
    (hW : IsOpen W) (h : ∀ x ∈ W, (∃ j s, c' j s = x) → ∃ i s, c i s = x) {j : Fin n'}
    {s₀ : ℝ} (hs₀ : c' j s₀ ∈ W) :
    ∃ (i : Fin n) (θ : ℝ → ℝ), ContDiff ℝ ∞ θ ∧ deriv θ s₀ ≠ 0 ∧
      ∀ᶠ s in 𝓝 s₀, c' j s = c i (θ s) := by
  -- a window of parameters over `W`, and a smooth clamp of the line into it
  have hJ : IsOpen {s | c' j s ∈ W} := hW.preimage (hc'.1 j).continuous
  obtain ⟨δ, hδ, hδJ⟩ := Metric.isOpen_iff.1 hJ s₀ hs₀
  have hδ2 : 0 < δ / 2 := half_pos hδ
  set κ : ℝ → ℝ := fun s => s₀ + δ / 2 * widthClamp 1 ((s - s₀) / (δ / 2)) with hκ
  have hκsm : ContDiff ℝ ∞ κ :=
    contDiff_const.add (contDiff_const.mul ((contDiff_widthClamp 1).comp (by fun_prop)))
  have hκmem : ∀ s, κ s ∈ Metric.ball s₀ δ := by
    intro s
    have h1 := abs_widthClamp_lt one_pos ((s - s₀) / (δ / 2))
    rw [Metric.mem_ball, Real.dist_eq]
    simp only [hκ, add_sub_cancel_left, abs_mul, abs_of_pos hδ2]
    nlinarith
  have hκid : ∀ s, |s - s₀| ≤ δ / 2 → κ s = s := by
    intro s hs
    have h1 : |(s - s₀) / (δ / 2)| ≤ 1 + 1 / 2 := by
      rw [abs_div, abs_of_pos hδ2, div_le_iff₀ hδ2]
      linarith
    simp only [hκ]
    rw [widthClamp_of_abs_le one_pos h1]
    field_simp
    ring
  set γ' : ℝ → M := fun s => c' j (κ s) with hγ'
  have hγ'sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ' := (hc'.1 j).comp hκsm.contMDiff
  have hγ'pts : ∀ s, ∃ i u, c i u = γ' s := fun s => h _ (hδJ (hκmem s)) ⟨j, κ s, rfl⟩
  -- the clamped curve lies on one curve of `c`
  obtain ⟨i₀, u₀, hi₀⟩ := hγ'pts s₀
  have hcl : ∀ i, IsClosed (range (c i)) := fun i =>
    (Function.Periodic.compact_of_continuous (hc.2.1 i) one_ne_zero (hc.1 i).continuous).isClosed
  have hone : range γ' ⊆ range (c i₀) := by
    by_contra hne
    obtain ⟨x, hx, hxi⟩ := Set.not_subset.1 hne
    have hT : IsClosed (⋃ i, ⋃ (_ : i ≠ i₀), range (c i)) :=
      isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => hcl i
    have hcov : range γ' ⊆ range (c i₀) ∪ ⋃ i, ⋃ (_ : i ≠ i₀), range (c i) := by
      rintro z ⟨s, rfl⟩
      obtain ⟨i, u, hiu⟩ := hγ'pts s
      by_cases hii : i = i₀
      · exact Or.inl ⟨u, hii ▸ hiu⟩
      · exact Or.inr (mem_iUnion₂.2 ⟨i, hii, u, hiu⟩)
    have hx' : x ∈ ⋃ i, ⋃ (_ : i ≠ i₀), range (c i) := (hcov hx).resolve_left hxi
    obtain ⟨z, -, ⟨u, hu⟩, hz⟩ := isPreconnected_closed_iff.1
      (isPreconnected_range hγ'sm.continuous) _ _ (hcl i₀) hT hcov
      ⟨_, mem_range_self s₀, ⟨u₀, hi₀⟩⟩ ⟨x, hx, hx'⟩
    obtain ⟨i, hii, u', hu'⟩ := mem_iUnion₂.1 hz
    exact hii (hc.2.2.2.1 i₀ i u u' (hu.trans hu'.symm)).1.symm
  obtain ⟨θ, hθc, hθ⟩ := exists_continuous_lift (hc.1 i₀).continuous (hc.2.1 i₀)
    (fun s s' hss' => (hc.2.2.2.1 i₀ i₀ s s' hss').2) hγ'sm.continuous hone
  have hθsm : ContDiff ℝ ∞ θ := contDiff_of_comp_eq (hc.1 i₀) (hc.2.2.1 i₀) hγ'sm hθc hθ
  have hev : γ' =ᶠ[𝓝 s₀] c' j := by
    filter_upwards [Metric.ball_mem_nhds s₀ hδ2] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    simp only [hγ']
    rw [hκid s hs.le]
  have hd' : Function.Injective (mfderiv 𝓘(ℝ, ℝ) I γ' s₀) := by
    rw [hev.mfderiv_eq]
    exact hc'.2.2.1 j s₀
  refine ⟨i₀, θ, hθsm, deriv_ne_zero_of_comp_eq (hc.1 i₀) hθsm hθ hd', ?_⟩
  filter_upwards [hev] with s hs
  rw [← hs, hθ s]

/-- **Nonvanishing derivatives pass to core systems with the same points.**  Let `c` and `c'` be
core systems and `W` an open set in which every point of `c'` is a point of `c`.  Let `f` be a
real function on the manifold, and let a curve of `c'` lie in `W` at the parameter `s₀`.  If `f`
has nonzero derivative along `c` at every parameter at which `c` passes through this point, then
`f` has nonzero derivative along `c'` at `s₀`.  So a curve of `c'` crosses a level set of `f`
transversally wherever the curves of `c` do. -/
theorem IsCoreSystem.deriv_comp_ne_zero_of_forall [T2Space M] {n n' : ℕ} {c : Fin n → ℝ → M}
    {c' : Fin n' → ℝ → M} (hc : IsCoreSystem I c) (hc' : IsCoreSystem I c') {W : Set M}
    (hW : IsOpen W) (h : ∀ x ∈ W, (∃ j s, c' j s = x) → ∃ i s, c i s = x) {j : Fin n'}
    {s₀ : ℝ} (hs₀ : c' j s₀ ∈ W) {f : M → ℝ}
    (hf : ∀ i s, c i s = c' j s₀ → deriv (fun r => f (c i r)) s ≠ 0) :
    deriv (fun r => f (c' j r)) s₀ ≠ 0 := by
  obtain ⟨i, θ, hθ, hθ', hev⟩ := hc.exists_local_reparam hc' hW h hs₀
  have h0 : c i (θ s₀) = c' j s₀ := hev.self_of_nhds.symm
  have hg := hf i (θ s₀) h0
  have hgd : DifferentiableAt ℝ (fun r => f (c i r)) (θ s₀) := differentiableAt_of_deriv_ne_zero hg
  have hθd : DifferentiableAt ℝ θ s₀ := (hθ.differentiable (by simp)) s₀
  have hev' : (fun r => f (c' j r)) =ᶠ[𝓝 s₀] (fun r => f (c i r)) ∘ θ := by
    filter_upwards [hev] with s hs
    simp only [Function.comp_apply, hs]
  rw [hev'.deriv_eq, deriv_comp s₀ hgd hθd]
  exact mul_ne_zero hg hθ'

end Skein.Fibred
