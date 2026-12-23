/-
Basic facts on good parametrisations of relative framed links over a surface.
-/
import Canon.Lemmas.Skein.RelFibred.CollarRegular
import Canon.Lemmas.Skein.RelFibred.LinkGerm
import Canon.Lemmas.Skein.RelFibred.Span.Defs
import Canon.Lemmas.Skein.Relative.BandSystem

/-!
# Good parametrisations

Basic facts on the good parametrisations of relative framed links over a surface
(`Skein.RelFibred.IsGenericParam`): they are relative band germs, the crossings of their shadows
lie off the zone at interior parameters, and goodness only depends on the centre lines and the
collars.

## Main results

* `Skein.RelFibred.IsGenericParam.isRelBandGerm`: a good parametrisation is a relative band
  germ.
* `Skein.RelFibred.isClosed_zone`: the zone is closed.
* `Skein.RelFibred.IsGenericParam.exists_param_of_mem_shadowCrossings`: a crossing is the shadow
  of two different interior parameters and lies off the zone.
* `Skein.RelFibred.IsGenericParam.of_core_eq`: a collared parametrisation with the centre lines
  of a good one is good.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ}
  {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {δ : ℝ}

/-! ### Centre lines -/

omit [TopologicalSpace W] [T2Space W] [ChartedSpace H W] [IsManifold I ∞ W] in
/-- The points of the centre lines of a parametrisation are the points of the centre lines of
the system `relGerm b a` at the parameters of its windows. -/
theorem mem_relCoreSet_iff {x : W} :
    x ∈ relCoreSet b a ↔ ∃ y, ∃ σ ∈ window (relPer n m) y, relGerm b a y (σ, 0) = x := by
  constructor
  · rintro (⟨i, σ, rfl⟩ | ⟨j, σ, h0, h1, rfl⟩)
    · exact ⟨Fin.castAdd m i, σ, by rw [window_eq_univ (relPer_castAdd i)]; exact mem_univ _,
        by rw [relGerm_castAdd]⟩
    · exact ⟨Fin.natAdd n j, σ, by rw [window_eq_Icc (relPer_natAdd j)]; exact ⟨h0, h1⟩,
        by rw [relGerm_natAdd]⟩
  · rintro ⟨y, σ, hσ, rfl⟩
    induction y using Fin.addCases with
    | left i => exact Or.inl ⟨i, σ, by rw [relGerm_castAdd]⟩
    | right j =>
      rw [window_eq_Icc (relPer_natAdd j)] at hσ
      exact Or.inr ⟨j, σ, hσ.1, hσ.2, by rw [relGerm_natAdd]⟩

omit [TopologicalSpace W] [T2Space W] [ChartedSpace H W] [IsManifold I ∞ W] in
/-- Two parametrisations with the same centre lines, as parametrised curves, have the same set
of points of centre lines. -/
theorem relCoreSet_eq_of_core_eq {b' : Fin n → ℝ × ℝ → W} {a' : Fin m → ℝ × ℝ → W}
    (hcore : ∀ x, ∀ σ ∈ window (relPer n m) x, relGerm b' a' x (σ, 0) = relGerm b a x (σ, 0)) :
    relCoreSet b' a' = relCoreSet b a := by
  ext x
  rw [mem_relCoreSet_iff, mem_relCoreSet_iff]
  constructor
  · rintro ⟨y, σ, hσ, rfl⟩
    exact ⟨y, σ, hσ, (hcore y σ hσ).symm⟩
  · rintro ⟨y, σ, hσ, rfl⟩
    exact ⟨y, σ, hσ, hcore y σ hσ⟩

/-! ### Relative band germs -/

/-- A good parametrisation is a relative band germ. -/
theorem IsGenericParam.isRelBandGerm (h : IsGenericParam o p s ξ χ δ b a)
    (hst : IsStandardEnds s ξ χ) : IsRelBandGerm I s χ δ b a :=
  h.isRelLinkParam.isRelBandGerm hst h.isCollared

/-! ### The zone -/

omit [TopologicalSpace W] [T2Space W] [ChartedSpace H W] [IsManifold I ∞ W] in
/-- **The zone is closed.**  The zone of size `δ ≤ 1` of the charts of framed points in standard
position is a closed subset of the surface. -/
theorem isClosed_zone [T2Space F] (hst : IsStandardEnds s ξ χ) (hδ : δ ≤ 1) :
    IsClosed (zone χ δ) := by
  refine isClosed_iUnion_of_finite fun i => IsCompact.isClosed ?_
  have hsub : {z : EuclideanHalfSpace 2 | z.1 0 ≤ δ ∧ |z.1 1| ≤ 1} ⊆ (χ i).target := by
    intro z hz
    have e : z = halfPoint (z.1 0) (z.1 1) := by
      apply Subtype.ext
      ext j
      fin_cases j
      · exact (max_eq_left z.2).symm
      · rfl
    rw [e]
    exact hst.halfPoint_mem_target i (hz.1.trans hδ) hz.2
  have hcomp : IsCompact {z : EuclideanHalfSpace 2 | z.1 0 ≤ δ ∧ |z.1 1| ≤ 1} := by
    have hemb : Topology.IsClosedEmbedding (Subtype.val : EuclideanHalfSpace 2 → _) :=
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
        ).isClosedEmbedding_subtypeVal
    have himg : (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) ''
        {z : EuclideanHalfSpace 2 | z.1 0 ≤ δ ∧ |z.1 1| ≤ 1} ⊆ Metric.closedBall 0 2 := by
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 : (0 : ℝ) ≤ z.1 0 := z.2
      have h1 : ‖z.1 0‖ ^ 2 ≤ 1 := by
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [hz.1.trans hδ]
      have h2 : ‖z.1 1‖ ^ 2 ≤ 1 := by
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (z.1 1), hz.2]
      calc √(‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2) ≤ √4 := Real.sqrt_le_sqrt (by linarith)
        _ = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hclosed : IsClosed {z : EuclideanHalfSpace 2 | z.1 0 ≤ δ ∧ |z.1 1| ≤ 1} := by
      have c0 : Continuous fun z : EuclideanHalfSpace 2 => z.1 0 :=
        (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
      have c1 : Continuous fun z : EuclideanHalfSpace 2 => |z.1 1| :=
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val).abs
      exact (isClosed_le c0 continuous_const).inter (isClosed_le c1 continuous_const)
    exact hemb.isCompact_iff.2
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset
        (hemb.isClosedMap _ hclosed) himg)
  exact hcomp.image_of_continuousOn ((χ i).continuousOn_symm.mono hsub)

omit [TopologicalSpace W] [T2Space W] [ChartedSpace H W] [IsManifold I ∞ W]
  [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- A point of the zone of size `δ ≤ 1` is a point `(χ i).symm (halfPoint τ t)` with
`0 ≤ τ ≤ δ` and `|t| ≤ 1`. -/
theorem exists_of_mem_zone {y : F} (hy : y ∈ zone χ δ) :
    ∃ i, ∃ τ ∈ Icc (0 : ℝ) δ, ∃ t : ℝ, |t| ≤ 1 ∧ y = (χ i).symm (halfPoint τ t) := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  obtain ⟨z, hz, rfl⟩ := hi
  refine ⟨i, z.1 0, ⟨z.2, hz.1⟩, z.1 1, hz.2, congrArg _ ?_⟩
  apply Subtype.ext
  ext j
  fin_cases j
  · exact (max_eq_left z.2).symm
  · rfl

omit [TopologicalSpace W] [T2Space W] [ChartedSpace H W] [IsManifold I ∞ W]
  [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- A point with coordinates `(τ, t)`, `τ ≤ δ` and `|t| ≤ 1`, in one of the charts lies in the
zone of size `δ`. -/
theorem symm_halfPoint_mem_zone (i : Fin k) {τ t : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ δ) (ht : |t| ≤ 1) :
    (χ i).symm (halfPoint τ t) ∈ zone χ δ :=
  mem_iUnion.2 ⟨i, halfPoint τ t, ⟨by
    change max τ 0 ≤ δ
    rwa [max_eq_left h0], ht⟩, rfl⟩

/-! ### Crossings of a good parametrisation -/

/-- **The crossings lie off the zone, at interior parameters.**  A crossing of the shadows of the
centre lines of a good parametrisation does not lie in the zone, and it is the shadow of two
different parameter points in the interiors of their windows. -/
theorem IsGenericParam.exists_param_of_mem_shadowCrossings [IsManifold (𝓡∂ 2) ∞ F]
    (h : IsGenericParam o p s ξ χ δ b a) (hps : ∀ y, p (s y) = y) (hst : IsStandardEnds s ξ χ)
    {y : F} (hy : y ∈ shadowCrossings p (relCoreSet b a)) :
    y ∉ zone χ δ ∧ ∃ (x₁ x₂ : Fin (n + m)) (σ₁ σ₂ : ℝ), window (relPer n m) x₁ ∈ 𝓝 σ₁ ∧
      window (relPer n m) x₂ ∈ 𝓝 σ₂ ∧ p (relGerm b a x₁ (σ₁, 0)) = y ∧
      p (relGerm b a x₂ (σ₂, 0)) = y ∧ ¬ SameParam (relPer n m) x₁ x₂ σ₁ σ₂ := by
  have hba := h.isRelBandGerm hst
  have hδ := h.isCollared.1
  obtain ⟨x, hx, x', hx', hne, hpx, hpx'⟩ := hy
  obtain ⟨x₁, σ₁, hσ₁, rfl⟩ := mem_relCoreSet_iff.1 hx
  obtain ⟨x₂, σ₂, hσ₂, rfl⟩ := mem_relCoreSet_iff.1 hx'
  -- a point of a centre line over the zone is the point of the section over its shadow
  have hsec : ∀ x, ∀ σ ∈ window (relPer n m) x, p (relGerm b a x (σ, 0)) ∈ zone χ δ →
      relGerm b a x (σ, 0) = s (p (relGerm b a x (σ, 0))) := by
    intro x σ hσ hz
    obtain ⟨i, τ, -, e⟩ := h.isClean x σ hσ hz
    rw [e, proj_collarBand hps]
    rfl
  have hzone : y ∉ zone χ δ := by
    intro hz
    apply hne
    rw [hsec x₁ σ₁ hσ₁ (hpx ▸ hz), hsec x₂ σ₂ hσ₂ (hpx' ▸ hz), hpx, hpx']
  -- the ends of the arcs lie over the zone
  have hint : ∀ x, ∀ σ ∈ window (relPer n m) x, p (relGerm b a x (σ, 0)) = y →
      window (relPer n m) x ∈ 𝓝 σ := by
    intro x σ hσ hp
    by_contra hcon
    obtain ⟨i, hi, -⟩ := hba.exists_collar_of_window_notMem_nhds hσ hcon
    rw [hi, proj_collarBand hps] at hp
    exact hzone (hp ▸ symm_halfPoint_mem_zone i le_rfl hδ.le (by simp))
  refine ⟨hzone, x₁, x₂, σ₁, σ₂, hint x₁ σ₁ hσ₁ hpx, hint x₂ σ₂ hσ₂ hpx', hpx, hpx', fun hs => ?_⟩
  apply hne
  have e := hba.relGerm_add_of_sameParam hs 0 0
  simp only [add_zero] at e
  exact e.symm

/-! ### Parametrisations with the same centre lines -/

/-- **Goodness depends on the centre lines and the collars only.**  A collared parametrisation
of a relative framed link with the centre lines of a good parametrisation, with collars of at
most its size, is good. -/
theorem IsGenericParam.of_core_eq [IsManifold (𝓡∂ 2) ∞ F]
    (h : IsGenericParam o p s ξ χ δ b a) (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) {b' : Fin n → ℝ × ℝ → W} {a' : Fin m → ℝ × ℝ → W} {δ' : ℝ}
    (h' : IsRelLinkParam I univ ξ b' a') (hcol : IsCollared s χ δ' a') (hδ : δ' ≤ δ)
    (hcore : ∀ x, ∀ σ ∈ window (relPer n m) x, relGerm b' a' x (σ, 0) = relGerm b a x (σ, 0)) :
    IsGenericParam o p s ξ χ δ' b' a' := by
  have hba' := h'.isRelBandGerm hst hcol
  have hδ1 : δ ≤ 1 := by linarith [h.isCollared.2.1]
  -- near the parameters which a fibre chart sees the centre lines agree
  have hev : ∀ {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
      {ψ : EuclideanSpace ℝ (Fin 3) → W}, IsFibreChart o p e ψ → ∀ x, ∀ σ ∈ window (relPer n m) x,
      p (relGerm b' a' x (σ, 0)) ∈ e.source →
      deriv (fun t => e (p (relGerm b' a' x (t, 0)))) σ =
        deriv (fun t => e (p (relGerm b a x (t, 0)))) σ := by
    intro e ψ hψ x σ hσ hsrc
    have hnhds := hba'.window_mem_nhds_of_mem_source hps hst hψ hσ hsrc
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hnhds] with t ht
    rw [hcore x t ht]
  refine ⟨h', hcol, fun x σ hσ hz => ?_,
    ⟨fun e ψ hψ x σ hσ _ (hsrc : p (relGerm b' a' x (σ, 0)) ∈ e.source) => ?_,
    fun e ψ hψ x y σ hσ σ' hσ' _ (hsrc : p (relGerm b' a' x (σ, 0)) ∈ e.source)
      (heq : p (relGerm b' a' x (σ, 0)) = p (relGerm b' a' y (σ', 0))) hne => ?_,
    fun x y z σ hσ σ' hσ' σ'' hσ'' _
      (h1 : p (relGerm b' a' x (σ, 0)) = p (relGerm b' a' y (σ', 0)))
      (h2 : p (relGerm b' a' y (σ', 0)) = p (relGerm b' a' z (σ'', 0))) => ?_⟩, ?_⟩
  · -- clean over the smaller zone
    rw [hcore x σ hσ] at hz ⊢
    obtain ⟨i, τ, hτ, e⟩ := h.isClean x σ hσ (zone_mono χ hδ hz)
    refine ⟨i, τ, ⟨hτ.1, ?_⟩, e⟩
    rw [e, proj_collarBand hps.proj_section] at hz
    obtain ⟨i', τ', hτ', t', ht', e'⟩ := exists_of_mem_zone hz
    have hsrc : (χ i).symm (halfPoint τ 0) ∈ (χ i).source :=
      hst.symm_halfPoint_mem_source i (hτ.2.trans hδ1) (by simp)
    have hsrc' : (χ i').symm (halfPoint τ' t') ∈ (χ i').source :=
      hst.symm_halfPoint_mem_source i' ((hτ'.2.trans hδ).trans hδ1) ht'
    obtain rfl : i = i' := hst.eq_of_mem_source hsrc (e' ▸ hsrc')
    have e2 := congrArg (χ i) e'
    rw [(χ i).right_inv (hst.halfPoint_mem_target i (hτ.2.trans hδ1) (by simp)),
      (χ i).right_inv (hst.halfPoint_mem_target i ((hτ'.2.trans hδ).trans hδ1) ht')] at e2
    have e3 : max τ 0 = max τ' 0 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 0) e2
    rw [max_eq_left hτ.1, max_eq_left hτ'.1] at e3
    rw [e3]
    exact hτ'.2
  · rw [hev hψ x σ hσ hsrc]
    rw [hcore x σ hσ] at hsrc
    exact h.isRegularOverOn.1 e ψ hψ x σ hσ (mem_univ _) hsrc
  · rw [hev hψ x σ hσ hsrc, hev hψ y σ' hσ' (heq ▸ hsrc)]
    rw [hcore x σ hσ] at hsrc heq
    rw [hcore y σ' hσ'] at heq
    exact h.isRegularOverOn.2.1 e ψ hψ x y σ hσ σ' hσ' (mem_univ _) hsrc heq hne
  · rw [hcore x σ hσ] at h1
    rw [hcore y σ' hσ'] at h1 h2
    rw [hcore z σ'' hσ''] at h2
    exact h.isRegularOverOn.2.2 x y z σ hσ σ' hσ' σ'' hσ'' (mem_univ _) h1 h2
  · rw [relCoreSet_eq_of_core_eq hcore]
    exact h.finite

omit [T2Space W] [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- A system of curves which agrees on the windows with a system standard at a crossing is
standard at the crossing. -/
theorem IsStandardCoresOn.congr {N : ℕ} {c c' : Fin N → ℝ → W} {per : Fin N → Bool}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {φ : EuclideanSpace ℝ (Fin 3) → W}
    {x₁ x₂ : Fin N} {t₁ c₁ t₂ c₂ : ℝ} (h : IsStandardCoresOn o p c per e φ x₁ x₂ t₁ c₁ t₂ c₂)
    (hcc : ∀ x, ∀ σ ∈ window per x, c' x σ = c x σ) :
    IsStandardCoresOn o p c' per e φ x₁ x₂ t₁ c₁ t₂ c₂ where
  chart := h.chart
  speed_over := h.speed_over
  speed_under := h.speed_under
  strand_over x hx := ⟨(h.strand_over x hx).1, by
    rw [hcc _ _ (h.strand_over x hx).1]
    exact (h.strand_over x hx).2⟩
  strand_under y hy := ⟨(h.strand_under y hy).1, by
    rw [hcc _ _ (h.strand_under y hy).1]
    exact (h.strand_under y hy).2⟩
  column x σ hσ q h0 h1 hp := by
    rw [hcc x σ hσ] at hp ⊢
    exact h.column x σ hσ q h0 h1 hp

end Skein.RelFibred
