/-
A propagator from local decompositions.
-/
import Canon.Lemmas.Manifold.Propagator.Existence
import Canon.Lemmas.Manifold.Propagator.InfinityFaces
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.ExtendForm
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.PairPush

/-!
# Propagators from local decompositions

A direction map with the values of a decomposition near the diagonal and the lines at infinity,
and near each point of the diagonal and the
lines at infinity a smooth form which adds up with its solid angle to a given form, give a
decomposition of the form.  A closed antisymmetric form with such data is a propagator.

## Main results

* `Manifold.exists_isDirectionDecomposition_of_local`: the decomposition.
* `Manifold.exists_direction_of_local`: the direction map.
* `Manifold.isPropagator_of_local`: the propagator.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E₃ M]

omit [T2Space M] in
/-- The pairs of distinct finite points are dense. -/
theorem dense_finitePairs (e : E₃ → M) : Dense (finitePairs e) := by
  have hne : ∀ x : M, ∀ W ∈ 𝓝 x, ∀ s : Finset M, ∃ y ∈ W, y ∉ s := by
    intro x W hW s
    by_contra! h
    have hfin : Set.Finite W := s.finite_toSet.subset fun y hy => h y hy
    set φ := chartAt E₃ x
    have him : φ '' (W ∩ φ.source) ∈ 𝓝 (φ x) :=
      φ.image_mem_nhds (mem_chart_source E₃ x)
        (Filter.inter_mem hW (φ.open_source.mem_nhds (mem_chart_source E₃ x)))
    obtain ⟨z, hz, hz'⟩ := (infinite_of_mem_nhds (φ x) him).exists_notMem_finite
      ((hfin.inter_of_left φ.source).image φ)
    exact hz' hz
  intro p
  refine mem_closure_iff_nhds.2 fun W hW => ?_
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hW
  classical
  obtain ⟨x, hxA, hx⟩ := hne p.1 A hA {e 0}
  obtain ⟨y, hyB, hy⟩ := hne p.2 B hB {e 0, x}
  simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at hx hy
  exact ⟨(x, y), hAB ⟨hxA, hyB⟩, Ne.symm hy.2, hx, hy.1⟩

variable [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {η : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ} {G : M × M → E₃}

/-- **Decompositions are local.**  The smooth corrections given near the points of the diagonal
and the lines at infinity agree where they meet and are cut off. -/
theorem exists_isDirectionDecomposition_of_local (hη : IsSmoothFormOn I₂ (finitePairs e) η)
    (hG : ∀ p : M × M, p.1 ≠ e 0 → p.2 ≠ e 0 → ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ G p)
    (hGend : ∀ x y : M, x ∈ e '' ball 0 (r / 16) ∨ y ∈ e '' ball 0 (r / 16) →
      G (x, y) = invertedEndField e r y - invertedEndField e r x)
    (hG0 : ∀ x, G (x, x) = 0)
    (hGd : ∀ x, x ≠ e 0 → ∀ v : E₃,
      mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => G (x, y)) x (τ x v) = v)
    (hloc : ∀ p : M × M, p.1 = p.2 ∨ p.1 = e 0 ∨ p.2 = e 0 →
      ∃ (V : Set (M × M)) (β : (q : M × M) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ),
        IsOpen V ∧ p ∈ V ∧ IsSmoothFormOn I₂ V β ∧
        (∀ q ∈ V, q ∈ finitePairs e → η q = directionAngle I₂ G q + β q) ∧
        (∀ y : M, (e 0, y) ∈ V → pullback (𝓡 3) I₂ (fun y : M => (e 0, y)) β y = 0) ∧
        (∀ x : M, (x, e 0) ∈ V → pullback (𝓡 3) I₂ (fun x : M => (x, e 0)) β x = 0) ∧
        ∀ x : M, (x, x) ∈ V → pullback (𝓡 3) I₂ (fun x : M => (x, x)) β x = 0) :
    ∃ (β : (q : M × M) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ) (N : Set (M × M)),
      IsDirectionDecomposition e r τ η G β N := by
  classical
  choose V b hV hpV hb hηb hbl hbr hbd using hloc
  set D : Set (M × M) := {p | p.1 = p.2 ∨ p.1 = e 0 ∨ p.2 = e 0}
  have hDc : IsClosed D := (isClosed_eq continuous_fst continuous_snd).union
    ((isClosed_eq continuous_fst continuous_const).union
      (isClosed_eq continuous_snd continuous_const))
  have hDf : ∀ q : M × M, q ∉ D → q ∈ finitePairs e := fun q hq =>
    ⟨fun h => hq (Or.inl h), fun h => hq (Or.inr (Or.inl h)), fun h => hq (Or.inr (Or.inr h))⟩
  have hDd : Dense Dᶜ := (dense_finitePairs e).mono fun q hq h => by
    rcases h with h | h | h
    exacts [hq.1 h, hq.2.1 h, hq.2.2 h]
  set U : Set (M × M) := ⋃ (p) (hp : p ∈ D), V p hp
  have hUo : IsOpen U := isOpen_iUnion fun p => isOpen_iUnion fun hp => hV p hp
  have hDU : D ⊆ U := fun p hp => mem_iUnion₂.2 ⟨p, hp, hpV p hp⟩
  set b₀ : (q : M × M) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ := fun q =>
    if hq : q ∈ D then b q hq q else η q - directionAngle I₂ G q
  have hnear : ∀ p hp, ∀ q ∈ V p hp, b₀ q = b p hp q := by
    intro p hp q hq
    by_cases hqD : q ∈ D
    · simp only [b₀, dif_pos hqD]
      refine IsSmoothFormOn.eqOn_of_dense (U := V q hqD ∩ V p hp) (K := D)
        ((hb q hqD).mono inter_subset_left) ((hb p hp).mono inter_subset_right)
        ((hV q hqD).inter (hV p hp)) hDd (fun z hz => ?_) ⟨hpV q hqD, hq⟩
      exact add_left_cancel (((hηb q hqD z hz.1.1 (hDf z hz.2)).symm).trans
        (hηb p hp z hz.1.2 (hDf z hz.2)))
    · simp only [b₀, dif_neg hqD, hηb p hp q hq (hDf q hqD), add_sub_cancel_left]
  have hb₀ : IsSmoothFormOn I₂ U b₀ := fun q hq => by
    obtain ⟨p, hp, hq'⟩ := mem_iUnion₂.1 hq
    exact ((hb p hp).congr (hV p hp) (hnear p hp)) q hq'
  obtain ⟨W, hWo, hDW, hWU⟩ := normal_exists_closure_subset hDc hUo hDU
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) I₂ hDc
    (hDW.trans (interior_maximal subset_closure hWo))
  have hfU : tsupport f ⊆ U := by
    refine (closure_minimal (fun q hq => ?_) isClosed_closure).trans hWU
    by_contra hqW
    exact hq (hf0 q hqW)
  set N : Set (M × M) := interior {q | f q = 1} ∩ U
  have hDN : D ⊆ N := fun p hp =>
    ⟨mem_interior_iff_mem_nhds.2 (eventually_nhdsSet_iff_forall.1 hf1 p hp), hDU hp⟩
  have hone : ∀ q ∈ N, f q = 1 := fun q hq => interior_subset (s := {q | f q = 1}) hq.1
  have hval : ∀ p (hp : p ∈ D), f p • b₀ p = b p hp p := fun p hp => by
    rw [hone p (hDN hp), one_smul, hnear p hp p (hpV p hp)]
  have hline : ∀ (γ : M → M × M), (∀ x, γ x ∈ D) →
      (∀ x (hx : γ x ∈ D), pullback (𝓡 3) I₂ γ (b (γ x) hx) x = 0) →
      pullback (𝓡 3) I₂ γ (fun q => f q • b₀ q) = 0 := fun γ hγ h0 => funext fun x => by
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply]
    show (f (γ x) • b₀ (γ x)) _ = _
    rw [hval (γ x) (hγ x), ← pullback_apply, h0 x (hγ x)]
    rfl
  refine ⟨fun q => f q • b₀ q, N, hη, hG, hGend, hG0, hGd, isOpen_interior.inter hUo,
    fun p hp => hDN hp, fun q hq hqf => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, hp, hq'⟩ := mem_iUnion₂.1 hq.2
    rw [hone q hq, one_smul, hnear p hp q hq', hηb p hp q hq' hqf]
  · exact ((hb₀.mono inter_subset_right).fun_smul f.contMDiff hfU (W := univ)).isSmoothForm
  · exact hline _ (fun y => Or.inr (Or.inl rfl)) fun y hy => hbl _ hy y (hpV _ hy)
  · exact hline _ (fun x => Or.inr (Or.inr rfl)) fun x hx => hbr _ hx x (hpV _ hx)
  · exact hline _ (fun x => Or.inl rfl) fun x hx => hbd _ hx x (hpV _ hx)

/-- **Direction maps are local.**  A direction map given near the diagonal and the lines at
infinity is blended into the difference of the end field away from them. -/
theorem exists_direction_of_local (h : IsStandardAtInfinity o e r τ) {R : Set (M × M)}
    (hR : IsOpen R) (hDR : ∀ p : M × M, p.1 = p.2 ∨ p.1 = e 0 ∨ p.2 = e 0 → p ∈ R)
    (hG : ∀ p ∈ R, p.1 ≠ e 0 → p.2 ≠ e 0 → ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ G p)
    (hGend : ∀ x y : M, (x, y) ∈ R → x ∈ e '' ball 0 (r / 16) ∨ y ∈ e '' ball 0 (r / 16) →
      G (x, y) = invertedEndField e r y - invertedEndField e r x)
    (hG0 : ∀ x, G (x, x) = 0)
    (hGd : ∀ x, x ≠ e 0 → ∀ v : E₃,
      mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => G (x, y)) x (τ x v) = v) :
    ∃ (G' : M × M → E₃) (R' : Set (M × M)), IsOpen R' ∧ R' ⊆ R ∧
      (∀ p : M × M, p.1 = p.2 ∨ p.1 = e 0 ∨ p.2 = e 0 → p ∈ R') ∧ EqOn G' G R' ∧
      (∀ p : M × M, p.1 ≠ e 0 → p.2 ≠ e 0 → ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ G' p) ∧
      (∀ x y : M, x ∈ e '' ball 0 (r / 16) ∨ y ∈ e '' ball 0 (r / 16) →
        G' (x, y) = invertedEndField e r y - invertedEndField e r x) ∧
      (∀ x, G' (x, x) = 0) ∧
      ∀ x, x ≠ e 0 → ∀ v : E₃,
        mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => G' (x, y)) x (τ x v) = v := by
  have hDc : IsClosed {p : M × M | p.1 = p.2 ∨ p.1 = e 0 ∨ p.2 = e 0} :=
    (isClosed_eq continuous_fst continuous_snd).union
      ((isClosed_eq continuous_fst continuous_const).union
        (isClosed_eq continuous_snd continuous_const))
  obtain ⟨W, hWo, hDW, hWR⟩ := normal_exists_closure_subset hDc hR hDR
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) I₂ hDc
    (hDW.trans (interior_maximal subset_closure hWo))
  set F : M × M → E₃ := fun p => invertedEndField e r p.2 - invertedEndField e r p.1
  set G' : M × M → E₃ := fun p => F p + f p • (G p - F p)
  set R' : Set (M × M) := interior {q | f q = 1} ∩ R
  have hR' : ∀ p : M × M, p.1 = p.2 ∨ p.1 = e 0 ∨ p.2 = e 0 → p ∈ R' := fun p hp =>
    ⟨mem_interior_iff_mem_nhds.2 (eventually_nhdsSet_iff_forall.1 hf1 p hp), hDR p hp⟩
  have heq : EqOn G' G R' := fun q hq => by
    simp only [G', show f q = 1 from interior_subset (s := {q | f q = 1}) hq.1, one_smul,
      add_sub_cancel]
  have hR'o : IsOpen R' := isOpen_interior.inter hR
  refine ⟨G', R', hR'o, inter_subset_right, hR', heq, fun p h1 h2 => ?_,
    fun x y hxy => ?_, fun x => (heq (hR' (x, x) (Or.inl rfl))).trans (hG0 x), fun x hx v => ?_⟩
  · have hF : ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ F p :=
      ((h.contMDiffAt_invertedEndField h2).comp p contMDiffAt_snd).sub
        ((h.contMDiffAt_invertedEndField h1).comp p contMDiffAt_fst)
    by_cases hp : p ∈ closure W
    · exact hF.add ((f.contMDiff p).smul ((hG p (hWR hp) h1 h2).sub hF))
    · refine hF.congr_of_eventuallyEq (eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hp)
        fun q hq => ?_)
      simp only [G', hf0 q hq, zero_smul, add_zero]
  · by_cases hq : (x, y) ∈ R
    · simp only [G', F, hGend x y hq hxy, sub_self, smul_zero, add_zero]
    · have h0 : f (x, y) = 0 := hf0 _ fun hW => hq (hWR hW)
      simp only [G', F, h0, zero_smul, add_zero]
  · have hev : (fun y => G' (x, y)) =ᶠ[𝓝 x] fun y => G (x, y) :=
      eventually_of_mem ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hR'o.mem_nhds (hR' (x, x) (Or.inl rfl)))) fun y hy => heq hy
    rw [hev.mfderiv_eq]
    exact hGd x hx v

/-- **A propagator from local decompositions.** -/
theorem isPropagator_of_local (h : IsStandardAtInfinity o e r τ)
    (hη : IsSmoothFormOn I₂ (finitePairs e) η)
    (hd : ∀ p ∈ finitePairs e, extDeriv I₂ η p = 0)
    (hanti : ∀ p ∈ finitePairs e, pullback I₂ I₂ Prod.swap η p = -η p) {R : Set (M × M)}
    (hR : IsOpen R) (hDR : ∀ p : M × M, p.1 = p.2 ∨ p.1 = e 0 ∨ p.2 = e 0 → p ∈ R)
    (hG : ∀ p ∈ R, p.1 ≠ e 0 → p.2 ≠ e 0 → ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ G p)
    (hGend : ∀ x y : M, (x, y) ∈ R → x ∈ e '' ball 0 (r / 16) ∨ y ∈ e '' ball 0 (r / 16) →
      G (x, y) = invertedEndField e r y - invertedEndField e r x)
    (hG0 : ∀ x, G (x, x) = 0)
    (hGd : ∀ x, x ≠ e 0 → ∀ v : E₃,
      mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => G (x, y)) x (τ x v) = v)
    (hloc : ∀ p : M × M, p.1 = p.2 ∨ p.1 = e 0 ∨ p.2 = e 0 →
      ∃ (V : Set (M × M)) (β : (q : M × M) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ),
        IsOpen V ∧ p ∈ V ∧ IsSmoothFormOn I₂ V β ∧
        (∀ q ∈ V, q ∈ finitePairs e → η q = directionAngle I₂ G q + β q) ∧
        (∀ y : M, (e 0, y) ∈ V → pullback (𝓡 3) I₂ (fun y : M => (e 0, y)) β y = 0) ∧
        (∀ x : M, (x, e 0) ∈ V → pullback (𝓡 3) I₂ (fun x : M => (x, e 0)) β x = 0) ∧
        ∀ x : M, (x, x) ∈ V → pullback (𝓡 3) I₂ (fun x : M => (x, x)) β x = 0) :
    IsPropagator o e r τ η := by
  obtain ⟨G', R', hR', -, hDR', heq, hGs, hGe, hG'0, hG'd⟩ :=
    exists_direction_of_local h hR hDR hG hGend hG0 hGd
  obtain ⟨β, N, hdec⟩ := exists_isDirectionDecomposition_of_local (r := r) hη hGs hGe hG'0 hG'd
    fun p hp => by
      obtain ⟨V, b, hV, hpV, hb, hηb, hl, hr, hdg⟩ := hloc p hp
      refine ⟨V ∩ R', b, hV.inter hR', ⟨hpV, hDR' p hp⟩, hb.mono inter_subset_left,
        fun q hq hqf => ?_, fun y hy => hl y hy.1, fun x hx => hr x hx.1, fun x hx => hdg x hx.1⟩
      rw [hηb q hq.1 hqf, directionAngle_congr (eventually_of_mem (hR'.mem_nhds hq.2) heq)]
  refine ⟨h, fun p₀ => contDiffOn_formInChartB_of_forall hη p₀,
    fun p h1 h2 h3 => hd p ⟨h1, h2, h3⟩, fun x y h1 h2 h3 a b a' b' => ?_,
    fun x₀ => ⟨hdec.hasDiagonalValue h x₀, hdec.hasFirstInfinityValue h x₀⟩,
    hdec.hasInfinityValue h, hdec.hasFasterInfinityValue h⟩
  exact (pullback_swap_apply_pair η x y a b a' b').symm.trans
    (congrArg (fun A : TangentSpace I₂ (x, y) [⋀^Fin 2]→L[ℝ] ℝ => A ![(a, b), (a', b')])
      (hanti (x, y) ⟨h1, h2, h3⟩))

end Manifold

end
