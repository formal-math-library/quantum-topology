/-
Poincaré-Lefschetz duality in de Rham cohomology.
-/
import Canon.Lemmas.Manifold.Integral.TangentialStokes
import Canon.Lemmas.Manifold.LocalCohomology.BumpForm
import Canon.Lemmas.Manifold.LocalCohomology.Duality

/-!
# Poincaré-Lefschetz duality

Let `M` be a compact oriented manifold of dimension `k + 1` whose boundary is the disjoint union
of two closed sets `R₁` and `R₂`.  Integration of the wedge product identifies the de Rham
cohomology relative to `R₁` in degree `p` with the dual of the cohomology relative to `R₂` in
degree `q`, where `p + q = k + 1`.

## Main results

* `Manifold.LocalCohomology.compact_induction_halfBox`: induction over compact sets.
* `Manifold.LocalCohomology.isDualityDetermined_univ`
* `Manifold.LocalCohomology.mem_coboundariesOn_of_pairing_eq_zero_relative`: injectivity.
* `Manifold.LocalCohomology.exists_pairing_eq_relative`: surjectivity.
-/

open Set Filter Module Metric MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.LocalCohomology

/-- A wedge product vanishes on vectors of a subspace on which one of the factors does. -/
theorem wedgeAt_eq_zero_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    {S : Set E} {a : E [⋀^Fin p]→L[ℝ] ℝ} {b : E [⋀^Fin q]→L[ℝ] ℝ}
    (h : (∀ u : Fin p → E, (∀ i, u i ∈ S) → a u = 0) ∨ ∀ u : Fin q → E, (∀ i, u i ∈ S) → b u = 0)
    {v : Fin (p + q) → E} (hv : ∀ i, v i ∈ S) : wedgeAt a b v = 0 := by
  rw [WedgeAlgebra.wedgeAt_apply]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => mul_eq_zero_of_right _ ?_)
  rcases h with h | h
  · exact mul_eq_zero_of_left (h _ fun i => hv _) _
  · exact mul_eq_zero_of_right _ (h _ fun i => hv _)

variable {k : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M] [IsManifold (𝓡∂ (k + 1)) ∞ M] {R₁ R₂ : Set M}
  (o : Orientation (𝓡∂ (k + 1)) M)

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ (k + 1)) ∞ M] in
/-- A part of the boundary whose complement in it is closed is open in the boundary. -/
theorem eventually_mem_of_boundary_eq_union (hR₂ : IsClosed R₂) (hd : Disjoint R₁ R₂)
    (hb : (𝓡∂ (k + 1)).boundary M = R₁ ∪ R₂) :
    ∀ x ∈ R₁, ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ (k + 1)).boundary M → y ∈ R₁ := fun x hx => by
  filter_upwards [hR₂.isOpen_compl.mem_nhds (disjoint_left.1 hd hx)] with y hy hyb
  rw [hb] at hyb
  exact hyb.resolve_right hy

/-- The two relative conditions form a Stokes pair. -/
theorem isStokesPair_tangentialZero (hb : (𝓡∂ (k + 1)).boundary M ⊆ R₁ ∪ R₂) :
    IsStokesPair (tangentialZero R₁) (tangentialZero R₂) o := by
  intro p q hpq α hα β hβ
  rw [finrank_euclideanSpace_fin] at hpq
  obtain rfl : k = p + q := by omega
  refine integral_extDeriv_eq_zero_of_tangential o (WedgeAlgebra.isSmoothForm_wedgeForms
    (isSmoothForm_of_forall_contDiffWithinAt fun x => (hα x (mem_univ x)).1)
    (isSmoothForm_of_forall_contDiffWithinAt fun x => (hβ x (mem_univ x)).1)) fun x hx v hv => ?_
  refine wedgeAt_eq_zero_of_mem (E := EuclideanSpace ℝ (Fin (p + q + 1)))
    (S := {u | u 0 = 0}) ?_ hv
  rcases hb hx with h | h
  · exact Or.inl ((hα x (mem_univ x)).2 h)
  · exact Or.inr ((hβ x (mem_univ x)).2 h)

/-- The closed box with the given sides, cut by the half-space. -/
def closedHalfBox (l r : Fin (k + 1) → ℝ) : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
  {z | ∀ i, z i ∈ Icc (l i) (r i)} ∩ range (𝓡∂ (k + 1))

/-- A closed box is compact. -/
theorem isCompact_closedHalfBox (l r : Fin (k + 1) → ℝ) : IsCompact (closedHalfBox l r) := by
  refine IsCompact.inter_right ?_ (𝓡∂ (k + 1)).isClosed_range
  have : {z : EuclideanSpace ℝ (Fin (k + 1)) | ∀ i, z i ∈ Icc (l i) (r i)} =
      EuclideanSpace.equiv (Fin (k + 1)) ℝ ⁻¹' Set.pi univ fun i => Icc (l i) (r i) := by
    ext z
    simp [Pi.le_def, forall_and]
  rw [this]
  exact (EuclideanSpace.equiv (Fin (k + 1)) ℝ).toHomeomorph.isCompact_preimage.2
    (isCompact_univ_pi fun i => isCompact_Icc)

/-- An open box around a closed one fits in any given open set which contains the latter. -/
theorem exists_openBox_between {l r : Fin (k + 1) → ℝ} (hne : (closedHalfBox l r).Nonempty)
    {G : Set (EuclideanSpace ℝ (Fin (k + 1)))} (hG : IsOpen G) (hsub : closedHalfBox l r ⊆ G) :
    ∃ a b : Fin (k + 1) → ℝ, (∀ i, a i < b i) ∧ closedHalfBox l r ⊆ openBox a b ∧
      openBox a b ∩ range (𝓡∂ (k + 1)) ⊆ G := by
  obtain ⟨z₀, hz₀, hz₀r⟩ := hne
  have hrange : ∀ z : EuclideanSpace ℝ (Fin (k + 1)),
      z ∈ range (𝓡∂ (k + 1)) ↔ 0 ≤ z 0 := fun z => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    rfl
  set l' := Function.update l 0 (max (l 0) 0)
  set φ := EuclideanSpace.equiv (Fin (k + 1)) ℝ
  have hl' : ∀ i, l i ≤ l' i := fun i => by
    rcases eq_or_ne i 0 with rfl | h <;> simp [l', *]
  have hlr : ∀ i, l' i ≤ r i := fun i => by
    rcases eq_or_ne i 0 with rfl | h
    · simpa [l'] using ⟨(hz₀ 0).1.trans (hz₀ 0).2, ((hrange z₀).1 hz₀r).trans (hz₀ 0).2⟩
    · simpa [l', h] using (hz₀ i).1.trans (hz₀ i).2
  have hpi : ∀ w ∈ Set.pi univ fun i => Icc (l' i) (r i), φ.symm w ∈ closedHalfBox l r :=
    fun w hw => ⟨fun i => ⟨(hl' i).trans (hw i trivial).1, (hw i trivial).2⟩,
      (hrange _).2 (le_trans (by simp [l']) (hw 0 trivial).1)⟩
  obtain ⟨δ, hδ, hδG⟩ := (isCompact_univ_pi fun i => isCompact_Icc (a := l' i) (b := r i))
    |>.exists_thickening_subset_open (hG.preimage φ.symm.continuous) fun w hw => hsub (hpi w hw)
  refine ⟨fun i => l' i - δ, fun i => r i + δ, fun i => by linarith [hlr i], fun z hz i => ?_,
    fun z hz => ?_⟩
  · have h1 : l' i ≤ z i := by
      rcases eq_or_ne i 0 with rfl | h
      · simpa [l'] using ⟨(hz.1 0).1, (hrange z).1 hz.2⟩
      · simpa [l', h] using (hz.1 i).1
    exact ⟨by linarith, by linarith [(hz.1 i).2]⟩
  · set w : Fin (k + 1) → ℝ := fun i => max (l' i) (min (r i) (z i))
    have hw : w ∈ Set.pi univ fun i => Icc (l' i) (r i) := fun i _ =>
      ⟨le_max_left _ _, max_le (hlr i) (min_le_left _ _)⟩
    have hd : dist (φ z) w < δ := (dist_pi_lt_iff hδ).2 fun i => by
      show |z i - w i| < δ
      have h1 := (hz.1 i).1
      have h2 := (hz.1 i).2
      rw [abs_lt]
      rcases le_total (r i) (z i) with h | h
      · rw [show w i = r i by simp [w, h, hlr i]]
        constructor <;> linarith
      · rcases le_total (l' i) (z i) with h' | h'
        · rw [show w i = z i by simp [w, h, h']]
          constructor <;> linarith
        · rw [show w i = l' i by simp [w, h, h']]
          constructor <;> linarith
    have := hδG (Metric.mem_thickening_iff.2 ⟨w, hw, hd⟩)
    simpa using this

variable {o}

/-- Near an interior point of an open set there is a closed form with compact support in it,
satisfying any tangential condition, with non-zero integral. -/
theorem exists_compactCocycle_integral_ne_zero {V : Set M} (hV : IsOpen V) {R : Set M}
    (hRb : R ⊆ (𝓡∂ (k + 1)).boundary M) {x : M} (hx : x ∈ V)
    (hxi : (𝓡∂ (k + 1)).IsInteriorPoint x) :
    ∃ θ ∈ compactCocyclesIn (I := 𝓡∂ (k + 1)) (tangentialZero R) V (k + 1),
      integral (𝓡∂ (k + 1)) o θ ≠ 0 := by
  obtain ⟨θ, K, hθ, hK, hKV, hKi, h0, hne⟩ := exists_integral_ne_zero o
    finrank_euclideanSpace_fin.symm hV hx (mem_interior_target (mem_extChartAt_source x)
      ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (I := 𝓡∂ (k + 1)) x).1 hxi))
  have hs : θ ∈ smoothFormsOn (tangentialZero R) univ (k + 1) := fun y _ => by
    refine ⟨hθ.contDiffWithinAt y, fun hyR v _ => ?_⟩
    have : y ∉ K := fun h =>
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint y).1 (hKi y h) (hRb hyR)
    rw [h0 y this]
    rfl
  refine ⟨θ, ⟨⟨hs, K, hK, hKV, h0⟩, hs, fun y _ => eq_zero_of_finrank_lt ?_ _⟩, hne⟩
  rw [finrank_euclideanSpace_fin]
  omega

variable (hR₁ : IsClosed R₁) (hR₂ : IsClosed R₂) (hd : Disjoint R₁ R₂)
  (hb : (𝓡∂ (k + 1)).boundary M = R₁ ∪ R₂)

include hR₁ hR₂ hd hb in
open Classical in
/-- The preimage of a closed box of a chart is duality determined. -/
theorem isDualityDetermined_closedHalfBox {c : M} {l r : Fin (k + 1) → ℝ}
    (hsub : closedHalfBox l r ⊆ (extChartAt (𝓡∂ (k + 1)) c).target) :
    IsDualityDetermined o (tangentialZero R₁) (tangentialZero R₂)
      ((extChartAt (𝓡∂ (k + 1)) c).symm '' closedHalfBox l r) := by
  rcases (closedHalfBox l r).eq_empty_or_nonempty with he | hne
  · rw [he, image_empty]
    exact isDualityDetermined_empty
  intro p q hpq U hU hCU
  set e := extChartAt (𝓡∂ (k + 1)) c
  obtain ⟨G, hG, hGsub, hGsup⟩ := exists_isOpen_inter_range (n := k + 1) c hU
  obtain ⟨a, b, hab, hCO, hOG⟩ := exists_openBox_between hne hG fun z hz =>
    hGsup ⟨hsub hz, hCU (mem_image_of_mem _ hz)⟩
  have hOt : openBox a b ∩ range (𝓡∂ (k + 1)) ⊆ e.target := fun z hz =>
    (hGsub ⟨hOG hz, hz.2⟩).1
  set V := e.source ∩ e ⁻¹' openBox a b
  have hV : IsOpen V := (continuousOn_extChartAt c).isOpen_inter_preimage
    (isOpen_extChartAt_source c) (isOpen_openBox a b)
  have hVU : V ⊆ U := fun x hx => by
    have hz : e x ∈ G :=
      hOG ⟨hx.2, extChartAt_target_subset_range c (e.map_source hx.1)⟩
    have := (hGsub ⟨hz, extChartAt_target_subset_range c (e.map_source hx.1)⟩).2
    rwa [mem_preimage, e.left_inv hx.1] at this
  have hCV : e.symm '' closedHalfBox l r ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨e.map_target (hsub hz), ?_⟩
    rw [mem_preimage, e.right_inv (hsub hz)]
    exact hCO hz
  have hb₁ : R₁ ⊆ (𝓡∂ (k + 1)).boundary M := hb ▸ subset_union_left
  have hb₂ : R₂ ⊆ (𝓡∂ (k + 1)).boundary M := hb ▸ subset_union_right
  have ho₁ := eventually_mem_of_boundary_eq_union hR₂ hd hb
  have ho₂ := eventually_mem_of_boundary_eq_union hR₁ hd.symm (hb.trans (union_comm _ _))
  have hdim : p + q = k + 1 := by rw [hpq, finrank_euclideanSpace_fin]
  -- an interior point of the box
  obtain ⟨x₀, hx₀, hx₀i⟩ : ∃ x ∈ V, (𝓡∂ (k + 1)).IsInteriorPoint x := by
    obtain ⟨z, hz⟩ := hne
    set z' := z + (min 1 ((b 0 - z 0) / 2)) •
      EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) with hz'
    have hb0 : z 0 < b 0 := (hCO hz 0).2
    have hz0 : 0 ≤ z 0 := by
      have := hz.2
      rwa [range_modelWithCornersEuclideanHalfSpace] at this
    have hmin : 0 < min 1 ((b 0 - z 0) / 2) := lt_min one_pos (by linarith)
    have hmin' : min 1 ((b 0 - z 0) / 2) ≤ (b 0 - z 0) / 2 := min_le_right _ _
    have hz'O : z' ∈ openBox a b := fun i => by
      rcases eq_or_ne i 0 with rfl | h
      · have := (hCO hz 0).1
        simp only [hz', PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul,
          mul_one]
        constructor <;> linarith
      · simpa [hz', h] using hCO hz i
    have hz'r : z' ∈ range (𝓡∂ (k + 1)) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      show 0 ≤ z' 0
      simp [hz']
      linarith
    refine ⟨e.symm z', ⟨e.map_target (hOt ⟨hz'O, hz'r⟩), by
      rw [mem_preimage, e.right_inv (hOt ⟨hz'O, hz'r⟩)]; exact hz'O⟩, ?_⟩
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hbd => ?_
    have h := (isBoundaryPoint_iff_extChartAt_apply_zero (e.map_target (hOt ⟨hz'O, hz'r⟩))).1 hbd
    rw [e.right_inv (hOt ⟨hz'O, hz'r⟩)] at h
    simp [hz'] at h
    linarith
  refine ⟨V, hV, hCV, hVU, fun η hη h0 => ?_, fun lam hlam => ?_⟩
  · -- injectivity
    have hη' := cocyclesOn_anti hVU p hη
    cases p with
    | succ l' =>
      exact cocyclesOn_le_coboundariesOn_of_convex hR₁ hb₁ ho₁ (isOpen_openBox a b)
        (convex_openBox a b) hOt l' hη'
    | zero =>
      obtain rfl : q = k + 1 := by omega
      obtain ⟨θ₀, hθ₀, hθ₀i⟩ :=
        exists_compactCocycle_integral_ne_zero (o := o) hV hb₂ hx₀ hx₀i
      have hconst : ∀ x ∈ V, ∀ v, η x v = η x₀ ![] := fun x hx v =>
        apply_eq_apply_of_convex (isOpen_openBox a b) (convex_openBox a b) hOt hη' hx hx₀ v
      obtain ⟨K, hK, hKV, hK0⟩ := hθ₀.1.2
      have h := h0 θ₀ (compactCocyclesIn_mono hVU _ hθ₀)
      rw [pairing_degree_zero (o := o) hpq (t := η x₀ ![]) fun x => by
        by_cases hx : x ∈ K
        · exact Or.inl (hconst x (hKV hx) _)
        · exact Or.inr (hK0 x hx)] at h
      intro x hx
      refine ContinuousAlternatingMap.ext fun v => ?_
      rw [hconst x hx v, (mul_eq_zero.1 h).resolve_right hθ₀i]
      rfl
  · -- surjectivity
    have hvan : (∀ θ ∈ compactCocyclesIn (I := 𝓡∂ (k + 1)) (tangentialZero R₂) V q, lam θ = 0) →
        ∃ η ∈ cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₁) V p,
          ∀ θ ∈ compactCocyclesIn (I := 𝓡∂ (k + 1)) (tangentialZero R₂) V q,
            pairing o η θ = lam θ := fun h => by
      refine ⟨0, Submodule.zero_mem _, fun θ hθ => ?_⟩
      rw [h θ hθ, ← sub_self (0 : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin p]→L[ℝ] ℝ),
        pairing_sub_left (P₁ := tangentialZero R₁) o hpq hV (Submodule.zero_mem _)
          (Submodule.zero_mem _) hθ.1, sub_self]
    cases q with
    | zero =>
      refine hvan fun θ hθ => ?_
      rw [eq_zero_of_mem_compactCocyclesIn_zero hOt hb₂ hab hθ, map_zero]
    | succ m =>
      by_cases hm : m + 1 = k + 1
      swap
      · exact hvan fun θ hθ => hlam θ (compactCoboundariesIn_mono hVU _
          (mem_compactCoboundariesIn_of_lt hOt hb₂ hR₂ ho₂ hab hm hθ))
      by_cases hw : ∃ z ∈ openBox a b ∩ range (𝓡∂ (k + 1)), z 0 = 0 ∧ e.symm z ∉ R₂
      · obtain ⟨z, hz, hz0, hzR⟩ := hw
        exact hvan fun θ hθ => hlam θ (compactCoboundariesIn_mono hVU _
          (mem_compactCoboundariesIn_of_wall hOt hb₂ hR₂ ho₂ hab hz hz0 hzR hθ))
      push Not at hw
      obtain rfl : m = k := by omega
      obtain rfl : p = 0 := by omega
      obtain ⟨θ₀, hθ₀, hθ₀i⟩ :=
        exists_compactCocycle_integral_ne_zero (o := o) hV hb₂ hx₀ hx₀i
      set t := lam θ₀ / integral (𝓡∂ (m + 1)) o θ₀
      set η : (x : M) → TangentSpace (𝓡∂ (m + 1)) x [⋀^Fin 0]→L[ℝ] ℝ :=
        fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ (m + 1)) x) (Fin 0) t
      have hread : ∀ x : M, formInChartB (𝓡∂ (m + 1)) x η = fun _ =>
          ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (m + 1))) (Fin 0) t :=
        fun x => funext fun z => ContinuousAlternatingMap.ext fun v => rfl
      have hη : η ∈ cocyclesOn (I := 𝓡∂ (m + 1)) (tangentialZero R₁) V 0 := by
        refine ⟨fun x hx => ⟨by rw [hread x]; exact contDiffWithinAt_const, fun hxR => ?_⟩,
          fun x _ => ?_⟩
        · have hbd : (𝓡∂ (m + 1)).IsBoundaryPoint x := hb₁ hxR
          have hz0 : (e x) 0 = 0 := (isBoundaryPoint_iff_extChartAt_apply_zero hx.1).1 hbd
          have h := hw (e x) ⟨hx.2, extChartAt_target_subset_range c (e.map_source hx.1)⟩ hz0
          rw [e.left_inv hx.1] at h
          exact absurd h (disjoint_left.1 hd hxR)
        · show extDerivWithin (formInChartB (𝓡∂ (m + 1)) x η) _ _ = 0
          rw [hread x, extDerivWithin, fderivWithin_fun_const]
          exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ _ ℝ)
      refine ⟨η, hη, fun θ hθ => ?_⟩
      have hne : θ₀ ∉ compactCoboundariesIn (I := 𝓡∂ (m + 1)) (tangentialZero R₂) V (m + 1) :=
        fun ⟨β, hβ, hβd⟩ => hθ₀i <| by
          rw [show θ₀ = Manifold.extDeriv (𝓡∂ (m + 1)) β from (funext hβd).symm]
          refine integral_extDeriv_eq_zero_of_tangential o
            (isSmoothForm_of_forall_contDiffWithinAt fun x => (hβ.1 x (mem_univ x)).1)
            fun x hxb v hv => ?_
          obtain ⟨K, -, hKV, hβ0⟩ := hβ.2
          by_cases hx : x ∈ K
          · have hxV := hKV hx
            have hz0 : (e x) 0 = 0 :=
              (isBoundaryPoint_iff_extChartAt_apply_zero hxV.1).1 hxb
            have h := hw (e x)
              ⟨hxV.2, extChartAt_target_subset_range c (e.map_source hxV.1)⟩ hz0
            rw [e.left_inv hxV.1] at h
            exact (hβ.1 x (mem_univ x)).2 h v hv
          · rw [hβ0 x hx]
            rfl
      obtain ⟨s, hs⟩ :=
        exists_smul_sub_mem_compactCoboundariesIn hOt hb₂ hR₂ ho₂ hab hθ hθ₀ hne
      have h1 := hlam _ (compactCoboundariesIn_mono hVU _ hs)
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h1
      have h2 := pairing_coboundary_eq_zero (isStokesPair_tangentialZero o hb.subset) hpq hV hη hs
      have h3 : pairing o η ((θ - s • θ₀) + s • θ₀) =
          pairing o η (θ - s • θ₀) + pairing o η (s • θ₀) :=
        pairing_add_right o hpq hV hη.1 (Submodule.sub_mem _ hθ.1 (Submodule.smul_mem _ s hθ₀.1))
          (Submodule.smul_mem _ s hθ₀.1)
      rw [sub_add_cancel, h2, zero_add, pairing_smul_right o hpq,
        pairing_degree_zero (o := o) hpq (θ := θ₀) (t := t) fun x => Or.inl rfl] at h3
      rw [h3, h1, smul_eq_mul, div_mul_cancel₀ _ hθ₀i]

omit [IsManifold (𝓡∂ (k + 1)) ∞ M] in
/-- A property of compact sets which holds for the empty set and the preimages of closed boxes
cut by the half-space, passes to sets with such sets arbitrarily close above them and holds for a
union as soon as it does for the two sets and their intersection, holds for all compact sets. -/
theorem compact_induction_halfBox {Q : Set M → Prop} (h0 : Q ∅)
    (hu : ∀ K₁ K₂, IsCompact K₁ → IsCompact K₂ → Q K₁ → Q K₂ → Q (K₁ ∩ K₂) → Q (K₁ ∪ K₂))
    (hbetween : ∀ K, (∀ U, IsOpen U → K ⊆ U → ∃ K', K ⊆ K' ∧ K' ⊆ U ∧ Q K') → Q K)
    (hbox : ∀ (c : M) (l r : Fin (k + 1) → ℝ),
      closedHalfBox l r ⊆ (extChartAt (𝓡∂ (k + 1)) c).target →
        Q ((extChartAt (𝓡∂ (k + 1)) c).symm '' closedHalfBox l r))
    {K : Set M} (hK : IsCompact K) : Q K := by
  have hsource : ∀ {c : M} {K : Set M}, IsCompact K →
      K ⊆ (extChartAt (𝓡∂ (k + 1)) c).source → Q K := by
    intro c K hK hKc
    set e := extChartAt (𝓡∂ (k + 1)) c
    refine hbetween K fun U hU hKU => ?_
    obtain ⟨G, hG, hGsub, hGsup⟩ := exists_isOpen_inter_range (n := k + 1) c hU
    have hsmall : ∀ x ∈ K, ∃ l r : Fin (k + 1) → ℝ, closedHalfBox l r ⊆ G ∧
        ∀ i, l i < e x i ∧ e x i < r i := fun x hx => by
      have hxG : e x ∈ G := hGsup ⟨e.map_source (hKc hx), by
        rw [mem_preimage, e.left_inv (hKc hx)]; exact hKU hx⟩
      set φ := EuclideanSpace.equiv (Fin (k + 1)) ℝ
      obtain ⟨ε, hε, hεG⟩ := Metric.nhds_basis_closedBall.mem_iff.1
        ((hG.preimage φ.symm.continuous).mem_nhds
          (show φ (e x) ∈ φ.symm ⁻¹' G by simpa using hxG))
      refine ⟨fun i => e x i - ε, fun i => e x i + ε, fun z hz => ?_,
        fun i => ⟨by linarith, by linarith⟩⟩
      have hd' : dist (φ z) (φ (e x)) ≤ ε := (dist_pi_le_iff hε.le).2 fun i => by
        show |z i - e x i| ≤ ε
        rw [abs_le]
        constructor <;> linarith [(hz.1 i).1, (hz.1 i).2]
      simpa using hεG (Metric.mem_closedBall.2 hd')
    choose l r hlrG hlr using hsmall
    obtain ⟨s, hs⟩ := hK.elim_nhds_subcover'
      (fun x hx => e.source ∩ e ⁻¹' openBox (l x hx) (r x hx)) fun x hx =>
        inter_mem ((isOpen_extChartAt_source c).mem_nhds (hKc hx))
          ((continuousAt_extChartAt' (hKc hx)).preimage_mem_nhds
            ((isOpen_openBox _ _).mem_nhds (hlr x hx)))
    have hsubt : ∀ x (hx : x ∈ K), closedHalfBox (l x hx) (r x hx) ⊆ e.target := fun x hx z hz =>
      (hGsub ⟨hlrG x hx hz, hz.2⟩).1
    refine ⟨⋃ a ∈ s, e.symm '' closedHalfBox (l a.1 a.2) (r a.1 a.2), fun x hx => ?_,
      iUnion₂_subset fun a _ => ?_,
      biUnion_induction h0 hu
        {D | ∃ l r, closedHalfBox l r ⊆ e.target ∧ D = e.symm '' closedHalfBox l r}
        ?_ ?_ ?_ s _ fun a _ => ⟨_, _, hsubt a.1 a.2, rfl⟩⟩
    · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hs hx)
      exact mem_iUnion₂.2 ⟨a, ha, e x, ⟨fun i => ⟨(hxa.2 i).1.le, (hxa.2 i).2.le⟩,
        extChartAt_target_subset_range c (e.map_source hxa.1)⟩, e.left_inv hxa.1⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact (hGsub ⟨hlrG a.1 a.2 hz, hz.2⟩).2
    · rintro _ ⟨l', r', hC, rfl⟩
      exact (isCompact_closedHalfBox l' r').image_of_continuousOn
        ((continuousOn_extChartAt_symm c).mono hC)
    · rintro _ ⟨l₁, r₁, hC, rfl⟩ _ ⟨l₂, r₂, hC', rfl⟩
      have h : closedHalfBox (fun i => max (l₁ i) (l₂ i)) (fun i => min (r₁ i) (r₂ i)) =
          closedHalfBox l₁ r₁ ∩ closedHalfBox l₂ r₂ := by
        ext z
        simp only [closedHalfBox, mem_inter_iff, mem_ofPred_eq, mem_Icc, max_le_iff, le_min_iff]
        grind
      exact ⟨_, _, h ▸ inter_subset_left.trans hC, by
        rw [h, e.symm.injOn.image_inter (s := closedHalfBox l₁ r₁)
          (t := closedHalfBox l₂ r₂) hC hC']⟩
    · rintro _ ⟨l', r', hC, rfl⟩
      exact hbox c l' r' hC
  refine hbetween K fun U hU hKU => ?_
  have hnhds : ∀ x ∈ K, ∃ L, IsCompact L ∧ L ∈ 𝓝 x ∧
      L ⊆ (extChartAt (𝓡∂ (k + 1)) x).source ∩ U := fun x hx => by
    obtain ⟨L, hL, hxL, hLs⟩ := exists_compact_subset
      ((isOpen_extChartAt_source (I := 𝓡∂ (k + 1)) x).inter hU) ⟨mem_extChartAt_source x, hKU hx⟩
    exact ⟨L, hL, mem_interior_iff_mem_nhds.1 hxL, hLs⟩
  choose L hLc hLn hLs using hnhds
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover' L hLn
  exact ⟨⋃ a ∈ s, L a.1 a.2, hs, iUnion₂_subset fun a _ => (hLs a.1 a.2).trans inter_subset_right,
    biUnion_induction h0 hu {D | IsCompact D ∧ ∃ c, D ⊆ (extChartAt (𝓡∂ (k + 1)) c).source}
      (fun D hD => hD.1)
      (fun D hD D' hD' => ⟨hD.1.inter hD'.1, hD.2.imp fun _ h => inter_subset_left.trans h⟩)
      (fun D hD => hD.2.elim fun _ h => hsource hD.1 h) s _
      fun a _ => ⟨hLc a.1 a.2, a.1, (hLs a.1 a.2).trans inter_subset_left⟩⟩

include hR₁ hR₂ hd hb in
/-- Every compact subset of a compact oriented manifold with split boundary is duality
determined. -/
theorem isDualityDetermined_of_isCompact_relative {K : Set M} (hK : IsCompact K) :
    IsDualityDetermined o (tangentialZero R₁) (tangentialZero R₂) K :=
  compact_induction_halfBox isDualityDetermined_empty
    (fun _ _ h₁ h₂ a b c => IsDualityDetermined.union (isStokesPair_tangentialZero o hb.subset)
      (isStableUnderExtDeriv_tangentialZero (hb ▸ subset_union_left)
        (eventually_mem_of_boundary_eq_union hR₂ hd hb))
      (isStableUnderExtDeriv_tangentialZero (hb ▸ subset_union_right)
        (eventually_mem_of_boundary_eq_union hR₁ hd.symm (hb.trans (union_comm _ _))))
      h₁ h₂ a b c)
    (fun _ h => isDualityDetermined_of_forall_exists_between h)
    (fun _ _ _ h => isDualityDetermined_closedHalfBox hR₁ hR₂ hd hb h) hK

include hR₁ hR₂ hd hb in
/-- A compact oriented manifold with split boundary is duality determined. -/
theorem isDualityDetermined_univ :
    IsDualityDetermined o (tangentialZero R₁) (tangentialZero R₂) (univ : Set M) :=
  isDualityDetermined_of_isCompact_relative hR₁ hR₂ hd hb isCompact_univ

include hR₁ hR₂ hd hb in
/-- **Poincaré-Lefschetz duality, injectivity.**  A closed form tangentially zero on `R₁` which
pairs to zero with every closed form of complementary degree tangentially zero on `R₂` is the
exterior derivative of a form tangentially zero on `R₁`. -/
theorem mem_coboundariesOn_of_pairing_eq_zero_relative {p q : ℕ} (hdim : p + q = k + 1)
    {η : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hη : η ∈ cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₁) univ p)
    (h0 : ∀ θ ∈ cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₂) univ q, pairing o η θ = 0) :
    η ∈ coboundariesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₁) univ p :=
  mem_coboundariesOn_of_pairing_eq_zero (isDualityDetermined_univ hR₁ hR₂ hd hb)
    (hdim.trans finrank_euclideanSpace_fin.symm) hη h0

include hR₁ hR₂ hd hb in
/-- **Poincaré-Lefschetz duality, surjectivity.**  Every functional on the cohomology relative to
`R₂` is the pairing with a closed form tangentially zero on `R₁`. -/
theorem exists_pairing_eq_relative {p q : ℕ} (hdim : p + q = k + 1)
    (φ : Dual ℝ (cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₂) (univ : Set M) q ⧸
      (coboundariesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₂) univ q).comap
        (cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₂) (univ : Set M) q).subtype)) :
    ∃ η ∈ cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₁) univ p,
      ∀ θ : cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₂) (univ : Set M) q,
        pairing o η θ.1 = φ (Submodule.Quotient.mk θ) := by
  obtain ⟨lam, hlam⟩ := LinearMap.exists_extend (φ ∘ₗ Submodule.mkQ
    ((coboundariesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₂) univ q).comap
      (cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₂) (univ : Set M) q).subtype))
  have hd₂ := isStableUnderExtDeriv_tangentialZero (hb ▸ subset_union_right :
    R₂ ⊆ (𝓡∂ (k + 1)).boundary M)
    (eventually_mem_of_boundary_eq_union hR₁ hd.symm (hb.trans (union_comm _ _)))
  obtain ⟨η, hη, hv⟩ := exists_pairing_eq (isDualityDetermined_univ (o := o) hR₁ hR₂ hd hb)
    (hdim.trans finrank_euclideanSpace_fin.symm) lam fun θ hθ => by
    have hθ' : θ ∈ coboundariesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₂) univ q ∧
        θ ∈ cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₂) univ q := by
      cases q with
      | zero => rw [show θ = 0 from hθ]; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
      | succ m =>
        obtain ⟨β, hβ, hβd⟩ := hθ
        refine ⟨⟨β, hβ.1, fun x _ => hβd x⟩, ?_⟩
        rw [show θ = Manifold.extDeriv (𝓡∂ (k + 1)) β from (funext hβd).symm]
        exact (extDeriv_mem_compactCocyclesIn hd₂ hβ).2
    refine (LinearMap.congr_fun hlam ⟨θ, hθ'.2⟩).trans ?_
    exact (congrArg φ ((Submodule.Quotient.mk_eq_zero _).2 hθ'.1)).trans (map_zero φ)
  exact ⟨η, hη, fun θ => (hv θ.1 θ.2).trans (LinearMap.congr_fun hlam θ)⟩

end Manifold.LocalCohomology
