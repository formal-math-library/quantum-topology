/-
The inertia of a compact four-manifold with boundary by closed two-forms.
-/
import Canon.Lemmas.Bordism.SeamSignature
import Canon.Lemmas.CassonGordon.Twisted.CollarPush
import Canon.Lemmas.Duality.Oriented.RestrictionSpan
import Canon.Lemmas.Manifold.BoundaryClosedModel
import Canon.Lemmas.Manifold.CechDeRham.SupportedForms
import Canon.Lemmas.Manifold.DeRhamPeriods.InteriorForms
import Canon.Lemmas.Manifold.DeRhamPeriods.Naturality
import Canon.Lemmas.Manifold.Integral.TransferEmbedding
import Canon.Lemmas.Manifold.LocalCohomology.PoincareLefschetz
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz

/-!
# Closed two-forms for the signature of a compact four-manifold with boundary

A compact oriented four-manifold `W` with boundary is embedded in a closed one, and the classes of
`H²(W, ∂W; ℝ)` are combinations of restrictions of rational classes with compact support in the
image of the interior.  Closed two-forms for these, pulled back to `W`, vanish near the boundary,
and the integral of the wedge product is diagonal on them with as many positive and negative squares
as the cup form of `W` has.  They span the closed forms tangentially zero on the boundary up to
exact forms.

## Main results

* `Manifold.exists_interiorForms`: the diagonal family.
* `Manifold.exists_closedForms_sigPos_sigNeg`: spaces `P` and `N` of closed two-forms vanishing near
  the boundary, with the integral of the square positive on `P` and negative on `N`, of the
  dimensions `sigPos` and `sigNeg` of the cup form, such that every closed two-form exact near the
  boundary is the sum of a form of `P`, a form of `N` and an exact one.
-/

open Set Module AlgebraicTopology QuadraticForm SingularSubdivision Filter Topology
open CategoryTheory Simplicial
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

open LocalCohomology DeRhamPeriods WedgeAlgebra

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]

omit [T2Space W] [CompactSpace W] in
/-- Smooth forms as the forms with the condition tangentially zero on no part of the boundary. -/
theorem mem_smoothFormsOn_of_isSmoothForm {q : ℕ}
    {a : (x : W) → TangentSpace (𝓡∂ 4) x [⋀^Fin q]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡∂ 4) a) :
    a ∈ smoothFormsOn (I := 𝓡∂ 4) (tangentialZero (∅ : Set W)) univ q := fun x _ =>
  ⟨ha.contDiffWithinAt x, fun h => h.elim⟩

omit [T2Space W] in
/-- Smooth forms as forms with compact support. -/
theorem mem_compactFormsIn_of_isSmoothForm {q : ℕ}
    {a : (x : W) → TangentSpace (𝓡∂ 4) x [⋀^Fin q]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡∂ 4) a) :
    a ∈ compactFormsIn (I := 𝓡∂ 4) (tangentialZero (∅ : Set W)) univ q :=
  ⟨mem_smoothFormsOn_of_isSmoothForm ha, univ, isCompact_univ, subset_rfl,
    fun _ hx => (hx trivial).elim⟩

section Orthogonal

variable (o : Orientation (𝓡∂ 4) W) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {e : ι → (x : W) → TangentSpace (𝓡∂ 4) x [⋀^Fin 2]→L[ℝ] ℝ} {d : ι → ℝ}

/-- The value of the integral of the square on a combination of orthogonal two-forms. -/
theorem integral_wedgeForms_sum (he : ∀ i, IsSmoothForm (𝓡∂ 4) (e i))
    (hd : ∀ i k, integral (𝓡∂ 4) o (wedgeForms (e i) (e k)) = if i = k then d i else 0)
    (c : ι → ℝ) :
    integral (𝓡∂ 4) o (wedgeForms (∑ i, c i • e i) (∑ i, c i • e i)) = ∑ i, c i * c i * d i := by
  let E := compactFormsIn (I := 𝓡∂ 4) (tangentialZero (∅ : Set W)) univ 2
  have hE : ∀ a : E, a.1 ∈ smoothFormsOn (I := 𝓡∂ 4) (tangentialZero (∅ : Set W)) univ 2 :=
    fun a => a.2.1
  have h4 : 2 + 2 = finrank ℝ (EuclideanSpace ℝ (Fin 4)) := finrank_euclideanSpace_fin.symm
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun a b => pairing o a.1 b.1)
    (fun a a' b => pairing_add_left o h4 isOpen_univ (hE a) (hE a') b.2)
    (fun t a b => pairing_smul_left o h4 t a.1 b.1)
    (fun a b b' => pairing_add_right o h4 isOpen_univ (hE a) b.2 b'.2)
    fun t a b => pairing_smul_right o h4 t a.1 b.1
  let e' : ι → E := fun i =>
    ⟨e i, mem_smoothFormsOn_of_isSmoothForm (he i), univ, isCompact_univ, subset_rfl,
      fun x hx => (hx trivial).elim⟩
  have h1 : (∑ i, c i • e' i : E).1 = ∑ i, c i • e i := by
    rw [Submodule.coe_sum]
    rfl
  have h2 : ∀ i k, B (e' i) (e' k) = if i = k then d i else 0 := hd
  rw [← h1]
  refine (show _ = B (∑ i, c i • e' i) (∑ i, c i • e' i) from rfl).trans ?_
  simp [h2, mul_assoc]

/-- Orthogonal two-forms with squares of one sign span a space of that dimension on which the
integral of the square has that sign. -/
theorem finrank_span_of_orthogonal (he : ∀ i, IsSmoothForm (𝓡∂ 4) (e i))
    (hd : ∀ i k, integral (𝓡∂ 4) o (wedgeForms (e i) (e k)) = if i = k then d i else 0)
    {ε : ℝ} (hε : ∀ i, 0 < ε * d i) :
    finrank ℝ (Submodule.span ℝ (range e)) = Fintype.card ι ∧
      ∀ a ∈ Submodule.span ℝ (range e), a ≠ 0 →
        0 < ε * integral (𝓡∂ 4) o (wedgeForms a a) := by
  have hpos : ∀ c : ι → ℝ, c ≠ 0 →
      0 < ε * integral (𝓡∂ 4) o (wedgeForms (∑ i, c i • e i) (∑ i, c i • e i)) := fun c hc => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
    rw [integral_wedgeForms_sum o he hd, Finset.mul_sum]
    refine Finset.sum_pos' (fun k _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · rw [mul_left_comm]
      exact mul_nonneg (mul_self_nonneg _) (hε k).le
    · rw [mul_left_comm]
      exact mul_pos (mul_self_pos.2 hi) (hε i)
  refine ⟨finrank_span_eq_card (Fintype.linearIndependent_iff.2 fun c hc => ?_), fun a ha h0 => ?_⟩
  · by_contra! h
    have h1 := hpos c (Function.ne_iff.2 h)
    have h2 := integral_wedgeForms_sum o he hd 0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_mul] at h2
    rw [hc, h2, mul_zero] at h1
    exact h1.false
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ha
    exact hpos c fun hc => h0 (by simp [hc])

end Orthogonal

/-- **A diagonal family of closed two-forms.**  On a compact oriented four-manifold with boundary
there are finitely many closed two-forms vanishing near the boundary, orthogonal for the integral of
the wedge product, which span the closed two-forms tangentially zero on the boundary up to exact
ones; the positive and negative squares are as many as those of the cup form of
`H²(W, ∂W; ℝ)`. -/
theorem exists_interiorForms [IsManifold (𝓡∂ 4) 1 W] (o : Orientation (𝓡∂ 4) W)
    {z : singularChain W 4} (hz : IsFundamentalCycle o z)
    {Q : QuadraticForm ℝ (relativeCohomology ℝ W ℝ ((𝓡∂ 4).boundary W) 2)}
    (hQ : ∀ φ : relativeCocycles ℝ W ℝ ((𝓡∂ 4).boundary W) 2, Q (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ.1 φ.1) z) :
    ∃ (N : ℕ) (d : Fin N → ℚ)
      (α : Fin N → (x : W) → TangentSpace (𝓡∂ 4) x [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ i, α i ∈ interiorCocycles 4 W 2) ∧
      (∀ i j, integral (𝓡∂ 4) o (wedgeForms (α i) (α j)) = if i = j then (d i : ℝ) else 0) ∧
      (∀ b ∈ cocyclesOn (I := 𝓡∂ 4) (tangentialZero ((𝓡∂ 4).boundary W)) univ 2,
        ∃ (c : Fin N → ℝ) (γ : (x : W) → TangentSpace (𝓡∂ 4) x [⋀^Fin 1]→L[ℝ] ℝ),
          IsSmoothForm (𝓡∂ 4) γ ∧ b = ∑ i, c i • α i + Manifold.extDeriv (𝓡∂ 4) γ) ∧
      sigPos Q = (Finset.univ.filter fun i => 0 < d i).card ∧
      sigNeg Q = (Finset.univ.filter fun i => d i < 0).card := by
  rcases isEmpty_or_nonempty W with hW | hW
  · have : IsEmpty ((TopCat.toSSet.obj (TopCat.of W)) _⦋2⦌) :=
      ⟨fun σ => hW.elim (SingularSimplex.toMap σ (stdSimplex.vertex 0))⟩
    have : Subsingleton (relativeCohomology ℝ W ℝ ((𝓡∂ 4).boundary W) 2) := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact congrArg _ (Subtype.ext (funext fun σ => this.elim σ))
    refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun b _ =>
      ⟨0, 0, isSmoothForm_zero, funext fun x => hW.elim x⟩, ?_, ?_⟩
    · exact Nat.le_zero.1 ((sigPos_le_finrank Q).trans_eq finrank_zero_of_subsingleton)
    · rw [← sigPos_neg]
      exact Nat.le_zero.1 ((sigPos_le_finrank (-Q)).trans_eq finrank_zero_of_subsingleton)
  let S : Set W := (𝓡∂ 4).boundary W
  have hS : IsClosed S :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 4) (M := W) (n := ∞) (by simp)
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) S := BoundaryChart.boundaryChartedSpace 4 W
  obtain ⟨NW, hNW⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 4) W
  obtain ⟨NS, hNS⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 3) S
  obtain ⟨G, hfg, hG, hgen⟩ := exists_fg_relativeCycles (S := S) (m := 1) hNW hNS
  obtain ⟨D, hSD, H, -, hD, h0, h1, h1S, -, -⟩ :=
    Knot.CassonGordon.exists_boundary_deformation (m := 3) W
  obtain ⟨X, _, _, _, _, _, oX, j, hj, hji, hjd⟩ := exists_closed_embedding (m := 3) o
  have : Nonempty X := ⟨j (Classical.arbitrary W)⟩
  have hint : ∀ w ∈ Sᶜ, (𝓡∂ 4).IsInteriorPoint w := fun w hw =>
    (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint w).resolve_right hw
  have hU : IsOpen (j '' Sᶜ) :=
    IsLocalDiffeomorphAt.isOpen_image_of_forall hS.isOpen_compl fun w hw => (hjd w (hint w hw)).1
  have hO : IsOrientation fun (z : singularChain X 4) x => IsLocalCycleAt oX z x :=
    isOrientation_isLocalCycleAt oX finrank_euclideanSpace_fin (by norm_num)
      fun _ => BoundarylessManifold.isInteriorPoint
  let jc : C(W, X) := ⟨j, hj.continuous⟩
  obtain ⟨N, d, a, C, hC, hCU, ha, hd, hspan, hp, hn⟩ := CechDeRham.exists_supportedForms hO hU
  have hzO : ∀ x ∈ jc '' Sᶜ, IsLocalCycleAt oX (singularChainPush 4 jc z) x := by
    rintro _ ⟨w, hw, rfl⟩
    exact IsLocalCycleAt.push finrank_euclideanSpace_fin jc (hint w hw)
      BoundarylessManifold.isInteriorPoint ((hj w).mdifferentiableAt (by simp))
      (hjd w (hint w hw)).2 (fun y hy => hji hy) (hz.2.2 w (hint w hw))
  obtain ⟨hp', hn'⟩ := Oriented.sigPos_eq_sigPos_restrict_classesIn hO (by norm_num) rfl hfg hG
    hgen hS hD hSD H h0 h1 (fun x hx => h1S 1 x hx) jc hji hU hz.2.1 hzO Q fun φ => by
      rw [hQ, cochainCup_eq_cochainCupAux]
  have hcyc : ∀ (Ψ : compactSupportCocycles (jc '' Sᶜ) 2), ∃ q : Fin N → ℚ,
      ∀ z ∈ relCycles (𝓡∂ 4) (∅ : Set W) univ 2,
        (Finsupp.linearCombination ℤ Ψ.1
          (singularChainPush 2 jc ((chainEquiv (TopCat.of W) 2).symm z)) : ℝ) =
            ∑ i, (q i : ℝ) * schainIntegral (𝓡∂ 4) (pullback (𝓡∂ 4) (𝓡 4) j (a i)) z := by
    intro Ψ
    obtain ⟨q, hq⟩ := hspan Ψ.1 Ψ.2
    refine ⟨q, fun z hz => ?_⟩
    have hz' := push_mem_relCycles (J := 𝓡 4) (R' := ∅) hj (mapsTo_empty _ _) hz
    obtain ⟨e, he⟩ := exists_toSChain_eq (relCycles_le_smoothIn hz').1
    have he0 : chainBoundary 1 e = 0 := toSChain_injective (I := 𝓡 4) (by
      rw [← sbdry_toSChain, he, map_zero]
      refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun σ hσ => ?_)
      exact (mem_relCycles.1 hz').2 hσ ⟨stdSimplex.vertex 0, rfl⟩)
    have h := hq e he0
    rw [singularChainPush_symm, ← he, ← chainEquiv_toSingularChain]
    refine ((congrArg (fun c => ((Finsupp.linearCombination ℤ Ψ.1 c : ℚ) : ℝ))
      ((chainEquiv (TopCat.of X) 2).symm_apply_apply _)).trans h).trans
        (Finset.sum_congr rfl fun i _ => ?_)
    rw [← schainIntegral_toSChain, he, schainIntegral_push hj _ (relCycles_le_smoothIn hz).1]
  -- every relative class has the periods of a combination of the forms
  have hmono : ∀ {z}, z ∈ relCycles (𝓡∂ 4) (∅ : Set W) univ 2 → z ∈ relCycles (𝓡∂ 4) S univ 2 :=
    fun hz => mem_relCycles.2 ⟨relCycles_le_smoothIn hz,
      chainsIn_mono (empty_subset _) (mem_relCycles.1 hz).2⟩
  have hper : ∀ ξ ∈ Submodule.span ℝ (range (realRestriction (q := 2) (S := S) jc hji)),
      ∃ c : Fin N → ℝ, ∀ z (hz : z ∈ relCycles (𝓡∂ 4) (∅ : Set W) univ 2),
        relativeCohomology.evalChain ℝ ℝ ((chainEquiv (TopCat.of W) 2).symm z)
          (symm_mem_relativeCycles (hmono hz)) ξ =
            ∑ i, c i * schainIntegral (𝓡∂ 4) (pullback (𝓡∂ 4) (𝓡 4) j (a i)) z := fun ξ hξ => by
    induction hξ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨Ψ, rfl⟩ := hx
      obtain ⟨q, hq⟩ := hcyc Ψ
      refine ⟨fun i => q i, fun z hz => ?_⟩
      refine (relativeCohomology.evalChain_mk (R := ℝ) (A := ℝ) _ _ _).trans ?_
      refine (linearCombination_comp_addMonoidHom _ _ _).trans ?_
      rw [linearCombination_singularCochainMap_eq]
      exact hq z hz
    | zero => exact ⟨0, fun z hz => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨c', hc'⟩ := hy
      exact ⟨c + c', fun z hz => by
        rw [map_add, hc z hz, hc' z hz, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => (add_mul _ _ _).symm⟩
    | smul r x _ hx =>
      obtain ⟨c, hc⟩ := hx
      exact ⟨r • c, fun z hz => by
        rw [map_smul, hc z hz, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm⟩
  refine ⟨N, d, fun i => pullback (𝓡∂ 4) (𝓡 4) j (a i), fun i => ⟨⟨(ha i).1.pullback hj, ?_⟩, ?_⟩,
    fun i k => ?_, fun b hb => ?_, hp'.trans hp, hn'.trans hn⟩
  · rw [extDeriv_pullback (ha i).1 hj, (ha i).2.1]
    rfl
  · have h : S ⊆ j ⁻¹' Cᶜ := fun w hw hwC => by
      obtain ⟨w', hw', h⟩ := hCU hwC
      exact hw' (hji h ▸ hw)
    filter_upwards [(hC.isClosed.isOpen_compl.preimage hj.continuous).mem_nhdsSet.2 h] with w hw
    rw [pullback, (ha i).2.2 _ hw]
    rfl
  · rw [← hd i k, ← pullback_wedgeForms]
    have hw0 : ∀ x ∉ C, wedgeForms (a i) (a k) x = 0 := fun x hx => by
      show wedgeAt (E := EuclideanSpace ℝ (Fin 4)) (a i x) (a k x) = 0
      rw [(ha i).2.2 x hx]
      exact congrFun (wedgeForms_zero_left (a k)) x
    have hC' : IsCompact (j ⁻¹' C) := (hC.isClosed.preimage hj.continuous).isCompact
    refine integral_eq_integral_of_injOn o oX hS.isOpen_compl hC' (fun w hw => ?_) hint
      hj.contMDiffOn hji.injOn (fun w hw => (hjd w (hint w hw)).2)
      (isSmoothForm_wedgeForms (ha i).1 (ha k).1) (fun _ _ => rfl) (fun w hw => ?_) fun x hx => ?_
    · obtain ⟨w', hw', h⟩ := hCU hw
      exact hji h ▸ hw'
    · show (wedgeForms (a i) (a k) (j w)).compContinuousLinearMap _ = 0
      rw [hw0 _ hw]
      rfl
    · refine hw0 x fun hxC => hx ?_
      obtain ⟨w, -, rfl⟩ := hCU hxC
      exact ⟨w, hxC, rfl⟩
  · have hdet₀ := isPeriodDetermined_univ (n := 4) (M := W) (R := ∅) isClosed_empty (empty_subset _)
      fun _ h => h.elim
    obtain ⟨ξ, hξ, -⟩ := (isPeriodDetermined_boundary 4 W).existsUnique_hasPeriods
      (integralVanishesOn_tangentialZero subset_rfl) hb
    obtain ⟨c, hc⟩ := hper ξ (by
      rw [span_range_realRestriction hfg hgen hS hD hSD H h0 h1 (fun x hx => h1S 1 x hx) jc hji hU]
      exact Submodule.mem_top)
    have hα : ∀ i, pullback (𝓡∂ 4) (𝓡 4) j (a i) ∈
        cocyclesOn (I := 𝓡∂ 4) (tangentialZero (∅ : Set W)) univ 2 := fun i =>
      ⟨fun x _ => ⟨((ha i).1.pullback hj).contDiffWithinAt x, fun h => h.elim⟩, fun x _ => by
        rw [extDeriv_pullback (ha i).1 hj, (ha i).2.1]
        rfl⟩
    have hb' : b ∈ cocyclesOn (I := 𝓡∂ 4) (tangentialZero (∅ : Set W)) univ 2 :=
      ⟨fun x hx => ⟨(hb.1 x hx).1, fun h => h.elim⟩, hb.2⟩
    have hvan₀ := integralVanishesOn_tangentialZero (n := 4) (M := W) (empty_subset _)
    have h : (⟨b, hb'⟩ : cocyclesOn (I := 𝓡∂ 4) (tangentialZero (∅ : Set W)) univ 2) -
        ∑ i, c i • ⟨_, hα i⟩ ∈ LinearMap.ker (hdet₀.periodClass hvan₀ 2) := by
      refine LinearMap.mem_ker.2 (hdet₀.eq_zero_of_hasPeriods_zero fun z hz => ?_)
      simp only [map_sub, map_sum, map_smul, schainIntegral_zero, smul_eq_mul,
        hdet₀.hasPeriods_periodClass hvan₀ _ z hz]
      rw [← hc z hz, hξ z (hmono hz), sub_self]
    rw [hdet₀.ker_periodClass hvan₀] at h
    obtain ⟨γ, hγ, h⟩ := h
    refine ⟨c, γ, isSmoothForm_of_forall_contDiffWithinAt fun x => (hγ x trivial).1, ?_⟩
    funext x
    rw [Pi.add_apply, h x trivial]
    simp

/-- **The inertia of a compact four-manifold with boundary by closed two-forms.**  There are spaces
`P` and `N` of closed two-forms vanishing near the boundary, of the dimensions of the positive and
the negative squares of the cup form, on which the integral of the square is positive and negative,
and every closed two-form which is exact near the boundary is a sum `a + b + dγ` with `a ∈ P` and
`b ∈ N`. -/
theorem exists_closedForms_sigPos_sigNeg [IsManifold (𝓡∂ 4) 1 W] (o : Orientation (𝓡∂ 4) W)
    {z : singularChain W 4} (hz : IsFundamentalCycle o z)
    {Q : QuadraticForm ℝ (relativeCohomology ℝ W ℝ ((𝓡∂ 4).boundary W) 2)}
    (hQ : ∀ φ : relativeCocycles ℝ W ℝ ((𝓡∂ 4).boundary W) 2, Q (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ.1 φ.1) z) :
    ∃ P N : Submodule ℝ ((x : W) → TangentSpace (𝓡∂ 4) x [⋀^Fin 2]→L[ℝ] ℝ),
      FiniteDimensional ℝ P ∧ FiniteDimensional ℝ N ∧ finrank ℝ P = sigPos Q ∧
      finrank ℝ N = sigNeg Q ∧
      (∀ a ∈ P ⊔ N, IsSmoothForm (𝓡∂ 4) a ∧ Manifold.extDeriv (𝓡∂ 4) a = 0 ∧
        ∀ᶠ x in 𝓝ˢ ((𝓡∂ 4).boundary W), a x = 0) ∧
      (∀ a ∈ P, a ≠ 0 → 0 < integral (𝓡∂ 4) o (wedgeForms a a)) ∧
      (∀ b ∈ N, b ≠ 0 → integral (𝓡∂ 4) o (wedgeForms b b) < 0) ∧
      ∀ θ β, IsSmoothForm (𝓡∂ 4) θ → Manifold.extDeriv (𝓡∂ 4) θ = 0 → IsSmoothForm (𝓡∂ 4) β →
        (∀ᶠ x in 𝓝ˢ ((𝓡∂ 4).boundary W), θ x = Manifold.extDeriv (𝓡∂ 4) β x) →
        ∃ a ∈ P, ∃ b ∈ N, ∃ γ, IsSmoothForm (𝓡∂ 4) γ ∧
          θ = a + b + Manifold.extDeriv (𝓡∂ 4) γ := by
  classical
  obtain ⟨n, d, α, hα, hd, hspan, hp, hn⟩ := exists_interiorForms o hz hQ
  have hval : ∀ (S : Set (Fin n)) (i k : S), integral (𝓡∂ 4) o (wedgeForms (α i) (α k)) =
      if i = k then (d i : ℝ) else 0 := fun S i k => by simp [hd, Subtype.ext_iff]
  obtain ⟨hP, hPp⟩ := finrank_span_of_orthogonal o (e := fun i : {i | 0 < d i} => α i) (ε := 1)
    (fun i => (hα i).1.1) (hval _) fun i => by rw [one_mul]; exact Rat.cast_pos.2 i.2
  obtain ⟨hN, hNn⟩ := finrank_span_of_orthogonal o (e := fun i : {i | d i < 0} => α i) (ε := -1)
    (fun i => (hα i).1.1) (hval _) fun i => by
      rw [neg_one_mul, neg_pos]
      exact Rat.cast_lt_zero.2 i.2
  set P := Submodule.span ℝ (range fun i : {i | 0 < d i} => α i)
  set N := Submodule.span ℝ (range fun i : {i | d i < 0} => α i)
  have hle : P ⊔ N ≤ interiorCocycles 4 W 2 := sup_le
    (Submodule.span_le.2 (range_subset_iff.2 fun i => hα i))
    (Submodule.span_le.2 (range_subset_iff.2 fun i => hα i))
  let Ex := coboundariesOn (I := 𝓡∂ 4) (tangentialZero (∅ : Set W)) univ 2
  have hEx : ∀ {γ}, IsSmoothForm (𝓡∂ 4) γ → Manifold.extDeriv (𝓡∂ 4) γ ∈ Ex := fun {γ} hγ =>
    ⟨γ, mem_smoothFormsOn_of_isSmoothForm hγ, fun _ _ => rfl⟩
  -- a form with the square zero is exact
  have h0 : ∀ i, d i = 0 → α i ∈ Ex := fun i hi => by
    refine mem_coboundariesOn_of_pairing_eq_zero_relative (o := o) (q := 2) isClosed_empty
      (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 4) (M := W) (n := ∞) (by simp))
      (empty_disjoint _) (empty_union _).symm rfl
      ⟨mem_smoothFormsOn_of_isSmoothForm (hα i).1.1, fun x _ => congrFun (hα i).1.2 x⟩
      fun θ hθ => ?_
    obtain ⟨c, γ, hγ, rfl⟩ := hspan θ hθ
    have h4 : 2 + 2 = finrank ℝ (EuclideanSpace ℝ (Fin 4)) := finrank_euclideanSpace_fin.symm
    have hη := interiorCocycles_le 4 W 2 (hα i)
    obtain ⟨B, hB⟩ := exists_pairingMap (P₂ := tangentialZero (∅ : Set W)) (q := 2) o h4 isOpen_univ
      hη.1
    let e : Fin n → compactFormsIn (I := 𝓡∂ 4) (tangentialZero (∅ : Set W)) univ 2 := fun k =>
      ⟨α k, mem_compactFormsIn_of_isSmoothForm (hα k).1.1⟩
    have h1 := hB (∑ k, c k • e k + ⟨_, mem_compactFormsIn_of_isSmoothForm hγ.extDeriv⟩)
    have h2 := pairing_coboundary_eq_zero (isStokesPair_tangentialZero o (R₂ := ∅) (by simp)) h4
      isOpen_univ hη (θ := Manifold.extDeriv (𝓡∂ 4) γ)
      ⟨γ, mem_compactFormsIn_of_isSmoothForm hγ, fun _ => rfl⟩
    rw [map_add, map_sum, hB ⟨_, _⟩, h2, add_zero, Finset.sum_eq_zero fun k _ => ?_] at h1
    · rw [Submodule.coe_add, Submodule.coe_sum] at h1
      exact h1.symm
    · rw [map_smul, hB, show pairing o (α i) (e k).1 = _ from hd i k, hi, Rat.cast_zero, ite_self,
        smul_zero]
  have hall : ∀ i, α i ∈ P ⊔ N ⊔ Ex := fun i => by
    rcases lt_trichotomy (d i) 0 with h | h | h
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨⟨i, h⟩, rfl⟩))
    · exact Submodule.mem_sup_right (h0 i h)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨⟨i, h⟩, rfl⟩))
  refine ⟨P, N, FiniteDimensional.span_of_finite ℝ (finite_range _),
    FiniteDimensional.span_of_finite ℝ (finite_range _), ?_, ?_,
    fun a ha => ⟨(hle ha).1.1, (hle ha).1.2, (hle ha).2⟩, fun a ha h => ?_, fun a ha h => ?_,
    fun θ β hθ hd hβ hθβ => ?_⟩
  · rw [hP, hp]
    exact Fintype.card_subtype _
  · rw [hN, hn]
    exact Fintype.card_subtype _
  · simpa using hPp a ha h
  · simpa using hNn a ha h
  · obtain ⟨c, γ, hγ, h⟩ := hspan _ (interiorCocycles_le 4 W 2
      (sub_extDeriv_mem_interiorCocycles hθ hd hβ hθβ))
    have h1 : θ ∈ P ⊔ N ⊔ Ex := by
      rw [← sub_add_cancel θ (Manifold.extDeriv (𝓡∂ 4) β), h]
      exact add_mem (add_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (hall i))
        (Submodule.mem_sup_right (hEx hγ))) (Submodule.mem_sup_right (hEx hβ))
    obtain ⟨_, hab, _, ⟨δ, hδ, hδ'⟩, rfl⟩ := Submodule.mem_sup.1 h1
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hab
    refine ⟨a, ha, b, hb, δ, isSmoothForm_of_forall_contDiffWithinAt fun x => (hδ x trivial).1, ?_⟩
    rw [show Manifold.extDeriv (𝓡∂ 4) δ = _ from funext fun x => hδ' x trivial]

end Manifold
