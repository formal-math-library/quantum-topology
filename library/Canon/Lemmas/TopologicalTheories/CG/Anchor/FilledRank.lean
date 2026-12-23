/-
The twisted rank of the complement in a glued manifold, from the spans of the two sides.
-/
import Canon.Lemmas.CassonGordon.Bordism.TorsionTarget
import Canon.Lemmas.TopologicalTheories.CG.Anchor.FilledCover
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.CompactComplement
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.TwistedRank
import Canon.Lemmas.TopologicalTheories.CG.Seam.Pieces
import Canon.Lemmas.TopologicalTheories.CG.Seam.SeamShrink

/-!
# The rank over a filled manifold

Two pieces are glued along a seam `N` and a closed set `S` inside the first is removed.  If
polynomials move the second homology of the infinite cyclic covers of the open pieces into the
spans of the translates of `b` and of `d` classes and the degree detects the first homology of
`N` rationally, any `b + d + 1` twisted classes of degree two of the complement are dependent:
the complement is covered by the two pieces thickened along a collar which misses `S`.

## Main results

* `FarTopology.CG.exists_kill_of_isEmbedding`: the polynomial over an embedded closed manifold.
* `FarTopology.CG.exists_dependent_twistedHomology_glued`: the rank.
-/

open CategoryTheory AlgebraicTopology SingularSimplex CyclicCovering CassonGordon Set Function
  Topology
open Knot.CassonGordon (IsCocycleCover linearCombination_increase_eq_zero)
open FarTopology.CG.Anchor (TwistedHomology)
open scoped Polynomial LaurentPolynomial unitInterval

noncomputable section

namespace FarTopology.CG

section Push

variable {M X : Type} [TopologicalSpace M] [TopologicalSpace X] (S : Rho.Seam X M)

/-- A point of the collar is in the thickened first piece above the level `-1`. -/
theorem collar_mem_nhdA_iff (s : ℝ) (y : M) : S.collar (s, y) ∈ S.nhdA ↔ -1 < s := by
  constructor
  · rintro (h | ⟨⟨s', y'⟩, ⟨hs', -⟩, h⟩)
    · linarith [(S.mem_A s y).1 h]
    · cases S.isOpenEmbedding.injective h
      exact hs'
  · exact fun h => Or.inr ⟨(s, y), ⟨h, trivial⟩, rfl⟩

/-- A point of the collar is in the thickened second piece below the level `1`. -/
theorem collar_mem_nhdB_iff (s : ℝ) (y : M) : S.collar (s, y) ∈ S.nhdB ↔ s < 1 := by
  constructor
  · rintro (h | ⟨⟨s', y'⟩, ⟨hs', -⟩, h⟩)
    · linarith [(S.mem_B s y).1 h]
    · cases S.isOpenEmbedding.injective h
      exact hs'
  · exact fun h => Or.inr ⟨(s, y), ⟨h, trivial⟩, rfl⟩

variable [T2Space X] [CompactSpace M] {g : ℝ → ℝ} (hg : Continuous g)
  (hg2 : ∀ s, 2 ≤ |s| → g s = s)

include hg hg2

/-- A change of the collar parameter off a set `T` restricts to a deformation of a subset of the
complement of `T` which it keeps. -/
theorem exists_push_restrict {T : Set X} (hT : Disjoint (range S.collar) T) {U₀ V₀ : Set X}
    (hkeep : ∀ (t : I) (s : ℝ) (y : M), S.collar (s, y) ∈ V₀ →
      S.collar (s + (t : ℝ) * (g s - s), y) ∈ V₀)
    (hend : ∀ (s : ℝ) (y : M), S.collar (s, y) ∈ V₀ → S.collar (g s, y) ∈ U₀)
    (hoff : ∀ x ∈ V₀, x ∉ range S.collar → x ∈ U₀) :
    let V : Set ↥(univ : Set ↥Tᶜ) := Subtype.val ⁻¹' (Subtype.val ⁻¹' V₀)
    ∃ R : C(I × V, V), (∀ v, R (0, v) = v) ∧ ∀ v, ((R (1, v)).1.1 : X) ∈ U₀ := by
  intro V
  let φ : C(ℝ × X, X) := S.push g hg hg2
  have hclamp : ∀ t : I, max 0 (min (t : ℝ) 1) = t := fun t => by
    rw [min_eq_left t.2.2, max_eq_right t.2.1]
  have hφ : ∀ (t : I) (x : X), x ∈ V₀ → x ∉ T → φ ((t : ℝ), x) ∈ V₀ ∧ φ ((t : ℝ), x) ∉ T := by
    intro t x hx hxT
    by_cases hc : x ∈ range S.collar
    · obtain ⟨⟨s, y⟩, rfl⟩ := hc
      have h : φ ((t : ℝ), S.collar (s, y)) = S.collar (s + (t : ℝ) * (g s - s), y) :=
        (S.pushFun_collar g t s y).trans (by rw [hclamp])
      rw [h]
      exact ⟨hkeep t s y hx, disjoint_left.1 hT (mem_range_self _)⟩
    · rw [show φ ((t : ℝ), x) = x from S.pushFun_of_notMem g t hc]
      exact ⟨hx, hxT⟩
  refine ⟨⟨fun q => ⟨⟨⟨φ ((q.1 : ℝ), q.2.1.1.1), (hφ q.1 _ q.2.2 q.2.1.1.2).2⟩, trivial⟩,
    (hφ q.1 _ q.2.2 q.2.1.1.2).1⟩, by fun_prop⟩, fun v => ?_, fun v => ?_⟩
  · exact Subtype.ext (Subtype.ext (Subtype.ext (S.push_zero hg hg2 _)))
  · show φ (((1 : I) : ℝ), v.1.1.1) ∈ U₀
    by_cases hc : v.1.1.1 ∈ range S.collar
    · obtain ⟨⟨s, y⟩, hsy⟩ := hc
      rw [← hsy, show φ (((1 : I) : ℝ), S.collar (s, y)) = S.collar (g s, y) from
        S.push_one_collar hg hg2 s y]
      exact hend s y (hsy ▸ v.2)
    · rw [show φ (((1 : I) : ℝ), v.1.1.1) = v.1.1.1 from S.pushFun_of_notMem g _ hc]
      exact hoff _ v.2 hc

end Push

/-- **The polynomial over an embedded closed three-manifold.**  If the cycles which lift to
cycles of the covering are torsion, a polynomial not zero at `1` kills the first homology of the
covering over the manifold. -/
theorem exists_kill_of_isEmbedding {N Y E₁ : Type} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [TopologicalSpace Y]
    [TopologicalSpace E₁] [AddAction ℤ E₁] {p₁ : E₁ → Y} (hp₁ : IsAddQuotientCoveringMap p₁ ℤ)
    {m : C(N, Y)} (hm : IsEmbedding m)
    (h₁ : ∀ c : singularChain N 1, singularChainBoundary N 1 c = 0 →
      (∃ c' : singularChain E₁ 1, singularChainBoundary E₁ 1 c' = 0 ∧
        singularChainPush 1 (⟨p₁, hp₁.continuous⟩ : C(E₁, Y)) c' = singularChainPush 1 m c) →
      ∃ n : ℤ, n ≠ 0 ∧ ∃ w, n • c = singularChainBoundary N 2 w) :
    ∃ F : ℤ[X], F.eval 1 ≠ 0 ∧
      ∀ x, Polynomial.aeval (shiftOver hp₁ (range m) 1) F x = 0 := by
  classical
  let _ := preimageAction hp₁ (range m)
  have hpN := (isAddQuotientCoveringMap_restrictPreimage hp₁ (range m)).homeomorph_comp
    hm.toHomeomorph.symm
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  let r : N ≃ₜ ↥(∅ : Set N)ᶜ :=
    ((Homeomorph.setCongr (compl_empty (α := N))).trans (Homeomorph.Set.univ N)).symm
  have hfg : ∀ k, (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥(p₁ ⁻¹' range m)))).IsShiftFG
        (shiftHom (deck hpN 1) k) :=
    fun k => isShiftFG_top_of_chartData (n := 3) isClosed_empty r.isCoveringMap
      (fun y => (subsingleton_singleton.preimage r.injective).finite) hpN (fun x =>
      Or.inl ⟨chartAt (EuclideanSpace ℝ (Fin 3)) x, {univ}, mem_chart_source _ x,
        fun O hO => by rw [Finset.mem_singleton.1 hO]; exact ⟨isOpen_univ, convex_univ⟩,
        image_source_inter_eq_of_disjoint _ (fun y _ => by simp) (disjoint_empty _)⟩) k
  obtain ⟨F, hF, hF'⟩ := exists_kill_of_isTorsion_proj hpN hfg fun x => by
    obtain ⟨z, rfl⟩ := classHom_surjective 0 x
    have hz : chainPush (proj hpN) 1 z.1 ∈ (chainD N 0).ker :=
      chainPush_mem_ker _ (AddMonoidHom.mem_ker.1 z.2)
    have hzb : singularChainBoundary ↥(p₁ ⁻¹' range m) 1 (finiteChain _ 1 z.1) = 0 := by
      rw [singularChainBoundary_finiteChain, AddMonoidHom.mem_ker.1 z.2, map_zero]
    let incl : C(↥(p₁ ⁻¹' range m), E₁) := ⟨Subtype.val, continuous_subtype_val⟩
    obtain ⟨n, hn, w, hw⟩ := h₁ (finiteChain N 1 (chainPush (proj hpN) 1 z.1))
      (by rw [singularChainBoundary_finiteChain, AddMonoidHom.mem_ker.1 hz, map_zero])
      ⟨singularChainPush 1 incl (finiteChain _ 1 z.1), by
        rw [singularChainBoundary_singularChainPush, hzb, map_zero], by
        rw [← singularChainPush_finiteChain, ← singularChainPush_comp, ← singularChainPush_comp]
        congr 2
        ext e
        exact (congrArg Subtype.val (hm.toHomeomorph.apply_symm_apply
          ((range m).restrictPreimage p₁ e))).symm⟩
    refine ⟨n, hn, ?_⟩
    rw [classHom_chainPush (proj hpN) 0 z hz, ← map_zsmul]
    refine classHom_eq_zero_of_chainD_eq (w := (singularChainLinearEquivFinsupp ℤ N 2).symm w) ?_
    apply (singularChainLinearEquivFinsupp ℤ N 1).injective
    show finiteChain N 1 (chainD N 1 _) = finiteChain N 1 (n • chainPush (proj hpN) 1 z.1)
    rw [← singularChainBoundary_finiteChain, map_zsmul, hw]
    exact congrArg _ ((singularChainLinearEquivFinsupp ℤ N 2).apply_symm_apply w)
  exact ⟨F, hF, hF'⟩

variable {N P C X E EP E₁ : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [TopologicalSpace P] [TopologicalSpace C]
  [TopologicalSpace X] [T2Space X] [TopologicalSpace E] [AddAction ℤ E] [TopologicalSpace EP]
  [AddAction ℤ EP] [TopologicalSpace E₁] [AddAction ℤ E₁] {iP : C(N, P)} {iC : C(N, C)}

/-- **The rank over a filled manifold.** -/
theorem exists_dependent_twistedHomology_glued (G : Rho.Glued iP iC X) {S : Set P}
    (hS : IsClosed S) (hSd : Disjoint S (range iP)) {aC : singularCochain C ℤ 1}
    {p : C(E, ↥(range iC)ᶜ)} (hp : IsAddQuotientCoveringMap p ℤ) {bE : E → ℤ}
    (hbE : IsCocycleCover
      (fun e => aC (singularSimplexMap 1 (subsetInclusion (range iC)ᶜ) e)) p bE)
    (hbEt : ∀ (j : ℤ) (e : E), bE (j +ᵥ e) = j + bE e) {aP : singularCochain ↥Sᶜ ℤ 1}
    {j : C(↥(range iP ∪ S)ᶜ, ↥Sᶜ)} (hj : ∀ x, (j x : P) = x)
    {q : C(EP, ↥(range iP ∪ S)ᶜ)} (hq : IsAddQuotientCoveringMap q ℤ) {bP : EP → ℤ}
    (hbP : IsCocycleCover (fun e => aP (singularSimplexMap 1 j e)) q bP)
    (hbPt : ∀ (j : ℤ) (e : EP), bP (j +ᵥ e) = j + bP e)
    {b d : ℕ} {FC FP : ℤ[X]} (hFC : FC ≠ 0) (hFP : FP ≠ 0)
    {cC : Fin b → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of E)}
    (hcC : ∀ x, Polynomial.aeval (shiftHom (deck hp 1) 2) FC x ∈ translateSpan hp cC)
    {cP : Fin d → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of EP)}
    (hcP : ∀ x, Polynomial.aeval (shiftHom (deck hq 1) 2) FP x ∈ translateSpan hq cP)
    (hN : ∀ c : singularChain N 1, singularChainBoundary N 1 c = 0 →
      Finsupp.linearCombination ℤ aC (singularChainPush 1 iC c) = 0 →
      ∃ n : ℤ, n ≠ 0 ∧ ∃ w, n • c = singularChainBoundary N 2 w)
    {a : singularCochain ↥(G.eA '' S)ᶜ (ZMod 1 × ℤ) 1}
    {p₁ : E₁ → ↥(univ : Set ↥(G.eA '' S)ᶜ)} (hp₁ : IsAddQuotientCoveringMap p₁ ℤ)
    {f : E₁ → ZMod 1 × ℤ} (hf : IsCocycleCover a (coverProj hp₁) f)
    (hft : ∀ (j : ℤ) (e : E₁), f (j +ᵥ e) = (0, j) + f e)
    {jP : C(↥Sᶜ, ↥(G.eA '' S)ᶜ)} (hjP : ∀ x, (jP x : X) = G.eA x)
    {jC : C(C, ↥(G.eA '' S)ᶜ)} (hjC : ∀ x, (jC x : X) = G.eB x) (kP : ↥Sᶜ → ℤ) (kC : C → ℤ)
    (haP : ∀ e, (a (singularSimplexMap 1 jP e)).2 =
      aP e + (kP (toMap e (stdSimplex.vertex 1)) - kP (toMap e (stdSimplex.vertex 0))))
    (haC : ∀ e, (a (singularSimplexMap 1 jC e)).2 =
      aC e + (kC (toMap e (stdSimplex.vertex 1)) - kC (toMap e (stdSimplex.vertex 0))))
    (v : Fin (b + d + 1) → TwistedHomology a) :
    ∃ r : Fin (b + d + 1) → ℂ[T;T⁻¹], r ≠ 0 ∧ ∑ i, r i • v i = 0 := by
  classical
  let Y := ↥(univ : Set ↥(G.eA '' S)ᶜ)
  have hcl : IsClosed (G.eA '' S) :=
    (⟨G.isEmbedding_eA, G.range_eA ▸ G.seam.isClosed_A⟩ : IsClosedEmbedding G.eA).isClosedMap _ hS
  -- the squeezed collar
  obtain ⟨G', hA', hB', -, -, hT⟩ := exists_glued_disjoint_collar G hcl fun m => by
    rintro ⟨w, hw, he⟩
    refine disjoint_left.1 hSd hw ⟨m, G.isEmbedding_eA.injective ?_⟩
    rw [he, ← ContinuousMap.comp_apply, G.eA_comp]
  have : LocallyPathConnectedSpace X :=
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 4)) X :=
      { atlas := range fun x => (G.exists_chart x).choose
        chartAt := fun x => (G.exists_chart x).choose
        mem_chart_source := fun x => (G.exists_chart x).choose_spec
        chart_mem_atlas := fun x => ⟨x, rfl⟩ }
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) X
  have := hcl.isOpen_compl.locallyPathConnectedSpace
  -- the open pieces
  let eC : C(↥(range iC)ᶜ, ↥(G.eA '' S)ᶜ) := jC.comp (subsetInclusion (range iC)ᶜ)
  let eP : C(↥(range iP ∪ S)ᶜ, ↥(G.eA '' S)ᶜ) := jP.comp j
  have hrC : range eC = Subtype.val ⁻¹' G'.seam.Aᶜ := by
    rw [compl_seamA G', hB']
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w.1, w.2, (hjC w.1).symm⟩
    · rintro ⟨w, hw, hwx⟩
      exact ⟨⟨w, hw⟩, Subtype.ext ((hjC w).trans hwx)⟩
  have hrP : range eP = Subtype.val ⁻¹' G'.seam.Bᶜ := by
    rw [compl_seamB G', hA']
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w.1, fun h => w.2 (Or.inl h), by
        rw [show (eP w : X) = G.eA (j w) from hjP _, hj]⟩
    · rintro ⟨w, hw, hwx⟩
      have hwS : w ∉ S := fun h => x.2 ⟨w, h, hwx⟩
      exact ⟨⟨w, fun h => h.elim hw hwS⟩, Subtype.ext (by
        rw [show (eP ⟨w, _⟩ : X) = G.eA (j ⟨w, _⟩) from hjP _, hj]
        exact hwx)⟩
  have heC : IsOpenEmbedding eC := by
    refine ⟨IsEmbedding.of_comp eC.continuous continuous_subtype_val ?_, ?_⟩
    · rw [show Subtype.val ∘ ⇑eC = G.eB ∘ Subtype.val from funext fun w => hjC w.1]
      exact G.isEmbedding_eB.comp IsEmbedding.subtypeVal
    · rw [hrC]
      exact G'.seam.isClosed_A.isOpen_compl.preimage continuous_subtype_val
  have heP : IsOpenEmbedding eP := by
    refine ⟨IsEmbedding.of_comp eP.continuous continuous_subtype_val ?_, ?_⟩
    · rw [show Subtype.val ∘ ⇑eP = G.eA ∘ Subtype.val from funext fun w =>
        (hjP _).trans (congrArg G.eA (hj w))]
      exact G.isEmbedding_eA.comp IsEmbedding.subtypeVal
    · rw [hrP]
      exact G'.seam.isClosed_B.isOpen_compl.preimage continuous_subtype_val
  have : LocallyPathConnectedSpace ↥(range iC)ᶜ := heC.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace ↥(range iP ∪ S)ᶜ := heP.locallyPathConnectedSpace
  obtain ⟨κC, hκC⟩ : ∃ κ : E ≃ₜ ↥(p₁ ⁻¹' (Subtype.val ⁻¹' (Subtype.val ⁻¹' G'.seam.Aᶜ))),
      ∀ x, (κ ((1 : ℤ) +ᵥ x) : E₁) = (1 : ℤ) +ᵥ (κ x : E₁) := by
    have h := exists_homeomorph_preimage_range hp₁ hf hft hp hbE hbEt heC (fun w => kC w)
      fun e => by
        rw [Knot.CassonGordon.singularSimplexMap_comp, haC]
        simp [toMap_singularSimplexMap, subsetInclusion]
    rwa [hrC] at h
  obtain ⟨κP, hκP⟩ : ∃ κ : EP ≃ₜ ↥(p₁ ⁻¹' (Subtype.val ⁻¹' (Subtype.val ⁻¹' G'.seam.Bᶜ))),
      ∀ x, (κ ((1 : ℤ) +ᵥ x) : E₁) = (1 : ℤ) +ᵥ (κ x : E₁) := by
    have h := exists_homeomorph_preimage_range hp₁ hf hft hq hbP hbPt heP (fun w => kP (j w))
      fun e => by
        rw [Knot.CassonGordon.singularSimplexMap_comp, haP]
        simp [toMap_singularSimplexMap]
    rwa [hrP] at h
  -- the thickened pieces
  let A : Set Y := Subtype.val ⁻¹' (Subtype.val ⁻¹' G'.seam.nhdB)
  let B : Set Y := Subtype.val ⁻¹' (Subtype.val ⁻¹' G'.seam.nhdA)
  let gA : ℝ → ℝ := fun s => min s (max (-1 / 2) (4 * s - 6))
  let gB : ℝ → ℝ := fun s => max s (min (1 / 2) (4 * s + 6))
  have hgA : ∀ s, 2 ≤ |s| → gA s = s := fun s hs => by
    refine min_eq_left ?_
    rcases le_abs.1 hs with h | h
    · exact le_max_of_le_right (by linarith)
    · exact le_max_of_le_left (by linarith)
  have hgB : ∀ s, 2 ≤ |s| → gB s = s := fun s hs => by
    refine max_eq_left ?_
    rcases le_abs.1 hs with h | h
    · exact min_le_of_left_le (by linarith)
    · exact min_le_of_right_le (by linarith)
  obtain ⟨RA, hRA₀, hRA₁⟩ := exists_push_restrict G'.seam (g := gA) (by fun_prop) hgA hT
    (U₀ := G'.seam.Aᶜ) (V₀ := G'.seam.nhdB)
    (fun t s y hs => by
      rw [collar_mem_nhdB_iff] at hs ⊢
      have h : (t : ℝ) * (gA s - s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos t.2.1 (sub_nonpos.2 (min_le_left _ _))
      linarith)
    (fun s y hs h => by
      rw [collar_mem_nhdB_iff] at hs
      have h0 := (G'.seam.mem_A _ y).1 h
      have h1 : max (-1 / 2) (4 * s - 6) = -1 / 2 := max_eq_left (by linarith)
      have h2 : gA s ≤ -1 / 2 := h1 ▸ min_le_right _ _
      linarith)
    (fun x hx hc h => by
      rcases hx with hx | ⟨w, -, hw⟩
      · obtain ⟨y, hy⟩ := G'.seam.inter ⟨h, hx⟩
        exact hc ⟨_, hy⟩
      · exact hc ⟨w, hw⟩)
  obtain ⟨RB, hRB₀, hRB₁⟩ := exists_push_restrict G'.seam (g := gB) (by fun_prop) hgB hT
    (U₀ := G'.seam.Bᶜ) (V₀ := G'.seam.nhdA)
    (fun t s y hs => by
      rw [collar_mem_nhdA_iff] at hs ⊢
      have h : 0 ≤ (t : ℝ) * (gB s - s) :=
        mul_nonneg t.2.1 (sub_nonneg.2 (le_max_left _ _))
      linarith)
    (fun s y hs h => by
      rw [collar_mem_nhdA_iff] at hs
      have h0 := (G'.seam.mem_B _ y).1 h
      have h1 : min (1 / 2) (4 * s + 6) = 1 / 2 := min_eq_left (by linarith)
      have h2 : 1 / 2 ≤ gB s := h1 ▸ le_max_right _ _
      linarith)
    (fun x hx hc h => by
      rcases hx with hx | ⟨w, -, hw⟩
      · obtain ⟨y, hy⟩ := G'.seam.inter ⟨hx, h⟩
        exact hc ⟨_, hy⟩
      · exact hc ⟨w, hw⟩)
  have hflat : ∀ {s : ℝ}, -1 < s → s < 1 → Rho.Seam.stepA (Rho.Seam.stepB s) = 0 := by
    intro s h₁ h₂
    rcases le_total 0 s with h | h
    · rw [Rho.Seam.stepB_of_mem h h₂.le, Rho.Seam.stepA_of_nonneg le_rfl]
    · rw [Rho.Seam.stepB_of_nonpos h, Rho.Seam.stepA_of_mem h₁.le h]
  obtain ⟨RN, hRN₀, hRN₁⟩ := exists_push_restrict G'.seam
    (g := Rho.Seam.stepA ∘ Rho.Seam.stepB)
    (Rho.Seam.continuous_stepA.comp Rho.Seam.continuous_stepB) (fun s hs => by
      rcases le_abs.1 hs with h | h
      · rw [Function.comp_apply, Rho.Seam.stepB_of_le h, Rho.Seam.stepA_of_nonneg (by linarith)]
      · rw [Function.comp_apply, Rho.Seam.stepB_of_nonpos (by linarith),
          Rho.Seam.stepA_of_le (by linarith)]) hT
    (U₀ := range G'.seam.mid) (V₀ := G'.seam.nhdB ∩ G'.seam.nhdA)
    (fun t s y hs => by
      simp only [mem_inter_iff, collar_mem_nhdA_iff, collar_mem_nhdB_iff,
        Function.comp_apply] at hs ⊢
      rw [hflat hs.2 hs.1]
      constructor <;> nlinarith [t.2.1, t.2.2])
    (fun s y hs => by
      simp only [mem_inter_iff, collar_mem_nhdA_iff, collar_mem_nhdB_iff] at hs
      exact ⟨y, by rw [Function.comp_apply, hflat hs.2 hs.1]; rfl⟩)
    (fun x hx hc => by
      obtain ⟨w, -, hw⟩ := G'.seam.nhdA_inter_nhdB_subset ⟨hx.2, hx.1⟩
      exact absurd ⟨w, hw⟩ hc)
  have hUA : (Subtype.val ⁻¹' (Subtype.val ⁻¹' G'.seam.Aᶜ) : Set Y) ⊆ A := fun y hy =>
    Or.inl ((G'.seam.union.symm.subset (mem_univ _)).resolve_left hy)
  have hUB : (Subtype.val ⁻¹' (Subtype.val ⁻¹' G'.seam.Bᶜ) : Set Y) ⊆ B := fun y hy =>
    Or.inl ((G'.seam.union.symm.subset (mem_univ _)).resolve_right hy)
  have hSA := overHom_aeval_mem_of_push hp₁ hUA RA hRA₀ hRA₁
    (overHom_aeval_mem_translateSpan hp₁ hp κC hκC hcC)
  have hSB := overHom_aeval_mem_of_push hp₁ hUB RB hRB₀ hRB₁
    (overHom_aeval_mem_translateSpan hp₁ hq κP hκP hcP)
  -- the seam
  let m : C(N, Y) := ⟨fun n => ⟨jC (iC n), trivial⟩, by fun_prop⟩
  have hmX : ∀ n, ((m n).1 : X) = G'.seam.mid n := fun n => by
    rw [← G'.eB_comp, ContinuousMap.comp_apply, hB']
    exact hjC _
  have hm : IsEmbedding m := by
    refine IsEmbedding.of_comp m.continuous
      (continuous_subtype_val.comp continuous_subtype_val) ?_
    rw [show (Subtype.val ∘ Subtype.val) ∘ ⇑m = ⇑G'.seam.mid from funext hmX]
    exact G'.seam.isEmbedding_mid
  obtain ⟨FN, hFN, hkill⟩ := exists_kill_of_isEmbedding hp₁ hm fun c hc ⟨c', hc', hcc⟩ => by
    refine hN c hc ?_
    have h0 : Finsupp.linearCombination ℤ a (singularChainPush 1 (jC.comp iC) c) = 0 := by
      rw [show singularChainPush 1 (jC.comp iC) c = singularChainPush 1 (coverProj hp₁) c' from ?_]
      · rw [linearCombination_singularChainPush]
        refine Eq.trans ?_ (linearCombination_increase_eq_zero f hc')
        refine congrArg (fun φ => Finsupp.linearCombination ℤ φ c') (funext fun e => ?_)
        rw [Function.comp_apply, ← hf.edge e]
        abel
      · have h := congrArg (singularChainPush 1
          (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, ↥(G.eA '' S)ᶜ))) hcc
        rw [← singularChainPush_comp, ← singularChainPush_comp] at h
        exact h.symm
    have hc2 : singularChainBoundary C 1 (singularChainPush 1 iC c) = 0 := by
      rw [singularChainBoundary_singularChainPush, hc, map_zero]
    have h1 := congrArg (AddMonoidHom.snd (ZMod 1) ℤ) h0
    rw [map_zero, singularChainPush_comp, linearCombination_singularChainPush,
      Finsupp.linearCombination_apply, map_finsuppSum] at h1
    have h2 : Finsupp.linearCombination ℤ (fun e => aC e + (kC (toMap e (stdSimplex.vertex 1)) -
        kC (toMap e (stdSimplex.vertex 0)))) (singularChainPush 1 iC c) = 0 := by
      rw [Finsupp.linearCombination_apply]
      refine Eq.trans (Finsupp.sum_congr fun e _ => ?_) h1
      rw [map_zsmul, Function.comp_apply, AddMonoidHom.coe_snd, haC]
    have h3 : ∀ φ ψ : singularCochain C ℤ 1, Finsupp.linearCombination ℤ (fun e => φ e + ψ e)
        (singularChainPush 1 iC c) = Finsupp.linearCombination ℤ φ (singularChainPush 1 iC c) +
          Finsupp.linearCombination ℤ ψ (singularChainPush 1 iC c) := fun φ ψ => by
      simp only [Finsupp.linearCombination_apply, smul_add, Finsupp.sum_add]
    rw [h3, linearCombination_increase_eq_zero kC hc2, add_zero] at h2
    exact h2
  have hUN : range m ⊆ A ∩ B := by
    rintro _ ⟨n, rfl⟩
    show ((m n).1 : X) ∈ G'.seam.nhdB ∩ G'.seam.nhdA
    rw [hmX, Rho.Seam.mid_apply]
    exact ⟨(collar_mem_nhdB_iff _ _ _).2 one_pos,
      (collar_mem_nhdA_iff _ _ _).2 (by norm_num)⟩
  have hkillN := aeval_shiftOver_eq_zero_of_push (V := A ∩ B) hp₁ hUN RN hRN₀ (fun w => by
    obtain ⟨n, hn⟩ := hRN₁ w
    exact ⟨n, Subtype.ext (Subtype.ext ((hmX n).trans hn))⟩) hkill
  -- the two thickened pieces cover
  have hAB : A ∪ B = univ := eq_univ_of_forall fun y =>
    (G'.seam.nhdA_union_nhdB.symm.subset (mem_univ (y.1 : X))).symm
  have hspan := exists_translateSpan_of_openCover hp₁
    ((G'.seam.isOpen_nhdB.preimage continuous_subtype_val).preimage continuous_subtype_val)
    ((G'.seam.isOpen_nhdA.preimage continuous_subtype_val).preimage continuous_subtype_val)
    hAB (k := 1) _ _ hkillN hSA hSB
  refine exists_dependent_twistedHomology_of_translateSpan hp₁ hf hft
    (mul_ne_zero (mul_ne_zero hFC hFP) fun h0 => hFN ?_) hspan v
  rw [h0, Polynomial.eval_zero]

end FarTopology.CG

end
