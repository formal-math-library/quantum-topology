/-
The exponentiated Chern–Simons action with simplices that may leave the boundary transversally.
-/
import Canon.ChernSimons.Classical.Action
import Canon.Lemmas.Geometry.Manifold.SingularChainMaps
import Canon.Lemmas.Manifold.CornerSimplices.Boundaryless
import Canon.Lemmas.Manifold.CornerSimplices.FlatteningHomotopy
import Canon.Lemmas.Manifold.SmallFundamentalCycle.Core
import Canon.Lemmas.SingularHomology.HomotopyBoundary
import Canon.Lemmas.StatementNotions.CurveArea.NullChain

/-!
# The exponentiated action and simplices smooth on the closed simplex

A simplex of a manifold with boundary that is smooth on the closed standard simplex may leave the
boundary transversally; then it has no smooth extension to a neighbourhood with values in the
manifold.  The exponentiated action of a connection is the same with relative fundamental chains of
such simplices: the flattening of a relative fundamental chain is one of simplices with an
extension, the homotopy to the flattening adds the same factor to both sides, and the form of the
level has integral zero over it.

## Main results

* `Manifold.IsFundamentalCycle.flattenChain`: flattened fundamental cycles are fundamental cycles.
* `ChernSimons.UniversalData.isExponentiatedAction_iff_isClassWithinSimplex`: the exponentiated
  action with simplices smooth on the closed simplex.
-/

open Set Finsupp SingularSubdivision Manifold Manifold.DeRhamPeriods StatementNotions.CurveArea
open Bundle MulOpposite AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Orientation I M} {n : ℕ}

/-- **The flattening of a fundamental cycle is a fundamental cycle.** -/
theorem IsFundamentalCycle.flattenChain {x : SChain M (n + 1)}
    (hx : IsFundamentalCycle o ((schainEquiv M (n + 1)).symm x)) :
    IsFundamentalCycle o ((schainEquiv M (n + 1)).symm (flattenChain M (n + 1) x)) := by
  have hin : ∀ {k : ℕ} {c : SChain M k}, (schainEquiv M k).symm c ∈
      singularChainsIn M (I.boundary M) k ↔ c ∈ chainsIn (I.boundary M) k := fun {k c} => by
    rw [← smallSupp_schainEquiv_iff, LinearEquiv.apply_symm_apply, smallSupp_iff_mem_chainsIn]
  have hb : ∀ {k : ℕ} (c : SChain M (k + 1)),
      singularChainBoundary M (k + 1) ((schainEquiv M (k + 1)).symm c) =
        (schainEquiv M k).symm (sbdry M k c) := fun {k} c =>
    (LinearEquiv.eq_symm_apply _).2 ((schainEquiv_boundary _).trans
      (congrArg _ (LinearEquiv.apply_symm_apply _ c)))
  have hxb : sbdry M n x ∈ chainsIn (I.boundary M) n := by
    have h : singularChainBoundary M (n + 1) _ ∈ singularChainsIn M (I.boundary M) n := hx.2.1
    rwa [hb, hin] at h
  refine hx.of_boundary_eq_sub_sub (v := -(schainEquiv M (n + 1)).symm
    (flattenHomotopy M n (sbdry M n x))) ?_ (Submodule.neg_mem _ (hin.2
      (flattenHomotopy_mem_chainsIn hxb)))
    (w := -(schainEquiv M (n + 2)).symm (flattenHomotopy M (n + 1) x)) ?_
  · show singularChainBoundary M (n + 1) _ ∈ singularChainsIn M (I.boundary M) n
    rw [hb, hin, sbdry_flattenChain]
    exact flattenChain_mem_chainsIn hxb
  · rw [map_neg, hb, eq_sub_of_add_eq (sbdry_flattenHomotopy x), map_sub, map_sub]
    abel

omit [IsManifold I 1 M] in
/-- **Images in a manifold without boundary.**  A smooth map to a manifold without boundary takes
the chains of simplices smooth on the closed simplex to smooth chains. -/
theorem exists_toSChain_eq_push {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [CompleteSpace E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] [BoundarylessManifold J N] {f : M → N}
    (hf : ContMDiff I J ∞ f) {x : SChain M n} (hx : x ∈ closedSmoothChains I M n) :
    ∃ c : SmoothSimplex J N n →₀ ℤ, toSChain n c = push ⟨f, hf.continuous⟩ n x := by
  classical
  refine exists_toSChain_eq fun τ hτ => ?_
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
  obtain ⟨g, hg, hgσ⟩ := hx hσ
  exact isSmoothOnSimplex_iff_isClassWithinSimplex.2
    ⟨f ∘ g, hf.comp_contMDiffOn hg, fun t => congrArg f (hgσ t)⟩

end Manifold

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]
  [IsManifold IY ∞ Y] {oY : Manifold.Orientation IY Y}
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  {A' : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
  {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]

/-- **The exponentiated action with simplices smooth on the closed simplex.**  An element of the
boundary line is the exponentiated action exactly when its entry at `(∂F, y)` is
`exp (2πi h(F̄_* x))` for all relative fundamental chains `x` with `∂x = j_* y` of simplices smooth
on the closed standard simplex, which may leave the boundary transversally.  Here `c` is the image
`F̄_* x`, a smooth chain if the base has no boundary (`Manifold.exists_toSChain_eq_push`). -/
theorem isExponentiatedAction_iff_isClassWithinSimplex [CompactSpace X]
    (o : Manifold.Orientation IX X) {j : Y → X} (hj : ContMDiff IY IX ∞ j) (ψ : Q.E → P.E)
    (A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G)
    (hbd : oY.IsBoundary j o) (hψ : ψ ∈ PrincipalBundle.connectionMaps A A')
    (hψj : ∀ q, P.proj (ψ q) = j (Q.proj q)) (s : D.line oY A') :
    D.IsExponentiatedAction o hj ψ A hbd hψ hψj s ↔
      ∀ (F : PrincipalBundle.connectionMaps D.connection A)
        (F' : PrincipalBundle.connectionMaps D.connection A')
        (x : SChain X 3) (y : Manifold.SmoothFundamentalCycle oY 2)
        (f : X → D.B) (hf : ContMDiff IX D.IB ∞ f) (c : SmoothSimplex D.IB D.B 3 →₀ ℤ),
        x ∈ closedSmoothChains IX X 3 →
        IsFundamentalCycle o ((schainEquiv X 3).symm x) →
        F'.1 = F.1 ∘ ψ → sbdry X 2 x = push ⟨j, hj.continuous⟩ 2 (toSChain 2 y.chain) →
        (∀ p, f (P.proj p) = D.bundle.proj (F.1 p)) →
        toSChain 3 c = push ⟨f, hf.continuous⟩ 3 x →
          s.1 F' y = D.cochainPhase c := by
  refine ⟨fun h F F' x y f hf c hx hxo hF hxy hfF hc => ?_, fun h F F' x y f hf hF hxy hfF => ?_⟩
  · -- the boundary of `y` is zero
    have hy0 : sbdry Y 1 (toSChain 2 y.chain) = 0 := push_injective hbd.2.1.injective
      (φ := ⟨j, hj.continuous⟩) (by rw [push_sbdry, ← hxy, sbdry_sbdry, map_zero])
    -- the flattened chains
    obtain ⟨x', hx'⟩ := exists_toSChain_eq (flattenChain_mem_smoothChains hx)
    obtain ⟨y', hy'⟩ := exists_toSChain_eq
      (flattenChain_mem_smoothChains (smoothChains_le_closedSmoothChains (toSChain_mem y.chain)))
    obtain ⟨w, hw⟩ := exists_toSChain_eq (flattenHomotopy_mem_smoothChains (toSChain_mem y.chain))
    obtain ⟨κ, hκ⟩ := exists_toSChain_eq (flattenHomotopy_mem_smoothChains (toSChain_mem c))
    have hxf : IsFundamentalCycle o (toSingularChain 3 x') := by
      have h' := hxo.flattenChain
      rwa [← hx', ← schainEquiv_toSingularChain, LinearEquiv.symm_apply_apply] at h'
    have hyf : IsFundamentalCycle oY (toSingularChain 2 y') := by
      have h' := IsFundamentalCycle.flattenChain (o := oY) (x := toSChain 2 y.chain) (by
        rw [← schainEquiv_toSingularChain, LinearEquiv.symm_apply_apply]
        exact y.isFundamentalCycle)
      rwa [← hy', ← schainEquiv_toSingularChain, LinearEquiv.symm_apply_apply] at h'
    have hb₁ : chainBoundary 2 x' = pushChain hj 2 y' := toSChain_injective (by
      rw [← sbdry_toSChain, hx', sbdry_flattenChain, hxy, ← push_flattenChain, ← hy',
        ← toSChain_pushChain hj])
    have hb₂ : chainBoundary 2 w = y' - y.chain := toSChain_injective (by
      have h' := sbdry_flattenHomotopy (toSChain 2 y.chain)
      rw [hy0, map_zero, add_zero] at h'
      rw [← sbdry_toSChain, hw, map_sub, hy', h'])
    have hb₃ : pushChain hf 3 x' = c + chainBoundary 3 κ + pushChain (hf.comp hj) 3 w :=
      toSChain_injective (by
        have h₁ : toSChain 3 (pushChain (hf.comp hj) 3 w) =
            flattenHomotopy D.B 2 (sbdry D.B 2 (toSChain 3 c)) := by
          rw [toSChain_pushChain, hw, push_flattenHomotopy, hc, ← push_sbdry, hxy, push_push]
          rfl
        rw [toSChain_pushChain, hx', push_flattenChain, ← hc, map_add, map_add, h₁,
          ← sbdry_toSChain, hκ, add_assoc, sbdry_flattenHomotopy, add_sub_cancel])
    have e₁ := h F F' ⟨x', hxf⟩ ⟨y', hyf⟩ f hf hF hb₁ hfF
    have e₂ := s.2.2 F' y ⟨y', hyf⟩ w hb₂ (f ∘ j) (hf.comp hj) fun q => by
      rw [Function.comp_apply, ← hψj, hfF, hF, Function.comp_apply]
    have hκ0 : (D.cochain (chainBoundary 3 κ) : AddCircle (1 : ℝ)) = 0 := by
      rw [D.cochain_boundary, ← schainIntegral_toSChain, hκ,
        schainIntegral_flattenHomotopy _ (toSChain_mem c), zero_sub]
      exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨-D.cocycle.1 κ, by simp⟩
    have hphase : D.cochainPhase (pushChain hf 3 x') =
        D.cochainPhase (pushChain (hf.comp hj) 3 w) * D.cochainPhase c := by
      simp only [cochainPhase]
      rw [hb₃, map_add, map_add, AddCircle.coe_add, AddCircle.coe_add, hκ0, add_zero,
        AddCircle.toCircle_add, Circle.coe_mul, mul_comm]
    exact mul_left_cancel₀ (Circle.coe_ne_zero _) (e₂.symm.trans (e₁.trans hphase))
  · refine h F F' (toSChain 3 x.chain) y f hf (pushChain hf 3 x.chain)
      (smoothChains_le_closedSmoothChains (toSChain_mem x.chain)) ?_ hF ?_ hfF
      (toSChain_pushChain hf x.chain)
    · rw [← schainEquiv_toSingularChain, LinearEquiv.symm_apply_apply]
      exact x.isFundamentalCycle
    · rw [sbdry_toSChain, hxy, toSChain_pushChain]

end ChernSimons.UniversalData
