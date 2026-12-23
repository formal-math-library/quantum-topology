/-
The class of `R(γ)` in a sutured manifold and the turns of a map to the circle.
-/
import Canon.Lemmas.AlgebraicTopology.SmallSimplices
import Canon.Lemmas.Checks.Manifold3.TurnClass
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.Manifold.PartialDuality
import Canon.Lemmas.NegativeDefiniteFilling.Components.FundamentalCycle
import Canon.Lemmas.Sutured.CollarMap
import Canon.Lemmas.Sutured.Taut.Passage

/-!
# The class of `R(γ)` and turns

The boundary of a fundamental cycle of a sutured manifold `(M, γ)` can be divided into a chain `z₁`
in `R₊(γ)`, a chain `z₂` in `R₋(γ)` and a chain in the annuli and tori, so `z₁ - z₂` is a relative
cycle for `H₂(M, γ; ℤ)`.  By Lefschetz duality its class is the cap product with the turns of a map
to the circle that is `1` on `R(γ)` exactly when this map turns as `R(γ)` does.

## Main results

* `Sutured.SuturedManifold.exists_isFundamentalCycle`: the division of the boundary.
* `Sutured.SuturedManifold.homologousRel_frontCapChain_iff_isDualTurn`: the duality.
-/

open AlgebraicTopology Set Topology unitInterval Checks.DualSurface Checks.SurfaceDuality
open SpinorCocycle
open scoped Manifold ContDiff Real

noncomputable section

namespace Checks.DualSurface

/-- The turns of a map to the circle along a path with ends of one value. -/
theorem IsTurn.eq_factorCochain {X : Type} [TopologicalSpace X]
    {f : C(X, Circle)} {x y : X} {p : Path x y} {d : ℝ} (h : IsTurn f p d) (hxy : f x = f y) :
    d = factorCochain (fun y => (f y : ℂ)) (SingularSimplex.ofPath p) * (2 * π) := by
  obtain ⟨Γ, hΓ, rfl⟩ := h
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (show Circle.exp (Γ 1) = Circle.exp (Γ 0) by
    rw [hΓ, hΓ, p.source, p.target, hxy])
  have h0 : (⟨(stdSimplex.vertex 0 : stdSimplex ℝ (Fin 2)) 1, SingularSimplex.coord_one_mem _⟩ :
      I) = 0 := Subtype.ext (by simp [stdSimplex.vertex])
  have h1 : (⟨(stdSimplex.vertex 1 : stdSimplex ℝ (Fin 2)) 1, SingularSimplex.coord_one_mem _⟩ :
      I) = 1 := Subtype.ext (by simp [stdSimplex.vertex])
  rw [factorCochain_eq f (F := fun s => Γ ⟨s 1, SingularSimplex.coord_one_mem s⟩) (k := n)
    (Γ.continuous.comp (((continuous_apply 1).comp continuous_subtype_val).subtype_mk _))
    (fun s => by rw [SingularSimplex.toMap_ofPath, hΓ]) (by
      rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath, h0, h1, p.source, p.target,
        hn, hxy]
      ring), hn]
  ring

end Checks.DualSurface

namespace Manifold

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **Splitting the boundary of a fundamental cycle.**  Let two open sets cover the boundary and let
a homotopy of the boundary carry the first into `R` and the second into `V`.  Then the boundary of
some fundamental cycle is the sum of a chain in `R` and a chain in `V`. -/
theorem exists_isFundamentalCycle_boundary_eq_add (o : Orientation (𝓡∂ 3) M)
    (Φ : C(I × (𝓡∂ 3).boundary M, (𝓡∂ 3).boundary M)) (h0 : ∀ y, Φ (0, y) = y)
    {U W : Set ((𝓡∂ 3).boundary M)} (hU : IsOpen U) (hW : IsOpen W) (hUW : U ∪ W = univ)
    {R V : Set M} (hR : ∀ y ∈ U, (Φ (1, y) : M) ∈ R) (hV : ∀ y ∈ W, (Φ (1, y) : M) ∈ V) :
    ∃ μ : singularChain M 3, IsFundamentalCycle o μ ∧ ∃ r ∈ singularChainsIn M R 2,
      ∃ v ∈ singularChainsIn M V 2, singularChainBoundary M 3 μ = r + v := by
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let ι : C((𝓡∂ 3).boundary M, M) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨μ, hμ⟩ := exists_isFundamentalCycle_halfSpace (m := 2) o
  obtain ⟨c, hc⟩ := exists_singularChainPush_eq_of_isEmbedding (f := ι) IsEmbedding.subtypeVal
    (n := 2) (c := singularChainBoundary M 3 μ) (by
      rw [show range ι = (𝓡∂ 3).boundary M from Subtype.range_val]
      exact hμ.2.1)
  have hdc : singularChainBoundary _ 2 c = 0 := by
    refine singularChainPush_injective _ (f := ι) Subtype.val_injective ?_
    rw [← singularChainBoundary_singularChainPush, hc, map_zero]
    exact singularChainBoundary_singularChainBoundary 1 μ
  obtain ⟨e, -, c₁, hc₁, c₂, hc₂, he⟩ := exists_add_add_boundary_of_mem_singularChainsIn_union
    hU hW (c := c) ((mem_singularChainsIn_iff c).2 fun _ _ _ => hUW ▸ mem_univ _)
    (by rw [hdc]; exact zero_mem _)
  let ψ := homotopySlice Φ 1
  -- the prism of the boundary
  have hψ : singularChainBoundary _ 3 (prismOperator Φ 2 c) = singularChainPush 2 ψ c - c := by
    rw [singularChainBoundary_prismOperator_succ, hdc, map_zero, sub_zero]
    congr 1
    rw [singularChainPush, Finsupp.lmapDomain_apply,
      show singularSimplexMap 2 (homotopySlice Φ 0) = id from
        funext fun s => SingularSimplex.ext_toMap fun _ => h0 _, Finsupp.mapDomain_id]
  refine ⟨μ + singularChainPush 3 ι (prismOperator Φ 2 c - singularChainPush 3 ψ e),
    hμ.add_of_mem_boundary (singularChainPush_mem_singularChainsIn_of_forall _ _
      (fun y => y.2) _), singularChainPush 2 ι (singularChainPush 2 ψ c₁), ?_,
      singularChainPush 2 ι (singularChainPush 2 ψ c₂), ?_, ?_⟩
  · exact singularChainPush_mem_singularChainsIn (S := ι ⁻¹' R) _ _ (fun _ h => h)
      (singularChainPush_mem_singularChainsIn _ _ hR hc₁)
  · exact singularChainPush_mem_singularChainsIn (S := ι ⁻¹' V) _ _ (fun _ h => h)
      (singularChainPush_mem_singularChainsIn _ _ hV hc₂)
  · rw [map_add, singularChainBoundary_singularChainPush, map_sub, hψ,
      singularChainBoundary_singularChainPush, he, ← hc]
    simp only [map_sub]
    abel

end Manifold

namespace Sutured

/-- A motion of the line that carries a neighbourhood of `[1/2, 2]` to `1` and its opposite to
`-1`. -/
def squeeze (t : ℝ) : ℝ :=
  max (-1) (min 1 (2 * t)) + max 0 (min (2 * t - 4) (t - 1)) - max 0 (min (-2 * t - 4) (-t - 1))

theorem continuous_squeeze : Continuous squeeze := by
  unfold squeeze
  fun_prop

theorem squeeze_of_le {t : ℝ} (h : 3 ≤ |t|) : squeeze t = t := by
  unfold squeeze
  rcases le_abs.1 h with h | h <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

theorem one_le_squeeze {t : ℝ} (h : 1 / 2 < t) : 1 ≤ squeeze t := by
  unfold squeeze
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem squeeze_le_neg_one {t : ℝ} (h : t < -(1 / 2)) : squeeze t ≤ -1 := by
  unfold squeeze
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem squeeze_mem_Icc {t : ℝ} (h : t ∈ Ioo (-2 : ℝ) 2) : squeeze t ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := h
  unfold squeeze
  constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

namespace SuturedManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : SuturedManifold o)

/-- **Squeezing the edges of the annuli.**  Two open sets cover the boundary of a sutured manifold,
and a homotopy carries the first into `R(γ)` and the second, a neighbourhood of the annuli and tori,
into the annuli and tori, which it keeps. -/
theorem exists_squeeze : ∃ (G : C(I × (𝓡∂ 3).boundary M, (𝓡∂ 3).boundary M))
    (U W : Set ((𝓡∂ 3).boundary M)), (∀ y, G (0, y) = y) ∧ IsOpen U ∧ IsOpen W ∧ U ∪ W = univ ∧
      (∀ y ∈ U, (G (1, y) : M) ∈ γ.surfaceR) ∧ (∀ y ∈ W, (G (1, y) : M) ∈ γ.annuli ∪ γ.tori) ∧
        ∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.annuli ∪ γ.tori →
          y ∈ W ∧ ∀ t, (G (t, y) : M) ∈ γ.annuli ∪ γ.tori := by
  let ι : (𝓡∂ 3).boundary M → M := Subtype.val
  let q : I → Circle × ℝ → Circle × ℝ := fun u p => (p.1, (1 - (u : ℝ)) * p.2 + u * squeeze p.2)
  let G : C(I × (𝓡∂ 3).boundary M, (𝓡∂ 3).boundary M) :=
    ⟨fun a => γ.collarMap (fun _ => q a.1) a.2,
      γ.continuous_collarMap (Y := I) (Q := fun _ => q) (fun _ => by
        have := continuous_squeeze
        unfold Function.uncurry
        fun_prop) (K := 3) fun _ u p h => Prod.ext rfl (by
          show (1 - (u : ℝ)) * p.2 + u * squeeze p.2 = p.2
          rw [squeeze_of_le h]
          ring)⟩
  let A (s : Set ℝ) : Set ((𝓡∂ 3).boundary M) := ⋃ i, γ.collarToBoundary i '' (univ ×ˢ s)
  have hA : ∀ {s : Set ℝ} {i p}, γ.collarToBoundary i p ∈ A s ↔ p.2 ∈ s := fun {s i p} => by
    refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, p, ⟨mem_univ _, h⟩, rfl⟩⟩
    obtain ⟨j, q, ⟨-, hq⟩, h⟩ := mem_iUnion.1 h
    exact (γ.eq_of_collarToBoundary_eq h).2 ▸ hq
  have h1 : ∀ t i p, (G (t, γ.collarToBoundary i p) : M) = γ.collar i (q t p) := fun t i p =>
    congrArg Subtype.val (γ.collarMap_apply _ i p)
  have h1' : ∀ t y, (∀ i, y ∉ range (γ.collarToBoundary i)) → G (t, y) = y :=
    fun t _ hy => γ.collarMap_of_notMem (fun _ => q t) hy
  have hq : ∀ p, (q 1 p).2 = squeeze p.2 := fun p => by
    show (1 - ((1 : I) : ℝ)) * p.2 + ((1 : I) : ℝ) * squeeze p.2 = _
    simp
  have hcases : ∀ y, (∃ i p, γ.collarToBoundary i p = y) ∨
      (∀ i, y ∉ range (γ.collarToBoundary i)) ∧ (ι y ∈ γ.surfaceR ∨ ι y ∈ γ.tori) := fun y => by
    by_cases h : ∃ i p, γ.collarToBoundary i p = y
    · exact Or.inl h
    · refine Or.inr ⟨fun i ⟨p, hp⟩ => h ⟨i, p, hp⟩, ?_⟩
      rcases γ.boundary_eq.subset y.2 with h2 | h2
      · exact h2
      · obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h2
        exact absurd ⟨i, p, Subtype.ext hp⟩ h
  refine ⟨G, (ι ⁻¹' γ.tori ∪ A (Icc (-(1 / 2)) (1 / 2)))ᶜ, ι ⁻¹' γ.surfaceRᶜ ∪ A (Ioo (-2) 2),
    fun y => γ.collarMap_eq_self (Q := fun _ => q 0) fun i p _ => Prod.ext rfl (by simp [q]),
    ?_, ?_, ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · exact ((γ.isClosed_tori.preimage continuous_subtype_val).union
      (γ.isClosed_collarPart _)).isOpen_compl
  · exact ((γ.isClosed_rPlus.union γ.isClosed_rMinus).isOpen_compl.preimage
      continuous_subtype_val).union (isOpen_iUnion fun i =>
        (γ.isOpenEmbedding_collarToBoundary i).isOpenMap _ (isOpen_univ.prod isOpen_Ioo))
  · refine eq_univ_of_forall fun y => ?_
    by_cases h : y ∈ ι ⁻¹' γ.tori ∪ A (Icc (-(1 / 2)) (1 / 2))
    · refine Or.inr (h.imp (fun h h' => disjoint_left.1 γ.disjoint_tori h h') fun h => ?_)
      exact iUnion_mono (fun i => image_mono (prod_mono_right
        (Icc_subset_Ioo (by norm_num) (by norm_num)))) h
    · exact Or.inl h
  · rcases hcases y with ⟨i, p, rfl⟩ | ⟨h2, h3⟩
    · rw [h1]
      by_cases hp : 1 / 2 < p.2
      · exact Or.inl ((γ.mem_rPlus_iff i _).2 (hq p ▸ one_le_squeeze hp))
      · refine Or.inr ((γ.mem_rMinus_iff i _).2 (hq p ▸ squeeze_le_neg_one ?_))
        by_contra h4
        exact hy (Or.inr (hA.2 ⟨not_lt.1 h4, not_lt.1 hp⟩))
    · rw [h1' 1 y h2]
      exact h3.resolve_right fun h4 => hy (Or.inl h4)
  · rcases hcases y with ⟨i, p, rfl⟩ | ⟨h2, h3⟩
    · rw [h1]
      refine Or.inl (mem_iUnion.2 ⟨i, _, (hq p ▸ squeeze_mem_Icc ?_ : (q 1 p).2 ∈ _), rfl⟩)
      rcases hy with hy | hy
      · have h4 : ¬ (1 ≤ p.2 ∨ p.2 ≤ -1) := fun h => hy (h.imp (γ.mem_rPlus_iff i _).2
          (γ.mem_rMinus_iff i _).2)
        push Not at h4
        exact ⟨by linarith [h4.2], by linarith [h4.1]⟩
      · exact hA.1 hy
    · rw [h1' 1 y h2]
      refine Or.inr (h3.resolve_left fun h4 => ?_)
      rcases hy with hy | hy
      · exact hy h4
      · obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hy
        exact h2 i ⟨p, hp⟩
  · rcases hcases y with ⟨i, p, rfl⟩ | ⟨h2, h3⟩
    · have hp : p.2 ∈ Icc (-1 : ℝ) 1 := by
        rcases hy with hy | hy
        · obtain ⟨j, p', hp', h⟩ := mem_iUnion.1 hy
          exact (γ.eq_of_collarToBoundary_eq (Subtype.ext h)).2 ▸ hp'
        · exact absurd hy fun h => disjoint_left.1 (γ.disjoint_tori_collar i) h ⟨p, rfl⟩
      refine ⟨Or.inr (hA.2 (Icc_subset_Ioo (by norm_num) (by norm_num) hp)), fun t => ?_⟩
      rw [h1]
      exact Or.inl (mem_iUnion.2 ⟨i, _, convex_Icc (-1 : ℝ) 1 hp
        (squeeze_mem_Icc (Icc_subset_Ioo (by norm_num) (by norm_num) hp)) (sub_nonneg.2 t.2.2) t.2.1
          (sub_add_cancel _ _), rfl⟩)
    · refine ⟨Or.inl fun h4 => ?_, fun t => (h1' t y h2).symm ▸ hy⟩
      rcases hy with hy | hy
      · obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hy
        exact h2 i ⟨p, Subtype.ext hp⟩
      · exact disjoint_left.1 γ.disjoint_tori hy h4

/-- **The boundary of a fundamental cycle of a sutured manifold** can be divided into a chain in
`R₊(γ)`, a chain in `R₋(γ)` and a chain in the annuli and tori. -/
theorem exists_isFundamentalCycle : ∃ μ : singularChain M 3, Manifold.IsFundamentalCycle o μ ∧
    ∃ z₁ ∈ singularChainsIn M γ.rPlus 2, ∃ z₂ ∈ singularChainsIn M γ.rMinus 2,
      singularChainBoundary M 3 μ - z₁ - z₂ ∈ singularChainsIn M (γ.annuli ∪ γ.tori) 2 := by
  obtain ⟨G, U, W, h0, hU, hW, hUW, hR, hV, -⟩ := γ.exists_squeeze
  obtain ⟨μ, hμ, r, hr, v, hv, hb⟩ :=
    Manifold.exists_isFundamentalCycle_boundary_eq_add o G h0 hU hW hUW hR hV
  obtain ⟨z₁, h₁, z₂, h₂, rfl⟩ := exists_add_of_mem_singularChainsIn_union_of_isClosed
    γ.isClosed_rPlus γ.isClosed_rMinus γ.disjoint_rPlus_rMinus hr
  exact ⟨μ, hμ, z₁, h₁, z₂, h₂, by rwa [hb, add_sub_right_comm, add_sub_cancel_left,
    add_sub_cancel_left]⟩

/-- A path of `R(γ)` stays in `R₊(γ)` or in `R₋(γ)`. -/
theorem mem_rPlus_iff_of_joinedIn {x y : M} (h : JoinedIn γ.surfaceR x y) :
    x ∈ γ.rPlus ↔ y ∈ γ.rPlus := by
  obtain ⟨p, hp⟩ := h
  have h1 := (isPreconnected_iff_subset_of_fully_disjoint_closed
    (isCompact_range p.continuous).isClosed).1 (isPreconnected_range p.continuous) _ _
    γ.isClosed_rPlus γ.isClosed_rMinus (range_subset_iff.2 hp) γ.disjoint_rPlus_rMinus
  have hx : x ∈ range p := ⟨0, p.source⟩
  have hy : y ∈ range p := ⟨1, p.target⟩
  rcases h1 with h1 | h1
  · exact iff_of_true (h1 hx) (h1 hy)
  · exact iff_of_false (fun h => disjoint_left.1 γ.disjoint_rPlus_rMinus h (h1 hx))
      fun h => disjoint_left.1 γ.disjoint_rPlus_rMinus h (h1 hy)

/-- Every point of `R(γ)` is joined in `R(γ)` to a point off the annuli and tori. -/
theorem exists_joinedIn_surfaceR {x : M} (hx : x ∈ γ.surfaceR) :
    ∃ y ∉ γ.annuli ∪ γ.tori, JoinedIn γ.surfaceR x y := by
  have hT : ∀ y ∈ γ.surfaceR, y ∉ γ.tori := fun y hy h => disjoint_left.1 γ.disjoint_tori h hy
  by_cases hA : x ∈ γ.annuli
  · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hA
    have h1 : 1 ≤ t ∨ t ≤ -1 := hx.imp (γ.mem_rPlus_iff i _).1 (γ.mem_rMinus_iff i _).1
    have h2 : ∀ s : I, γ.collar i (z, t * (1 + s)) ∈ γ.surfaceR := fun s =>
      h1.imp (fun h => (γ.mem_rPlus_iff i _).2 (by nlinarith [s.2.1]))
        fun h => (γ.mem_rMinus_iff i _).2 (by nlinarith [s.2.1])
    refine ⟨γ.collar i (z, t * (1 + 1)), fun h => ?_, ⟨⟨⟨fun s => γ.collar i (z, t * (1 + s)),
      (γ.collar i).contMDiff.continuous.comp (by fun_prop)⟩, by simp, by simp⟩, h2⟩⟩
    rcases h with h | h
    · obtain ⟨j, q, hq, h⟩ := mem_iUnion.1 h
      have h3 : γ.collarToBoundary j q = γ.collarToBoundary i (z, t * (1 + 1)) := Subtype.ext h
      rw [(γ.eq_of_collarToBoundary_eq h3).2] at hq
      rcases h1 with h1 | h1
      · linarith [hq.2]
      · linarith [hq.1]
    · exact hT _ (by simpa using h2 1) h
  · exact ⟨x, fun h => h.elim hA (hT x hx), JoinedIn.refl hx⟩

/-- **The class of `R(γ)` and turns.**  Let the boundary of a fundamental cycle of a sutured
manifold be the sum of a chain `z₁` in `R₊(γ)`, a chain `z₂` in `R₋(γ)` and a chain in the annuli
and tori, and let a map to the circle be `1` on `R(γ)`.  The cap product of the cycle with its turns
has the class of `z₁ - z₂` relative to the annuli and tori exactly when the map turns as `R(γ)`
does. -/
theorem homologousRel_frontCapChain_iff_isDualTurn {μ : singularChain M 3}
    (hμ : Manifold.IsFundamentalCycle o μ) {z₁ z₂ : singularChain M 2}
    (h₁ : z₁ ∈ singularChainsIn M γ.rPlus 2) (h₂ : z₂ ∈ singularChainsIn M γ.rMinus 2)
    (hv : singularChainBoundary M 3 μ - z₁ - z₂ ∈ singularChainsIn M (γ.annuli ∪ γ.tori) 2)
    {F : C(M, Circle)} (hF : ∀ x ∈ γ.surfaceR, F x = 1) :
    HomologousRel (γ.annuli ∪ γ.tori) (z₁ - z₂)
      (frontCapChain 1 2 3 (factorCochain fun y => (F y : ℂ)) μ) ↔ γ.IsDualTurn F := by
  classical
  let e : M → ℤ := fun x => if x ∈ γ.rPlus then 1 else -1
  have he1 : ∀ x ∈ γ.rPlus, e x = 1 := fun x hx => if_pos hx
  have he2 : ∀ x ∈ γ.rMinus, e x = -1 := fun x hx =>
    if_neg fun h => disjoint_left.1 γ.disjoint_rPlus_rMinus h hx
  have he : weightChain e 2 (z₁ + z₂) = z₁ - z₂ := by
    rw [map_add, weightChain_eq_zsmul he1 h₁, weightChain_eq_zsmul he2 h₂, one_smul, neg_one_smul,
      sub_eq_add_neg]
  have he3 : ∀ x ∈ γ.surfaceR, (e x : ℝ) = 2 * γ.rPlus.indicator 1 x - 1 := fun x hx => by
    by_cases h : x ∈ γ.rPlus
    · rw [he1 x h, indicator_of_mem h]
      norm_num
    · rw [he2 x (hx.resolve_left h), indicator_of_notMem h]
      norm_num
  have hR : γ.surfaceR ⊆ (𝓡∂ 3).boundary M := fun x hx => by
    rw [γ.boundary_eq]
    exact Or.inl (Or.inl hx)
  have hV : γ.annuli ∪ γ.tori ⊆ (𝓡∂ 3).boundary M := union_subset
    (iUnion_subset fun i => (image_subset_range _ _).trans (γ.collar_subset i)) fun x hx => by
      rw [γ.boundary_eq]
      exact Or.inl (Or.inr hx)
  have h := hμ.homologousRel_weightChain_iff (q := 1) hR hV (r := z₁ + z₂)
    (add_mem (singularChainsIn_mono subset_union_left _ h₁)
      (singularChainsIn_mono subset_union_right _ h₂)) hv (by abel)
    (fun x hx => γ.exists_joinedIn_surfaceR hx) (e := e)
    (fun x y hxy => if_congr (γ.mem_rPlus_iff_of_joinedIn hxy) rfl rfl)
    (β := factorCochain fun y => (F y : ℂ)) ⟨mem_relativeCochains_iff_forall.2 fun s hs =>
      factorCochain_eq_zero F fun t => by
        rw [hF _ (hs t)]
        exact Circle.exp_pi_ne_one.symm,
      mem_singularCocycles_iff.2 (singularCoboundary_factorCochain F)⟩
  rw [he] at h
  refine h.trans ⟨fun ⟨h1, h2⟩ x y p d hd => ⟨fun hxy => ?_, fun hx hy => ?_⟩,
    fun h1 => ⟨fun x p => ?_, fun x hx y hy p => ?_⟩⟩
  · subst hxy
    rw [hd.eq_factorCochain rfl, h1, Int.cast_zero, zero_mul]
  · rw [hd.eq_factorCochain ((hF x hx).trans (hF y hy).symm), h2 x hx y hy, Int.cast_sub,
      he3 x hx, he3 y hy]
    ring
  · obtain ⟨d, hd⟩ := exists_isTurn F p
    have h2 := (hd.eq_factorCochain rfl).symm.trans ((h1 x x p d hd).1 rfl)
    exact Int.cast_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right Real.two_pi_pos.ne')
  · obtain ⟨d, hd⟩ := exists_isTurn F p
    have h2 := (hd.eq_factorCochain ((hF x hx).trans (hF y hy).symm)).symm.trans
      ((h1 x y p d hd).2 hx hy)
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_sub, he3 x hx, he3 y hy]
    apply mul_right_cancel₀ Real.two_pi_pos.ne'
    rw [h2]
    ring

end SuturedManifold

end Sutured
