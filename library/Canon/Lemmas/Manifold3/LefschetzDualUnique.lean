/-
Uniqueness of Poincaré–Lefschetz duals on compact 3-manifolds with boundary.
-/
import Canon.Lemmas.Manifold.CollarCollapse
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Canon.Lemmas.SingularHomology.RelativeHomotopy
import Canon.Manifold3.RealLefschetzDual

/-!
# Uniqueness of Poincaré–Lefschetz duals

The cap product of a 1-cocycle with a fundamental cycle of a compact 3-manifold, with or without
boundary, has a class in `H₂(N, ∂N; ℝ)` that depends neither on the cycle nor on the cocycle in
its cohomology class.

For two cocycles of one class the cap products differ by a boundary and chains in `∂N`. Two
fundamental cycles differ by a boundary and a chain off a compact core `K` of the interior, by
detection at the points of `K`; the collapse of a collar, homotopic to the identity through maps
of pairs, sends the complement of `K` into `∂N`.

## Main result

* `Manifold3.IsRealLefschetzDual.unique`
-/

open scoped Manifold ContDiff
open AlgebraicTopology CategoryTheory Simplicial Opposite Set

noncomputable section

namespace Manifold3

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]

variable (N) in
/-- The singular simplicial set of `N`. -/
private abbrev sing : SSet := TopCat.toSSet.obj (TopCat.of N)

variable (N) in
/-- The relative chains of `(N, ∂N)`. -/
private abbrev relComplex : ChainComplex (ModuleCat.{0} ℝ) ℕ :=
  relativeChainComplex ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N) (Set.subset_univ _)

/-- A simplex of `N` as one of the whole subset. -/
private def wholeSimplex {n : ℕ} (σ : (sing N) _⦋n⦌) :
    C(stdSimplex ℝ (Fin (n + 1)), (Set.univ : Set N)) :=
  ⟨fun t => ⟨SingularSimplex.toMap σ t, mem_univ _⟩,
    (SingularSimplex.toMap σ).continuous.subtype_mk _⟩

/-- The relative chain of one simplex. -/
private def relSingle {n : ℕ} (σ : (sing N) _⦋n⦌) :
    (relComplex N).X n :=
  ((toRelativeChainComplex ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N) (Set.subset_univ _)).f n).hom
    (singularChainComplexB.ofSimplex ℝ n (wholeSimplex σ))

/-- The boundary of a relative simplex. -/
private theorem d_relSingle {n : ℕ} (σ : (sing N) _⦋n + 1⦌) :
    ((relComplex N).d (n + 1) n).hom (relSingle σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        relSingle ((sing N).δ i σ) := by
  have h := congrArg (fun φ => φ.hom (singularChainComplexB.ofSimplex ℝ (n + 1) (wholeSimplex σ)))
    ((toRelativeChainComplex ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N) (Set.subset_univ _)).comm
      (n + 1) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  refine h.trans ?_
  rw [singularChainComplexB.d_ofSimplex, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  congr 2

/-- A simplex in `∂N` is zero among the relative chains. -/
private theorem relSingle_eq_zero {n : ℕ} {σ : (sing N) _⦋n⦌}
    (hσ : ∀ t, SingularSimplex.toMap σ t ∈ (𝓡∂ 3).boundary N) : relSingle σ = 0 := by
  let b : C(stdSimplex ℝ (Fin (n + 1)), (𝓡∂ 3).boundary N) :=
    ⟨fun t => ⟨SingularSimplex.toMap σ t, hσ t⟩,
      (SingularSimplex.toMap σ).continuous.subtype_mk _⟩
  have h := congrArg (fun φ => (φ.f n).hom (singularChainComplexB.ofSimplex ℝ n b))
    (inclusionChainMap_toRelativeChainComplex ℝ
      (Set.subset_univ ((𝓡∂ 3).boundary N)))
  simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, ModuleCat.hom_comp,
    ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.zero_apply] at h
  rw [inclusionChainMap, singularChainComplexB.map_ofSimplex] at h
  exact h

/-- A map of pairs sends the chain of a simplex to the chain of its image. -/
private theorem map_relSingle {n : ℕ} (r : C(N, N))
    (hr : MapsTo r ((𝓡∂ 3).boundary N) ((𝓡∂ 3).boundary N))
    (σ : (sing N) _⦋n⦌) :
    ((relativeChainMap ℝ r (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hr).f n).hom
        (relSingle σ) =
      relSingle (SingularSimplex.ofMap (r.comp (SingularSimplex.toMap σ))) := by
  have h := congrArg (fun φ => (φ.f n).hom (singularChainComplexB.ofSimplex ℝ n (wholeSimplex σ)))
    (toRelativeChainComplex_relativeChainMap ℝ r (subset_univ ((𝓡∂ 3).boundary N))
      (subset_univ ((𝓡∂ 3).boundary N)) (mapsTo_univ _ _) hr)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  refine h.trans ?_
  rw [singularChainComplexB.map_ofSimplex]
  refine congrArg _ (congrArg _ (ContinuousMap.ext fun t => Subtype.ext ?_))
  simp [wholeSimplex, restrictPair]

/-! ### Edges and faces -/

/-- Two composites of operators agree on a simplex when their vertices agree. -/
private theorem map_map_eq {a b a' b' : SimplexCategory} {S : SSet.{0}} (f : a ⟶ b) (g : b ⟶ b')
    (f' : a ⟶ a') (g' : a' ⟶ b') (h : f ≫ g = f' ≫ g') (σ : S.obj (op b')) :
    S.map f.op (S.map g.op σ) = S.map f'.op (S.map g'.op σ) := by
  rw [← Functor.map_comp_apply S g.op f.op σ, ← Functor.map_comp_apply S g'.op f'.op σ, ← op_comp,
    ← op_comp, h]

/-- A composite of two operators on a simplex is the operator with the same vertices. -/
private theorem map_map_eq_map {a b c : SimplexCategory} {S : SSet.{0}} (f : a ⟶ b) (g : b ⟶ c)
    (k : a ⟶ c) (h : f ≫ g = k) (σ : S.obj (op c)) :
    S.map f.op (S.map g.op σ) = S.map k.op σ := by
  rw [← Functor.map_comp_apply S g.op f.op σ, ← op_comp, h]

/-- Operators agree when their values on the vertices agree. -/
private theorem hom_ext_val {a b : ℕ} {f g : ⦋a⦌ ⟶ ⦋b⦌}
    (h : ∀ k : Fin (a + 1),
      ((f.toOrderHom k : Fin (b + 1)) : ℕ) = (g.toOrderHom k : Fin (b + 1))) :
    f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => Fin.ext (h k)))

/-- The vertices of a front face. -/
private theorem frontFace_val (p n : ℕ) (k : Fin (p + 1)) :
    (((frontFace p n).toOrderHom k : Fin (n + 1)) : ℕ) = min k.val n := rfl

/-- The vertices of a face. -/
private theorem delta_val {n : ℕ} (i : Fin (n + 2)) (k : Fin (n + 1)) :
    (((SimplexCategory.δ i).toOrderHom k : Fin (n + 2)) : ℕ) =
      if k.val < i.val then k.val else k.val + 1 := by
  change ((i.succAbove k : Fin (n + 2)) : ℕ) = _
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split <;> simp

/-- The first edge of a simplex. -/
private abbrev edgeVal (α : singularCochain N ℝ 1) {n : ℕ}
    (σ : (sing N) _⦋n⦌) : ℝ :=
  α ((sing N).map (frontFace 1 n).op σ)

/-- The cap product of a cochain with chains, the first edge times the face opposite to the
first vertex. -/
private def capChain (α : singularCochain N ℝ 1) (n : ℕ) :
    singularChain N (n + 1) →ₗ[ℤ] (relComplex N).X n :=
  Finsupp.linearCombination ℤ fun σ =>
    edgeVal α σ • relSingle ((sing N).δ 0 σ)

/-- The relative cap product is this cap product. -/
private theorem relativeCap_eq_capChain (α : singularCochain N ℝ 1) (μ : singularChain N 3) :
    relativeCap α μ = capChain α 2 μ := by
  rw [capChain, Finsupp.linearCombination_apply, relativeCap]
  refine Finsupp.sum_congr fun σ _ => ?_
  have hb : backFace 2 3 = SimplexCategory.δ (0 : Fin 4) := by
    ext k; fin_cases k <;> rfl
  rw [mul_smul, Int.cast_smul_eq_zsmul]
  change μ σ • edgeVal α σ •
    relSingle ((sing N).map (backFace 2 3).op σ) = _
  rw [hb]
  rfl

/-- Off a set sent into `∂N`, the image of a cap product vanishes. -/
private theorem map_capChain_eq_zero {n : ℕ} (α : singularCochain N ℝ 1) (r : C(N, N))
    (hr : MapsTo r ((𝓡∂ 3).boundary N) ((𝓡∂ 3).boundary N)) {S : Set N}
    (hS : MapsTo r S ((𝓡∂ 3).boundary N)) {u : singularChain N (n + 1)}
    (hu : u ∈ singularChainsIn N S (n + 1)) :
    ((relativeChainMap ℝ r (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hr).f n).hom
        (capChain α n u) = 0 := by
  rw [capChain, Finsupp.linearCombination_apply, map_finsuppSum]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  dsimp only
  rw [map_zsmul, map_smul, map_relSingle, relSingle_eq_zero fun t => ?_, smul_zero, smul_zero]
  rw [SingularSimplex.toMap_ofMap]
  refine hS ?_
  have hδ : SingularSimplex.toMap ((sing N).δ 0 σ) t =
      SingularSimplex.toMap σ (stdSimplex.map (0 : Fin (n + 2)).succAbove t) := by
    conv_lhs => rw [← SingularSimplex.ofMap_toMap σ, SingularSimplex.δ_ofMap,
      SingularSimplex.toMap_ofMap]
    rfl
  rw [hδ]
  exact (mem_singularChainsIn_iff u).1 hu σ hσ _

/-- The Leibniz rule for a cocycle. -/
private theorem d_capChain {α : singularCochain N ℝ 1} (hα : α ∈ singularCocyclesB ℝ N ℝ 1)
    (n : ℕ) (c : singularChain N (n + 2)) :
    ((relComplex N).d (n + 1) n).hom (capChain α (n + 1) c) =
      -capChain α n (singularChainBoundary N (n + 2) c) := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, map_zero, neg_zero]
  | add μ ν hμ hν => rw [map_add, map_add, map_add, map_add, hμ, hν, neg_add]
  | single σ a =>
    have hcoc : singularCoboundary ℝ N ℝ 1 α ((sing N).map (frontFace 2 (n + 2)).op σ) = 0 :=
      congrFun (LinearMap.mem_ker.1 hα) _
    simp only [singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk] at hcoc
    erw [Fin.sum_univ_three] at hcoc
    have e0 : (sing N).δ (0 : Fin 3) ((sing N).map (frontFace 2 (n + 2)).op σ) =
        (sing N).map (frontFace 1 (n + 1)).op ((sing N).δ (0 : Fin (n + 3)) σ) := by
      refine map_map_eq _ _ _ _ ?_ σ
      refine hom_ext_val fun k => ?_
      fin_cases k <;> simp [frontFace_val, delta_val]
    have e1 : (sing N).δ (1 : Fin 3) ((sing N).map (frontFace 2 (n + 2)).op σ) =
        (sing N).map (frontFace 1 (n + 1)).op ((sing N).δ (1 : Fin (n + 3)) σ) := by
      refine map_map_eq _ _ _ _ ?_ σ
      refine hom_ext_val fun k => ?_
      fin_cases k <;> simp [frontFace_val, delta_val]
    have e2 : ∀ j : Fin (n + 1), (sing N).δ (2 : Fin 3) ((sing N).map (frontFace 2 (n + 2)).op σ) =
        (sing N).map (frontFace 1 (n + 1)).op ((sing N).δ j.succ.succ σ) := fun j => by
      refine map_map_eq _ _ _ _ ?_ σ
      refine hom_ext_val fun k => ?_
      fin_cases k <;> simp [frontFace_val, delta_val]
    have e2' : (sing N).δ (2 : Fin 3) ((sing N).map (frontFace 2 (n + 2)).op σ) =
        (sing N).map (frontFace 1 (n + 2)).op σ := by
      refine map_map_eq_map (SimplexCategory.δ (2 : Fin 3)) _ _ ?_ σ
      refine hom_ext_val fun k => ?_
      fin_cases k <;> simp [frontFace_val, delta_val]
    have f1 : (sing N).δ (0 : Fin (n + 2)) ((sing N).δ (1 : Fin (n + 3)) σ) =
        (sing N).δ (0 : Fin (n + 2)) ((sing N).δ (0 : Fin (n + 3)) σ) := by
      refine map_map_eq _ _ _ _ ?_ σ
      exact (SimplexCategory.δ_comp_δ_self' (i := (0 : Fin (n + 2))) rfl).symm
    have f2 : ∀ j : Fin (n + 1), (sing N).δ (0 : Fin (n + 2)) ((sing N).δ j.succ.succ σ) =
        (sing N).δ j.succ ((sing N).δ (0 : Fin (n + 3)) σ) := fun j => by
      refine map_map_eq _ _ _ _ ?_ σ
      exact SimplexCategory.δ_comp_δ (Fin.zero_le _)
    have h : α ((sing N).δ (1 : Fin 3) ((sing N).map (frontFace 2 (n + 2)).op σ)) =
        α ((sing N).δ (0 : Fin 3) ((sing N).map (frontFace 2 (n + 2)).op σ)) +
          α ((sing N).δ (2 : Fin 3) ((sing N).map (frontFace 2 (n + 2)).op σ)) := by
      simp at hcoc
      linarith
    simp only [capChain, edgeVal, Finsupp.linearCombination_single,
      singularChainBoundary_single_succ, map_sum, map_zsmul, map_smul, d_relSingle]
    rw [Fin.sum_univ_succ (n := n + 1), Fin.sum_univ_succ (n := n + 1 + 1),
      Fin.sum_univ_succ (n := n + 1)]
    simp only [← Fin.succ_zero_eq_one] at f1 e1
    simp only [Fin.succ_zero_eq_one] at f1 e1 ⊢
    simp only [f1, f2, ← e0, ← e1, ← e2, ← e2']
    rw [h]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_succ, pow_zero, pow_one, pow_add, mul_neg,
      mul_one, neg_neg, neg_smul, one_smul, smul_add, Finset.smul_sum, Finset.sum_neg_distrib,
      smul_comm (α ((sing N).δ (2 : Fin 3) ((sing N).map (frontFace 2 (n + 2)).op σ))) (_ : ℤ),
      smul_comm a (_ : ℤ), smul_neg]
    simp only [← Int.cast_smul_eq_zsmul ℝ]
    push_cast
    module

/-- The value of a 0-cochain at the first vertex times the simplex. -/
private def vertexChain (g : singularCochain N ℝ 0) (n : ℕ) :
    singularChain N n →ₗ[ℤ] (relComplex N).X n :=
  Finsupp.linearCombination ℤ fun σ =>
    g ((sing N).map (frontFace 0 n).op σ) • relSingle σ

/-- The cap product with a coboundary. -/
private theorem capChain_coboundary (g : singularCochain N ℝ 0) (n : ℕ)
    (c : singularChain N (n + 1)) :
    capChain (singularCoboundary ℝ N ℝ 0 g) n c =
      vertexChain g n (singularChainBoundary N (n + 1) c) -
        ((relComplex N).d (n + 1) n).hom (vertexChain g (n + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add μ ν hμ hν =>
    rw [map_add, map_add, map_add, map_add, map_add, hμ, hν]
    abel
  | single σ a =>
    have v0 : ∀ j : Fin (n + 1), (sing N).map (frontFace 0 n).op ((sing N).δ j.succ σ) =
        (sing N).map (frontFace 0 (n + 1)).op σ := fun j => by
      refine map_map_eq_map _ (SimplexCategory.δ j.succ) _ ?_ σ
      refine hom_ext_val fun k => ?_
      fin_cases k; simp [frontFace_val, delta_val]
    have w0 : (sing N).δ (0 : Fin 2) ((sing N).map (frontFace 1 (n + 1)).op σ) =
        (sing N).map (frontFace 0 n).op ((sing N).δ (0 : Fin (n + 2)) σ) := by
      refine map_map_eq _ _ _ _ ?_ σ
      refine hom_ext_val fun k => ?_
      fin_cases k; simp [frontFace_val, delta_val]
    have w1 : (sing N).δ (1 : Fin 2) ((sing N).map (frontFace 1 (n + 1)).op σ) =
        (sing N).map (frontFace 0 (n + 1)).op σ := by
      refine map_map_eq_map (SimplexCategory.δ (1 : Fin 2)) _ _ ?_ σ
      refine hom_ext_val fun k => ?_
      fin_cases k; simp [frontFace_val, delta_val]
    simp only [capChain, vertexChain, edgeVal, Finsupp.linearCombination_single,
      singularChainBoundary_single_succ, map_sum, map_zsmul, map_smul, d_relSingle]
    rw [Fin.sum_univ_succ (n := n + 1), Fin.sum_univ_succ (n := n + 1)]
    simp only [singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk]
    erw [Fin.sum_univ_two]
    rw [w0, w1]
    simp only [v0, Fin.val_zero, Fin.val_one, Fin.val_succ,
      pow_zero, pow_one, pow_add, mul_neg, mul_one, neg_smul, one_smul, smul_add, Finset.smul_sum,
      Finset.sum_neg_distrib, smul_neg,
      smul_comm (g ((sing N).map (frontFace 0 (n + 1)).op σ)) (_ : ℤ), smul_comm a (_ : ℤ)]
    simp only [← Int.cast_smul_eq_zsmul ℝ]
    push_cast
    module

/-- The vertex chain of a chain in `∂N` vanishes. -/
private theorem vertexChain_eq_zero (g : singularCochain N ℝ 0) {n : ℕ} {u : singularChain N n}
    (hu : u ∈ singularChainsIn N ((𝓡∂ 3).boundary N) n) : vertexChain g n u = 0 := by
  rw [vertexChain, Finsupp.linearCombination_apply]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  dsimp only
  rw [relSingle_eq_zero ((mem_singularChainsIn_iff u).1 hu σ hσ), smul_zero, smul_zero]

/-- Cap products with one chain of two cohomologous cocycles have one class. -/
private theorem cycleClass_capChain_congr {μ : singularChain N 3}
    (hμ : singularChainBoundary N 3 μ ∈ singularChainsIn N ((𝓡∂ 3).boundary N) 2)
    {α α' : singularCochain N ℝ 1} (h : α' - α ∈ singularCoboundariesB ℝ N ℝ 1)
    (hc : IsCycle ℝ (relComplex N) 2 (capChain α 2 μ)) :
    cycleClass ℝ (relComplex N) 2 (capChain α' 2 μ) =
      cycleClass ℝ (relComplex N) 2 (capChain α 2 μ) := by
  obtain ⟨g, hg⟩ := LinearMap.mem_range.1 h
  have hadd : capChain α' 2 μ =
      capChain α 2 μ + capChain (singularCoboundary ℝ N ℝ 0 g) 2 μ := by
    simp only [capChain, Finsupp.linearCombination_apply, ← Finsupp.sum_add]
    refine Finsupp.sum_congr fun σ _ => ?_
    simp [edgeVal, hg, sub_smul, smul_sub]
  rw [hadd, capChain_coboundary, vertexChain_eq_zero g hμ, zero_sub, ← map_neg,
    cycleClass_add ℝ 2 _ _ hc (isCycle_d ℝ 2 _), cycleClass_d, add_zero]

/-! ### Independence of the fundamental cycle -/

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ 3) ∞ N]

/-- Cap products of a cocycle with two fundamental cycles have one class. -/
private theorem cycleClass_capChain_eq {o : Manifold.Orientation (𝓡∂ 3) N}
    {μ μ' : singularChain N 3} (hμ : Manifold.IsFundamentalCycle o μ)
    (hμ' : Manifold.IsFundamentalCycle o μ') {α : singularCochain N ℝ 1}
    (hα : α ∈ singularCocyclesB ℝ N ℝ 1) (hc : IsCycle ℝ (relComplex N) 2 (capChain α 2 μ))
    (hc' : IsCycle ℝ (relComplex N) 2 (capChain α 2 μ')) :
    cycleClass ℝ (relComplex N) 2 (capChain α 2 μ) =
      cycleClass ℝ (relComplex N) 2 (capChain α 2 μ') := by
  have : CompactSpace ((𝓡∂ 3).boundary N) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := N) (n := ∞) (by simp)).isCompact
  obtain ⟨c, -, hc₀, hend, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := N)
  let H := Manifold.collarCollapse hc₀
  let r : C(N, N) := ⟨fun x => H (1, x), by fun_prop⟩
  have hfix : ∀ (x : N) (t : unitInterval), x ∈ (𝓡∂ 3).boundary N → H (t, x) = x := by
    intro x t hx
    have := Manifold.collarCollapse_apply_zero hc₀ t ⟨x, hx⟩
    rwa [hend] at this
  have hr : MapsTo r ((𝓡∂ 3).boundary N) ((𝓡∂ 3).boundary N) := fun x hx => by
    change H (1, x) ∈ _
    rwa [hfix x 1 hx]
  let K : Set N := (c '' {q | Manifold.halfLineCoord q.1 < 1})ᶜ
  have hK : IsCompact K := (hc₀.isOpenMap _ (isOpen_lt
    (Manifold.continuous_halfLineCoord.comp continuous_fst)
      continuous_const)).isClosed_compl.isCompact
  have hKb : (𝓡∂ 3).boundary N ⊆ Kᶜ := fun x hx => by
    rw [compl_compl]
    exact ⟨(Manifold.halfLineMk 0, ⟨x, hx⟩), by
      rw [Set.mem_ofPred_eq, Manifold.halfLineCoord_mk_of_nonneg le_rfl]; exact one_pos, hend _⟩
  have hKi : ∀ x ∈ K, (𝓡∂ 3).IsInteriorPoint x := fun x hx =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).2 fun h => hKb h hx
  have hrK : MapsTo r Kᶜ ((𝓡∂ 3).boundary N) := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := not_not.1 hx
    change H (1, c q) ∈ _
    rw [Manifold.collarCollapse_one_apply_of_le hc₀ (le_of_lt hq), hend]
    exact q.2.2
  -- the two cycles differ by a boundary and a chain off `K`
  have hn := hμ.1
  obtain ⟨w, u, hu, hw⟩ :=
    (Manifold.isLocallyDetected_of_isInteriorPoint (I := 𝓡∂ 3) hn hK hKi).2
    (μ' - μ) (by
      rw [map_sub]
      exact singularChainsIn_mono hKb _ (Submodule.sub_mem _ hμ'.2.1 hμ.2.1))
    fun x hx => by
      obtain ⟨w, u, hu, hw⟩ := Manifold.IsLocalCycleAt.homologousRel hn (hKi x hx)
        (show Manifold.IsLocalCycleAt o μ x from hμ.2.2 x (hKi x hx))
        (show Manifold.IsLocalCycleAt o μ' x from hμ'.2.2 x (hKi x hx))
      exact ⟨-w, -u, Submodule.neg_mem _ hu, by rw [map_neg, hw]; abel⟩
  have hdiff : capChain α 2 μ - capChain α 2 μ' =
      -((relComplex N).d 3 2).hom (capChain α 3 w) + capChain α 2 u := by
    rw [d_capChain hα 2 w, neg_neg, hw, map_sub, map_sub, map_sub, map_zero]
    abel
  let f := relativeChainMap ℝ r (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hr
  have hid : (HomologicalComplex.homologyMap f 2).hom
      (cycleClass ℝ (relComplex N) 2 (capChain α 2 μ - capChain α 2 μ')) =
        cycleClass ℝ (relComplex N) 2 (capChain α 2 μ - capChain α 2 μ') := by
    have h := relativeHomology.map_eq_of_homotopy ℝ (f := ContinuousMap.id N) (g := r)
      (mapsTo_id _) hr ⟨fun p => H (p.2, p.1), by fun_prop⟩
      (fun x => H.map_zero_left x) (fun _ => rfl)
      (fun x hx t => by change H (t, x) ∈ _; rwa [hfix x t hx]) 2
    replace h := (relativeHomology.map_id ℝ (subset_univ _) (mapsTo_univ _ _)
      (mapsTo_id _) 2).symm.trans h
    exact (congrArg (fun φ => φ.hom (cycleClass ℝ (relComplex N) 2
      (capChain α 2 μ - capChain α 2 μ'))) h).symm
  rw [← sub_eq_zero, ← cycleClass_sub ℝ 2 _ _ hc hc', ← hid,
    homologyMap_cycleClass ℝ f 2 _ (IsCycle.sub ℝ 2 hc hc'), hdiff, map_add,
    map_capChain_eq_zero α r hr hrK hu, add_zero, ← map_neg]
  have hcomm := congrArg (fun φ => φ.hom (-capChain α 3 w)) (f.comm 3 2)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
  rw [← hcomm, cycleClass_d]

/-- **A class has at most one dual.** On a compact connected 3-manifold, with or without
boundary, the cap product with the fundamental class depends neither on the fundamental cycle
nor on the cocycle. -/
theorem IsRealLefschetzDual.unique [ConnectedSpace N] {x₀ : N}
    {o : Manifold.Orientation (𝓡∂ 3) N} {v : RealFirstCohomology N x₀}
    {z z' : relativeHomology ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N) (Set.subset_univ _) 2}
    (h : IsRealLefschetzDual o v z) (h' : IsRealLefschetzDual o v z') : z = z' := by
  have : PathConnectedSpace N := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  obtain ⟨μ, α, hμ, hα, hv, hc, rfl⟩ := h
  obtain ⟨μ', α', hμ', hα', hv', hc', rfl⟩ := h'
  have hclass : (Submodule.Quotient.mk ⟨α, hα⟩ : singularCohomologyB ℝ N ℝ 1) =
      Submodule.Quotient.mk ⟨α', hα'⟩ := by
    refine (singularCohomologyOneEquivHom ℝ N ℝ x₀).injective (AddMonoidHom.ext fun γ => ?_)
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ.toMul)
    obtain rfl :
        Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = γ := by
      rw [hp]; rfl
    rw [singularCohomologyOneEquivHom_mk, singularCohomologyOneEquivHom_mk]
    exact (hv p).trans (hv' p).symm
  have hb : α' - α ∈ singularCoboundariesB ℝ N ℝ 1 :=
    singularCohomologyB.mk_eq_zero_iff.1
      (show (Submodule.Quotient.mk (⟨α', hα'⟩ - ⟨α, hα⟩ : singularCocyclesB ℝ N ℝ 1) :
          singularCohomologyB ℝ N ℝ 1) = 0 by rw [Submodule.Quotient.mk_sub, hclass, sub_self])
  have hcyc : ∀ {β : singularCochain N ℝ 1}, β ∈ singularCocyclesB ℝ N ℝ 1 →
      ∀ {ν : singularChain N 3}, Manifold.IsFundamentalCycle o ν →
        IsCycle ℝ (relComplex N) 2 (capChain β 2 ν) := fun {β} hβ {ν} hν => by
    rw [isCycle_succ_iff, d_capChain hβ 1, neg_eq_zero, capChain,
      Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    dsimp only
    rw [relSingle_eq_zero fun t => ?_, smul_zero, smul_zero]
    have e : SingularSimplex.toMap ((sing N).δ 0 σ) t =
        SingularSimplex.toMap σ (stdSimplex.map (0 : Fin 3).succAbove t) := by
      conv_lhs => rw [← SingularSimplex.ofMap_toMap σ, SingularSimplex.δ_ofMap,
        SingularSimplex.toMap_ofMap]
      rfl
    rw [e]
    exact (mem_singularChainsIn_iff _).1 hν.2.1 σ hσ _
  simp only [relativeCap_eq_capChain]
  rw [cycleClass_capChain_eq hμ hμ' hα (hcyc hα hμ) (hcyc hα hμ'),
    cycleClass_capChain_congr hμ'.2.1 hb (hcyc hα hμ')]

end Manifold3

end
