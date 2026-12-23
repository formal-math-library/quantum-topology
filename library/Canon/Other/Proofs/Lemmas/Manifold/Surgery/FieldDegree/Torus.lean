import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree.Sweep

/-!
# The torus of differences of two cycles

For an edge and a chain of edges the differences of their points form a two-chain. For disjoint
cycles its degree is minus the sweep of a chain that one of them bounds; it vanishes when the
other is a boundary off the first and is symmetric.

## Main definitions

* `Canon.FieldDegree.differenceChain`

## Main results

* `Canon.FieldDegree.sweepDegree_eq_neg_sphereDegree`
* `Canon.FieldDegree.sphereDegree_differenceChain_boundary`
* `Canon.FieldDegree.sphereDegree_differenceChain_symm`
-/

noncomputable section

open Set Metric Topology

namespace Canon.FieldDegree

/-- The differences of the points of a one-chain and those of a chain of edges. -/
def differenceChain (l : singularChains (EuclideanSpace ℝ (Fin 3)) 1) : singularChains
    (EuclideanSpace ℝ (Fin 3)) 1 →+ singularChains (EuclideanSpace ℝ (Fin 3)) 2 :=
  evalChain fun e => pushChain (sweepMap e) 2 (prismChain (EuclideanSpace ℝ (Fin 3)) 1 1 l)

theorem differenceChain_toChain (l : singularChains (EuclideanSpace ℝ (Fin 3)) 1)
    (e : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1) :
    differenceChain l e.toChain = pushChain (sweepMap e) 2
        (prismChain (EuclideanSpace ℝ (Fin 3)) 1 1 l) :=
  evalChain_toChain _ e

variable {A K : Set (EuclideanSpace ℝ (Fin 3))} {l z : singularChains (EuclideanSpace ℝ (Fin 3)) 1}

theorem differenceChain_mem (hl : l ∈ chainsWithin K 1) (hz : z ∈ chainsWithin Kᶜ 1) :
    differenceChain l z ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2 := by
  refine map_mem_of_mem_chainsOf _ (fun e he => ?_) hz
  rw [differenceChain_toChain]
  exact sweep_prism_mem hl fun t => he ⟨t, rfl⟩

/-- The translates of a chain by the vertices of a chain of edges. -/
def endTranslates {n : ℕ} (c : singularChains (EuclideanSpace ℝ (Fin 3)) n) :
    singularChains (EuclideanSpace ℝ (Fin 3)) 0 →+ singularChains (EuclideanSpace ℝ (Fin 3)) n :=
  evalChain fun v => pushChain (translation (v (stdSimplex.vertex 0))) n c

theorem endTranslates_boundary {n : ℕ} (c : singularChains (EuclideanSpace ℝ (Fin 3)) n)
    (e : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1) :
    endTranslates c (singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 e.toChain) =
      pushChain (translation (e (stdSimplex.vertex 1))) n c -
        pushChain (translation (e (stdSimplex.vertex 0))) n c := by
  rw [singularBoundary_toChain]
  simp [Fin.sum_univ_two, endTranslates, SingularSimplex.face, stdSimplex.map_vertex,
    sub_eq_add_neg]

/-- For cycles the differences form a cycle. -/
theorem singularBoundary_differenceChain (hl : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 l = 0)
    (hz : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 z = 0) : singularBoundary
        (EuclideanSpace ℝ (Fin 3)) 1 (differenceChain l z) = 0 := by
  have h : (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1).comp (differenceChain l) =
      (endTranslates l).comp (singularBoundary (EuclideanSpace ℝ (Fin 3)) 0) :=
          singularChains_addHom_ext fun e => by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, differenceChain_toChain,
      endTranslates_boundary, ← pushChain_singularBoundary, singularBoundary_prismChain, hl,
      map_zero, sub_zero, map_sub, ← pushChain_comp, ← pushChain_comp, ← clampEdge_zero,
      ← clampEdge_one]
    rfl
  refine (DFunLike.congr_fun h z).trans ?_
  rw [AddMonoidHom.comp_apply, hz, map_zero]

/-- A chain sweeps along a cycle minus the degree of the differences from its boundary. -/
theorem sweepDegree_eq_neg_sphereDegree {S : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hS : S ∈ chainsWithin A 2)
    (hSK : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S ∈ chainsWithin K 1)
        (hzK : z ∈ chainsWithin Kᶜ 1)
    (hzA : z ∈ chainsOf (IsSweepEdge A K)) (hz : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 z =
        0) :
    sweepDegree S z = -sphereDegree (differenceChain
        (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S) z) := by
  let C : singularChains (EuclideanSpace ℝ (Fin 3)) 1 →+ singularChains (EuclideanSpace ℝ (Fin 3))
      3 :=
    evalChain fun e => pushChain (sweepMap e) 3 (prismChain (EuclideanSpace ℝ (Fin 3)) 1 2 S)
  let H : AddSubgroup (singularChains (EuclideanSpace ℝ (Fin 3)) 1) :=
    { carrier := {η | IsCycleAway ({0} : Set (EuclideanSpace ℝ (Fin 3))) (C η) ∧ sweepDegree S η =
        chainDegree 0 (C η)}
      zero_mem' := by
        simp only [mem_ofPred_eq, map_zero]
        exact ⟨isCycleAway_succ.2 (by rw [map_zero]; exact zero_mem _),
          (chainDegree_eq_zero_of_isNullAway (isNullAway_of_mem (zero_mem _))).symm⟩
      add_mem' := fun {x y} hx hy => by
        simp only [mem_ofPred_eq, map_add] at *
        refine ⟨?_, by rw [hx.2, hy.2, chainDegree_add hx.1 hy.1]⟩
        rw [IsCycleAway, map_add]
        exact add_mem hx.1 hy.1
      neg_mem' := fun {x} hx => by
        simp only [mem_ofPred_eq, map_neg] at *
        exact ⟨by simpa using hx.1.zsmul (-1), by rw [hx.2, chainDegree_neg hx.1]⟩ }
  obtain ⟨-, hdeg⟩ : z ∈ H := by
    refine chainsOf_le (H := H) (fun e he => ⟨?_, ?_⟩) hzA
    · show IsCycleAway ({0} : Set (EuclideanSpace ℝ (Fin 3))) (C e.toChain)
      rw [evalChain_toChain]
      exact isCycleAway_sweep hS hSK he
    · show _ = chainDegree 0 (C e.toChain)
      rw [evalChain_toChain, sweepDegree_toChain, sweepEdge]
  have hb : singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 (C z) =
      -differenceChain (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S) z := by
    have h : (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2).comp C = (endTranslates S).comp
        (singularBoundary (EuclideanSpace ℝ (Fin 3)) 0) -
        differenceChain (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S) :=
            singularChains_addHom_ext fun e => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply,
        endTranslates_boundary, differenceChain_toChain, evalChain_toChain, singularBoundary_sweep]
    refine (DFunLike.congr_fun h z).trans ?_
    rw [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, hz, map_zero, zero_sub]
  have hm := differenceChain_mem hSK hzK
  have hm0 := singularBoundary_differenceChain (singularBoundary_boundary S) hz
  rw [hdeg, ← sphereDegree_eq (neg_mem hm) hb, sphereDegree_neg hm hm0]

/-- The constant triangle at a point. -/
def constantTriangle {X : Type} [TopologicalSpace X] (x : X) : singularChains X 2 :=
  SingularSimplex.toChain (ContinuousMap.const _ x)

/-- The projected prism over the boundary of an edge consists of constant edges. -/
theorem fst_prism_boundary :
    pushChain ContinuousMap.fst 1 (prismChain (ClosedSimplex 1) 1 0
        (singularBoundary _ 0 (SingularSimplex.toChain (ContinuousMap.id (ClosedSimplex 1))))) =
      singularBoundary _ 1 (constantTriangle (stdSimplex.vertex 1)) -
        singularBoundary _ 1 (constantTriangle (stdSimplex.vertex 0)) := by
  have h : ∀ i : Fin 2, ∀ v : SingularSimplex (ClosedSimplex 1) 0,
      v = ContinuousMap.const _ (stdSimplex.vertex i) →
      pushChain ContinuousMap.fst 1 (prismChain (ClosedSimplex 1) 1 0 v.toChain) =
        singularBoundary _ 1 (constantTriangle (stdSimplex.vertex i)) := by
    rintro i _ rfl
    rw [prismChain_toChain, constantTriangle, singularBoundary_toChain]
    simp [FiniteGauge.prismSum, Fin.sum_univ_three, SingularSimplex.face, prismSimplex]
    rfl
  rw [singularBoundary_toChain, Fin.sum_univ_two, map_add, map_add, map_zsmul, map_zsmul,
    map_zsmul, map_zsmul, h 1 _ (ContinuousMap.ext fun t => ?_),
    h 0 _ (ContinuousMap.ext fun t => ?_)]
  · simp [sub_eq_add_neg]
  all_goals
    obtain rfl : t = stdSimplex.vertex 0 := Subsingleton.elim _ _
    exact stdSimplex.map_vertex _ _

/-- The projected prism over a cycle bounds in each set containing the cycle. -/
theorem exists_boundary_eq_fst_prism (hl : l ∈ chainsWithin K 1)
    (hl0 : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 l = 0) :
    ∃ c ∈ chainsWithin K 3,
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 c = pushChain ContinuousMap.fst 2
          (prismChain (EuclideanSpace ℝ (Fin 3)) 1 1 l) := by
  let ι : singularChains (ClosedSimplex 1) 1 :=
    SingularSimplex.toChain (ContinuousMap.id (ClosedSimplex 1))
  let P := pushChain ContinuousMap.fst 2 (prismChain (ClosedSimplex 1) 1 1 ι) +
    (constantTriangle (stdSimplex.vertex 1) - constantTriangle (stdSimplex.vertex 0))
  have hP : singularBoundary (ClosedSimplex 1) 1 P = 0 := by
    rw [map_add, map_sub, ← fst_prism_boundary, ← pushChain_singularBoundary,
      singularBoundary_prismChain, map_sub, map_sub, ← pushChain_comp, ← pushChain_comp]
    show pushChain (ContinuousMap.id _) 1 ι - pushChain (ContinuousMap.id _) 1 ι - _ + _ = 0
    simp [ι]
  have := subsingleton_reducedHomology_of_contractible (X := ClosedSimplex 1) (n := 2)
  obtain ⟨b, hb⟩ := reducedClass_eq_zero.1
    (Subsingleton.elim (reducedClass (⟨P, hP⟩ : reducedCycles (ClosedSimplex 1) _)) 0)
  let B : singularChains (EuclideanSpace ℝ (Fin 3)) 1 →+ singularChains (EuclideanSpace ℝ (Fin 3))
      3 := evalChain fun σ => pushChain σ 3 b
  let Q : singularChains (EuclideanSpace ℝ (Fin 3)) 0 →+ singularChains (EuclideanSpace ℝ (Fin 3))
      2 :=
    evalChain fun v => constantTriangle (v (stdSimplex.vertex 0))
  have h : (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2).comp B =
      (pushChain ContinuousMap.fst 2).comp (prismChain (EuclideanSpace ℝ (Fin 3)) 1 1) +
        Q.comp (singularBoundary (EuclideanSpace ℝ (Fin 3)) 0) := singularChains_addHom_ext fun σ
            => by
    rw [AddMonoidHom.comp_apply, evalChain_toChain, ← pushChain_singularBoundary, hb, map_add,
      AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [show σ.toChain = pushChain σ 1 ι by rw [pushChain_toChain, ContinuousMap.comp_id],
        ← pushChain_prismChain, ← pushChain_comp, ← pushChain_comp]
      rfl
    · rw [singularBoundary_toChain, map_sub, constantTriangle, constantTriangle,
        pushChain_toChain, pushChain_toChain]
      simp [Fin.sum_univ_two, Q, constantTriangle, SingularSimplex.face, stdSimplex.map_vertex,
        sub_eq_add_neg]
  refine ⟨B l, map_mem_of_mem_chainsOf _ (fun σ hσ => ?_) hl, (DFunLike.congr_fun h l).trans ?_⟩
  · rw [evalChain_toChain]
    exact pushChain_mem σ (fun x => hσ ⟨x, rfl⟩) b
  · rw [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hl0, map_zero,
      add_zero]

/-- The differences from a cycle have degree zero over a boundary missing it. -/
theorem sphereDegree_differenceChain_boundary (hl : l ∈ chainsWithin K 1)
    (hl0 : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 l = 0)
        {w : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hw : w ∈ chainsWithin Kᶜ 2) :
    sphereDegree (differenceChain l (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 w)) = 0 := by
  let D : singularChains (EuclideanSpace ℝ (Fin 3)) 2 →+ singularChains (EuclideanSpace ℝ (Fin 3))
      2 :=
    (differenceChain l).comp (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1)
  let H : AddSubgroup (singularChains (EuclideanSpace ℝ (Fin 3)) 2) :=
    { carrier := {u | (D u ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2 ∧
        singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (D u) = 0) ∧
        sphereDegree (D u) = 0}
      zero_mem' := by
        simp only [mem_ofPred_eq, map_zero, sphereDegree_zero, and_true]
        exact zero_mem _
      add_mem' := fun {x y} hx hy => by
        simp only [mem_ofPred_eq, map_add] at *
        exact ⟨⟨add_mem hx.1.1 hy.1.1, by rw [hx.1.2, hy.1.2, add_zero]⟩,
          by rw [sphereDegree_add hx.1.1 hx.1.2 hy.1.1 hy.1.2, hx.2, hy.2, add_zero]⟩
      neg_mem' := fun {x} hx => by
        simp only [mem_ofPred_eq, map_neg] at *
        exact ⟨⟨neg_mem hx.1.1, by rw [hx.1.2, neg_zero]⟩,
          by rw [sphereDegree_neg hx.1.1 hx.1.2, hx.2, neg_zero]⟩ }
  refine (chainsOf_le (H := H) (fun σ hσ => ?_) hw).2
  have hσw : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 σ.toChain ∈ chainsWithin Kᶜ 1 :=
    singularBoundary_mem_chainsWithin (toChain_mem_chainsOf hσ)
  have hm := differenceChain_mem hl hσw
  have hm0 := singularBoundary_differenceChain hl0 (singularBoundary_boundary σ.toChain)
  refine ⟨⟨hm, hm0⟩, ?_⟩
  have hD : D σ.toChain = pushChain (triangleMap σ) 2 (triangleSweep 1 l) := by
    rw [AddMonoidHom.comp_apply, singularBoundary_toChain, triangleSweep_apply, map_add, map_sub,
      ← pushChain_comp, ← pushChain_comp, ← pushChain_comp, triangleMap_comp_faceTime,
      triangleMap_comp_faceTime, triangleMap_comp_faceTime]
    simp [Fin.sum_univ_three, differenceChain_toChain, sub_eq_add_neg]
  have hσK : ∀ u, σ u ∉ K := fun u => hσ ⟨u, rfl⟩
  let Φ : C((EuclideanSpace ℝ (Fin 3)) × ClosedSimplex 2, (EuclideanSpace ℝ (Fin 3))) :=
    (translation (σ (stdSimplex.vertex 0))).comp ContinuousMap.fst
  rw [hD, sphereDegree_pushChain_eq_of_homotopy (g := Φ) (A := K ×ˢ univ)
    (triangleSweep_mem hl) (by rw [singularBoundary_triangleSweep, hl0, map_zero, neg_zero])
    ⟨fun q => q.2.1 - σ (triangleContraction (q.1, q.2.2)), by fun_prop⟩
    (fun q _ => by simp [triangleContraction_zero, triangleMap])
    (fun q _ => by simp [Φ, triangleContraction_one, translation])
    fun t q hq => sub_ne_zero.2 fun h => hσK _ (h ▸ hq.1)]
  obtain ⟨c, hc, hc0⟩ := exists_boundary_eq_fst_prism hl hl0
  have e : pushChain Φ 2 (triangleSweep 1 l) = singularBoundary (EuclideanSpace ℝ (Fin 3)) 2
      (pushChain (translation (σ (stdSimplex.vertex 0))) 3 c) := by
    rw [← pushChain_singularBoundary, hc0, triangleSweep_apply, map_add, map_sub,
      ← pushChain_comp, ← pushChain_comp, ← pushChain_comp, ← pushChain_comp]
    exact add_eq_right.2 (sub_eq_zero.2 rfl)
  rw [e]
  exact sphereDegree_boundary (pushChain_mem_chainsWithin _
    (show MapsTo (translation (σ (stdSimplex.vertex 0))) K ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))
        from
      fun _ hx => sub_ne_zero.2 fun h => hσK _ (h ▸ hx)) hc)

/-- Time and point of an edge agree along a map of vertices. -/
theorem clampEdge_straightSimplex (h : Fin 3 → Fin 2) (t : ClosedSimplex 2) :
    clampEdge (straightSimplex (fun k => ((h k : ℕ) : ℝ)) t) =
      affineSimplex (simplexVertex ∘ h) t := by
  have he : ((affineSimplex (simplexVertex ∘ h) t : ClosedSimplex 1) : Fin 2 → ℝ) 1 =
      straightSimplex (fun k => ((h k : ℕ) : ℝ)) t := by
    rw [straightSimplex_apply]
    show (∑ i, t i • ((simplexVertex (h i) : ClosedSimplex 1) : Fin 2 → ℝ)) 1 = _
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : h i = 0 ∨ h i = 1 := by omega
    rcases this with e | e <;> simp [e, simplexVertex]
  refine stdSimplexHomeomorphUnitInterval.injective ?_
  show stdSimplexHomeomorphUnitInterval (stdSimplexHomeomorphUnitInterval.symm _) = _
  rw [Homeomorph.apply_symm_apply]
  refine Subtype.ext ?_
  rw [← he]
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one
    ⟨(affineSimplex (simplexVertex ∘ h) t).2.1 1,
      stdSimplex.le_one (affineSimplex (simplexVertex ∘ h) t) 1⟩)

/-- Exchanging two edges negates the differences and reverses their orientation. -/
theorem differenceChain_toChain_symm (γ e : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1) :
    differenceChain γ.toChain e.toChain =
      -pushChain antipode 2 (differenceChain e.toChain γ.toChain) := by
  let u : Fin 2 → Fin 3 → Fin 2 := ![![0, 0, 1], ![0, 1, 1]]
  have hv : ∀ i : Fin 2, Prod.fst ∘ FiniteGauge.prismVertices (levelVertices 0 1)
        (levelVertices 1 1) i = simplexVertex ∘ u i ∧
      Prod.snd ∘ FiniteGauge.prismVertices (levelVertices 0 1) (levelVertices 1 1) i =
        fun k => ((u (1 - i) k : ℕ) : ℝ) := by
    intro i
    constructor <;> funext k <;> fin_cases i <;> fin_cases k <;>
      simp [FiniteGauge.prismVertices, levelVertices, u]
  have key : ∀ (a b : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1) (i : Fin 2)
      (t : ClosedSimplex 2),
      sweepMap b (prismSimplex a (FiniteGauge.prismVertices (levelVertices 0 1)
        (levelVertices 1 1) i) t) =
      a (affineSimplex (simplexVertex ∘ u i) t) -
        b (affineSimplex (simplexVertex ∘ u (1 - i)) t) := by
    intro a b i t
    show a (affineSimplex (Prod.fst ∘ _) t) - b (clampEdge (straightSimplex (Prod.snd ∘ _) t)) = _
    rw [(hv i).1, (hv i).2, clampEdge_straightSimplex]
  have e' : ∀ i : Fin 2, (sweepMap e).comp (prismSimplex γ (FiniteGauge.prismVertices
        (levelVertices 0 1) (levelVertices 1 1) i)) =
      antipode.comp ((sweepMap γ).comp (prismSimplex e (FiniteGauge.prismVertices
        (levelVertices 0 1) (levelVertices 1 1) (1 - i)))) := by
    intro i
    refine ContinuousMap.ext fun t => ?_
    show sweepMap e (prismSimplex γ _ t) = -sweepMap γ (prismSimplex e _ t)
    rw [key, key, sub_sub_cancel, neg_sub]
  simp only [differenceChain_toChain, prismChain_toChain, FiniteGauge.prismSum, map_sum, map_zsmul,
    pushChain_toChain, e']
  simp [Fin.sum_univ_two]

/-- The degree of the differences is symmetric. -/
theorem sphereDegree_differenceChain_symm (hl : l ∈ chainsWithin K 1)
    (hl0 : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 l = 0) (hz : z ∈ chainsWithin Kᶜ 1)
    (hz0 : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 z = 0) :
    sphereDegree (differenceChain l z) = sphereDegree (differenceChain z l) := by
  have h : differenceChain l z = -pushChain antipode 2 (differenceChain z l) := by
    have h1 : ∀ e : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1, ∀ y, differenceChain y e.toChain =
        -pushChain antipode 2 (differenceChain e.toChain y) := fun e y => by
      rw [differenceChain_toChain]
      refine DFunLike.congr_fun (singularChains_addHom_ext
        (f := (pushChain (sweepMap e) 2).comp (prismChain (EuclideanSpace ℝ (Fin 3)) 1 1))
        (g := -((pushChain antipode 2).comp (differenceChain e.toChain))) fun γ => ?_) y
      exact (differenceChain_toChain _ e).symm.trans (differenceChain_toChain_symm γ e)
    let F : singularChains (EuclideanSpace ℝ (Fin 3)) 1 →+ singularChains
        (EuclideanSpace ℝ (Fin 3)) 1 →+ singularChains (EuclideanSpace ℝ (Fin 3)) 2 :=
      AddMonoidHom.mk' differenceChain fun a b => singularChains_addHom_ext fun e => by
        simp [differenceChain_toChain]
    exact DFunLike.congr_fun (singularChains_addHom_ext (f := F l)
      (g := -(pushChain antipode 2).comp (F.flip l)) fun e => h1 e l) z
  have hl' : l ∈ chainsWithin (Kᶜ)ᶜ 1 := by rwa [compl_compl]
  have hm := differenceChain_mem hz hl'
  have hm0 := singularBoundary_differenceChain hz0 hl0
  rw [h, sphereDegree_neg (pushChain_mem_chainsWithin _ mapsTo_antipode hm)
    (by rw [← pushChain_singularBoundary, hm0, map_zero]), sphereDegree_antipode hm hm0, neg_neg]

end Canon.FieldDegree

end
