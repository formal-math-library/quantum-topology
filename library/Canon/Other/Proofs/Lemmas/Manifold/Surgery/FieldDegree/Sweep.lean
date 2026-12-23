import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree.Sphere
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Prism

/-!
# Sweeps of chains along edges

The degree swept by a two-chain along an edge is that of the difference map on the prism over the
chain. It is additive, vanishes on boundaries of triangles off the boundary of the chain, and on
cycles it is the change of the number of times that they enclose the ends.

## Main definitions

* `Canon.FieldDegree.sweepDegree`

## Main results

* `Canon.FieldDegree.sweepDegree_boundary`
* `Canon.FieldDegree.sweepDegree_cycle`
-/

noncomputable section

open Set Metric Topology

namespace Canon.FieldDegree

/-- The point of the standard edge at a given time, times outside the interval being moved to its
ends. -/
def clampEdge : C(ℝ, ClosedSimplex 1) where
  toFun s := stdSimplexHomeomorphUnitInterval.symm (projIcc 0 1 zero_le_one s)
  continuous_toFun := stdSimplexHomeomorphUnitInterval.symm.continuous.comp continuous_projIcc

theorem clampEdge_zero : clampEdge 0 = stdSimplex.vertex 0 := by
  show stdSimplexHomeomorphUnitInterval.symm (projIcc 0 1 zero_le_one 0) = _
  rw [projIcc_left]
  exact (Homeomorph.symm_apply_eq _).2 stdSimplexHomeomorphUnitInterval_zero.symm

theorem clampEdge_one : clampEdge 1 = stdSimplex.vertex 1 := by
  show stdSimplexHomeomorphUnitInterval.symm (projIcc 0 1 zero_le_one 1) = _
  rw [projIcc_right]
  exact (Homeomorph.symm_apply_eq _).2 stdSimplexHomeomorphUnitInterval_one.symm

/-- The difference from the point of an edge at a given time, times outside the interval being
moved to its ends. -/
def sweepMap (e : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1) :
    C((EuclideanSpace ℝ (Fin 3)) × ℝ, (EuclideanSpace ℝ (Fin 3))) where
  toFun q := q.1 - e (clampEdge q.2)
  continuous_toFun := continuous_fst.sub
    (e.continuous.comp (clampEdge.continuous.comp continuous_snd))

/-- The degree swept by a two-chain along an edge. -/
def sweepEdge (S : singularChains (EuclideanSpace ℝ (Fin 3)) 2)
    (e : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1) : ℤ :=
  chainDegree 0 (pushChain (sweepMap e) 3 (prismChain (EuclideanSpace ℝ (Fin 3)) 1 2 S))

/-- The degree swept by a two-chain along a chain of edges. -/
def sweepDegree (S : singularChains (EuclideanSpace ℝ (Fin 3)) 2) : singularChains
    (EuclideanSpace ℝ (Fin 3)) 1 →+ ℤ :=
  evalChain (sweepEdge S)

@[simp]
theorem sweepDegree_toChain (S : singularChains (EuclideanSpace ℝ (Fin 3)) 2)
    (e : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1) :
    sweepDegree S e.toChain = sweepEdge S e :=
  evalChain_toChain _ e

/-- The edges along which chains of `A` with boundary in `K` sweep: they avoid `K` and have their
ends off `A`. -/
def IsSweepEdge (A K : Set (EuclideanSpace ℝ (Fin 3)))
    (e : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  e (stdSimplex.vertex 0) ∉ A ∧ e (stdSimplex.vertex 1) ∉ A ∧ ∀ t, e t ∉ K

/-- Additive maps that agree on the simplices with a property agree on the chains made of them. -/
theorem addHom_eq_of_chainsOf {X : Type} [TopologicalSpace X] {n : ℕ}
    {P : SingularSimplex X n → Prop} {G : Type} [AddCommGroup G]
    {f g : singularChains X n →+ G} (h : ∀ σ, P σ → f σ.toChain = g σ.toChain)
    {c : singularChains X n} (hc : c ∈ chainsOf P) : f c = g c :=
  chainsOf_le (H := f.eqLocus g) h hc

/-- The boundary of the chain that sweeps. -/
theorem singularBoundary_sweep (S : singularChains (EuclideanSpace ℝ (Fin 3)) 2)
    (e : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1) :
    singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 (pushChain (sweepMap e) 3
        (prismChain (EuclideanSpace ℝ (Fin 3)) 1 2 S)) =
      pushChain (translation (e (stdSimplex.vertex 1))) 2 S -
      pushChain (translation (e (stdSimplex.vertex 0))) 2 S -
      pushChain (sweepMap e) 2 (prismChain (EuclideanSpace ℝ (Fin 3)) 1 1
          (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S)) := by
  rw [← pushChain_singularBoundary, singularBoundary_prismChain, map_sub, map_sub,
    ← pushChain_comp, ← pushChain_comp, ← clampEdge_zero, ← clampEdge_one]
  rfl

variable {A K : Set (EuclideanSpace ℝ (Fin 3))} {S S' : singularChains (EuclideanSpace ℝ (Fin 3)) 2}

theorem translation_mem_of_notMem (hS : S ∈ chainsWithin A 2) {p : (EuclideanSpace ℝ (Fin 3))}
    (hp : p ∉ A) :
    pushChain (translation p) 2 S ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2 :=
  pushChain_mem_chainsWithin _ (B := ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))))
    (fun _ hx => sub_ne_zero.2 fun h => hp (by rwa [h] at hx)) hS

theorem sweep_prism_mem {n : ℕ} {c : singularChains (EuclideanSpace ℝ (Fin 3)) n}
    (hc : c ∈ chainsWithin K n)
    {e : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1} (he : ∀ t, e t ∉ K) :
    pushChain (sweepMap e) (n + 1) (prismChain (EuclideanSpace ℝ (Fin 3)) 1 n c) ∈
      chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) (n + 1) :=
  pushChain_mem_chainsWithin _ (B := ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))))
    (fun _ hq => sub_ne_zero.2 fun h => he _ (h ▸ hq.1)) (prismChain_mem_chainsWithin 1 hc)

/-- The chain that sweeps is a cycle away from the origin. -/
theorem isCycleAway_sweep (hS : S ∈ chainsWithin A 2)
    (hSK : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S ∈ chainsWithin K 1)
        {e : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1}
    (he : IsSweepEdge A K e) :
    IsCycleAway ({0} : Set (EuclideanSpace ℝ (Fin 3)))
        (pushChain (sweepMap e) 3 (prismChain (EuclideanSpace ℝ (Fin 3)) 1 2 S)) := by
  rw [isCycleAway_succ, singularBoundary_sweep]
  exact sub_mem (sub_mem (translation_mem_of_notMem hS he.2.1)
    (translation_mem_of_notMem hS he.1)) (sweep_prism_mem hSK he.2.2)

/-- Sweeps are additive in the chain that sweeps. -/
theorem sweepDegree_add_left (hS : S ∈ chainsWithin A 2)
    (hSK : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S ∈ chainsWithin K 1)
        (hS' : S' ∈ chainsWithin A 2)
    (hS'K : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S' ∈ chainsWithin K 1)
        {η : singularChains (EuclideanSpace ℝ (Fin 3)) 1}
    (hη : η ∈ chainsOf (IsSweepEdge A K)) :
    sweepDegree (S + S') η = sweepDegree S η + sweepDegree S' η := by
  refine addHom_eq_of_chainsOf (g := sweepDegree S + sweepDegree S') (fun e he => ?_) hη
  simp only [AddMonoidHom.add_apply, sweepDegree_toChain, sweepEdge, map_add]
  exact chainDegree_add (isCycleAway_sweep hS hSK he) (isCycleAway_sweep hS' hS'K he)

/-- A chain that the edges avoid sweeps nothing. -/
theorem sweepDegree_eq_zero_of_avoid (hS : S ∈ chainsWithin K 2)
    {η : singularChains (EuclideanSpace ℝ (Fin 3)) 1}
    (hη : η ∈ chainsOf (IsSweepEdge A K)) : sweepDegree S η = 0 := by
  refine addHom_eq_of_chainsOf (g := 0) (fun e he => ?_) hη
  rw [sweepDegree_toChain, AddMonoidHom.zero_apply]
  exact chainDegree_eq_zero_of_isNullAway (isNullAway_of_mem (sweep_prism_mem hS he.2.2))

/-- The point of the `j`th face of the standard triangle at a given time. -/
def faceTime (j : Fin 3) : C((EuclideanSpace ℝ (Fin 3)) × ℝ, (EuclideanSpace ℝ (Fin 3)) ×
    ClosedSimplex 2) :=
  ContinuousMap.fst.prodMk
    (((⟨stdSimplex.map j.succAbove, stdSimplex.continuous_map _⟩ :
      C(ClosedSimplex 1, ClosedSimplex 2)).comp clampEdge).comp ContinuousMap.snd)

/-- The difference from the point of a triangle. -/
def triangleMap (σ : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 2) :
    C((EuclideanSpace ℝ (Fin 3)) × ClosedSimplex 2, (EuclideanSpace ℝ (Fin 3))) :=
  ⟨fun q => q.1 - σ q.2, continuous_fst.sub (σ.continuous.comp continuous_snd)⟩

theorem triangleMap_comp_faceTime (σ : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 2) (j : Fin 3) :
    (triangleMap σ).comp (faceTime j) = sweepMap (σ.face j) :=
  ContinuousMap.ext fun _ => rfl

/-- The contraction of the standard triangle to its first vertex. -/
def triangleContraction : C(unitInterval × ClosedSimplex 2, ClosedSimplex 2) where
  toFun q := ⟨(1 - (q.1 : ℝ)) • (q.2 : Fin 3 → ℝ) +
      (q.1 : ℝ) • ((stdSimplex.vertex 0 : ClosedSimplex 2) : Fin 3 → ℝ),
    convex_stdSimplex ℝ (Fin 3) q.2.2 (stdSimplex.vertex 0 : ClosedSimplex 2).2
      (sub_nonneg.2 q.1.2.2) q.1.2.1 (sub_add_cancel _ _)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const)

theorem triangleContraction_zero (u : ClosedSimplex 2) : triangleContraction (0, u) = u := by
  apply Subtype.ext
  show (1 - (0 : ℝ)) • (u : Fin 3 → ℝ) + (0 : ℝ) • _ = _
  simp only [sub_zero, one_smul, zero_smul, add_zero]
  rfl

theorem triangleContraction_one (u : ClosedSimplex 2) :
    triangleContraction (1, u) = stdSimplex.vertex 0 := by
  apply Subtype.ext
  show (1 - (1 : ℝ)) • (u : Fin 3 → ℝ) + (1 : ℝ) • _ = _
  simp only [sub_self, one_smul, zero_smul, zero_add]
  rfl

/-- The prisms over the faces of the standard triangle, with their signs. -/
def triangleSweep (n : ℕ) :
    singularChains (EuclideanSpace ℝ (Fin 3)) n →+ singularChains
        ((EuclideanSpace ℝ (Fin 3)) × ClosedSimplex 2) (n + 1) :=
  ∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • (pushChain (faceTime j) (n + 1)).comp
      (prismChain (EuclideanSpace ℝ (Fin 3)) 1 n)

theorem triangleSweep_apply {n : ℕ} (c : singularChains (EuclideanSpace ℝ (Fin 3)) n) :
    triangleSweep n c = pushChain (faceTime 0) (n + 1)
        (prismChain (EuclideanSpace ℝ (Fin 3)) 1 n c) -
      pushChain (faceTime 1) (n + 1) (prismChain (EuclideanSpace ℝ (Fin 3)) 1 n c) +
        pushChain (faceTime 2) (n + 1) (prismChain (EuclideanSpace ℝ (Fin 3)) 1 n c) := by
  simp [triangleSweep, Fin.sum_univ_three, sub_eq_add_neg]

/-- The ends cancel round the triangle. -/
theorem singularBoundary_triangleSweep {n : ℕ} (c : singularChains (EuclideanSpace ℝ (Fin 3))
    (n + 1)) :
    singularBoundary _ (n + 1) (triangleSweep (n + 1) c) =
      -triangleSweep n (singularBoundary (EuclideanSpace ℝ (Fin 3)) n c) := by
  have h : ∀ (j : Fin 3) (h : ℝ) (i : Fin 2), clampEdge h = stdSimplex.vertex i →
      (faceTime j).comp ((ContinuousMap.id (EuclideanSpace ℝ (Fin 3))).prodMk
          (ContinuousMap.const _ h)) =
        (ContinuousMap.id (EuclideanSpace ℝ (Fin 3))).prodMk
          (ContinuousMap.const _ (stdSimplex.vertex (j.succAbove i))) := by
    intro j h i hi
    refine ContinuousMap.ext fun x => Prod.ext rfl ?_
    show stdSimplex.map j.succAbove (clampEdge h) = _
    rw [hi, stdSimplex.map_vertex]
    rfl
  simp only [triangleSweep_apply, map_add, map_sub, ← pushChain_singularBoundary,
    singularBoundary_prismChain, ← pushChain_comp, h _ 1 1 clampEdge_one,
    h _ 0 0 clampEdge_zero]
  simp only [show (0 : Fin 3).succAbove (1 : Fin 2) = 2 from rfl,
    show (0 : Fin 3).succAbove (0 : Fin 2) = 1 from rfl,
    show (1 : Fin 3).succAbove (1 : Fin 2) = 2 from rfl,
    show (1 : Fin 3).succAbove (0 : Fin 2) = 0 from rfl,
    show (2 : Fin 3).succAbove (1 : Fin 2) = 1 from rfl,
    show (2 : Fin 3).succAbove (0 : Fin 2) = 0 from rfl]
  abel

theorem triangleSweep_mem {n : ℕ} {c : singularChains (EuclideanSpace ℝ (Fin 3)) n}
    (hc : c ∈ chainsWithin A n) :
    triangleSweep n c ∈ chainsWithin (A ×ˢ univ) (n + 1) := by
  have h : ∀ j, pushChain (faceTime j) (n + 1) (prismChain (EuclideanSpace ℝ (Fin 3)) 1 n c) ∈
      chainsWithin (A ×ˢ univ) (n + 1) := fun j =>
    pushChain_mem_chainsWithin _ (B := A ×ˢ (univ : Set (ClosedSimplex 2)))
      (fun q hq => ⟨hq.1, mem_univ _⟩)
      (prismChain_mem_chainsWithin 1 hc)
  rw [triangleSweep_apply]
  exact add_mem (sub_mem (h 0) (h 1)) (h 2)

/-- Sweeps vanish on boundaries of triangles. -/
theorem sweepDegree_boundary (hS : S ∈ chainsWithin A 2)
    (hSK : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S ∈ chainsWithin K 1)
        {w : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hw : w ∈ chainsOf fun σ : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 2 =>
      (∀ j, σ (stdSimplex.vertex j) ∉ A) ∧ ∀ t, σ t ∉ K) :
    sweepDegree S (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 w) = 0 := by
  refine addHom_eq_of_chainsOf (f := (sweepDegree S).comp
      (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1)) (g := 0)
    (fun σ hσ => ?_) hw
  have hedge : ∀ j : Fin 3, IsSweepEdge A K (σ.face j) := by
    refine fun j => ⟨?_, ?_, fun t => hσ.2 _⟩
    all_goals
      show σ (stdSimplex.map j.succAbove _) ∉ A
      rw [stdSimplex.map_vertex]
      exact hσ.1 _
  have hcomp : ∀ j : Fin 3, sweepEdge S (σ.face j) =
      chainDegree 0 (pushChain (triangleMap σ) 3
        (pushChain (faceTime j) 3 (prismChain (EuclideanSpace ℝ (Fin 3)) 1 2 S))) := fun j => by
    rw [sweepEdge, ← pushChain_comp, triangleMap_comp_faceTime]
  have hc : ∀ j : Fin 3, IsCycleAway ({0} : Set (EuclideanSpace ℝ (Fin 3)))
      (pushChain (triangleMap σ) 3 (pushChain (faceTime j) 3
          (prismChain (EuclideanSpace ℝ (Fin 3)) 1 2 S))) := fun j => by
    rw [← pushChain_comp, triangleMap_comp_faceTime]
    exact isCycleAway_sweep hS hSK (hedge j)
  have hsum : sweepDegree S (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 σ.toChain) =
      chainDegree 0 (pushChain (triangleMap σ) 3 (triangleSweep 2 S)) := by
    rw [triangleSweep_apply, map_add, map_sub, chainDegree_add (isCycleAway_sub (hc 0) (hc 1))
      (hc 2), chainDegree_sub (hc 0) (hc 1), ← hcomp, ← hcomp, ← hcomp, singularBoundary_toChain]
    simp [Fin.sum_univ_three, sub_eq_add_neg]
  let H : C(unitInterval × ((EuclideanSpace ℝ (Fin 3)) × ClosedSimplex 2),
      (EuclideanSpace ℝ (Fin 3))) :=
    ⟨fun q => q.2.1 - σ (triangleContraction (q.1, q.2.2)), by fun_prop⟩
  let Φ : C((EuclideanSpace ℝ (Fin 3)) × ClosedSimplex 2, (EuclideanSpace ℝ (Fin 3))) :=
    (translation (σ (stdSimplex.vertex 0))).comp ContinuousMap.fst
  rw [AddMonoidHom.comp_apply, hsum, AddMonoidHom.zero_apply,
    chainDegree_pushChain_eq_of_homotopy (g := Φ) (B := K ×ˢ univ)
      (by rw [singularBoundary_triangleSweep]; exact neg_mem (triangleSweep_mem hSK)) H
      (fun q _ => by simp [H, triangleContraction_zero, triangleMap])
      (fun q _ => by simp [H, Φ, triangleContraction_one, translation])
      fun t q hq => sub_ne_zero.2 fun h => hσ.2 _ (h ▸ hq.1)]
  exact chainDegree_eq_zero_of_isNullAway (isNullAway_of_mem (pushChain_mem_chainsWithin Φ
    (B := ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))) (fun q hq => sub_ne_zero.2 fun h => hσ.1 0
        (h ▸ hq.1))
    (triangleSweep_mem hS)))

/-- A cycle sweeps the change of the number of times that it encloses the ends. -/
theorem sweepDegree_cycle (hS : S ∈ chainsWithin A 2)
    (hS0 : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S = 0)
    {η : singularChains (EuclideanSpace ℝ (Fin 3)) 1}
    (hη : η ∈ chainsOf fun e : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1 =>
      e (stdSimplex.vertex 0) ∉ A ∧ e (stdSimplex.vertex 1) ∉ A) :
    sweepDegree S η =
      evalChain (fun v : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 0 => windingNumber S
          (v (stdSimplex.vertex 0)))
        (singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 η) := by
  refine addHom_eq_of_chainsOf (f := sweepDegree S)
    (g := (evalChain fun v : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 0 =>
      windingNumber S (v (stdSimplex.vertex 0))).comp
          (singularBoundary (EuclideanSpace ℝ (Fin 3)) 0)) (fun e he => ?_) hη
  have hm : ∀ p, p ∉ A → pushChain (translation p) 2 S ∈ chainsWithin
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2 ∧
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (pushChain (translation p) 2 S) = 0 := fun p hp
          =>
    ⟨translation_mem_of_notMem hS hp, by rw [← pushChain_singularBoundary, hS0, map_zero]⟩
  have hb := singularBoundary_sweep S e
  rw [hS0, map_zero, map_zero, sub_zero] at hb
  rw [sweepDegree_toChain, sweepEdge, ← sphereDegree_eq
      (sub_mem (hm _ he.2).1 (hm _ he.1).1) hb,
    sphereDegree_sub (hm _ he.2).1 (hm _ he.2).2 (hm _ he.1).1 (hm _ he.1).2,
    AddMonoidHom.comp_apply, singularBoundary_toChain]
  simp [Fin.sum_univ_two, windingNumber, SingularSimplex.face, stdSimplex.map_vertex,
    sub_eq_add_neg]

end Canon.FieldDegree

end
