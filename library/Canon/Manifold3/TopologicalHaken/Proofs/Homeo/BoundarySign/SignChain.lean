/-
The chain of the signed tetrahedra of a list and its boundary.
-/
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.SignSearch
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.BoundarySign.ClassSum
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.BoundarySign.PieceSurface
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.Signs

/-!
# The chain of signed tetrahedra

The signs make the straight tetrahedra of a list a singular chain.  Its boundary is the signed sum
of the sides, which near a point of a class is the chain of that class.

## Main definitions and results

* `LowDimensionalTopology.BoundarySign.labelSimplex`, `signChain`, `sideChain`.
* `LowDimensionalTopology.BoundarySign.boundary_signChain`.
* `LowDimensionalTopology.BoundarySign.homologousRel_sideChain`.
-/

open AlgebraicTopology CategoryTheory Simplicial Set Topology
open LowDimensionalTopology.ListedGroup
open Manifold3 (tetrahedraSpace IsTetrahedronList)
open NormalSurfaces (tetraList)
open NormalSurfaces.Conjugacy (labelPoint labelPoint_mem faceSet faceSet_subset mem_faceSet
  convex_faceSet mem_tetrahedraSpace)

noncomputable section

namespace LowDimensionalTopology.BoundarySign

variable {n m : ℕ} {S S' : Set (Fin (n + 1) → ℝ)} {w : List ℕ}

/-- The point with given weights at listed labels. -/
def simplexPoint (n : ℕ) (w : List ℕ) (t : stdSimplex ℝ (Fin (m + 1))) : Fin (n + 1) → ℝ :=
  ∑ i, t i • labelPoint n (w.getD i 0)

open scoped Classical in
/-- The straight singular simplex on listed labels in a set; zero when it leaves the set. -/
def labelSimplex (m : ℕ) (S : Set (Fin (n + 1) → ℝ)) (w : List ℕ) : singularChain S m :=
  if h : ∀ t : stdSimplex ℝ (Fin (m + 1)), simplexPoint n w t ∈ S then
    Finsupp.single (SingularSimplex.ofMap ⟨fun t => ⟨simplexPoint n w t, h t⟩,
      Continuous.subtype_mk (continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_subtype_val).smul continuous_const) _⟩) 1
  else 0

/-- The simplex in a larger set. -/
theorem push_labelSimplex (h : ∀ t : stdSimplex ℝ (Fin (m + 1)), simplexPoint n w t ∈ S)
    (f : C(S, S')) (hf : ∀ p, (f p : Fin (n + 1) → ℝ) = p) :
    singularChainPush m f (labelSimplex m S w) = labelSimplex m S' w := by
  have h' : ∀ t : stdSimplex ℝ (Fin (m + 1)), simplexPoint n w t ∈ S' := fun t => by
    have := (f ⟨_, h t⟩).2
    rwa [hf] at this
  rw [labelSimplex, labelSimplex, dif_pos h, dif_pos h', singularChainPush_single]
  exact congrArg (fun σ => Finsupp.single σ (1 : ℤ))
    (SingularSimplex.ext_toMap fun t => Subtype.ext (hf _))

/-- The weights of the labels of a member stay in its face. -/
theorem simplexPoint_mem_faceSet {M : List ℕ} (hw : w.length = m + 1)
    (hle : ∀ a ∈ w, a ≤ n) (hsub : w ⊆ M) (t : stdSimplex ℝ (Fin (m + 1))) :
    simplexPoint n w t ∈ faceSet n M :=
  (convex_faceSet n M).sum_mem (fun i _ => stdSimplex.zero_le t i) (stdSimplex.sum_eq_one t)
    fun i _ => by
      have hi : w.getD (i : ℕ) 0 ∈ w := by
        rw [List.getD_eq_getElem _ _ (by omega : (i : ℕ) < w.length)]
        exact List.getElem_mem _
      exact labelPoint_mem (hle _ hi) (hsub hi)

variable {c : ℕ × List (List ℕ)} {s : List Bool}

/-- A tetrahedron of the list lies in the space. -/
theorem simplexPoint_mem_space (hd : IsTetrahedronList c) {l : List ℕ} (hl : l ∈ tetraList c)
    (hsub : w ⊆ l) (hw : w.length = m + 1) (t : stdSimplex ℝ (Fin (m + 1))) :
    simplexPoint c.1 w t ∈ tetrahedraSpace c := by
  obtain ⟨k, hk, hmem, -, -⟩ := exists_member_of_mem_tetraList hd hl
  exact faceSet_subset hk (List.Subset.refl k) (simplexPoint_mem_faceSet hw
    (fun a ha => ((hd k hk).2.2 a ((hmem a).1 (hsub ha))).2)
    (fun a ha => (hmem a).1 (hsub ha)) t)

/-- A side lies in the space of the sides. -/
theorem simplexPoint_mem_sides {u : List ℕ} (hu : u ∈ sideList c)
    (t : stdSimplex ℝ (Fin 3)) : simplexPoint c.1 u t ∈ tetrahedraSpace (c.1, sideList c) := by
  obtain ⟨a, b, e, ⟨ha, hb, he⟩, -, rfl⟩ := mem_sideList.1 hu
  exact faceSet_subset (c := (c.1, sideList c)) hu (List.Subset.refl _)
    (simplexPoint_mem_faceSet rfl (by simp; omega) (List.Subset.refl _) t)

/-- The labels of a face are labels of the tetrahedron. -/
theorem faceWithout_subset {l : List ℕ} (h4 : l.length = 4) (j : Fin 4) : faceWithout l j ⊆ l := by
  obtain ⟨a, b, d, e, rfl⟩ : ∃ a b d e, l = [a, b, d, e] := by
    match l, h4 with
    | [a, b, d, e], _ => exact ⟨a, b, d, e, rfl⟩
  intro x hx
  fin_cases j <;> simp [faceWithout] at hx ⊢ <;> tauto

/-- The labels of a face at a place. -/
theorem getD_faceWithout (l : List ℕ) (j : Fin 4) (i : Fin 3) :
    (faceWithout l j).getD i 0 = l.getD (j.succAbove i) 0 := by
  fin_cases j <;> fin_cases i <;> simp [faceWithout] <;> rfl

/-- The boundary of a straight tetrahedron. -/
theorem boundary_labelSimplex (hd : IsTetrahedronList c) {l : List ℕ} (hl : l ∈ tetraList c) :
    singularChainBoundary _ 3 (labelSimplex 3 (tetrahedraSpace c) l) =
      ∑ j : Fin 4, ((-1 : ℤ) ^ (j : ℕ)) •
        labelSimplex 2 (tetrahedraSpace c) (faceWithout l j) := by
  obtain ⟨-, -, -, -, h4⟩ := exists_member_of_mem_tetraList hd hl
  have h : ∀ t : stdSimplex ℝ (Fin 4), simplexPoint c.1 l t ∈ tetrahedraSpace c :=
    simplexPoint_mem_space hd hl (List.Subset.refl l) h4
  have hface : ∀ j, (faceWithout l j).length = 3 := fun j => by fin_cases j <;> rfl
  rw [labelSimplex, dif_pos h]
  simp only [singularChainBoundary, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [labelSimplex, dif_pos (simplexPoint_mem_space hd hl (faceWithout_subset h4 j) (hface j))]
  refine congrArg (((-1 : ℤ) ^ (j : ℕ)) • ·) (congrArg (fun σ => Finsupp.single σ (1 : ℤ)) ?_)
  refine SingularSimplex.ext_toMap fun z => Subtype.ext ?_
  show simplexPoint c.1 l (stdSimplex.map j.succAbove z) = simplexPoint c.1 (faceWithout l j) z
  simp only [simplexPoint, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_smul,
    getD_faceWithout]
  have hmove : ∀ k : Fin 4, ∑ i with j.succAbove i = k, z i • labelPoint c.1 (l.getD k 0) =
      ∑ i with j.succAbove i = k, z i • labelPoint c.1 (l.getD (j.succAbove i) 0) := fun k =>
    Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  simp only [hmove]
  rw [Finset.sum_fiberwise]

/-- The chain of the signed tetrahedra. -/
def signChain (c : ℕ × List (List ℕ)) (s : List Bool) : singularChain (tetrahedraSpace c) 3 :=
  ∑ i ∈ Finset.range (tetraList c).length,
    signOf (s.getD i false) • labelSimplex 3 (tetrahedraSpace c) ((tetraList c).getD i [])

/-- The signed sum of the sides. -/
def sideChain (c : ℕ × List (List ℕ)) (s : List Bool) :
    singularChain (tetrahedraSpace (c.1, sideList c)) 2 :=
  ∑ u ∈ (sideList c).toFinset, faceCoeff (signedFaces (tetraList c) s) u •
    labelSimplex 2 (tetrahedraSpace (c.1, sideList c)) u

/-- A chain is evaluated tetrahedron by tetrahedron. -/
theorem chainEval_signedFaces_eq_sum (T : List (List ℕ)) (s : List Bool) (f : List ℕ → ℤ) :
    chainEval (signedFaces T s) f = ∑ i ∈ Finset.range T.length,
      chainEval (tetraFaces (T.getD i []) (s.getD i false)) f := by
  rw [signedFaces]
  generalize T.length = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, chainEval_append, ih, Finset.sum_range_succ]
    simp

open scoped Classical in
/-- **The boundary of the chain of the tetrahedra is the chain of the sides.** -/
theorem boundary_signChain (hd : IsTetrahedronList c)
    (hb : boundsTest (tetraList c) s (sideList c) = true)
    (f : C(tetrahedraSpace (c.1, sideList c), tetrahedraSpace c))
    (hf : ∀ p, (f p : Fin (c.1 + 1) → ℝ) = p) :
    singularChainBoundary _ 3 (signChain c s) = singularChainPush 2 f (sideChain c s) := by
  refine Finsupp.ext fun τ => ?_
  let F : List ℕ → ℤ := fun u => labelSimplex 2 (tetrahedraSpace c) u τ
  have hL : singularChainBoundary _ 3 (signChain c s) τ =
      chainEval (signedFaces (tetraList c) s) F := by
    rw [chainEval_signedFaces_eq_sum, signChain, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [map_smul, boundary_labelSimplex hd (l := (tetraList c).getD i []) (by
      rw [List.getD_eq_getElem _ _ hi']
      exact List.getElem_mem hi')]
    cases s.getD i false <;>
      simp [F, chainEval, tetraFaces, signOf, Fin.sum_univ_four, faceWithout] <;> ring
  rw [hL, chainEval_eq_sum_sublist hb, sideChain, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [map_smul, push_labelSimplex (simplexPoint_mem_sides (List.mem_toFinset.1 hu)) f hf,
    Finsupp.smul_apply, smul_eq_mul]

/-- A point of a class lies on no side outside the class. -/
theorem mem_classList_of_mem_faceSet {T U : List (List ℕ)} {v : ℕ} (hS : IsSignedSurface n T s U)
    (p : classSpace n U v) {u : List ℕ} (hu : u ∈ U)
    (hp : (p : Fin (n + 1) → ℝ) ∈ faceSet n u) : u ∈ classList n U v := by
  obtain ⟨k, hk, hks, hkz⟩ := mem_tetrahedraSpace.1 p.2
  obtain ⟨-, hz⟩ := mem_faceSet.1 hp
  obtain ⟨i, hi⟩ : ∃ i, (p : Fin (n + 1) → ℝ) i ≠ 0 := by
    by_contra! hno
    exact zero_ne_one ((Finset.sum_eq_zero fun i _ => hno i).symm.trans hks.2)
  have hik : (i : ℕ) ∈ k := by_contra fun h => hi (hkz i h)
  have hiu : (i : ℕ) ∈ u := by_contra fun h => hi (hz i h)
  exact mem_classList_of_sameMember hS
    ⟨Nat.lt_succ_iff.1 i.2, Nat.lt_succ_iff.1 i.2, k, hk, hik, hik⟩ hu hiu

/-- **Near a point of a class the chain of the sides is the chain of the class.** -/
theorem homologousRel_sideChain {v : ℕ}
    (hS : IsSignedSurface c.1 (tetraList c) s (sideList c))
    (p : classSpace c.1 (sideList c) v) :
    HomologousRel {classInclusion c.1 (sideList c) v p}ᶜ (sideChain c s)
      (singularChainPush 2 (classInclusion c.1 (sideList c) v) (classChain hS v)) := by
  classical
  have hclass : singularChainPush 2 (classInclusion c.1 (sideList c) v) (classChain hS v) =
      ∑ u ∈ (classList c.1 (sideList c) v).toFinset, faceCoeff (signedFaces (tetraList c) s) u •
        labelSimplex 2 (tetrahedraSpace (c.1, sideList c)) u := by
    rw [classChain, map_sum, ← Finset.sum_coe_sort (classList c.1 (sideList c) v).toFinset fun u =>
      faceCoeff (signedFaces (tetraList c) s) u •
        labelSimplex 2 (tetrahedraSpace (c.1, sideList c)) u]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [labelSimplex, dif_pos (simplexPoint_mem_sides
      (mem_classList.1 (List.mem_toFinset.1 u.2)).1), singularChainPush_single,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    exact congrArg (fun σ => Finsupp.single σ _) (SingularSimplex.ext_toMap fun _ => rfl)
  rw [hclass, sideChain, ← Finset.sum_sdiff (s₁ := (classList c.1 (sideList c) v).toFinset)
    (fun u hu =>
    List.mem_toFinset.2 (mem_classList.1 (List.mem_toFinset.1 hu)).1)]
  refine (HomologousRel.add (HomologousRel.of_mem ?_) (HomologousRel.refl _ _)).trans
    (by rw [zero_add]; exact HomologousRel.refl _ _)
  refine Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ ?_
  obtain ⟨huU, huL⟩ := Finset.mem_sdiff.1 hu
  rw [List.mem_toFinset] at huU huL
  rw [labelSimplex, dif_pos (simplexPoint_mem_sides huU)]
  refine (mem_singularChainsIn_iff _).2 fun τ hτ t ht => huL ?_
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hτ), SingularSimplex.toMap_ofMap,
    mem_singleton_iff] at ht
  have hp : simplexPoint c.1 u t = (p : Fin (c.1 + 1) → ℝ) :=
    (congrArg Subtype.val ht).trans (coe_classInclusion p)
  exact mem_classList_of_mem_faceSet hS p huU (hp ▸ simplexPoint_mem_faceSet
    (hS.sorted u huU).2.1 (hS.sorted u huU).2.2 (List.Subset.refl u) t)

end LowDimensionalTopology.BoundarySign
