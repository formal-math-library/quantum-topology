import Canon.Lemmas.SingularHomology.PairBoundary
import Canon.Lemmas.SingularHomology.Subdivision
import Mathlib.Analysis.Convex.Combination

/-!
# Relative classes of chains of affine simplices

Let `Q` be a convex subset of a real topological vector space and `Φ : Q → X` a continuous map.
An ordered tuple `w 0, …, w k` of points of `Q` gives the singular simplex
`Φ ∘ affineSimplex hQ w` of `X`, where `affineSimplex hQ w` is the affine map from the standard
simplex with the given vertices.  Extending linearly, a formal integer combination of tuples, an
element of `TupleComplex.Chain Q (k + 1)`, gives a singular chain `affineTupleChain R hQ Φ k c` of
`X`, and this is a chain map from the complex of ordered tuples of `Q`.

For subsets `B ⊆ A` of `X` with `Φ(Q) ⊆ A`, the class modulo `B` of such a chain is
`relativeHomology.ofAffineChain R A B h hQ Φ k c`.  The main result of this file,
`relativeHomology.ofAffineChain_eq_of_sub_mem`, says that two chains of tuples have the same
class as soon as their difference is the sum of a boundary of tuples and of a chain of tuples
whose affine simplices `Φ` maps into `B`.  All computations with relative classes of triangles
(reversal, cutting, homotopies) reduce by it to identities in the complex of tuples; these are
in `Canon.Lemmas.SingularHomology.AffineRelativeMoves`.

Since `Q` is convex, the complex of its tuples is contractible, and membership in
`relAffineBoundaries` can be read off the boundary: a chain of tuples is a boundary modulo `B`
as soon as its boundary is the boundary of a chain of tuples mapped into `B`
(`mem_relAffineBoundaries_of_bdry_eq`), or a sum of cycles each carried by a convex set mapped
into `B` (`mem_relAffineBoundaries_of_bdry_mem_thinCycles`).

## Main definitions

* `AlgebraicTopology.affineSimplex hQ w`: the affine simplex of `Q` with vertices `w`.
* `AlgebraicTopology.affineTupleChain R hQ Φ k`: the realisation of chains of tuples.
* `AlgebraicTopology.AffineMapsTo hQ Φ B w`: `Φ` maps the affine simplex of `w` into `B`.
* `AlgebraicTopology.relAffineBoundaries hQ Φ B k`: boundaries of tuples plus chains of tuples
  mapped into `B`.
* `AlgebraicTopology.relativeHomology.ofAffineChain`: the relative class of a chain of tuples.
* `AlgebraicTopology.thinCycles Φ B k`: sums of cycles of tuples carried by convex sets mapped
  into `B`.
-/

open Finsupp

universe u v w

namespace AlgebraicTopology

open TupleComplex

variable {E : Type w} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {Q : Set E}

section AffineSimplex

variable (hQ : Convex ℝ Q) {k : ℕ}

/-- The affine simplex with vertices `w 0, …, w k` in a convex set `Q`: the map from the
standard `k`-simplex to `Q` which sends the point with barycentric coordinates `t` to the
convex combination `∑ i, t i • w i`. -/
noncomputable def affineSimplex (w : Fin (k + 1) → Q) : C(stdSimplex ℝ (Fin (k + 1)), Q) where
  toFun t := ⟨∑ i, t i • (w i : E),
    hQ.sum_mem (fun i _ => t.2.1 i) t.2.2 (fun i _ => (w i).2)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_finsetSum _ fun i _ => ?_
    exact (((continuous_apply i).comp continuous_subtype_val).smul continuous_const)

/-- The underlying point of a point of an affine simplex. -/
theorem affineSimplex_apply_coe (w : Fin (k + 1) → Q) (t : stdSimplex ℝ (Fin (k + 1))) :
    ((affineSimplex hQ w t : Q) : E) = ∑ i, t i • (w i : E) :=
  rfl

/-- A point of an affine simplex lies in every convex set that contains the vertices. -/
theorem affineSimplex_mem_of_convex (w : Fin (k + 1) → Q) {S : Set E} (hS : Convex ℝ S)
    (hw : ∀ i, (w i : E) ∈ S) (t : stdSimplex ℝ (Fin (k + 1))) :
    ((affineSimplex hQ w t : Q) : E) ∈ S :=
  hS.sum_mem (fun i _ => t.2.1 i) t.2.2 (fun i _ => hw i)

/-- The `i`-th face of an affine simplex is the affine simplex of the tuple of vertices with
the `i`-th one left out. -/
theorem affineSimplex_comp_stdFace (w : Fin (k + 2) → Q) (i : Fin (k + 2)) :
    (affineSimplex hQ w).comp (stdFace i) = affineSimplex hQ (w ∘ i.succAbove) := by
  ext t
  rw [ContinuousMap.comp_apply, affineSimplex_apply_coe, affineSimplex_apply_coe,
    Fin.sum_univ_succAbove _ i, stdFace_apply_self, zero_smul, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [stdFace_apply_succAbove]
  rfl

end AffineSimplex

variable (R : Type v) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (hQ : Convex ℝ Q)

section AffineChain

/-- The realisation of chains of ordered tuples of points of a convex set `Q` as singular
chains of `X`, through a continuous map `Φ : Q → X`: the tuple `w` goes to the chain of the
singular simplex `Φ ∘ affineSimplex hQ w`. -/
noncomputable def affineTupleChain (Φ : C(Q, X)) (k : ℕ) :
    Chain Q (k + 1) →ₗ[ℤ] (singularChainComplexB R X).X k :=
  Finsupp.linearCombination ℤ fun w : Fin (k + 1) → Q =>
    singularChainComplexB.ofSimplex R k (Φ.comp (affineSimplex hQ w))

/-- The realisation of a single tuple. -/
theorem affineTupleChain_single (Φ : C(Q, X)) (k : ℕ) (w : Fin (k + 1) → Q) :
    affineTupleChain R hQ Φ k (single w 1) =
      singularChainComplexB.ofSimplex R k (Φ.comp (affineSimplex hQ w)) := by
  rw [affineTupleChain, Finsupp.linearCombination_single, one_smul]

/-- The realisation of chains of tuples commutes with boundaries. -/
theorem d_affineTupleChain (Φ : C(Q, X)) (k : ℕ) (c : Chain Q (k + 2)) :
    ((singularChainComplexB R X).d (k + 1) k).hom (affineTupleChain R hQ Φ (k + 1) c) =
      affineTupleChain R hQ Φ k (bdry Q (k + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, map_add, map_add, hc, hd]
  | single w n =>
    have hn : (single w n : Chain Q (k + 2)) = n • single w 1 := by simp
    rw [hn, map_zsmul, map_zsmul, map_zsmul, map_zsmul, affineTupleChain_single,
      singularChainComplexB.d_ofSimplex, bdry_single, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, affineTupleChain_single, ContinuousMap.comp_assoc, affineSimplex_comp_stdFace]

/-- The chain map of a continuous map `g` sends the realisation through `Φ` of a chain of
tuples to its realisation through `g ∘ Φ`. -/
theorem singularChainMap_affineTupleChain (g : C(X, Y)) (Φ : C(Q, X)) (k : ℕ) (c : Chain Q (k + 1)) :
    ((singularChainMap R g).f k).hom (affineTupleChain R hQ Φ k c) =
      affineTupleChain R hQ (g.comp Φ) k c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, map_add, hc, hd]
  | single w n =>
    have hn : (single w n : Chain Q (k + 1)) = n • single w 1 := by simp
    rw [hn, map_zsmul, map_zsmul, map_zsmul, affineTupleChain_single, affineTupleChain_single,
      singularChainComplexB.map_ofSimplex]
    rfl

end AffineChain

section Thin

variable {k : ℕ}

/-- The continuous map `Φ` sends the whole affine simplex with vertices `w` into the set `B`. -/
def AffineMapsTo (Φ : C(Q, X)) (B : Set X) (w : Fin (k + 1) → Q) : Prop :=
  ∀ t, Φ (affineSimplex hQ w t) ∈ B

variable {hQ} {Φ : C(Q, X)} {B : Set X}

/-- If the vertices of a tuple lie in a convex set `S` and `Φ` maps the points of `S` into `B`,
then `Φ` maps the affine simplex of the tuple into `B`. -/
theorem AffineMapsTo.of_convex {w : Fin (k + 1) → Q} {S : Set E} (hS : Convex ℝ S)
    (hw : ∀ i, (w i : E) ∈ S) (hB : ∀ x : Q, (x : E) ∈ S → Φ x ∈ B) : AffineMapsTo hQ Φ B w :=
  fun t => hB _ (affineSimplex_mem_of_convex hQ w hS hw t)

/-- If `Φ` maps an affine simplex into `B`, it maps each of its faces into `B`. -/
theorem AffineMapsTo.comp_succAbove {w : Fin (k + 2) → Q} (hw : AffineMapsTo hQ Φ B w)
    (i : Fin (k + 2)) : AffineMapsTo hQ Φ B (w ∘ i.succAbove) := by
  intro t
  rw [← affineSimplex_comp_stdFace]
  exact hw _

variable (hQ Φ B)

/-- The chains of ordered tuples of `Q` all of whose tuples have their affine simplex mapped
into `B` by `Φ`. -/
noncomputable def thinChains (k : ℕ) : Submodule ℤ (Chain Q (k + 1)) :=
  Finsupp.supported ℤ ℤ {w | AffineMapsTo hQ Φ B w}

variable {hQ Φ B}

/-- A multiple of a tuple whose affine simplex is mapped into `B` is a thin chain. -/
theorem single_mem_thinChains {w : Fin (k + 1) → Q} (hw : AffineMapsTo hQ Φ B w) (n : ℤ) :
    (single w n : Chain Q (k + 1)) ∈ thinChains hQ Φ B k :=
  Finsupp.single_mem_supported ℤ n hw

variable (hQ Φ B)

/-- The chains of `(k + 2)`-tuples of `Q` that are the sum of the boundary of a chain of
`(k + 3)`-tuples and of a chain of tuples whose affine simplices `Φ` maps into `B`: the chains
that are boundaries modulo `B` for an evident reason. -/
noncomputable def relAffineBoundaries (k : ℕ) : Submodule ℤ (Chain Q (k + 2)) :=
  LinearMap.range (bdry Q (k + 2)) ⊔ thinChains hQ Φ B (k + 1)

variable {hQ Φ B}

/-- A boundary of tuples is a boundary modulo `B`. -/
theorem bdry_mem_relAffineBoundaries (e : Chain Q (k + 3)) :
    bdry Q (k + 2) e ∈ relAffineBoundaries hQ Φ B k :=
  Submodule.mem_sup_left (LinearMap.mem_range_self _ e)

/-- A thin chain is a boundary modulo `B`. -/
theorem mem_relAffineBoundaries_of_mem_thinChains {c : Chain Q (k + 2)}
    (hc : c ∈ thinChains hQ Φ B (k + 1)) : c ∈ relAffineBoundaries hQ Φ B k :=
  Submodule.mem_sup_right hc

/-- A tuple whose affine simplex is mapped into `B` is a boundary modulo `B`. -/
theorem single_mem_relAffineBoundaries {w : Fin (k + 2) → Q} (hw : AffineMapsTo hQ Φ B w)
    (n : ℤ) : (single w n : Chain Q (k + 2)) ∈ relAffineBoundaries hQ Φ B k :=
  mem_relAffineBoundaries_of_mem_thinChains (single_mem_thinChains hw n)

end Thin

section Relative

variable (A B : Set X) (h : B ⊆ A)

/-- The realisation of chains of tuples of `Q` in the relative singular chains of the pair
`(A, B)`, through a continuous map `Φ : Q → X` with values in `A`. -/
noncomputable def relAffineChain (Φ : C(Q, X)) (hΦ : ∀ x, Φ x ∈ A) (k : ℕ) :
    Chain Q (k + 1) →ₗ[ℤ] (relativeChainComplex R A B h).X k :=
  (((toRelativeChainComplex R A B h).f k).hom.toAddMonoidHom.toIntLinearMap).comp
    (affineTupleChain R hQ (corestrict Φ A hΦ) k)

variable {A B} {Φ : C(Q, X)} (hΦ : ∀ x, Φ x ∈ A) {k : ℕ}

/-- The relative realisation is the image of the realisation in `A`. -/
theorem relAffineChain_apply (c : Chain Q (k + 1)) :
    relAffineChain R hQ A B h Φ hΦ k c =
      ((toRelativeChainComplex R A B h).f k).hom (affineTupleChain R hQ (corestrict Φ A hΦ) k c) :=
  rfl

/-- The relative realisation of a single tuple is the chain modulo `B` of its simplex. -/
theorem relAffineChain_single (w : Fin (k + 1) → Q) :
    relAffineChain R hQ A B h Φ hΦ k (single w 1) =
      ((toRelativeChainComplex R A B h).f k).hom
        (singularChainComplexB.ofSimplex R k
          (corestrict (Φ.comp (affineSimplex hQ w)) A (fun _ => hΦ _))) := by
  rw [relAffineChain_apply, affineTupleChain_single]
  rfl

/-- The relative realisation commutes with boundaries. -/
theorem d_relAffineChain (c : Chain Q (k + 2)) :
    ((relativeChainComplex R A B h).d (k + 1) k).hom (relAffineChain R hQ A B h Φ hΦ (k + 1) c) =
      relAffineChain R hQ A B h Φ hΦ k (bdry Q (k + 1) c) := by
  rw [relAffineChain_apply, relAffineChain_apply, ← d_affineTupleChain]
  have h1 := (toRelativeChainComplex R A B h).comm (k + 1) k
  have h2 := congrArg (fun g => g.hom (affineTupleChain R hQ (corestrict Φ A hΦ) (k + 1) c)) h1
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  exact h2

/-- The relative realisation of a chain of tuples whose affine simplices are mapped into `B`
vanishes. -/
theorem relAffineChain_of_mem_thinChains {c : Chain Q (k + 1)} (hc : c ∈ thinChains hQ Φ B k) :
    relAffineChain R hQ A B h Φ hΦ k c = 0 := by
  have key : thinChains hQ Φ B k ≤ LinearMap.ker (relAffineChain R hQ A B h Φ hΦ k) := by
    rw [thinChains, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    show relAffineChain R hQ A B h Φ hΦ k (single w 1) = 0
    rw [relAffineChain_single,
      ← inclusionChainMap_ofSimplex R A B h k (Φ.comp (affineSimplex hQ w)) hw]
    exact toRelativeChainComplex_inclusionChainMap_apply R A B h k _
  exact key hc

/-- The relative realisation of a chain of tuples whose boundary is thin is a cycle. -/
theorem isCycle_relAffineChain {c : Chain Q (k + 2)}
    (hc : bdry Q (k + 1) c ∈ thinChains hQ Φ B k) :
    IsCycle R (relativeChainComplex R A B h) (k + 1)
      (relAffineChain R hQ A B h Φ hΦ (k + 1) c) := by
  rw [isCycle_succ_iff, d_relAffineChain, relAffineChain_of_mem_thinChains R hQ h hΦ hc]

variable (A B) (Φ) (k)

/-- The class in `H_k(A, B; R)` of a chain `c` of ordered tuples of points of a convex set `Q`,
realised through a continuous map `Φ : Q → X` with values in `A`: the class of the chain of
singular simplices `Φ ∘ affineSimplex hQ w`, for the tuples `w` of `c`, when this chain is a
cycle modulo `B`.  The value is `0` when it is not a cycle modulo `B`, and when `Φ` does not
map `Q` into `A`. -/
noncomputable def relativeHomology.ofAffineChain (c : Chain Q (k + 1)) :
    relativeHomology R A B h k :=
  open Classical in
  if hΦ : ∀ x, Φ x ∈ A then
    cycleClass R (relativeChainComplex R A B h) k (relAffineChain R hQ A B h Φ hΦ k c)
  else 0

variable {A B} {Φ} {k}

/-- The class of a chain of tuples, for a map with values in `A`. -/
theorem relativeHomology.ofAffineChain_of_mem (c : Chain Q (k + 1)) :
    relativeHomology.ofAffineChain R hQ A B h Φ k c =
      cycleClass R (relativeChainComplex R A B h) k (relAffineChain R hQ A B h Φ hΦ k c) :=
  dif_pos hΦ

/-- The class of a chain of tuples is zero when `Φ` does not map `Q` into `A`. -/
theorem relativeHomology.ofAffineChain_of_not_mem (hΦ : ¬ ∀ x, Φ x ∈ A) (c : Chain Q (k + 1)) :
    relativeHomology.ofAffineChain R hQ A B h Φ k c = 0 :=
  dif_neg hΦ

/-- The class of a single tuple `w` is the class of the singular simplex
`Φ ∘ affineSimplex hQ w`. -/
theorem relativeHomology.ofAffineChain_single (hΦ : ∀ x, Φ x ∈ A) (w : Fin (k + 1) → Q) :
    relativeHomology.ofAffineChain R hQ A B h Φ k (single w 1) =
      relativeHomology.ofSimplex R A B h k (Φ.comp (affineSimplex hQ w)) := by
  rw [relativeHomology.ofAffineChain_of_mem R hQ h hΦ,
    relativeHomology.ofSimplex_of_mem R A B h k _ (fun _ => hΦ _), relAffineChain_single]

/-- **Chains of tuples that differ by a boundary modulo `B` have the same class.**  If the
difference of two chains of tuples is the sum of the boundary of a chain of tuples and of a
chain of tuples whose affine simplices `Φ` maps into `B`, the two chains have the same class
in the homology of `A` modulo `B`. -/
theorem relativeHomology.ofAffineChain_eq_of_sub_mem {c c' : Chain Q (k + 2)}
    (hcc : c - c' ∈ relAffineBoundaries hQ Φ B k) :
    relativeHomology.ofAffineChain R hQ A B h Φ (k + 1) c =
      relativeHomology.ofAffineChain R hQ A B h Φ (k + 1) c' := by
  by_cases hΦ : ∀ x, Φ x ∈ A
  swap
  · rw [relativeHomology.ofAffineChain_of_not_mem R hQ h hΦ,
      relativeHomology.ofAffineChain_of_not_mem R hQ h hΦ]
  rw [relativeHomology.ofAffineChain_of_mem R hQ h hΦ,
    relativeHomology.ofAffineChain_of_mem R hQ h hΦ]
  obtain ⟨_, ⟨e, rfl⟩, g, hg, hsum⟩ := Submodule.mem_sup.1 hcc
  have hc : c = c' + bdry Q (k + 2) e + g := by
    rw [add_assoc, hsum]
    abel
  have hrel : relAffineChain R hQ A B h Φ hΦ (k + 1) c =
      relAffineChain R hQ A B h Φ hΦ (k + 1) c' +
        ((relativeChainComplex R A B h).d (k + 1 + 1) (k + 1)).hom
          (relAffineChain R hQ A B h Φ hΦ (k + 1 + 1) e) := by
    rw [hc, map_add, map_add, relAffineChain_of_mem_thinChains R hQ h hΦ hg, add_zero,
      d_relAffineChain]
  by_cases hcyc : IsCycle R (relativeChainComplex R A B h) (k + 1)
      (relAffineChain R hQ A B h Φ hΦ (k + 1) c')
  · rw [hrel, cycleClass_add R (k + 1) _ _ hcyc (isCycle_d R (k + 1) _), cycleClass_d, add_zero]
  · have hcyc' : ¬ IsCycle R (relativeChainComplex R A B h) (k + 1)
        (relAffineChain R hQ A B h Φ hΦ (k + 1) c) := by
      intro hc1
      apply hcyc
      have := hc1.sub R (k + 1) (isCycle_d R (k + 1)
        (relAffineChain R hQ A B h Φ hΦ (k + 1 + 1) e))
      rwa [hrel, add_sub_cancel_right] at this
    rw [cycleClass_of_not_isCycle R (k + 1) _ hcyc, cycleClass_of_not_isCycle R (k + 1) _ hcyc']

/-- The class of a sum of two chains of tuples with thin boundaries is the sum of the
classes. -/
theorem relativeHomology.ofAffineChain_add {c c' : Chain Q (k + 2)}
    (hc : bdry Q (k + 1) c ∈ thinChains hQ Φ B k)
    (hc' : bdry Q (k + 1) c' ∈ thinChains hQ Φ B k) :
    relativeHomology.ofAffineChain R hQ A B h Φ (k + 1) (c + c') =
      relativeHomology.ofAffineChain R hQ A B h Φ (k + 1) c +
        relativeHomology.ofAffineChain R hQ A B h Φ (k + 1) c' := by
  by_cases hΦ : ∀ x, Φ x ∈ A
  · rw [relativeHomology.ofAffineChain_of_mem R hQ h hΦ,
      relativeHomology.ofAffineChain_of_mem R hQ h hΦ,
      relativeHomology.ofAffineChain_of_mem R hQ h hΦ, map_add,
      cycleClass_add R (k + 1) _ _ (isCycle_relAffineChain R hQ h hΦ hc)
        (isCycle_relAffineChain R hQ h hΦ hc')]
    rfl
  · simp only [relativeHomology.ofAffineChain_of_not_mem R hQ h hΦ, add_zero]

/-- The class of the negative of a chain of tuples is the negative of its class. -/
theorem relativeHomology.ofAffineChain_neg (c : Chain Q (k + 1)) :
    relativeHomology.ofAffineChain R hQ A B h Φ k (-c) =
      -relativeHomology.ofAffineChain R hQ A B h Φ k c := by
  by_cases hΦ : ∀ x, Φ x ∈ A
  · rw [relativeHomology.ofAffineChain_of_mem R hQ h hΦ,
      relativeHomology.ofAffineChain_of_mem R hQ h hΦ, map_neg]
    by_cases hc : IsCycle R (relativeChainComplex R A B h) k (relAffineChain R hQ A B h Φ hΦ k c)
    · rw [cycleClass_neg R k _ hc]
      rfl
    · have hc' : ¬ IsCycle R (relativeChainComplex R A B h) k
          (-relAffineChain R hQ A B h Φ hΦ k c) := by
        intro hn
        apply hc
        have := hn.neg R k
        rwa [neg_neg] at this
      rw [cycleClass_of_not_isCycle R k _ hc, cycleClass_of_not_isCycle R k _ hc']
      exact neg_zero.symm
  · simp only [relativeHomology.ofAffineChain_of_not_mem R hQ h hΦ, neg_zero]

/-- If the sum of two chains of tuples is a boundary modulo `B`, their classes are opposite. -/
theorem relativeHomology.ofAffineChain_eq_neg_of_add_mem {c c' : Chain Q (k + 2)}
    (hcc : c + c' ∈ relAffineBoundaries hQ Φ B k) :
    relativeHomology.ofAffineChain R hQ A B h Φ (k + 1) c =
      -relativeHomology.ofAffineChain R hQ A B h Φ (k + 1) c' := by
  rw [← relativeHomology.ofAffineChain_neg]
  refine relativeHomology.ofAffineChain_eq_of_sub_mem R hQ h ?_
  rwa [sub_neg_eq_add]

/-- If a chain of tuples differs from the sum of two chains with thin boundaries by a boundary
modulo `B`, its class is the sum of their classes. -/
theorem relativeHomology.ofAffineChain_eq_add_of_sub_mem {c c₁ c₂ : Chain Q (k + 2)}
    (hcc : c - (c₁ + c₂) ∈ relAffineBoundaries hQ Φ B k)
    (h₁ : bdry Q (k + 1) c₁ ∈ thinChains hQ Φ B k)
    (h₂ : bdry Q (k + 1) c₂ ∈ thinChains hQ Φ B k) :
    relativeHomology.ofAffineChain R hQ A B h Φ (k + 1) c =
      relativeHomology.ofAffineChain R hQ A B h Φ (k + 1) c₁ +
        relativeHomology.ofAffineChain R hQ A B h Φ (k + 1) c₂ := by
  rw [relativeHomology.ofAffineChain_eq_of_sub_mem R hQ h hcc,
    relativeHomology.ofAffineChain_add R hQ h h₁ h₂]

variable {A' B' : Set Y}

/-- The map induced by a continuous map `g` of pairs sends the class of a chain of tuples
realised through `Φ` to the class of the same chain realised through `g ∘ Φ`. -/
theorem relativeHomology.map_ofAffineChain (g : C(X, Y)) (h' : B' ⊆ A') (hA : Set.MapsTo g A A')
    (hB : Set.MapsTo g B B') (hΦ : ∀ x, Φ x ∈ A) {c : Chain Q (k + 2)}
    (hc : bdry Q (k + 1) c ∈ thinChains hQ Φ B k) :
    (relativeHomology.map R g h h' hA hB (k + 1)).hom
        (relativeHomology.ofAffineChain R hQ A B h Φ (k + 1) c) =
      relativeHomology.ofAffineChain R hQ A' B' h' (g.comp Φ) (k + 1) c := by
  have hΦ' : ∀ x, (g.comp Φ) x ∈ A' := fun x => hA (hΦ x)
  rw [relativeHomology.ofAffineChain_of_mem R hQ h hΦ,
    relativeHomology.ofAffineChain_of_mem R hQ h' hΦ', relAffineChain_apply,
    relativeHomology.map_cycleClass R h (k + 1) g h' hA hB _
      (isCycle_relAffineChain R hQ h hΦ hc),
    singularChainMap_affineTupleChain, relAffineChain_apply]
  rfl

end Relative

section Cone

variable {Φ : C(Q, X)} {B : Set X} {k : ℕ}

/-- The chains of `(k + 1)`-tuples of `Q` that are sums of cycles each of which is carried by
a convex set that `Φ` maps into `B`. -/
noncomputable def thinCycles (Φ : C(Q, X)) (B : Set X) (k : ℕ) : Submodule ℤ (Chain Q (k + 1)) :=
  Submodule.span ℤ {y | bdry Q k y = 0 ∧ ∃ K : Set E, Convex ℝ K ∧
    (∀ x : Q, (x : E) ∈ K → Φ x ∈ B) ∧
    y ∈ Finsupp.supported ℤ ℤ {u : Fin (k + 1) → Q | ∀ i, (u i : E) ∈ K}}

omit [ContinuousAdd E] [ContinuousSMul ℝ E] in
/-- A cycle of tuples of points of a convex set that `Φ` maps into `B` is a thin cycle. -/
theorem mem_thinCycles_of_convex {K : Set E} (hK : Convex ℝ K)
    (hKB : ∀ x : Q, (x : E) ∈ K → Φ x ∈ B) {y : Chain Q (k + 1)} (hy : bdry Q k y = 0)
    (hyK : y ∈ Finsupp.supported ℤ ℤ {u : Fin (k + 1) → Q | ∀ i, (u i : E) ∈ K}) :
    y ∈ thinCycles Φ B k :=
  Submodule.subset_span ⟨hy, K, hK, hKB, hyK⟩

/-- The cone, from a point of a convex set `K` that `Φ` maps into `B`, of a chain of tuples of
points of `K` is a thin chain. -/
theorem cone_mem_thinChains {K : Set E} (hK : Convex ℝ K) (hKB : ∀ x : Q, (x : E) ∈ K → Φ x ∈ B)
    {b : Q} (hb : (b : E) ∈ K) {y : Chain Q (k + 1)}
    (hyK : y ∈ Finsupp.supported ℤ ℤ {u : Fin (k + 1) → Q | ∀ i, (u i : E) ∈ K}) :
    cone b (k + 1) y ∈ thinChains hQ Φ B (k + 1) := by
  have key : Finsupp.supported ℤ ℤ {u : Fin (k + 1) → Q | ∀ i, (u i : E) ∈ K} ≤
      (thinChains hQ Φ B (k + 1)).comap (cone b (k + 1)) := by
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    show cone b (k + 1) (single u 1) ∈ thinChains hQ Φ B (k + 1)
    rw [cone_single]
    refine single_mem_thinChains (AffineMapsTo.of_convex hK (fun i => ?_) hKB) 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hb
    · simpa using hu j
  exact key hyK

/-- A thin cycle is the boundary of a thin chain: cone each of its pieces from a point of the
convex set that carries it. -/
theorem exists_mem_thinChains_bdry_eq {y : Chain Q (k + 1)} (hy : y ∈ thinCycles Φ B k) :
    ∃ z ∈ thinChains hQ Φ B (k + 1), bdry Q (k + 1) z = y := by
  have key : thinCycles Φ B k ≤ (thinChains hQ Φ B (k + 1)).map (bdry Q (k + 1)) := by
    rw [thinCycles, Submodule.span_le]
    rintro y ⟨hy0, K, hK, hKB, hyK⟩
    by_cases h0 : y = 0
    · rw [h0]
      exact Submodule.zero_mem _
    · obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.2 h0
      have hb : ((u 0 : Q) : E) ∈ K := hyK hu 0
      refine ⟨cone (u 0) (k + 1) y, cone_mem_thinChains hQ hK hKB hb hyK, ?_⟩
      rw [bdry_cone, hy0, map_zero, sub_zero]
  exact key hy

/-- **A chain of tuples with the same boundary as a thin chain is a boundary modulo `B`.**
Their difference is a cycle of tuples of the convex set `Q`, hence the boundary of its cone
from any point. -/
theorem mem_relAffineBoundaries_of_bdry_eq {w z : Chain Q (k + 2)}
    (hz : z ∈ thinChains hQ Φ B (k + 1)) (hwz : bdry Q (k + 1) w = bdry Q (k + 1) z) :
    w ∈ relAffineBoundaries hQ Φ B k := by
  rcases isEmpty_or_nonempty Q with hQe | ⟨⟨b⟩⟩
  · have h0 : w = 0 := Finsupp.ext fun u => (hQe.false (u 0)).elim
    rw [h0]
    exact Submodule.zero_mem _
  · have h1 : bdry Q (k + 2) (cone b (k + 2) (w - z)) = w - z := by
      rw [bdry_cone, map_sub, hwz, sub_self, map_zero, sub_zero]
    have h2 : w = bdry Q (k + 2) (cone b (k + 2) (w - z)) + z := by
      rw [h1]
      abel
    rw [h2]
    exact Submodule.add_mem _ (bdry_mem_relAffineBoundaries _)
      (mem_relAffineBoundaries_of_mem_thinChains hz)

/-- **A chain of tuples whose boundary is a sum of cycles carried by convex sets mapped into
`B` is a boundary modulo `B`.**  Cone each of the cycles from a point of its convex set; what
remains is a cycle of tuples of the convex set `Q`, hence the boundary of its cone. -/
theorem mem_relAffineBoundaries_of_bdry_mem_thinCycles {w : Chain Q (k + 2)}
    (hw : bdry Q (k + 1) w ∈ thinCycles Φ B k) : w ∈ relAffineBoundaries hQ Φ B k := by
  obtain ⟨z, hz, hzw⟩ := exists_mem_thinChains_bdry_eq hQ hw
  exact mem_relAffineBoundaries_of_bdry_eq hQ hz hzw.symm

variable {A : Set X} (h : B ⊆ A)

end Cone

end AlgebraicTopology

