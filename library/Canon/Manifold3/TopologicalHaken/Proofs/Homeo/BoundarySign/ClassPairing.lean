/-
The listed pairing of a boundary component against the degree of homeomorphisms.
-/
import Canon.Lemmas.LowDimensionalTopology.BoundarySign.CyclePairing
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.BoundarySign.ClassChain

/-!
# The pairing of a component against degrees

The loops through the straight steps of a component label its triangles in its fundamental group.
The listed pairing of two homomorphisms along these labels is their intersection form for the
orientation given by the signs.  So each non-trivial homomorphism has a partner with non-zero
pairing, and a homeomorphism of components multiplies the pairing by its degree.

## Main definitions and results

* `LowDimensionalTopology.BoundarySign.classLabel`, `cupPairing_classLabel`.
* `LowDimensionalTopology.BoundarySign.exists_cupPairing_classLabel_ne_zero`: nondegeneracy.
* `LowDimensionalTopology.BoundarySign.exists_degree_cupPairing`: the degree of a homeomorphism.
-/

open AlgebraicTopology CategoryTheory Simplicial Set Goldman MulOpposite
open LowDimensionalTopology.ListedGroup
open Manifold3 (tetrahedraSpace)

noncomputable section

namespace LowDimensionalTopology.BoundarySign

variable {n v : ℕ} {T U : List (List ℕ)} {s : List Bool}
  {x₀ : tetrahedraSpace (n, classList n U v)}

open scoped Classical in
/-- The loop through a straight step of a class, inverted so that the labels of consecutive steps
multiply in their order; `1` off the class. -/
def classLabel (q : ∀ y, Path x₀ y) (a b : ℕ) :
    FundamentalGroup (tetrahedraSpace (n, classList n U v)) x₀ :=
  if h : SameMember (n, classList n U v) a b then (closedUp q (stepPath h))⁻¹ else 1

variable (q : ∀ y, Path x₀ y)

/-- The loop of a side of a triangle is the loop of its step. -/
theorem unop_edgeLoop_triangleSimplex (hS : IsSignedSurface n T s U) {u : List ℕ}
    (hu : u ∈ classList n U v) (i : Fin 3) {a b : Fin 3} (ha : i.succAbove 0 = a)
    (hb : i.succAbove 1 = b)
    (h : SameMember (n, classList n U v) (u.getD a 0) (u.getD b 0)) :
    (edgeLoop q ((TopCat.toSSet.obj (TopCat.of (tetrahedraSpace (n, classList n U v)))).δ i
      (triangleSimplex hS hu))).unop = closedUp q (stepPath h) := by
  rw [δ_triangleSimplex hS hu i ha hb h]
  exact closedUp_congr q _ _ fun t => Hurewicz.simplexPath_pathSimplex_apply _ t

variable [PathConnectedSpace (tetrahedraSpace (n, classList n U v))]

/-- The labels multiply on the triangles. -/
theorem isLabelling_classLabel (hS : IsSignedSurface n T s U) :
    IsLabelling U (classLabel q) := by
  classical
  intro u hu
  obtain ⟨-, h3, hle⟩ := hS.sorted u hu
  by_cases huL : u ∈ classList n U v
  · have hsame : ∀ a b : Fin 3, SameMember (n, classList n U v) (u.getD a 0) (u.getD b 0) :=
      fun a b => ⟨hle _ (getD_mem h3 a), hle _ (getD_mem h3 b), u, huL, getD_mem h3 a,
        getD_mem h3 b⟩
    simp only [classLabel]
    have s₀₁ : SameMember (n, classList n U v) (u.getD 0 0) (u.getD 1 0) := hsame 0 1
    have s₁₂ : SameMember (n, classList n U v) (u.getD 1 0) (u.getD 2 0) := hsame 1 2
    have s₀₂ : SameMember (n, classList n U v) (u.getD 0 0) (u.getD 2 0) := hsame 0 2
    rw [dif_pos s₀₁, dif_pos s₁₂, dif_pos s₀₂]
    have h := congrArg MulOpposite.unop (edgeLoop_triangle q (triangleSimplex hS huL))
    rw [unop_mul, unop_edgeLoop_triangleSimplex q hS huL 1 (a := 0) (b := 2) rfl rfl (hsame 0 2),
      unop_edgeLoop_triangleSimplex q hS huL 2 (a := 0) (b := 1) rfl rfl (hsame 0 1),
      unop_edgeLoop_triangleSimplex q hS huL 0 (a := 1) (b := 2) rfl rfl (hsame 1 2)] at h
    rw [← mul_inv_rev, ← h]
  · have hout : ∀ a b : ℕ, a ∈ u → ¬ SameMember (n, classList n U v) a b := fun a b ha h =>
      huL (mem_classList_of_sameMember hS h hu ha)
    simp only [classLabel]
    have m₀ : u.getD 0 0 ∈ u := getD_mem h3 0
    have m₁ : u.getD 1 0 ∈ u := getD_mem h3 1
    rw [dif_neg (hout _ (u.getD 1 0) m₀), dif_neg (hout _ (u.getD 2 0) m₁),
      dif_neg (hout _ (u.getD 2 0) m₀), one_mul]

omit [PathConnectedSpace (tetrahedraSpace (n, classList n U v))] in
/-- **The listed pairing is the pairing on the chain of the class.** -/
theorem cupPairing_classLabel (hS : IsSignedSurface n T s U)
    (c e : FundamentalGroup (tetrahedraSpace (n, classList n U v)) x₀ →* Multiplicative ℤ) :
    cupPairing T s U (classLabel q) c e = cyclePairing q c e (classChain hS v) := by
  classical
  set L := classList n U v
  have hout : ∀ a b : ℕ, ¬ SameMember (n, L) a b → classLabel q a b = 1 := fun a b h => dif_neg h
  rw [cupPairing, chainValue, chainEval_restrict hS.bounds,
    chainEval_eq_sum (F := ((signedFaces T s).map Prod.fst).toFinset ∪ L.toFinset)
      fun w hw => Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map_of_mem hw)),
    cyclePairing, classChain, map_sum]
  simp only [Finsupp.linearCombination_single, smul_eq_mul]
  refine (Finset.sum_subset Finset.subset_union_right fun w hwF hw => ?_).symm.trans ?_
  · by_cases hwU : w ∈ U
    · obtain ⟨-, h3, -⟩ := hS.sorted w hwU
      have m₀ : w.getD 0 0 ∈ w := getD_mem h3 0
      rw [hout _ (w.getD 1 0) fun h => hw (List.mem_toFinset.2
        (mem_classList_of_sameMember hS h hwU m₀))]
      simp only [cup, map_one, toAdd_one, zero_mul, mul_zero]
    · rcases Finset.mem_union.1 hwF with hC | hL
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hC)
        have hr' := List.all_eq_true.1 hS.bounds r hr
        simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, exists_eq_right,
          hwU, false_or] at hr'
        rw [hr', zero_mul]
      · exact absurd hL hw
  rw [← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun w _ => congrArg (faceCoeff (signedFaces T s) w.1 * ·) ?_
  have hwL := List.mem_toFinset.1 w.2
  obtain ⟨-, h3, hle⟩ := hS.sorted w.1 (mem_classList.1 hwL).1
  have hsame : ∀ a b : Fin 3, SameMember (n, L) (w.1.getD a 0) (w.1.getD b 0) :=
    fun a b => ⟨hle _ (getD_mem h3 a), hle _ (getD_mem h3 b), w.1, hwL, getD_mem h3 a,
      getD_mem h3 b⟩
  simp only [classLabel, edgePair]
  have s₀₁ : SameMember (n, L) (w.1.getD 0 0) (w.1.getD 1 0) := hsame 0 1
  have s₁₂ : SameMember (n, L) (w.1.getD 1 0) (w.1.getD 2 0) := hsame 1 2
  rw [dif_pos s₀₁, dif_pos s₁₂,
    unop_edgeLoop_triangleSimplex q hS hwL 2 (a := 0) (b := 1) rfl rfl (hsame 0 1),
    unop_edgeLoop_triangleSimplex q hS hwL 0 (a := 1) (b := 2) rfl rfl (hsame 1 2)]
  simp only [cup, map_inv, toAdd_inv, neg_mul_neg]

omit [PathConnectedSpace (tetrahedraSpace (n, classList n U v))] in
/-- **Nondegeneracy**: a non-trivial homomorphism has a partner of non-zero pairing. -/
theorem exists_cupPairing_classLabel_ne_zero (hS : IsSignedSurface n T s U)
    (hv : SameMember (n, U) v v)
    {c : FundamentalGroup (tetrahedraSpace (n, classList n U v)) x₀ →* Multiplicative ℤ}
    (hc : c ≠ 1) : ∃ e, cupPairing T s U (classLabel q) c e ≠ 0 := by
  obtain ⟨hpc, hcpt, hchart, O, hO, hz⟩ := exists_isOrientation_classChain hS hv
  let _ := ChartedSpace.ofForallExistsChart (EuclideanSpace ℝ (Fin 2))
    (tetrahedraSpace (n, classList n U v)) hchart
  have := ChartedSpace.fundamentalGroup_fg (EuclideanSpace ℝ (Fin 2))
    (tetrahedraSpace (n, classList n U v)) x₀
  obtain ⟨e, he⟩ := exists_cyclePairing_ne_zero q hO hz hc
  exact ⟨e, by rwa [cupPairing_classLabel q hS c e]⟩

omit [PathConnectedSpace (tetrahedraSpace (n, classList n U v))] in
/-- **The degree of a homeomorphism of components**: a sign, found at each point, by which the
pairing is multiplied. -/
theorem exists_degree_cupPairing {n' v' : ℕ} {T' U' : List (List ℕ)} {s' : List Bool}
    (hS : IsSignedSurface n T s U) (hv : SameMember (n, U) v v)
    (hS' : IsSignedSurface n' T' s' U') (hv' : SameMember (n', U') v' v')
    (h : classSpace n U v ≃ₜ classSpace n' U' v') :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧
      HomologousRel ∅
        (singularChainPush 2 (h : C(classSpace n U v, classSpace n' U' v')) (classChain hS v))
        (d • classChain hS' v') ∧
      (∀ (x : tetrahedraSpace (n, classList n U v)) (k : ℤ),
        HomologousRel {h x}ᶜ
          (singularChainPush 2 (h : C(classSpace n U v, classSpace n' U' v')) (classChain hS v))
          (k • classChain hS' v') → k = d) ∧
      ∀ (x : tetrahedraSpace (n, classList n U v)) (q : ∀ y, Path x y) (q' : ∀ y, Path (h x) y)
        (c e : FundamentalGroup (tetrahedraSpace (n', classList n' U' v')) (h x) →*
          Multiplicative ℤ),
        cupPairing T s U (classLabel q)
            (c.comp (FundamentalGroup.map (h : C(classSpace n U v, classSpace n' U' v')) x))
            (e.comp (FundamentalGroup.map (h : C(classSpace n U v, classSpace n' U' v')) x)) =
          d * cupPairing T' s' U' (classLabel q') c e := by
  obtain ⟨hpc, hcpt, -, O, hO, hz⟩ := exists_isOrientation_classChain hS hv
  obtain ⟨hpc', hcpt', -, O', hO', hz'⟩ := exists_isOrientation_classChain hS' hv'
  obtain ⟨d, hd, hrel, hloc⟩ := exists_degree two_ne_zero hO hO' hz hz' h
  refine ⟨d, hd, hrel, hloc, fun x q q' c e => ?_⟩
  rw [cupPairing_classLabel q hS, cupPairing_classLabel q' hS']
  exact cyclePairing_comp_map q hO' hz' h hrel q' c e

end LowDimensionalTopology.BoundarySign
