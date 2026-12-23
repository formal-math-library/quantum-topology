/-
The fundamental chain of a component of a signed listed surface.
-/
import Canon.Lemmas.LowDimensionalTopology.BoundarySign.CycleOrientation
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.Pairing
import Canon.Lemmas.AlgebraicTopology.LocalHomologyChain
import Canon.Lemmas.SingularHomology.PathChain
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.Loops

/-!
# The fundamental chain of a class of signed triangles

Signed triangles that cancel on the edges, each with a unit, on a space that is a surface give on
every component the chain of their straight singular simplices.  It is a cycle that generates the
local homology inside a triangle, so it is a fundamental chain of an orientation of the component.

## Main definitions and results

* `LowDimensionalTopology.BoundarySign.IsSignedSurface`, `classList`, `triangleSimplex`, `classChain`.
* `LowDimensionalTopology.BoundarySign.exists_isOrientation_classChain`.
-/

open AlgebraicTopology CategoryTheory Simplicial Set Topology
open LowDimensionalTopology.ListedGroup
open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Conjugacy (labelPoint faceSet mem_faceSet convex_faceSet labelPoint_mem
  faceSet_subset mem_tetrahedraSpace exists_isStraight)

noncomputable section

namespace LowDimensionalTopology.BoundarySign

variable {n v : ℕ} {T U : List (List ℕ)} {s : List Bool} {u : List ℕ}

/-- Triangles with cancelling unit signs whose space is a surface. -/
structure IsSignedSurface (n : ℕ) (T : List (List ℕ)) (s : List Bool) (U : List (List ℕ)) :
    Prop where
  sorted : ∀ u ∈ U, u.Pairwise (· < ·) ∧ u.length = 3 ∧ ∀ w ∈ u, w ≤ n
  bounds : boundsTest T s U = true
  coeff : ∀ u ∈ U, faceCoeff (signedFaces T s) u = 1 ∨ faceCoeff (signedFaces T s) u = -1
  chart : ∀ x : tetrahedraSpace (n, U),
    ∃ e : OpenPartialHomeomorph (tetrahedraSpace (n, U)) (EuclideanSpace ℝ (Fin 2)), x ∈ e.source

open scoped Classical in
/-- The triangles reached from a label. -/
def classList (n : ℕ) (U : List (List ℕ)) (v : ℕ) : List (List ℕ) :=
  U.filter fun u => decide (∃ w ∈ u, ∃ l, isWalk (n, U) v w l = true)

/-- The space of the triangles reached from a label. -/
abbrev classSpace (n : ℕ) (U : List (List ℕ)) (v : ℕ) : Set (Fin (n + 1) → ℝ) :=
  tetrahedraSpace (n, classList n U v)

theorem mem_classList :
    u ∈ classList n U v ↔ u ∈ U ∧ ∃ w ∈ u, ∃ l, isWalk (n, U) v w l = true := by
  simp [classList]

/-- A label of a triangle of a class is reached. -/
theorem exists_walk_of_mem (hS : IsSignedSurface n T s U) (hu : u ∈ classList n U v) {w : ℕ}
    (hw : w ∈ u) : ∃ l, isWalk (n, U) v w l = true := by
  obtain ⟨huU, x, hx, hl⟩ := mem_classList.1 hu
  exact exists_walk_of_sameMember
    ⟨(hS.sorted u huU).2.2 x hx, (hS.sorted u huU).2.2 w hw, u, huU, hx, hw⟩ hl

theorem sameMember_of_classList {x y : ℕ} (h : SameMember (n, classList n U v) x y) :
    SameMember (n, U) x y := by
  obtain ⟨hx, hy, m, hm, hxm, hym⟩ := h
  exact ⟨hx, hy, m, (mem_classList.1 hm).1, hxm, hym⟩

/-- A triangle with a label of the class is in the class. -/
theorem mem_classList_of_sameMember (hS : IsSignedSurface n T s U) {x y : ℕ}
    (h : SameMember (n, classList n U v) x y) (hu : u ∈ U) (hx : x ∈ u) : u ∈ classList n U v := by
  obtain ⟨-, -, m, hm, hxm, -⟩ := h
  exact mem_classList.2 ⟨hu, x, hx, exists_walk_of_mem hS hm hxm⟩

/-- A step from a reached label stays in the class. -/
theorem sameMember_classList {x y : ℕ} (hxy : SameMember (n, U) x y)
    (hx : ∃ l, isWalk (n, U) v x l = true) : SameMember (n, classList n U v) x y := by
  obtain ⟨hxn, hyn, m, hm, hxm, hym⟩ := hxy
  exact ⟨hxn, hyn, m, mem_classList.2 ⟨hm, x, hxm, hx⟩, hxm, hym⟩

/-- Walks from a reached label stay in the class. -/
theorem isWalk_classList {a w : ℕ} {l : List ℕ} (hl : isWalk (n, U) a w l = true)
    (ha : ∃ l, isWalk (n, U) v a l = true) : isWalk (n, classList n U v) a w l = true := by
  induction hl using walk_induction with
  | base hw => exact isWalk_singleton.2 ⟨rfl, rfl, sameMember_classList (sameMember_left hw) ha⟩
  | step a x r hxa hax hr ih =>
    exact isWalk_cons_cons.2 ⟨rfl, sameMember_classList hax ha,
      ih (exists_walk_of_sameMember hax ha)⟩

/-! ### Straight triangles -/

/-- The point of a triangle with given weights. -/
def trianglePoint (n : ℕ) (u : List ℕ) (t : stdSimplex ℝ (Fin 3)) : Fin (n + 1) → ℝ :=
  ∑ i, t i • labelPoint n (u.getD i 0)

theorem getD_mem (h3 : u.length = 3) (i : Fin 3) : u.getD i 0 ∈ u := by
  have hi : (i : ℕ) < u.length := by omega
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem getD_injective (hs : u.Pairwise (· < ·)) (h3 : u.length = 3) :
    Function.Injective fun i : Fin 3 => u.getD i 0 := fun i j h => by
  have hi : (i : ℕ) < u.length := by omega
  have hj : (j : ℕ) < u.length := by omega
  simp only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  exact Fin.ext (hs.nodup.getElem_inj_iff.1 h)

theorem trianglePoint_mem (h3 : u.length = 3) (hle : ∀ w ∈ u, w ≤ n)
    (t : stdSimplex ℝ (Fin 3)) : trianglePoint n u t ∈ faceSet n u :=
  (convex_faceSet n u).sum_mem (fun i _ => stdSimplex.zero_le t i) (stdSimplex.sum_eq_one t)
    fun i _ => labelPoint_mem (hle _ (getD_mem h3 i)) (getD_mem h3 i)

/-- The weight at a label of the triangle. -/
theorem trianglePoint_apply (hs : u.Pairwise (· < ·)) (h3 : u.length = 3) (hle : ∀ w ∈ u, w ≤ n)
    (t : stdSimplex ℝ (Fin 3)) (i : Fin 3) :
    trianglePoint n u t ⟨u.getD i 0, Nat.lt_succ_of_le (hle _ (getD_mem h3 i))⟩ = t i := by
  rw [trianglePoint, Finset.sum_apply, Finset.sum_eq_single i]
  · simp [labelPoint]
  · intro j _ hji
    have hne : ¬ u.getD i 0 = u.getD j 0 := fun h => hji (getD_injective hs h3 h.symm)
    show t j * (if u.getD i 0 = u.getD j 0 then (1 : ℝ) else 0) = 0
    rw [if_neg hne, mul_zero]
  · simp

/-- Every point of the face has such weights. -/
theorem exists_trianglePoint_eq (hs : u.Pairwise (· < ·)) (h3 : u.length = 3)
    (hle : ∀ w ∈ u, w ≤ n) {x : Fin (n + 1) → ℝ} (hx : x ∈ faceSet n u) :
    ∃ t, trianglePoint n u t = x := by
  obtain ⟨hxs, hz⟩ := mem_faceSet.1 hx
  let ι : Fin 3 → Fin (n + 1) := fun i =>
    ⟨u.getD i 0, Nat.lt_succ_of_le (hle _ (getD_mem h3 i))⟩
  have hι : Function.Injective ι := fun i j h => getD_injective hs h3 (Fin.mk.inj_iff.1 h)
  have hrange : ∀ k, k ∉ Set.range ι → x k = 0 := fun k hk => hz k fun hmem => by
    obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hmem
    exact hk ⟨⟨i, h3 ▸ hi⟩, Fin.ext ((List.getD_eq_getElem _ _ hi).trans hiv)⟩
  let t : stdSimplex ℝ (Fin 3) := ⟨fun i => x (ι i), fun i => hxs.1 _,
    (Fintype.sum_of_injective ι hι _ _ hrange fun _ => rfl).trans hxs.2⟩
  refine ⟨t, funext fun k => ?_⟩
  by_cases hk : k ∈ Set.range ι
  · obtain ⟨i, rfl⟩ := hk
    exact trianglePoint_apply hs h3 hle t i
  · rw [hrange k hk]
    exact (mem_faceSet.1 (trianglePoint_mem h3 hle t)).2 k fun hmem => hk <| by
      obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hmem
      exact ⟨⟨i, h3 ▸ hi⟩, Fin.ext ((List.getD_eq_getElem _ _ hi).trans hiv)⟩

/-- A triangle of a class as a straight singular simplex. -/
def triangleMap (hS : IsSignedSurface n T s U) (hu : u ∈ classList n U v) :
    C(stdSimplex ℝ (Fin 3), tetrahedraSpace (n, classList n U v)) where
  toFun t := ⟨trianglePoint n u t, faceSet_subset (c := (n, classList n U v)) hu
    (List.Subset.refl u) (trianglePoint_mem (hS.sorted u (mem_classList.1 hu).1).2.1
      (hS.sorted u (mem_classList.1 hu).1).2.2 t)⟩
  continuous_toFun := Continuous.subtype_mk (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const) _

/-- Its singular simplex. -/
def triangleSimplex (hS : IsSignedSurface n T s U) (hu : u ∈ classList n U v) :
    (TopCat.toSSet.obj (TopCat.of (tetrahedraSpace (n, classList n U v)))) _⦋2⦌ :=
  SingularSimplex.ofMap (triangleMap hS hu)

/-- The signed sum of the triangles of a class. -/
def classChain (hS : IsSignedSurface n T s U) (v : ℕ) :
    singularChain (tetrahedraSpace (n, classList n U v)) 2 :=
  ∑ u : (classList n U v).toFinset,
    Finsupp.single (triangleSimplex hS (List.mem_toFinset.1 u.2)) (faceCoeff (signedFaces T s) u.1)

/-- The sides of a triangle are straight steps. -/
theorem δ_triangleSimplex (hS : IsSignedSurface n T s U) (hu : u ∈ classList n U v) (i : Fin 3)
    {a b : Fin 3} (ha : i.succAbove 0 = a) (hb : i.succAbove 1 = b)
    (h : SameMember (n, classList n U v) (u.getD a 0) (u.getD b 0)) :
    (TopCat.toSSet.obj (TopCat.of (tetrahedraSpace (n, classList n U v)))).δ i
      (triangleSimplex hS hu) = Hurewicz.pathSimplex (stepPath h) := by
  refine SingularSimplex.ext_toMap fun z => Subtype.ext ?_
  show trianglePoint n u (stdSimplex.map i.succAbove z) =
    (stepPath h (stdSimplexHomeomorphUnitInterval z) : Fin (n + 1) → ℝ)
  rw [coe_stepPath, trianglePoint]
  have hz : z 0 = 1 - z 1 := by linarith [stdSimplex.sum_eq_one z, Fin.sum_univ_two fun j => z j]
  have hcoe : ((stdSimplexHomeomorphUnitInterval z : unitInterval) : ℝ) = z 1 := rfl
  rw [hcoe, ← hz, ← ha, ← hb]
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  have hmove : ∀ k : Fin 3, ∑ j with i.succAbove j = k, z j • labelPoint n (u.getD k 0) =
      ∑ j with i.succAbove j = k, z j • labelPoint n (u.getD (i.succAbove j) 0) := fun k =>
    Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
  simp only [hmove]
  rw [Finset.sum_fiberwise]
  exact Fin.sum_univ_two _

open scoped Classical in
/-- **The chain of a class is a cycle.** -/
theorem boundary_classChain (hS : IsSignedSurface n T s U) (v : ℕ) :
    singularChainBoundary _ 2 (classChain hS v) = 0 := by
  set L := classList n U v
  refine Finsupp.ext fun τ => ?_
  let g : ℕ → ℕ → ℤ := fun x y => if h : SameMember (n, L) x y then
    (if Hurewicz.pathSimplex (stepPath h) = τ then 1 else 0) else 0
  have hedge : ∀ {w : List ℕ} (hw : w ∈ L) (i a b : Fin 3), i.succAbove 0 = a →
      i.succAbove 1 = b → (Finsupp.single ((TopCat.toSSet.obj (TopCat.of _)).δ i
        (triangleSimplex hS hw)) (1 : ℤ)) τ = g (w.getD a 0) (w.getD b 0) := by
    intro w hw i a b ha hb
    obtain ⟨-, h3, hle⟩ := hS.sorted w (mem_classList.1 hw).1
    have h : SameMember (n, L) (w.getD a 0) (w.getD b 0) :=
      ⟨hle _ (getD_mem h3 a), hle _ (getD_mem h3 b), w, hw, getD_mem h3 a, getD_mem h3 b⟩
    rw [δ_triangleSimplex hS hw i ha hb h, Finsupp.single_apply, show g _ _ = _ from dif_pos h]
  have hterm : ∀ (w : List ℕ) (hw : w ∈ L) (k : ℤ),
      singularChainBoundary _ 2 (Finsupp.single (triangleSimplex hS hw) k) τ =
        k * coboundary g w := by
    intro w hw k
    have hk : Finsupp.single (triangleSimplex hS hw) k =
        k • Finsupp.single (triangleSimplex hS hw) (1 : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hk, map_smul, Finsupp.smul_apply, smul_eq_mul]
    congr 1
    simp only [singularChainBoundary, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.coe_finsetSum,
      Finsupp.smul_apply]
    refine (Fin.sum_univ_three _).trans ?_
    rw [hedge hw 0 1 2 rfl rfl, hedge hw 1 0 2 rfl rfl, hedge hw 2 0 1 rfl rfl]
    simp [coboundary]
    ring
  have hzero := chainEval_coboundary hS.bounds g
  rw [chainEval_eq_sum (F := ((signedFaces T s).map Prod.fst).toFinset ∪ L.toFinset)
    fun q hq => Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map_of_mem hq))] at hzero
  rw [classChain, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.zero_apply, ← hzero]
  simp only [hterm]
  rw [Finset.sum_coe_sort L.toFinset fun w =>
    faceCoeff (signedFaces T s) w * coboundary g w]
  have hout : ∀ w ∈ ((signedFaces T s).map Prod.fst).toFinset ∪ L.toFinset,
      (U.any fun x => decide (x = w)) = false → faceCoeff (signedFaces T s) w = 0 := by
    intro w hw hU
    rcases Finset.mem_union.1 hw with hw | hw
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hw)
      have hq' := List.all_eq_true.1 hS.bounds q hq
      rw [hU, Bool.false_or] at hq'
      exact of_decide_eq_true hq'
    · have h := List.any_eq_false.1 hU w (mem_classList.1 (List.mem_toFinset.1 hw)).1
      simp at h
  refine (Finset.sum_subset Finset.subset_union_right fun w hwF hw => ?_).trans
    (Finset.sum_congr rfl fun w hw => ?_)
  · cases hU : U.any fun x => decide (x = w)
    · rw [hout w hwF hU, zero_mul]
    obtain ⟨x, hx, hxw⟩ := List.any_eq_true.1 hU
    obtain rfl : x = w := of_decide_eq_true hxw
    have h0 : ∀ a b : ℕ, a ∈ x → g a b = 0 := fun a b ha => dif_neg fun h =>
      hw (List.mem_toFinset.2 (mem_classList_of_sameMember hS h hx ha))
    obtain ⟨-, h3, -⟩ := hS.sorted x hx
    have h : coboundary g x = 0 := by
      have m₀ : x.getD 0 0 ∈ x := getD_mem h3 0
      have m₁ : x.getD 1 0 ∈ x := getD_mem h3 1
      rw [coboundary, h0 _ (x.getD 2 0) m₁, h0 _ (x.getD 2 0) m₀, h0 _ (x.getD 1 0) m₀]
      rfl
    rw [h, mul_zero]
  · cases hU : U.any fun x => decide (x = w)
    · rw [hout w hw hU, zero_mul, zero_mul]
    · rfl

/-- **The chain of a class is a fundamental chain of an orientation.** -/
theorem exists_isOrientation_classChain (hS : IsSignedSurface n T s U)
    (hv : SameMember (n, U) v v) :
    PathConnectedSpace (tetrahedraSpace (n, classList n U v)) ∧
      CompactSpace (tetrahedraSpace (n, classList n U v)) ∧
      (∀ x : tetrahedraSpace (n, classList n U v), ∃ e : OpenPartialHomeomorph
        (tetrahedraSpace (n, classList n U v)) (EuclideanSpace ℝ (Fin 2)), x ∈ e.source) ∧
      ∃ O, IsOrientation O ∧ IsOrientedFundamentalChain O univ (classChain hS v) := by
  classical
  set L := classList n U v with hL
  have hv0 : ∃ l, isWalk (n, U) v v l = true := ⟨[v], isWalk_singleton.2 ⟨rfl, rfl, hv⟩⟩
  have hvL : SameMember (n, L) v v := sameMember_classList hv hv0
  -- connected
  have hpc : PathConnectedSpace (tetrahedraSpace (n, L)) := by
    refine ⟨⟨labelVertex hvL⟩, ?_⟩
    suffices h : ∀ x, Joined (labelVertex hvL) x from fun x y => (h x).symm.trans (h y)
    intro x
    obtain ⟨m, hm, hx, hz⟩ := mem_tetrahedraSpace.1 x.2
    obtain ⟨hmU, -⟩ := mem_classList.1 hm
    obtain ⟨-, h3, hle⟩ := hS.sorted m hmU
    have ha := getD_mem h3 0
    have hsame : SameMember (n, L) (m.getD 0 0) (m.getD 0 0) :=
      ⟨hle _ ha, hle _ ha, m, hm, ha, ha⟩
    obtain ⟨l, hl⟩ := exists_walk_of_mem hS hm ha
    refine ((joined_iff_exists_walk hvL hsame).2 ⟨l, isWalk_classList hl hv0⟩).trans ?_
    exact ⟨(exists_isStraight (labelVertex hsame) x (((convex_faceSet n m).segment_subset
      (labelPoint_mem hsame.1 ha) (mem_faceSet.2 ⟨hx, hz⟩)).trans
        (faceSet_subset (c := (n, L)) hm (List.Subset.refl m)))).choose⟩
  -- compact and closed
  have hclosed : ∀ L' : List (List ℕ), IsCompact (tetrahedraSpace (n, L')) := fun L' =>
    L'.finite_toSet.isCompact_biUnion fun m _ =>
      AbstractSimplicialComplex.isCompact_closedFace _
  have hcpt : CompactSpace (tetrahedraSpace (n, L)) := isCompact_iff_compactSpace.1 (hclosed L)
  -- open in the surface
  have hsub : tetrahedraSpace (n, L) ⊆ tetrahedraSpace (n, U) := fun x hx => by
    obtain ⟨m, hm, h⟩ := mem_tetrahedraSpace.1 hx
    exact mem_tetrahedraSpace.2 ⟨m, (mem_classList.1 hm).1, h⟩
  have hrange : range (Set.inclusion hsub) =
      (Subtype.val ⁻¹' tetrahedraSpace (n, U.filter fun u => decide (u ∉ L)))ᶜ := by
    rw [Set.range_inclusion]
    ext x
    constructor
    · intro hx hx'
      obtain ⟨m, hm, hxs, hz⟩ := mem_tetrahedraSpace.1 hx
      obtain ⟨m', hm', -, hz'⟩ := mem_tetrahedraSpace.1 hx'
      obtain ⟨hm'U, hm'L⟩ := List.mem_filter.1 hm'
      obtain ⟨i, hi⟩ : ∃ i, (x : Fin (n + 1) → ℝ) i ≠ 0 := by
        by_contra! hno
        exact zero_ne_one ((Finset.sum_eq_zero fun i _ => hno i).symm.trans hxs.2)
      have him : (i : ℕ) ∈ m := by_contra fun h => hi (hz i h)
      have him' : (i : ℕ) ∈ m' := by_contra fun h => hi (hz' i h)
      exact of_decide_eq_true hm'L (mem_classList_of_sameMember hS
        ⟨Nat.lt_succ_iff.1 i.2, Nat.lt_succ_iff.1 i.2, m, hm, him, him⟩ hm'U him')
    · intro hx
      obtain ⟨m, hm, h⟩ := mem_tetrahedraSpace.1 x.2
      by_cases hmL : m ∈ L
      · exact mem_tetrahedraSpace.2 ⟨m, hmL, h⟩
      · exact absurd (show x ∈ Subtype.val ⁻¹'
          tetrahedraSpace (n, U.filter fun u => decide (u ∉ L)) from mem_tetrahedraSpace.2
            ⟨m, List.mem_filter.2 ⟨hm, decide_eq_true hmL⟩, h⟩) hx
  have hopen : IsOpenEmbedding (Set.inclusion hsub) :=
    ⟨IsEmbedding.inclusion hsub, hrange ▸
      ((hclosed (U.filter fun u => decide (u ∉ L))).isClosed.preimage
      continuous_subtype_val).isOpen_compl⟩
  have hne : Nonempty (tetrahedraSpace (n, L)) := ⟨labelVertex hvL⟩
  have hchart : ∀ x : tetrahedraSpace (n, L), ∃ e : OpenPartialHomeomorph
      (tetrahedraSpace (n, L)) (EuclideanSpace ℝ (Fin 2)), x ∈ e.source := fun x => by
    obtain ⟨e, he⟩ := hS.chart (Set.inclusion hsub x)
    exact ⟨(hopen.toOpenPartialHomeomorph _).trans e, by simpa using he⟩
  refine ⟨hpc, hcpt, hchart, ?_⟩
  -- a point inside a triangle
  obtain ⟨-, -, u₀, hu₀, -, -⟩ := hvL
  obtain ⟨hs₀, h₀, hle₀⟩ := hS.sorted u₀ (mem_classList.1 hu₀).1
  obtain ⟨b, hb, hgen⟩ := exists_stdSimplex_point_forall_homologousRel 1
  set σ := triangleMap hS hu₀
  have hinj : Function.Injective σ := fun t t' h => Subtype.ext (funext fun i => by
    have h' := congrFun (congrArg Subtype.val h)
      ⟨u₀.getD i 0, Nat.lt_succ_of_le (hle₀ _ (getD_mem h₀ i))⟩
    exact (trianglePoint_apply hs₀ h₀ hle₀ t i).symm.trans
      (h'.trans (trianglePoint_apply hs₀ h₀ hle₀ t' i)))
  have hother : ∀ w ∈ L, (σ b : Fin (n + 1) → ℝ) ∈ faceSet n w → w = u₀ := fun w hw h => by
    obtain ⟨hsw, hw3, -⟩ := hS.sorted w (mem_classList.1 hw).1
    have hsub : u₀ ⊆ w := fun a ha => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      by_contra hmem
      let j : Fin 3 := ⟨i, h₀ ▸ hi⟩
      have h1 := trianglePoint_apply hs₀ h₀ hle₀ b j
      have h2 := (mem_faceSet.1 h).2 ⟨u₀.getD j 0, Nat.lt_succ_of_le (hle₀ _ (getD_mem h₀ j))⟩
        (show u₀.getD i 0 ∉ w by rwa [List.getD_eq_getElem _ _ hi])
      exact (hb j).ne' (h1.symm.trans h2)
    exact ((hs₀.nodup.subperm hsub).perm_of_length_le (by omega)).symm.eq_of_pairwise'
      (hsw.imp le_of_lt) (hs₀.imp le_of_lt)
  have hnhds : range σ ∈ 𝓝 (σ b) := by
    let B : Set (tetrahedraSpace (n, L)) :=
      ⋃ w ∈ {w | w ∈ L ∧ w ≠ u₀}, Subtype.val ⁻¹' faceSet n w
    have hB : IsClosed B := (L.finite_toSet.subset fun w hw => hw.1).isClosed_biUnion fun w _ =>
      (AbstractSimplicialComplex.isCompact_closedFace _).isClosed.preimage continuous_subtype_val
    refine Filter.mem_of_superset (hB.isOpen_compl.mem_nhds ?_) fun x hx => ?_
    · simp only [B, mem_compl_iff, mem_iUnion, not_exists]
      exact fun w hw h => hw.2 (hother w hw.1 h)
    · obtain ⟨m, hm, hxm⟩ := mem_tetrahedraSpace.1 x.2
      by_cases hmu : m = u₀
      · subst hmu
        obtain ⟨t, ht⟩ := exists_trianglePoint_eq hs₀ h₀ hle₀ (mem_faceSet.2 hxm)
        exact ⟨t, Subtype.ext ht⟩
      · exact absurd (mem_iUnion₂.2 ⟨m, ⟨hm, hmu⟩, mem_faceSet.2 hxm⟩) hx
  obtain ⟨-, hmul⟩ := hgen σ (σ.continuous.isClosedEmbedding hinj).isEmbedding hnhds
  refine exists_isOrientation_of_cycle two_ne_zero hchart (boundary_classChain hS v)
    (p := σ b) fun c hc => ?_
  obtain ⟨m, hm⟩ := hmul c hc
  set k := faceCoeff (signedFaces T s) u₀
  refine ⟨m * k, hm.trans ?_⟩
  have hrest : classChain hS v - Finsupp.single (triangleSimplex hS hu₀) k ∈
      singularChainsIn _ {σ b}ᶜ 2 := by
    rw [classChain, ← Finset.add_sum_erase _ _
      (Finset.mem_univ (⟨u₀, List.mem_toFinset.2 hu₀⟩ : L.toFinset)), add_sub_cancel_left]
    refine Submodule.sum_mem _ fun w hw => (mem_singularChainsIn_iff _).2 fun τ hτ t ht => ?_
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hτ), triangleSimplex,
      SingularSimplex.toMap_ofMap, mem_singleton_iff] at ht
    have hwL := List.mem_toFinset.1 w.2
    obtain ⟨-, hw3, hwle⟩ := hS.sorted w.1 (mem_classList.1 hwL).1
    have hmem : (σ b : Fin (n + 1) → ℝ) ∈ faceSet n w.1 := ht ▸ trianglePoint_mem hw3 hwle t
    exact (Finset.mem_erase.1 hw).1 (Subtype.ext (hother _ hwL hmem))
  have hk : k * k = 1 := Int.isUnit_mul_self (Int.isUnit_iff.2 (hS.coeff _ (mem_classList.1 hu₀).1))
  have h1 := ((HomologousRel.of_sub (HomologousRel.of_mem hrest)).zsmul (m * k))
  rwa [Finsupp.smul_single, smul_eq_mul, mul_assoc, hk, mul_one] at h1

end LowDimensionalTopology.BoundarySign
