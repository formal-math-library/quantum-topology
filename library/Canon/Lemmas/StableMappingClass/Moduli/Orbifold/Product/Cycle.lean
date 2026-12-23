/-
The shuffle product of two singular cycles and the value of a cross product of classes on it.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Product.Cap
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Product.Evaluation
import Canon.Lemmas.AlgebraicTopology.CochainCupComm
import Mathlib.LinearAlgebra.Finsupp.SumProd

/-!
# The cross product of singular cycles

The shuffle product of vertex lists, read in a pair of singular simplices, gives the cross
product of singular chains in the product of two spaces.  The cross product of two cycles is a
cycle, exchanging the factors multiplies it by the sign of the product of the degrees, and the
cross product of two cohomology classes takes on it the product of their values.

## Main results

* `StableMappingClass.Moduli.crossChain`: the cross product;
* `singularChainBoundary_crossChain`: it is a cycle;
* `evalCycle_crossChain`: the value of a cross product of classes.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite
open StableMappingClass.Moduli.VertexList

universe u

noncomputable section

namespace StableMappingClass.Moduli

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The singular simplex `t ↦ (σ t, τ t)` of a product. -/
def pairSimplex {r : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋r⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋r⦌) :
    (TopCat.toSSet.obj (TopCat.of (X × Y))) _⦋r⦌ :=
  SingularSimplex.ofMap ((SingularSimplex.toMap σ).prodMk (SingularSimplex.toMap τ))

/-- The vertices given by a list. -/
def listVertices {A : Type*} {r : ℕ} (l : List A) (h : l.length = r + 1) : Fin (r + 1) → A :=
  fun i => l[(i : ℕ)]'(h.symm ▸ i.isLt)

/-- The singular simplices of a product read from lists of pairs of vertices of two simplices. -/
def readList (r : ℕ) {m n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌) :
    (List (Fin (m + 1) × Fin (n + 1)) →₀ ℤ) →ₗ[ℤ] singularChain (X × Y) r :=
  Finsupp.linearCombination ℤ fun l =>
    if h : l.length = r + 1 then
      Finsupp.single (pairSimplex (SingularSimplex.reindex (Prod.fst ∘ listVertices l h) σ)
        (SingularSimplex.reindex (Prod.snd ∘ listVertices l h) τ)) 1
    else 0

/-- The cross product of chains of degrees `m` and `n`, in the degree `r = m + n`. -/
def crossChain (r : ℕ) {m n : ℕ} (z : singularChain X m) (w : singularChain Y n) :
    singularChain (X × Y) r :=
  Finsupp.linearCombination ℤ (fun σ => Finsupp.linearCombination ℤ
    (fun τ => readList r σ τ (shuffle (List.finRange (m + 1)) (List.finRange (n + 1)))) w) z

/-- A simplex read from a list. -/
theorem readList_single {r m n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌) (l : List (Fin (m + 1) × Fin (n + 1))) (a : ℤ)
    (h : l.length = r + 1) :
    readList r σ τ (Finsupp.single l a) =
      Finsupp.single (pairSimplex (SingularSimplex.reindex (Prod.fst ∘ listVertices l h) σ)
        (SingularSimplex.reindex (Prod.snd ∘ listVertices l h) τ)) a := by
  rw [readList, Finsupp.linearCombination_single, dif_pos h, Finsupp.smul_single_one]

/-- The vertices of a list with one entry omitted. -/
theorem listVertices_eraseIdx {A : Type*} {r : ℕ} (l : List A) (h : l.length = r + 2)
    (i : Fin (r + 2)) (h' : (l.eraseIdx i).length = r + 1) :
    listVertices (l.eraseIdx i) h' = listVertices l h ∘ i.succAbove := by
  funext j
  simp only [listVertices, Function.comp_apply, List.getElem_eraseIdx]
  split_ifs with hji
  · simp [Fin.succAbove_of_castSucc_lt _ _ (show j.castSucc < i from hji)]
  · simp [Fin.succAbove_of_le_castSucc _ _ (show i ≤ j.castSucc from not_lt.1 hji)]

/-- Reading a boundary gives the boundary of what is read. -/
theorem singularChainBoundary_readList {r m n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌) (l : List (Fin (m + 1) × Fin (n + 1)))
    (h : l.length = r + 2) :
    singularChainBoundary (X × Y) (r + 1) (readList (r + 1) σ τ (Finsupp.single l 1)) =
      readList r σ τ (boundaryOfList ℤ l) := by
  rw [readList_single σ τ l 1 h, singularChainBoundary_single_succ, boundaryOfList_eq_sum,
    map_sum, h, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h' : (l.eraseIdx i).length = r + 1 := by
    rw [List.length_eraseIdx_of_lt (by omega), h]
    omega
  rw [map_zsmul, readList_single σ τ _ 1 h']
  congr 2
  rw [listVertices_eraseIdx l h i h', ← Function.comp_assoc, ← Function.comp_assoc,
    ← SingularSimplex.reindex_reindex i.succAbove (Prod.fst ∘ listVertices l h) σ,
    ← SingularSimplex.reindex_reindex i.succAbove (Prod.snd ∘ listVertices l h) τ]
  rfl

/-- Lists of pairs moved by maps of the vertices. -/
theorem readList_mapList {r m n m' n' : ℕ} (f : Fin (m' + 1) → Fin (m + 1))
    (g : Fin (n' + 1) → Fin (n + 1)) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌)
    (x : List (Fin (m' + 1) × Fin (n' + 1)) →₀ ℤ) :
    readList r σ τ (mapList ℤ (Prod.map f g) x) =
      readList r (SingularSimplex.reindex f σ) (SingularSimplex.reindex g τ) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single l a =>
    rw [mapList_single]
    by_cases h : l.length = r + 1
    · rw [readList_single _ _ _ _ h, readList_single _ _ _ _ (by simpa using h),
        SingularSimplex.reindex_reindex, SingularSimplex.reindex_reindex]
      have e : listVertices (l.map (Prod.map f g)) (by simpa using h) =
          Prod.map f g ∘ listVertices l h := funext fun i => by simp [listVertices]
      rw [e]
      rfl
    · simp [readList, h]

/-- The alternating sum over the faces of a simplex of a cycle. -/
theorem linearCombination_faces_eq_zero {M : Type*} [AddCommGroup M] {m : ℕ}
    {z : singularChain X (m + 1)} (hz : singularChainBoundary X (m + 1) z = 0)
    (G : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌ → M) :
    Finsupp.linearCombination ℤ (fun σ => ∑ i : Fin (m + 2),
      (-1 : ℤ) ^ (i : ℕ) • G ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)) z = 0 := by
  have h : ∀ c : singularChain X (m + 1), Finsupp.linearCombination ℤ (fun σ => ∑ i : Fin (m + 2),
      (-1 : ℤ) ^ (i : ℕ) • G ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)) c =
      Finsupp.linearCombination ℤ G (singularChainBoundary X (m + 1) c : singularChain X m) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd =>
      rw [map_add, hc, hd, map_add]
      exact (map_add (Finsupp.linearCombination ℤ G) _ _).symm
    | single σ a =>
      rw [Finsupp.linearCombination_single, singularChainBoundary_single_succ, Finset.smul_sum]
      refine Eq.trans ?_ (map_sum (Finsupp.linearCombination ℤ G) _ _).symm
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, Finsupp.linearCombination_single, smul_comm]
  rw [h z, hz]
  exact map_zero _

/-- Reading the shuffles of the faces of the first list. -/
theorem readList_faces_left {r m : ℕ} {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m + 1⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌) :
    readList r σ τ (Finsupp.linearCombination ℤ (fun l => shuffle l (List.finRange (n + 1)))
        (boundaryOfList ℤ (List.finRange (m + 2)))) =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
        readList r ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) τ
          (shuffle (List.finRange (m + 1)) (List.finRange (n + 1))) := by
  rw [boundaryOfList_finRange, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, Finsupp.linearCombination_single, one_smul]
  congr 1
  conv_lhs => rw [← List.map_id (List.finRange (n + 1)), ← mapList_shuffle, readList_mapList,
    SingularSimplex.reindex_id]
  rfl

/-- Reading the shuffles with the faces of the second list. -/
theorem readList_faces_right {r m n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n + 1⦌) :
    readList r σ τ (Finsupp.linearCombination ℤ (fun l => shuffle (List.finRange (m + 1)) l)
        (boundaryOfList ℤ (List.finRange (n + 2)))) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        readList r σ ((TopCat.toSSet.obj (TopCat.of Y)).δ i τ)
          (shuffle (List.finRange (m + 1)) (List.finRange (n + 1))) := by
  rw [boundaryOfList_finRange, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, Finsupp.linearCombination_single, one_smul]
  congr 1
  conv_lhs => rw [← List.map_id (List.finRange (m + 1)), ← mapList_shuffle, readList_mapList,
    SingularSimplex.reindex_id]
  rfl

/-- The lists in the shuffle product of the lists of all vertices. -/
theorem length_of_mem_support_shuffle_finRange {m n : ℕ}
    {l : List (Fin (m + 1) × Fin (n + 1))}
    (hl : l ∈ (shuffle (List.finRange (m + 1)) (List.finRange (n + 1))).support) :
    l.length = m + n + 1 := by
  have h := length_of_mem_support_shuffle hl
  simp only [List.length_finRange] at h
  omega

/-- **The cross product of two cycles is a cycle.** -/
theorem singularChainBoundary_crossChain {r m n : ℕ} (hr : m + n = r) {z : singularChain X m}
    (hz : singularChainBoundary X m z = 0) {w : singularChain Y n}
    (hw : singularChainBoundary Y n w = 0) :
    singularChainBoundary (X × Y) r (crossChain r z w) = 0 := by
  classical
  rcases r with _ | r
  · rfl
  -- the part of the boundary coming from each factor
  set S := shuffle (List.finRange (m + 1)) (List.finRange (n + 1))
  have hbd : ∀ σ τ, singularChainBoundary (X × Y) (r + 1) (readList (r + 1) σ τ S) =
      readList r σ τ (listBoundary ℤ S) := by
    intro σ τ
    conv_lhs => rw [← Finsupp.sum_single S, Finsupp.sum, map_sum, map_sum]
    conv_rhs => rw [← Finsupp.sum_single S, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← Finsupp.smul_single_one l (S l), map_zsmul, map_zsmul, map_zsmul, map_zsmul,
      singularChainBoundary_readList σ τ l
        (by rw [length_of_mem_support_shuffle_finRange hl]; omega),
      listBoundary_single, one_smul]
  have hpoint : pointTerm (List.finRange (m + 1)) (List.finRange (n + 1)) =
      (0 : List (Fin (m + 1) × Fin (n + 1)) →₀ ℤ) := by
    rcases m with _ | m <;> rcases n with _ | n
    · omega
    all_goals simp [List.finRange_succ, pointTerm]
  let L : ((TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) → ((TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌) →
      singularChain (X × Y) r := fun σ τ => readList r σ τ
    (Finsupp.linearCombination ℤ (fun l => shuffle l (List.finRange (n + 1)))
      (boundaryOfList ℤ (List.finRange (m + 1))))
  let M : ((TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) → ((TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌) →
      singularChain (X × Y) r := fun σ τ => readList r σ τ
    (Finsupp.linearCombination ℤ (fun l => shuffle (List.finRange (m + 1)) l)
      (boundaryOfList ℤ (List.finRange (n + 1))))
  have hsplit : ∀ σ τ, singularChainBoundary (X × Y) (r + 1) (readList (r + 1) σ τ S) =
      L σ τ + (-1 : ℤ) ^ (m + 1 + 1) • M σ τ := by
    intro σ τ
    rw [hbd, listBoundary_shuffle, hpoint, zero_add, map_add, map_zsmul, List.length_finRange]
  have hL : ∀ τ, ∑ σ ∈ z.support, z σ • L σ τ = 0 := by
    intro τ
    rcases m with _ | m
    · refine Finset.sum_eq_zero fun σ _ => ?_
      simp [L, List.finRange_succ, boundaryOfList]
    · have := linearCombination_faces_eq_zero hz fun σ' =>
        readList r σ' τ (shuffle (List.finRange (m + 1)) (List.finRange (n + 1)))
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
      refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) this
      rw [show L σ τ = _ from readList_faces_left σ τ]
  have hM : ∀ σ, ∑ τ ∈ w.support, w τ • M σ τ = 0 := by
    intro σ
    rcases n with _ | n
    · refine Finset.sum_eq_zero fun τ _ => ?_
      simp [M, List.finRange_succ, boundaryOfList]
    · have := linearCombination_faces_eq_zero hw fun τ' =>
        readList r σ τ' (shuffle (List.finRange (m + 1)) (List.finRange (n + 1)))
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
      refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_) this
      rw [show M σ τ = _ from readList_faces_right σ τ]
  simp only [crossChain, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_zsmul]
  rw [Finset.sum_congr rfl fun σ _ => congrArg (z σ • ·)
    (Finset.sum_congr rfl fun τ _ => congrArg (w τ • ·) (hsplit σ τ))]
  simp only [smul_add, Finset.sum_add_distrib, smul_comm _ ((-1 : ℤ) ^ (m + 1 + 1)),
    ← Finset.smul_sum, hM, smul_zero, add_zero]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun τ _ => ?_
  simp only [smul_comm (z _) (w τ), ← Finset.smul_sum, hL, smul_zero]

/-- Exchanging the factors. -/
theorem singularChainPush_swap_crossChain {r m n : ℕ} (z : singularChain X m)
    (w : singularChain Y n) :
    singularChainPush r (⟨Prod.swap, continuous_swap⟩ : C(X × Y, Y × X)) (crossChain r z w) =
      (-1 : ℤ) ^ (m * n) • crossChain r w z := by
  classical
  have h : ∀ (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌)
      (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌) (x : List (Fin (m + 1) × Fin (n + 1)) →₀ ℤ),
      singularChainPush r (⟨Prod.swap, continuous_swap⟩ : C(X × Y, Y × X)) (readList r σ τ x) =
        readList r τ σ (mapList ℤ Prod.swap x) := by
    intro σ τ x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single l a =>
      rw [mapList_single]
      by_cases hl : l.length = r + 1
      · rw [readList_single _ _ _ _ hl, readList_single _ _ _ _ (by simpa using hl),
          singularChainPush_single]
        have e : listVertices (l.map Prod.swap) (by simpa using hl) =
            Prod.swap ∘ listVertices l hl := funext fun i => by simp [listVertices]
        rw [e]
        rfl
      · simp [readList, hl]
  simp only [crossChain, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_zsmul, h,
    mapList_swap_shuffle, List.length_finRange, Nat.add_sub_cancel, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_comm (z σ) (w τ), smul_comm ((-1 : ℤ) ^ (m * n)) (w τ),
    smul_comm ((-1 : ℤ) ^ (m * n)) (z σ)]

/-! ### Values of cochains -/

/-- The value of a cochain on the simplex read from a list in a simplex. -/
def listValue {m : ℕ} (p : ℕ) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌)
    (φ : singularCochain X ℂ p) (l : List (Fin (m + 1))) : ℂ :=
  if h : l.length = p + 1 then φ (SingularSimplex.reindex (listVertices l h) σ) else 0

/-- The values of a cochain on the simplices of a chain, summed with their coefficients. -/
def listTotal {m : ℕ} (p : ℕ) (z : singularChain X m) (φ : singularCochain X ℂ p)
    (l : List (Fin (m + 1))) : ℂ :=
  Finsupp.linearCombination ℤ (fun σ => listValue p σ φ l) z

/-- The values of a cocycle on the simplices of a chain are killed by the coboundary. -/
theorem listCoboundary_listTotal {m p : ℕ} (z : singularChain X m) {φ : singularCochain X ℂ p}
    (hφ : φ ∈ singularCocyclesB ℂ X ℂ p) (t : List (Fin (m + 1))) :
    listCoboundary ℂ (listTotal p z φ) t = 0 := by
  classical
  have hsum : listCoboundary ℂ (listTotal p z φ) t =
      ∑ i ∈ Finset.range t.length, (-1 : ℂ) ^ i * listTotal p z φ (t.eraseIdx i) := by
    simp [listCoboundary, boundaryOfList_eq_sum, map_sum]
  rw [hsum]
  by_cases ht : t.length = p + 2
  · rw [ht, Finset.sum_range]
    simp only [listTotal, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have h0 := congrFun (LinearMap.mem_ker.1 hφ)
      (SingularSimplex.reindex (listVertices t ht) σ)
    simp only [singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
    have e : ∀ i : Fin (p + 2), (-1 : ℂ) ^ (i : ℕ) * (z σ • listValue p σ φ (t.eraseIdx i)) =
        z σ • ((-1 : ℤ) ^ (i : ℕ) • φ ((TopCat.toSSet.obj (TopCat.of X)).δ i
          (SingularSimplex.reindex (listVertices t ht) σ))) := fun i => by
      have h' : (t.eraseIdx i).length = p + 1 := by
        rw [List.length_eraseIdx_of_lt (by omega), ht]
        omega
      rw [listValue, dif_pos h', listVertices_eraseIdx t ht i h',
        SingularSimplex.δ_eq_reindex, SingularSimplex.reindex_reindex, mul_smul_comm,
        zsmul_eq_mul, zsmul_eq_mul]
      simp [zsmul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.smul_sum, h0, smul_zero]
  · refine Finset.sum_eq_zero fun i hi => ?_
    have : (t.eraseIdx i).length ≠ p + 1 := by
      rw [List.length_eraseIdx_of_lt (Finset.mem_range.1 hi)]
      have := Finset.mem_range.1 hi
      omega
    simp [listTotal, listValue, this, Finsupp.linearCombination_apply]

/-- The values of a cocycle on a cycle form a list cocycle. -/
theorem isListCocycle_listTotal {m p : ℕ} {z : singularChain X m}
    (hz : singularChainBoundary X m z = 0) {φ : singularCochain X ℂ p}
    (hφ : φ ∈ singularCocyclesB ℂ X ℂ p) : IsListCocycle ℂ p m (listTotal p z φ) where
  coboundary_eq_zero := listCoboundary_listTotal z hφ
  face_eq_zero t := by
    classical
    rcases m with _ | m
    · have : t = [] := by
        rcases t with _ | ⟨a, t⟩
        · rfl
        · exact a.elim0
      subst this
      simp [listTotal, listValue, Finsupp.linearCombination_apply]
    · have h := linearCombination_faces_eq_zero hz fun σ' => listValue p σ' φ t
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
      simp only [listTotal, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) h
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : listValue p σ φ (t.map i.succAbove) =
          listValue p ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) φ t := by
        by_cases ht : t.length = p + 1
        · rw [listValue, listValue, dif_pos ht, dif_pos (by simpa using ht),
            SingularSimplex.δ_eq_reindex, SingularSimplex.reindex_reindex]
          congr 2
          funext j
          simp [listVertices]
        · simp [listValue, ht]
      rw [e, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
      push_cast
      ring

/-- The values of a cochain of the degree of the chain at the list of all vertices. -/
theorem listTotal_finRange {m : ℕ} (z : singularChain X m) (φ : singularCochain X ℂ m) :
    listTotal m z φ (List.finRange (m + 1)) = Finsupp.linearCombination ℤ φ z := by
  rw [listTotal]
  congr 2
  funext σ
  rw [listValue, dif_pos List.length_finRange]
  congr 1
  conv_rhs => rw [← SingularSimplex.reindex_id σ]
  congr 1
  funext j
  simp [listVertices]

/-- The value of a product of pulled back cochains on the cross product. -/
theorem linearCombination_cross_crossChain {r m n p q : ℕ} (hmn : m + n = r) (hpq : p + q = r)
    (z : singularChain X m) (w : singularChain Y n) (φ : singularCochain X ℂ p)
    (ψ : singularCochain Y ℂ q) :
    Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul ℂ ℂ) p q r
        (singularCochainMap ℂ ℂ p (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) φ)
        (singularCochainMap ℂ ℂ q (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y)) ψ))
      (crossChain r z w) =
    Finsupp.linearCombination ℂ (listTotal q w ψ) (capChain ℂ p (listTotal p z φ)
      (shuffle (List.finRange (m + 1)) (List.finRange (n + 1)))) := by
  classical
  set χ := cochainCupAux (LinearMap.mul ℂ ℂ) p q r
    (singularCochainMap ℂ ℂ p (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) φ)
    (singularCochainMap ℂ ℂ q (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y)) ψ)
  set S := shuffle (List.finRange (m + 1)) (List.finRange (n + 1))
  have hterm : ∀ σ τ, ∀ l ∈ S.support,
      Finsupp.linearCombination ℤ χ (readList r σ τ (Finsupp.single l 1)) =
        listValue p σ φ ((l.take (p + 1)).map Prod.fst) *
          listValue q τ ψ ((l.drop p).map Prod.snd) := by
    intro σ τ l hl
    have hlen := length_of_mem_support_shuffle_finRange hl
    have h1 : ((l.take (p + 1)).map Prod.fst).length = p + 1 := by
      simp only [List.length_map, List.length_take]; omega
    have h2 : ((l.drop p).map Prod.snd).length = q + 1 := by
      simp only [List.length_map, List.length_drop]; omega
    rw [readList_single σ τ l 1 (by omega), Finsupp.linearCombination_single, one_smul,
      listValue, dif_pos h1, listValue, dif_pos h2]
    simp only [χ, cochainCupAux_apply, LinearMap.mul_apply']
    congr 1
    · change φ (SingularSimplex.reindex (frontFace p r).toOrderHom
        (SingularSimplex.reindex (Prod.fst ∘ listVertices l _) σ)) = _
      rw [SingularSimplex.reindex_reindex]
      congr 2
      funext j
      have hj : min (j : ℕ) r = j := by have := j.isLt; omega
      simp [listVertices, frontFace_val, hj, List.getElem_take]
    · change ψ (SingularSimplex.reindex (backFace q r).toOrderHom
        (SingularSimplex.reindex (Prod.snd ∘ listVertices l _) τ)) = _
      rw [SingularSimplex.reindex_reindex]
      congr 2
      funext j
      have hj : r - (q - (j : ℕ)) = p + j := by have := j.isLt; omega
      simp [listVertices, backFace_val, hj, List.getElem_drop]
  have hcap : Finsupp.linearCombination ℂ (listTotal q w ψ) (capChain ℂ p (listTotal p z φ) S) =
      ∑ l ∈ S.support, (S l : ℂ) *
        (listTotal p z φ ((l.take (p + 1)).map Prod.fst) *
          listTotal q w ψ ((l.drop p).map Prod.snd)) := by
    rw [capChain, Finsupp.linearCombination_apply ℤ, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [map_zsmul, capList_of_lt (by rw [length_of_mem_support_shuffle_finRange hl]; omega),
      Finsupp.linearCombination_single, smul_eq_mul, zsmul_eq_mul]
  have hread : ∀ σ τ, Finsupp.linearCombination ℤ χ (readList r σ τ S) =
      ∑ l ∈ S.support, (S l : ℂ) * (listValue p σ φ ((l.take (p + 1)).map Prod.fst) *
        listValue q τ ψ ((l.drop p).map Prod.snd)) := by
    intro σ τ
    conv_lhs => rw [← Finsupp.sum_single S, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← Finsupp.smul_single_one l (S l), map_zsmul, map_zsmul, hterm σ τ l hl, zsmul_eq_mul]
  rw [hcap, crossChain, Finsupp.apply_linearCombination]
  simp only [Function.comp_def, Finsupp.apply_linearCombination]
  simp only [S] at hread ⊢
  simp only [hread]
  simp only [listTotal, Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]; enter [2, x]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ =>
    Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The value on the cross product of the product of two cocycles of degrees at most those of the
cycles in the first factor. -/
theorem linearCombination_cross_crossChain_of_le {r m n p q : ℕ} (hmn : m + n = r)
    (hpq : p + q = r) (hp : p ≤ m) {z : singularChain X m}
    (hz : singularChainBoundary X m z = 0) {w : singularChain Y n}
    (hw : singularChainBoundary Y n w = 0) {φ : singularCochain X ℂ p}
    (hφ : φ ∈ singularCocyclesB ℂ X ℂ p) {ψ : singularCochain Y ℂ q}
    (hψ : ψ ∈ singularCocyclesB ℂ Y ℂ q) :
    Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul ℂ ℂ) p q r
        (singularCochainMap ℂ ℂ p (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) φ)
        (singularCochainMap ℂ ℂ q (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y)) ψ))
      (crossChain r z w) =
    if p = m then listTotal p z φ (List.finRange (m + 1)) *
      listTotal q w ψ (List.finRange (n + 1)) else 0 := by
  rw [linearCombination_cross_crossChain hmn hpq,
    linearCombination_cap_shuffle hp (isListCocycle_listTotal hz hφ)
      (isListCocycle_listTotal hw hψ)]

/-- **The cross product of classes on the cross product of cycles.** -/
theorem evalCycle_crossChain {r m n : ℕ} (hr : m + n = r) {z : singularChain X m}
    (hz : singularChainBoundary X m z = 0) {w : singularChain Y n}
    (hw : singularChainBoundary Y n w = 0) (a : ComplexCohomology X) (b : ComplexCohomology Y) :
    evalCycle (crossChain r z w) (singularChainBoundary_crossChain hr hz hw)
      (ComplexCohomology.pullback (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) a *
        ComplexCohomology.pullback (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y)) b) =
      evalCycle z hz a * evalCycle w hw b := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, add_mul, ha, ha']
  | of p a =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add b b' hb hb' => simp only [map_add, mul_add, hb, hb']
    | of q b =>
      rw [singularCohomologyRingMap_of, singularCohomologyRingMap_of, DirectSum.of_mul_of]
      obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
      obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq b
      change _ = evalCycle z hz (ComplexCohomology.of p (Submodule.Quotient.mk φ)) *
        evalCycle w hw (ComplexCohomology.of q (Submodule.Quotient.mk ψ))
      by_cases hpq : p + q = r
      · subst hpq
        set φ' := singularCocycleMap ℂ ℂ p (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) φ
        set ψ' := singularCocycleMap ℂ ℂ q (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y)) ψ
        refine Eq.trans (evalCycle_of_mk _ _
          ⟨cochainCup (LinearMap.mul ℂ ℂ) p q φ'.1 ψ'.1,
            cochainCup_mem_singularCocycles _ φ'.2 ψ'.2⟩) ?_
        rcases Nat.lt_or_ge m p with hlt | hge
        · -- exchange the factors
          erw [evalCycle_of_ne z hz (show p ≠ m by omega)]
          rw [zero_mul]
          have hcomm := linearCombination_eq_zero_of_mem_singularCoboundariesB
            (cochainCupAux_sub_mem_singularCoboundaries (LinearMap.mul ℂ ℂ) φ'.2 ψ'.2)
            (singularChainBoundary_crossChain hr hz hw)
          have hflip : (LinearMap.mul ℂ ℂ).flip = LinearMap.mul ℂ ℂ :=
            LinearMap.ext fun x => LinearMap.ext fun y => mul_comm y x
          rw [hflip] at hcomm
          set sw : C(X × Y, Y × X) := ⟨Prod.swap, continuous_swap⟩
          have hzero : Finsupp.linearCombination ℤ
              (cochainCupAux (LinearMap.mul ℂ ℂ) q p (p + q) ψ'.1 φ'.1)
              (crossChain (p + q) z w) = 0 := by
            have h := linearCombination_cross_crossChain_of_le (r := p + q) (m := n) (n := m)
              (p := q) (q := p) (by omega) (by omega) (by omega) hw hz ψ.2 φ.2
            rw [if_neg (by omega), ← one_smul ℤ (crossChain (p + q) w z),
              ← show ((-1 : ℤ) ^ (m * n) * (-1) ^ (m * n)) = 1 by
                rw [← pow_add]; exact Even.neg_one_pow ⟨m * n, rfl⟩,
              mul_smul, ← singularChainPush_swap_crossChain, map_zsmul,
              linearCombination_singularChainPush] at h
            exact (smul_eq_zero.1 h).resolve_left (pow_ne_zero _ (by norm_num))
          have hsub := map_sub (evalChainCochain (crossChain (p + q) z w))
            (cochainCupAux (LinearMap.mul ℂ ℂ) p q (p + q) φ'.1 ψ'.1)
            ((-1 : ℤ) ^ (p * q) • cochainCupAux (LinearMap.mul ℂ ℂ) q p (p + q) ψ'.1 φ'.1)
          rw [map_zsmul] at hsub
          have h3 : evalChainCochain (crossChain (p + q) z w)
              (cochainCupAux (LinearMap.mul ℂ ℂ) q p (p + q) ψ'.1 φ'.1) = 0 := hzero
          rw [h3, smul_zero, sub_zero] at hsub
          exact hsub.symm.trans hcomm
        · refine Eq.trans (linearCombination_cross_crossChain_of_le hr rfl hge hz hw φ.2 ψ.2) ?_
          split_ifs with hpm
          · subst hpm
            obtain rfl : q = n := by omega
            erw [evalCycle_of_mk, evalCycle_of_mk]
            rw [listTotal_finRange, listTotal_finRange]
          · erw [evalCycle_of_ne z hz hpm]
            rw [zero_mul]
      · refine Eq.trans (evalCycle_of_ne _ _ hpq _) ?_
        rcases eq_or_ne p m with rfl | hpm
        · erw [evalCycle_of_ne w hw (show q ≠ n by omega)]
          rw [mul_zero]
        · erw [evalCycle_of_ne z hz hpm]
          rw [zero_mul]

end StableMappingClass.Moduli
