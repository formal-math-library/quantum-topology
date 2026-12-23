/-
The boundary of a cross product of singular chains, and the values of cochains on it.
-/
import Canon.Lemmas.StableMappingClass.Recon.Kunneth.Bicochain

/-!
# Cross products of singular chains

The boundary of the cross product of two singular chains is given by the boundaries of the two
chains.  The value of the product of two pulled back cochains on a cross product is the value of a
cross product of two functions on lists of vertices on a shuffle product.

## Main definitions

* `AlgebraicTopology.CrossProduct.listTotal`: the values of a cochain on the simplices of a chain.

## Main results

* `AlgebraicTopology.CrossProduct.singularChainBoundary_crossChain`: the boundary.
* `AlgebraicTopology.CrossProduct.linearCombination_cochainCupAux_crossChain`: the values.
-/

open Simplicial
open StableMappingClass.Moduli.VertexList
open StableMappingClass.Moduli (crossChain readList readList_single readList_faces_left
  readList_faces_right listVertices listVertices_eraseIdx length_of_mem_support_shuffle_finRange)
open StableMappingClass.Recon (singularChainBoundary_readList')

universe u v

noncomputable section

namespace AlgebraicTopology.CrossProduct

variable {R : Type v} [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The alternating sum over the faces of the simplices of a chain is the sum over its boundary. -/
theorem linearCombination_faces {M : Type*} [AddCommGroup M] {m : ℕ} (z : singularChain X (m + 1))
    (G : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌ → M) :
    Finsupp.linearCombination ℤ (fun σ => ∑ i : Fin (m + 2),
      (-1 : ℤ) ^ (i : ℕ) • G ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)) z =
      Finsupp.linearCombination ℤ G (singularChainBoundary X (m + 1) z : singularChain X m) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    rw [map_add, hc, hd, map_add]
    exact (map_add (Finsupp.linearCombination ℤ G) _ _).symm
  | single σ a =>
    rw [Finsupp.linearCombination_single, singularChainBoundary_single_succ, Finset.smul_sum]
    refine Eq.trans ?_ (map_sum (Finsupp.linearCombination ℤ G) _ _).symm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, Finsupp.linearCombination_single, smul_comm]

/-- The cross product is additive in the first chain. -/
theorem crossChain_add_left {r m n : ℕ} (z z' : singularChain X m) (w : singularChain Y n) :
    crossChain r (z + z') w = crossChain r z w + crossChain r z' w :=
  map_add _ _ _

/-- The cross product is additive in the second chain. -/
theorem crossChain_add_right {r m n : ℕ} (z : singularChain X m) (w w' : singularChain Y n) :
    crossChain r z (w + w') = crossChain r z w + crossChain r z w' := by
  simp only [crossChain, map_add, Finsupp.linearCombination_apply, smul_add, Finsupp.sum_add]

/-- The cross product of two simplices. -/
theorem crossChain_single {r m n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌) (a b : ℤ) :
    crossChain r (Finsupp.single σ a) (Finsupp.single τ b) =
      a • b • readList r σ τ (shuffle (List.finRange (m + 1)) (List.finRange (n + 1))) := by
  rw [crossChain, Finsupp.linearCombination_single, Finsupp.linearCombination_single]

/-- **The boundary of a cross product.** -/
theorem singularChainBoundary_crossChain {r m n : ℕ} (hr : m + n = r + 1)
    (z : singularChain X m) (w : singularChain Y n) :
    singularChainBoundary (X × Y) (r + 1) (crossChain (r + 1) z w) =
      crossChain r (singularChainBoundary X m z) w +
        (-1 : ℤ) ^ m • crossChain r z (singularChainBoundary Y n w) := by
  induction z using Finsupp.induction_linear with
  | zero => simp [crossChain]
  | add z z' hz hz' =>
    simp only [crossChain_add_left, map_add, hz, hz', smul_add]
    abel
  | single σ a =>
    induction w using Finsupp.induction_linear with
    | zero => simp [crossChain, Finsupp.linearCombination_apply]
    | add w w' hw hw' =>
      simp only [crossChain_add_right, map_add, hw, hw', smul_add]
      abel
    | single τ b =>
      have hpoint : pointTerm (List.finRange (m + 1)) (List.finRange (n + 1)) =
          (0 : List (Fin (m + 1) × Fin (n + 1)) →₀ ℤ) := by
        rcases m with _ | m <;> rcases n with _ | n
        · omega
        all_goals simp [List.finRange_succ, pointTerm]
      rw [crossChain_single, map_zsmul, map_zsmul, singularChainBoundary_readList',
        listBoundary_shuffle, hpoint, zero_add, map_add, map_zsmul, List.length_finRange,
        show (-1 : ℤ) ^ (m + 1 + 1) = (-1) ^ m by ring, smul_add, smul_add]
      congr 1
      · rcases m with _ | m
        · simp [List.finRange_succ, boundaryOfList, singularChainBoundary, crossChain]
        · rw [readList_faces_left, singularChainBoundary_single_succ]
          simp only [crossChain, map_sum, map_zsmul, Finsupp.linearCombination_single,
            Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_comm ((-1 : ℤ) ^ (i : ℕ)) a, smul_comm ((-1 : ℤ) ^ (i : ℕ)) b]
          rfl
      · rw [smul_comm b, smul_comm a]
        congr 1
        rcases n with _ | n
        · simp [List.finRange_succ, boundaryOfList, singularChainBoundary, crossChain]
        · rw [readList_faces_right, singularChainBoundary_single_succ]
          simp only [crossChain, map_sum, map_zsmul, Finsupp.linearCombination_single,
            Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_comm ((-1 : ℤ) ^ (i : ℕ)) b]
          rfl

/-! ### Values of cochains -/

/-- The value of a cochain on the simplex read from a list in a simplex. -/
def listValue {m : ℕ} (p : ℕ) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌)
    (φ : singularCochain X R p) (l : List (Fin (m + 1))) : R :=
  if h : l.length = p + 1 then φ (SingularSimplex.reindex (listVertices l h) σ) else 0

/-- The values of a cochain on the simplices of a chain, summed with their coefficients. -/
def listTotal {m : ℕ} (p : ℕ) (z : singularChain X m) (φ : singularCochain X R p)
    (l : List (Fin (m + 1))) : R :=
  Finsupp.linearCombination ℤ (fun σ => listValue p σ φ l) z

/-- The values of a cocycle on the simplices of a chain are killed by the coboundary. -/
theorem listCoboundary_listTotal {m p : ℕ} (z : singularChain X m) {φ : singularCochain X R p}
    (hφ : φ ∈ singularCocyclesB R X R p) (t : List (Fin (m + 1))) :
    listCoboundary R (listTotal p z φ) t = 0 := by
  classical
  have hsum : listCoboundary R (listTotal p z φ) t =
      ∑ i ∈ Finset.range t.length, (-1 : R) ^ i * listTotal p z φ (t.eraseIdx i) := by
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
    have e : ∀ i : Fin (p + 2), (-1 : R) ^ (i : ℕ) * (z σ • listValue p σ φ (t.eraseIdx i)) =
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

/-- The values of a cocycle on the simplices of a chain form a list cocycle if the values on the
boundary of the chain cancel. -/
theorem isListCocycle_listTotal_of_boundary {m p : ℕ} {z : singularChain X m}
    {φ : singularCochain X R p} (hφ : φ ∈ singularCocyclesB R X R p)
    (hz : ∀ t, listTotal p (singularChainBoundary X m z) φ t = 0) :
    IsListCocycle R p m (listTotal p z φ) where
  coboundary_eq_zero := listCoboundary_listTotal z hφ
  face_eq_zero t := by
    rcases m with _ | m
    · have : t = [] := by
        rcases t with _ | ⟨a, t⟩
        · rfl
        · exact a.elim0
      subst this
      simp [listTotal, listValue, Finsupp.linearCombination_apply]
    · have h := (linearCombination_faces z fun σ' => listValue p σ' φ t).trans (hz t)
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
theorem listTotal_finRange {m : ℕ} (z : singularChain X m) (φ : singularCochain X R m) :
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
theorem linearCombination_cochainCupAux_crossChain {r m n p q : ℕ} (hmn : m + n = r)
    (hpq : p + q = r) (z : singularChain X m) (w : singularChain Y n) (φ : singularCochain X R p)
    (ψ : singularCochain Y R q) :
    Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul R R) p q r
        (singularCochainMap R R p (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) φ)
        (singularCochainMap R R q (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y)) ψ))
      (crossChain r z w) =
    Finsupp.linearCombination R (listTotal q w ψ) (capChain R p (listTotal p z φ)
      (shuffle (List.finRange (m + 1)) (List.finRange (n + 1)))) := by
  classical
  set χ := cochainCupAux (LinearMap.mul R R) p q r
    (singularCochainMap R R p (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) φ)
    (singularCochainMap R R q (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y)) ψ)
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
  have hcap : Finsupp.linearCombination R (listTotal q w ψ) (capChain R p (listTotal p z φ) S) =
      ∑ l ∈ S.support, (S l : R) *
        (listTotal p z φ ((l.take (p + 1)).map Prod.fst) *
          listTotal q w ψ ((l.drop p).map Prod.snd)) := by
    rw [capChain, Finsupp.linearCombination_apply ℤ, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [map_zsmul, capList_of_lt (by rw [length_of_mem_support_shuffle_finRange hl]; omega),
      Finsupp.linearCombination_single, smul_eq_mul, zsmul_eq_mul]
  have hread : ∀ σ τ, Finsupp.linearCombination ℤ χ (readList r σ τ S) =
      ∑ l ∈ S.support, (S l : R) * (listValue p σ φ ((l.take (p + 1)).map Prod.fst) *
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

end AlgebraicTopology.CrossProduct
