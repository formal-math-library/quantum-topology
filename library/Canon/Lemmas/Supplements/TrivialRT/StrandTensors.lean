/-
Tensors of the dual graph of a triangulated surface.
-/
import Canon.DefectTQFT.TrivialRT.Ribbonisation
import Canon.Lemmas.DefectTQFT.TrivialRT.Coordinates
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Tensors on the strands of a ribbonisation

The tensors at the triangles and lines of a ribbonisation are multilinear in the vectors that its
strands bring, so their products expand in the basis vectors of all strands at once.

## Main definitions

* `Supplements.Ribbonisation.strandVec`: a basis vector, or one of the dual basis.
* `Supplements.Ribbonisation.triangleTensor`, `lineTensor`: the tensors.

## Main results

* `Supplements.Ribbonisation.prod_triangleTensor`, `prod_lineTensor`: the expansions.
-/

universe u

open Finset DefectTQFT DefectTQFT.Ribbonisation

noncomputable section

namespace Supplements.Ribbonisation

section Vectors

variable {k : Type u} [Field k] (A : SurfaceAlgebra k)

open Classical in
/-- A basis vector, or one of the dual basis if `p` holds. -/
def strandVec (p : Prop) (i : ℕ) : A.carrier :=
  if p then A.copairingVec i else A.vec i

theorem coord_vec {i j : ℕ} (hi : i < A.rank) (hj : j < A.rank) :
    A.coord i (A.vec j) = if i = j then 1 else 0 := by
  rw [A.vec_of_lt hj, A.coord_of_lt hi, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  simp [Fin.ext_iff, eq_comm]

theorem coord_copairingVec_comm (i j : ℕ) :
    A.coord j (A.copairingVec i) = A.coord i (A.copairingVec j) := by
  simpa using A.coord_mul_copairingVec_comm (c := 1) (by simp) i j

/-- The dual basis from a basis and its dual, in either order. -/
theorem copairingVec_eq_sum (p : Prop) {i : ℕ} (hi : i < A.rank) :
    ∑ j ∈ range A.rank, A.coord i (strandVec A p j) • strandVec A (¬ p) j = A.copairingVec i := by
  by_cases hp : p
  · simp only [strandVec, hp, not_true_eq_false, if_true, if_false]
    conv_rhs => rw [← A.sum_coord_smul_vec (A.copairingVec i)]
    exact sum_congr rfl fun j _ => by rw [coord_copairingVec_comm]
  · simp only [strandVec, hp, not_false_eq_true, if_true, if_false]
    rw [sum_eq_single_of_mem i (mem_range.2 hi) fun j hj hji => by
      rw [coord_vec A hi (mem_range.1 hj), if_neg hji.symm, zero_smul], coord_vec A hi hi,
      if_pos rfl, one_smul]

end Vectors

section Sums

variable {R : Type*} [CommSemiring R]

/-- Expansion of a product of multilinear maps. -/
theorem prod_multilinear {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] {V : ∀ i, β i → Type*}
    [∀ i j, AddCommMonoid (V i j)] [∀ i j, Module R (V i j)]
    (T : ∀ i, MultilinearMap R (V i) R) (r : (Σ i, β i) → ℕ) (c : (Σ i, β i) → ℕ → R)
    (b : ∀ i j, ℕ → V i j) :
    ∏ i, T i (fun j => ∑ n ∈ range (r ⟨i, j⟩), c ⟨i, j⟩ n • b i j n) =
      ∑ z ∈ Fintype.piFinset fun p => range (r p),
        (∏ p, c p (z p)) * ∏ i, T i fun j => b i j (z ⟨i, j⟩) := by
  have h := ((MultilinearMap.mkPiAlgebra R ι R).compMultilinearMap T).map_sum_finset
    (fun p n => c p n • b p.1 p.2 n) fun p => range (r p)
  simp only [MultilinearMap.map_smul_univ, MultilinearMap.compMultilinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, smul_eq_mul] at h
  exact h

end Sums

variable {k : Type u} [Field k] {P : Type (u + 1)} {K : StratifiedComplex (trivialRTLabels k P) 0}
  {M N : StratifiedComplex (trivialRTLabels k P) 1} {f g : ℕ → ℕ} {μ : EndFraming M}
  {ν : EndFraming N}

/-- The strand of a triangle across the side opposite to its vertex number `i`. -/
def side (t : SurfaceCell K) (i : Fin 3) : Strand K :=
  ⟨t, t.cell.erase (t.cell.orderEmbOfFin t.card_eq i), erase_subset _ _,
    (card_erase_of_mem (orderEmbOfFin_mem _ _ _)).trans (congrArg (· - 1) t.card_eq)⟩

/-- The tensor of a triangle: the counit of the insertion times the product of the vectors `u` on
its sides. -/
def triangleTensor (E : Set (Finset ℕ)) (t : SurfaceCell K) (u : Fin 3 → t.label.carrier) : k :=
  t.label.frobenius.counit (insertion E t *
    (if K.orient t.cell = 1 then (List.ofFn u).reverse else List.ofFn u).prod)

/-- The tensor of an edge of a line, on whose sheets the vectors `v` act. -/
def lineTensor (d : Framing K f g μ ν) (e : LineCell K)
    (v : ∀ i, (e.label.sheet i).surface.carrier) (i j : ℕ) : k :=
  e.label.coord j (e.label.rotation (d.1 e).2 (d.2.1 e)
    ((List.ofFn fun i => e.label.act i (v i)).prod (e.label.vec i)))

/-- The strand of the sheet number `i` at an edge of a line. -/
def sheetStrand (d : Framing K f g μ ν) (e : LineCell K) (i : Fin e.label.size) : Strand K :=
  ⟨((d.1 e).1.number.symm i).1, e.cell, ((d.1 e).1.number.symm i).2, e.card_eq⟩

theorem strand_ext {q q' : Strand K} (h : q.1 = q'.1) (h' : q.2.1 = q'.2.1) : q = q' := by
  obtain ⟨t, e⟩ := q
  obtain ⟨t', e'⟩ := q'
  obtain rfl : t = t' := h
  obtain rfl : e = e' := Subtype.ext h'
  rfl

theorem side_bijective :
    Function.Bijective fun p : Σ _ : SurfaceCell K, Fin 3 => side p.1 p.2 := by
  constructor
  · rintro ⟨t, i⟩ ⟨t', i'⟩ h
    obtain rfl : t = t' := congrArg Sigma.fst h
    have h' : t.cell.erase (t.cell.orderEmbOfFin t.card_eq i) =
        t.cell.erase (t.cell.orderEmbOfFin t.card_eq i') := congrArg (fun q : Strand K => q.2.1) h
    have := (t.cell.orderEmbOfFin t.card_eq).injective
      (erase_injOn t.cell (orderEmbOfFin_mem _ _ _) (orderEmbOfFin_mem _ _ _) h')
    rw [this]
  · rintro ⟨t, e, he, hc⟩
    have h3 : t.cell.card = 3 := t.card_eq
    obtain ⟨a, ha⟩ : ∃ a, t.cell \ e = {a} := card_eq_one.1 (by rw [card_sdiff_of_subset he]; omega)
    have hat : a ∈ t.cell ∧ a ∉ e := mem_sdiff.1 (ha ▸ mem_singleton_self a)
    obtain ⟨i, hi⟩ : a ∈ Set.range (t.cell.orderEmbOfFin t.card_eq) := by
      rw [range_orderEmbOfFin]; exact hat.1
    refine ⟨⟨t, i⟩, strand_ext rfl ?_⟩
    show t.cell.erase _ = e
    rw [hi]
    have hs : e ⊆ t.cell.erase a := fun x hx => mem_erase.2 ⟨fun h => hat.2 (h ▸ hx), he hx⟩
    exact (eq_of_subset_of_card_le hs (by rw [card_erase_of_mem hat.1]; omega)).symm

/-- The tensor of a triangle is multilinear. -/
theorem exists_triangleMap (E : Set (Finset ℕ)) (t : SurfaceCell K) :
    ∃ T : MultilinearMap k (fun _ : Fin 3 => t.label.carrier) k,
      ∀ u, T u = triangleTensor E t u := by
  let l : t.label.carrier →ₗ[k] k := t.label.frobenius.counit ∘ₗ
    LinearMap.mulLeft k (insertion E t : t.label.carrier)
  refine ⟨l.compMultilinearMap (if K.orient t.cell = 1 then
    (MultilinearMap.mkPiAlgebraFin k 3 t.label.carrier).domDomCongr Fin.revPerm else
      MultilinearMap.mkPiAlgebraFin k 3 t.label.carrier), fun u => ?_⟩
  unfold triangleTensor
  split_ifs <;> simp [l, List.ofFn_succ]

/-- The tensor of an edge of a line is multilinear. -/
theorem exists_lineMap (d : Framing K f g μ ν) (e : LineCell K) (i j : ℕ) :
    ∃ T : MultilinearMap k (fun i => (e.label.sheet i).surface.carrier) k,
      ∀ v, T v = lineTensor d e v i j := by
  let l : Module.End k e.label.carrier →ₗ[k] k := e.label.coord j ∘ₗ
    (e.label.rotation (d.1 e).2 (d.2.1 e)).toLinearMap ∘ₗ LinearMap.applyₗ (e.label.vec i)
  exact ⟨l.compMultilinearMap ((MultilinearMap.mkPiAlgebraFin k e.label.size _).compLinearMap
    e.label.act), fun v => rfl⟩

/-- Expansion of the tensors of the triangles in the basis vectors on their sides. -/
theorem prod_triangleTensor [Fintype (SurfaceCell K)] [Fintype (Strand K)]
    [DecidableEq (Strand K)] (E : Set (Finset ℕ)) (w : ∀ q : Strand K, q.1.label.carrier) :
    ∏ t : SurfaceCell K, triangleTensor E t (fun i => w (side t i)) =
      ∑ x ∈ Fintype.piFinset fun q : Strand K => range q.1.label.rank,
        (∏ q : Strand K, q.1.label.coord (x q) (w q)) *
          ∏ t : SurfaceCell K, triangleTensor E t fun i => t.label.vec (x (side t i)) := by
  classical
  choose T hT using exists_triangleMap (K := K) E
  have h := prod_multilinear T (fun p => p.1.label.rank)
    (fun p n => p.1.label.coord n (w (side p.1 p.2))) fun t _ n => t.label.vec n
  simp only [hT] at h
  let e : (Σ _ : SurfaceCell K, Fin 3) ≃ Strand K := Equiv.ofBijective _ side_bijective
  refine (prod_congr rfl fun t _ => congrArg _ (funext fun i =>
    (t.label.sum_coord_smul_vec (w (side t i))).symm)).trans (h.trans ?_)
  refine sum_nbij' (fun z => z ∘ e.symm) (fun x => x ∘ e) (fun z hz => ?_) (fun x hx => ?_)
    (fun z _ => funext fun p => by simp) (fun x _ => funext fun q => by simp) fun z _ => ?_
  · refine Fintype.mem_piFinset.2 fun q => ?_
    have h : (e.symm q).1 = q.1 := congrArg Sigma.fst (e.apply_symm_apply q)
    exact h ▸ Fintype.mem_piFinset.1 hz (e.symm q)
  · exact Fintype.mem_piFinset.2 fun p => Fintype.mem_piFinset.1 hx (e p)
  · congr 1
    · rw [← Equiv.prod_comp e]
      exact prod_congr rfl fun p _ => by rw [Function.comp_apply, e.symm_apply_apply]; rfl
    · refine prod_congr rfl fun t _ => congrArg _ (funext fun i => congrArg _ ?_)
      exact congrArg z (e.symm_apply_apply ⟨t, i⟩).symm

section Lines

variable (d : Framing K f g μ ν)

theorem surface_sheet (e : LineCell K) (i : Fin e.label.size) :
    (e.label.sheet i).surface = (sheetStrand d e i).1.label := by
  have h := (d.1 e).1.sheet_eq ((d.1 e).1.number.symm i)
  rw [Equiv.apply_symm_apply] at h
  exact congrArg Sheet.surface h

theorem sheetStrand_injective :
    Function.Injective fun p : Σ e : LineCell K, Fin e.label.size => sheetStrand d p.1 p.2 := by
  rintro ⟨e, i⟩ ⟨e', i'⟩ h
  obtain rfl : e = e' := LineCell.ext_cell (congrArg (fun q : Strand K => q.2.1) h)
  have h' : ((d.1 e).1.number.symm i).1 = ((d.1 e).1.number.symm i').1 := congrArg Sigma.fst h
  rw [(d.1 e).1.number.symm.injective (Subtype.ext h')]

theorem exists_sheetStrand {q : Strand K} {e : LineCell K} (h : e.cell = q.2.1) :
    ∃ i, sheetStrand d e i = q :=
  ⟨(d.1 e).1.number ⟨q.1, h ▸ q.2.2.1⟩, strand_ext (by simp [sheetStrand]) h⟩

theorem label_sheetStrand (e : LineCell K) (i : Fin e.label.size) (σ : SurfaceLabel k) :
    K.label (sheetStrand d e i).2.1 ≠ some ⟨2, σ⟩ := fun h =>
  absurd (congrArg Sigma.fst (Option.some_injective _ (e.label_eq.symm.trans h)))
    (show (1 : Fin 4) ≠ 2 by decide)

/-- Expansion of the tensors of the lines, whose sheets act by vectors of the dual bases. -/
theorem prod_lineTensor [Fintype (LineCell K)] [DecidableEq (LineCell K)] (δ : Strand K → Prop)
    {x : Strand K → ℕ} (hx : ∀ q, x q < q.1.label.rank) (i j : LineCell K → ℕ) :
    ∏ e : LineCell K, lineTensor d e (fun n => (e.label.sheet n).surface.copairingVec
      (x (sheetStrand d e n))) (i e) (j e) =
    ∑ z ∈ Fintype.piFinset fun p : Σ e : LineCell K, Fin e.label.size =>
        range (p.1.label.sheet p.2).surface.rank,
      (∏ p : Σ e : LineCell K, Fin e.label.size, (sheetStrand d p.1 p.2).1.label.coord
        (x (sheetStrand d p.1 p.2)) (strandVec (sheetStrand d p.1 p.2).1.label.toSurfaceAlgebra
          (δ (sheetStrand d p.1 p.2)) (z p))) *
      ∏ e : LineCell K, lineTensor d e (fun n =>
        strandVec (e.label.sheet n).surface.toSurfaceAlgebra (¬ δ (sheetStrand d e n))
          (z ⟨e, n⟩)) (i e) (j e) := by
  choose T hT using fun e => exists_lineMap d e (i e) (j e)
  have h := prod_multilinear T (fun p => (p.1.label.sheet p.2).surface.rank)
    (fun p n => (p.1.label.sheet p.2).surface.coord (x (sheetStrand d p.1 p.2))
      (strandVec (p.1.label.sheet p.2).surface.toSurfaceAlgebra (δ (sheetStrand d p.1 p.2)) n))
    fun e n l => strandVec (e.label.sheet n).surface.toSurfaceAlgebra (¬ δ (sheetStrand d e n)) l
  simp only [hT] at h
  refine (prod_congr rfl fun e _ => ?_).trans (h.trans (sum_congr rfl fun z _ => ?_))
  · congr 1
    exact funext fun n => (copairingVec_eq_sum _ _ (surface_sheet d e n ▸ hx _)).symm
  · congr 1
    exact prod_congr rfl fun p _ => by rw [surface_sheet d p.1 p.2]

end Lines

end Supplements.Ribbonisation
