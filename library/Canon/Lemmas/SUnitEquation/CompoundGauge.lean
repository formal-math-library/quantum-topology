import Canon.Lemmas.SUnitEquation.CompoundAlgebra
import Canon.Lemmas.SUnitEquation.Determinant
import Canon.Lemmas.SUnitEquation.Abv

/-!
# Wedges of points of a box

The wedge of `q` points of boxes of a system of forms lies in the compound box of the compound
system, enlarged by the product of the factors and a constant; the volume of the compound box is
a power of the volume of the box.

* `SUnitEquation.InBox.wedge`: the wedge of points in the boxes enlarged by `t a` lies in the
  compound box enlarged by `q! ^ 2 * ∏ a, t a`.
* `SUnitEquation.prod_sub_prod`: a product over the `q`-element subsets of the products over
  their elements is a power of the product over all indices.
* `SUnitEquation.prod_compoundBox`: the volume of the compound box.
* `SUnitEquation.MinimalChain.inBox_wedge`: the wedges of the points of a minimal chain.
-/

open NumberField Finset

namespace SUnitEquation

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {q : ℕ}

omit [Fintype ι] in
/-- A product over a finite set of a linear order is the product over its increasing
enumeration. -/
theorem prod_orderEmbOfFin {M : Type*} [CommMonoid M] (s : Sub ι q) (f : ι → M) :
    ∏ b : Fin q, f (s.1.orderEmbOfFin s.2 b) = ∏ i ∈ s.1, f i := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s.1 s.2]
  rw [Finset.prod_map]
  rfl

/-- The number of the `q + 1`-element subsets that contain a given index. -/
theorem card_filter_mem_powersetCard (i : ι) (n : ℕ) :
    ((Finset.powersetCard (n + 1) (Finset.univ : Finset ι)).filter fun s => i ∈ s).card =
      (Fintype.card ι - 1).choose n := by
  have huniv : (Finset.univ : Finset ι) = insert i (Finset.univ.erase i) :=
    (Finset.insert_erase (Finset.mem_univ i)).symm
  have hni : i ∉ Finset.univ.erase i := Finset.notMem_erase i _
  have hfilter : (Finset.powersetCard (n + 1) (Finset.univ : Finset ι)).filter (fun s => i ∈ s) =
      (Finset.powersetCard n (Finset.univ.erase i)).image (insert i) := by
    conv_lhs => rw [huniv, Finset.powersetCard_succ_insert hni]
    rw [Finset.filter_union]
    have h1 : (Finset.powersetCard (n + 1) (Finset.univ.erase i)).filter (fun s => i ∈ s) =
        ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun s hs his => ?_
      exact hni ((Finset.mem_powersetCard.1 hs).1 his)
    have h2 : ((Finset.powersetCard n (Finset.univ.erase i)).image (insert i)).filter
        (fun s => i ∈ s) = (Finset.powersetCard n (Finset.univ.erase i)).image (insert i) := by
      refine Finset.filter_eq_self.2 fun s hs => ?_
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hs
      exact Finset.mem_insert_self i u
    rw [h1, h2, Finset.empty_union]
  rw [hfilter, Finset.card_image_of_injOn, Finset.card_powersetCard, Finset.card_erase_of_mem
    (Finset.mem_univ i), Finset.card_univ]
  intro u hu u' hu' h
  have hu1 : i ∉ u := fun h => hni ((Finset.mem_powersetCard.1 hu).1 h)
  have hu2 : i ∉ u' := fun h => hni ((Finset.mem_powersetCard.1 hu').1 h)
  have := congrArg (fun s => s.erase i) h
  simpa [Finset.erase_insert hu1, Finset.erase_insert hu2] using this

/-- A product over the `q`-element subsets of the products over their elements is a power of
the product over all indices: each index lies in `(M - 1).choose (q - 1)` of the subsets, where
`M` is the number of indices. -/
theorem prod_sub_prod {M : Type*} [CommMonoid M] (f : ι → M) (hq : 0 < q) :
    ∏ s : Sub ι q, ∏ i ∈ s.1, f i = (∏ i, f i) ^ (Fintype.card ι - 1).choose (q - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  have h1 : ∏ s : Sub ι (n + 1), ∏ i ∈ s.1, f i =
      ∏ s ∈ Finset.powersetCard (n + 1) (Finset.univ : Finset ι), ∏ i ∈ s, f i :=
    (Finset.prod_subtype (Finset.powersetCard (n + 1) (Finset.univ : Finset ι))
      (fun s => by simp [Finset.mem_powersetCard]) fun s => ∏ i ∈ s, f i).symm
  have h2 : ∀ s : Finset ι, ∏ i ∈ s, f i = ∏ i, if i ∈ s then f i else 1 := fun s => by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [h1, Finset.prod_congr rfl fun s _ => h2 s, Finset.prod_comm, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    card_filter_mem_powersetCard, Nat.add_sub_cancel]

variable {K : Type*} [Field K] [NumberField K] {S : Finset (FinitePlace K)}

/-- The volume of the compound box is a power of the volume of the box. -/
theorem prod_compoundBox (A : Place K S → ι → ℝ) (hq : 0 < q) :
    ∏ v, ∏ s : Sub ι q, compoundBox q A v s =
      (∏ v, ∏ i, A v i) ^ (Fintype.card ι - 1).choose (q - 1) := by
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun v _ => prod_sub_prod (A v) hq

/-- **The wedge of points of a box lies in the compound box**: if the points `y a` lie in the
boxes enlarged by `t a`, their wedge lies in the compound box of the compound system enlarged by
`q! ^ 2 * ∏ a, t a`. -/
theorem InBox.wedge {L : Place K S → Matrix ι ι ℤ} {A : Place K S → ι → ℝ}
    (hA : ∀ v i, 0 < A v i) {y : Fin q → ι → K} {t : Fin q → ℝ}
    (h : ∀ a, InBox L A (t a) (y a)) :
    InBox (fun v => compound q (L v)) (compoundBox q A) ((q.factorial : ℝ) ^ 2 * ∏ a, t a)
      (SUnitEquation.wedge q y) := by
  refine ⟨fun s => IsSInteger.det fun a b => (h a).1 _, fun v s => ?_⟩
  have ht : ∀ a, 0 ≤ t a := fun a => (h a).nonneg v (hA v (s.1.orderEmbOfFin s.2 a))
  have hform : formAbv (fun v => compound q (L v)) v s (SUnitEquation.wedge q y) =
      abv v (Matrix.of fun a b =>
        ∑ j, ((L v (s.1.orderEmbOfFin s.2 b) j : ℤ) : K) * y a j).det := by
    have h1 := congrFun (compound_mulVec_wedge ((L v).map (Int.castRingHom K)) y) s
    rw [compound_map] at h1
    rw [formAbv]
    congr 1
  rw [hform]
  have hdet := abv_det_le v (Matrix.of fun a b =>
      ∑ j, ((L v (s.1.orderEmbOfFin s.2 b) j : ℤ) : K) * y a j)
    (a := t) (b := fun b => A v (s.1.orderEmbOfFin s.2 b)) ht (fun b => (hA v _).le)
    fun a b => (h a).2 v (s.1.orderEmbOfFin s.2 b)
  rw [Fintype.card_fin, prod_orderEmbOfFin s (A v)] at hdet
  have hfac : ((q.factorial : ℝ)) ^ v.mult ≤ (q.factorial : ℝ) ^ 2 :=
    pow_le_pow_right₀ (by exact_mod_cast Nat.succ_le_of_lt q.factorial_pos) v.mult_le_two
  have hnn : 0 ≤ (∏ a, t a) * ∏ i ∈ s.1, A v i :=
    mul_nonneg (Finset.prod_nonneg fun a _ => ht a) (Finset.prod_nonneg fun i _ => (hA v i).le)
  calc abv v (Matrix.of fun a b =>
          ∑ j, ((L v (s.1.orderEmbOfFin s.2 b) j : ℤ) : K) * y a j).det
      ≤ (q.factorial : ℝ) ^ v.mult * ((∏ a, t a) * ∏ i ∈ s.1, A v i) := hdet
    _ ≤ (q.factorial : ℝ) ^ 2 * ((∏ a, t a) * ∏ i ∈ s.1, A v i) :=
        mul_le_mul_of_nonneg_right hfac hnn
    _ = ((q.factorial : ℝ) ^ 2 * ∏ a, t a) * compoundBox q A v s := by
        rw [compoundBox, mul_assoc]

/-- The wedge of the points of a minimal chain with indices in a `q`-element set `σ` lies in the
compound box enlarged by `q! ^ 2` times the product of the minima with indices in `σ`. -/
theorem MinimalChain.inBox_wedge {L : Place K S → Matrix ι ι ℤ} {A : Place K S → ι → ℝ}
    (c : MinimalChain L A) (hA : ∀ v i, 0 < A v i) (σ : Sub (Fin (Fintype.card ι)) q) :
    InBox (fun v => compound q (L v)) (compoundBox q A)
      ((q.factorial : ℝ) ^ 2 * ∏ k ∈ σ.1, c.mu k)
      (SUnitEquation.wedge q fun a => c.pt (σ.1.orderEmbOfFin σ.2 a)) := by
  rw [← prod_orderEmbOfFin σ c.mu]
  exact InBox.wedge hA fun a => c.inBox _

end SUnitEquation
