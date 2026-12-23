/-
The complexes of monopole Floer homology modulo two, by the operators of their blocks.
-/
import Canon.MonopoleFloer.FloerComplex
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Finsupp.SumProd

/-!
# The operators of monopole Floer homology modulo two

The “to” and “from” differentials and the map `U` are defined by matrices with the signs of the
integral theory.  In characteristic two they are the operators of Kronheimer, Mrowka, Ozsváth and
Szabó, given by their four blocks, which are composites of the operators with the counts of
trajectories as coefficients.  There may be infinitely many classes of each kind.

## Main results

* `MonopoleFloer.conj_checkMatrix`: the “to” differential.
* `MonopoleFloer.conj_hatMatrix`: the “from” differential.
* `MonopoleFloer.conj_checkMapMatrix`: the map on the “to” complex.
-/

open Set

noncomputable section

namespace MonopoleFloer

variable {R : Type*} [CommRing R] {A : Type*} {O S U X Y Z : Set A}

/-- The operator from the free module on `X` to the free module on `Y` with the coefficients `k`. -/
def countMap (k : A → A → R) (X Y : Set A) : (X →₀ R) →ₗ[R] (Y →₀ R) :=
  Finsupp.linearCombination R fun x => ∑ᶠ y : Y, Finsupp.single y (k x y)

open Classical in
/-- The free module on a disjoint union is the product of the free modules on its parts. -/
def splitting (R : Type*) [CommRing R] (h : Disjoint X Y) :
    (↥(X ∪ Y) →₀ R) ≃ₗ[R] (X →₀ R) × (Y →₀ R) :=
  (Finsupp.domLCongr (Equiv.Set.union h)).trans (Finsupp.sumFinsuppLEquivProdFinsupp R)

private theorem finsum_single_apply {G : Type*} {f : G → R} (h : {y | f y ≠ 0}.Finite) (y : G) :
    (∑ᶠ y, Finsupp.single y (f y)) y = f y := by
  classical
  have hs : (Function.support fun y => Finsupp.single y (f y)) ⊆ h.toFinset := fun y hy => by
    rw [Finite.coe_toFinset]
    exact fun h0 => hy (by simp [h0])
  rw [finsum_eq_sum_of_support_subset _ hs, Finsupp.finsetSum_apply, Finset.sum_eq_single y
    (fun z _ hz => Finsupp.single_eq_of_ne hz.symm) fun hy => ?_, Finsupp.single_eq_same]
  rw [Finsupp.single_eq_same]
  simpa using hy

private theorem finite_coe {f : A → R} (h : {y ∈ Y | f y ≠ 0}.Finite) :
    {y : Y | f y ≠ 0}.Finite :=
  (h.preimage Subtype.val_injective.injOn).subset fun y hy => ⟨y.2, hy⟩

theorem countMap_single_apply {k : A → A → R} {x : X} (h : {y ∈ Y | k x y ≠ 0}.Finite) (y : Y) :
    countMap k X Y (Finsupp.single x 1) y = k x y := by
  rw [countMap, Finsupp.linearCombination_single, one_smul]
  exact finsum_single_apply (finite_coe h) y

theorem countMap_countMap_single_apply {k l : A → A → R} {x : X} (h : {c ∈ Z | k x c ≠ 0}.Finite)
    (h' : ∀ c ∈ Z, {y ∈ Y | l c y ≠ 0}.Finite) (y : Y) :
    countMap l Z Y (countMap k X Z (Finsupp.single x 1)) y = ∑ᶠ c ∈ Z, k x c * l c y := by
  set g := countMap k X Z (Finsupp.single x 1)
  have hg (c : Z) : g c = k x c := countMap_single_apply h c
  rw [countMap, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    ← finsum_set_coe_eq_finsum_mem (f := fun c => k x c * l c y), finsum_eq_sum_of_support_subset]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finsupp.smul_apply, hg, smul_eq_mul]
    exact congrArg _ (finsum_single_apply (finite_coe (h' c c.2)) y)
  · exact fun c hc => Finset.mem_coe.2 (Finsupp.mem_support_iff.2 (by
      rw [hg]
      exact left_ne_zero_of_mul hc))

/-- The endomorphism with a matrix, by the four blocks of the matrix. -/
theorem conj_matrixEndomorphism (h : Disjoint X Y) {k : ↥(X ∪ Y) → ↥(X ∪ Y) → R}
    {a : (X →₀ R) →ₗ[R] (X →₀ R)} {b : (Y →₀ R) →ₗ[R] (X →₀ R)} {c : (X →₀ R) →ₗ[R] (Y →₀ R)}
    {d : (Y →₀ R) →ₗ[R] (Y →₀ R)}
    (ha : ∀ x x' : X, k ⟨x, .inl x.2⟩ ⟨x', .inl x'.2⟩ = a (.single x 1) x')
    (hb : ∀ (y : Y) (x : X), k ⟨y, .inr y.2⟩ ⟨x, .inl x.2⟩ = b (.single y 1) x)
    (hc : ∀ (x : X) (y : Y), k ⟨x, .inl x.2⟩ ⟨y, .inr y.2⟩ = c (.single x 1) y)
    (hd : ∀ y y' : Y, k ⟨y, .inr y.2⟩ ⟨y', .inr y'.2⟩ = d (.single y 1) y') :
    (splitting R h).conj (matrixEndomorphism k) = (a.coprod b).prod (c.coprod d) := by
  classical
  have h1 (v : ↥(X ∪ Y) →₀ R) (x : X) : (splitting R h v).1 x = v ⟨x, .inl x.2⟩ := by
    simp [splitting]
  have h2 (v : ↥(X ∪ Y) →₀ R) (y : Y) : (splitting R h v).2 y = v ⟨y, .inr y.2⟩ := by
    simp [splitting]
  have h3 (x : X) : (splitting R h).symm (.single x 1, 0) = .single ⟨x, .inl x.2⟩ 1 := by
    rw [LinearEquiv.symm_apply_eq]
    refine Prod.ext (Finsupp.ext fun z => ?_) (Finsupp.ext fun z => ?_)
    · rw [h1, Finsupp.single_apply, Finsupp.single_apply]
      simp [Subtype.ext_iff]
    · rw [h2, Finsupp.single_apply, if_neg fun h' => disjoint_left.1 h x.2
        (by rw [Subtype.ext_iff.1 h']; exact z.2)]
      rfl
  have h4 (y : Y) : (splitting R h).symm (0, .single y 1) = .single ⟨y, .inr y.2⟩ 1 := by
    rw [LinearEquiv.symm_apply_eq]
    refine Prod.ext (Finsupp.ext fun z => ?_) (Finsupp.ext fun z => ?_)
    · rw [h1, Finsupp.single_apply, if_neg fun h' => disjoint_left.1 h z.2
        (by rw [← Subtype.ext_iff.1 h']; exact y.2)]
      rfl
    · rw [h2, Finsupp.single_apply, Finsupp.single_apply]
      simp [Subtype.ext_iff]
  have h5 (x y) (v : X →₀ R) (w : Y →₀ R) (hv : ∀ z : X, k x ⟨z, .inl z.2⟩ = v z)
      (hw : ∀ z : Y, k x ⟨z, .inr z.2⟩ = w z) : matrixEndomorphism k (.single x 1) y = k x y := by
    rw [matrixEndomorphism, Finsupp.linearCombination_single, one_smul, finsum_single_apply]
    refine ((v.support.finite_toSet.image fun z => ⟨z, .inl z.2⟩).union
      (w.support.finite_toSet.image fun z => ⟨z, .inr z.2⟩)).subset ?_
    rintro ⟨z, hz | hz⟩ h0
    exacts [.inl ⟨⟨z, hz⟩, Finsupp.mem_support_iff.2 ((hv ⟨z, hz⟩).symm.trans_ne h0), rfl⟩,
      .inr ⟨⟨z, hz⟩, Finsupp.mem_support_iff.2 ((hw ⟨z, hz⟩).symm.trans_ne h0), rfl⟩]
  refine LinearMap.prod_ext (Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_)
    (Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_)
  · refine Prod.ext (Finsupp.ext fun z => ?_) (Finsupp.ext fun z => ?_)
    · simp [LinearEquiv.conj_apply, h3, h1, h5 _ _ _ _ (ha x) (hc x), ha]
    · simp [LinearEquiv.conj_apply, h3, h2, h5 _ _ _ _ (ha x) (hc x), hc]
  · refine Prod.ext (Finsupp.ext fun z => ?_) (Finsupp.ext fun z => ?_)
    · simp [LinearEquiv.conj_apply, h4, h1, h5 _ _ _ _ (hb y) (hd y), hb]
    · simp [LinearEquiv.conj_apply, h4, h2, h5 _ _ _ _ (hb y) (hd y), hd]

private theorem finite_left {f : A → R} (h : {y ∈ X ∪ Y | f y ≠ 0}.Finite) :
    {y ∈ X | f y ≠ 0}.Finite :=
  h.subset fun _ hy => ⟨.inl hy.1, hy.2⟩

private theorem finite_right {f : A → R} (h : {y ∈ X ∪ Y | f y ≠ 0}.Finite) :
    {y ∈ Y | f y ≠ 0}.Finite :=
  h.subset fun _ hy => ⟨.inr hy.1, hy.2⟩

variable [CharP R 2] {n nb m mb : A → A → R}

/-- **The “to” differential** in characteristic two is `[∂oo, ∂uo ∂̄su; ∂os, ∂̄ss + ∂us ∂̄su]`. -/
theorem conj_checkMatrix (h : Disjoint O S) (hn : ∀ x ∈ O ∪ U, {y ∈ O ∪ S | n x y ≠ 0}.Finite)
    (hb : ∀ x ∈ S, {y ∈ S ∪ U | nb x y ≠ 0}.Finite) :
    (splitting R h).conj (matrixEndomorphism (checkMatrix O S U n nb)) =
      ((countMap n O O).coprod (countMap n U O ∘ₗ countMap nb S U)).prod
        ((countMap n O S).coprod (countMap nb S S + countMap n U S ∘ₗ countMap nb S U)) := by
  have hO (x : O) : (x : A) ∉ S := disjoint_left.1 h x.2
  have hS (x : S) : (x : A) ∉ O := disjoint_right.1 h x.2
  refine conj_matrixEndomorphism h (fun x y => ?_) (fun x y => ?_) (fun x y => ?_) fun x y => ?_
  · rw [countMap_single_apply (finite_left (hn x (.inl x.2))), checkMatrix, if_pos x.2]
  · rw [LinearMap.comp_apply, countMap_countMap_single_apply (finite_right (hb x x.2))
      fun c hc => finite_left (hn c (.inr hc)), checkMatrix, if_neg (hS x), if_neg (hO y),
      CharTwo.sub_eq_add, zero_add]
  · rw [countMap_single_apply (finite_right (hn x (.inl x.2))), checkMatrix, if_pos x.2]
  · rw [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.add_apply,
      countMap_single_apply (finite_left (hb x x.2)),
      countMap_countMap_single_apply (finite_right (hb x x.2))
        fun c hc => finite_right (hn c (.inr hc)),
      checkMatrix, if_neg (hS x), if_pos y.2, CharTwo.sub_eq_add]

/-- **The “from” differential** in characteristic two is `[∂oo, ∂uo; ∂̄su ∂os, ∂̄uu + ∂̄su ∂us]`. -/
theorem conj_hatMatrix (h : Disjoint O U) (hn : ∀ x ∈ O ∪ U, {y ∈ O ∪ S | n x y ≠ 0}.Finite)
    (hb : ∀ x ∈ S ∪ U, {y ∈ U | nb x y ≠ 0}.Finite) :
    (splitting R h).conj (matrixEndomorphism (hatMatrix O S U n nb)) =
      ((countMap n O O).coprod (countMap n U O)).prod
        ((countMap nb S U ∘ₗ countMap n O S).coprod
          (countMap nb U U + countMap nb S U ∘ₗ countMap n U S)) := by
  have hO (x : O) : (x : A) ∉ U := disjoint_left.1 h x.2
  have hU (x : U) : (x : A) ∉ O := disjoint_right.1 h x.2
  refine conj_matrixEndomorphism h (fun x y => ?_) (fun x y => ?_) (fun x y => ?_) fun x y => ?_
  · rw [countMap_single_apply (finite_left (hn x (.inl x.2))), hatMatrix, if_pos y.2]
  · rw [countMap_single_apply (finite_left (hn x (.inr x.2))), hatMatrix, if_pos y.2]
  · rw [LinearMap.comp_apply, countMap_countMap_single_apply (finite_right (hn x (.inl x.2)))
      fun c hc => hb c (.inl hc), hatMatrix, if_neg (hU y), if_neg (hO x), neg_zero,
      CharTwo.sub_eq_add, zero_add]
  · rw [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.add_apply,
      countMap_single_apply (hb x (.inr x.2)),
      countMap_countMap_single_apply (finite_right (hn x (.inr x.2))) fun c hc => hb c (.inl hc),
      hatMatrix, if_neg (hU y), if_pos x.2, CharTwo.sub_eq_add, CharTwo.neg_eq]

/-- **The map on the “to” complex** in characteristic two is
`[moo, muo ∂̄su + ∂uo m̄su; mos, m̄ss + mus ∂̄su + ∂us m̄su]`. -/
theorem conj_checkMapMatrix (h : Disjoint O S) (hn : ∀ x ∈ U, {y ∈ O ∪ S | n x y ≠ 0}.Finite)
    (hb : ∀ x ∈ S, {y ∈ U | nb x y ≠ 0}.Finite)
    (hm : ∀ x ∈ O ∪ U, {y ∈ O ∪ S | m x y ≠ 0}.Finite)
    (hmb : ∀ x ∈ S, {y ∈ S ∪ U | mb x y ≠ 0}.Finite) :
    (splitting R h).conj (matrixEndomorphism (checkMapMatrix O S U n nb m mb)) =
      ((countMap m O O).coprod
          (countMap m U O ∘ₗ countMap nb S U + countMap n U O ∘ₗ countMap mb S U)).prod
        ((countMap m O S).coprod
          (countMap mb S S + countMap m U S ∘ₗ countMap nb S U +
            countMap n U S ∘ₗ countMap mb S U)) := by
  have hO (x : O) : (x : A) ∉ S := disjoint_left.1 h x.2
  have hS (x : S) : (x : A) ∉ O := disjoint_right.1 h x.2
  have hadd (x : S) (y : A) : ∑ᶠ c ∈ U, (nb x c * m c y + mb x c * n c y) =
      ∑ᶠ c ∈ U, nb x c * m c y + ∑ᶠ c ∈ U, mb x c * n c y :=
    finsum_mem_add_distrib' ((hb x x.2).subset fun c hc => ⟨hc.1, left_ne_zero_of_mul hc.2⟩)
      ((finite_right (hmb x x.2)).subset fun c hc => ⟨hc.1, left_ne_zero_of_mul hc.2⟩)
  refine conj_matrixEndomorphism h (fun x y => ?_) (fun x y => ?_) (fun x y => ?_) fun x y => ?_
  · rw [countMap_single_apply (finite_left (hm x (.inl x.2))), checkMapMatrix, if_pos x.2]
  · rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.add_apply,
      countMap_countMap_single_apply (hb x x.2) fun c hc => finite_left (hm c (.inr hc)),
      countMap_countMap_single_apply (finite_right (hmb x x.2)) fun c hc => finite_left (hn c hc),
      checkMapMatrix, if_neg (hS x), if_neg (hO y), hadd, CharTwo.sub_eq_add, zero_add]
  · rw [countMap_single_apply (finite_right (hm x (.inl x.2))), checkMapMatrix, if_pos x.2]
  · rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      Finsupp.add_apply, Finsupp.add_apply, countMap_single_apply (finite_left (hmb x x.2)),
      countMap_countMap_single_apply (hb x x.2) fun c hc => finite_right (hm c (.inr hc)),
      countMap_countMap_single_apply (finite_right (hmb x x.2)) fun c hc => finite_right (hn c hc),
      checkMapMatrix, if_neg (hS x), if_pos y.2, hadd, CharTwo.sub_eq_add, add_assoc]

end MonopoleFloer
