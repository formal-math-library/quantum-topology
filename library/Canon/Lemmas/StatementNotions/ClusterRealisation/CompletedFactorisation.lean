import Canon.Lemmas.FurtherTheory.ClusterRealisation.LogarithmFunction
import Canon.Lemmas.QuantumGroup.ClusterRealisation.CoproductImage
import Canon.Lemmas.QuantumGroup.ClusterRealisation.WeightHeight
import Canon.Lemmas.StatementNotions.ClusterRealisation.GradedDisplay
import Canon.Lemmas.StatementNotions.ClusterRealisation.QuantumDilog
import Canon.StatementNotions.ClusterRealisation.UniversalRMatrix

/-!
# The image of the quasi R-matrix in the completion of `D_n ⊗ D_n`

The map of series of the embedding of the tensor square sends an element in the degree of its weight
to its image in `D_n ⊗ D_n` in the degree of its weight.  So the image of the quasi R-matrix is the
product of the quantum dilogarithms of the images of the `-E_α ⊗ F_α` in the completion along the
heights of weights, in which the terms of the images of the `E i` and `F i` have degree one.  The
dilogarithms of its factorisations are those of elements of `D_n ⊗ D_n` in the degree two.

## Main definitions

* `StatementNotions.ClusterRealisation.weightHeight`: the height of weights.

## Main results

* `StatementNotions.ClusterRealisation.isPositiveGrading_weightHeight`: the grading by heights.
* `StatementNotions.ClusterRealisation.of_tensorEmbedding_injective`: `D_n ⊗ D_n` embeds in its
  extensions by logarithms.
* `StatementNotions.ClusterRealisation.seriesMap_ofTensorSquare`: the embedding keeps the degree.
* `StatementNotions.ClusterRealisation.seriesMap_quasiR_eq_rows_sum`, `seriesMap_quasiR_eq_rows`: the
  image of the quasi R-matrix in the order of the rows.
* `StatementNotions.ClusterRealisation.seriesMap_flip_quasiR`: the flip of this image along the half
  twist.
-/

namespace StatementNotions.ClusterRealisation

open QuantumGroup QuantumGroup.ClusterRealisation Cluster Skein QuasiRFactorisation TensorProduct
  FurtherTheory.ClusterRealisation

section Series

variable {k : Type*} [Field k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- The map of series on single terms. -/
theorem hahnSeriesMap_single (f : A →ₐ[k] B) (d : ℤ) (x : A) :
    hahnSeriesMap f (HahnSeries.single d x) = HahnSeries.single d (f x) :=
  HahnSeries.map_single (f : A →+ B).toZeroHom

namespace LogExtension

variable {n : ℕ} {q : kˣ} {K K' : Fin n → A}

/-- The map of the extensions on elements of the algebra. -/
theorem map_of (φ : A →ₐ[k] B) (x : A) :
    map φ (of q K K' x) = of q (φ ∘ K) (φ ∘ K') (φ x) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

end LogExtension

end Series

section Heights

/-- The degree of a monomial of `D_n ⊗ D_n`: in the first factor the variable at the first vertex of
each `V`-path counts `1` and that at the last vertex `-1`, in the second factor `-1` and `1`, and
the others count `0`. This is the height of the weight of the first factor minus that of the second
one: a monomial `X` of `D_n` has the weight `w` if `K i X = q ^ (∑ j, a i j w j) X K i` for the
images of the `K i`, where `(a i j)` is the Cartan matrix. -/
def weightHeight (n : ℕ) : (DiscVertex n ⊕ DiscVertex n → ℤ) →+ ℤ where
  toFun a := ∑ i : Fin n,
    (a (.inl (pathVertex false i 0)) - a (.inl (pathVertex false i (Fin.last _))) -
      (a (.inr (pathVertex false i 0)) - a (.inr (pathVertex false i (Fin.last _)))))
  map_zero' := by simp
  map_add' a b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]
    ring

variable {n : ℕ}

/-- The height is that of the weight of the first factor minus that of the weight of the second. -/
theorem weightHeight_eq (a : DiscVertex n ⊕ DiscVertex n → ℤ) :
    weightHeight n a =
      ∑ i, pathWeight n (a ∘ Sum.inl) i - ∑ i, pathWeight n (a ∘ Sum.inr) i := by
  rw [sum_pathWeight, sum_pathWeight, ← Finset.sum_sub_distrib]
  rfl

/-- The exchange of the tensor factors changes the sign of the height. -/
theorem weightHeight_swapExponent (a : DiscVertex n ⊕ DiscVertex n → ℤ) :
    weightHeight n (swapExponent n a) = -weightHeight n a := by
  rw [weightHeight_eq, weightHeight_eq, neg_sub]
  rfl

/-- The height of the weight of a piece of a path. -/
theorem sum_pathWeight_pathExponent (s : Bool) (i : Fin n) {j : ℕ} (hj : 1 ≤ j)
    (hj' : j ≤ 2 * (i : ℕ) + 3) :
    ∑ l, pathWeight n (pathExponent s i j) l =
      if j = 2 * (i : ℕ) + 3 then 0 else if s then -1 else 1 := by
  rw [pathWeight_pathExponent s i hj', pieceWeight]
  by_cases h : j = 2 * (i : ℕ) + 3
  · simp [h]
  · rw [if_pos (by omega), if_neg h]
    cases s <;> simp

/-- The height of a piece of a path in the first factor. -/
theorem weightHeight_pathExponent (s : Bool) (i : Fin n) {j : ℕ} (hj : 1 ≤ j)
    (hj' : j ≤ 2 * (i : ℕ) + 3) :
    weightHeight n (Sum.elim (pathExponent s i j) 0) =
      if j = 2 * (i : ℕ) + 3 then 0 else if s then -1 else 1 := by
  simp [weightHeight_eq, sum_pathWeight_pathExponent s i hj hj']

/-- The height of a pair of terms of an `E i` and of an `F j`. -/
theorem weightHeight_pair (i i' : Fin n) {j j' : ℕ} (hj : 1 ≤ j ∧ j ≤ 2 * (i : ℕ) + 2)
    (hj' : 1 ≤ j' ∧ j' ≤ 2 * (i' : ℕ) + 2) :
    weightHeight n (Sum.elim (pathExponent false i j) (pathExponent true i' j')) = 2 := by
  rw [weightHeight_eq, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sum_pathWeight_pathExponent false i hj.1 (by omega), if_neg (show ¬ j = 2 * ↑i + 3 by omega),
    sum_pathWeight_pathExponent true i' hj'.1 (by omega), if_neg (show ¬ j' = 2 * ↑i' + 3 by omega)]
  rfl

/-- The heights of the exchanged pairs along the half twist. -/
theorem weightHeight_of_mem_halfTwistPairs {c : DiscVertex n ⊕ DiscVertex n → ℤ}
    (hc : c ∈ halfTwistPairs n) : (-weightHeight n) c = 2 := by
  rw [halfTwistPairs_eq_map] at hc
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
  have h := mem_wordPairs.1 (perm_wordPairs_twistPairs.mem_iff.2 ht)
  rw [AddMonoidHom.neg_apply, ← weightHeight_swapExponent, ← weightHeight_pair _ _ h.2 h.1]
  congr 1
  ext (x | x) <;> rfl

/-- The heights of weights are a positive grading. -/
theorem isPositiveGrading_weightHeight : IsPositiveGrading (weightHeight n) where
  left_pos i j hj hj' := by
    rw [weightHeight_pathExponent false i hj (by omega), if_neg (by omega)]
    simp
  right_pos i j hj hj' := by
    rw [weightHeight_eq, Sum.elim_comp_inr, sum_pathWeight_pathExponent true i hj (by omega),
      if_neg (by omega)]
    simp

end Heights

section Torus

variable {k : Type*} [Field k] {v : kˣ} {n : ℕ}

/-- The flip is an involution. -/
theorem flip_involutive :
    Function.Involutive (flip v : DoubleTorus k v n → DoubleTorus k v n) :=
  DFunLike.congr_fun (f := (flip v).comp (flip v)) (g := AlgHom.id k _)
    (QuantumTorus.algHom_ext fun a =>
      ((congrArg (flip v) (QuantumTorus.map_e _ _ a)).trans (QuantumTorus.map_e _ _ _)).trans
        (congrArg _ (by ext (u | u) <;> rfl)))

/-- The map of series of the flip at the flip of an element of `D_n ⊗ D_n`. -/
theorem seriesMap_flip_single {K K' : Fin n → DoubleTorus k v n} (d : ℤ) (x : DoubleTorus k v n) :
    LogExtension.seriesMap (flip v)
        (HahnSeries.single d (LogExtension.of (v ^ 2) K K' (flip v x))) =
      HahnSeries.single d (LogExtension.of (v ^ 2) (flip v ∘ K) (flip v ∘ K') x) := by
  rw [LogExtension.seriesMap, hahnSeriesMap_single, LogExtension.map_of, flip_involutive]

/-- The map of series of the flip applies the flip to the coefficients. -/
theorem seriesMap_flip_hahnSeriesMap {K K' : Fin n → DoubleTorus k v n}
    (y : HahnSeries ℤ (DoubleTorus k v n)) :
    LogExtension.seriesMap (flip v) (hahnSeriesMap (LogExtension.of (v ^ 2) K K') y) =
      hahnSeriesMap (LogExtension.of (v ^ 2) _ _) (hahnMapRingHom (flip v).toRingHom y) :=
  HahnSeries.ext (funext fun i => LogExtension.map_of _ (y.coeff i))

/-- A product of quantum dilogarithms in the degree `2` through the series over `D_n ⊗ D_n`. -/
theorem hahnSeriesMap_prod_dilogSeries {K K' : Fin n → DoubleTorus k v n}
    {φ : (DiscVertex n ⊕ DiscVertex n → ℤ) →+ ℤ} {α : Type*} {l : List α}
    {f : α → DoubleTorus k v n} (hf : ∀ a ∈ l,
      torusToHahn v (quiverForm (doubleMatrix n)) φ (f a) = HahnSeries.single 2 (f a)) :
    hahnSeriesMap (LogExtension.of (v ^ 2) K K') (l.map fun a =>
        dilogSeries v (v ^ 2) (torusToHahn v (quiverForm (doubleMatrix n)) φ (f a))).prod =
      (l.map fun a =>
        quantumDilog (v ^ 2) (HahnSeries.single 2 (LogExtension.of (v ^ 2) K K' (f a)))).prod := by
  rw [map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun a ha => (hahnSeriesMap_quantumDilog _ _).trans
    (congrArg _ ((congrArg _ (hf a ha)).trans (hahnSeriesMap_single _ _ _))))

end Torus

section Embedding

variable {k : Type*} [Field k] {v : kˣ} {n : ℕ}

/-- The map of series on the value at a generator in its degree. -/
theorem seriesMap_gradedMap {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B] {q : kˣ}
    {K K' : Fin n → A} (φ : A →ₐ[k] B) (g : BorelDouble k q n →ₐ[k] A) (d : ℤ)
    (a : BorelDouble.Gen n) :
    LogExtension.seriesMap φ (gradedMap d ((LogExtension.of q K K').comp g)
        (BorelDouble.mk k q n (FreeAlgebra.ι k a))) =
      HahnSeries.single (d * genHeight a) (LogExtension.of q (φ ∘ K) (φ ∘ K')
        (φ (g (BorelDouble.mk k q n (FreeAlgebra.ι k a))))) := by
  rw [gradedMap_gen, AlgHom.comp_apply, ← LogExtension.map_of]
  exact hahnSeriesMap_single _ _ _

variable {c d : k} {ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n}

/-- The tensor square on the first factor. -/
theorem tensorEmbedding_tmul_one (x : BorelDouble k (v ^ 2) n) :
    tensorEmbedding v ι (x ⊗ₜ[k] 1) = firstFactor v (ι x) :=
  (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by rw [map_one, mul_one]; rfl)

/-- The tensor square on the second factor. -/
theorem tensorEmbedding_one_tmul (x : BorelDouble k (v ^ 2) n) :
    tensorEmbedding v ι (1 ⊗ₜ[k] x) = secondFactor v (ι x) :=
  (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by rw [map_one, one_mul]; rfl)

/-- The image of a generator in one of the two factors is homogeneous for the heights. -/
theorem torusToHahn_gen {f : DiscTorus k v n →ₐ[k] DoubleTorus k v n} {δ : ℤ}
    {M : (DiscVertex n → ℤ) → (DiscVertex n ⊕ DiscVertex n → ℤ)}
    (hf : ∀ a, f (QuantumTorus.e v _ a) = QuantumTorus.e v _ (M a))
    (hM : ∀ a, weightHeight n (M a) = δ * weightHeight n (Sum.elim a 0))
    (hι : ∀ i, ι (BorelDouble.E k _ n i) = c • pathImage v false i ∧
      ι (BorelDouble.F k _ n i) = d • pathImage v true i.rev ∧
      ι (BorelDouble.K k _ n i) = imageK v i ∧ ι (BorelDouble.K' k _ n i) = imageK' v i)
    (a : BorelDouble.Gen n) :
    torusToHahn v (quiverForm (doubleMatrix n)) (weightHeight n)
        (f (ι (BorelDouble.mk k (v ^ 2) n (FreeAlgebra.ι k a)))) =
      HahnSeries.single (δ * genHeight a)
        (f (ι (BorelDouble.mk k (v ^ 2) n (FreeAlgebra.ι k a)))) := by
  let T := torusToHahn v (quiverForm (doubleMatrix n)) (weightHeight n)
  have he a : T (f (QuantumTorus.e v _ a)) =
      HahnSeries.single (δ * weightHeight n (Sum.elim a 0)) (f (QuantumTorus.e v _ a)) := by
    rw [hf, torusToHahn_e, hahnMono, hM]
  have hpath : ∀ (s : Bool) (i : Fin n) (c : k) (x : BorelDouble k (v ^ 2) n),
      ι x = c • pathImage v s i →
        T (f (ι x)) = HahnSeries.single (δ * if s then -1 else 1) (f (ι x)) := fun s i c x hx => by
    simp only [hx, pathImage, map_smul, map_sum]
    show _ = HahnSeries.single.linearMap (R := k) _ _
    rw [map_smul, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
    rw [Finset.mem_Icc] at hj
    rw [he, weightHeight_pathExponent s i hj.1 (by omega), if_neg (by omega)]
    rfl
  have hwhole : ∀ (s : Bool) (i : Fin n) (x : BorelDouble k (v ^ 2) n),
      ι x = QuantumTorus.e v _ (pathExponent s i (2 * (i : ℕ) + 3)) →
        T (f (ι x)) = HahnSeries.single (δ * 0) (f (ι x)) := fun s i x hx => by
    rw [hx, he, weightHeight_pathExponent s i (by omega) le_rfl, if_pos rfl]
  have hinv : ∀ {x y : BorelDouble k (v ^ 2) n}, x * y = 1 → y * x = 1 →
      T (f (ι x)) = HahnSeries.single (δ * 0) (f (ι x)) →
      T (f (ι y)) = HahnSeries.single (δ * 0) (f (ι y)) := fun {x y} hxy hyx h => by
    refine left_inv_eq_right_inv (a := T (f (ι x))) ?_ ?_
    · rw [← map_mul, ← map_mul, ← map_mul, hyx, map_one, map_one, map_one]
    · rw [h, HahnSeries.single_mul_single, ← map_mul, ← map_mul, hxy, map_one, map_one, mul_zero,
        add_zero]
      rfl
  have hrel : ∀ {x y : BorelDouble.Gen n}, BorelDouble.Rel k (v ^ 2) n
      (FreeAlgebra.ι k x * FreeAlgebra.ι k y) 1 →
      BorelDouble.mk k (v ^ 2) n (FreeAlgebra.ι k x) *
        BorelDouble.mk k (v ^ 2) n (FreeAlgebra.ι k y) = 1 := fun h =>
    (map_mul _ _ _).symm.trans ((BorelDouble.mk_rel k _ n h).trans (map_one _))
  cases a with
  | E i => exact hpath false i c _ (hι i).1
  | F i => exact hpath true i.rev d _ (hι i).2.1
  | K i => exact hwhole false i _ (hι i).2.2.1
  | Kinv i => exact hinv (hrel (.K_Kinv i)) (hrel (.Kinv_K i)) (hwhole false i _ (hι i).2.2.1)
  | K' i => exact hwhole true i.rev _ (hι i).2.2.2
  | K'inv i =>
    exact hinv (hrel (.K'_K'inv i)) (hrel (.K'inv_K' i)) (hwhole true i.rev _ (hι i).2.2.2)

/-- **The embedding of the tensor square keeps the degrees of its elements.** -/
theorem seriesMap_ofTensorSquare
    (hι : ∀ i, ι (BorelDouble.E k _ n i) = c • pathImage v false i ∧
      ι (BorelDouble.F k _ n i) = d • pathImage v true i.rev ∧
      ι (BorelDouble.K k _ n i) = imageK v i ∧ ι (BorelDouble.K' k _ n i) = imageK' v i)
    (x : BorelDouble k (v ^ 2) n ⊗[k] BorelDouble k (v ^ 2) n) :
    LogExtension.seriesMap (tensorEmbedding v ι) (ofTensorSquare k (v ^ 2) n x) =
      hahnSeriesMap (LogExtension.of (v ^ 2) _ _) (torusToHahn v (quiverForm (doubleMatrix n))
        (weightHeight n) (tensorEmbedding v ι x)) := by
  have h : (LogExtension.seriesMap (tensorEmbedding v ι)).comp (ofTensorSquare k (v ^ 2) n) =
      ((hahnSeriesMap (LogExtension.of (v ^ 2) _ _)).comp
        (torusToHahn v (quiverForm (doubleMatrix n)) (weightHeight n))).comp
          (tensorEmbedding v ι) := by
    refine Algebra.TensorProduct.ext
      (RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun a => ?_)))
      (RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun a => ?_)))
    · show LogExtension.seriesMap (tensorEmbedding v ι) (ofTensorSquare k (v ^ 2) n
          (BorelDouble.mk k (v ^ 2) n (FreeAlgebra.ι k a) ⊗ₜ[k] 1)) =
        hahnSeriesMap _ (torusToHahn v _ _ (tensorEmbedding v ι
          (BorelDouble.mk k (v ^ 2) n (FreeAlgebra.ι k a) ⊗ₜ[k] 1)))
      rw [ofTensorSquare, Algebra.TensorProduct.lift_tmul, map_one, mul_one, seriesMap_gradedMap,
        Algebra.TensorProduct.includeLeft_apply, tensorEmbedding_tmul_one]
      exact ((congrArg _ (torusToHahn_gen (f := firstFactor v) (M := firstExponent n) (δ := 1)
        (QuantumTorus.map_e _ _) (fun a => (one_mul _).symm) hι a)).trans
          (hahnSeriesMap_single _ _ _)).symm
    · show LogExtension.seriesMap (tensorEmbedding v ι) (ofTensorSquare k (v ^ 2) n
          (1 ⊗ₜ[k] BorelDouble.mk k (v ^ 2) n (FreeAlgebra.ι k a))) =
        hahnSeriesMap _ (torusToHahn v _ _ (tensorEmbedding v ι
          (1 ⊗ₜ[k] BorelDouble.mk k (v ^ 2) n (FreeAlgebra.ι k a))))
      have hM : ∀ a, weightHeight n (secondExponent n a) =
          -1 * weightHeight n (Sum.elim a 0) := fun a => by
        rw [neg_one_mul, ← weightHeight_swapExponent]
        congr 1
        ext (x | x) <;> rfl
      rw [ofTensorSquare, Algebra.TensorProduct.lift_tmul, map_one, one_mul, seriesMap_gradedMap,
        Algebra.TensorProduct.includeRight_apply, tensorEmbedding_one_tmul]
      exact ((congrArg _ (torusToHahn_gen (f := secondFactor v) (M := secondExponent n) (δ := -1)
        (QuantumTorus.map_e _ _) hM hι a)).trans (hahnSeriesMap_single _ _ _)).symm
  exact DFunLike.congr_fun h x

/-- **The image of the quasi R-matrix.** It is the product over the root vectors in the completion
of `D_n ⊗ D_n` along the heights of weights. -/
theorem seriesMap_quasiR
    (hι : ∀ i, ι (BorelDouble.E k _ n i) = c • pathImage v false i ∧
      ι (BorelDouble.F k _ n i) = d • pathImage v true i.rev ∧
      ι (BorelDouble.K k _ n i) = imageK v i ∧ ι (BorelDouble.K' k _ n i) = imageK' v i) :
    LogExtension.seriesMap (tensorEmbedding v ι) (quasiR k (v ^ 2) n) =
      hahnSeriesMap (LogExtension.of (v ^ 2) _ _)
        ((normalOrdering n).map fun r => dilogSeries v (v ^ 2)
          (torusToHahn v (quiverForm (doubleMatrix n)) (weightHeight n) (tensorEmbedding v ι
            (-(intervalRootVectorE (v ^ 2) (BorelDouble.E k (v ^ 2) n) r.1 r.2 ⊗ₜ[k]
              intervalRootVectorF (v ^ 2) (BorelDouble.F k (v ^ 2) n) r.1 r.2))))).prod := by
  rw [quasiR, map_list_prod, map_list_prod, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun r _ => ?_)
  rw [Function.comp_apply, Function.comp_apply, LogExtension.seriesMap, hahnSeriesMap_quantumDilog]
  exact (congrArg _ (seriesMap_ofTensorSquare hι _)).trans (hahnSeriesMap_quantumDilog _ _).symm

/-- The negative of a product of the two factors with scalars of product `-1`. -/
theorem neg_tensorEmbedding_smul (hcd : c * d = -1) (x y : DiscTorus k v n) :
    -tensorEmbedding v (AlgHom.id k _) ((c • x) ⊗ₜ[k] (d • y)) =
      firstFactor v x * secondFactor v y := by
  simp [tensorEmbedding, smul_smul, mul_comm d, hcd]

/-- **The image of the quasi R-matrix with one factor for each generator and term.** -/
theorem seriesMap_quasiR_eq_rows_sum (hq : IsGeneric ((v : k) ^ 2)) (hcd : c * d = -1)
    (hι : ∀ i, ι (BorelDouble.E k _ n i) = c • pathImage v false i ∧
      ι (BorelDouble.F k _ n i) = d • pathImage v true i.rev ∧
      ι (BorelDouble.K k _ n i) = imageK v i ∧ ι (BorelDouble.K' k _ n i) = imageK' v i) :
    LogExtension.seriesMap (tensorEmbedding v ι) (quasiR k (v ^ 2) n) =
      ((rowPairs n).map fun p =>
        quantumDilog (v ^ 2) (HahnSeries.single 2 (LogExtension.of (v ^ 2) _ _
          (-tensorEmbedding v (AlgHom.id k _) (ι (BorelDouble.E k _ n p.1) ⊗ₜ[k]
            (d • DiscTorus.monomial v (pathExponent true p.1.rev p.2))))))).prod := by
  simp only [(hι _).1, neg_tensorEmbedding_smul hcd]
  rw [seriesMap_quasiR hι, rootVectorProduct_eq_rows_sum isPositiveGrading_weightHeight hq hcd
    fun i => ⟨(hι i).1, (hι i).2.1⟩]
  refine hahnSeriesMap_prod_dilogSeries fun p hp => ?_
  simp only [pathImage, map_sum, Finset.sum_mul]
  refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_)
    (map_sum (HahnSeries.single.addMonoidHom (2 : ℤ)) _ _).symm
  rw [Finset.mem_Icc] at hj
  rw [firstFactor_mul_secondFactor_e, torusToHahn_e, hahnMono,
    weightHeight_pair _ _ hj (mem_rowPairs.1 hp)]
  rfl

/-- **The image of the quasi R-matrix with one factor for each pair of terms.** -/
theorem seriesMap_quasiR_eq_rows (hq : IsGeneric ((v : k) ^ 2)) (hcd : c * d = -1)
    (hι : ∀ i, ι (BorelDouble.E k _ n i) = c • pathImage v false i ∧
      ι (BorelDouble.F k _ n i) = d • pathImage v true i.rev ∧
      ι (BorelDouble.K k _ n i) = imageK v i ∧ ι (BorelDouble.K' k _ n i) = imageK' v i) :
    LogExtension.seriesMap (tensorEmbedding v ι) (quasiR k (v ^ 2) n) =
      ((rowPairs n).flatMap fun p => (List.range' 1 (2 * p.1.val + 2)).map fun j =>
        quantumDilog (v ^ 2) (HahnSeries.single 2 (LogExtension.of (v ^ 2) _ _
          (-tensorEmbedding v (AlgHom.id k _)
            ((c • DiscTorus.monomial v (pathExponent false p.1 j)) ⊗ₜ[k]
              (d • DiscTorus.monomial v (pathExponent true p.1.rev p.2))))))).prod := by
  have h := rootVectorProduct_eq_rows isPositiveGrading_weightHeight hq hcd
    fun i => ⟨(hι i).1, (hι i).2.1⟩
  rw [← Function.comp_def List.prod, ← List.map_map, ← List.prod_flatten, ← List.flatMap_def,
    ← List.map_flatMap] at h
  rw [seriesMap_quasiR hι, h]
  refine (hahnSeriesMap_prod_dilogSeries fun a ha => ?_).trans (congrArg List.prod ?_)
  · obtain ⟨p, hp, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range'_1] at hj
    rw [torusToHahn_e, hahnMono, weightHeight_pair _ _ (by omega) (mem_rowPairs.1 hp)]
  · rw [List.map_flatMap]
    refine List.flatMap_congr fun p _ => List.map_map.trans (List.map_congr_left fun j _ => ?_)
    rw [neg_tensorEmbedding_smul hcd]
    exact congrArg (fun x => quantumDilog (v ^ 2) (HahnSeries.single 2 (LogExtension.of _ _ _ x)))
      (firstFactor_mul_secondFactor_e _ _).symm

/-- **The flipped image of the quasi R-matrix**, for exponents `l` of the twice punctured disc that
pull back to those of the half twist. -/
theorem seriesMap_flip_quasiR (hq : IsGeneric ((v : k) ^ 2)) (hcd : c * d = -1)
    (hι : ∀ i, ι (BorelDouble.E k _ n i) = c • pathImage v false i ∧
      ι (BorelDouble.F k _ n i) = d • pathImage v true i.rev ∧
      ι (BorelDouble.K k _ n i) = imageK v i ∧ ι (BorelDouble.K' k _ n i) = imageK' v i)
    {l : List (TwiceVertex n → ℤ)} (hl : l.map (exponentPullback n) = halfTwistPairs n) :
    LogExtension.seriesMap (flip v)
        (LogExtension.seriesMap (tensorEmbedding v ι) (quasiR k (v ^ 2) n)) =
      (l.map fun a => quantumDilog (v ^ 2) (HahnSeries.single 2
        (LogExtension.of (v ^ 2) _ _ (inclusion v n (TwiceTorus.monomial v a))))).prod := by
  have hd : ∀ a ∈ l, (-weightHeight n) (exponentPullback n a) = 2 := fun a ha =>
    weightHeight_of_mem_halfTwistPairs (hl ▸ List.mem_map_of_mem ha)
  have he : ∀ a,
      inclusion v n (TwiceTorus.monomial v a) = QuantumTorus.e v _ (exponentPullback n a) :=
    QuantumTorus.map_e (exponentPullback n) _
  rw [seriesMap_quasiR hι, seriesMap_flip_hahnSeriesMap,
    hahnMap_flip_rootVectorProduct (ψ := -weightHeight n) isPositiveGrading_weightHeight
      (fun a => by rw [AddMonoidHom.neg_apply, weightHeight_swapExponent, neg_neg]) hq hcd
      fun i => ⟨(hι i).1, (hι i).2.1⟩, ← hl, List.map_map]
  refine Eq.trans (congrArg _ (congrArg List.prod (List.map_congr_left fun a ha => ?_)))
    (hahnSeriesMap_prod_dilogSeries (φ := -weightHeight n) fun a ha => ?_)
  · rw [Function.comp_apply, ← dilogSeries_torusToHahn_e hq ((hd a ha).symm ▸ two_pos), he]
  · rw [he, torusToHahn_e, hahnMono, hd a ha]

/-- **`D_n ⊗ D_n` embeds in its extension by the logarithms** of the images of the `K i ⊗ 1` and
`1 ⊗ K' i`, and in that by the logarithms of their flips. -/
theorem of_tensorEmbedding_injective (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1)
    (hι : ∀ i, ι (BorelDouble.K k _ n i) = imageK v i ∧ ι (BorelDouble.K' k _ n i) = imageK' v i) :
    let K := tensorEmbedding v ι ∘ fun i => BorelDouble.K k _ n i ⊗ₜ[k] 1
    let K' := tensorEmbedding v ι ∘ fun i => 1 ⊗ₜ[k] BorelDouble.K' k _ n i
    Function.Injective (LogExtension.of (v ^ 2) K K') ∧
      Function.Injective (LogExtension.of (v ^ 2) (flip v ∘ K) (flip v ∘ K')) := by
  intro K K'
  have h : Function.Injective (LogExtension.of (v ^ 2) K K') :=
    (of_injective_and_ofFun_injective
      (fun i => (tensorEmbedding_tmul_one _).trans ((hι i).1 ▸ firstFactor_imageK i))
      (fun i => (tensorEmbedding_one_tmul _).trans ((hι i).2 ▸ secondFactor_imageK' i)) hv).1
  refine ⟨h, fun x y hxy => ?_⟩
  have hK : ∀ K : Fin n → DoubleTorus k v n, flip v ∘ flip v ∘ K = K := fun K =>
    funext fun i => flip_involutive (K i)
  have h' : Function.Injective
      (LogExtension.of (v ^ 2) (flip v ∘ flip v ∘ K) (flip v ∘ flip v ∘ K')) := by
    rwa [hK, hK]
  refine flip_involutive.injective (h' ?_)
  rw [← LogExtension.map_of, ← LogExtension.map_of]
  exact congrArg _ hxy

end Embedding

end StatementNotions.ClusterRealisation
