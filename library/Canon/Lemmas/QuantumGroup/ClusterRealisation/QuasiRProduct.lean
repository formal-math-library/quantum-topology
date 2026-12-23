import Canon.Lemmas.QuantumGroup.ClusterRealisation.EmbeddingValues
import Canon.Lemmas.QuantumGroup.ClusterRealisation.QuasiRImage

/-!
# The quasi R-matrix as a product of quantum dilogarithms of monomials

The factorisation over root vectors turns the quasi R-matrix, in the completion of `D_n ⊗ D_n`,
into the product of the quantum dilogarithms of the monomials of the pairs of partial products of
a common node.

## Main results

* `quasiRMatrix_image_eq_prod`: this product.
* `flipCompletion_quasiRMatrix_image`: the same after the flip of the tensor factors.
* `isUnit_quasiRMatrix_image`: it is a unit.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster Skein QuantumGroup.TypeAStraightening QuasiRFactorisation

variable {n : ℕ} {k : Type*} [Field k] {v : kˣ}

/-- A root vector of rescaled elements is the rescaled root vector, by the power of the height. -/
theorem intervalRootVector_smul {A : Type*} [Ring A] [Algebra k A] (q : kˣ) (c : k)
    (G : Fin n → A) (i j : Fin n) :
    ∀ p, p = ((List.finRange n).filter fun l => i < l ∧ l ≤ j).length + 1 →
      intervalRootVectorE q (fun l => c • G l) i j = c ^ p • intervalRootVectorE q G i j ∧
        intervalRootVectorF q (fun l => c • G l) i j = c ^ p • intervalRootVectorF q G i j := by
  rintro p rfl
  simp only [intervalRootVectorE, intervalRootVectorF, List.foldl_map]
  generalize ((List.finRange n).filter fun l => i < l ∧ l ≤ j) = L
  have h : ∀ f : A → A → A, (∀ (a b : k) (r x : A), f (a • r) (b • x) = (a * b) • f r x) →
      ∀ (r : A) (p : ℕ), L.foldl (fun r l => f r (c • G l)) (c ^ p • r) =
        c ^ (L.length + p) • L.foldl (fun r l => f r (G l)) r := by
    intro f hf
    induction L with
    | nil => intro r p; simp
    | cons l L ih =>
      intro r p
      simp only [List.foldl_cons, hf, ← pow_succ, ih, List.length_cons]
      congr 2
      omega
  refine ⟨Eq.trans ?_ (h (fun r x => ((q : k) - (q⁻¹ : kˣ))⁻¹ • (r * x - (q : k) • (x * r)))
      (fun a b r x => ?_) (G i) 1),
    Eq.trans ?_ (h (fun r x => ((q : k) - (q⁻¹ : kˣ))⁻¹ • (x * r - ((q⁻¹ : kˣ) : k) • (r * x)))
      (fun a b r x => ?_) (G i) 1)⟩
  · rw [pow_one]
  · simp only [smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
    ring_nf
  · rw [pow_one]
  · simp only [smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
    ring_nf

variable {c d : k} {ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n} (hcd : c * d = -1)
  (hι : ∀ i, ι (BorelDouble.E k (v ^ 2) n i) = c • pathImage v false i ∧
    ι (BorelDouble.F k (v ^ 2) n i) = d • pathImage v true i.rev)

include hcd in
/-- The two scalars in front of the path sums, of product `-1`, cancel in a pair of root vectors
of one root against the sign of the argument. -/
theorem firstFactor_mul_secondFactor_rootVector (i j : Fin n) :
    firstFactor v (intervalRootVectorE (v ^ 2) (fun l => c • pathImage v false l) i j) *
        secondFactor v (intervalRootVectorF (v ^ 2) (fun l => d • pathImage v true l.rev) i j) =
      firstFactor v (intervalRootVectorE (v ^ 2) (pathImage v false) i j) *
        secondFactor v
          (intervalRootVectorF (v ^ 2) (fun l => -pathImage v true l.rev) i j) := by
  have hF : (fun l : Fin n => d • pathImage (n := n) v true l.rev) =
      fun l : Fin n => (-d) • (-pathImage (n := n) v true l.rev) := by
    funext l
    rw [neg_smul_neg]
  rw [hF, (intervalRootVector_smul (v ^ 2) c _ i j _ rfl).1,
    (intervalRootVector_smul (v ^ 2) (-d) _ i j _ rfl).2, map_smul, map_smul,
    smul_mul_smul_comm, ← mul_pow, mul_neg, hcd, neg_neg, one_pow, one_smul]

include hcd hι in
/-- **The image of the product over the root vectors under an algebra map with these values is the
product of the quantum dilogarithms of the monomials of the pairs of partial products of a common
node.** -/
theorem rootVectorProduct_image_eq_prod (hq : IsGeneric ((v : k) ^ 2)) :
    ((normalOrdering n).map fun r => dilogSeries v (v ^ 2) (toCompletion v (tensorEmbedding v ι
      (-(intervalRootVectorE (v ^ 2) (BorelDouble.E k (v ^ 2) n) r.1 r.2 ⊗ₜ[k]
        intervalRootVectorF (v ^ 2) (BorelDouble.F k (v ^ 2) n) r.1 r.2))))).prod =
      ((pairExponents n).map fun c =>
        dilogSeries v (v ^ 2) (toCompletion v (QuantumTorus.e v _ c))).prod := by
  simp only [toCompletion_tensorEmbedding_neg_tmul,
    map_intervalRootVector (v ^ 2) ι, (hι _).1, (hι _).2,
    firstFactor_mul_secondFactor_rootVector hcd]
  rw [map_normalOrdering _ (fun a d => HahnSeries.ofPowerSeries ℤ _
    (rootFactor ((v : k) ^ 2) (exponentFamily v (quiverForm (doubleMatrix n)) (totalDegree n) (eWord n))
      (fun l => -exponentFamily v (quiverForm (doubleMatrix n)) (totalDegree n) (fWord n) l) a d)) fun i j d hd => by
    rw [rootArgument_eq hq i j hd, dilogSeries_ofPowerSeries hq]
    · rfl
    · exact constantCoeff_rootArgument i.val d,
    prod_rootFactor_eq hq form_doubleMatrix_swap isExponentWord_eWord isExponentWord_fWord
      form_eWord_fWord, fWord, List.flatMap_map, pairExponents, List.map_flatMap]
  refine congrArg List.prod (List.flatMap_congr fun p hp => ?_)
  rw [filter_eWord p.1.rev, List.map_map, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  rw [mem_pathWord] at hp
  rw [List.mem_range'_1] at hj
  simp only [Function.comp_apply]
  rw [dilogSeries_toCompletion_e hq]
  · congr 1
    ext (x | x) <;> simp
  · show 0 < ∑ x, Sum.elim (pathExponent false p.1.rev j) (pathExponent true p.1 p.2) x
    simp [Fintype.sum_sum_type, sum_pathExponent false p.1.rev (j := j) (by omega),
      sum_pathExponent true p.1 (j := p.2) (by omega)]
    omega

omit ι in
/-- **The quasi R-matrix is the product of the quantum dilogarithms of the monomials of the pairs
of partial products of a common node.** -/
theorem quasiRMatrix_image_eq_prod (hq : IsGeneric ((v : k) ^ 2)) :
    quasiRMatrix (n := n) v = ((pairExponents n).map fun c =>
      dilogSeries v (v ^ 2) (toCompletion v (QuantumTorus.e v _ c))).prod :=
  rootVectorProduct_image_eq_prod (one_mul (-1 : k))
    (fun i => ⟨(signedHom_values v i).1, (signedHom_values v i).2.1⟩) hq

include hcd hι in
/-- The image of the product over the root vectors does not depend on the map, as long as the
scalars in front of the two path sums have product `-1`. -/
theorem rootVectorProduct_image_eq_quasiRMatrix (hq : IsGeneric ((v : k) ^ 2)) :
    ((normalOrdering n).map fun r => dilogSeries v (v ^ 2) (toCompletion v (tensorEmbedding v ι
      (-(intervalRootVectorE (v ^ 2) (BorelDouble.E k (v ^ 2) n) r.1 r.2 ⊗ₜ[k]
        intervalRootVectorF (v ^ 2) (BorelDouble.F k (v ^ 2) n) r.1 r.2))))).prod =
      quasiRMatrix v :=
  (rootVectorProduct_image_eq_prod hcd hι hq).trans (quasiRMatrix_image_eq_prod hq).symm

/-- **The flipped image of the quasi R-matrix as a product of quantum dilogarithms.** -/
theorem flipCompletion_quasiRMatrix_image (hq : IsGeneric ((v : k) ^ 2)) :
    flipCompletion v (quasiRMatrix (n := n) v) =
      ((flippedPairExponents n).map fun c =>
        dilogSeries v (v ^ 2) (toCompletion v (QuantumTorus.e v _ c))).prod := by
  rw [quasiRMatrix_image_eq_prod hq, flipCompletion_list_prod,
    ← map_swapExponent_pairExponents, List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun c hc =>
    flipCompletion_dilogSeries_e hq (totalDegree_pairExponents_pos hc))

/-- The image of the quasi R-matrix is a unit. -/
theorem isUnit_quasiRMatrix_image (hq : IsGeneric ((v : k) ^ 2)) :
    IsUnit (quasiRMatrix (n := n) v) := by
  rw [quasiRMatrix_image_eq_prod hq]
  refine List.prod_induction IsUnit (fun x y hx hy => hx.mul hy) isUnit_one fun x hx => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  rw [dilogSeries_toCompletion_e hq (totalDegree_pairExponents_pos hc)]
  exact isUnit_hahnDilog c

end QuantumGroup.ClusterRealisation
