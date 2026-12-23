import Canon.Other.Proofs.Lemmas.Algebra.BalancedTensor
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.LoopSeries

/-!
# The mixed part of a diagram over the cyclotomic quotient

A diagram on `n + 2` strands is a combination of the `u T n v`, for diagrams `u`, `v` on `n + 1`
strands, and of diagrams in which the last strand does not mix. Over the cyclotomic quotient `A` of
`n + 1` strands and `A'` of `n` strands the first part is `A ⊗ A` balanced over `A'`; `mixedPart`
reads it off and, together with `unmixedPart`, kills exactly `killed`.

## Main statements

* `Canon.KLR.SizeAlgebra.cyclotomicMk_eq_mixedMap_add`: a diagram is the sum of its two parts.
* `Canon.KLR.SizeAlgebra.coeff_zero_unmixedPart_X_pow_mul`: the counit inside the unmixed part.
-/

noncomputable section

namespace Canon.KLR

universe u v

open scoped Classical
open Polynomial

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type v} [Field k]
  {P : KLRParameters D k}

namespace SizeAlgebra

variable {n : ℕ} {a : I → Polynomial k}

variable (P n a) in
/-- The quotient of `n` strands acting on that of `n + 1` strands from the left. -/
def oldAction : CyclotomicAlgebra P n a →ₐ[k] Module.End k (CyclotomicAlgebra P (n + 1) a) :=
  (Algebra.lmul k (CyclotomicAlgebra P (n + 1) a)).comp (addStrandQuot P n a)

variable (P n a) in
/-- The quotient of `n + 1` strands tensored with itself over that of `n` strands. -/
abbrev MixedTensor : Type (max u v) :=
  BalancedTensor (addStrandQuot P n a) (oldAction P n a)

variable (P n a) in
/-- The pure tensors of `MixedTensor`. -/
def mixedTmul : CyclotomicAlgebra P (n + 1) a →ₗ[k] CyclotomicAlgebra P (n + 1) a →ₗ[k]
    MixedTensor P n a :=
  BalancedTensor.tmul _ _

/-- Left multiplication of the first factor. -/
def mixedMulLeft : CyclotomicAlgebra P (n + 1) a →ₐ[k] Module.End k (MixedTensor P n a) :=
  BalancedTensor.mulLeft _ _

/-- The left multiplication on a pure tensor. -/
lemma mixedMulLeft_tmul (r u v : CyclotomicAlgebra P (n + 1) a) :
    mixedMulLeft r (mixedTmul P n a u v) = mixedTmul P n a (r * u) v := rfl

/-- A diagram of fewer strands moves across a pure tensor. -/
lemma mixedTmul_mul (u : CyclotomicAlgebra P (n + 1) a) (b : CyclotomicAlgebra P n a)
    (v : CyclotomicAlgebra P (n + 1) a) :
    mixedTmul P n a (u * addStrandQuot P n a b) v = mixedTmul P n a u (addStrandQuot P n a b * v) :=
  BalancedTensor.tmul_mul _ _ u b v

variable (P n a) in
/-- The mixed part of one coefficient in the coset basis. -/
def mixedTerm (j : I) (d : ℕ) : Polynomial (SizeAlgebra P (n + 1)) →ₗ[k] MixedTensor P n a :=
  Polynomial.lsum fun p =>
    ((mixedTmul P n a).flip (cyclotomicMk P (n + 1) a (X P n ^ p * colour P n j * cycle P n d))).comp
      (cyclotomicMk P (n + 1) a).toLinearMap

variable (P n a) in
/-- The mixed part of a diagram. -/
def mixedPart : SizeAlgebra P (n + 2) →ₗ[k] MixedTensor P n a :=
  (∑ d : Fin (n + 1), ∑ j : I, (mixedTerm P n a j d).comp (coeffAt P (n + 1) d.succ j)) ∘ₗ
    (cosetEquiv P (n + 1)).symm.toLinearMap

/-- The mixed part in the coset basis. -/
lemma mixedPart_cosetMap (c : Fin (n + 2) → I → Polynomial (SizeAlgebra P (n + 1))) :
    mixedPart P n a (cosetMap P (n + 1) c) =
      ∑ d : Fin (n + 1), ∑ j : I, mixedTerm P n a j d (c d.succ j) := by
  have h : (cosetEquiv P (n + 1)).symm (cosetMap P (n + 1) c) = c :=
    (cosetEquiv P (n + 1)).symm_apply_apply c
  simp [mixedPart, coeffAt, h]

/-- The mixed part of a diagram in which the last strand does not mix is zero. -/
lemma mixedPart_topColour (c : I → Polynomial (SizeAlgebra P (n + 1))) :
    mixedPart P n a (topColour P (n + 1) c) = 0 := by
  have h : cosetMap P (n + 1) (Pi.single 0 c) = topColour P (n + 1) c := by
    rw [cosetMap_single]; exact mul_one _
  rw [← h, mixedPart_cosetMap]
  refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun j _ => ?_
  rw [Pi.single_eq_of_ne (Fin.succ_ne_zero d), Pi.zero_apply, map_zero]

/-- The mixed part of `u T v` is `u ⊗ v`. -/
lemma mixedPart_mul_T_mul (u v : SizeAlgebra P (n + 1)) :
    mixedPart P n a (addStrand P (n + 1) u * T P n * addStrand P (n + 1) v) =
      mixedTmul P n a (cyclotomicMk P (n + 1) a u) (cyclotomicMk P (n + 1) a v) := by
  induction v using coset_induction with
  | zero => simp
  | add s t hs ht => simp only [map_add, mul_add, hs, ht]
  | single d j p r =>
    have h1 : addStrand P (n + 1) u * T P n * addStrand P (n + 1) (addStrand P n r) =
        addStrand P (n + 1) (u * addStrand P n r) * T P n := by
      rw [map_mul, mul_assoc, ← (commute_addStrand_addStrand_T r).eq, mul_assoc]
    rw [cosetMap_single, topColour_single, topHom_monomial, mul_assoc (addStrand P n r),
      mul_assoc (addStrand P n r), map_mul (addStrand P (n + 1)), ← mul_assoc, h1,
      addStrand_mul_T_mul, map_add, map_add,
      show cosetMap P (n + 1) (Pi.single 0 _) = topColour P (n + 1) _ from
        (cosetMap_single 0 _).trans (mul_one _), mixedPart_topColour, add_zero, mixedPart_cosetMap,
      Finset.sum_eq_single d, Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, Pi.single_eq_same, mixedTerm, Polynomial.lsum_apply,
        sum_monomial_index _ _ (by simp), LinearMap.comp_apply, LinearMap.flip_apply,
        AlgHom.toLinearMap_apply, map_mul (cyclotomicMk P (n + 1) a) u]
      exact mixedTmul_mul _ (cyclotomicMk P n a r) _
    · intro l _ hl
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hl, map_zero]
    · simp
    · intro e _ he
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [Pi.single_eq_of_ne fun h => he (Fin.succ_injective _ h), Pi.zero_apply, map_zero]
    · simp

/-- The mixed part is linear on the left. -/
lemma mixedPart_addStrand_mul (r : SizeAlgebra P (n + 1)) (y : SizeAlgebra P (n + 2)) :
    mixedPart P n a (addStrand P (n + 1) r * y) =
      mixedMulLeft (cyclotomicMk P (n + 1) a r) (mixedPart P n a y) := by
  have hm : ∀ w ∈ mixed P (n + 1), mixedPart P n a (addStrand P (n + 1) r * w) =
      mixedMulLeft (cyclotomicMk P (n + 1) a r) (mixedPart P n a w) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨u, v⟩, rfl⟩ := hw
      show mixedPart P n a (addStrand P (n + 1) r * (addStrand P (n + 1) u * T P n *
        addStrand P (n + 1) v)) = mixedMulLeft _ (mixedPart P n a (addStrand P (n + 1) u * T P n *
          addStrand P (n + 1) v))
      rw [← mul_assoc, ← mul_assoc, ← map_mul, mixedPart_mul_T_mul, mixedPart_mul_T_mul,
        mixedMulLeft_tmul, map_mul]
    | zero => simp
    | add s t _ _ hs ht => simp only [mul_add, map_add, hs, ht]
    | smul c s _ hs => simp only [mul_smul_comm, map_smul, hs]
  rw [← sub_add_cancel y (topColour P (n + 1) (topProj P (n + 1) y)), mul_add, map_add, map_add,
    map_add, hm _ (sub_topColour_topProj_mem y), ← topColour_C r, ← map_mul,
    mixedPart_topColour, mixedPart_topColour, map_zero]

/-- The mixed part kills the ideal of `n + 1` strands on the right. -/
lemma mixedPart_mul_addStrand_of_mem {r : SizeAlgebra P (n + 1)}
    (hr : r ∈ cyclotomicIdeal P (n + 1) a) (y : SizeAlgebra P (n + 2)) :
    mixedPart P n a (y * addStrand P (n + 1) r) = 0 := by
  have hm : ∀ w ∈ mixed P (n + 1), mixedPart P n a (w * addStrand P (n + 1) r) = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨u, v⟩, rfl⟩ := hw
      show mixedPart P n a (addStrand P (n + 1) u * T P n * addStrand P (n + 1) v * _) = 0
      rw [mul_assoc _ (addStrand P (n + 1) v), ← map_mul, mixedPart_mul_T_mul, map_mul,
        cyclotomicMk_eq_zero.2 hr, mul_zero, map_zero]
    | zero => simp
    | add s t _ _ hs ht => simp only [add_mul, map_add, hs, ht, add_zero]
    | smul c s _ hs => simp only [smul_mul_assoc, map_smul, hs, smul_zero]
  rw [← sub_add_cancel y (topColour P (n + 1) (topProj P (n + 1) y)), add_mul, map_add,
    hm _ (sub_topColour_topProj_mem y), ← topColour_C r, ← map_mul, mixedPart_topColour, add_zero]

/-- The mixed part vanishes on `killed`. -/
lemma mixedPart_eq_zero_of_mem_killed {y : SizeAlgebra P (n + 2)}
    (hy : y ∈ killed P (n + 1) a) : mixedPart P n a y = 0 := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r, hr, y, rfl | rfl⟩ := hz
    · rw [mixedPart_addStrand_mul, cyclotomicMk_eq_zero.2 hr, map_zero, LinearMap.zero_apply]
    · exact mixedPart_mul_addStrand_of_mem hr y
  | zero => exact map_zero _
  | add s t _ _ hs ht => rw [map_add, hs, ht, add_zero]
  | smul c s _ hs => rw [map_smul, hs, smul_zero]

/-- An old diagram commutes with the crossing of the two new strands. -/
lemma commute_addStrandQuot_addStrandQuot_T (b : CyclotomicAlgebra P n a) :
    Commute (addStrandQuot P (n + 1) a (addStrandQuot P n a b))
      (cyclotomicMk P (n + 2) a (T P n)) := by
  obtain ⟨b, rfl⟩ := cyclotomicMk_surjective b
  exact (commute_addStrand_addStrand_T b).map (cyclotomicMk P (n + 2) a)

variable (P n a) in
/-- The diagram `u T v` of a tensor `u ⊗ v`. -/
def mixedMap : MixedTensor P n a →ₗ[k] CyclotomicAlgebra P (n + 2) a :=
  BalancedTensor.lift
    (((LinearMap.mul k (CyclotomicAlgebra P (n + 2) a)).comp
      (LinearMap.mulRight k (cyclotomicMk P (n + 2) a (T P n)) ∘ₗ
        (addStrandQuot P (n + 1) a).toLinearMap)).compl₂ (addStrandQuot P (n + 1) a).toLinearMap)
    fun u b v => by
      show addStrandQuot P (n + 1) a (u * addStrandQuot P n a b) * _ * _ =
        addStrandQuot P (n + 1) a u * _ *
          addStrandQuot P (n + 1) a (addStrandQuot P n a b * v)
      rw [map_mul, map_mul, mul_assoc _ _ (cyclotomicMk P (n + 2) a (T P n)),
        (commute_addStrandQuot_addStrandQuot_T b).eq]
      simp only [mul_assoc, AlgHom.toLinearMap_apply]

/-- The diagram of a pure tensor. -/
lemma mixedMap_tmul (u v : CyclotomicAlgebra P (n + 1) a) :
    mixedMap P n a (mixedTmul P n a u v) = addStrandQuot P (n + 1) a u *
      cyclotomicMk P (n + 2) a (T P n) * addStrandQuot P (n + 1) a v := rfl

/-- A diagram is the sum of its mixed and unmixed parts. -/
theorem cyclotomicMk_eq_mixedMap_add (y : SizeAlgebra P (n + 2)) :
    cyclotomicMk P (n + 2) a y = mixedMap P n a (mixedPart P n a y) +
      cyclotomicMk P (n + 2) a (topColour P (n + 1) (topProj P (n + 1) y)) := by
  have hm : ∀ w ∈ mixed P (n + 1),
      mixedMap P n a (mixedPart P n a w) = cyclotomicMk P (n + 2) a w := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨u, v⟩, rfl⟩ := hw
      show mixedMap P n a (mixedPart P n a (addStrand P (n + 1) u * T P n *
        addStrand P (n + 1) v)) = cyclotomicMk P (n + 2) a (addStrand P (n + 1) u * T P n * _)
      rw [mixedPart_mul_T_mul, mixedMap_tmul, map_mul, map_mul, addStrandQuot_mk, addStrandQuot_mk]
    | zero => simp
    | add s t _ _ hs ht => simp only [map_add, hs, ht]
    | smul c s _ hs => simp only [map_smul, hs]
  have h := hm _ (sub_topColour_topProj_mem y)
  rw [map_sub (mixedPart P n a), mixedPart_topColour, sub_zero, map_sub] at h
  rw [h, sub_add_cancel]

/-- Every tensor is the mixed part of a diagram without unmixed part. -/
lemma exists_mixedPart_eq (t : MixedTensor P n a) :
    ∃ y, mixedPart P n a y = t ∧ unmixedPart P (n + 1) a y = 0 := by
  induction t using BalancedTensor.induction with
  | zero => exact ⟨0, map_zero _, map_zero _⟩
  | pure u v =>
    obtain ⟨u, rfl⟩ := cyclotomicMk_surjective u
    obtain ⟨v, rfl⟩ := cyclotomicMk_surjective v
    refine ⟨_, mixedPart_mul_T_mul u v, ?_⟩
    funext i
    have h : addStrand P (n + 1) u * T P n * addStrand P (n + 1) v ∈ mixed P (n + 1) :=
      Submodule.subset_span ⟨(u, v), rfl⟩
    rw [unmixedPart_apply, topProj_eq_zero_of_mem_mixed h, Pi.zero_apply, Polynomial.map_zero,
      Pi.zero_apply]
  | add s t hs ht =>
    obtain ⟨y, hy, hy'⟩ := hs
    obtain ⟨w, hw, hw'⟩ := ht
    exact ⟨y + w, by rw [map_add, hy, hw], by rw [map_add, hy', hw', add_zero]⟩

/-- The old diagrams commute with a dot and a colour of the last strand, in the quotient. -/
lemma commute_addStrandQuot_X_colour (b : CyclotomicAlgebra P n a) (l : ℕ) (i : I) :
    Commute (addStrandQuot P n a b) (cyclotomicMk P (n + 1) a (X P n ^ l * colour P n i)) := by
  obtain ⟨b, rfl⟩ := cyclotomicMk_surjective b
  exact (((commute_addStrand_X b).pow_right l).mul_right
    (commute_addStrand_colour b i)).map (cyclotomicMk P (n + 1) a)

variable (P n a) in
/-- The counit of colour `i` after `l` dots: `u ⊗ v ↦ u x ^ l v` on the colour `i`. -/
def dottedCounit (i : I) (l : ℕ) : MixedTensor P n a →ₗ[k] CyclotomicAlgebra P (n + 1) a :=
  BalancedTensor.lift
    ((LinearMap.mul k (CyclotomicAlgebra P (n + 1) a)).comp
      (LinearMap.mulRight k (cyclotomicMk P (n + 1) a (X P n ^ l * colour P n i))))
    fun u b v => by
      show u * addStrandQuot P n a b * _ * v = u * _ * (addStrandQuot P n a b * v)
      rw [mul_assoc u, (commute_addStrandQuot_X_colour b l i).eq]
      simp only [mul_assoc]

/-- The counit on a pure tensor. -/
lemma dottedCounit_tmul (i : I) (l : ℕ) (u v : CyclotomicAlgebra P (n + 1) a) :
    dottedCounit P n a i l (mixedTmul P n a u v) =
      u * cyclotomicMk P (n + 1) a (X P n ^ l * colour P n i) * v := rfl

/-- The constant coefficient of the unmixed part under `l + 1` dots is minus the counit of the
mixed part. -/
theorem coeff_zero_unmixedPart_X_pow_mul (i : I) (l : ℕ) (y : SizeAlgebra P (n + 2)) :
    (unmixedPart P (n + 1) a (X P (n + 1) ^ (l + 1) * y) i).coeff 0 =
      -dottedCounit P n a i l (mixedPart P n a y) := by
  have hm : ∀ w ∈ mixed P (n + 1),
      (unmixedPart P (n + 1) a (X P (n + 1) ^ (l + 1) * w) i).coeff 0 =
        -dottedCounit P n a i l (mixedPart P n a w) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨u, v⟩, rfl⟩ := hw
      show (unmixedPart P (n + 1) a (X P (n + 1) ^ (l + 1) * (addStrand P (n + 1) u * T P n *
        addStrand P (n + 1) v)) i).coeff 0 = -dottedCounit P n a i l (mixedPart P n a
          (addStrand P (n + 1) u * T P n * addStrand P (n + 1) v))
      rw [mixedPart_mul_T_mul, dottedCounit_tmul, ← mul_assoc, ← mul_assoc,
        ← ((commute_addStrand_X u).pow_right _).eq, mul_assoc _ (X P (n + 1) ^ (l + 1)),
        mul_assoc (addStrand P (n + 1) u), unmixedPart_addStrand_mul, coeff_C_mul,
        unmixedPart_apply, topProj_X_pow_mul_T_mul, Polynomial.map_neg, coeff_neg, mul_neg,
        coeff_map, coeff_mul_C, coeff_divXSub, sum_monomial_index _ _ (by simp)]
      simp only [Nat.succ_pos, if_true, one_mul, add_tsub_cancel_right, tsub_zero]
      show -(cyclotomicMk P (n + 1) a u * cyclotomicMk P (n + 1) a _) = _
      simp only [map_mul, mul_assoc]
    | zero => simp
    | add s t _ _ hs ht =>
      simp only [mul_add, map_add, Pi.add_apply, coeff_add, hs, ht, neg_add]
    | smul c s _ hs =>
      simp only [mul_smul_comm, map_smul, Pi.smul_apply, coeff_smul, hs, smul_neg]
  have h := hm _ (sub_topColour_topProj_mem y)
  rw [map_sub (mixedPart P n a), mixedPart_topColour, sub_zero, mul_sub, map_sub, Pi.sub_apply,
    coeff_sub] at h
  rw [← h, eq_comm, sub_eq_self, ← topColour_X, ← map_pow, ← map_mul, unmixedPart_apply,
    topProj_topColour, Pi.mul_apply, Pi.pow_apply, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, mul_coeff_zero, coeff_X_pow, if_neg (Nat.succ_ne_zero l).symm, zero_mul]

end SizeAlgebra

end Canon.KLR

end
