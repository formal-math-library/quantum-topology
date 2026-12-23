/-
The framed vertex as the disconnected localisation vertex, from the equality on one leg.
-/
import Canon.Lemmas.Combinatorics.GraphSum.SetPartition
import Canon.Lemmas.TopologicalVertex.Continuation.Insertion
import Canon.Lemmas.TopologicalVertex.Continuation.Uniqueness
import Canon.Lemmas.TopologicalVertex.HodgeSide.Vertex

/-!
# The three-leg vertex of localisation

With `q = e^x` the connected vertex of the markings `M` is the series
`∑_g (-1)^(g-1) V_g(M) x^(2g-2+|M|)` of the contributions of a fixed point, and the Hodge
amplitude of markings is the sum over their gatherings into such vertices times
`(-1)^|M|` and the factors of the legs.  It is continued between adjacent legs in each marking,
as the framed amplitude of the vertex is, so the two agree for generic weights as soon as they
agree when all markings lie on the first leg.

## Main definitions

* `TopologicalVertex.HodgeSide.vertexSeries`, `TopologicalVertex.HodgeSide.hodgeAmplitude`.

## Main results

* `TopologicalVertex.HodgeSide.isSeriesContinued_hodgeAmplitude`: the continuation.
* `TopologicalVertex.HodgeSide.hodgeAmplitude_eq_markingAmplitude_of_firstLeg`: **the
  assembly**.
-/

noncomputable section

open Finset GraphSum Homfly.TorusKnot TopologicalVertex.Continuation

namespace TopologicalVertex.HodgeSide

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The connected vertex of markings as a series in `x`, where `q = e^x`. -/
def vertexSeries (w : Fin 3 → K) (M : Multiset (Fin 3 × ℕ)) : LaurentSeries K :=
  if M = 0 then 0 else HahnSeries.single ((M.card : ℤ) - 2) 1 *
    toLaurent (PowerSeries.mk fun j => if Even j then (-1) ^ (j / 2 + 1) * vertexNumber (j / 2) w M
      else 0)

/-- No markings, no vertex. -/
theorem vertexSeries_zero (w : Fin 3 → K) : vertexSeries w 0 = 0 :=
  if_pos rfl

/-- The product of the factors of the legs, with the sign `-1` for each marking. -/
def legProduct (w : Fin 3 → K) (L : Multiset (Fin 3 × ℕ)) : K :=
  (L.map fun p => -legWeight w p.1 p.2).prod

/-- The **Hodge amplitude**: the gatherings of the markings into vertices, with the factors of
their legs. -/
def hodgeAmplitude (w : Fin 3 → K) (L : Multiset (Fin 3 × ℕ)) : LaurentSeries K :=
  HahnSeries.C (legProduct w L) *
    setPartitionSum (vertexSeries w) fun j : Fin L.toList.length => L.toList[j]

/-- Any listing of the markings gives the amplitude. -/
theorem hodgeAmplitude_map (w : Fin 3 → K) {H : Type*} [Fintype H] (v : H → Fin 3 × ℕ) :
    hodgeAmplitude w (univ.val.map v) =
      HahnSeries.C (legProduct w (univ.val.map v)) * setPartitionSum (vertexSeries w) v := by
  obtain ⟨e, he⟩ := exists_equiv_of_map_eq
    (v := fun j : Fin (univ.val.map v).toList.length => (univ.val.map v).toList[j]) (v' := v)
    (map_univ_toList _)
  rw [hodgeAmplitude, setPartitionSum_congr (vertexSeries w) e v]
  simp only [he]

/-- The gatherings in terms of the amplitude. -/
theorem setPartitionSum_mul_prod_legWeight (w : Fin 3 → K) {H : Type*} [Fintype H]
    (v : H → Fin 3 × ℕ) :
    setPartitionSum (vertexSeries w) v * HahnSeries.C (∏ h, legWeight w (v h).1 (v h).2) =
      (-1) ^ Fintype.card H * hodgeAmplitude w (univ.val.map v) := by
  have hp : legProduct w (univ.val.map v) =
      (-1) ^ Fintype.card H * ∏ h, legWeight w (v h).1 (v h).2 := by
    rw [legProduct, Multiset.map_map, ← prod_eq_multiset_prod, ← card_univ,
      ← prod_const, ← prod_mul_distrib]
    simp
  rw [hodgeAmplitude_map, hp, map_mul, map_pow, map_neg, map_one, ← mul_assoc, ← mul_assoc,
    ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, mul_comm]

variable {w : Fin 3 → K}

/-- The connected vertex is continued in one marking. -/
theorem isSeriesContinued_vertexSeries (hw : ∀ i, w i ≠ 0) (hs : w 0 + w 1 + w 2 = 0)
    (hirr : ∀ i (r : ℚ), w (i + 2) / w i ≠ r) {S : Multiset (Fin 3 × ℕ)} (hS : ∀ p ∈ S, 0 < p.2)
    (i : Fin 3) :
    IsSeriesContinued (w (i + 2) / w i)
      (fun m => HahnSeries.C ((-1) ^ (m - 1) * (w (i + 2) / w i * m)) *
        (HahnSeries.C (legWeight w i m) * vertexSeries w ((i, m) ::ₘ S)))
      fun l => HahnSeries.C (nextFraming (w (i + 2) / w i) * l) *
        (HahnSeries.C (legWeight w (i + 1) l) * vertexSeries w ((i + 1, l) ::ₘ S)) := by
  set a : ℤ := ((S.card + 1 : ℕ) : ℤ) - 2 with ha
  have hcoeff : ∀ (c e : K) (p : Fin 3 × ℕ) (n : ℤ),
      (HahnSeries.C c * (HahnSeries.C e * vertexSeries w (p ::ₘ S))).coeff n =
        if n - a < 0 then 0 else if Even (n - a).natAbs then
          (-1) ^ ((n - a).natAbs / 2 + 1) * (c * (vertexNumber ((n - a).natAbs / 2) w (p ::ₘ S) * e))
        else 0 := fun c e p n => by
    rw [← mul_assoc, ← map_mul, vertexSeries, if_neg (Multiset.cons_ne_zero), Multiset.card_cons,
      ← ha, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
    conv_lhs => rw [show n = (n - a) + a by ring, HahnSeries.coeff_single_mul_add, one_mul,
      PowerSeries.coeff_coe]
    split_ifs with h1 h2
    · rw [smul_zero]
    · rw [PowerSeries.coeff_mk, if_pos h2, smul_eq_mul]
      ring
    · rw [PowerSeries.coeff_mk, if_neg h2, smul_zero]
  refine ⟨a, fun m _ j hj => ?_, fun n => ?_⟩
  · rw [hcoeff, hcoeff, if_pos (by omega), if_pos (by omega)]
    exact ⟨rfl, rfl⟩
  · simp only [hcoeff]
    by_cases h1 : n - a < 0
    · exact IsContinued.zero.congr (fun m _ => if_pos h1) fun m _ => if_pos h1
    by_cases h2 : Even (n - a).natAbs
    · refine ((isContinued_vertexNumber hw hs hirr ((n - a).natAbs / 2) hS i).const_mul
        ((-1) ^ ((n - a).natAbs / 2 + 1))).congr (fun m _ => ?_) fun m _ => ?_ <;>
        rw [if_neg h1, if_pos h2]
    · exact IsContinued.zero.congr (fun m _ => by rw [if_neg h1, if_neg h2])
        fun m _ => by rw [if_neg h1, if_neg h2]

/-- **The Hodge amplitude is continued** in each marking. -/
theorem isSeriesContinued_hodgeAmplitude (hw : ∀ i, w i ≠ 0) (hs : w 0 + w 1 + w 2 = 0)
    (hirr : ∀ i (r : ℚ), w (i + 2) / w i ≠ r) {L : Multiset (Fin 3 × ℕ)} (hL : ∀ p ∈ L, 0 < p.2)
    (i : Fin 3) :
    IsSeriesContinued (w (i + 2) / w i)
      (fun m => HahnSeries.C ((-1) ^ (m - 1) * (w (i + 2) / w i * m)) *
        hodgeAmplitude w ((i, m) ::ₘ L))
      fun l => HahnSeries.C (nextFraming (w (i + 2) / w i) * l) *
        hodgeAmplitude w ((i + 1, l) ::ₘ L) := by
  classical
  obtain ⟨n, v, rfl⟩ : ∃ (n : ℕ) (v : Fin n → Fin 3 × ℕ), univ.val.map v = L :=
    ⟨L.toList.length, _, map_univ_toList L⟩
  let : DecidableEq (Option (Fin n)) := fun a b => Classical.propDecidable (a = b)
  set W : Fin 3 × ℕ → Option (Fin n) → Fin 3 × ℕ := fun x h => h.elim x v with hW
  set rest : Finset (Option (Fin n)) → LaurentSeries K := fun U =>
    HahnSeries.C (-legProduct w (univ.val.map v)) *
      setPartitionSum (vertexSeries w) fun h : ↥Uᶜ => W (0, 1) h with hrest
  have hexp : ∀ x, hodgeAmplitude w (x ::ₘ univ.val.map v) =
      ∑ U ∈ univ.filter (fun U : Finset (Option (Fin n)) => none ∈ U),
        rest U * (HahnSeries.C (legWeight w x.1 x.2) *
          vertexSeries w (x ::ₘ (Finset.eraseNone U).val.map v)) := fun x => by
    have hx : univ.val.map (W x) = x ::ₘ univ.val.map v := by
      rw [show (univ : Finset (Option (Fin n))) = insertNone univ from rfl]
      simp [insertNone, hW, Function.comp_def]
    rw [← hx, hodgeAmplitude_map, setPartitionSum_eq_sum (vertexSeries_zero w) none, mul_sum,
      sum_filter]
    refine sum_congr rfl fun U _ => ?_
    split_ifs with hU
    swap
    · rw [mul_zero]
    have hmap : U.val.map (W x) = x ::ₘ (Finset.eraseNone U).val.map v := by
      have hU' : U = insertNone (Finset.eraseNone U) := Finset.ext fun
        | none => by simp [hU]
        | some k => by simp
      generalize Finset.eraseNone U = T at hU' ⊢
      subst hU'
      simp [insertNone, hW, Function.comp_def]
    have hfun : (fun h : ↥Uᶜ => W x h) = fun h : ↥Uᶜ => W (0, 1) h := funext fun h => by
      obtain ⟨_ | k, hk⟩ := h
      · exact absurd hU (mem_compl.1 hk)
      · rfl
    rw [hmap, hfun, hx, hrest, legProduct, Multiset.map_cons, Multiset.prod_cons,
      show (Multiset.map (fun p => -legWeight w p.1 p.2) (univ.val.map v)).prod =
        legProduct w (univ.val.map v) from rfl, map_mul, map_neg, map_neg]
    ring
  refine (IsSeriesContinued.sum (univ.filter fun U : Finset (Option (Fin n)) => none ∈ U)
    fun U _ => (isSeriesContinued_vertexSeries hw hs hirr (S := (Finset.eraseNone U).val.map v)
      (fun p hp => by
        obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hp
        exact hL _ (Multiset.mem_map_of_mem v (mem_univ k))) i).const_mul
      (one_add_pair_ne_zero hw hs i) (rest U)).congr (fun m _ => ?_) fun l _ => ?_ <;>
    simp only [hexp, mul_sum] <;> exact sum_congr rfl fun U _ => by ring

/-- **The assembly**: for generic weights the framed vertex is the Hodge amplitude on all three
legs if it is on the first one. -/
theorem hodgeAmplitude_eq_markingAmplitude_of_firstLeg (hw : ∀ i, w i ≠ 0)
    (hs : w 0 + w 1 + w 2 = 0) (hirr : ∀ i (r : ℚ), w (i + 2) / w i ≠ r)
    (h0 : ∀ L : Multiset (Fin 3 × ℕ), (∀ p ∈ L, p.1 = 0 ∧ 0 < p.2) →
      hodgeAmplitude w L = markingAmplitude (fun i => w (i + 1) / w i) L)
    {L : Multiset (Fin 3 × ℕ)} (hL : ∀ p ∈ L, 0 < p.2) :
    hodgeAmplitude w L = markingAmplitude (fun i => w (i + 1) / w i) L := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  set f : Fin 3 → K := fun i => w (i + 1) / w i with hf
  have hβ : ∀ i : Fin 3, -(1 + f i) = w (i + 2) / w i := fun i => by
    have := hw i
    simp only [hf]
    field_simp
    linear_combination -(sum_weights_eq_zero hs i)
  have hsucc : ∀ i : Fin 2, i.succ = i.castSucc + 1 := fun i => (Fin.coeSucc_eq_succ).symm
  have hnext : ∀ i : Fin 2, f i.succ = nextFraming (-(1 + f i.castSucc)) := fun i => by
    rw [hβ, nextFraming_pair hw hs, hsucc]
    simp only [hf, add_assoc]
    rfl
  have hne : ∀ i : Fin 3, w (i + 2) / w i ≠ 0 := fun i => div_ne_zero (hw _) (hw i)
  ext n
  refine eq_of_isContinued (β := fun i : Fin 2 => -(1 + f i.castSucc))
    (fun i r => by rw [hβ]; exact hirr _ r)
    (c := fun i m => (-1) ^ (m - 1) * (-(1 + f i.castSucc) * (m : K)))
    (d := fun i l => nextFraming (-(1 + f i.castSucc)) * (l : K))
    (A := fun L => (hodgeAmplitude w L).coeff n) (B := fun L => (markingAmplitude f L).coeff n)
    (fun i l hl => ?_) (fun i L' hL' => ?_)
    (fun i L' _ => isContinued_markingAmplitude f (fun i => div_ne_zero (hw _) (hw _))
      (fun i h => ?_) hnext n i L') (fun L' hL' => by simp only [h0 L' hL']) hL
  · rw [hβ]
    exact mul_ne_zero (nextFraming_ne_zero (hne _) (one_add_pair_ne_zero hw hs _))
      (Nat.cast_ne_zero.2 hl.ne')
  · obtain ⟨-, -, h⟩ := isSeriesContinued_hodgeAmplitude hw hs hirr hL' i.castSucc
    simp only [hβ, hsucc]
    refine (h n).congr (fun m _ => ?_) fun l _ => ?_ <;>
      simp only [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  · exact hne i.castSucc (by rw [← hβ]; linear_combination -h)

end TopologicalVertex.HodgeSide
