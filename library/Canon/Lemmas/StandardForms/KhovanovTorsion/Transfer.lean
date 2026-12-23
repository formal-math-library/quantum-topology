/-
Classes of order two in the Khovanov homology of a disjoint union of two codes.
-/
import Canon.Lemmas.Khovanov.DisjointUnionHomology
import Canon.Lemmas.Khovanov.Torsion.MarkedClass

/-!
# Two-torsion of a part passes to a disjoint union

The Khovanov complex of a disjoint union of two codes is, up to signs of the states, the tensor
product of the complexes of the parts.  A pairing modulo four of one part times a class modulo two
of the other part gives a pairing modulo four of the union, and every code has such a class.

## Main results

* `StandardForms.KhovanovTorsion.exists_oddClass`: every code has a class modulo two.
* `StandardForms.KhovanovTorsion.exists_hasTwoTorsionPairing_of_decomposition`: a pairing of one
  part gives a pairing of the union.
-/

namespace StandardForms.KhovanovTorsion

open Diagram KhovanovB Finset

/-- Chains `y`, `w₀` with `d y = 2 w₀` and a weight modulo two that vanishes on boundaries, is `1`
on `y` and `0` on `w₀`: a witness that the complex modulo two is not exact. -/
def HasOddClass (D : PD) : Prop :=
  ∃ (y w₀ : EnhancedState D → ℤ) (g : EnhancedState D → ZMod 2),
    (∀ z, differential ℤ D y z = 2 * w₀ z) ∧
      (∀ x, ∑ z, (incidence D x z : ZMod 2) * g z = 0) ∧
        ∑ z, (y z : ZMod 2) * g z = 1 ∧ ∑ z, (w₀ z : ZMod 2) * g z = 0

/-- Every code has a class modulo two. -/
theorem exists_oddClass (D : PD) : HasOddClass D := by
  classical
  set d := differential (ZMod 2) D with hd
  obtain ⟨y0, hy0, hy0r⟩ := exists_cycle_notMem_range D
  obtain ⟨⟨i, j⟩, hij⟩ : ∃ k : ℤ × ℤ, bidegreePart k.1 k.2 y0 ∉ LinearMap.range d := by
    by_contra hall
    push Not at hall
    apply hy0r
    have hy : y0 = ∑ k ∈ Finset.univ.image fun x : EnhancedState D => (x.height, x.qDegree),
        bidegreePart k.1 k.2 y0 := by
      funext x
      rw [Finset.sum_apply, Finset.sum_eq_single (x.height, x.qDegree)]
      · simp [bidegreePart]
      · intro b _ hb
        have : ¬ (x.height = b.1 ∧ x.qDegree = b.2) := fun hh => hb (Prod.ext hh.1.symm hh.2.symm)
        simp [bidegreePart, this]
      · intro hh
        exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ x)) hh
    rw [hy]
    exact Submodule.sum_mem _ fun k _ => hall k
  simp only at hij
  set y := bidegreePart i j y0 with hy
  have hycyc : d y = 0 := by
    have h := differential_bidegreePart (R := ZMod 2) D.isPlanar (i + 1) j y0
    rw [add_sub_cancel_right, ← hd, hy0] at h
    rw [hy, h]
    funext x
    simp [bidegreePart]
  obtain ⟨φ, hφ1, hφ2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hij inferInstance
  set g : EnhancedState D → ZMod 2 := bidegreePart i j fun z => φ (Pi.single z 1) with hg
  set yz : EnhancedState D → ℤ := fun x => ((y x).val : ℤ) with hyz
  have hcast : ∀ x, ((yz x : ℤ) : ZMod 2) = y x := fun x => by
    rw [hyz, Int.cast_natCast, ZMod.natCast_zmod_val]
  have heven : ∀ t, (2 : ℤ) ∣ differential ℤ D yz t := by
    intro t
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
    have h1 := congrFun hycyc t
    rw [hd, differential_apply, Pi.zero_apply] at h1
    rw [differential_apply, Int.cast_sum, ← h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Int.cast_mul, hcast, Int.cast_id]
  choose w₀ hw₀ using heven
  refine ⟨yz, w₀, g, hw₀, fun x => ?_, ?_, Finset.sum_eq_zero fun z _ => ?_⟩
  · have hφd : φ (d (Pi.single x 1)) = 0 :=
      (Submodule.eq_bot_iff _).1 hφ2 _ ⟨_, LinearMap.mem_range_self d _, rfl⟩
    by_cases hx : x.height = i - 1 ∧ x.qDegree = j
    · rw [← hφd, LinearMap.pi_apply_eq_sum_univ φ (d (Pi.single x 1))]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hdz : d (Pi.single x 1) z = (incidence D x z : ZMod 2) := by
        rw [hd, differential_apply, Finset.sum_eq_single x]
        · simp
        · intro w _ hw; simp [hw]
        · simp
      rw [hdz, smul_eq_mul]
      by_cases hinc : incidence D x z = 0
      · simp [hinc]
      · obtain ⟨h1, h2'⟩ := incidence_ne_zero D.isPlanar hinc
        rw [hg, bidegreePart, if_pos ⟨by omega, by omega⟩]
        congr 2
        funext w
        simp [Pi.single_apply, eq_comm]
    · refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hinc : incidence D x z = 0
      · simp [hinc]
      · obtain ⟨h1, h2'⟩ := incidence_ne_zero D.isPlanar hinc
        rw [hg, bidegreePart, if_neg (fun hz => hx ⟨by omega, by omega⟩), mul_zero]
  · have hval : φ y = ∑ z, y z * φ (Pi.single z 1) := by
      rw [LinearMap.pi_apply_eq_sum_univ φ y]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [smul_eq_mul]
      congr 2
      funext w
      simp [Pi.single_apply, eq_comm]
    refine Eq.trans ?_ ((by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) (φ y) hφ1)
    rw [hval]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hcast]
    by_cases hz : y z = 0
    · simp [hz]
    · rw [hg, bidegreePart, if_pos ((bidegreePart_mem_bracketPiece i j y0) z hz)]
  · by_contra hne
    have hz : z.height = i ∧ z.qDegree = j := by
      by_contra hn
      exact hne (by rw [hg, bidegreePart, if_neg hn, mul_zero])
    have h0 : differential ℤ D yz z = 0 := by
      rw [differential_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hyx : y x = 0
      · simp [hyz, hyx]
      · by_cases hinc : incidence D x z = 0
        · simp [hinc]
        · obtain ⟨h1, -⟩ := incidence_ne_zero D.isPlanar hinc
          have := ((bidegreePart_mem_bracketPiece i j y0) x hyx).1
          omega
    rw [hw₀ z] at h0
    exact hne (by simp [(mul_eq_zero.1 h0).resolve_left two_ne_zero])

variable {D : PD} {Dc : Fin 2 → PD} (E : D.Decomposition Dc)

/-- The two parts of an enhanced state of a disjoint union of two codes. -/
noncomputable def splitEquiv :
    EnhancedState D ≃ EnhancedState (Dc 0) × EnhancedState (Dc 1) :=
  E.enhancedEquiv.trans (piFinTwoEquiv fun i => EnhancedState (Dc i))

/-- The Koszul sign of an enhanced state. -/
def koszul {B : PD} (a : EnhancedState B) : ℤ :=
  (-1) ^ (univ.filter fun r => a.state r = true).card

/-- The differential of a disjoint union, with the signs of the states, is that of the tensor
product. -/
theorem incidence_eq_tensor (x y : EnhancedState D) :
    incidence D x y = E.stateSign x.state * E.stateSign y.state *
      ((if (splitEquiv E x).2 = (splitEquiv E y).2 then
          incidence (Dc 0) (splitEquiv E x).1 (splitEquiv E y).1 else 0) +
        koszul (splitEquiv E x).1 *
          if (splitEquiv E x).1 = (splitEquiv E y).1 then
            incidence (Dc 1) (splitEquiv E x).2 (splitEquiv E y).2 else 0) := by
  classical
  have hterm : ∀ (i : Fin 2) (q : (Dc i).Crossing),
      KhovanovB.edgeSign x.state (E.crossing i q) *
          edgeIncidence mulCoeff comulCoeff D (E.crossing i q) x y =
        E.stateSign x.state * E.stateSign y.state *
          ((∏ j ∈ Finset.Iio i, koszul (E.parts x j)) *
            (KhovanovB.edgeSign (E.parts x i).state q *
              if (∀ j, j ≠ i → E.parts x j = E.parts y j) then
                edgeIncidence mulCoeff comulCoeff (Dc i) q (E.parts x i) (E.parts y i)
              else 0)) := by
    intro i q
    rw [← E.edgeIncidence_eq]
    by_cases hz : edgeIncidence mulCoeff comulCoeff D (E.crossing i q) x y = 0
    · simp [hz]
    · obtain ⟨h1, h2, -, -⟩ := of_not_not fun hn => hz (if_neg hn)
      have h := E.edgeSign_mul_stateSign x.state i q h1
      rw [← h2] at h
      change _ = (∏ j ∈ Finset.Iio i, koszul (E.parts x j)) *
        KhovanovB.edgeSign (E.parts x i).state q at h
      have hu : (E.stateSign x.state * E.stateSign x.state) *
          (E.stateSign y.state * E.stateSign y.state) = 1 := by
        rw [E.stateSign_mul_self, E.stateSign_mul_self, one_mul]
      linear_combination
        (E.stateSign x.state * E.stateSign y.state *
          edgeIncidence mulCoeff comulCoeff D (E.crossing i q) x y) * h -
        (KhovanovB.edgeSign x.state (E.crossing i q) *
          edgeIncidence mulCoeff comulCoeff D (E.crossing i q) x y) * hu
  have hall0 : (∀ j : Fin 2, j ≠ 0 → E.parts x j = E.parts y j) ↔ E.parts x 1 = E.parts y 1 :=
    ⟨fun h => h 1 (by decide), fun h j hj => by
      fin_cases j <;> first | exact absurd rfl hj | exact h⟩
  have hall1 : (∀ j : Fin 2, j ≠ 1 → E.parts x j = E.parts y j) ↔ E.parts x 0 = E.parts y 0 :=
    ⟨fun h => h 0 (by decide), fun h j hj => by
      fin_cases j <;> first | exact absurd rfl hj | exact h⟩
  show cubeIncidence mulCoeff comulCoeff D x y = E.stateSign x.state * E.stateSign y.state *
      ((if E.parts x 1 = E.parts y 1 then
          cubeIncidence mulCoeff comulCoeff (Dc 0) (E.parts x 0) (E.parts y 0) else 0) +
        koszul (E.parts x 0) * if E.parts x 0 = E.parts y 0 then
          cubeIncidence mulCoeff comulCoeff (Dc 1) (E.parts x 1) (E.parts y 1) else 0)
  rw [cubeIncidence, ← (Equiv.ofBijective _ E.bijective).sum_comp, Fintype.sum_sigma,
    Fin.sum_univ_two]
  simp only [Equiv.ofBijective_apply, hterm, ← Finset.mul_sum, hall0, hall1]
  rw [show Finset.Iio (0 : Fin 2) = ∅ by decide, show Finset.Iio (1 : Fin 2) = {0} by decide]
  simp only [Finset.prod_empty, Finset.prod_singleton, one_mul, cubeIncidence]
  rw [mul_add]
  by_cases h1 : E.parts x 1 = E.parts y 1 <;> by_cases h0 : E.parts x 0 = E.parts y 0 <;>
    simp [h1, h0]

/-- The product of two chains, with the signs of the states. -/
noncomputable def box (u : EnhancedState (Dc 0) → ℤ) (v : EnhancedState (Dc 1) → ℤ) :
    EnhancedState D → ℤ :=
  fun x => E.stateSign x.state * (u (splitEquiv E x).1 * v (splitEquiv E x).2)

/-- The differential of a product chain. -/
theorem differential_box (u : EnhancedState (Dc 0) → ℤ) (v : EnhancedState (Dc 1) → ℤ)
    (y : EnhancedState D) :
    differential ℤ D (box E u v) y = box E (differential ℤ (Dc 0) u) v y +
      box E (fun a => koszul a * u a) (differential ℤ (Dc 1) v) y := by
  rw [differential_apply, ← (splitEquiv E).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Int.cast_id, box, incidence_eq_tensor E, Equiv.apply_symm_apply]
  rw [differential_apply, differential_apply]
  simp only [Int.cast_id]
  generalize (splitEquiv E y).1 = a, (splitEquiv E y).2 = b
  have hterm : ∀ (p : EnhancedState (Dc 0)) (q : EnhancedState (Dc 1)),
      E.stateSign ((splitEquiv E).symm (p, q)).state * (u p * v q) *
          (E.stateSign ((splitEquiv E).symm (p, q)).state * E.stateSign y.state *
            ((if q = b then incidence (Dc 0) p a else 0) +
              koszul p * if p = a then incidence (Dc 1) q b else 0)) =
        E.stateSign y.state * ((if q = b then u p * incidence (Dc 0) p a * v q else 0) +
          if p = a then koszul p * u p * (v q * incidence (Dc 1) q b) else 0) := by
    intro p q
    have h := E.stateSign_mul_self ((splitEquiv E).symm (p, q)).state
    generalize E.stateSign ((splitEquiv E).symm (p, q)).state = σ at h
    have key : ∀ X : ℤ, σ * (u p * v q) * (σ * E.stateSign y.state * X) =
        E.stateSign y.state * (u p * v q * X) := fun X => by
      linear_combination (u p * v q * E.stateSign y.state * X) * h
    rw [key, mul_add (u p * v q)]
    split_ifs <;> ring
  simp only [hterm]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  rw [Finset.sum_comm (f := fun p q => if p = a then _ else _)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul, Finset.mul_sum]

/-- The sign of a state is `1` modulo two. -/
theorem stateSign_cast (s : D.State) : ((E.stateSign s : ℤ) : ZMod 2) = 1 := by
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (E.stateSign_mul_self s) with h | h <;>
    rw [h] <;> decide

/-- The Koszul sign is `1` modulo two. -/
theorem koszul_cast {B : PD} (a : EnhancedState B) : ((koszul a : ℤ) : ZMod 2) = 1 := by
  rw [koszul, Int.cast_pow, Int.cast_neg, Int.cast_one, show (-1 : ZMod 2) = 1 by decide, one_pow]

/-- The value of a product weight on a product chain. -/
theorem sum_box_mul (u : EnhancedState (Dc 0) → ℤ) (v : EnhancedState (Dc 1) → ℤ)
    (w : EnhancedState (Dc 0) → ZMod 2) (g : EnhancedState (Dc 1) → ZMod 2) :
    ∑ x, (box E u v x : ZMod 2) * (w (splitEquiv E x).1 * g (splitEquiv E x).2) =
      (∑ a, (u a : ZMod 2) * w a) * ∑ b, (v b : ZMod 2) * g b := by
  rw [← (splitEquiv E).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [box, Equiv.apply_symm_apply, Int.cast_mul, stateSign_cast, one_mul]
  ring

/-- A product of weights that vanish on boundaries vanishes on boundaries. -/
theorem sum_incidence_mul {w : EnhancedState (Dc 0) → ZMod 2}
    {g : EnhancedState (Dc 1) → ZMod 2}
    (hw : ∀ a, ∑ c, (incidence (Dc 0) a c : ZMod 2) * w c = 0)
    (hg : ∀ b, ∑ c, (incidence (Dc 1) b c : ZMod 2) * g c = 0) (x : EnhancedState D) :
    ∑ y, (incidence D x y : ZMod 2) * (w (splitEquiv E y).1 * g (splitEquiv E y).2) = 0 := by
  rw [← (splitEquiv E).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, incidence_eq_tensor E, Int.cast_mul, Int.cast_add,
    stateSign_cast, koszul_cast, one_mul, add_mul, Finset.sum_add_distrib, apply_ite (Int.cast :
      ℤ → ZMod 2), Int.cast_zero, ite_mul, zero_mul]
  rw [Finset.sum_comm (f := fun a b => if (splitEquiv E x).1 = a then _ else _)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, ← mul_assoc, ← Finset.sum_mul, hw,
    zero_mul, zero_add]
  simp only [mul_comm _ (w _), mul_assoc, ← Finset.mul_sum, hg, mul_zero]

/-- A pairing of the first part gives a pairing of the union. -/
theorem exists_hasTwoTorsionPairing_of_fst (E : D.Decomposition Dc)
    (h : ∃ a b, HasTwoTorsionPairing (Dc 0) a b) :
    ∃ a b, HasTwoTorsionPairing D a b := by
  obtain ⟨p, q, h⟩ := h
  obtain ⟨ξ, η, w, hξ, hw, hη⟩ := h.exists_weight
  obtain ⟨y, w₀, g, hy, hg, hgy, hgw⟩ := exists_oddClass (Dc 1)
  refine exists_hasTwoTorsionPairing_of_weight (box E ξ y)
    (fun x => box E η y x + box E (fun a => koszul a * ξ a) w₀ x)
    (fun x => w (splitEquiv E x).1 * g (splitEquiv E x).2) (fun x => ?_)
    (sum_incidence_mul E hw hg) ?_
  · rw [differential_box]
    simp only [box, hξ, hy]
    ring
  · simp only [Int.cast_add, add_mul, Finset.sum_add_distrib, sum_box_mul, hη, hgy, hgw,
      mul_one, mul_zero, add_zero]

/-- A pairing of the second part gives a pairing of the union. -/
theorem exists_hasTwoTorsionPairing_of_snd (E : D.Decomposition Dc)
    (h : ∃ a b, HasTwoTorsionPairing (Dc 1) a b) :
    ∃ a b, HasTwoTorsionPairing D a b := by
  obtain ⟨p, q, h⟩ := h
  obtain ⟨ξ, η, w, hξ, hw, hη⟩ := h.exists_weight
  obtain ⟨y, w₀, g, hy, hg, hgy, hgw⟩ := exists_oddClass (Dc 0)
  refine exists_hasTwoTorsionPairing_of_weight (box E y ξ)
    (fun x => box E w₀ ξ x + box E (fun a => koszul a * y a) η x)
    (fun x => g (splitEquiv E x).1 * w (splitEquiv E x).2) (fun x => ?_)
    (sum_incidence_mul E hg hw) ?_
  · rw [differential_box]
    simp only [box, hξ, hy]
    ring
  · simp only [Int.cast_add, add_mul, Finset.sum_add_distrib, sum_box_mul, Int.cast_mul,
      koszul_cast, one_mul, hη, hgy, hgw, zero_mul, zero_add]

/-- **Two-torsion of a part passes to the disjoint union.** -/
theorem exists_hasTwoTorsionPairing_of_decomposition (E : D.Decomposition Dc) (i : Fin 2)
    (h : ∃ a b, HasTwoTorsionPairing (Dc i) a b) : ∃ a b, HasTwoTorsionPairing D a b := by
  match i with
  | 0 => exact exists_hasTwoTorsionPairing_of_fst E h
  | 1 => exact exists_hasTwoTorsionPairing_of_snd E h

end StandardForms.KhovanovTorsion
