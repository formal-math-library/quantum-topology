/-
The isomorphism between categorified quantum `sl_m` and its presentation in the source.
-/
import Canon.Models.FurtherTheory.FoamCategories.LaudaQueffelecRose
import Canon.Lemmas.FurtherTheory.Bicategory.StrictCompletion
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.ScalarMatrix
import Canon.Lemmas.FurtherTheory.FoamCategories.UnitBubbles
import Canon.Lemmas.Bicategory.PresentedSubst

/-!
# Categorified quantum `sl_m` and its presentation by Lauda, Queffelec and Rose

`FoamCat.Sl2.CategorifiedSl` is built on the 2-category of Khovanov and Lauda: it has no generators
for the dots and crossings on downward strands, and its bubbles of degree zero are signs. Drawing
each generator, with a sign on the cups into `E_i F_i` and on the caps on `F_i E_i`, is an
isomorphism with the 2-category of `FurtherTheory.LaudaQueffelecRose.Relation`.

* `FurtherTheory.LaudaQueffelecRose.PresentedSl`: the 2-category `U_Q(sl_m)` of the source.
* `FurtherTheory.LaudaQueffelecRose.PresentedUdot`: its Karoubi envelope.
* `FurtherTheory.LaudaQueffelecRose.completedFunctor_isIsomorphism`: `CategorifiedSl` is isomorphic
  to the first.
* `FurtherTheory.LaudaQueffelecRose.karoubiFunctor_isIsomorphism`: `UdotSl` is isomorphic to the
  second.
-/

open CategoryTheory KacMoody PresentedBicategory FoamCat.Sl2 Bicategory

noncomputable section

namespace FurtherTheory.LaudaQueffelecRose

open Generator

variable {k : Type} [CommRing k] {m : ℕ}

/-- The generators of `KacMoody.U` for `sl_m`. -/
abbrev UGen (m : ℕ) : Type :=
  Gen (Fin (m - 1)) (Fin (m - 1) → ℤ) (LeftGen (Fin (m - 1)) (Fin (m - 1) → ℤ))

/-- A generator of `KacMoody.U` as a generating diagram of the source. -/
def toGenerator : UGen m → Generator m
  | Sum.inl (i, lam) => upDot i lam
  | Sum.inr (Sum.inl (i, j, lam)) => upCross i j lam
  | Sum.inr (Sum.inr (Sum.inl (i, lam))) => cupFE i lam
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam)))) => capEF i lam
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam))))) => cupEF i lam
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, lam))))) => capFE i lam

variable (k) in
/-- A generator of `KacMoody.U` as a diagram of the source. -/
def draw (g : UGen m) : Diagrams k m := FreeAlgebra.ι k ([], toGenerator g, [])

section Draw

variable (lam : Fin (m - 1) → ℤ) (u v : List (Letter (Fin (m - 1)))) (i j : Fin (m - 1))

/-- A generator between two words is drawn between them. -/
theorem subst_draw_gen (g : (Fin (m - 1) → ℤ) → UGen m) :
    subst (draw k) (gen k (slRoot m) lam u g v) = put lam u (fun μ => toGenerator (g μ)) v := by
  rw [gen, subst_ι, draw, whisk_ι, put]
  simp

/-- The dot is the upward dot. -/
theorem subst_draw_dot :
    subst (draw k) (gen k (slRoot m) lam u (Gen.dot i) v) = put lam u (upDot i) v :=
  subst_draw_gen ..

/-- The crossing is the upward crossing. -/
theorem subst_draw_cross :
    subst (draw k) (gen k (slRoot m) lam u (Gen.cross i j) v) = put lam u (upCross i j) v :=
  subst_draw_gen ..

/-- The unit is the cup into `F_i E_i`. -/
theorem subst_draw_unit :
    subst (draw k) (gen k (slRoot m) lam u (Gen.unit i) v) = put lam u (cupFE i) v :=
  subst_draw_gen ..

/-- The counit is the cap on `E_i F_i`. -/
theorem subst_draw_counit :
    subst (draw k) (gen k (slRoot m) lam u (Gen.counit i) v) = put lam u (capEF i) v :=
  subst_draw_gen ..

/-- The unit of the second duality is the cup into `E_i F_i`. -/
theorem subst_draw_lunit :
    subst (draw k) (gen k (slRoot m) lam u (Gen.lunit i) v) = put lam u (cupEF i) v :=
  subst_draw_gen ..

/-- The counit of the second duality is the cap on `F_i E_i`. -/
theorem subst_draw_lcounit :
    subst (draw k) (gen k (slRoot m) lam u (Gen.lcounit i) v) = put lam u (capFE i) v :=
  subst_draw_gen ..

/-- The first sideways crossing. -/
theorem subst_draw_sigma :
    subst (draw k) (sigma k (slRoot m) lam i j) = sideEF lam i j := by
  simp only [sigma, map_mul, subst_draw_cross, subst_draw_unit, subst_draw_counit, sideEF]

/-- The second sideways crossing. -/
theorem subst_draw_sigma' :
    subst (draw k) (sigma' k (slRoot m) lam i j) = sideFE lam i j := by
  simp only [sigma', map_mul, subst_draw_cross, subst_draw_lunit, subst_draw_lcounit, sideFE]

/-- The clockwise bubbles. -/
theorem subst_draw_bubbleCW (n : ℕ) :
    subst (draw k) (bubbleCW k (slRoot m) lam i n) = clockwise lam i n := by
  simp only [bubbleCW, map_mul, map_pow, subst_draw_lunit, subst_draw_dot, subst_draw_counit,
    clockwise]

/-- The counterclockwise bubbles. -/
theorem subst_draw_bubbleCCW (n : ℕ) :
    subst (draw k) (bubbleCCW k (slRoot m) lam i n) = counterclockwise lam i n := by
  simp only [bubbleCCW, map_mul, map_pow, subst_draw_unit, subst_draw_dot, subst_draw_lcounit,
    counterclockwise]

end Draw

/-- The coefficients of the inverse series. -/
theorem inverse_eq (q : ℕ → Diagrams k m) (n : ℕ) : inverse q n = invSeries k 1 q (n + 1) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [invSeries_one_zero, map_one, inverse]
    · rw [invSeries_succ_self k 1 q n.succ_ne_zero, one_smul, inverse, Finset.sum_fin_eq_sum_range]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha
      rw [dif_pos ha, ih a ha]

/-- The clockwise bubbles with a negative number of dots. -/
theorem subst_draw_cwBubble (lam : Fin (m - 1) → ℤ) (i : Fin (m - 1)) (n : ℕ)
    (hn : lam i - 1 + n < 0) :
    subst (draw k) (cwBubble k (slRoot m) (slCoroot m) (fun _ _ => 1) lam i n) =
      fakeClockwise lam i n := by
  have h : ¬ 0 ≤ slCoroot m i lam - 1 + n := not_le.2 hn
  rw [cwBubble, if_neg h, map_invSeries, fakeClockwise, inverse_eq, Units.val_one]
  congr 1
  funext b
  exact subst_draw_bubbleCCW lam i _

/-- The counterclockwise bubbles with a negative number of dots. -/
theorem subst_draw_ccwBubble (lam : Fin (m - 1) → ℤ) (i : Fin (m - 1)) (n : ℕ)
    (hn : -lam i - 1 + n < 0) :
    subst (draw k) (ccwBubble k (slRoot m) (slCoroot m) (fun _ _ => 1) lam i n) =
      fakeCounterclockwise lam i n := by
  have h : ¬ 0 ≤ -slCoroot m i lam - 1 + n := not_le.2 hn
  rw [ccwBubble, if_neg h, map_invSeries, fakeCounterclockwise, inverse_eq, inv_one, Units.val_one]
  congr 1
  funext b
  exact subst_draw_bubbleCW lam i _

/-- The scalars of the source are those of `slQ`. -/
theorem scalar_eq : (scalar : Fin (m - 1) → Fin (m - 1) → kˣ) = slScalar k m := by
  funext i j
  simp [scalar, slScalar, eq_comm]

/-- The scalars are symmetric at distant nodes. -/
theorem scalar_comm {i j : Fin (m - 1)} (h : ¬Adjacent i j) :
    (scalar i j : kˣ) = scalar j i := by
  have h1 : ¬(j : ℕ) + 1 = i := fun e => h (.inr e.symm)
  have h2 : ¬(i : ℕ) + 1 = j := fun e => h (.inl e.symm)
  rw [scalar, scalar, if_neg h1, if_neg h2]

/-- A generator of `KacMoody.U` is drawn between its words. -/
theorem draw_mem_cells (g : UGen m) :
    draw k g ∈ cells k (act (slRoot m)) weight bottom top (Gen.reg leftReg g) (Gen.dom leftDom g)
      (Gen.cod leftCod g) := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ <;>
    refine ι_mem_cells ⟨rfl, ?_, rfl, rfl⟩ <;>
    simp [toGenerator, weight, bottom, top, wordAct, act, add_right_comm]

variable (k m) in
/-- The relations of the source, as sets. -/
abbrev sourceRel (lam : Fin (m - 1) → ℤ) (x y : List (Letter (Fin (m - 1)))) :
    Set (Diagrams k m) :=
  {ρ | Relation scalar lam x y ρ}

variable (k m) in
/-- The relations in which bubbles of degree zero are identities. -/
abbrev unitRel (lam : Fin (m - 1) → ℤ) (x y : List (Letter (Fin (m - 1)))) :
    Set (PreCell k (Letter (Fin (m - 1))) (UGen m)) :=
  coreRel k (slRoot m) (slQ k m) lam x y ∪
    UnitBubbles.unitRel k (slRoot m) (slCoroot m) (slScalar k m) lam x y

section Mates

variable (lam : Fin (m - 1) → ℤ) (i j : Fin (m - 1))

/-- The mate of a dot through the first cup and cap. -/
def dotMate₁ : PreCell k (Letter (Fin (m - 1))) (UGen m) :=
  gen k (slRoot m) lam [] (Gen.unit i) [F i] * gen k (slRoot m) lam [F i] (Gen.dot i) [F i] *
    gen k (slRoot m) lam [F i] (Gen.counit i) []

/-- The mate of a dot through the second cup and cap. -/
def dotMate₂ : PreCell k (Letter (Fin (m - 1))) (UGen m) :=
  gen k (slRoot m) lam [F i] (Gen.lunit i) [] * gen k (slRoot m) lam [F i] (Gen.dot i) [F i] *
    gen k (slRoot m) lam [] (Gen.lcounit i) [F i]

/-- The mate of a crossing through the first cups and caps. -/
def crossMate₁ : PreCell k (Letter (Fin (m - 1))) (UGen m) :=
  gen k (slRoot m) lam [] (Gen.unit j) [F i, F j] *
    gen k (slRoot m) lam [F j] (Gen.unit i) [E j, F i, F j] *
    gen k (slRoot m) lam [F j, F i] (Gen.cross i j) [F i, F j] *
    gen k (slRoot m) lam [F j, F i, E j] (Gen.counit i) [F j] *
    gen k (slRoot m) lam [F j, F i] (Gen.counit j) []

/-- The mate of a crossing through the second cups and caps. -/
def crossMate₂ : PreCell k (Letter (Fin (m - 1))) (UGen m) :=
  gen k (slRoot m) lam [F i, F j] (Gen.lunit i) [] *
    gen k (slRoot m) lam [F i, F j, E i] (Gen.lunit j) [F i] *
    gen k (slRoot m) lam [F i, F j] (Gen.cross i j) [F j, F i] *
    gen k (slRoot m) lam [F i] (Gen.lcounit j) [E i, F j, F i] *
    gen k (slRoot m) lam [] (Gen.lcounit i) [F j, F i]

/-- The mate of a dot is an endomorphism of `F_i`. -/
theorem dotMate₁_mem_cells : dotMate₁ (k := k) lam i ∈ cells k (act (slRoot m)) (Gen.reg leftReg)
    (Gen.dom leftDom) (Gen.cod leftCod) lam [F i] [F i] :=
  mul_mem_cells (mul_mem_cells (gen_unit_mem_cells lam [] i [F i])
    (gen_dot_mem_cells lam [F i] i [F i])) (gen_counit_mem_cells lam [F i] i [])

/-- The other mate of a dot is an endomorphism of `F_i`. -/
theorem dotMate₂_mem_cells : dotMate₂ (k := k) lam i ∈ cells k (act (slRoot m)) (Gen.reg leftReg)
    (Gen.dom leftDom) (Gen.cod leftCod) lam [F i] [F i] :=
  mul_mem_cells (mul_mem_cells (gen_lunit_mem_cells lam [F i] i [])
    (gen_dot_mem_cells lam [F i] i [F i])) (gen_lcounit_mem_cells lam [] i [F i])

/-- The mate of a crossing goes from `F_i F_j` to `F_j F_i`. -/
theorem crossMate₁_mem_cells : crossMate₁ (k := k) lam i j ∈ cells k (act (slRoot m))
    (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam [F i, F j] [F j, F i] :=
  mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells
    (gen_unit_mem_cells lam [] j [F i, F j]) (gen_unit_mem_cells lam [F j] i [E j, F i, F j]))
    (gen_cross_mem_cells lam [F j, F i] i j [F i, F j]))
    (gen_counit_mem_cells lam [F j, F i, E j] i [F j])) (gen_counit_mem_cells lam [F j, F i] j [])

/-- The other mate of a crossing goes from `F_i F_j` to `F_j F_i`. -/
theorem crossMate₂_mem_cells : crossMate₂ (k := k) lam i j ∈ cells k (act (slRoot m))
    (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam [F i, F j] [F j, F i] :=
  mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells
    (gen_lunit_mem_cells lam [F i, F j] i []) (gen_lunit_mem_cells lam [F i, F j, E i] j [F i]))
    (gen_cross_mem_cells lam [F i, F j] i j [F j, F i]))
    (gen_lcounit_mem_cells lam [F i] j [E i, F j, F i])) (gen_lcounit_mem_cells lam [] i [F j, F i])

/-- The downward dot is the mate of the upward dot. -/
theorem downDot_sub_mem_ideal :
    put lam [] (downDot i) [] - subst (draw k) (dotMate₁ lam i) ∈
      ideal k (act (slRoot m)) weight bottom top (sourceRel k m) lam [F i] [F i] := by
  refine mem_ideal_of_mem ?_ (sub_mem (ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩)
    (subst_mem_cells draw_mem_cells (dotMate₁_mem_cells lam i)))
  simp only [dotMate₁, map_mul, subst_draw_dot, subst_draw_unit, subst_draw_counit]
  exact .cyclicDot₁ i

/-- The downward dot is the other mate of the upward dot. -/
theorem downDot_sub_mem_ideal' :
    put lam [] (downDot i) [] - subst (draw k) (dotMate₂ lam i) ∈
      ideal k (act (slRoot m)) weight bottom top (sourceRel k m) lam [F i] [F i] := by
  refine mem_ideal_of_mem ?_ (sub_mem (ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩)
    (subst_mem_cells draw_mem_cells (dotMate₂_mem_cells lam i)))
  simp only [dotMate₂, map_mul, subst_draw_dot, subst_draw_lunit, subst_draw_lcounit]
  exact .cyclicDot₂ i

/-- The downward crossing is a multiple of the mate of the upward crossing. -/
theorem downCross_sub_mem_ideal :
    put lam [] (downCross i j) [] -
        ((scalar i j)⁻¹ : kˣ).1 • subst (draw k) (crossMate₁ lam i j) ∈
      ideal k (act (slRoot m)) weight bottom top (sourceRel k m) lam [F i, F j] [F j, F i] := by
  refine mem_ideal_of_mem ?_ (sub_mem (ι_mem_cells ⟨rfl, ?_, rfl, rfl⟩) (Submodule.smul_mem _ _
    (subst_mem_cells draw_mem_cells (crossMate₁_mem_cells lam i j))))
  · simp only [crossMate₁, map_mul, subst_draw_cross, subst_draw_unit, subst_draw_counit]
    exact .cyclicCross₁ i j
  · simp [wordAct, act, bottom, top, weight, add_right_comm]

/-- The downward crossing is a multiple of the other mate of the upward crossing. -/
theorem downCross_sub_mem_ideal' :
    put lam [] (downCross i j) [] -
        ((scalar j i)⁻¹ : kˣ).1 • subst (draw k) (crossMate₂ lam i j) ∈
      ideal k (act (slRoot m)) weight bottom top (sourceRel k m) lam [F i, F j] [F j, F i] := by
  refine mem_ideal_of_mem ?_ (sub_mem (ι_mem_cells ⟨rfl, ?_, rfl, rfl⟩) (Submodule.smul_mem _ _
    (subst_mem_cells draw_mem_cells (crossMate₂_mem_cells lam i j))))
  · simp only [crossMate₂, map_mul, subst_draw_cross, subst_draw_lunit, subst_draw_lcounit]
    exact .cyclicCross₂ i j
  · simp [wordAct, act, bottom, top, weight, add_right_comm]

end Mates

/-- Relations of `KacMoody.U`, with bubbles of degree zero equal to the identity, hold in the
source. -/
theorem subst_draw_mem_ideal {lam : Fin (m - 1) → ℤ} {x y : List (Letter (Fin (m - 1)))}
    {ρ : PreCell k (Letter (Fin (m - 1))) (UGen m)} (hρ : ρ ∈ unitRel k m lam x y)
    (hc : ρ ∈ cells k (act (slRoot m)) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
      x y) :
    subst (draw k) ρ ∈ ideal k (act (slRoot m)) weight bottom top (sourceRel k m) lam x y := by
  have hc' := subst_mem_cells draw_mem_cells hc
  have hrel : Relation scalar lam x y (subst (draw k) ρ) → subst (draw k) ρ ∈ ideal k
      (act (slRoot m)) weight bottom top (sourceRel k m) lam x y := fun h => mem_ideal_of_mem h hc'
  have hneg : Relation scalar lam x y (-subst (draw k) ρ) → subst (draw k) ρ ∈ ideal k
      (act (slRoot m)) weight bottom top (sourceRel k m) lam x y := fun h => by
    have := neg_mem (mem_ideal_of_mem (R := sourceRel k m) h (neg_mem hc'))
    rwa [neg_neg] at this
  rcases hρ with (⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, hil, rfl, rfl, rfl⟩ |
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩) | (⟨i, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, rfl, rfl, rfl⟩ |
    ⟨i, n, hn, rfl, rfl, rfl⟩ | ⟨i, n, hn, rfl, rfl, rfl⟩ | ⟨i, n, hn, rfl, rfl, rfl⟩ |
    ⟨i, n, hn, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩)
  · refine hrel ?_
    simp only [map_sub, map_mul, subst_draw_cross, KLRAlgebra.map_evalTwo, map_one, subst_draw_dot]
    by_cases h : Adjacent i j
    · rw [evalTwo_slQ_of_adjacent h.symm, add_comm, ← scalar_eq]
      exact .doubleNear i j h
    rcases eq_or_ne i j with rfl | hij
    · rw [slQ, if_pos rfl, KLRAlgebra.evalTwo_zero, sub_zero]
      exact .nilSquare i
    · rw [evalTwo_slQ_of_not_adjacent hij.symm fun h' => h h'.symm, ← scalar_eq,
        scalar_comm fun h' => h h'.symm]
      exact .doubleFar i j hij h
  · refine hrel ?_
    simp only [map_sub, map_mul, subst_draw_dot, subst_draw_cross]
    exact .slide₁ i j hij
  · refine hrel ?_
    simp only [map_sub, map_mul, subst_draw_dot, subst_draw_cross]
    exact .slide₂ i j hij
  · refine hrel ?_
    simp only [map_sub, map_mul, map_one, subst_draw_dot, subst_draw_cross]
    exact .nilDot₁ i
  · refine hneg ?_
    simp only [map_sub, map_add, map_mul, map_one, subst_draw_dot, subst_draw_cross, neg_add_rev,
      neg_sub]
    rw [neg_add_eq_sub]
    exact .nilDot₂ i
  · refine hrel ?_
    simp only [map_sub, map_mul, subst_draw_cross]
    exact .braid i j l fun h => hil h.1
  · refine hrel ?_
    simp only [map_sub, map_mul, subst_draw_cross, KLRAlgebra.map_divDiff, map_one, subst_draw_dot]
    by_cases h : Adjacent i j
    · rw [divDiff_slQ_of_adjacent h, ← scalar_eq]
      exact .braidNear i j h
    · rw [divDiff_slQ_of_not_adjacent h, sub_zero]
      exact .braid i j i fun h' => h h'.2
  · refine hrel ?_
    simp only [map_sub, map_mul, map_one, subst_draw_unit, subst_draw_counit]
    exact .zigzag₁ i
  · refine hrel ?_
    simp only [map_sub, map_mul, map_one, subst_draw_unit, subst_draw_counit]
    exact .zigzag₂ i
  · refine hrel ?_
    simp only [map_sub, map_mul, map_one, subst_draw_lunit, subst_draw_lcounit]
    exact .zigzag₃ i
  · refine hrel ?_
    simp only [map_sub, map_mul, map_one, subst_draw_lunit, subst_draw_lcounit]
    exact .zigzag₄ i
  · have h := sub_mem (downDot_sub_mem_ideal' (k := k) lam i) (downDot_sub_mem_ideal lam i)
    rw [sub_sub_sub_cancel_left, ← map_sub] at h
    exact h
  · have h := Submodule.smul_mem _ (scalar i j * scalar j i : kˣ).1
      (sub_mem (downCross_sub_mem_ideal' (k := k) lam i j) (downCross_sub_mem_ideal lam i j))
    rw [sub_sub_sub_cancel_left, smul_sub, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
      mul_right_comm, mul_inv_cancel, one_mul, mul_inv_cancel_right, scalar_eq] at h
    rw [map_sub, map_smul, map_smul]
    exact h
  · refine hrel ?_
    rw [subst_draw_bubbleCW]
    exact .clockwiseNeg i n hn
  · refine hrel ?_
    rw [map_sub, map_one, subst_draw_bubbleCW]
    exact .clockwiseZero i n hn
  · refine hrel ?_
    rw [subst_draw_bubbleCCW]
    exact .counterclockwiseNeg i n hn
  · refine hrel ?_
    rw [map_sub, map_one, subst_draw_bubbleCCW]
    exact .counterclockwiseZero i n hn
  · refine hrel ?_
    rw [map_sub, map_mul, AlgHom.commutes, subst_draw_sigma, subst_draw_sigma',
      Algebra.algebraMap_eq_smul_one, ← scalar_eq]
    exact .mixedEF i j hij
  · refine hrel ?_
    rw [map_sub, map_mul, AlgHom.commutes, subst_draw_sigma, subst_draw_sigma',
      Algebra.algebraMap_eq_smul_one, ← scalar_eq]
    exact .mixedFE j i (Ne.symm hij)
  · refine hrel ?_
    rw [map_add, map_mul, map_mul, map_sum, subst_draw_lunit, subst_draw_cross, subst_draw_counit]
    rcases lt_or_ge 0 (lam i) with h | h
    · have e : (1 - slCoroot m i lam).toNat = 0 := by
        change (1 - lam i).toNat = 0
        omega
      rw [e, Finset.sum_range_zero, add_zero]
      exact .rightCurl i h
    · obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat h
      have e : (1 - slCoroot m i lam).toNat = n + 1 := by
        change (1 - lam i).toNat = n + 1
        omega
      have h := Relation.rightCurlFake (k := k) (t := scalar) i n hn
      rw [← Finset.Nat.sum_antidiagonal_swap,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
      rw [e]
      convert h using 2
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [Finset.mem_range] at hf
      rw [map_mul, map_pow, subst_whisk, subst_draw_dot, subst_draw_cwBubble _ _ _ (by omega)]
      rfl
  · refine hrel ?_
    rw [map_sub, map_mul, map_mul, map_sum, subst_draw_unit, subst_draw_cross, subst_draw_lcounit]
    rcases lt_or_ge ((lam + slRoot m i) i) 0 with h | h
    · have e : (slCoroot m i (act (slRoot m) (1, i) lam) + 1).toNat = 0 := by
        rw [act_one]
        change ((lam + slRoot m i) i + 1).toNat = 0
        omega
      rw [e, Finset.sum_range_zero, sub_zero]
      exact .leftCurl i h
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
      have e : (slCoroot m i (act (slRoot m) (1, i) lam) + 1).toNat = n + 1 := by
        rw [act_one]
        change ((lam + slRoot m i) i + 1).toNat = n + 1
        omega
      have h := Relation.leftCurlFake (k := k) (t := scalar) i n hn
      rw [← Finset.Nat.sum_antidiagonal_swap,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
      rw [e]
      convert h using 2
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [Finset.mem_range] at hf
      rw [map_mul, map_pow, subst_whisk, subst_draw_dot, act_one,
        subst_draw_ccwBubble _ _ _ (by omega)]
      rfl
  · refine hrel ?_
    rw [map_sub, map_add, map_one, map_mul, subst_draw_sigma, subst_draw_sigma', map_sum]
    rcases lt_or_ge 0 (lam i) with h | h
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, lam i = n + 1 := ⟨(lam i - 1).toNat, by omega⟩
      have e : (slCoroot m i lam).toNat = n + 1 := by
        change (lam i).toNat = n + 1
        omega
      have h := Relation.splitEFPos (k := k) (t := scalar) i n hn
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
      rw [e]
      convert h using 2
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [Finset.mem_range] at hf
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum,
        show n + 1 - f = (n - f).succ by omega]
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [Finset.mem_range] at hg
      simp only [map_mul, map_pow, subst_draw_dot, subst_draw_counit, subst_draw_lunit]
      rw [subst_draw_ccwBubble _ _ _ (by omega)]
      rfl
    · have e : (slCoroot m i lam).toNat = 0 := by
        change (lam i).toNat = 0
        omega
      rw [e, Finset.sum_range_zero, sub_zero]
      exact .splitEF i h
  · refine hrel ?_
    rw [map_sub, map_add, map_one, map_mul, subst_draw_sigma, subst_draw_sigma', map_sum]
    rcases lt_or_ge (lam i) 0 with h | h
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, lam i = -(n + 1) := ⟨(-lam i - 1).toNat, by omega⟩
      have e : (-slCoroot m i lam).toNat = n + 1 := by
        change (-lam i).toNat = n + 1
        omega
      have h := Relation.splitFENeg (k := k) (t := scalar) i n hn
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
      rw [e]
      convert h using 2
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [Finset.mem_range] at hf
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum,
        show n + 1 - f = (n - f).succ by omega]
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [Finset.mem_range] at hg
      simp only [map_mul, map_pow, subst_draw_dot, subst_draw_unit, subst_draw_lcounit]
      rw [subst_draw_cwBubble _ _ _ (by omega)]
      rfl
    · have e : (-slCoroot m i lam).toNat = 0 := by
        change (-lam i).toNat = 0
        omega
      rw [e, Finset.sum_range_zero, sub_zero]
      exact .splitFE i h

variable (k) in
/-- A generating diagram of the source as a diagram of `KacMoody.U`. -/
def undraw : Generator m → PreCell k (Letter (Fin (m - 1))) (UGen m)
  | upDot i lam => gen k (slRoot m) lam [] (Gen.dot i) []
  | downDot i lam => dotMate₁ lam i
  | upCross i j lam => gen k (slRoot m) lam [] (Gen.cross i j) []
  | downCross i j lam => ((scalar i j)⁻¹ : kˣ).1 • crossMate₁ lam i j
  | cupFE i lam => gen k (slRoot m) lam [] (Gen.unit i) []
  | cupEF i lam => gen k (slRoot m) lam [] (Gen.lunit i) []
  | capFE i lam => gen k (slRoot m) lam [] (Gen.lcounit i) []
  | capEF i lam => gen k (slRoot m) lam [] (Gen.counit i) []

/-- A generating diagram of the source is written between its words. -/
theorem undraw_mem_cells (g : Generator m) :
    undraw k g ∈ cells k (act (slRoot m)) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      g.weight g.bottom g.top := by
  cases g with
  | upDot i lam => exact gen_dot_mem_cells lam [] i []
  | downDot i lam => exact dotMate₁_mem_cells lam i
  | upCross i j lam => exact gen_cross_mem_cells lam [] i j []
  | downCross i j lam => exact Submodule.smul_mem _ _ (crossMate₁_mem_cells lam i j)
  | cupFE i lam => exact gen_unit_mem_cells lam [] i []
  | cupEF i lam => exact gen_lunit_mem_cells lam [] i []
  | capFE i lam => exact gen_lcounit_mem_cells lam [] i []
  | capEF i lam => exact gen_counit_mem_cells lam [] i []

/-- The downward dot is written as a mate. -/
theorem subst_undraw_downDot (lam : Fin (m - 1) → ℤ) (i : Fin (m - 1)) :
    subst (undraw k) (put lam [] (downDot i) []) = dotMate₁ lam i := by
  rw [put, subst_ι]
  exact whisk_nil ..

/-- The downward crossing is written as a multiple of a mate. -/
theorem subst_undraw_downCross (lam : Fin (m - 1) → ℤ) (i j : Fin (m - 1)) :
    subst (undraw k) (put lam [] (downCross i j) []) =
      ((scalar i j)⁻¹ : kˣ).1 • crossMate₁ lam i j := by
  rw [put, subst_ι]
  exact whisk_nil ..

/-- A generator of `KacMoody.U` is recovered from its drawing. -/
theorem subst_undraw_draw (g : UGen m) :
    subst (undraw k) (draw k g) = FreeAlgebra.ι k ([], g, []) := by
  rw [draw, subst_ι]
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ <;>
    exact whisk_nil ..

/-- Diagrams of `KacMoody.U` are recovered from their drawings. -/
theorem subst_undraw_subst_draw (ρ : PreCell k (Letter (Fin (m - 1))) (UGen m)) :
    subst (undraw k) (subst (draw k) ρ) = ρ := by
  refine DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun l => ?_) :
    (subst (undraw k)).comp (subst (draw k)) = AlgHom.id k _) ρ
  show subst (undraw k) (subst (draw k) (FreeAlgebra.ι k l)) = FreeAlgebra.ι k l
  rw [subst_ι, subst_whisk, subst_undraw_draw, whisk_ι]
  simp

/-- A relation of the source is, up to sign, the drawing of a relation of `KacMoody.U`, or says that
a downward dot or crossing is a mate of the upward one. -/
theorem Relation.exists_eq {lam : Fin (m - 1) → ℤ} {x y : List (Letter (Fin (m - 1)))}
    {ρ : Diagrams k m} (hρ : Relation scalar lam x y ρ) :
    (∃ ρ' ∈ unitRel k m lam x y, ρ = subst (draw k) ρ' ∨ ρ = -subst (draw k) ρ') ∨
      (∃ i, x = [F i] ∧ y = [F i] ∧
        (ρ = put lam [] (downDot i) [] - subst (draw k) (dotMate₁ lam i) ∨
          ρ = put lam [] (downDot i) [] - subst (draw k) (dotMate₂ lam i))) ∨
      ∃ i j, x = [F i, F j] ∧ y = [F j, F i] ∧
        (ρ = put lam [] (downCross i j) [] -
            ((scalar i j)⁻¹ : kˣ).1 • subst (draw k) (crossMate₁ lam i j) ∨
          ρ = put lam [] (downCross i j) [] -
            ((scalar j i)⁻¹ : kˣ).1 • subst (draw k) (crossMate₂ lam i j)) := by
  cases hρ with
  | zigzag₁ i =>
    refine .inl ⟨_, .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩)))))))),
      .inl ?_⟩
    simp only [map_sub, map_mul, map_one, subst_draw_unit, subst_draw_counit]
  | zigzag₂ i =>
    refine .inl ⟨_, .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨i, rfl, rfl, rfl⟩)))))))),
      .inl ?_⟩
    simp only [map_sub, map_mul, map_one, subst_draw_unit, subst_draw_counit]
  | zigzag₃ i =>
    refine .inl ⟨_, .inr (.inl ⟨i, rfl, rfl, rfl⟩), .inl ?_⟩
    simp only [map_sub, map_mul, map_one, subst_draw_lunit, subst_draw_lcounit]
  | zigzag₄ i =>
    refine .inl ⟨_, .inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩)), .inl ?_⟩
    simp only [map_sub, map_mul, map_one, subst_draw_lunit, subst_draw_lcounit]
  | cyclicDot₁ i =>
    refine .inr (.inl ⟨i, rfl, rfl, .inl ?_⟩)
    simp only [dotMate₁, map_mul, subst_draw_dot, subst_draw_unit, subst_draw_counit]
  | cyclicDot₂ i =>
    refine .inr (.inl ⟨i, rfl, rfl, .inr ?_⟩)
    simp only [dotMate₂, map_mul, subst_draw_dot, subst_draw_lunit, subst_draw_lcounit]
  | cyclicCross₁ i j =>
    refine .inr (.inr ⟨i, j, rfl, rfl, .inl ?_⟩)
    simp only [crossMate₁, map_mul, subst_draw_cross, subst_draw_unit, subst_draw_counit]
  | cyclicCross₂ i j =>
    refine .inr (.inr ⟨i, j, rfl, rfl, .inr ?_⟩)
    simp only [crossMate₂, map_mul, subst_draw_cross, subst_draw_lunit, subst_draw_lcounit]
  | nilSquare i =>
    refine .inl ⟨_, .inl (.inl ⟨i, i, rfl, rfl, rfl⟩), .inl ?_⟩
    rw [slQ, if_pos rfl, KLRAlgebra.evalTwo_zero, sub_zero, map_mul, subst_draw_cross]
  | nilDot₁ i =>
    refine .inl ⟨_, .inl (.inr (.inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩)))), .inl ?_⟩
    simp only [map_sub, map_mul, map_one, subst_draw_dot, subst_draw_cross]
  | nilDot₂ i =>
    refine .inl ⟨_, .inl (.inr (.inr (.inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩))))), .inr ?_⟩
    simp only [map_sub, map_add, map_mul, map_one, subst_draw_dot, subst_draw_cross]
    abel
  | doubleFar i j hij h =>
    refine .inl ⟨_, .inl (.inl ⟨i, j, rfl, rfl, rfl⟩), .inl ?_⟩
    rw [evalTwo_slQ_of_not_adjacent hij.symm fun h' => h h'.symm, ← scalar_eq, scalar_comm h]
    simp only [map_sub, map_smul, map_one, map_mul, subst_draw_cross]
  | doubleNear i j h =>
    refine .inl ⟨_, .inl (.inl ⟨i, j, rfl, rfl, rfl⟩), .inl ?_⟩
    rw [evalTwo_slQ_of_adjacent h.symm, ← scalar_eq, add_comm]
    simp only [map_sub, map_add, map_smul, map_mul, subst_draw_cross, subst_draw_dot]
  | slide₁ i j hij =>
    refine .inl ⟨_, .inl (.inr (.inl ⟨i, j, hij, rfl, rfl, rfl⟩)), .inl ?_⟩
    simp only [map_sub, map_mul, subst_draw_dot, subst_draw_cross]
  | slide₂ i j hij =>
    refine .inl ⟨_, .inl (.inr (.inr (.inl ⟨i, j, hij, rfl, rfl, rfl⟩))), .inl ?_⟩
    simp only [map_sub, map_mul, subst_draw_dot, subst_draw_cross]
  | braid i j l h =>
    rcases eq_or_ne i l with rfl | hil
    · refine .inl ⟨_, .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, j, rfl, rfl, rfl⟩))))))),
        .inl ?_⟩
      rw [divDiff_slQ_of_not_adjacent fun h' => h ⟨rfl, h'⟩, sub_zero]
      simp only [map_sub, map_mul, subst_draw_cross]
    · refine .inl ⟨_, .inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, j, l, hil, rfl, rfl, rfl⟩)))))),
        .inl ?_⟩
      simp only [map_sub, map_mul, subst_draw_cross]
  | braidNear i j h =>
    refine .inl ⟨_, .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, j, rfl, rfl, rfl⟩))))))),
      .inl ?_⟩
    rw [divDiff_slQ_of_adjacent h, ← scalar_eq]
    simp only [map_sub, map_smul, map_one, map_mul, subst_draw_cross]
  | mixedEF i j hij =>
    refine .inl ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, j, hij, rfl, rfl, rfl⟩))))))))), .inl ?_⟩
    rw [map_sub, map_mul, AlgHom.commutes, subst_draw_sigma, subst_draw_sigma',
      Algebra.algebraMap_eq_smul_one, ← scalar_eq]
  | mixedFE i j hij =>
    refine .inl ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨j, i, hij.symm, rfl, rfl, rfl⟩)))))))))), .inl ?_⟩
    rw [map_sub, map_mul, AlgHom.commutes, subst_draw_sigma, subst_draw_sigma',
      Algebra.algebraMap_eq_smul_one, ← scalar_eq]
  | clockwiseNeg i n h =>
    exact .inl ⟨_, .inr (.inr (.inr (.inr (.inr (.inl ⟨i, n, h, rfl, rfl, rfl⟩))))),
      .inl (subst_draw_bubbleCW lam i n).symm⟩
  | clockwiseZero i n h =>
    exact .inl ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, n, h, rfl, rfl, rfl⟩)))))),
      .inl (by rw [map_sub, map_one, subst_draw_bubbleCW])⟩
  | counterclockwiseNeg i n h =>
    exact .inl ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, n, h, rfl, rfl, rfl⟩))))))),
      .inl (subst_draw_bubbleCCW lam i n).symm⟩
  | counterclockwiseZero i n h =>
    exact .inl ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, n, h, rfl, rfl, rfl⟩)))))))), .inl (by rw [map_sub, map_one, subst_draw_bubbleCCW])⟩
  | rightCurl i h =>
    refine .inl ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, rfl, rfl, rfl⟩))))))))))), .inl ?_⟩
    have e : (1 - slCoroot m i lam).toNat = 0 := by
      change (1 - lam i).toNat = 0
      omega
    rw [e, Finset.sum_range_zero, add_zero, map_mul, map_mul, subst_draw_lunit, subst_draw_cross,
      subst_draw_counit]
  | rightCurlFake i n h =>
    refine .inl ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, rfl, rfl, rfl⟩))))))))))), .inl ?_⟩
    have e : (1 - slCoroot m i lam).toNat = n + 1 := by
      change (1 - lam i).toNat = n + 1
      omega
    rw [e, map_add, map_mul, map_mul, map_sum, subst_draw_lunit, subst_draw_cross,
      subst_draw_counit, ← Finset.Nat.sum_antidiagonal_swap,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    congr 1
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [Finset.mem_range] at hf
    rw [map_mul, map_pow, subst_whisk, subst_draw_dot, subst_draw_cwBubble _ _ _ (by omega)]
    rfl
  | leftCurl i h =>
    refine .inl ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, rfl, rfl, rfl⟩)))))))))))), .inl ?_⟩
    have e : (slCoroot m i (act (slRoot m) (1, i) lam) + 1).toNat = 0 := by
      rw [act_one]
      change ((lam + slRoot m i) i + 1).toNat = 0
      omega
    rw [e, Finset.sum_range_zero, sub_zero, map_mul, map_mul, subst_draw_unit, subst_draw_cross,
      subst_draw_lcounit]
  | leftCurlFake i n h =>
    refine .inl ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, rfl, rfl, rfl⟩)))))))))))), .inl ?_⟩
    have e : (slCoroot m i (act (slRoot m) (1, i) lam) + 1).toNat = n + 1 := by
      rw [act_one]
      change ((lam + slRoot m i) i + 1).toNat = n + 1
      omega
    rw [e, map_sub, map_mul, map_mul, map_sum, subst_draw_unit, subst_draw_cross,
      subst_draw_lcounit, ← Finset.Nat.sum_antidiagonal_swap,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    congr 1
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [Finset.mem_range] at hf
    rw [map_mul, map_pow, subst_whisk, subst_draw_dot, act_one,
      subst_draw_ccwBubble _ _ _ (by omega)]
    rfl
  | splitEF i h =>
    refine .inl ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl ⟨i, rfl, rfl, rfl⟩))))))))))))), .inl ?_⟩
    have e : (slCoroot m i lam).toNat = 0 := by
      change (lam i).toNat = 0
      omega
    rw [e, Finset.sum_range_zero, sub_zero, map_add, map_one, map_mul, subst_draw_sigma,
      subst_draw_sigma']
  | splitFE i h =>
    refine .inl ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr ⟨i, rfl, rfl, rfl⟩))))))))))))), .inl ?_⟩
    have e : (-slCoroot m i lam).toNat = 0 := by
      change (-lam i).toNat = 0
      omega
    rw [e, Finset.sum_range_zero, sub_zero, map_add, map_one, map_mul, subst_draw_sigma,
      subst_draw_sigma']
  | splitEFPos i n h =>
    refine .inl ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl ⟨i, rfl, rfl, rfl⟩))))))))))))), .inl ?_⟩
    have e : (slCoroot m i lam).toNat = n + 1 := by
      change (lam i).toNat = n + 1
      omega
    rw [e, map_sub, map_add, map_one, map_mul, map_sum, subst_draw_sigma, subst_draw_sigma',
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    congr 1
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [Finset.mem_range] at hf
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum,
      show n + 1 - f = (n - f).succ by omega]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [Finset.mem_range] at hg
    simp only [map_mul, map_pow, subst_draw_dot, subst_draw_counit, subst_draw_lunit]
    rw [subst_draw_ccwBubble _ _ _ (by omega)]
    rfl
  | splitFENeg i n h =>
    refine .inl ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr ⟨i, rfl, rfl, rfl⟩))))))))))))), .inl ?_⟩
    have e : (-slCoroot m i lam).toNat = n + 1 := by
      change (-lam i).toNat = n + 1
      omega
    rw [e, map_sub, map_add, map_one, map_mul, map_sum, subst_draw_sigma, subst_draw_sigma',
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    congr 1
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [Finset.mem_range] at hf
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum,
      show n + 1 - f = (n - f).succ by omega]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [Finset.mem_range] at hg
    simp only [map_mul, map_pow, subst_draw_dot, subst_draw_unit, subst_draw_lcounit]
    rw [subst_draw_cwBubble _ _ _ (by omega)]
    rfl

/-- Relations of the source hold in `KacMoody.U`, with bubbles of degree zero equal to the
identity. -/
theorem subst_undraw_mem_ideal {lam : Fin (m - 1) → ℤ} {x y : List (Letter (Fin (m - 1)))}
    {ρ : Diagrams k m} (hρ : Relation scalar lam x y ρ)
    (hc : ρ ∈ cells k (act (slRoot m)) weight bottom top lam x y) :
    subst (undraw k) ρ ∈ ideal k (act (slRoot m)) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) (unitRel k m) lam x y := by
  have hc' := subst_mem_cells undraw_mem_cells hc
  rcases hρ.exists_eq with ⟨ρ', hρ', rfl | rfl⟩ | ⟨i, rfl, rfl, rfl | rfl⟩ |
    ⟨i, j, rfl, rfl, rfl | rfl⟩
  · rw [subst_undraw_subst_draw] at hc' ⊢
    exact mem_ideal_of_mem hρ' hc'
  · rw [map_neg, subst_undraw_subst_draw] at hc' ⊢
    exact neg_mem (mem_ideal_of_mem hρ' (neg_mem_iff.1 hc'))
  · rw [map_sub, subst_undraw_subst_draw, subst_undraw_downDot, sub_self]
    exact zero_mem _
  · rw [map_sub, subst_undraw_subst_draw, subst_undraw_downDot] at hc' ⊢
    exact mem_ideal_of_mem (.inr (.inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩)))) hc'
  · rw [map_sub, map_smul, subst_undraw_subst_draw, subst_undraw_downCross, sub_self]
    exact zero_mem _
  · have h : (slScalar k m j i).1 • crossMate₁ lam i j - (slScalar k m i j).1 • crossMate₂ lam i j ∈
        ideal k (act (slRoot m)) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
          (unitRel k m) lam [F i, F j] [F j, F i] :=
      mem_ideal_of_mem (.inr (.inr (.inr (.inr (.inl ⟨i, j, rfl, rfl, rfl⟩)))))
        (sub_mem (Submodule.smul_mem _ _ (crossMate₁_mem_cells lam i j))
          (Submodule.smul_mem _ _ (crossMate₂_mem_cells lam i j)))
    have h' := Submodule.smul_mem _ ((scalar i j)⁻¹ * (scalar j i)⁻¹ : kˣ).1 h
    rw [← scalar_eq, smul_sub, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
      inv_mul_cancel_right, mul_right_comm, inv_mul_cancel, one_mul] at h'
    rw [map_sub, map_smul, subst_undraw_subst_draw, subst_undraw_downCross]
    exact h'

section Homogeneous

variable (m) in
/-- The degrees of the generators of `KacMoody.U`. -/
abbrev uDegree : UGen m → ℤ :=
  Gen.deg (QuantumGroup.glCartan m) (slCoroot m) (leftDeg (QuantumGroup.glCartan m) (slCoroot m))

/-- A generator has the degree of its drawing. -/
theorem degree_toGenerator (g : UGen m) : (toGenerator g).degree = uDegree m g := by
  have hd : ∀ a, (QuantumGroup.glCartan m).d a = 1 := fun _ => rfl
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ <;>
    simp [toGenerator, degree, uDegree, Gen.deg, leftDeg, hd, slRoot, slCoroot]

/-- The drawing of a generator is homogeneous. -/
theorem draw_mem_homogeneousPart (g : UGen m) :
    draw k g ∈ PreCell.homogeneousPart k degree (uDegree m g) := by
  rw [← degree_toGenerator]
  exact ι_mem_homogeneousPart ([], toGenerator g, [])

/-- The degree of a mate of a dot. -/
theorem dotMate_mem_homogeneousPart (lam : Fin (m - 1) → ℤ) (i : Fin (m - 1)) :
    dotMate₁ (k := k) lam i ∈ PreCell.homogeneousPart k (uDegree m) 2 ∧
      dotMate₂ (k := k) lam i ∈ PreCell.homogeneousPart k (uDegree m) 2 := by
  have hd : ∀ a, ((QuantumGroup.glCartan m).d a : ℤ) = 1 := fun _ => rfl
  have hα : ∀ i j, slCoroot m i (slRoot m j) = (QuantumGroup.glCartan m).cartan i j :=
    fun _ _ => rfl
  constructor
  · refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (gen_unit_mem_homogeneousPart _ _ _ lam [] i [F i])
      (gen_dot_mem_homogeneousPart _ _ _ lam [F i] i [F i]))
      (gen_counit_mem_homogeneousPart _ _ _ lam [F i] i [])) ?_
    simp only [wordAct_cons, wordAct_nil, coroot_act hα, (QuantumGroup.glCartan m).cartan_diag, hd,
      Units.val_neg, Units.val_one]
    ring
  · refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (gen_lunit_mem_homogeneousPart lam [F i] i [])
      (gen_dot_mem_homogeneousPart _ _ _ lam [F i] i [F i]))
      (gen_lcounit_mem_homogeneousPart lam [] i [F i])) ?_
    simp only [wordAct_cons, wordAct_nil, coroot_act hα, (QuantumGroup.glCartan m).cartan_diag, hd,
      Units.val_neg, Units.val_one]
    ring

/-- The degree of a mate of a crossing. -/
theorem crossMate_mem_homogeneousPart (lam : Fin (m - 1) → ℤ) (i j : Fin (m - 1)) :
    crossMate₁ (k := k) lam i j ∈ PreCell.homogeneousPart k (uDegree m) (-slRoot m j i) ∧
      crossMate₂ (k := k) lam i j ∈ PreCell.homogeneousPart k (uDegree m) (-slRoot m j i) := by
  have hd : ∀ a, ((QuantumGroup.glCartan m).d a : ℤ) = 1 := fun _ => rfl
  have hα : ∀ i j, slCoroot m i (slRoot m j) = (QuantumGroup.glCartan m).cartan i j :=
    fun _ _ => rfl
  have hs : (QuantumGroup.glCartan m).cartan i j = (QuantumGroup.glCartan m).cartan j i := by
    simpa [hd] using (QuantumGroup.glCartan m).symm i j
  have hr : slRoot m j i = (QuantumGroup.glCartan m).cartan i j := rfl
  constructor
  · refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (gen_unit_mem_homogeneousPart _ _ _ lam [] j [F i, F j])
      (gen_unit_mem_homogeneousPart _ _ _ lam [F j] i [E j, F i, F j]))
      (gen_cross_mem_homogeneousPart _ _ _ lam [F j, F i] i j [F i, F j]))
      (gen_counit_mem_homogeneousPart _ _ _ lam [F j, F i, E j] i [F j]))
      (gen_counit_mem_homogeneousPart _ _ _ lam [F j, F i] j [])) ?_
    simp only [wordAct_cons, wordAct_nil, coroot_act hα, (QuantumGroup.glCartan m).cartan_diag, hd,
      Units.val_neg, Units.val_one, hr, hs]
    ring
  · refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (gen_lunit_mem_homogeneousPart lam [F i, F j] i [])
      (gen_lunit_mem_homogeneousPart lam [F i, F j, E i] j [F i]))
      (gen_cross_mem_homogeneousPart _ _ _ lam [F i, F j] i j [F j, F i]))
      (gen_lcounit_mem_homogeneousPart lam [F i] j [E i, F j, F i]))
      (gen_lcounit_mem_homogeneousPart lam [] i [F j, F i])) ?_
    simp only [wordAct_cons, wordAct_nil, coroot_act hα, (QuantumGroup.glCartan m).cartan_diag, hd,
      Units.val_neg, Units.val_one, hr, hs]
    ring

end Homogeneous

variable (k) in
/-- The sign by which a generator is multiplied. -/
abbrev sign (g : UGen m) : kˣ := UnitBubbles.scale (slBubble k m) g

variable (k) in
/-- A generator of `SlDiagrams` as a diagram of the source. -/
def toDiagrams (g : UGen m) : Diagrams k m := (sign k g : k) • draw k g

variable (k) in
/-- A generating diagram of the source as a diagram of `SlDiagrams`. -/
def ofDiagrams (g : Generator m) : PreCell k (Letter (Fin (m - 1))) (UGen m) :=
  rescale (fun g => (sign k g)⁻¹) (undraw k g)

/-- Going to the source multiplies by the signs and draws. -/
theorem subst_toDiagrams (ρ : PreCell k (Letter (Fin (m - 1))) (UGen m)) :
    subst (toDiagrams k) ρ = subst (draw k) (rescale (sign k) ρ) := by
  refine DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun l => ?_) :
    subst (toDiagrams k) = (subst (draw k)).comp (rescale (sign k))) ρ
  simp [toDiagrams]

/-- Coming back from the source divides by the signs. -/
theorem subst_ofDiagrams (ρ : Diagrams k m) :
    subst (ofDiagrams k) ρ = rescale (fun g => (sign k g)⁻¹) (subst (undraw k) ρ) := by
  refine DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun l => ?_) :
    subst (ofDiagrams k) = (rescale fun g => (sign k g)⁻¹).comp (subst (undraw k))) ρ
  simp [ofDiagrams, rescale_whisk]

/-- A generator goes to a diagram between its words. -/
theorem toDiagrams_mem_cells (g : UGen m) :
    toDiagrams k g ∈ cells k (act (slRoot m)) weight bottom top (Gen.reg leftReg g)
      (Gen.dom leftDom g) (Gen.cod leftCod g) :=
  Submodule.smul_mem _ _ (draw_mem_cells g)

/-- A generating diagram of the source comes from a diagram between its words. -/
theorem ofDiagrams_mem_cells (g : Generator m) :
    ofDiagrams k g ∈ cells k (act (slRoot m)) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) g.weight g.bottom g.top :=
  rescale_mem_cells _ (undraw_mem_cells g)

/-- The scalar of a node with itself is `1`. -/
theorem slScalar_self (i : Fin (m - 1)) : slScalar k m i i = 1 := by simp [slScalar]

variable (k m) in
/-- The relations of `SlDiagrams`. -/
abbrev slRel (lam : Fin (m - 1) → ℤ) (x y : List (Letter (Fin (m - 1)))) :
    Set (PreCell k (Letter (Fin (m - 1))) (UGen m)) :=
  coreRel k (slRoot m) (slQ k m) lam x y ∪
    extendedRel k (slRoot m) (slCoroot m) (slBubble k m) lam x y

/-- The signs turn the relations of `SlDiagrams` into those with bubbles of degree zero equal to the
identity. -/
theorem rescaling_sign : Rescaling (sign k) (slRel k m) (unitRel k m) :=
  UnitBubbles.rescaling_scale slScalar_self slBubble_add_slRoot

/-- The inverse signs turn them back. -/
theorem rescaling_sign_inv : Rescaling (fun g => (sign k g)⁻¹) (unitRel k m) (slRel k m) :=
  UnitBubbles.rescaling_scale_inv slScalar_self slBubble_add_slRoot

/-- The relations of `SlDiagrams` hold in the source. -/
theorem subst_toDiagrams_mem_ideal (lam : Fin (m - 1) → ℤ) (x y : List (Letter (Fin (m - 1))))
    (ρ : PreCell k (Letter (Fin (m - 1))) (UGen m)) (hρ : ρ ∈ slRel k m lam x y)
    (hc : ρ ∈ cells k (act (slRoot m)) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
      x y) :
    subst (toDiagrams k) ρ ∈
      ideal k (act (slRoot m)) weight bottom top (sourceRel k m) lam x y := by
  obtain ⟨u, ρ', hρ', e⟩ := rescaling_sign lam x y ρ hρ
  have hc' : ρ' ∈ cells k (act (slRoot m)) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      lam x y := by
    have := Submodule.smul_mem _ ((u⁻¹ : kˣ) : k) (rescale_mem_cells (sign k) hc)
    rwa [e, smul_smul, Units.inv_mul, one_smul] at this
  rw [subst_toDiagrams, e, map_smul]
  exact Submodule.smul_mem _ _ (subst_draw_mem_ideal hρ' hc')

/-- The relations of the source hold in `SlDiagrams`. -/
theorem subst_ofDiagrams_mem_ideal (lam : Fin (m - 1) → ℤ) (x y : List (Letter (Fin (m - 1))))
    (ρ : Diagrams k m) (hρ : ρ ∈ sourceRel k m lam x y)
    (hc : ρ ∈ cells k (act (slRoot m)) weight bottom top lam x y) :
    subst (ofDiagrams k) ρ ∈ ideal k (act (slRoot m)) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) (slRel k m) lam x y := by
  rw [subst_ofDiagrams]
  exact rescaling_sign_inv.rescale_mem_ideal (subst_undraw_mem_ideal hρ hc)

/-- A generator is recovered from its image. -/
theorem subst_ofDiagrams_toDiagrams (g : UGen m) :
    subst (ofDiagrams k) (toDiagrams k g) = FreeAlgebra.ι k ([], g, []) := by
  rw [subst_ofDiagrams, toDiagrams, map_smul, subst_undraw_draw, map_smul, rescale_ι, smul_smul,
    Units.mul_inv, one_smul]

/-- A generating diagram of the source is recovered up to relations. -/
theorem subst_toDiagrams_ofDiagrams_sub_mem_ideal (g : Generator m) :
    subst (toDiagrams k) (ofDiagrams k g) - FreeAlgebra.ι k ([], g, []) ∈
      ideal k (act (slRoot m)) weight bottom top (sourceRel k m) g.weight g.bottom g.top := by
  have e : subst (toDiagrams k) (ofDiagrams k g) = subst (draw k) (undraw k g) := by
    rw [subst_toDiagrams, ofDiagrams]
    have := rescale_inv_rescale (fun g => (sign k g)⁻¹) (undraw k g)
    simp only [inv_inv] at this
    rw [this]
  rw [e]
  cases g with
  | upDot i lam =>
    rw [undraw, subst_draw_dot, put, wordAct_nil, sub_self]
    exact zero_mem _
  | downDot i lam =>
    rw [← neg_sub]
    exact neg_mem (downDot_sub_mem_ideal lam i)
  | upCross i j lam =>
    rw [undraw, subst_draw_cross, put, wordAct_nil, sub_self]
    exact zero_mem _
  | downCross i j lam =>
    rw [← neg_sub, undraw, map_smul]
    exact neg_mem (downCross_sub_mem_ideal lam i j)
  | cupFE i lam =>
    rw [undraw, subst_draw_unit, put, wordAct_nil, sub_self]
    exact zero_mem _
  | cupEF i lam =>
    rw [undraw, subst_draw_lunit, put, wordAct_nil, sub_self]
    exact zero_mem _
  | capFE i lam =>
    rw [undraw, subst_draw_lcounit, put, wordAct_nil, sub_self]
    exact zero_mem _
  | capEF i lam =>
    rw [undraw, subst_draw_counit, put, wordAct_nil, sub_self]
    exact zero_mem _

variable (k m) in
/-- The 2-functor from `SlDiagrams` to the diagrams of the source. -/
def diagramFunctor : StrictPseudofunctor (SlDiagrams k m) (DiagramCategory k m) :=
  substFunctor (toDiagrams k) toDiagrams_mem_cells subst_toDiagrams_mem_ideal

/-- The diagrams of `SlDiagrams` and those of the source form isomorphic 2-categories. -/
theorem diagramFunctor_isIsomorphism : (diagramFunctor k m).IsIsomorphism :=
  substFunctor_isIsomorphism _ _ _ (ofDiagrams k) ofDiagrams_mem_cells subst_ofDiagrams_mem_ideal
    (fun g => by
      rw [subst_ofDiagrams_toDiagrams, sub_self]
      exact zero_mem _)
    subst_toDiagrams_ofDiagrams_sub_mem_ideal

/-- The relations of `SlDiagrams` are homogeneous. -/
theorem slRel_homogeneous (lam : Fin (m - 1) → ℤ) (x y : List (Letter (Fin (m - 1))))
    (ρ : PreCell k (Letter (Fin (m - 1))) (UGen m)) (hρ : ρ ∈ slRel k m lam x y) :
    ∃ n, ρ ∈ PreCell.homogeneousPart k (uDegree m) n := by
  rcases hρ with h | h
  · exact coreRel_homogeneous (leftDeg _ _) (fun _ _ => rfl)
      (isHomogeneous_of_isWeightedHomogeneous _ slQ_isWeightedHomogeneous)
      (fun i => by simp [slQ]) lam x y h
  · exact extendedRel_homogeneous (fun _ _ => rfl) _ lam x y h

/-- Relations with bubbles of degree zero equal to the identity are homogeneous. -/
theorem unitRel_homogeneous {lam : Fin (m - 1) → ℤ} {x y : List (Letter (Fin (m - 1)))}
    {ρ : PreCell k (Letter (Fin (m - 1))) (UGen m)} (hρ : ρ ∈ unitRel k m lam x y) :
    ∃ n, ρ ∈ PreCell.homogeneousPart k (uDegree m) n := by
  obtain ⟨u, ρ', hρ', e⟩ := rescaling_sign_inv lam x y ρ hρ
  obtain ⟨n, hn⟩ := slRel_homogeneous lam x y ρ' hρ'
  refine ⟨n, ?_⟩
  have e' := congrArg (rescale fun g => ((sign k g)⁻¹)⁻¹) e
  rw [rescale_inv_rescale] at e'
  rw [e', map_smul]
  exact Submodule.smul_mem _ _ (Rescaling.rescale_mem_homogeneousPart hn)

/-- The relations of the source are homogeneous. -/
theorem Relation.homogeneous {lam : Fin (m - 1) → ℤ} {x y : List (Letter (Fin (m - 1)))}
    {ρ : Diagrams k m} (hρ : Relation scalar lam x y ρ) :
    ∃ n, ρ ∈ PreCell.homogeneousPart k degree n := by
  have hs : ∀ {ρ' : PreCell k (Letter (Fin (m - 1))) (UGen m)} {n : ℤ},
      ρ' ∈ PreCell.homogeneousPart k (uDegree m) n →
        subst (draw k) ρ' ∈ PreCell.homogeneousPart k degree n :=
    fun h => subst_mem_homogeneousPart draw_mem_homogeneousPart h
  rcases hρ.exists_eq with ⟨ρ', hρ', rfl | rfl⟩ | ⟨i, rfl, rfl, rfl | rfl⟩ |
    ⟨i, j, rfl, rfl, rfl | rfl⟩
  · obtain ⟨n, hn⟩ := unitRel_homogeneous hρ'
    exact ⟨n, hs hn⟩
  · obtain ⟨n, hn⟩ := unitRel_homogeneous hρ'
    exact ⟨n, neg_mem (hs hn)⟩
  · exact ⟨2, sub_mem (ι_mem_homogeneousPart ([], downDot i _, []))
      (hs (dotMate_mem_homogeneousPart lam i).1)⟩
  · exact ⟨2, sub_mem (ι_mem_homogeneousPart ([], downDot i _, []))
      (hs (dotMate_mem_homogeneousPart lam i).2)⟩
  · exact ⟨-slRoot m j i, sub_mem (ι_mem_homogeneousPart ([], downCross i j _, []))
      (Submodule.smul_mem _ _ (hs (crossMate_mem_homogeneousPart lam i j).1))⟩
  · exact ⟨-slRoot m j i, sub_mem (ι_mem_homogeneousPart ([], downCross i j _, []))
      (Submodule.smul_mem _ _ (hs (crossMate_mem_homogeneousPart lam i j).2))⟩

/-- The grading of the diagrams of the source by degree. -/
instance : Bicategory.Grading (DiagramCategory k m) :=
  PresentedBicategory.grading degree fun _ _ _ _ hρ _ => hρ.homogeneous

variable (k m)

/-- `U_Q(sl_m)` as the source presents it. -/
abbrev PresentedSl : Bundled.{0} (FoamCat.LinearTwoCategoryStr k) :=
  ⟨FormalSums (Shifted (DiagramCategory k m)),
    Shifted.instBicategoryFormalSums (DiagramCategory k m),
    Shifted.instPreadditiveFormalSumsHom (DiagramCategory k m),
    Shifted.formalSumsHomLinear k (DiagramCategory k m) fun r _ hx => Submodule.smul_mem _ r hx,
    Shifted.formalSums_bicategoryLinear (fun r _ hx => Submodule.smul_mem _ r hx)
      (fun f _ _ r η => Hom₂.whisker_smul [] f.1 f.2 rfl rfl r η)
      (fun r η g => Hom₂.whisker_smul g.1 [] rfl (List.append_nil _) (List.append_nil _) r η)⟩

/-- The Karoubi envelope of `U_Q(sl_m)` as the source presents it. -/
abbrev PresentedUdot : Bundled.{0} (FoamCat.LinearTwoCategoryStr k) :=
  ⟨LocalIdempotentCompletion (PresentedSl k m), inferInstance, inferInstance,
    fun a b => @LocalIdempotentCompletion.homLinear _ _ k _ _ (PresentedSl k m).str.linear a b,
    @bicategoryLinear_localIdempotentCompletion k _ (PresentedSl k m) _ _
      (PresentedSl k m).str.linear (PresentedSl k m).str.bicategoryLinear⟩

variable {k m}

/-- The 2-functor preserves degrees. -/
theorem diagramFunctor_map₂_mem_deg {a b : SlDiagrams k m} {f g : a ⟶ b} {n : ℤ} {η : f ⟶ g}
    (hη : η ∈ Grading.deg f g n) : (diagramFunctor k m).map₂ η ∈
      Grading.deg ((diagramFunctor k m).map f) ((diagramFunctor k m).map g) n :=
  substFunctor_map₂_mem_deg _ _ _ (fun lam x y ρ hρ _ => slRel_homogeneous lam x y ρ hρ)
    (fun _ _ _ _ hρ _ => Relation.homogeneous hρ)
    (fun g => Submodule.smul_mem _ _ (draw_mem_homogeneousPart g)) hη

/-- The 2-functor is `k`-linear. -/
theorem diagramFunctor_map₂_smul_add {a b : SlDiagrams k m} {f g : a ⟶ b} (r : k) (η θ : f ⟶ g) :
    (diagramFunctor k m).map₂ (r • η + θ) =
      r • (diagramFunctor k m).map₂ η + (diagramFunctor k m).map₂ θ :=
  substFunctor_map₂_smul_add _ _ _ r η θ

/-- The 2-functor is additive. -/
theorem diagramFunctor_map₂_add {a b : SlDiagrams k m} {f g : a ⟶ b} (η θ : f ⟶ g) :
    (diagramFunctor k m).map₂ (η + θ) =
      (diagramFunctor k m).map₂ η + (diagramFunctor k m).map₂ θ := by
  simpa using diagramFunctor_map₂_smul_add 1 η θ

variable (k m) in
/-- The 2-functor on shifted words. -/
def shiftedFunctor :
    StrictPseudofunctor (Shifted (SlDiagrams k m)) (Shifted (DiagramCategory k m)) :=
  strictShifted (F := diagramFunctor k m) diagramFunctor_map₂_mem_deg

/-- The 2-functor on shifted words is additive. -/
theorem shiftedFunctor_map₂_add {a b : Shifted (SlDiagrams k m)} {f g : a ⟶ b} (η θ : f ⟶ g) :
    (shiftedFunctor k m).map₂ (η + θ) =
      (shiftedFunctor k m).map₂ η + (shiftedFunctor k m).map₂ θ :=
  Subtype.ext (diagramFunctor_map₂_add η.1 θ.1)

variable (k m) in
/-- The 2-functor on formal sums of shifted words. -/
def completedFunctor : StrictPseudofunctor (CategorifiedSl k m) (PresentedSl k m) :=
  strictFormalSums (F := shiftedFunctor k m) shiftedFunctor_map₂_add

/-- `CategorifiedSl` is isomorphic to the 2-category of the source. -/
theorem completedFunctor_isIsomorphism : (completedFunctor k m).IsIsomorphism :=
  isIsomorphism_strictFormalSums _ (isIsomorphism_strictShifted _ diagramFunctor_isIsomorphism
    diagramFunctor_map₂_add)

/-- The scalars on the 2-morphisms of `CategorifiedSl`. -/
instance (a b : CategorifiedSl k m) : Linear k (a ⟶ b) := (CategorifiedSl k m).str.linear a b

/-- The scalars on the 2-morphisms of `PresentedSl`. -/
instance (a b : PresentedSl k m) : Linear k (a ⟶ b) := (PresentedSl k m).str.linear a b

/-- The scalars on the 2-morphisms of `PresentedUdot`. -/
instance (a b : PresentedUdot k m) : Linear k (a ⟶ b) := (PresentedUdot k m).str.linear a b

/-- The isomorphism is `k`-linear. -/
theorem completedFunctor_map₂_smul_add {a b : CategorifiedSl k m} {f g : a ⟶ b} (r : k)
    (η θ : f ⟶ g) : (completedFunctor k m).map₂ (r • η + θ) =
      r • (completedFunctor k m).map₂ η + (completedFunctor k m).map₂ θ :=
  funext fun i => funext fun j => Subtype.ext (diagramFunctor_map₂_smul_add r (η i j).1 (θ i j).1)

variable (k m) in
/-- The 2-functor on the Karoubi envelopes. -/
def karoubiFunctor : StrictPseudofunctor (UdotSl k m) (PresentedUdot k m) :=
  strictKaroubi (completedFunctor k m)

/-- `UdotSl` is isomorphic to the Karoubi envelope of the source. -/
theorem karoubiFunctor_isIsomorphism : (karoubiFunctor k m).IsIsomorphism :=
  isIsomorphism_strictKaroubi completedFunctor_isIsomorphism

/-- The isomorphism of Karoubi envelopes is `k`-linear. -/
theorem karoubiFunctor_map₂_smul_add {a b : UdotSl k m} {f g : a ⟶ b} (r : k) (η θ : f ⟶ g) :
    (karoubiFunctor k m).map₂ (r • η + θ) =
      r • (karoubiFunctor k m).map₂ η + (karoubiFunctor k m).map₂ θ :=
  Idempotents.Karoubi.Hom.ext (completedFunctor_map₂_smul_add r η.f θ.f)

end FurtherTheory.LaudaQueffelecRose
