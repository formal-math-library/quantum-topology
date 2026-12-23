/-
The value of a cup, a positive crossing and a cap of two red strands of weight `1`.
-/
import Canon.Lemmas.FoamCategories.Webster.CrossingFinite
import Canon.Lemmas.FurtherNotions.Webster.FreeEnd
import Canon.Lemmas.FurtherNotions.Webster.MiddleLine
import Canon.Models.FurtherTheory.Webster.OneBlack.Dimension

/-!
# A cup, a crossing and a cap

The ends of a cup of weight `1` cross, and a cap closes them. The crossing keeps the cup up to a
shift: its value has one line, between the red strands. The cap makes two lines of it, which lie two
homological degrees apart.

## Main results

* `FurtherNotions.Webster.exists_isFreeEnd_lastCrossing`: the crossing with the black strand on the
  right of both red ones is a free end of its bimodule.
* `FurtherNotions.Webster.finrank_cohomology_crossing`: the value of the crossing at the cup.
* `FurtherNotions.Webster.finrank_cohomology_cup_crossing_cap`: the value of the three together.
-/

universe u v

open CategoryTheory MulOpposite Limits

noncomputable section

namespace FurtherNotions.Webster

open FurtherTheory.Webster FoamCat.Webster

section TwoStep

open KhovanovStudies.WebsterCapValue (TwoStep)

variable {k : Type v} {A : Type u} [Field k] [Ring A] [Algebra k A] (T : TwoStep k A) {V : Type u}
  [AddCommGroup V] [Module A V]

/-- The multiples of an element between the red strands that the crossing to the right kills stay
between them. -/
theorem f_smul_smul_eq_zero {g : V} (hg : T.e • g = g) (ha : T.a • g = 0) (y : A) :
    T.f • y • g = 0 := by
  obtain ⟨α, β, γ, δ, ε, rfl⟩ := T.spans y
  have hb : T.b • g = 0 := by rw [← hg, ← mul_smul, ← T.b_f, mul_assoc, T.f_e, mul_zero, zero_smul]
  have hf : T.f • g = 0 := by rw [← hg, ← mul_smul, T.f_e, zero_smul]
  have hs : ∀ (r : k) (z : A), z • g = 0 → (r • z) • g = 0 := fun r z hz => by
    rw [← one_mul z, ← smul_mul_assoc, mul_smul, hz, smul_zero]
  rw [add_smul, add_smul, add_smul, add_smul, hs β _ ha, hs γ _ hb, hs δ _ hf,
    hs ε _ (by rw [mul_smul, hb, smul_zero]), add_zero, add_zero, add_zero, add_zero, ← mul_smul,
    mul_smul_comm, T.f_e, smul_zero, zero_smul]

end TwoStep

section Crossing

open KLR KLR.CupCap QuantumGroup KLR.WStendhalDiagram
open KLR.StendhalTriple (onePos pos_onePos)
open KLR.TensorProductAlgebra (lamSum)
open KhovanovStudies.WebsterCapValue (twoStep lamSum_fundamentalEnds)
open KhovanovStudies.WebsterDiagram (exists_eq_of_mul_f exists_eq_of_mul_e endsPos endsTwoStep
  cupValue exists_cupTensor_generator)

variable {I k : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) [NeZero D] [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (i : I)

/-- The crossing of two red strands of weight `1` with the black strand on their right. -/
abbrev lastCrossing : BraidingBimodule Q (fundamentalEnds (I := I)) (crossingPerm (0 : Fin (2 - 1)))
    ({i} : Multiset I) :=
  bareCrossing Q fundamentalEnds i (0 : Fin (2 - 1)) 2

omit [Fintype I] [DecidableEq I] in
/-- The diagrams that the algebra makes of it. -/
theorem isDiagram_lastCrossing :
    IsDiagram 2 2 0 (lastCrossing Q i) ∧ IsDiagram 1 2 0 ((twoStep Q i).b • lastCrossing Q i) ∧
      IsDiagram 2 2 1 (((twoStep Q i).a * (twoStep Q i).b) • lastCrossing Q i) := by
  obtain ⟨-, h1, h2⟩ := lamSum_fundamentalEnds i
  have h := isDiagram_bareCrossing (Q := Q) (lam := fundamentalEnds) (i := i) (0 : Fin (2 - 1))
    (p := 2) (by norm_num)
  have hb := h.word_smul le_rfl (show 1 ≤ 2 by norm_num) 0
  have ha := hb.word_smul (show 1 ≤ 2 by norm_num) (le_refl 2) 0
  rw [h1, h2] at hb ha
  refine ⟨h, hb, ?_⟩
  rw [BraidingBimodule.top_mul_smul]
  exact ha

omit [Fintype I] [DecidableEq I] in
/-- The coefficients of the elements that the algebra makes of it. -/
theorem coefficient_smul_lastCrossing (γ δ ε : k) (p q n : ℕ) :
    coefficient Q fundamentalEnds (crossingPerm (0 : Fin (2 - 1))) i p q n
        ((γ • (twoStep Q i).b + δ • (twoStep Q i).f + ε • ((twoStep Q i).a * (twoStep Q i).b)) •
          lastCrossing Q i) =
      if p = 1 ∧ q = 2 ∧ n = 0 then γ else if p = 2 ∧ q = 2 ∧ n = 0 then δ else
        if p = 2 ∧ q = 2 ∧ n = 1 then ε else 0 := by
  obtain ⟨h0, h1, h2⟩ := lamSum_fundamentalEnds i
  obtain ⟨g0, g1, g2⟩ := isDiagram_lastCrossing Q i
  have hf : (twoStep Q i).f • lastCrossing Q i = lastCrossing Q i :=
    (g0.idem_smul le_rfl le_rfl).trans (if_pos rfl)
  have hs (r : k) (y : BraidingBimodule Q (fundamentalEnds (I := I))
      (crossingPerm (0 : Fin (2 - 1))) ({i} : Multiset I)) :
      coefficient Q fundamentalEnds (crossingPerm (0 : Fin (2 - 1))) i p q n (r • y) =
        r * coefficient Q fundamentalEnds (crossingPerm (0 : Fin (2 - 1))) i p q n y :=
    map_smul (coefficient Q fundamentalEnds (crossingPerm (0 : Fin (2 - 1))) i p q n) r y
  have e1 : (1 = p ∧ 2 = q ∧ 0 = n ∧ n < lamSum (fundamentalEnds (I := I)) i p) ↔
      p = 1 ∧ q = 2 ∧ n = 0 :=
    ⟨fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm⟩, fun ⟨hp, hq, hn⟩ =>
      ⟨hp.symm, hq.symm, hn.symm, by rw [hp, hn, h1]; norm_num⟩⟩
  have e2 : (2 = p ∧ 2 = q ∧ 0 = n ∧ n < lamSum (fundamentalEnds (I := I)) i p) ↔
      p = 2 ∧ q = 2 ∧ n = 0 :=
    ⟨fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm⟩, fun ⟨hp, hq, hn⟩ =>
      ⟨hp.symm, hq.symm, hn.symm, by rw [hp, hn, h2]; norm_num⟩⟩
  have e3 : (2 = p ∧ 2 = q ∧ 1 = n ∧ n < lamSum (fundamentalEnds (I := I)) i p) ↔
      p = 2 ∧ q = 2 ∧ n = 1 :=
    ⟨fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm⟩, fun ⟨hp, hq, hn⟩ =>
      ⟨hp.symm, hq.symm, hn.symm, by rw [hp, hn, h2]; norm_num⟩⟩
  rw [add_smul, add_smul, top_smul_assoc, top_smul_assoc, top_smul_assoc, hf, map_add, map_add,
    hs, hs, hs, g0.coefficient_eq le_rfl le_rfl, g1.coefficient_eq (by norm_num) le_rfl,
    g2.coefficient_eq le_rfl le_rfl]
  simp only [e1, e2, e3]
  split_ifs <;> first | omega | simp

/-- It is a free end. -/
theorem exists_isFreeEnd_lastCrossing :
    ∃ ξ, IsFreeEnd (P := crossingBimodule C D Q (fundamentalEnds (I := I)) (0 : Fin (2 - 1)) {i})
      (TensorProductAlgebra.idem Q fundamentalEnds (onePos fundamentalEnds i 2))
      (TensorProductAlgebra.idem Q _ (onePos _ i 2)) (lastCrossing Q i) ξ := by
  obtain ⟨g0, g1, g2⟩ := isDiagram_lastCrossing Q i
  refine exists_isFreeEnd (TensorProductAlgebra.idem_mul_idem Q _ _)
    (TensorProductAlgebra.idem_mul_idem Q _ _) ((g0.idem_smul le_rfl le_rfl).trans (if_pos rfl))
    ((g0.op_idem_smul le_rfl le_rfl).trans (if_pos rfl)) (fun y hy h => ?_) fun p hp => ?_
  · obtain ⟨γ, δ, ε, rfl⟩ := exists_eq_of_mul_f (twoStep Q i) hy
    have hc (p q n : ℕ) := (coefficient_smul_lastCrossing Q i γ δ ε p q n).symm.trans
      ((congrArg _ h).trans (map_zero _))
    have h1 : γ = 0 := (if_pos (by norm_num)).symm.trans (hc 1 2 0)
    have h2 : δ = 0 := by simpa using hc 2 2 0
    have h3 : ε = 0 := by simpa using hc 2 2 1
    rw [h1, h2, h3, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
  · let c (p' q n : ℕ) := coefficient Q fundamentalEnds (crossingPerm (0 : Fin (2 - 1))) i p' q n p
    refine ⟨c 1 2 0 • (twoStep Q i).b + c 2 2 0 • (twoStep Q i).f +
      c 2 2 1 • ((twoStep Q i).a * (twoStep Q i).b), (hasBasis Q _ _ i).ext fun p' q n => ?_⟩
    refine (coefficient_smul_lastCrossing Q i _ _ _ p' q n).trans ?_
    obtain ⟨h0, h1, h2⟩ := lamSum_fundamentalEnds i
    split_ifs with k1 k2 k3
    · obtain ⟨rfl, rfl, rfl⟩ := k1
      rfl
    · obtain ⟨rfl, rfl, rfl⟩ := k2
      rfl
    · obtain ⟨rfl, rfl, rfl⟩ := k3
      rfl
    by_cases hq : q = 2
    · by_cases hp' : p' ≤ 2
      · refine (coefficient_eq_zero_of_le ?_ _).symm
        interval_cases p'
        · rw [h0]
          exact Nat.zero_le n
        · rw [h1]
          omega
        · rw [h2]
          omega
      · rw [coefficient, dif_neg fun h => hp' h.1]
        rfl
    · have h3 := coefficient_op_idem (Q := Q) (lam := fundamentalEnds) (i := i)
        (w := crossingPerm (0 : Fin (2 - 1))) (le_refl 2) p' q n p
      rw [if_neg hq] at h3
      exact h3.symm.trans (congrArg _ hp)

omit [Fintype I] [NeZero D] in
/-- The value of the cup has nothing to the right of both red strands. -/
theorem isZero_cohomology_cup_last (a t p j : ℤ) :
    IsZero ((cohomology C Q D (fundamentalEnds (I := I)) (endsPos C i 2) p j).obj
      ((scaledQuasiIso C Q D _ _).Q.obj (fundamentalComplex C D i Q a t))) := by
  by_cases hp : p + t = 0
  swap
  · exact isZero_cohomology_shift_fundamental C D i Q a t p j hp _
  have := finite_cupBimodule C D Q [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0
  rw [isZero_cohomology_iff_of_d_eq_zero C D Q _ (fundamentalComplex_d C D i Q a t),
    fundamentalComplex_X, show (emptyUnit C D Q (fundamentalEnds (I := I))).obj.X (p + t) =
      TensorProductAlgebra.regularZero (form C D) (symmetrizer C D) Q
        (fundamentalEnds ∘ gapSkip (0 : Fin 1)) from if_pos hp, ModuleCat.isZero_iff_subsingleton]
  obtain ⟨g, -, hg, -, hag, hspan⟩ := exists_cupTensor_generator C D Q i
  let T := endsTwoStep C Q i
  have key : ∀ n : (cupValue C D Q i).obj, T.f • n = n → n = 0 := fun n hn => by
    obtain ⟨y, rfl⟩ := hspan n
    exact hn.symm.trans (f_smul_smul_eq_zero T hg hag y)
  exact ⟨fun x y => Subtype.ext ((key x.1 x.2.2).trans (key y.1 y.2.2).symm)⟩

end Crossing

section Middle

open KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple (onePos pos_onePos)
open KLR.TensorProductAlgebra (lamSum)
open KLRAlgebra (lo hi)
open KhovanovStudies.WebsterDiagram
open KhovanovStudies.WebsterCapValue (lamSum_fundamentalEnds)
open FloerLinks.Webster (bimoduleCorner projObj)

variable {I k : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) [NeZero D] [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (i : I)

/-- The labels of two red strands of weight `1` after they have crossed. -/
abbrev crossedEnds : Fin 2 → I → ℕ := fundamentalEnds ∘ ⇑(crossingPerm (0 : Fin (2 - 1)))⁻¹

/-- The degree of the crossing of two red strands of weight `1` with a black strand that enters
between them from the right. -/
abbrev lineDegree : ℤ :=
  D * C.d i - redPair C D (fundamentalEnds (I := I)) (lo (0 : Fin (2 - 1))) (hi (0 : Fin (2 - 1)))

/-- The bimodule of the crossing has one line that ends between the red strands, and it begins on
their right. -/
theorem finrank_corner_middle {n : ℕ} (hn : n = 1 ∨ n = 2) (j : ℤ) :
    Module.finrank k (bimoduleCorner (crossingBimodule C D Q (fundamentalEnds (I := I))
        (0 : Fin (2 - 1)) ({i} : Multiset I)) (onePos fundamentalEnds i n)
          (onePos crossedEnds i 1) j) = if n = 2 ∧ j = lineDegree C D i then 1 else 0 := by
  obtain ⟨h0, h1, h2⟩ := lamSum_fundamentalEnds i
  have hc : lamSum (crossedEnds (I := I)) i 1 = 1 := by
    rw [TensorProductAlgebra.lamSum_succ _ _ (show 0 < 2 by norm_num),
      TensorProductAlgebra.lamSum_zero]
    rfl
  have hn2 : n ≤ 2 := by omega
  rw [finrank_bimoduleCorner_unitDegree, pos_onePos hn2, pos_onePos (by norm_num)]
  rcases hn with rfl | rfl
  · have hw : crossedWeight (fundamentalEnds (I := I)) (crossingPerm (0 : Fin (2 - 1))) i 1 1 =
        1 := by
      rw [crossedWeight, Fin.sum_univ_two]
      rfl
    rw [h1, hw]
    simp
  · have hw : crossedWeight (fundamentalEnds (I := I)) (crossingPerm (0 : Fin (2 - 1))) i 2 1 =
        1 := by
      rw [crossedWeight, Fin.sum_univ_two]
      rfl
    have hu : unitDegree C D (fundamentalEnds (I := I)) i (0 : Fin (2 - 1)) 2 1 1 =
        lineDegree C D i := by
      rw [unitDegree, h2, hc]
      push_cast
      ring
    rw [h2, hw, show Finset.Ico 1 2 = {1} from rfl, Finset.filter_singleton, hu]
    by_cases h : lineDegree C D i = j
    · rw [if_pos h, if_pos ⟨rfl, h.symm⟩, Finset.card_singleton]
    · rw [if_neg h, if_neg fun h' => h h'.2.symm, Finset.card_empty]

/-- The bimodule of the crossing, on the blocks with one black strand. -/
abbrev endsCrossing := crossingBimodule C D Q (fundamentalEnds (I := I)) (0 : Fin (2 - 1))
  ({i} : Multiset I)

/-- **Crossing the ends of the cup** leaves one line between the red strands, in homological
degree `0`. -/
theorem finrank_cohomology_crossing
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q (fundamentalEnds (I := I))
      ({i} : Multiset I)) (endsCrossing C D Q i).carrier)]
    {R : Cplx C Q D (fundamentalEnds (I := I)) ({i} : Multiset I)}
    (hR0 : R.obj.X 0 = (gradingShift C Q D _ _ 0).obj (projObj C Q D (onePos fundamentalEnds i 1)))
    (hR1 : R.obj.X (-1) = (gradingShift C Q D _ _ (D * C.d i)).obj
      (projObj C Q D (onePos fundamentalEnds i 2)))
    (hR2 : R.obj.X (-2) = (gradingShift C Q D _ _ (D * C.d i + D * C.d i)).obj
      (projObj C Q D (onePos fundamentalEnds i 1)))
    (hRz : ∀ p, p ≠ -2 → p ≠ -1 → p ≠ 0 → IsZero (R.obj.X p)) (p j : ℤ) :
    Module.finrank k ((cohomology C Q D _ (onePos crossedEnds i 1) p j).obj
      ((scaledQuasiIso C Q D _ _).Q.obj ((termwise (tensorWith (endsCrossing C D Q i))
        (isDegreeBounded_tensorWith C Q D _)).obj
          ((shiftComplex C Q D _ _ (D * C.d i) (-1)).obj R)))) =
      if p = 0 ∧ j = lineDegree C D i then 1 else 0 := by
  let P := endsCrossing C D Q i
  let s := onePos (crossedEnds (I := I)) i 1
  let Y := (termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P)).obj
    ((shiftComplex C Q D _ _ (D * C.d i) (-1)).obj R)
  have hval : ∀ (q q' c : ℤ) (n : ℕ), n = 1 ∨ n = 2 → q + -1 = q' →
      R.obj.X q' = (gradingShift C Q D _ _ c).obj (projObj C Q D (onePos fundamentalEnds i n)) →
      Module.finrank k ((piece C Q D _ s j).obj (Y.obj.X q)) =
        if n = 2 ∧ j + D * C.d i - c = lineDegree C D i then 1 else 0 := fun q q' c n hn hq hX => by
    subst hq
    refine ((congrArg (fun M => Module.finrank k ((piece C Q D _ s j).obj ((tensorWith P).obj
      ((gradingShift C Q D _ _ (-(D * C.d i : ℤ))).obj M)))) hX).trans
      ((finrank_piece_tensorWith_gradingShift P s (-(D * C.d i : ℤ)) j _).trans
      ((finrank_piece_tensorWith_gradingShift P s c (j - -(D * C.d i : ℤ)) _).trans
      ((FloerLinks.Webster.finrank_piece_tensorWith_projObj P (onePos fundamentalEnds i n) s
        _).trans (finrank_corner_middle C D Q i hn _))))).trans ?_
    rw [sub_neg_eq_add]
  have hzero : ∀ q : ℤ, q ≠ 0 → IsZero ((piece C Q D _ s j).obj (Y.obj.X q)) := by
    intro q hq
    have : Module.Finite k ((piece C Q D _ s j).obj (Y.obj.X q)) :=
      FloerLinks.Webster.finite_pieceSubspace s j _
    by_cases hq1 : q = 1
    · have h := hval q 0 _ 1 (Or.inl rfl) (by omega) hR0
      rw [if_neg (by simp)] at h
      exact ModuleCat.isZero_iff_subsingleton.2 ((Module.finrank_zero_iff (R := k)).1 h)
    by_cases hq2 : q = -1
    · have h := hval q (-2) _ 1 (Or.inl rfl) (by omega) hR2
      rw [if_neg (by simp)] at h
      exact ModuleCat.isZero_iff_subsingleton.2 ((Module.finrank_zero_iff (R := k)).1 h)
    · exact (piece C Q D _ s j).map_isZero ((tensorWith P).map_isZero
        ((gradingShift C Q D _ _ (-(D * C.d i : ℤ))).map_isZero
          (hRz (q + -1) (by omega) (by omega) (by omega))))
  have hd : ∀ q b, (((piece C Q D _ s j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      Y.obj).d q b = 0 := fun q b => by
    by_cases hqb : q + 1 = b
    · by_cases h : q = 0
      · exact (hzero b (by omega)).eq_of_tgt _ _
      · exact (hzero q h).eq_of_src _ _
    · exact HomologicalComplex.shape _ _ _ hqb
  rw [show Module.finrank k ((cohomology C Q D _ s p j).obj
      ((scaledQuasiIso C Q D _ _).Q.obj Y)) = Module.finrank k ((piece C Q D _ s j).obj
        (Y.obj.X p)) from LinearEquiv.finrank_eq (Iso.toLinearEquiv
      (ShortComplex.HomologyData.ofZeros ((((piece C Q D _ s j).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Y.obj).sc p) (hd _ _) (hd _ _)).left.homologyIso)]
  by_cases hp : p = 0
  · refine (hval p (-1) _ 2 (Or.inr rfl) (by omega) hR1).trans (if_congr ?_ rfl rfl)
    rw [add_sub_cancel_right]
    exact and_congr_left' (by simp [hp])
  · rw [if_neg fun h => hp h.1]
    have := ModuleCat.isZero_iff_subsingleton.1 (hzero p hp)
    exact Module.finrank_zero_of_subsingleton

open KhovanovStudies.WebsterCapValue in
omit [Fintype I] in
/-- The resolution shifted by `(a)[t]` after the bimodule of the cap has one line in each of the
homological degrees `-t` and `-t - 2`. -/
theorem finrank_cohomology_tensorWith_shiftComplex
    {R : Cplx C Q D (fundamentalEnds (I := I))
      ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1))}
    (hR0 : R.obj.X 0 = (gradingShift C Q D _ _ 0).obj (projObj C Q D (middleTriple C i)))
    (hR1 : R.obj.X (-1) = (gradingShift C Q D _ _ (D * C.d i)).obj
      (projObj C Q D (endsPos C i 2)))
    (hR2 : R.obj.X (-2) = (gradingShift C Q D _ _ (D * C.d i + D * C.d i)).obj
      (projObj C Q D (middleTriple C i)))
    (hRz : ∀ p, p ≠ -2 → p ≠ -1 → p ≠ 0 → IsZero (R.obj.X p)) (a t : ℤ)
    (s : StendhalTriple (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I))
    (p j : ℤ) :
    haveI := finite_capBimodule C D Q [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0
    Module.finrank k ((cohomology C Q D _ s p j).obj ((scaledQuasiIso C Q D _ _).Q.obj
      ((termwise (tensorWith (capBimodule C Q D [i] fundamentalEnds (0 : Fin 1) 0))
        (isDegreeBounded_tensorWith C Q D _)).obj ((shiftComplex C Q D _ _ a t).obj R)))) =
      if p = -t ∧ j = -a ∨ p = -t - 2 ∧ j = D * C.d i + D * C.d i - a then 1 else 0 := by
  have := finite_capBimodule C D Q [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0
  let P := capBimodule C Q D [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0
  let Y := (termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P)).obj
    ((shiftComplex C Q D _ _ a t).obj R)
  have hval : ∀ (q q' c : ℤ) (n : ℕ), n ≤ 2 → q + t = q' →
      R.obj.X q' = (gradingShift C Q D _ _ c).obj (projObj C Q D (endsPos C i n)) →
      Module.finrank k ((piece C Q D _ s j).obj (Y.obj.X q)) =
        if n = 1 ∧ j + a - c = 0 then 1 else 0 := fun q q' c n hn hq hX => by
    subst hq
    refine ((congrArg (fun M => Module.finrank k ((piece C Q D _ s j).obj ((tensorWith P).obj
      ((gradingShift C Q D _ _ (-a)).obj M)))) hX).trans
      ((finrank_piece_tensorWith_gradingShift P s (-a) j _).trans
      ((finrank_piece_tensorWith_gradingShift P s c (j - -a) _).trans
      ((FloerLinks.Webster.finrank_piece_tensorWith_projObj P (endsPos C i n) s _).trans
      (finrank_corner_fundamental C D Q i fundamentalEnds_eq_allOnes hn
        (congr_arg_heq (fun ls => onePos ls i n) fundamentalEnds_eq_allOnes) s _))))).trans ?_
    rw [sub_neg_eq_add]
  have hzero : ∀ q : ℤ, q ≠ -t → q ≠ -t - 2 → IsZero ((piece C Q D _ s j).obj (Y.obj.X q)) := by
    intro q hq1 hq2
    by_cases hq0 : q = -t - 1
    · have : Module.Finite k ((piece C Q D _ s j).obj (Y.obj.X q)) :=
        FloerLinks.Webster.finite_pieceSubspace s j _
      have h := hval q (-1) _ 2 le_rfl (by omega) hR1
      rw [if_neg (by simp)] at h
      exact ModuleCat.isZero_iff_subsingleton.2 ((Module.finrank_zero_iff (R := k)).1 h)
    · exact (piece C Q D _ s j).map_isZero ((tensorWith P).map_isZero
        ((gradingShift C Q D _ _ (-a)).map_isZero
          (hRz (q + t) (by omega) (by omega) (by omega))))
  have hd : ∀ q b, (((piece C Q D _ s j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      Y.obj).d q b = 0 := fun q b => by
    by_cases hqb : q + 1 = b
    · subst hqb
      by_cases h : q = -t ∨ q = -t - 2
      · exact (hzero (q + 1) (by omega) (by omega)).eq_of_tgt _ _
      · exact (hzero q (by omega) (by omega)).eq_of_src _ _
    · exact HomologicalComplex.shape _ _ _ hqb
  rw [show Module.finrank k ((cohomology C Q D _ s p j).obj
      ((scaledQuasiIso C Q D _ _).Q.obj Y)) = Module.finrank k ((piece C Q D _ s j).obj
        (Y.obj.X p)) from LinearEquiv.finrank_eq (Iso.toLinearEquiv
      (ShortComplex.HomologyData.ofZeros ((((piece C Q D _ s j).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Y.obj).sc p) (hd _ _) (hd _ _)).left.homologyIso)]
  by_cases h0 : p = -t
  · refine (hval p 0 _ 1 (by norm_num) (by omega) hR0).trans (if_congr ?_ rfl rfl)
    omega
  by_cases h2 : p = -t - 2
  · refine (hval p (-2) _ 1 (by norm_num) (by omega) hR2).trans (if_congr ?_ rfl rfl)
    omega
  · rw [if_neg (by omega)]
    have := ModuleCat.isZero_iff_subsingleton.1 (hzero p h0 h2)
    exact Module.finrank_zero_of_subsingleton

omit [Fintype I] in
/-- **A cap over one line.** An object of two red strands of weight `1` with one line between them,
in the bidegree `(0, c)`, is sent by the cap to lines in two bidegrees. -/
theorem finrank_cohomology_cap {ls : Fin 2 → I → ℕ} (hls : ls = fundamentalEnds)
    {Φ : Cat C Q D ls ⥤ Cat C Q D (ls ∘ gapSkip (0 : Fin 1))}
    (h : IsCap C D Q [i] ls (0 : Fin 1) Φ) {ν : Multiset I}
    (hν : (0 : Multiset I) + capContent C [i] ls (0 : Fin 1) = ν) {Y : Cat C Q D ls}
    {K : Cplx C Q D ls ν} (e : Y ν ≅ (scaledQuasiIso C Q D _ _).Q.obj K) {c : ℤ}
    {t₁ t₂ : StendhalTriple ls ν} (ht₁ : HEq t₁ (onePos ls i 1)) (ht₂ : HEq t₂ (onePos ls i 2))
    (h1 : ∀ p j, Module.finrank k ((cohomology C Q D _ t₁ p j).obj
      ((scaledQuasiIso C Q D _ _).Q.obj K)) = if p = 0 ∧ j = c then 1 else 0)
    (h2 : ∀ p j, IsZero ((cohomology C Q D _ t₂ p j).obj ((scaledQuasiIso C Q D _ _).Q.obj K)))
    (s : StendhalTriple (ls ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)) (p j : ℤ) :
    Module.finrank k ((cohomology C Q D _ s p j).obj ((Φ.obj Y) (0 : Multiset I))) =
      if p = 0 ∧ j = c ∨ p = -2 ∧ j = D * C.d i + D * C.d i + c then 1 else 0 := by
  subst hls hν
  obtain rfl : t₁ = endsPos C i 1 := eq_of_heq ht₁
  obtain rfl : t₂ = endsPos C i 2 := eq_of_heq ht₂
  have := finite_capBimodule C D Q [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0
  obtain ⟨R, hR, hR0, hR1, hR2, hRz, ⟨e₂⟩⟩ := exists_resolution_of_line (C := C) (D := D)
    (Q := Q) (i := i) (K := K) (c := c) h1 h2
  obtain ⟨L, hL, ⟨e'⟩⟩ := h 0
  have hres : FloerLinks.Webster.HasUpperResolutions C Q D (fundamentalEnds (I := I))
      ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)) :=
    KhovanovStudies.WebsterCapValue.hasUpperResolutions_fundamentalEnds (C := C) (D := D) Q i
  obtain ⟨f'⟩ := ShortProofs.Webster.nonempty_iso_of_isDerivedTensor hres
    (capBimodule C Q D [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0) hL (hR.shiftComplex (-c) 0)
  let G := e'.app Y ≪≫ L.mapIso (e ≪≫ e₂) ≪≫ f'
  exact (((cohomology C Q D _ s p j).mapIso G).toLinearEquiv.finrank_eq).trans
    ((finrank_cohomology_tensorWith_shiftComplex C D Q i hR0 hR1 hR2 hRz (-c) 0 s p j).trans
      (if_congr (by omega) rfl rfl))

/-- **The crossing of the ends of the cup**, for a block written in any way. -/
theorem exists_crossing_value {ν : Multiset I} (hν : ν = {i})
    {t₁ t₂ : StendhalTriple (fundamentalEnds (I := I)) ν}
    (ht₁ : HEq t₁ (onePos (fundamentalEnds (I := I)) i 1))
    (ht₂ : HEq t₂ (onePos (fundamentalEnds (I := I)) i 2))
    (hres : FloerLinks.Webster.HasUpperResolutions C Q D (fundamentalEnds (I := I)) ν)
    {R : Cplx C Q D (fundamentalEnds (I := I)) ν} (hR : FloerLinks.Webster.IsProjectiveCplx R)
    (hR0 : R.obj.X 0 = (gradingShift C Q D _ _ 0).obj (projObj C Q D t₁))
    (hR1 : R.obj.X (-1) = (gradingShift C Q D _ _ (D * C.d i)).obj (projObj C Q D t₂))
    (hR2 : R.obj.X (-2) = (gradingShift C Q D _ _ (D * C.d i + D * C.d i)).obj (projObj C Q D t₁))
    (hRz : ∀ p, p ≠ -2 → p ≠ -1 → p ≠ 0 → IsZero (R.obj.X p))
    (hlast : ∀ p j, IsZero ((cohomology C Q D _ t₂ p j).obj ((scaledQuasiIso C Q D _ _).Q.obj
      ((shiftComplex C Q D _ _ (D * C.d i) (-1)).obj R))))
    {K : ScaledDerivedCategory C Q D (fundamentalEnds (I := I)) ν ⥤
      ScaledDerivedCategory C Q D (crossedEnds (I := I)) ν}
    (hK : IsDerivedTensor (crossingBimodule C D Q fundamentalEnds (0 : Fin (2 - 1)) ν) K) :
    ∃ Z : Cplx C Q D (crossedEnds (I := I)) ν,
      Nonempty (K.obj ((scaledQuasiIso C Q D _ _).Q.obj
        ((shiftComplex C Q D _ _ (D * C.d i) (-1)).obj R)) ≅ (scaledQuasiIso C Q D _ _).Q.obj Z) ∧
      ∃ u₁ u₂ : StendhalTriple (crossedEnds (I := I)) ν,
        HEq u₁ (onePos (crossedEnds (I := I)) i 1) ∧ HEq u₂ (onePos (crossedEnds (I := I)) i 2) ∧
        (∀ p j, Module.finrank k ((cohomology C Q D _ u₁ p j).obj
          ((scaledQuasiIso C Q D _ _).Q.obj Z)) = if p = 0 ∧ j = lineDegree C D i then 1 else 0) ∧
        ∀ p j, IsZero ((cohomology C Q D _ u₂ p j).obj ((scaledQuasiIso C Q D _ _).Q.obj Z)) := by
  subst hν
  obtain rfl := eq_of_heq ht₁
  obtain rfl := eq_of_heq ht₂
  have := finite_carrier_crossingBimodule Q C D (fundamentalEnds (I := I)) (0 : Fin (2 - 1))
    ({i} : Multiset I)
  obtain ⟨ξ, hξ⟩ := exists_isFreeEnd_lastCrossing C D Q i
  have hx := (isDiagram_lastCrossing Q i).1.mem_deg (C := C) (D := D) (le_refl 2) (le_refl 2)
  refine ⟨_, ShortProofs.Webster.nonempty_iso_of_isDerivedTensor hres (endsCrossing C D Q i) hK
    (hR.shiftComplex (D * C.d i : ℤ) (-1)), _, _, HEq.rfl, HEq.rfl,
    finrank_cohomology_crossing C D Q i hR0 hR1 hR2 hRz, fun p j => ?_⟩
  obtain ⟨g⟩ := nonempty_cohomology_tensorWith_iso hξ hx (j - unitDegree C D _ i _ 2 2 0)
    ((shiftComplex C Q D _ _ (D * C.d i) (-1)).obj R) p
  rw [sub_add_cancel] at g
  exact (hlast p _).of_iso g.symm

/-- **A cup, a positive crossing and a cap** of two red strands of weight `1` send the ground field
to lines in two bidegrees. -/
theorem finrank_cohomology_cup_crossing_cap {ls : Fin 2 → I → ℕ} (hls : ls = fundamentalEnds)
    {Φ₁ : Cat C Q D (ls ∘ gapSkip (0 : Fin 1)) ⥤ Cat C Q D ls}
    {Φ₂ : Cat C Q D ls ⥤ Cat C Q D (ls ∘ ⇑(crossingPerm (0 : Fin (2 - 1)))⁻¹)}
    {Φ₃ : Cat C Q D (ls ∘ ⇑(crossingPerm (0 : Fin (2 - 1)))⁻¹) ⥤
      Cat C Q D ((ls ∘ ⇑(crossingPerm (0 : Fin (2 - 1)))⁻¹) ∘ gapSkip (0 : Fin 1))}
    (h₁ : IsCup C D Q [i] ls (0 : Fin 1) Φ₁)
    (h₂ : FoamCat.Webster.IsPositiveCrossing C D Q ls (0 : Fin (2 - 1)) Φ₂)
    (h₃ : IsCap C D Q [i] (ls ∘ ⇑(crossingPerm (0 : Fin (2 - 1)))⁻¹) (0 : Fin 1) Φ₃)
    (s) (p j : ℤ) :
    Module.finrank k ((cohomology C Q D _ s p j).obj
        ((Φ₃.obj (Φ₂.obj (Φ₁.obj (unitObj C Q D _)))) (0 : Multiset I))) =
      if p = 0 ∧ j = lineDegree C D i ∨
        p = -2 ∧ j = D * C.d i + D * C.d i + lineDegree C D i then 1 else 0 := by
  subst hls
  obtain ⟨e₁⟩ := nonempty_iso_cup_value C D Q i h₁
  obtain ⟨R, hR, hR0, hR1, hR2, hRz, ⟨e₂⟩⟩ :=
    exists_shifted_resolution C D Q i (D * C.d i : ℤ) (-1)
  obtain ⟨K, hK, ⟨e⟩⟩ := h₂ ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1))
  obtain ⟨Z, ⟨f⟩, u₁, u₂, hu₁, hu₂, h1, h2⟩ := exists_crossing_value C D Q i
    (ν := (0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)) rfl
    (t₁ := middleTriple C i) (t₂ := endsPos C i 2) HEq.rfl HEq.rfl
    (KhovanovStudies.WebsterCapValue.hasUpperResolutions_fundamentalEnds (C := C) (D := D) Q i)
    hR hR0 hR1 hR2 hRz (fun p j => (isZero_cohomology_cup_last C D Q i _ _ p j).of_iso
      ((cohomology C Q D _ _ p j).mapIso e₂).symm) hK
  exact finrank_cohomology_cap C D Q i (by funext a x; fin_cases a <;> rfl) h₃
    (ν := (0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)) rfl (K := Z)
    (e.app (Φ₁.obj (unitObj C Q D _)) ≪≫ K.mapIso (e₁ ≪≫ e₂) ≪≫ f) hu₁ hu₂ h1 h2 s p j

end Middle

end FurtherNotions.Webster
