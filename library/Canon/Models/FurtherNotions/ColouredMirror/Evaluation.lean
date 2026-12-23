/-
The Kauffman–Lins evaluation of the mirror image, and Euler characteristics with falling
differentials.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.EulerCharacteristic
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.Invariance
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Knot.PlaneFraming
import Canon.Models.FurtherNotions.ColouredMirror.Homology

/-!
# The Kauffman–Lins evaluation of the mirror image

The evaluation of the mirror image is that of the diagram with `q` and `q⁻¹` exchanged.  With the
duality of the coloured homology this gives the Euler characteristic with falling differentials from
that with rising ones.

## Main results

* `FurtherNotions.ColouredMirror.inverseExpand_kauffmanLins_eq`: the symmetry of the evaluation.
* `FurtherNotions.ColouredMirror.finite_colouredHomology_falling`: finiteness, with falling ones.
* `FurtherNotions.ColouredMirror.exists_eulerChar_colouredHomology_falling`: the Euler characteristic.
-/

open HahnSeries
open scoped LaurentSeries RatFunc

namespace FurtherNotions

namespace ColouredMirror

open BarNatan CategoryTheory Diagram Diagram.PD FurtherTheory.CobordismDual FurtherTheory.CutCable
  TemperleyLiebB

variable {P : PD} {o : P.Orientation} {k : ℕ} (e : P.Component ≃ Fin k) (n : Fin k → ℕ)
  (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)

/-- The circles of a state of the mirror image are those of the opposite state of the diagram. -/
theorem stateLoops_mirror (s : (P.cable (colourMult e n)).State)
    (E : ∀ j, TemperleyLiebB.Diagram (n j) (n j)) :
    stateLoops (P := P.mirror) e n hn (mirrorCut cut) (fun c => !s c) E =
      stateLoops e n hn cut s E := by
  unfold stateLoops
  have h : ∀ A A' : ArcDiagram (Fin (P.cable (colourMult e n)).numCrossings ⊕ₗ Fin k)
      (ArcDiagram.cutSizes (fun _ => 4) n) 0, A = A' → ∀ Ω Ω', Ω = Ω' →
        (A.smoothing Ω).loopCount = (A'.smoothing Ω').loopCount := by
    rintro _ _ rfl _ _ rfl
    rfl
  refine h _ _ (cutCable_mirror e n hn cut) _ _ (funext fun
    | Sum.inl c => crossingSmoothing_not_not _ _
    | Sum.inr j => rfl)

/-- The expansion in `q` of the variable. -/
theorem algebraMap_X_zpow (j : ℤ) :
    algebraMap (RatFunc ℚ) ℚ⸨X⸩ (RatFunc.X ^ j) = single j 1 := by
  rw [map_zpow₀, show algebraMap (RatFunc ℚ) ℚ⸨X⸩ RatFunc.X = single (1 : ℤ) 1 from RatFunc.coe_X]
  exact (RatFunc.single_zpow j).symm

/-- The expansion in `q` of the Kauffman–Lins evaluation, as a state sum. -/
theorem algebraMap_kauffmanLins :
    algebraMap (RatFunc ℚ) ℚ⸨X⸩ (kauffmanLins e n hn cut) =
      (-1) ^ cableNumNegative P o (colourMult e n) *
        single ((cableNumPositive P o (colourMult e n) : ℤ) -
          2 * cableNumNegative P o (colourMult e n)) 1 *
        ∑ s : (P.cable (colourMult e n)).State, ∑ E : ∀ j, TemperleyLiebB.Diagram (n j) (n j),
          single (oneCount e n s : ℤ) ((-1 : ℚ) ^ oneCount e n s) *
            BarNatan.loopSeries ^ stateLoops e n hn cut s E *
            ∏ j, (TL.basis ℚ⸨X⸩ BarNatan.loopSeries (n j)).repr (laurentExpand
              (jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) (n j))) (E j) := by
  have hX : algebraMap (RatFunc ℚ) ℚ⸨X⸩ RatFunc.X = single (1 : ℤ) 1 := RatFunc.coe_X
  rw [kauffmanLins, map_mul, map_mul, map_pow, map_neg, map_one, algebraMap_X_zpow, map_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun s _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [map_mul, map_mul, map_pow, map_neg, map_pow, map_prod, hX, algebraMap_loopValue, ← single_neg,
    single_pow, mul_right_comm]
  simp only [laurentExpand_eq_mapCoeff, nsmul_eq_mul, mul_one]
  rfl

/-- A sign, a power of `q` and a signed power of `q` make one signed power. -/
theorem sign_mul_single (a r : ℕ) (b c : ℤ) :
    ((-1) ^ a * single b 1 * single c ((-1) ^ r) : ℚ⸨X⸩) = single (b + c) ((-1) ^ (a + r)) := by
  have h : ((-1) ^ a : ℚ⸨X⸩) = HahnSeries.C ((-1 : ℚ) ^ a) := by simp
  rw [h, HahnSeries.C_apply, single_mul_single, single_mul_single, zero_add, mul_one,
    _root_.pow_add]

/-- Two state sums with opposite states and opposite powers of `q` agree. -/
theorem stateSum_opposite {S T : Type} [Fintype S] [Fintype T] (f : S ≃ S) {p q p' q' N : ℕ}
    (hN : p + q = N) (hp : p' = q) (hq : q' = p) (r r' : S → ℕ) (hr : ∀ s, r' (f s) + r s = N)
    (L L' : S → T → ℕ) (hL : ∀ s t, L' (f s) t = L s t) (W : T → ℚ⸨X⸩) :
    ((-1) ^ q * single (-((p : ℤ) - 2 * q)) 1 * ∑ s, ∑ t,
        single (-(r s : ℤ)) ((-1 : ℚ) ^ r s) * BarNatan.loopSeries ^ L s t * W t : ℚ⸨X⸩) =
      (-1) ^ q' * single ((p' : ℤ) - 2 * q') 1 * ∑ s, ∑ t,
        single (r' s : ℤ) ((-1 : ℚ) ^ r' s) * BarNatan.loopSeries ^ L' s t * W t := by
  subst hp hq
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (Equiv.sum_comp f _)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h := hr s
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, sign_mul_single, sign_mul_single, hL,
    show (-((q' : ℤ) - 2 * p') + -(r s : ℤ)) = (p' : ℤ) - 2 * q' + r' (f s) by omega,
    show ((-1 : ℚ) ^ (p' + r s)) = (-1) ^ (q' + r' (f s)) from neg_one_pow_congr (by grind)]

/-- **The evaluation of the mirror image**: its expansion in `q` is that of the evaluation of the
diagram in `q⁻¹`. -/
theorem inverseExpand_kauffmanLins_eq :
    inverseExpand (kauffmanLins e n hn cut) =
      algebraMap (RatFunc ℚ) ℚ⸨X⸩ (kauffmanLins (P := P.mirror) e n hn (mirrorCut cut)) := by
  let f : (P.cable (colourMult e n)).State ≃ (P.cable (colourMult e n)).State :=
    Function.Involutive.toPerm (fun s c => !s c) fun s => funext fun c => Bool.not_not (s c)
  have hr : ∀ s : (P.cable (colourMult e n)).State,
      oneCount e n (f s) + oneCount e n s = (P.cable (colourMult e n)).numCrossings := fun s => by
    have h : oneCount e n (f s) = (Finset.univ.filter fun c => ¬ s c = true).card :=
      congrArg Finset.card (Finset.filter_congr fun c _ => by
        change (!s c) = true ↔ _
        simp)
    rw [h, add_comm, Finset.card_filter_add_card_filter_not]
    exact Fintype.card_fin _
  rw [inverseExpand_kauffmanLins]
  exact (stateSum_opposite f (cableNum_add_eq (o := o) (colourMult e n))
    (cableNum_mirror (o := o) (colourMult e n)).1 (cableNum_mirror (o := o) (colourMult e n)).2
    (oneCount e n) (oneCount (P := P.mirror) e n) hr (stateLoops e n hn cut)
    (stateLoops (P := P.mirror) e n hn (mirrorCut cut)) (stateLoops_mirror e n hn cut) _).trans
    (algebraMap_kauffmanLins (P := P.mirror) e n hn (mirrorCut cut)).symm

/-- The mirror image of a blackboard diagram is the blackboard diagram of a framed link. -/
theorem exists_isBlackboardDiagramOf_mirror
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} (hP : P.IsBlackboardDiagramOf o L e) :
    ∃ L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k,
      P.mirror.IsBlackboardDiagramOf (mirrorOrientation o) L' e := by
  obtain ⟨K, D, comp, par, -, hD, hm, he⟩ := hP
  refine ⟨K.mapEquiv Knot.mirrorMap, K.mapEquiv Knot.mirrorMap, D.mirror, comp, par, ?_, ⟨?_, ?_⟩,
    hm.mirror, he⟩
  · exact Knot.FramedLink.IsotopicB.refl _
  · exact hD.1.mirror
  · intro i t
    obtain ⟨h1, h2⟩ := hD.2 i t
    rw [Knot.FramedLink.deriv_mapEquiv_toFun, Knot.FramedLink.mapEquiv_framing]
    simp only [Knot.mirrorMap_apply, PiLp.inner_apply, Fin.sum_univ_three] at h2 ⊢
    simpa [h1] using h2

/-- The coloured homology of the mirror image of the mirror image. -/
theorem nonempty_colouredHomology_mirror_mirror (K : Type) [Field K] {c : ComplexShape ℤ}
    (hc : StepsByOne c) (i j : ℤ) :
    Nonempty (colouredHomology (P := P.mirror.mirror) K e n hn (mirrorCut (mirrorCut cut)) hc i j
      ≃ₗ[K] colouredHomology K e n hn cut hc i j) := by
  have key : ∀ (f : Fin P.numCrossings × ZMod 4 → Bool) (hf : ∀ c i, f (c, i + 1) = !f (c, i)),
      f = P.isOver → Nonempty (colouredHomology (P := { P with isOver := f, isOver_rot := hf })
        (o := ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩) K e n hn
          ⟨cut.dart, cut.mk_dart, cut.out_dart⟩ hc i j ≃ₗ[K]
        colouredHomology K e n hn cut hc i j) := by
    rintro _ _ rfl
    exact ⟨LinearEquiv.refl K _⟩
  exact key _ P.mirror.mirror.isOver_rot (funext fun d => Bool.not_not (P.isOver d))

/-- The expansion in `q` of a Laurent polynomial has its coefficients. -/
theorem coeff_algebraMap_sum (p : ℤ →₀ ℤ) (j : ℤ) :
    (algebraMap (RatFunc ℚ) ℚ⸨X⸩ (p.sum fun i a => (a : RatFunc ℚ) * RatFunc.X ^ i)).coeff j =
      (p j : ℚ) := by
  rw [Finsupp.sum, map_sum, coeff_sum, Finset.sum_eq_single j]
  · rw [map_mul, map_intCast, algebraMap_X_zpow, ← zsmul_eq_mul, coeff_smul, coeff_single_same,
      zsmul_one]
  · intro i _ hi
    rw [map_mul, map_intCast, algebraMap_X_zpow, ← zsmul_eq_mul, coeff_smul,
      coeff_single_of_ne hi.symm, smul_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.1 h, Int.cast_zero, zero_mul, map_zero, coeff_zero]

/-- The coloured homology of the mirror image with rising differentials is the dual of that of the
diagram with falling ones, in the opposite degrees. -/
theorem nonempty_colouredHomology_mirror_dual (K : Type) [Field K]
    (hu : StepsByOne (ComplexShape.up ℤ)) (hd : StepsByOne (ComplexShape.down ℤ)) (i j : ℤ) :
    Nonempty (colouredHomology (P := P.mirror) K e n hn (mirrorCut cut) hu (-i) (-j) ≃ₗ[K]
      Module.Dual K (colouredHomology K e n hn cut hd i j)) := by
  obtain ⟨f⟩ := nonempty_colouredHomology_mirror (P := P.mirror) e n hn (mirrorCut cut) K hu hd
    (-i) (-j)
  rw [neg_neg, neg_neg] at f
  exact ⟨f.trans (nonempty_colouredHomology_mirror_mirror e n hn cut K hd i j).some.symm.dualMap⟩

/-- **Finiteness with falling differentials**: every bidegree is finite-dimensional, in every
quantum degree there are finitely many homological degrees, and the quantum degrees are bounded
below. -/
theorem finite_colouredHomology_falling {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k}
    (hP : P.IsBlackboardDiagramOf o L e) (hd : StepsByOne (ComplexShape.down ℤ)) :
    (∀ i j, Module.Finite ℚ (colouredHomology ℚ e n hn cut hd i j)) ∧
      (∀ j, {i | Nontrivial (colouredHomology ℚ e n hn cut hd i j)}.Finite) ∧
      BddBelow {j | ∃ i, Nontrivial (colouredHomology ℚ e n hn cut hd i j)} := by
  let hu : StepsByOne (ComplexShape.up ℤ) := Or.inl rfl
  let C : ∀ l, CochainComplex (Mat_ (ShiftedDotted ℚ (n l + n l))) ℤ :=
    fun l => categorifiedProjector ℚ hu (n l)
  have hC : ∀ l, IsCategorifiedProjector hu (C l) := fun l =>
    isCategorifiedProjector_categorifiedProjector ℚ _ (n l)
  obtain ⟨L', hP'⟩ := exists_isBlackboardDiagramOf_mirror e hP
  have f : ∀ i j, Nonempty (boxedHomology (P := P.mirror) e n hn (mirrorCut cut) C
      (fun l => (hC l).boundedAbove) (-i) (-j) ≃ₗ[ℚ]
        Module.Dual ℚ (colouredHomology ℚ e n hn cut hd i j)) := fun i j =>
    ⟨(eqToIso (colouredHomology_up (P := P.mirror) e n hn (mirrorCut cut) hu (-i)
      (-j))).toLinearEquiv.symm.trans
        (nonempty_colouredHomology_mirror_dual e n hn cut ℚ hu hd i j).some⟩
  have hf : ∀ i j, Nontrivial (colouredHomology ℚ e n hn cut hd i j) →
      Nontrivial (boxedHomology (P := P.mirror) e n hn (mirrorCut cut) C
        (fun l => (hC l).boundedAbove) (-i) (-j)) := fun i j _ =>
    (f i j).some.toEquiv.nontrivial
  refine ⟨fun i j => ?_, fun j => ?_, ?_⟩
  · have := finite_colouredHomology (hn := hn) hP' (mirrorCut cut) C hC (-i) (-j)
    exact (Module.finite_dual_iff ℚ).1 (Module.Finite.equiv (f i j).some)
  · refine ((finite_nontrivial_colouredHomology (hn := hn) (P := P.mirror) (e := e)
      (mirrorCut cut) C hC (-j)).preimage neg_injective.injOn).subset fun i hi => hf i j hi
  · obtain ⟨b, hb⟩ := bddAbove_nontrivial_colouredHomology (hn := hn) (P := P.mirror) (e := e)
      (mirrorCut cut) C hC
    exact ⟨-b, fun j ⟨i, hi⟩ => neg_le.1 (hb ⟨-i, hf i j hi⟩)⟩

/-- **The Euler characteristic with falling differentials**, Cooper and Krushkal's convention: for
every framed link and all colours it is the Kauffman–Lins evaluation, a Laurent polynomial. -/
theorem exists_eulerChar_colouredHomology_falling
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} (hP : P.IsBlackboardDiagramOf o L e)
    (hd : StepsByOne (ComplexShape.down ℤ)) :
    ∃ p : LaurentPolynomial ℤ,
      (p.coeff.sum fun j a => (a : RatFunc ℚ) * RatFunc.X ^ j) = kauffmanLins e n hn cut ∧
        ∀ j, p.coeff j = ∑ᶠ i : ℤ, (i.negOnePow : ℤ) *
          Module.finrank ℚ (colouredHomology ℚ e n hn cut hd i j) := by
  let hu : StepsByOne (ComplexShape.up ℤ) := Or.inl rfl
  let C : ∀ l, CochainComplex (Mat_ (ShiftedDotted ℚ (n l + n l))) ℤ :=
    fun l => categorifiedProjector ℚ hu (n l)
  have hC : ∀ l, IsCategorifiedProjector hu (C l) := fun l =>
    isCategorifiedProjector_categorifiedProjector ℚ _ (n l)
  obtain ⟨L', hP'⟩ := exists_isBlackboardDiagramOf_mirror e hP
  obtain ⟨p, hp, -⟩ := exists_eulerChar_colouredHomology_projector (hn := hn) hP cut C hC
  obtain ⟨p', hp', hq'⟩ := exists_eulerChar_colouredHomology_projector (hn := hn) hP'
    (mirrorCut cut) C hC
  refine ⟨p, hp, fun j => ?_⟩
  have h : p.coeff j = p'.coeff (-j) := by
    have h1 := coeff_inverseExpand_sum p.coeff j
    have h2 := coeff_algebraMap_sum p'.coeff (-j)
    rw [hp, inverseExpand_kauffmanLins_eq] at h1
    rw [hp'] at h2
    exact_mod_cast h1.symm.trans h2
  rw [h, hq', ← finsum_comp_equiv (Equiv.neg ℤ)]
  refine finsum_congr fun i => ?_
  have hr : Module.finrank ℚ (colouredHomology ℚ e n hn cut hd i j) =
      Module.finrank ℚ
        (colouredHomology (P := P.mirror) ℚ e n hn (mirrorCut cut) hu (-i) (-j)) := by
    rw [(nonempty_colouredHomology_mirror_dual e n hn cut ℚ hu hd i j).some.finrank_eq,
      Subspace.dual_finrank_eq]
  rw [hr, Equiv.neg_apply, Int.negOnePow_neg]
  exact congrArg (fun d : ℕ => (i.negOnePow : ℤ) * (d : ℤ))
    (eqToIso (colouredHomology_up (P := P.mirror) e n hn (mirrorCut cut) hu (-i)
      (-j))).toLinearEquiv.finrank_eq.symm

end ColouredMirror

end FurtherNotions
