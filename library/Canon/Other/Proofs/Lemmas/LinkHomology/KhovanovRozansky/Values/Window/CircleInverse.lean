import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.SaddleStepColumn
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.PureRelations

/-!
# The birth and the death of a circle have one-sided inverses

The unit of the circles of a crossingless code, followed by the dots `xⁿ⁻¹` of all circles and
their trace, is the identity. So where inside a replacement a closed code has no circle before and
one after, a pure chain map of the degree of a birth that is not null has a pure left inverse up
to homotopy, and in the other direction one of the degree of a death a pure right inverse.

## Main results

* `TotalClasses.unit_comp_dot_comp_counit`;
* `InnerTangle.exists_leftInverse_of_birth`, `InnerTangle.exists_rightInverse_of_death`.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

-- the rational structure on the sums is found one pending instance deeper than by default
set_option maxSynthPendingDepth 4

open Marking

variable {D D' : LinkDiagram} {L : DiagramMatching D D'} {b n : ℕ}
  {T T' : VirtualTangleDiagram b}

namespace TotalClasses

variable [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)]

/-- The unit, a multiple of the dots `xⁿ⁻¹` of all circles and the trace make that multiple of
the identity. -/
theorem unit_comp_dot_comp_counit (h : AddsCircles T T') (hn : 1 ≤ n) (a : ℚ) :
    (unit h : ofCode n T ⟶ _) ≫
        dot (ofCode n T') (monomial (AddsCircles.topExponent n) (C a)) ≫ counit h hn =
      a • 𝟙 (ofCode n T) := by
  have : IsEmpty (Fin T.numFreeCircles) := by rw [h.numFreeCircles_eq]; infer_instance
  have := isEmpty_minimal_internalMark T
  rw [id_eq_ofMap, smul_ofMap]
  refine ofMap_congr (comp_mem_totalMorphisms (comp_mem_totalMorphisms
    (h.isTotalMorphism_circlesCounit hn).mem ((minimal T').scaleBy_mem _))
    h.isTotalMorphism_circlesUnit.mem) _ (LinearMap.ext fun v => funext fun s => funext fun S => ?_)
  obtain rfl : s = ∅ := Subsingleton.elim _ _
  have e : (a • v) ∅ S = C (C a) * v ∅ S := by
    rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def]
    rfl
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, scaleBy_apply,
    AddsCircles.circlesCounit, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
    h.circlesUnit_apply_withCircles]
  rw [mul_comm _ (C ((v ∅ S).coeff 0)), coeff_C_mul, coeff_monomial, if_pos rfl, map_mul,
    ← eq_C_of_isEmpty (v ∅ S), mul_comm]
  exact e.symm

/-- The dots `xⁿ⁻¹` of one circle have the degree `2 (n - 1)`. -/
lemma hasTotalDegree_topMonomial (hn : 1 ≤ n) (h1 : T'.numFreeCircles = 1) (a : ℚ) :
    HasTotalDegree (monomial (AddsCircles.topExponent (T := T') n) (C a) : (minimal T').Ring)
      (2 * ((n : ℤ) - 1)) := by
  have hdeg : (AddsCircles.topExponent (T := T') n).degree = n - 1 := by
    rw [Finsupp.degree_eq_sum]
    simp only [AddsCircles.topExponent, Finsupp.coe_equivFunOnFinite_symm, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
    simp [minimal, onInnerEdges, ← inr_edgeStart T', h1]
  rw [show monomial (AddsCircles.topExponent (T := T') n) (C a) =
    C (C a) * monomial (AddsCircles.topExponent (T := T') n) (1 : MvPolynomial (Fin b) ℚ) by
      rw [C_mul_monomial, mul_one]]
  exact ((hasTotalDegree_C a).mul (hasTotalDegree_monomial_one _)).congr (by
    rw [hdeg, Nat.cast_sub hn]; ring)

end TotalClasses

namespace InnerTangle

open TotalClasses

variable {ν : Marking T} {ν' : Marking T'} {p : ZMod 2} {q : ℤ}
  {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

/-- A pure map that is not null has a class that is not zero. -/
lemma totalClass_ne_zero (I : InnerTangle L ν ν') (hf : L.IsChainMap n p q f)
    (hpure : I.source.IsPure I.target f) (hne : ¬ L.IsNullHomotopic n p q f) :
    I.totalClass hf ≠ 0 := fun h => hne <|
  (IsPure.isNullHomotopic_iff I hf.1 hpure).2
    (isTotalNull_of_ofMap_eq_zero (X := (⟨T, ν⟩ : TotalClasses b n)) (Y := ⟨T', ν'⟩)
      (I.isTotalMorphism_component hf) h).isStateNull

variable [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)] in
/-- Every homogeneous class is that of a pure chain map. -/
lemma exists_isPure_totalClass_eq (I : InnerTangle L ν ν')
    {G : (⟨T, ν⟩ : TotalClasses b n) ⟶ ⟨T', ν'⟩} (hG : IsHomogeneousClass p q G) :
    ∃ g, ∃ hg : L.IsChainMap n p q g, I.source.IsPure I.target g ∧ I.totalClass hg = G := by
  obtain ⟨g₀, hg₀, rfl⟩ := hG
  obtain ⟨g, hg, hc, hpure⟩ := I.exists_isPure_of_isStateMorphism hg₀.isStateMorphism
  exact ⟨g, hg, hpure, ofMap_congr _ _ hc⟩

variable [IsEmpty (Fin b)] [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)]

/-- A closed code without circles, with circles added, is any closed code. -/
lemma addsCircles_of_isEmpty (h0 : T.numFreeCircles = 0) : AddsCircles T T' :=
  ⟨funext isEmptyElim, funext isEmptyElim, h0⟩

/-- **A birth has a pure left inverse** up to homotopy. -/
theorem exists_leftInverse_of_birth (I : InnerTangle L (minimal T) (minimal T')) (hn : 1 ≤ n)
    (h0 : T.numFreeCircles = 0) (h1 : T'.numFreeCircles = 1) (hf : L.IsChainMap n 1 (1 - n) f)
    (hpure : I.source.IsPure I.target f) (hne : ¬ L.IsNullHomotopic n 1 (1 - n) f) :
    ∃ g, L.symm.IsChainMap n 1 ((n : ℤ) - 1) g ∧ I.target.IsPure I.source g ∧
      L.source.IsNullHomotopic n 0 0 (g ∘ₗ f - LinearMap.id) := by
  have h : AddsCircles T T' := addsCircles_of_isEmpty h0
  obtain ⟨c, hc⟩ := exists_eq_smul_unit h hn
    (G := I.totalClass hf) (p := 1) (q := 1 - n) ⟨_, I.isTotalMorphism_component hf, rfl⟩
    (by simp [h1]) (by simp [h1])
  have hc0 : c ≠ 0 := fun h => I.totalClass_ne_zero hf hpure hne (by rw [hc, h, zero_smul])
  obtain ⟨g, hg, hg', e⟩ := I.symm.exists_isPure_totalClass_eq (p := 1) (q := (n : ℤ) - 1)
    (G := dot (ofCode n T') (monomial (AddsCircles.topExponent n) (C c⁻¹)) ≫ counit h hn) (by
      have t := IsHomogeneousClass.comp (X := ofCode n T')
        ⟨_, (minimal T').isTotalMorphism_scaleBy (hasTotalDegree_topMonomial hn h1 c⁻¹), rfl⟩
        (isHomogeneousClass_counit h hn)
      simp only [h1, Nat.cast_one, zero_add, mul_one] at t
      rwa [show (2 * ((n : ℤ) - 1) + (1 - n)) = (n : ℤ) - 1 by ring] at t)
  refine ⟨g, hg, hg', ?_⟩
  have t := I.isNullHomotopic_comp_symm hf hg (by decide) hpure hg' (P := 1)
    (hasTotalDegree_one.congr (by ring)) (by
      rw [e, hc, Linear.smul_comp, unit_comp_dot_comp_counit, smul_smul, mul_inv_cancel₀ hc0,
        one_smul, map_one]
      rfl)
  rw [show (1 - (n : ℤ)) + (n - 1) = 0 by ring, map_one,
    show LinkMarking.scale L.marking 1 = LinearMap.id from LinearMap.ext fun v =>
      one_smul L.marking.Ring v] at t
  exact t

/-- **A death has a pure right inverse** up to homotopy. -/
theorem exists_rightInverse_of_death (I : InnerTangle L (minimal T) (minimal T')) (hn : 1 ≤ n)
    (h1 : T.numFreeCircles = 1) (h0 : T'.numFreeCircles = 0) (hf : L.IsChainMap n 1 (1 - n) f)
    (hpure : I.source.IsPure I.target f) (hne : ¬ L.IsNullHomotopic n 1 (1 - n) f) :
    ∃ g, L.symm.IsChainMap n 1 ((n : ℤ) - 1) g ∧ I.target.IsPure I.source g ∧
      L.symm.source.IsNullHomotopic n 0 0 (f ∘ₗ g - LinearMap.id) := by
  have h : AddsCircles T' T := addsCircles_of_isEmpty h0
  obtain ⟨c, hc⟩ := exists_eq_smul_counit h hn
    (G := I.totalClass hf) (p := 1) (q := 1 - n) ⟨_, I.isTotalMorphism_component hf, rfl⟩
    (by simp [h1]) (by simp [h1])
  have hc0 : c ≠ 0 := fun h => I.totalClass_ne_zero hf hpure hne (by rw [hc, h, zero_smul])
  obtain ⟨g, hg, hg', e⟩ := I.symm.exists_isPure_totalClass_eq (p := 1) (q := (n : ℤ) - 1)
    (G := unit h ≫ dot (ofCode n T) (monomial (AddsCircles.topExponent n) (C c⁻¹))) (by
      have t := (isHomogeneousClass_unit h).comp (Z := ofCode n T)
        ⟨_, (minimal T).isTotalMorphism_scaleBy (hasTotalDegree_topMonomial hn h1 c⁻¹), rfl⟩
      simp only [h1, Nat.cast_one, add_zero, mul_one] at t
      rwa [show ((1 - n : ℤ) + 2 * ((n : ℤ) - 1)) = (n : ℤ) - 1 by ring] at t)
  refine ⟨g, hg, hg', ?_⟩
  have hf' : L.symm.symm.IsChainMap n 1 (1 - n) f := hf
  have t := I.symm.isNullHomotopic_comp_symm hg hf' (by decide) hg' hpure (P := 1)
    (hasTotalDegree_one.congr (by ring)) (by
      have e' : I.symm.symm.totalClass hf' = I.totalClass hf := rfl
      rw [e', e, hc, Linear.comp_smul, Category.assoc, unit_comp_dot_comp_counit, smul_smul,
        mul_inv_cancel₀ hc0, one_smul, map_one]
      rfl)
  rw [show (n : ℤ) - 1 + (1 - n) = 0 by ring, map_one,
    show LinkMarking.scale L.symm.marking 1 = LinearMap.id from LinearMap.ext fun v =>
      one_smul L.symm.marking.Ring v] at t
  exact t

end InnerTangle

end Canon.LinkHomology.KhovanovRozansky

end
