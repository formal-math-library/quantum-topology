/-
Isomorphisms over the integers from two-handles turned around carry the homogeneous generator to the
homogeneous generator, up to sign.
-/
import Canon.Lemmas.RefinedNotions.ClosedTwist.BijectiveHat
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.InjectiveMaps
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.SignedGenerator
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.TurnedChoice

/-!
# Isomorphisms over the integers from two-handles turned around

Let the plus groups over the integers of two structures be infinite cyclic.  The triangles of a
two-handle turned around from the one to the other give a map of the hat groups over the integers.
If it is an isomorphism, it carries the homogeneous generator to the homogeneous generator, up to
sign: modulo two it is injective, so it does so there, and it keeps the parity of classes.

## Main results

* `RefinedNotions.ClosedTwist.eq_or_eq_neg_of_bijective`: the algebra, for matrices of counts.
* `RefinedNotions.ClosedTwist.eq_or_eq_neg_of_isSignedUpperMap`: the value at the generator.
-/

open Set Function HeegaardFloer HeegaardFloer.AnalyticDiagram FloerAnalysis
open FloerAnalysis.FlavourLevels
open FurtherProofs.OpenBook ContactCurves.CobordismReduction
open FurtherProofs.ContactClass hiding integralGroup chainsOn
open HeegaardFloer.MaslovParity StatementNotions StatementNotions.StepParity
open RefinedNotions.OpenBookClass FurtherProofs.FloerNaturality
open FarFloer.ContactIndependence (TriangleOrientation IsIntegralTopGenerator middleCoefficient
  nearlySymmetricFor)
open FloerTheory.CorrectionTerm (reduceTwo)
open FloerTheory.TriangleEdges (tripleData)
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions.ClosedTwist

section Classes

variable {G G' : Type*} {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ} {c₂ : G → G → ℤ → ZMod 2}
  {c₂' : G' → G' → ℤ → ZMod 2} {f : G → G' → ℤ → ℤ} {f₂ : G → G' → ℤ → ZMod 2} {M : G → ℤ}
  {M' : G' → ℤ}

/-- The part of a map given by counts on some of the generators. -/
theorem partOn_comp_levelMap {R G₁ : Type*} [CommRing R] {L : Set ℤ} [Finite G'] {ν : G₁ → G'}
    (hν : Injective ν) {F : G → G' → ℤ → R} (hF : IsSummable F L) :
    partOn R L hν ∘ₗ levelMap F L = levelMap (fun x y => F x (ν y)) L := by
  have : Finite G₁ := Finite.of_injective ν hν
  exact LinearMap.ext fun v => Finsupp.ext fun ⟨y, i⟩ => (levelMap_apply hF v (ν y) i).trans
    (levelMap_apply (fun x y => hF x (ν y)) v y i).symm

/-- **Isomorphisms of hat groups over the integers** that come from a matrix of counts with one
parity.  They carry the homogeneous generator to the homogeneous generator, up to sign. -/
theorem eq_or_eq_neg_of_bijective [Finite G] [Finite G']
    (h₂ : ∀ x y n, (c x y n : ZMod 2) = c₂ x y n) (h₂' : ∀ x y n, (c' x y n : ZMod 2) = c₂' x y n)
    (hf : ∀ x y n, (f x y n : ZMod 2) = f₂ x y n) (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hneg' : ∀ x y n, n < 0 → c' x y n = 0) (hf0 : ∀ x y n, n < 0 → f₂ x y n = 0)
    (hsq : levelDifferential c Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels = 0)
    (hsq' : levelDifferential c' Flavour.plus.levels ∘ₗ
      levelDifferential c' Flavour.plus.levels = 0)
    (hF : IsEquivariantChainMap (lowerLevel (ZMod 2) G _) (levelDifferential c₂ Flavour.plus.levels)
      (lowerLevel (ZMod 2) G' _) (levelDifferential c₂' Flavour.plus.levels)
      (levelMap f₂ Flavour.plus.levels))
    {m : levelHomology c Flavour.hat.levels →ₗ[ℤ[X]] levelHomology c' Flavour.hat.levels}
    (hm : InducesOnHomology (levelMap f Flavour.hat.levels) m) (hb : Bijective m)
    (hc : LowersByOne M 2 c) (hc' : LowersByOne M' 2 c') {C : ℤˣ}
    (hC : ∀ x y n, f x y n ≠ 0 → (M' y).negOnePow = C * (M x).negOnePow)
    {r : G → G → Prop} {r' : G' → G' → Prop}
    (hr : ∀ x y, r x y → (M x).negOnePow = (M y).negOnePow)
    (hr' : ∀ x y, r' x y → (M' x).negOnePow = (M' y).negOnePow)
    (p : levelHomology c Flavour.plus.levels ≃+ ℤ) (p' : levelHomology c' Flavour.plus.levels ≃+ ℤ)
    {a : levelHomology c Flavour.hat.levels} (ha : IsHomogeneousGenerator.model c r a)
    {b : levelHomology c' Flavour.hat.levels} (hb' : IsHomogeneousGenerator.model c' r' b) :
    m a = b ∨ m a = -b := by
  have hne : ∀ {x : ℤ} {z : ZMod 2}, (x : ZMod 2) = z → z ≠ 0 → x ≠ 0 := by
    rintro x z rfl hz rfl
    exact hz Int.cast_zero
  have hz : ∀ x y n, n < 0 → c₂ x y n = 0 := fun x y n hn => by
    rw [← h₂, hneg x y n hn, Int.cast_zero]
  have hz' : ∀ x y n, n < 0 → c₂' x y n = 0 := fun x y n hn => by
    rw [← h₂', hneg' x y n hn, Int.cast_zero]
  have hs : ShiftsParts hc hc' m := .of_inducesOnHomology (s := if C = 1 then 0 else 1) hm
    fun x y n hn => by
      rw [modEq_two_iff, Int.negOnePow_sub, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one,
        hC x y n hn, mul_comm]
      congr 1
      split_ifs with h
      · simp [h]
      · simp [(Int.units_eq_one_or _).resolve_left h]
  -- the map modulo two
  obtain ⟨m₂, hm₂⟩ := exists_inducesOnHomology (cG := c₂) (cG' := c₂')
    (f := levelMap f₂ Flavour.hat.levels) (LinearMap.ext fun w => by
      obtain ⟨v, rfl⟩ := mapTwo_surjective w
      have h1 := LinearMap.congr_fun hm.1 v
      simp only [LinearMap.comp_apply] at h1 ⊢
      rw [← mapTwo_levelDifferential h₂, ← mapTwo_levelMap_hat fun x y => hf x y 0, h1,
        mapTwo_levelDifferential h₂', mapTwo_levelMap_hat fun x y => hf x y 0])
    (by rw [lowerLevel_hat_eq_zero, lowerLevel_hat_eq_zero, LinearMap.comp_zero,
      LinearMap.zero_comp])
  obtain ⟨g, hg, -⟩ := existsUnique_isModTwoReduction_hat h₂ a
  obtain ⟨g', hg', -⟩ := existsUnique_isModTwoReduction_hat h₂' b
  have hgg : m₂ g = g' := eq_of_injective hz hz'
    (levelDifferential_comp_self_of_reduces h₂ hneg hsq)
    (levelDifferential_comp_self_of_reduces h₂' hneg' hsq') injective_id (fun _ _ _ => rfl)
    (fun _ z hz => absurd ⟨z, rfl⟩ hz) hf0 hF hm₂
    (injective_of_bijective h₂ h₂' (fun x y => hf x y 0) (hatDifferential_comp_self hneg hsq)
      (hatDifferential_comp_self hneg' hsq') hm hb hm₂)
    (ι := LinearMap.id) (by
      rw [show chainsOn (ZMod 2) Flavour.hat.levels id = LinearMap.id from by
        rw [chainsOn, Prod.map_id, Finsupp.lmapDomain_id]]
      exact .id)
    (fun x y n h => negOnePow_eq_neg hc' (hne (h₂' x y n) h))
    (fun x y n h => hC x y n (hne (hf x y n) h)) hr hr'
    (isHomogeneousGenerator_of_isModTwoReduction h₂ hneg hsq p ha hg)
    (ne_zero_of_isModTwoReduction h₂ hneg hsq p ha hg)
    (isHomogeneousGenerator_of_isModTwoReduction h₂' hneg' hsq' p' hb' hg') rfl
  exact eq_or_eq_neg_of_shiftsParts hneg hsq hneg' hsq'
    (fun x y n h => hc' x y n (hne (h₂' x y n) h)) h₂' (F := .ofBijective m hb) hs hr hr' ha hb' p'
    (hgg ▸ isModTwoReduction_of_induces (fun x y => hf x y 0) hm hm₂ hg) hg'

end Classes

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {Z : BasedCobordism X X₀} {c : X.carrier × unitInterval → Z.bordism.carrier}
  {h : Z.IsTwoHandle T c} {k : (reversed X₀).SpinClass} {s : (reversed X).SpinClass}
  {n₀ : FloerVertex (reversed X₀) .hat k} {n : FloerVertex (reversed X) .hat s}
  {o₀ : n₀.diagram.Orientations} {o : n.diagram.Orientations}

/-- **The triangles over the integers** change the signs of all generators alike. -/
theorem exists_torusSign_of_middleCoefficient {D₀ : AnalyticDiagram (reversed X₀).orientation}
    {J₀ : D₀.StructurePath} {D : AnalyticDiagram (reversed X).orientation} {J : D.StructurePath}
    (σ : TurnedTwoHandleTriple h D₀ J₀ D J) {Q : D₀.StructurePath} {o₀ : D₀.Orientations}
    {oβ : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
      (torus (range ∘ D₀.upper)) (torus (range ∘ σ.third))}
    {θ : ↥(torus (range ∘ D₀.upper) ∩ torus (range ∘ σ.third)) × ↥(Iic (0 : ℤ)) →₀ ℤ}
    (hθ : IsIntegralTopGenerator (range ∘ D₀.upper) (range ∘ σ.third) D₀.basepoint σ.marked oβ Q θ)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) D₀.SymProduct)}
    {oγ : CoherentOrientation 𝒥 (torus (range ∘ D₀.lower)) (torus (range ∘ σ.third))}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) D₀.SymProduct)}
    (τ : TriangleOrientation o₀ oβ oγ J₀ Q σ.output 𝒦 ∅)
    {L : EndomorphismFamily 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) D₀.SymProduct} :
    ∃ C : ℤˣ, ∀ (x : D₀.Generator) (y : D.Generator) i,
      middleCoefficient τ D₀.basepoint L σ.surfaceEquiv.1 θ 1 x y.1 i ≠ 0 →
        torusSign D.lower D.upper y = C * torusSign D₀.lower D₀.upper x := by
  classical
  obtain ⟨-, -, -, hb, -⟩ := circles D₀
  obtain ⟨C₁, h₁⟩ := torusSign_eq_of_isIntegralTopGenerator hb
    (Diag.isCurveFamily_of_isSmoothEmbedding σ.third_isSmoothEmbedding σ.third_disjoint)
    σ.transverse_upper hθ
  obtain ⟨C, hC⟩ := exists_torusSign_of_triangle σ
  refine ⟨C * C₁, fun x y i hne => ?_⟩
  obtain ⟨v, hv⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hne)
  rw [ite_eq_right_iff, not_forall] at hv
  obtain ⟨hcv, hv⟩ := hv
  obtain ⟨q, hq, hqn⟩ := StepParity.exists_mem_support_of_sum_ne_zero (right_ne_zero_of_mul hv)
  obtain ⟨ψ, hψ⟩ := StepParity.exists_class_of_levelCount τ hqn
  exact h₁ q hq ▸ hC hψ hcv

/-- **The coefficients of the map over the integers** of a two-handle turned around and their
reductions. -/
theorem exists_coefficients_of_isSignedUpperMap
    (σ : TurnedTwoHandleTriple h n₀.diagram n₀.path n.diagram n.path)
    {e : integralGroup n₀ o₀ →ₗ[ℤ[X]] integralGroup n o}
    (he : IsSignedUpperMap.ofTriple (X := reversed X₀) (X' := reversed X) σ.toTripleData σ.output
      σ.surfaceEquiv.1 o₀ o e) :
    ∃ (f : n₀.diagram.spinGenerators k → n.diagram.spinGenerators s → ℤ → ℤ)
      (f₂ : n₀.diagram.spinGenerators k → n.diagram.spinGenerators s → ℤ → ZMod 2) (C : ℤˣ),
      (∀ x y i, (f x y i : ZMod 2) = f₂ x y i) ∧ (∀ x y i, i < 0 → f₂ x y i = 0) ∧
      IsEquivariantChainMap (lowerLevel (ZMod 2) _ Flavour.plus.levels)
        (levelDifferential (twoCoefficient n₀.diagram n₀.path (n₀.diagram.spinGenerators k))
          Flavour.plus.levels) (lowerLevel (ZMod 2) _ Flavour.plus.levels)
        (levelDifferential (twoCoefficient n.diagram n.path (n.diagram.spinGenerators s))
          Flavour.plus.levels) (levelMap f₂ Flavour.plus.levels) ∧
      InducesOnHomology (levelMap f Flavour.hat.levels) e ∧
      ∀ x y i, f x y i ≠ 0 → torusSign n.diagram.lower n.diagram.upper y.1 =
        C * torusSign n₀.diagram.lower n₀.diagram.upper x.1 := by
  have := AnalyticBridge.finite_generator n.diagram
  have hd := pos_of_turnedTwoHandle σ
  have hd' := pos_of_turnedTwoHandle' σ
  have hJ₀ := FloerTheory.GenericPaths.isRegular_of_mem hd n₀.mem_generic
  have hJ := FloerTheory.GenericPaths.isRegular_of_mem hd' n.mem_generic
  have hcl := HeegaardFloer.isClassClosed_spinGenerators hd k
  obtain ⟨Q, oβ, oγ, θ, τ, L, hQ, hθ, hL, hF⟩ := exists_regularChoice σ hJ₀ hJ he
  have hT : IsTurnedTriangle σ hd Q (reduceTwo _ θ) L :=
    ⟨hQ, isTopGenerator_of_isIntegralTopGenerator (tripleData σ.toTripleData hd) (j := 1) (l := 2)
      (by decide) rfl 0 (isAdmissible_triple σ hd) (hasSubordinatePosition_turned σ hd) hQ hθ, hL⟩
  obtain ⟨C, hC⟩ := exists_torusSign_of_middleCoefficient σ hθ τ (L := L)
  have hf0 := hT.coefficient_of_neg σ hcl
  refine ⟨_, fun x y i => σ.coefficient L (reduceTwo _ θ) (n₀.diagram.spinGenerators k)
    (n.diagram.spinGenerators s) x y i, C,
    fun x y i => cast_middleCoefficient σ hd hd' hJ₀ hJ hQ hL τ θ x y i,
    fun x y i hi => hf0 x ⟨y.1, trivial⟩ i hi, ?_, hF, fun x y i => hC x.1 y.1 i⟩
  have hf := hT.isEquivariantChainMap σ hJ₀ hJ hcl (f := .plus)
    fun h => absurd (show (0 : ℤ) ≤ -1 from h) (by norm_num)
  have hpart := (isEquivariantChainMap_of_part (L := Flavour.plus.levels)
    (c := twoCoefficient n.diagram n.path (n.diagram.spinGenerators s))
    (c' := twoCoefficient n.diagram n.path univ) (injective_member n) (fun _ _ _ => rfl)
    fun x _ hz => levelCount_member n x hz).2
  exact (congrArg (IsEquivariantChainMap _ _ _ _ ·) (partOn_comp_levelMap (injective_member n)
    (isSummable_hat_plus hf0).2)).mp (hpart.comp hf)

/-- **Isomorphisms over the integers from two-handles turned around** carry the homogeneous
generator to the homogeneous generator, up to sign. -/
theorem eq_or_eq_neg_of_isSignedUpperMap
    (σ : TurnedTwoHandleTriple h n₀.diagram n₀.path n.diagram n.path)
    {e : integralGroup n₀ o₀ →ₗ[ℤ[X]] integralGroup n o}
    (he : IsSignedUpperMap.ofTriple (X := reversed X₀) (X' := reversed X) σ.toTripleData σ.output
      σ.surfaceEquiv.1 o₀ o e) (hb : Bijective e)
    (p₀ : n₀.diagram.integralHomology o₀ n₀.path .plus (n₀.diagram.spinGenerators k) ≃+ ℤ)
    (p : n.diagram.integralHomology o n.path .plus (n.diagram.spinGenerators s) ≃+ ℤ)
    {a : integralGroup n₀ o₀}
    (ha : n₀.diagram.IsHomogeneousGenerator o₀ n₀.path (n₀.diagram.spinGenerators k) a)
    {b : integralGroup n o}
    (hb' : n.diagram.IsHomogeneousGenerator o n.path (n.diagram.spinGenerators s) b) :
    e a = b ∨ e a = -b := by
  have := AnalyticBridge.finite_generator n₀.diagram
  have := AnalyticBridge.finite_generator n.diagram
  obtain ⟨f, f₂, C, hf, hf0, hf₂, hF, hC⟩ := exists_coefficients_of_isSignedUpperMap σ he
  have hC' : ∀ x y i, f x y i ≠ 0 → (parity y.1).negOnePow = C * (parity x.1).negOnePow :=
    fun x y i hne => by rw [negOnePow_parity, negOnePow_parity, hC x y i hne]
  have hd := pos_of_turnedTwoHandle σ
  have hd' := pos_of_turnedTwoHandle' σ
  exact eq_or_eq_neg_of_bijective (c := StepParity.diskCoefficient o₀ n₀.path _)
    (c' := StepParity.diskCoefficient o n.path _) (FloerTheory.ContactClass.countsReduce_vertex n₀ o₀)
    (FloerTheory.ContactClass.countsReduce_vertex n o) hf (fun _ _ _ hn => if_pos hn)
    (fun _ _ _ hn => if_pos hn) hf0 (levelDifferential_plus_comp_self_of_antichain
      (FloerTheory.GenericPaths.isRegular_of_mem hd n₀.mem_generic)
      (FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor hd n₀.isAdmissible) o₀)
    (levelDifferential_plus_comp_self_of_antichain
      (FloerTheory.GenericPaths.isRegular_of_mem hd' n.mem_generic)
      (FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor hd' n.isAdmissible) o)
    hf₂ hF hb (lowersByOne o₀ n₀.path _) (lowersByOne o n.path _) hC' negOnePow_parity_eq
    negOnePow_parity_eq p₀ p ha hb'

end RefinedNotions.ClosedTwist

end
