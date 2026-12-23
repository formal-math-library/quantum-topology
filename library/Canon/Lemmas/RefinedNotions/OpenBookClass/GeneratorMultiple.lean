/-
Isomorphisms of hat groups over the integers and the homogeneous generators.
-/
import Batteries.Tactic.OpenPrivate
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.FurtherNotions.ContactClass.ReducedGenerator
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.PlusReduction
import Canon.Lemmas.StatementNotions.SignedStepMap.Parity

/-!
# The homogeneous generator under isomorphisms of hat groups

Let the plus homology of two complexes over the integers be infinite cyclic, with homogeneous
generators of level zero.  An isomorphism of the hat groups that keeps the parity of classes carries
the one generator to the other one, up to sign, when it does so modulo two.

## Main results

* `RefinedNotions.OpenBookClass.exists_smul_eq_of_homologyPart`: classes of the parity of the generator
  are multiples of it.
* `RefinedNotions.OpenBookClass.isModTwoReduction_homologyPart`: reduction keeps the parts.
* `RefinedNotions.OpenBookClass.eq_or_eq_neg_of_shiftsParts`: the image of the generator.
-/

open HeegaardFloer HeegaardFloer.AnalyticDiagram HeegaardFloer.PolynomialHomology FloerAnalysis
open ContactCurves.CobordismReduction FurtherNotions.ContactClass FurtherProofs.ContactClass
open FurtherProofs.OpenBook
open scoped Polynomial

open private FlavourLevels.commute_hat_plus from Canon.Lemmas.FloerAnalysis.Flavours.LevelExact

noncomputable section

namespace RefinedNotions.OpenBookClass

section Parts

variable {R : Type*} [CommRing R] {G : Type*} {M : G → ℤ} {N : ℕ} {c : G → G → ℤ → R}

/-- The parts of a class depend on the degree modulo `N` alone. -/
theorem homologyPart_congr (hc : LowersByOne M N c) {k l : ℤ} (h : k ≡ l [ZMOD (N : ℤ)])
    (e : levelHomology c Flavour.hat.levels) : homologyPart hc k e = homologyPart hc l e := by
  obtain ⟨v, hv, rfl⟩ := exists_hatClass_eq e
  rw [homologyPart_hatClass, homologyPart_hatClass]
  refine hatClass_congr (Finsupp.ext fun p => ?_)
  change Finsupp.filter _ v p = Finsupp.filter _ v p
  simp only [Finsupp.filter_apply]
  exact if_congr ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩ rfl rfl

/-- A class that is not zero has one degree at most. -/
theorem modEq_of_homologyPart (hc : LowersByOne M N c) {k l : ℤ}
    {e : levelHomology c Flavour.hat.levels} (he : e ≠ 0) (hk : homologyPart hc k e = e)
    (hl : homologyPart hc l e = e) : k ≡ l [ZMOD (N : ℤ)] := by
  by_contra hkl
  refine he ?_
  obtain ⟨v, hv, rfl⟩ := exists_hatClass_eq e
  rw [← hl, ← hk, homologyPart_hatClass, homologyPart_hatClass]
  refine (hatClass_congr (hw := map_zero _) (Finsupp.ext fun p => ?_)).trans
    ((cycleClass_eq_zero _).2 ⟨0, map_zero _⟩)
  change Finsupp.filter _ (Finsupp.filter _ v) p = 0
  simp only [Finsupp.filter_apply]
  split_ifs with h h'
  exacts [absurd (h'.symm.trans h) hkl, rfl, rfl]

end Parts

variable {G : Type*} {c : G → G → ℤ → ℤ} {c₂ : G → G → ℤ → ZMod 2} {M : G → ℤ} {N : ℕ}

/-- **Reduction modulo two** keeps the parts of a class. -/
theorem isModTwoReduction_homologyPart (hc : LowersByOne M N c) (hc₂ : LowersByOne M N c₂) (k : ℤ)
    {h : levelHomology c Flavour.hat.levels} {g : levelHomology c₂ Flavour.hat.levels}
    (hg : IsModTwoReduction h g) :
    IsModTwoReduction (homologyPart hc k h) (homologyPart hc₂ k g) := by
  obtain ⟨⟨v, hv⟩, ⟨w, hw⟩, rfl, hvw, rfl⟩ := hg
  obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective v
  obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective w
  simp only [LinearEquiv.symm_apply_apply] at hvw
  have hv0 := (mem_stableCycles (commute_lowerLevel_hat c)).1 hv
  have hw0 := (mem_stableCycles (commute_lowerLevel_hat c₂)).1 hw
  refine ⟨⟨_, (mem_stableCycles (commute_lowerLevel_hat c)).2
    (hc.levelDifferential_chainPart k hv0)⟩, ⟨_, (mem_stableCycles (commute_lowerLevel_hat c₂)).2
    (hc₂.levelDifferential_chainPart k hw0)⟩, (homologyPart_hatClass hc k v hv0).symm, ?_,
    (homologyPart_hatClass hc₂ k w hw0).symm⟩
  subst hvw
  simp only [LinearEquiv.symm_apply_apply]
  refine Finsupp.ext fun p => ?_
  change Finsupp.filter _ _ p = ((Finsupp.filter _ v p : ℤ) : ZMod 2)
  simp only [Finsupp.filter_apply, Finsupp.mapRange_apply]
  split_ifs
  exacts [rfl, Int.cast_zero.symm]

/-- A differential that lowers the degree by one modulo two changes the sign of the parity. -/
theorem negOnePow_eq_neg (hc : LowersByOne M 2 c) {x y : G} {n : ℤ} (h : c x y n ≠ 0) :
    (M y).negOnePow = -(M x).negOnePow := by
  have h1 := StatementNotions.StepParity.modEq_two_iff.1 (hc x y n h)
  rwa [Int.negOnePow_sub, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one, Int.negOnePow_neg,
    Int.negOnePow_one, mul_neg_one] at h1

/-- The generators of a part have its sign. -/
theorem negOnePow_of_mem_support {k : ℤ} {v : G × Flavour.hat.levels →₀ ℤ}
    {q : G × Flavour.hat.levels} (hq : q ∈ (chainPart M 2 k v).support) :
    (M q.1).negOnePow = k.negOnePow := by
  have h1 := StatementNotions.StepParity.modEq_two_iff.1 (Finset.mem_filter.1 hq).2
  rwa [levelDegree, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one] at h1

variable [Finite G]

/-- Cycles of one class generate the plus homology together. -/
theorem generatesPlus_congr (hneg : ∀ x y n, n < 0 → c x y n = 0)
    {v w s : G × Flavour.hat.levels →₀ ℤ} (h : GeneratesPlus c v)
    (hs : levelDifferential c Flavour.hat.levels s = w - v) : GeneratesPlus c w := fun u hu => by
  obtain ⟨k, b, hb⟩ := h u hu
  refine ⟨k, b - k • hatPlus G s, ?_⟩
  rw [map_sub, map_zsmul, ← hatPlus_levelDifferential hneg, hs, hb, map_sub, smul_sub]
  abel

/-- **The classes of the parity of the generator** are multiples of it. -/
theorem exists_smul_eq_of_homologyPart (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : levelDifferential c Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels = 0)
    (hc : LowersByOne M 2 c) {r : G → G → Prop} {g x : levelHomology c Flavour.hat.levels}
    (hg : IsHomogeneousGenerator.model c r g) {k : ℤ} (hgk : homologyPart hc k g = g)
    (hxk : homologyPart hc k x = x) : ∃ l : ℤ, Polynomial.C l • g = x := by
  obtain ⟨v, hv, rfl, -, hgen⟩ := exists_generatesPlus hneg hg
  obtain ⟨v', hv', rfl⟩ := exists_hatClass_eq x
  obtain ⟨s, hs⟩ := FloerAnalysis.PolynomialHomology.sub_mem_range (commute_lowerLevel_hat c)
    ((homologyPart_hatClass hc k v hv).symm.trans hgk)
  have hgen₁ := generatesPlus_congr hneg hgen hs
  obtain ⟨l, t, ht⟩ := hgen₁.exists_eq_sub_smul (p := fun x => (M x).negOnePow) hneg
    (fun x y n => negOnePow_eq_neg hc) hsq (fun q => negOnePow_of_mem_support) hgen₁
    (fun q => negOnePow_of_mem_support) (fun q => negOnePow_of_mem_support)
    (hc.levelDifferential_chainPart k hv')
  have e := hgk.symm.trans (homologyPart_hatClass hc k v hv)
  exact ⟨l, (congrArg (Polynomial.C l • ·) e).trans
    ((C_smul_cycleClass (commute_lowerLevel_hat c) l (hc.levelDifferential_chainPart k hv)).trans
      ((cycleClass_eq (commute_lowerLevel_hat c) ⟨-t, by rw [map_neg, ht, neg_sub]⟩).trans
        ((homologyPart_hatClass hc k v' hv').symm.trans hxk)))⟩

/-- The homogeneous generator has infinite order when the plus homology is infinite cyclic. -/
theorem eq_zero_of_smul_eq_zero (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (e : levelHomology c Flavour.plus.levels ≃+ ℤ) {r : G → G → Prop}
    {g : levelHomology c Flavour.hat.levels} (hg : IsHomogeneousGenerator.model c r g) {l : ℤ}
    (h : Polynomial.C l • g = 0) : l = 0 := by
  have hcomm := FlavourLevels.commute_hat_plus (R := ℤ) hneg
  obtain ⟨g₀, hg₀⟩ := exists_isFreeGenerator hcomm.2 e
  obtain ⟨t, ht, rfl, -, u, b, hb⟩ := (model_iff hneg hg₀).1 hg
  obtain ⟨s, hs⟩ := (cycleClass_eq_zero _).1 ((C_smul_cycleClass hcomm.1 l ht).symm.trans h)
  have h1 := hg₀.eq_zero (n := l * u) (b := hatPlus G s - l • b) (by
    rw [map_sub, map_zsmul, ← hatPlus_levelDifferential hneg, hs, hb, map_zsmul, smul_sub,
      smul_smul]
    abel)
  exact (mul_eq_zero.1 h1).resolve_right u.ne_zero

/-- The homogeneous generator has one parity. -/
theorem exists_homologyPart_eq (hneg : ∀ x y n, n < 0 → c x y n = 0) (hc : LowersByOne M 2 c)
    {r : G → G → Prop} (hr : ∀ x y, r x y → (M x).negOnePow = (M y).negOnePow)
    {g : levelHomology c Flavour.hat.levels} (hg : IsHomogeneousGenerator.model c r g) :
    ∃ k, homologyPart hc k g = g := by
  obtain ⟨v, hv, rfl, h, -⟩ := exists_generatesPlus hneg hg
  obtain ⟨k, hk⟩ : ∃ k, ∀ q ∈ v.support, levelDegree M q ≡ k [ZMOD ((2 : ℕ) : ℤ)] := by
    rcases v.support.eq_empty_or_nonempty with h0 | ⟨q, hq⟩
    · exact ⟨0, by simp [h0]⟩
    · refine ⟨levelDegree M q, fun q' hq' => StatementNotions.StepParity.modEq_two_iff.2 ?_⟩
      rw [levelDegree, levelDegree, Int.negOnePow_add, Int.negOnePow_add, Int.negOnePow_two_mul,
        Int.negOnePow_two_mul, mul_one, mul_one]
      exact hr _ _ (h q' hq' q hq)
  exact ⟨k, (homologyPart_hatClass hc k v hv).trans (hatClass_congr (hw := hv)
    ((Finsupp.filter_eq_self_iff _ _).2 fun q hq => hk q (Finsupp.mem_support_iff.2 hq)))⟩

variable {G' : Type*} [Finite G'] {c' : G' → G' → ℤ → ℤ} {c₂ : G' → G' → ℤ → ZMod 2} {M' : G' → ℤ}

/-- **The homogeneous generator under isomorphisms.** An isomorphism of hat groups that keeps the
parity of classes carries the homogeneous generator to that of the other complex, up to sign, when
it does so modulo two. -/
theorem eq_or_eq_neg_of_shiftsParts (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : levelDifferential c Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels = 0)
    (hneg' : ∀ x y n, n < 0 → c' x y n = 0) (hsq' : levelDifferential c' Flavour.plus.levels ∘ₗ
      levelDifferential c' Flavour.plus.levels = 0)
    {hc : LowersByOne M 2 c} {hc' : LowersByOne M' 2 c'} (hc₂ : LowersByOne M' 2 c₂)
    (h₂ : ∀ x y n, (c' x y n : ZMod 2) = c₂ x y n)
    {F : levelHomology c Flavour.hat.levels ≃ₗ[ℤ[X]] levelHomology c' Flavour.hat.levels}
    (hF : ShiftsParts hc hc' F.toLinearMap) {r : G → G → Prop} {r' : G' → G' → Prop}
    (hr : ∀ x y, r x y → (M x).negOnePow = (M y).negOnePow)
    (hr' : ∀ x y, r' x y → (M' x).negOnePow = (M' y).negOnePow)
    {g : levelHomology c Flavour.hat.levels} (hg : IsHomogeneousGenerator.model c r g)
    {g' : levelHomology c' Flavour.hat.levels} (hg' : IsHomogeneousGenerator.model c' r' g')
    (e : levelHomology c' Flavour.plus.levels ≃+ ℤ) {b : levelHomology c₂ Flavour.hat.levels}
    (hb : IsModTwoReduction (F g) b) (hb' : IsModTwoReduction g' b) : F g = g' ∨ F g = -g' := by
  obtain ⟨k, hk⟩ := exists_homologyPart_eq hneg hc hr hg
  obtain ⟨k', hk'⟩ := exists_homologyPart_eq hneg' hc' hr' hg'
  obtain ⟨s, hs⟩ := hF
  have hks : homologyPart hc' (k + s) (F g) = F g := (hs k g).symm.trans (congrArg F hk)
  -- modulo two the image has the parity of the generator
  have key : ∀ {x l}, IsModTwoReduction x b → homologyPart hc' l x = x → homologyPart hc₂ l b = b :=
    fun {x l} hx hl => (existsUnique_isModTwoReduction_hat h₂ (homologyPart hc' l x)).unique
      (isModTwoReduction_homologyPart hc' hc₂ l hx) (hl.symm ▸ hx)
  have hmod := modEq_of_homologyPart hc₂ (ne_zero_of_isModTwoReduction h₂ hneg' hsq' e hg' hb')
    (key hb hks) (key hb' hk')
  -- so each is a multiple of the other
  obtain ⟨l, hl⟩ := exists_smul_eq_of_homologyPart hneg' hsq' hc' hg' hk'
    ((homologyPart_congr hc' hmod _).symm.trans hks)
  obtain ⟨l', hl'⟩ := exists_smul_eq_of_homologyPart (x := F.symm g') hneg hsq hc hg hk
    (F.injective ((hs k _).trans (by simp [homologyPart_congr hc' hmod, hk'])))
  have h1 : Polynomial.C (l' * l - 1) • g' = 0 := by
    have h2 : Polynomial.C l' • F g = g' := by rw [← map_smul, hl', F.apply_symm_apply]
    rw [map_sub, map_mul, map_one, sub_smul, one_smul, mul_smul, hl, h2, sub_self]
  have h2 := eq_zero_of_smul_eq_zero hneg' e hg' h1
  rw [← hl]
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one_right l' (by omega : l' * l = 1)) with rfl | rfl
  · simp
  · simp

end RefinedNotions.OpenBookClass

end
