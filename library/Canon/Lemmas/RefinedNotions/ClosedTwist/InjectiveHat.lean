/-
Injective maps of hat groups do not kill the generator of the plus group.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.HatPart
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.PlusReduction

/-!
# Injective maps of hat groups

A class of level zero generates the plus homology and is not zero.  Then the variable is zero on the
plus homology, so the class is not a multiple of the variable and its value under the connecting map
to the hat homology is not zero.  A map of plus complexes whose part at the level zero is injective
on homology carries it to the value at the image of the class.  So this image is not zero in the
plus homology.

## Main results

* `RefinedNotions.ClosedTwist.isHomogeneousGenerator_iff`: classes of level zero that generate the plus
  homology, in terms of cycles.
* `RefinedNotions.ClosedTwist.hatPlus_notMem_range`: the image of the class.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels RefinedNotions.OpenBookClass
open HeegaardFloer.AnalyticDiagram HeegaardFloer.PolynomialHomology

noncomputable section

namespace RefinedNotions.ClosedTwist

variable {R G G' : Type*} [CommRing R]

/-- A generator has no other coordinates. -/
private theorem single_apply_of_ne {α : Type*} {a b : α} (h : a ≠ b) (r : R) :
    Finsupp.single a r b = 0 := by
  first
  | exact Finsupp.single_eq_of_ne h
  | exact Finsupp.single_eq_of_ne h.symm

/-- The variable lowers the level of a generator. -/
private theorem lowerLevel_single_of_mem {L : Set ℤ} (p : G × L) (r : R)
    (h : (p.2 : ℤ) - 1 ∈ L) :
    lowerLevel R G L (Finsupp.single p r) = Finsupp.single (p.1, ⟨(p.2 : ℤ) - 1, h⟩) r := by
  simp only [lowerLevel, Finsupp.linearCombination_single]
  rw [dif_pos h, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The variable is zero on a generator of lowest level. -/
private theorem lowerLevel_single_of_notMem {L : Set ℤ} (p : G × L) (r : R)
    (h : (p.2 : ℤ) - 1 ∉ L) : lowerLevel R G L (Finsupp.single p r) = 0 := by
  simp only [lowerLevel, Finsupp.linearCombination_single]
  rw [dif_neg h, smul_zero]

/-- A coordinate of a multiple of the variable. -/
private theorem lowerLevel_apply_of_mem {L : Set ℤ} (v : G × L →₀ R) (y : G) (k : L)
    (h : (k : ℤ) + 1 ∈ L) :
    lowerLevel R G L v (y, k) = v (y, ⟨(k : ℤ) + 1, h⟩) := by
  have key : (Finsupp.lapply (y, k) : (G × L →₀ R) →ₗ[R] R) ∘ₗ lowerLevel R G L =
      Finsupp.lapply (y, ⟨(k : ℤ) + 1, h⟩) := by
    refine Finsupp.lhom_ext fun p r => ?_
    change lowerLevel R G L (Finsupp.single p r) (y, k) =
      Finsupp.single p r (y, ⟨(k : ℤ) + 1, h⟩)
    by_cases e : p = (y, ⟨(k : ℤ) + 1, h⟩)
    · subst e
      have hk : (k : ℤ) + 1 - 1 = k := add_sub_cancel_right _ _
      have hm : (k : ℤ) + 1 - 1 ∈ L := by
        rw [hk]
        exact k.2
      have hq : ((y, ⟨(k : ℤ) + 1 - 1, hm⟩) : G × L) = (y, k) := Prod.ext rfl (Subtype.ext hk)
      have h1 : Finsupp.single ((y, ⟨(k : ℤ) + 1 - 1, hm⟩) : G × L) r (y, k) = r := by
        rw [hq, Finsupp.single_eq_same]
      rw [lowerLevel_single_of_mem (y, ⟨(k : ℤ) + 1, h⟩) r hm]
      exact h1.trans Finsupp.single_eq_same.symm
    · rw [single_apply_of_ne e r]
      by_cases hp : (p.2 : ℤ) - 1 ∈ L
      · rw [lowerLevel_single_of_mem p r hp]
        refine single_apply_of_ne (fun e' => e ?_) r
        have e1 := congrArg Prod.fst e'
        have e2 := congrArg (fun q : G × L => (q.2 : ℤ)) e'
        have e3 : (p.2 : ℤ) - 1 = k := e2
        have e4 : (p.2 : ℤ) = (k : ℤ) + 1 := by omega
        exact Prod.ext e1 (Subtype.ext e4)
      · have e0 := congrArg (fun w : G × L →₀ R => w (y, k)) (lowerLevel_single_of_notMem p r hp)
        exact e0
  exact LinearMap.congr_fun key v

/-- A coordinate of the differential on a generator, on levels that are not negative. -/
private theorem levelDifferential_single_coord [Finite G] {c : G → G → ℤ → R} {L : Set ℤ}
    (hc : ∀ x y n, n < 0 → c x y n = 0) (hL : ∀ k ∈ L, (0 : ℤ) ≤ k) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset (((Set.finite_univ (α := G)).prod
      (Set.finite_Icc (0 : ℤ) (i : ℤ))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp => ?_
    · intro p _ q _ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext h1 (Subtype.ext h2)
    · have hle : (p.2 : ℤ) ≤ i := by
        by_contra hlt
        have h0 : c x p.1 ((i : ℤ) - p.2) = 0 := hc _ _ _ (by omega)
        refine Function.mem_support.1 hp ?_
        show Finsupp.single p (c x p.1 ((i : ℤ) - p.2)) = 0
        rw [h0, Finsupp.single_zero]
      exact Set.mem_preimage.2 (Set.mk_mem_prod (Set.mem_univ _)
        (Set.mem_Icc.2 ⟨hL _ p.2.2, hle⟩))
  have e : levelDifferential c L (Finsupp.single (x, i) r) =
      r • finsum fun p : G × L => Finsupp.single p (c x p.1 ((i : ℤ) - p.2)) :=
    Finsupp.linearCombination_single ..
  have h2 := (Finsupp.applyAddHom (y, k) : (G × L →₀ R) →+ R).map_finsum hs
  have h3 : (finsum fun p : G × L => Finsupp.single p (c x p.1 ((i : ℤ) - p.2))) (y, k) =
      finsum fun p : G × L => Finsupp.single p (c x p.1 ((i : ℤ) - p.2)) (y, k) := h2
  have h4 := finsum_eq_single
    (fun p : G × L => Finsupp.single p (c x p.1 ((i : ℤ) - p.2)) (y, k)) (y, k)
    fun p hp => single_apply_of_ne hp _
  have h5 : Finsupp.single ((y, k) : G × L) (c x y ((i : ℤ) - k)) (y, k) =
      c x y ((i : ℤ) - k) := Finsupp.single_eq_same
  rw [e, Finsupp.smul_apply, smul_eq_mul, h3]
  exact congrArg (fun z : R => r * z) (h4.trans h5)

/-- On hat and on plus the variable commutes with the differential. -/
private theorem commute_hat_plus [Finite G] {c : G → G → ℤ → R}
    (hc : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel R G Flavour.hat.levels) (levelDifferential c Flavour.hat.levels) ∧
      Commute (lowerLevel R G Flavour.plus.levels) (levelDifferential c Flavour.plus.levels) := by
  constructor
  · have h0 : lowerLevel R G Flavour.hat.levels = 0 := by
      refine Finsupp.lhom_ext fun p r => ?_
      have hp : (p.2 : ℤ) = 0 := p.2.2
      have hn : (p.2 : ℤ) - 1 ∉ Flavour.hat.levels := fun h => by
        have h' : (p.2 : ℤ) - 1 = 0 := h
        omega
      exact lowerLevel_single_of_notMem p r hn
    have hz : ∀ v, lowerLevel R G Flavour.hat.levels v = 0 := fun v => LinearMap.congr_fun h0 v
    show lowerLevel R G Flavour.hat.levels * levelDifferential c Flavour.hat.levels =
      levelDifferential c Flavour.hat.levels * lowerLevel R G Flavour.hat.levels
    refine LinearMap.ext fun v => ?_
    change lowerLevel R G Flavour.hat.levels (levelDifferential c Flavour.hat.levels v) =
      levelDifferential c Flavour.hat.levels (lowerLevel R G Flavour.hat.levels v)
    rw [hz, hz, map_zero]
  · have hL : ∀ k ∈ Flavour.plus.levels, (0 : ℤ) ≤ k := fun _ h => h
    show lowerLevel R G Flavour.plus.levels * levelDifferential c Flavour.plus.levels =
      levelDifferential c Flavour.plus.levels * lowerLevel R G Flavour.plus.levels
    refine Finsupp.lhom_ext fun p r => Finsupp.ext fun q => ?_
    obtain ⟨x, i⟩ := p
    obtain ⟨y, k⟩ := q
    have hi : (0 : ℤ) ≤ i := i.2
    have hk : (0 : ℤ) ≤ k := k.2
    have hk1 : (k : ℤ) + 1 ∈ Flavour.plus.levels := by
      show (0 : ℤ) ≤ (k : ℤ) + 1
      omega
    change lowerLevel R G Flavour.plus.levels
        (levelDifferential c Flavour.plus.levels (Finsupp.single (x, i) r)) (y, k) =
      levelDifferential c Flavour.plus.levels
        (lowerLevel R G Flavour.plus.levels (Finsupp.single (x, i) r)) (y, k)
    rw [lowerLevel_apply_of_mem _ y k hk1, levelDifferential_single_coord hc hL]
    by_cases h : (i : ℤ) - 1 ∈ Flavour.plus.levels
    · rw [lowerLevel_single_of_mem (x, i) r h, levelDifferential_single_coord hc hL]
      have hn : (i : ℤ) - ((k : ℤ) + 1) = (i : ℤ) - 1 - k := by omega
      have hr := congrArg (fun n : ℤ => r * c x y n) hn
      exact hr
    · rw [lowerLevel_single_of_notMem (x, i) r h, map_zero]
      have hn : ¬ (0 : ℤ) ≤ (i : ℤ) - 1 := h
      have h0 : c x y ((i : ℤ) - ((k : ℤ) + 1)) = 0 := hc _ _ _ (by omega)
      show r * c x y ((i : ℤ) - ((k : ℤ) + 1)) = 0
      rw [h0, mul_zero]

/-- The variable is onto on the levels from zero on. -/
theorem surjective_lowerLevel_plus :
    Function.Surjective (lowerLevel R G Flavour.plus.levels) := by
  intro v
  refine Finsupp.induction_linear v ?_ ?_ ?_
  · exact ⟨0, map_zero _⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add _ _ _⟩
  · intro p r
    have hp : (0 : ℤ) ≤ p.2 := p.2.2
    have h1 : (p.2 : ℤ) + 1 ∈ Flavour.plus.levels := by
      show (0 : ℤ) ≤ (p.2 : ℤ) + 1
      omega
    have h2 : (p.2 : ℤ) + 1 - 1 ∈ Flavour.plus.levels := by
      show (0 : ℤ) ≤ (p.2 : ℤ) + 1 - 1
      omega
    have h3 : ((p.1, ⟨(p.2 : ℤ) + 1 - 1, h2⟩) : G × Flavour.plus.levels) = p :=
      Prod.ext rfl (Subtype.ext (add_sub_cancel_right _ _))
    have h4 := congrArg (fun q : G × Flavour.plus.levels => Finsupp.single q r) h3
    exact ⟨Finsupp.single (p.1, ⟨(p.2 : ℤ) + 1, h1⟩) r,
      (lowerLevel_single_of_mem (p.1, ⟨(p.2 : ℤ) + 1, h1⟩) r h2).trans h4⟩

/-- The variable is zero on the level zero. -/
theorem lowerLevel_hatPlus (v : G × Flavour.hat.levels →₀ R) :
    lowerLevel R G Flavour.plus.levels (hatPlus R G v) = 0 :=
  LinearMap.mem_ker.1 (range_hatPlus.le ⟨v, rfl⟩)

/-- The inclusion of the level zero is injective. -/
theorem injective_hatPlus : Function.Injective (hatPlus R G) :=
  Function.LeftInverse.injective levelShift_hatPlus

/-- The inclusion of the level zero carries the differential to the differential. -/
theorem hatPlus_levelDifferential [Finite G] {c : G → G → ℤ → R}
    (hc : ∀ x y n, n < 0 → c x y n = 0) (v : G × Flavour.hat.levels →₀ R) :
    hatPlus R G (levelDifferential c Flavour.hat.levels v) =
      levelDifferential c Flavour.plus.levels (hatPlus R G v) := by
  have h := hatPlus_comp_hatPart (φ := levelDifferential c Flavour.plus.levels)
    (commute_hat_plus hc).2.eq.symm
  rw [show hatPart (levelDifferential c Flavour.plus.levels) = levelDifferential c _ from
    hatPart_levelMap hc] at h
  exact LinearMap.congr_fun h v

/-- **Generators of the plus homology** in terms of cycles. -/
theorem isHomogeneousGenerator_iff [Finite G] {c : G → G → ℤ → R}
    (hc : ∀ x y n, n < 0 → c x y n = 0) {r : G → G → Prop}
    {g : levelHomology c Flavour.hat.levels} : IsHomogeneousGenerator.model c r g ↔
      ∃ (v : G × Flavour.hat.levels →₀ R) (hv : levelDifferential c Flavour.hat.levels v = 0),
        cycleClass (commute_hat_plus hc).1 v hv = g ∧
          (∀ p ∈ v.support, ∀ p' ∈ v.support, r p.1 p'.1) ∧
          ∀ u, levelDifferential c Flavour.plus.levels u = 0 → ∃ k : R,
            u - k • hatPlus R G v ∈ LinearMap.range (levelDifferential c Flavour.plus.levels) := by
  have hp := (commute_hat_plus hc).2
  constructor
  · rintro ⟨⟨v, hv⟩, ⟨w, hw⟩, rfl, hvw, hr, hgen⟩
    obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective v
    obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective w
    obtain rfl : w = hatPlus R G v := by
      simp [FurtherProofs.ContactClass.inclusion_eq_levelShift] at hvw
      exact hvw
    have hw0 := (mem_stableCycles hp).1 hw
    refine ⟨v, (mem_stableCycles (commute_hat_plus hc).1).1 hv, rfl, hr, fun u hu => ?_⟩
    obtain ⟨k, hk⟩ := hgen (cycleClass hp u hu)
    exact ⟨k, PolynomialHomology.sub_mem_range hp (hv := hu)
      (hw := by rw [map_smul, hw0, smul_zero])
      (hk.symm.trans (FurtherProofs.ContactClass.C_smul_cycleClass hp k hw0))⟩
  · rintro ⟨v, hv, rfl, hr, hgen⟩
    have hw : levelDifferential c Flavour.plus.levels (hatPlus R G v) = 0 := by
      rw [← hatPlus_levelDifferential hc, hv, map_zero]
    refine ⟨⟨_, (mem_stableCycles (commute_hat_plus hc).1).2 hv⟩, ⟨_, (mem_stableCycles hp).2 hw⟩,
      rfl, by simp [FurtherProofs.ContactClass.inclusion_eq_levelShift]; rfl, hr, fun b => ?_⟩
    obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    obtain ⟨u, rfl⟩ := (Module.AEval'.of _).surjective u
    obtain ⟨k, hk⟩ := hgen u ((mem_stableCycles hp).1 hu)
    refine ⟨k, (FurtherProofs.ContactClass.C_smul_cycleClass hp k hw).trans ?_⟩
    exact cycleClass_eq hp (hw := (mem_stableCycles hp).1 hu) (by
      rw [← neg_sub]
      exact neg_mem hk)

variable [Finite G] [Finite G'] {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R}
  (hc : ∀ x y n, n < 0 → c x y n = 0) (hc' : ∀ x y n, n < 0 → c' x y n = 0)
  (hsq : levelDifferential c Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels = 0)

include hc hsq

/-- A class of level zero that generates the plus homology and is not zero is not a boundary in the
plus complex. -/
theorem hatPlus_notMem_range_self {v : G × Flavour.hat.levels →₀ R}
    (h0 : v ∉ LinearMap.range (levelDifferential c Flavour.hat.levels))
    (hgen : ∀ u, levelDifferential c Flavour.plus.levels u = 0 → ∃ k : R,
      u - k • hatPlus R G v ∈ LinearMap.range (levelDifferential c Flavour.plus.levels)) :
    hatPlus R G v ∉ LinearMap.range (levelDifferential c Flavour.plus.levels) := by
  rintro ⟨t, ht⟩
  have hU : ∀ u, lowerLevel R G _ (levelDifferential c Flavour.plus.levels u) =
      levelDifferential c Flavour.plus.levels (lowerLevel R G _ u) :=
    LinearMap.congr_fun (commute_hat_plus hc).2.eq
  obtain ⟨k, y, hy⟩ := hgen (lowerLevel R G _ t) (by rw [← hU, ht, lowerLevel_hatPlus])
  obtain ⟨z, hz⟩ := surjective_lowerLevel_plus (y + k • t)
  obtain ⟨u, hu⟩ := range_hatPlus.ge (x := t - levelDifferential c Flavour.plus.levels z) <| by
    rw [LinearMap.mem_ker, map_sub, hU, hz, map_add, map_smul, hy, ht, sub_add_cancel, sub_self]
  refine h0 ⟨u, injective_hatPlus ?_⟩
  rw [hatPlus_levelDifferential hc, hu, map_sub, ht, ← LinearMap.comp_apply, hsq,
    LinearMap.zero_apply, sub_zero]

include hc'

/-- **Injective maps of hat groups.**  The image of a class that generates the plus homology is not
zero in the plus homology. -/
theorem hatPlus_notMem_range
    (hsq' : levelDifferential c' Flavour.plus.levels ∘ₗ
      levelDifferential c' Flavour.plus.levels = 0)
    {φ : (G × Flavour.plus.levels →₀ R) →ₗ[R] (G' × Flavour.plus.levels →₀ R)}
    (hφ : IsEquivariantChainMap (lowerLevel R G _) (levelDifferential c Flavour.plus.levels)
      (lowerLevel R G' _) (levelDifferential c' Flavour.plus.levels) φ)
    (hi : ∀ e, levelDifferential c Flavour.hat.levels e = 0 →
      hatPart φ e ∈ LinearMap.range (levelDifferential c' Flavour.hat.levels) →
        e ∈ LinearMap.range (levelDifferential c Flavour.hat.levels))
    {v : G × Flavour.hat.levels →₀ R} (hv : levelDifferential c Flavour.hat.levels v = 0)
    (h0 : v ∉ LinearMap.range (levelDifferential c Flavour.hat.levels))
    (hgen : ∀ u, levelDifferential c Flavour.plus.levels u = 0 → ∃ k : R,
      u - k • hatPlus R G v ∈ LinearMap.range (levelDifferential c Flavour.plus.levels)) :
    hatPlus R G' (hatPart φ v) ∉ LinearMap.range (levelDifferential c' Flavour.plus.levels) := by
  rintro ⟨w, hw⟩
  have hU : ∀ u, lowerLevel R G _ (levelDifferential c Flavour.plus.levels u) =
      levelDifferential c Flavour.plus.levels (lowerLevel R G _ u) :=
    LinearMap.congr_fun (commute_hat_plus hc).2.eq
  have hU' : ∀ u, lowerLevel R G' _ (levelDifferential c' Flavour.plus.levels u) =
      levelDifferential c' Flavour.plus.levels (lowerLevel R G' _ u) :=
    LinearMap.congr_fun (commute_hat_plus hc').2.eq
  have hφι := LinearMap.congr_fun (hatPlus_comp_hatPart hφ.1)
  have hφU := LinearMap.congr_fun hφ.1
  have hφδ := LinearMap.congr_fun hφ.2
  simp only [LinearMap.comp_apply] at hφι hφU hφδ
  -- the value of the connecting map at the class
  obtain ⟨u, hu⟩ := surjective_lowerLevel_plus (hatPlus R G v)
  obtain ⟨e, he⟩ := range_hatPlus.ge (x := levelDifferential c Flavour.plus.levels u) <| by
    rw [LinearMap.mem_ker, hU, hu, ← hatPlus_levelDifferential hc, hv, map_zero]
  -- its image is a boundary
  obtain ⟨z, hz⟩ := surjective_lowerLevel_plus w
  obtain ⟨y, hy⟩ := range_hatPlus.ge (x := φ u - levelDifferential c' Flavour.plus.levels z) <| by
    rw [LinearMap.mem_ker, map_sub, hU', hz, hw, hφι, ← hφU, hu, sub_self]
  obtain ⟨b, hb⟩ := hi e (injective_hatPlus <| by
      rw [hatPlus_levelDifferential hc, he, ← LinearMap.comp_apply, hsq, map_zero,
        LinearMap.zero_apply]) ⟨y, injective_hatPlus <| by
      rw [hatPlus_levelDifferential hc', hy, map_sub, hφι, he, hφδ]
      exact (congrArg _ (LinearMap.congr_fun hsq' z)).trans (sub_zero _)⟩
  -- so the class is a multiple of the variable
  obtain ⟨k, t, ht⟩ := hgen (u - hatPlus R G b) <| by
    rw [map_sub, ← hatPlus_levelDifferential hc, hb, he, sub_self]
  refine hatPlus_notMem_range_self hc hsq h0 hgen ⟨lowerLevel R G _ t, ?_⟩
  rw [← hU, ht, map_sub, map_sub, map_smul, hu, lowerLevel_hatPlus, lowerLevel_hatPlus, smul_zero,
    sub_zero, sub_zero]

end RefinedNotions.ClosedTwist

end
