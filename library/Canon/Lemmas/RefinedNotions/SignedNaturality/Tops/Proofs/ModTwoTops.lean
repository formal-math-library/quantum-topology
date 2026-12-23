/-
The highest class modulo two of two joined families of circles, for signed counts.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.EvenCounts
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.LevelTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.FreePairs
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.TopReductions
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.TopDegree

/-!
# Highest classes modulo two of joined families

For two joined families of circles the complex of the torsion generators has a highest class modulo
two, at every regular path, and its absolute degree is half the number of circles.  So the reduction
of the signed complex has a graded top, for all characters.

## Main results

* `RefinedNotions.SignedNaturality.exists_isGradedTop_mod_two`: the highest class.
* `RefinedNotions.SignedNaturality.exists_reduction_eq_of_isHatTop`: hat tops for two characters.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerTheory.AbsoluteGrading (PointedDegree IsMoveDegree hasDegreeDifference_of_class)
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Signs do not matter modulo two. -/
theorem intCast_finsum_units_mul {ι : Type*} (χ : ι → ℤˣ) (w : ι → ℤ) :
    ((∑ᶠ t, χ t * w t : ℤ) : ZMod 2) = (∑ᶠ t, w t : ℤ) := by
  have hsupp : support (fun t => (χ t : ℤ) * w t) = support w := Set.ext fun t => by simp
  by_cases hw : (support w).Finite
  · rw [finsum_eq_sum_of_support_subset _ (s := hw.toFinset) (by simp [hsupp]),
      finsum_eq_sum_of_support_subset _ (s := hw.toFinset) (by simp), Int.cast_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases Int.units_eq_one_or (χ t) with h | h <;> simp [h]
  · rw [finsum_of_infinite_support hw, finsum_of_infinite_support (by rwa [hsupp])]

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ} {D : MultiDiagram N} {i j : Fin N} {hij : i ≠ j}
  (hk : D.k = 1) (hA : (D.pair i j hij).IsAdmissible)
  (hj : MOV.SystemsJoined (range D.w) (D.curve i) (D.curve j)) {Δ : MultiAnalyticData D}
  {P : D.PathOn} (hP : Δ.IsRegularPath 3 i j hij P) {m : Fin D.k}
include hk hA hj hP

/-- **The highest class modulo two** of the signed complex of joined families has half the number of
circles as absolute degree. -/
theorem exists_isGradedTop_mod_two {δ : PointedDegree} (hδ : IsMoveDegree δ)
    (χ : ClassCharacter D.Surface D.d) :
    ∃ (M : D.Generator i j → ℤ) (e : ℤ) (t : torsionGenerators D m i j →₀ ZMod 2),
      IsTorsionDegree (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) M ∧
        (∀ x ∈ torsionGenerators D m i j,
          δ (D.pair i j hij) x - (D.d : ℚ) / 2 = (M x - e : ℤ)) ∧
        IsGradedTop (matrixMap fun x y : torsionGenerators D m i j =>
          (((absoluteRule _ _).twist χ).discs m P x.1 y.1 : ZMod 2)) (fun x => M x.1) e t := by
  classical
  set E := D.pair i j hij
  have : Finite (D.Generator i j) := E.finite_generator
  have : Subsingleton (Fin E.k) := by
    rw [show E.k = 1 from hk]
    infer_instance
  have hJ : FlavourLevels.IsPlusRegular (Δ.pairData i j hij) P := ⟨hP.path, hP.isMinusRegular⟩
  obtain ⟨M₀, e, u, hM₀, hδM, hu⟩ := exists_isTopCycle_half hδ (E := E) hk hA hj hJ m
  have hclosed : FlavourLevels.IsClassClosed E (torsionSet E m) :=
    isClassClosed_torsionGenerators m hij
  have H := isGradedBy_setCount (D := E) hk m (J := P) hM₀
  have ht := isGradedTop_of_levels H
    (levelDifferential_setCount_sq (D := E) hk hA hclosed hJ m H) hu (fun r hr =>
      (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r |>.resolve_right fun h1 => hu.notMem_range (by
        rwa [h1, one_smul] at hr))
    (t := Finsupp.equivFunOnFinite.symm fun x => u (x, ⟨0, mem_Iic.2 le_rfl⟩)) fun x => rfl
  obtain ⟨M, hM⟩ : ∃ M : D.Generator i j → ℤ, ∀ y : torsionGenerators D m i j, M y.1 = M₀ y :=
    ⟨fun y => if h : _ then M₀ ⟨y, h⟩ else 0, fun y => dif_pos y.2⟩
  have hMt : IsTorsionDegree (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) M :=
    fun y y' hy hy' φ μ n hμ hn => by
      have := hM₀ ⟨y, hy⟩ ⟨y', hy'⟩ _ (hasDegreeDifference_of_class (D := E) hk m φ hμ hn)
      rwa [← hM, ← hM] at this
  obtain rfl : (fun x : torsionGenerators D m i j => M x.1) = M₀ := funext hM
  have hc : (fun x y : torsionGenerators D m i j => FlavourLevels.setCount E m P _ x y 0) =
      fun x y => (((absoluteRule _ _).twist χ).discs m P x.1 y.1 : ZMod 2) := funext₂ fun x y =>
    (MinusTriangle.levelCount_zero E.w m P x.1 y.1).symm.trans (intCast_discs hk χ hP
      (FlavourLevels.hasDomainAntichain_of_isAdmissible hA _) x.2 y.2).symm
  exact ⟨M, e, _, hMt, fun x hx => hδM ⟨x, hx⟩, hc ▸ ht⟩

/-- **Hat tops for two characters** are equal modulo two, up to a boundary. -/
theorem exists_reduction_eq_of_isHatTop {χ χ' : ClassCharacter D.Surface D.d}
    {s t : torsionGenerators D m i j →₀ ℤ} (hs : ((absoluteRule _ _).twist χ).IsHatTop m P s)
    (ht : ((absoluteRule _ _).twist χ').IsHatTop m P t) :
    ∃ w, reduction _ s = reduction _ (t + ((absoluteRule _ _).twist χ').differential m P _ w) := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  obtain ⟨δ, hδ, -⟩ := exists_hasProductDegree
  obtain ⟨hone, M, e, hM, hs⟩ := hs
  obtain ⟨-, M', e', hM', ht⟩ := ht
  have hsub : ∀ {M M' : D.Generator i j → ℤ},
      IsTorsionDegree (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) M →
      IsTorsionDegree (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) M' →
      ∀ x y : torsionGenerators D m i j, M' x.1 - M' y.1 = M x.1 - M y.1 := fun hM hM' x y => by
    obtain ⟨φ, μ, n, hμ, hn⟩ := hone x.1 y.1 x.2 y.2
    exact (hM' x.1 y.1 x.2 y.2 φ μ n hμ hn).trans (hM x.1 y.1 x.2 y.2 φ μ n hμ hn).symm
  have hc : ∀ χ : ClassCharacter D.Surface D.d, (fun x y : torsionGenerators D m i j =>
      ((((absoluteRule _ _).twist χ).discs m P x.1 y.1 : ℤ) : ZMod 2)) = fun x y =>
        (((absoluteRule _ _).discs m P x.1 y.1 : ℤ) : ZMod 2) := fun χ =>
    funext₂ fun x y => intCast_finsum_units_mul _ _
  have key : ∀ (χ : ClassCharacter D.Surface D.d) {M : D.Generator i j → ℤ} {e s},
      IsTorsionDegree (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) M →
      IsGradedTop (((absoluteRule _ _).twist χ).differential m P (torsionGenerators D m i j))
        (fun x => M x.1) e s → IsGradedTop (matrixMap fun x y : torsionGenerators D m i j =>
          (((absoluteRule _ _).discs m P x.1 y.1 : ℤ) : ZMod 2)) (fun x => M x.1) e
            (reduction _ s) := fun χ M e s hM hs => by
    obtain ⟨M₂, e₂, t₂, hM₂, -, h₂⟩ := exists_isGradedTop_mod_two hk hA hj hP hδ χ (m := m)
    obtain ⟨e₃, h₃⟩ := h₂.of_sub_eq (hsub hM₂ hM)
    exact hc χ ▸ IsGradedTop.mod_two (SignRule.shiftsDegree_differential hM hij)
      ((isLawful_twist_absoluteRule χ m).differential_differential hk hP
        (isDiscSetting_torsionGenerators hA)) hs h₃
  obtain ⟨u, w, hw⟩ := (key χ hM hs).exists_unit (key χ' hM' ht) (hsub hM hM')
  obtain ⟨w, rfl⟩ := reduction_surjective w
  refine ⟨w, ?_⟩
  rw [map_add, SignRule.differential, reduction_matrixMap, hc, hw,
    (by decide : ∀ u : (ZMod 2)ˣ, u = 1) u, one_smul, add_sub_cancel]

end RefinedNotions.SignedNaturality
