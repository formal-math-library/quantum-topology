/-
Products of the highest classes of a block with signs do not vanish.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.PairTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.SetReductions
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.TopFactors
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.UnitalBlocks

/-!
# Products of free tops do not vanish

On a block the free tops of the signed complexes reduce modulo two to the highest classes, and the
triangle map takes two highest classes to the highest one.  So the product of two free tops is a
multiple of a free top that is not zero.

## Main results

* `RefinedNotions.SignedNaturality.isTopIn_setReduction`: free tops modulo two.
* `RefinedNotions.SignedNaturality.product_notMem_range`: their products are no boundaries.
-/

open Set Function HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality (HasProductDegree isTorsionAt_iff_isTorsionGenerator)
open FloerTheory.AbsoluteGrading (PointedDegree IsMoveDegree)
open FurtherProofs.FloerNaturality
open scoped ENNReal TensorProduct

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l : Fin N} {δ : PointedDegree}
  [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D}

section Pair

variable {hij : i ≠ j} (hk : D.k = 1) (hA : (D.pair i j hij).IsAdmissible) {P : D.PathOn}
  (hP : Δ.IsRegularPath 3 i j hij P)
include hk hA hP

/-- The entries of the differential over the field with two elements. -/
theorem hatDifferential_single_apply (m : Fin D.k) (x y : D.Generator i j) :
    (D.pair i j hij).hatDifferential P (Finsupp.single x 1) y =
      ((absoluteRule _ _).discs m P x y : ZMod 2) := by
  have := intCast_discs hk 1 hP (FlavourLevels.hasDomainAntichain_of_isAdmissible hA univ)
    (mem_univ x) (mem_univ y) (m := m)
  rwa [SignRule.twist_one, eq_comm] at this

/-- The differential commutes with the reduction. -/
theorem hatDifferential_setReduction (s : torsionGenerators D m i j →₀ ℤ) :
    (D.pair i j hij).hatDifferential P (setReduction _ s) =
      setReduction _ ((absoluteRule _ _).differential m P _ s) :=
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  (setReduction_matrixMap (hatDifferential_single_apply hk hA hP m) (fun _ hx _ h =>
    (SignRule.mem_iff_of_discs_ne_zero (isClassClosed_torsionGenerators m hij) h).1 hx) s).symm

/-- **Free tops** reduce to the highest class modulo two. -/
theorem isTopIn_setReduction (hδ : IsMoveDegree δ)
    (hj : MOV.SystemsJoined (range D.w) (D.curve i) (D.curve j))
    {s : torsionGenerators D m i j →₀ ℤ} (hs : IsFreeTop ((absoluteRule _ _).differential m P _)
      (degreeChains δ m hij (D.d / 2)) s) :
    IsTopIn ((D.pair i j hij).hatDifferential P) (topChains δ (D.pair i j hij))
      (setReduction _ s) := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have hσ := isLawful_twist_absoluteRule (1 : ClassCharacter D.Surface D.d) m
  rw [SignRule.twist_one] at hσ
  refine ⟨(Finsupp.mem_supported' _ _).2 fun x hx => ?_, ?_, fun h => ?_⟩
  · by_cases hxt : x ∈ torsionGenerators D m i j
    · refine (setReduction_apply s ⟨x, hxt⟩).trans ?_
      rw [(Finsupp.mem_supported' _ _).1 hs.mem ⟨x, hxt⟩ fun h => hx
        ⟨(isTorsionAt_iff_isTorsionGenerator (E := D.pair i j hij) hk m x).2 hxt, h⟩, Int.cast_zero]
    · exact setReduction_of_notMem s hxt
  · rw [hatDifferential_setReduction hk hA hP, hs.map_eq_zero, map_zero]
  · obtain ⟨-, M, e, hM, hs⟩ := (isHatTop_iff hδ hk hA hj hP).2 hs
    exact hs.isFreeTop.reduction_notMem_range (SignRule.shiftsDegree_differential hM hij)
      (hσ.differential_differential hk hP (isDiscSetting_torsionGenerators hA))
      (setReduction_mem_range (hatDifferential_single_apply hk hA hP m) (fun _ _ hy h =>
        (SignRule.mem_iff_of_discs_ne_zero (isClassClosed_torsionGenerators m hij) h).2 hy) h)

end Pair

variable {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} (hB : IsBlock D)
  {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn} (h₁ : Δ.IsRegularPath 3 i j hij (J i j))
  (h₂ : Δ.IsRegularPath 3 j l hjl (J j l)) (h₃ : Δ.IsRegularPath 3 i l hil (J i l))
  (hK : Δ.IsRegularFamily 3 J i j l K)
include hB h₁ h₂ h₃ hK

/-- The products commute with the reduction. -/
theorem triangleMap_setReduction (s : torsionGenerators D m i j →₀ ℤ)
    (t : torsionGenerators D m j l →₀ ℤ) :
    triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K
        (setReduction _ s ⊗ₜ setReduction _ t) =
      setReduction (torsionGenerators D m i l) ((absoluteRule _ _).product m K _ _ _ s t) := by
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  refine (setReduction_productMap (c := fun x y v => (absoluteRule _ _).triangles m K x y v)
    (fun x y v => ?_) (fun x hx y hy v h => ?_) s t).symm
  · have := intCast_triangles hB.k_eq 1 h₁ h₂ h₃ hK x y v (m := m)
    rwa [SignRule.twist_one, eq_comm] at this
  · obtain ⟨ψ⟩ := SignRule.nonempty_triClass_of_triangles_ne_zero h
    exact (mem_torsionGenerators_iff hB.k_eq m hij hjl hil (fun a _ b _ =>
      windingSpan_eq_of_systemsJoined (hB.joined a b)) (mem_univ _) (mem_univ _) hy ψ).1 hx

/-- **Products of free tops** are no boundaries. -/
theorem product_notMem_range (hδ : IsMoveDegree δ) (hp : HasProductDegree δ)
    {s : torsionGenerators D m i j →₀ ℤ} {t : torsionGenerators D m j l →₀ ℤ}
    (hs : IsFreeTop ((absoluteRule _ _).differential m (J i j) _)
      (degreeChains δ m hij (D.d / 2)) s)
    (ht : IsFreeTop ((absoluteRule _ _).differential m (J j l) _)
      (degreeChains δ m hjl (D.d / 2)) t) :
    (absoluteRule _ _).product m K _ _ _ s t ∉
      LinearMap.range ((absoluteRule _ _).differential m (J i l) (torsionGenerators D m i l)) := by
  rintro ⟨b, hb⟩
  have hu := (hB.isUnitalFamily_iff_hasUnit (isTopChoice_topChains hδ hp) Δ hij hjl hil h₁ h₂ h₃
    hK).2 (hB.hasUnit hδ hp Δ hij hjl hil h₁ h₂ h₃)
  refine (hu _ _ (isTopIn_setReduction hB.k_eq (hB.isAdmissible.pair hij) h₁ hδ (hB.joined i j) hs)
    (isTopIn_setReduction hB.k_eq (hB.isAdmissible.pair hjl) h₂ hδ (hB.joined j l)
      ht)).notMem_range ⟨setReduction _ b, ?_⟩
  rw [hatDifferential_setReduction hB.k_eq (hB.isAdmissible.pair hil) h₃, hb,
    triangleMap_setReduction hB h₁ h₂ h₃ hK]

end RefinedNotions.SignedNaturality
