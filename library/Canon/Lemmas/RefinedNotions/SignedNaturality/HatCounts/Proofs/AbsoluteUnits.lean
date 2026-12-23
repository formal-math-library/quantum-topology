/-
Lemmas only: the absolute signs of rigid discs and triangles are units.
-/
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.SignedBreakings
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteLaws
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.UnitDiagonal

/-!
# Absolute signs are units

Rigid discs of regular paths and rigid triangles of regular families have an absolute sign that is
one or minus one.  So modulo two the signed numbers are the numbers of discs and triangles.

## Main results

* `RefinedNotions.SignedNaturality.isUnit_absoluteRule_disc`,
  `RefinedNotions.SignedNaturality.isUnit_absoluteRule_triangle`: the signs.
-/

open Set HeegaardFloer FloerAnalysis FarFloer.Signs
open FloerAnalysis.Degeneration (Disc)
open FloerAnalysis.Orientation (IsTamedPath)
open FurtherTheory.FloerNaturality (injective_three)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {D : MultiDiagram N} [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D}
  {i j l : Fin N}

/-- **The sign of a rigid disc** is a unit. -/
theorem isUnit_absoluteRule_disc {hij : i ≠ j} {P : D.PathOn} (hP : Δ.IsRegularPath 3 i j hij P)
    {x y : D.Generator i j} (t : Disc (D.curve i) (D.curve j) P x y) :
    IsUnit ((absoluteRule D.Surface D.d).disc t) := by
  have hP' : P ∈ {J | (Δ.pairData i j hij).IsPath J} := hP.path
  have e := absoluteRule_disc (areCrossing_comp_curve (D := D) (injective_pair_iff_ne.2 hij))
    (i := 0) (j := 1) (by decide) (fun J hJ => isTamedPath_of_isPath hJ) hP' t
  exact (congrArg IsUnit e).mpr (FloerTheory.TriangleLevels.isUnit_diskSign_of_isRegularPath Δ hij hP
    (by norm_num) ENNReal.ofNat_ne_top _ t)

/-- **The sign of a rigid triangle** is a unit. -/
theorem isUnit_absoluteRule_triangle {J : Fin N → Fin N → D.PathOn} {hij : i ≠ j} {hjl : j ≠ l}
    {hil : i ≠ l} (h₁ : Δ.IsRegularPath 3 i j hij (J i j)) (h₂ : Δ.IsRegularPath 3 j l hjl (J j l))
    (h₃ : Δ.IsRegularPath 3 i l hil (J i l)) {K : D.FamilyOn}
    (hK : Δ.IsRegularFamily 3 J i j l K) {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} (t : Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K x y v) :
    IsUnit ((absoluteRule D.Surface D.d).triangle t) := by
  have hC := areCrossing_comp_curve (D := D) (injective_three hij hjl hil)
  have h01 : (0 : Fin 3) < 1 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  have p₁ : J i j ∈ {P | (Δ.pairData i j hij).IsPath P} := h₁.path
  obtain ⟨O, hO⟩ := FloerTheory.InfinityPrime.exists_triangleOrientation_sign
    (hC.extendsLocally_triple h01 h12) (isSignSystem_stripSigns D.d) (isNormalised_stripSigns D.d)
    (isTriangleSignSystem_triangleSigns D.d) (P₁ := {J | IsTamedPath _ _ J})
    (P₂ := {J | IsTamedPath _ _ J}) (P₃ := {J | IsTamedPath _ _ J}) (fun _ h => h) (fun _ h => h)
    (fun _ h => h) (isTamedPath_of_isPath p₁) (J j l) (J i l)
  have hK' := FloerTheory.InfinityPrime.mem_tamedFamilies Δ hK
  have e := absoluteRule_triangle hC h01 h12 O (isTamedPath_of_isPath p₁) hK' hK' t
    fun r β => hO _ K r β
  exact (congrArg IsUnit e).mpr (Int.isUnit_iff.2 (triangleSign_eq_one_or O
    (exists_hasTriangleSign_of_isRegularFamily Δ hij hjl hil (by norm_num) ENNReal.ofNat_ne_top h₁
      h₂ h₃ hK O hK' t.1.2 t.2.2)))

/-- **One triangle that avoids the basepoint** counts a unit, whatever the character. -/
theorem isUnit_triangles_of_natCard {m : Fin D.k} {J : Fin N → Fin N → D.PathOn} {hij : i ≠ j}
    {hjl : j ≠ l} {hil : i ≠ l} (h₁ : Δ.IsRegularPath 3 i j hij (J i j))
    (h₂ : Δ.IsRegularPath 3 j l hjl (J j l)) (h₃ : Δ.IsRegularPath 3 i l hil (J i l))
    {K : D.FamilyOn} (hK : Δ.IsRegularFamily 3 J i j l K) (χ : ClassCharacter D.Surface D.d)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (h : Nat.card (MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) K x y v
      0) = 1) :
    IsUnit (((absoluteRule D.Surface D.d).twist χ).triangles m K x y v) := by
  obtain ⟨_, ⟨t⟩⟩ := Nat.card_eq_one_iff_unique.1 h
  exact (congrArg IsUnit (finsum_eq_single _ t fun t' ht => absurd (Subsingleton.elim t' t) ht)).mpr
    ((χ.triangle t.1.1.1).isUnit.mul (isUnit_absoluteRule_triangle h₁ h₂ h₃ hK t.1))

/-- **One rigid triangle** counts a unit, whatever the character. -/
theorem isUnit_triangles_of_ncard_eq_one (hk : D.k = 1) {m : Fin D.k} {J : Fin N → Fin N → D.PathOn}
    {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} (h₁ : Δ.IsRegularPath 3 i j hij (J i j))
    (h₂ : Δ.IsRegularPath 3 j l hjl (J j l)) (h₃ : Δ.IsRegularPath 3 i l hil (J i l))
    {K : D.FamilyOn} (hK : Δ.IsRegularFamily 3 J i j l K) (χ : ClassCharacter D.Surface D.d)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (h : (rigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K x.1 y.1
      v.1).ncard = 1) :
    IsUnit (((absoluteRule D.Surface D.d).twist χ).triangles m K x y v) := by
  obtain ⟨u, hu⟩ := ncard_eq_one.1 h
  obtain ⟨ψ, hw, hμ, hψ⟩ := hu.symm.subset (mem_singleton u)
  refine isUnit_triangles_of_natCard h₁ h₂ h₃ hK χ (Nat.card_eq_one_iff_unique.2
    ⟨⟨fun t t' => ?_⟩, ⟨⟨⟨⟨ψ, (hμ 0).2 rfl⟩, u, hψ⟩, (hw m 0).2 rfl⟩⟩⟩)
  obtain ⟨⟨⟨φ, hφ⟩, f, hf⟩, ht⟩ := t
  obtain ⟨⟨⟨φ', hφ'⟩, f', hf'⟩, ht'⟩ := t'
  obtain rfl : f = u := hu.subset (mem_rigidTriangles hk hij hjl hil ⟨⟨⟨φ, hφ⟩, f, hf⟩, ht⟩)
  obtain rfl : f' = f := hu.subset (mem_rigidTriangles hk hij hjl hil ⟨⟨⟨φ', hφ'⟩, f', hf'⟩, ht'⟩)
  obtain rfl : φ = φ' := hf.snd.1.symm.trans hf'.snd.1
  rfl

end RefinedNotions.SignedNaturality
