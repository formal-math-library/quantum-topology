/-
The morphisms of diffeomorphisms that carry circles commute with those of hat tops.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CarriedPaths
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.LowerHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.SurfaceChanges
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.SurfaceSquares
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.UpperHoms

/-!
# Squares of carried circles

A diffeomorphism of two surfaces carries families of circles, their generators and paths of them
over marked surfaces.  Morphisms of hat tops commute with the morphisms of the diffeomorphism if
they do so for the signs with which the points of the marked surfaces are carried.

## Main results

* `RefinedNotions.SignedNaturality.IsSurfaceUpperHom.comp_circleCarry`: the squares of the second
  corner.
* `RefinedNotions.SignedNaturality.IsSurfaceLowerHom.comp_circleCarry`: the squares of the first
  corner.
-/

open CategoryTheory Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality Bruschlinsky
open FloerAnalysis.Isotopy (withCircles)
open FloerAnalysis.Degeneration (Gen Cls)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Other words for the signs, and other characters with the same values on discs. -/
theorem HasCarriedSigns.congr {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] {h : S → S'} {d d' : ℕ} {a b : Fin d → Circle → S} {a' b' : Fin d' → Circle → S'}
    {χ χ₁ : ClassCharacter S d} {χ' χ₁' : ClassCharacter S' d'} {ε ε₁ : Gen a b → ℤˣ}
    (H : HasCarriedSigns h a b χ ε a' b' χ') (h₀ : ∀ x, ε x = ε₁ x)
    (h₁ : ∀ {x y : Gen a b} (φ : Cls a b x y), χ.disc φ = χ₁.disc φ)
    (h₂ : ∀ {x y : Gen a' b'} (φ : Cls a' b' x y), χ'.disc φ = χ₁'.disc φ) :
    HasCarriedSigns h a b χ₁ ε₁ a' b' χ₁' := by
  obtain rfl : ε = ε₁ := funext h₀
  obtain ⟨τ, hτ, H, H', ha, hb, hε⟩ := H
  exact ⟨τ, hτ, H, H', ha, hb, fun x y φ => h₁ φ ▸ h₂ (ha.cls hb x y φ) ▸ hε φ⟩

variable {P Q : PointedDiagram} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface} {N N' : ℕ}
  {c : Fin N → CircleFamily P} {c' : Fin N' → CircleFamily Q} {hf : AreFamilies P c}
  {hf' : AreFamilies Q c'} {i j l : Fin N} {i' j' l' : Fin N'} {hij : i ≠ j} {hjl : j ≠ l}
  {hil : i ≠ l} {hij' : i' ≠ j'} {hjl' : j' ≠ l'} {hil' : i' ≠ l'} {Z : MarkedSurface P.Surface}
  {Z' : MarkedSurface Q.Surface} {W : C(P.Surface, Circle)} {W' : C(Q.Surface, Circle)}
  {A : Set (Fin N)} {A' : Set (Fin N')} {κ : Z.Carrier → Z'.Carrier}
  (hκ : ∀ x, κ (Z.map x) = Z'.map (Φ x))
include hκ

/-- The signs of the points of two families, of which only the first one counts, are those of the
generators. -/
theorem HasCarriedSigns.isCarrySign {p : (markedMulti hf.multi Z).Generator i j → ℤˣ}
    (H : HasCarriedSigns κ ((markedMulti hf.multi Z).curve i) ((markedMulti hf.multi Z).curve j)
      (sideTwist (M := hf.multi) W A Z) p ((markedMulti hf'.multi Z').curve i')
      ((markedMulti hf'.multi Z').curve j') (sideTwist (M := hf'.multi) W' A' Z'))
    (hi : i ∈ A) (hj : j ∉ A) (hi' : i' ∈ A') (hj' : j' ∉ A') :
    IsCarrySign (withCircles (hf.isDiagramFamily i) (hf.isDiagramFamily j) (hf.crosses i j hij))
      (withCircles (hf'.isDiagramFamily i') (hf'.isDiagramFamily j') (hf'.crosses i' j' hij')) Φ Z
      Z' W W' (p ∘ markedPoint hf.multi Z i j) := by
  have hc := injective_curve (markedMulti hf.multi Z)
  have hc' := injective_curve (markedMulti hf'.multi Z')
  refine ⟨κ, hκ, HasCarriedSigns.congr (ε := p) H
    (fun x => congrArg p ((markedPoint hf.multi Z i j).apply_symm_apply x).symm)
    (fun φ => disc_classTwist_congr ?_ ?_ φ) fun φ => disc_classTwist_congr ?_ ?_ φ⟩
  · exact iff_of_true (mem_image_of_mem _ hi) rfl
  · exact iff_of_false (fun h => hj (hc.mem_set_image.1 h)) fun h => hij (hc h).symm
  · exact iff_of_true (mem_image_of_mem _ hi') rfl
  · exact iff_of_false (fun h => hj' (hc'.mem_set_image.1 h)) fun h => hij' (hc' h).symm

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- The points of a carried path. -/
theorem IsCarried.exists_points {S : TupleSystem P} {S' : TupleSystem Q}
    {r : CirclePath S (hf.isDiagramFamily i) (hf.isDiagramFamily j) (hf.crosses i j hij) Z}
    {r' : CirclePath S' (hf'.isDiagramFamily i') (hf'.isDiagramFamily j') (hf'.crosses i' j' hij')
      Z'} (h : IsCarried Φ r r') :
    ∃ ι : markedPoint hf.multi Z i j '' {x | x.1 ∈ S (c i) (c j)} →
        markedPoint hf'.multi Z' i' j' '' {x | x.1 ∈ S' (c' i') (c' j')},
      (∀ x, Carries κ x.1.1 (ι x).1.1) ∧
        ∀ x, (markedPoint hf'.multi Z' i' j').image _ (h.diagram.member h.mem x) =
          ι ((markedPoint hf.multi Z i j).image _ x) := by
  refine ⟨fun v => (markedPoint hf'.multi Z' i' j').image _ (h.diagram.member h.mem
    (((markedPoint hf.multi Z i j).image _).symm v)), fun v => ?_, fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := ((markedPoint hf.multi Z i j).image _).surjective v
    simp only [Equiv.symm_apply_apply]
    exact carries_markedGenerator h.diagram hκ x.1
  · simp only [Equiv.symm_apply_apply]

variable {m : Fin P.k} {m' : Fin Q.k} {Δ : MultiAnalyticData hf.multi}
  {Δ' : MultiAnalyticData hf'.multi} {S T : TupleSystem P} {S' T' : TupleSystem Q}

/-- **Squares of the second corner**: changes of the upper circles commute with the diffeomorphism
if morphisms of hat tops are unique. -/
theorem IsSurfaceUpperHom.comp_circleCarry
    {r : CirclePath S (hf.isDiagramFamily i) (hf.isDiagramFamily j) (hf.crosses i j hij) Z}
    {q : CirclePath T (hf.isDiagramFamily i) (hf.isDiagramFamily l) (hf.crosses i l hil) Z}
    {r' : CirclePath S' (hf'.isDiagramFamily i') (hf'.isDiagramFamily j') (hf'.crosses i' j' hij')
      Z'}
    {q' : CirclePath T' (hf'.isDiagramFamily i') (hf'.isDiagramFamily l') (hf'.crosses i' l' hil')
      Z'} {t t'}
    (ht : IsSurfaceUpperHom (M := hf.multi) W A m hij hjl hil (hf.gens S i j) (hf.gens T i l) Δ
      r.2.1 q.2.1 t)
    (ht' : IsSurfaceUpperHom (M := hf'.multi) W' A' m' hij' hjl' hil' (hf'.gens S' i' j')
      (hf'.gens T' i' l') Δ' r'.2.1 q'.2.1 t')
    (U : (sideRule (M := hf.multi) W A Z).HasUpperHoms (D := markedMulti hf.multi Z) m hij hjl hil
      (markedPoint hf.multi Z i j '' hf.gens S i j) (markedPoint hf.multi Z i l '' hf.gens T i l))
    (U' : (sideRule (M := hf'.multi) W' A' Z').HasUpperHoms (D := markedMulti hf'.multi Z') m' hij'
      hjl' hil' (markedPoint hf'.multi Z' i' j' '' hf'.gens S' i' j')
      (markedPoint hf'.multi Z' i' l' '' hf'.gens T' i' l'))
    (hr : (markedMultiData (M := hf.multi) Z Δ).IsRegularPath 3 i j hij r.2.1)
    (hq : (markedMultiData (M := hf.multi) Z Δ).IsRegularPath 3 i l hil q.2.1)
    (hr' : (markedMultiData (M := hf'.multi) Z' Δ').IsRegularPath 3 i' j' hij' r'.2.1)
    (hq' : (markedMultiData (M := hf'.multi) Z' Δ').IsRegularPath 3 i' l' hil' q'.2.1)
    (h : IsCarried Φ r r') (h' : IsCarried Φ q q') {hW hW'}
    {p : (markedMulti hf.multi Z).Generator i j → ℤˣ}
    {s : (markedMulti hf.multi Z).Generator i l → ℤˣ}
    (H₁ : HasCarriedSigns κ ((markedMulti hf.multi Z).curve i) ((markedMulti hf.multi Z).curve j)
      (sideTwist (M := hf.multi) W A Z) p ((markedMulti hf'.multi Z').curve i')
      ((markedMulti hf'.multi Z').curve j') (sideTwist (M := hf'.multi) W' A' Z'))
    (H₃ : HasCarriedSigns κ ((markedMulti hf.multi Z).curve i) ((markedMulti hf.multi Z).curve l)
      (sideTwist (M := hf.multi) W A Z) s ((markedMulti hf'.multi Z').curve i')
      ((markedMulti hf'.multi Z').curve l') (sideTwist (M := hf'.multi) W' A' Z'))
    (hi : i ∈ A) (hj : j ∉ A) (hl : l ∉ A) (hi' : i' ∈ A') (hj' : j' ∉ A') (hl' : l' ∉ A')
    (hsq : ∀ {ι₁ : markedPoint hf.multi Z i j '' hf.gens S i j →
          markedPoint hf'.multi Z' i' j' '' hf'.gens S' i' j'}
        {ι₃ : markedPoint hf.multi Z i l '' hf.gens T i l →
          markedPoint hf'.multi Z' i' l' '' hf'.gens T' i' l'},
      (∀ x, Carries κ x.1.1 (ι₁ x).1.1) → (∀ x, Carries κ x.1.1 (ι₃ x).1.1) →
        SignRule.HasUpperSquare (D := markedMulti hf.multi Z) (D' := markedMulti hf'.multi Z')
          (sideRule (M := hf.multi) W A Z) (sideRule (M := hf'.multi) W' A' Z') m m' hjl hjl' ι₁ ι₃
          (fun x => p x.1) (fun x => s x.1) (markedMultiData Z Δ) (markedMultiData Z' Δ') r.2.1
          q.2.1 r'.2.1 q'.2.1) :
    t ≫ circleCarry m m' h' hW' = circleCarry m m' h hW ≫ t' := by
  obtain ⟨ι₁, hι₁, e₁⟩ := h.exists_points (hij := hij) (hij' := hij') hκ
  obtain ⟨ι₃, hι₃, e₃⟩ := h'.exists_points (hij := hil) (hij' := hil') hκ
  have k₁ := H₁.isCarrySign (hij := hij) (hij' := hij') hκ hi hj hi' hj'
  have k₃ := H₃.isCarrySign (hij := hil) (hij' := hil') hκ hi hl hi' hl'
  rw [circleCarry_eq k₁, circleCarry_eq k₃]
  exact comp_hom_eq (hsq hι₁ hι₃) (U.eq _ hr hq) (U'.eq _ hr' hq') ht ht' e₁ e₃ (fun _ => rfl)
    (fun _ => rfl) (k₁.isCarriedBy h m m') (k₃.isCarriedBy h' m m')

/-- **Squares of the first corner**: changes of the lower circles commute with the diffeomorphism if
morphisms of hat tops are unique. -/
theorem IsSurfaceLowerHom.comp_circleCarry
    {r : CirclePath S (hf.isDiagramFamily j) (hf.isDiagramFamily l) (hf.crosses j l hjl) Z}
    {q : CirclePath T (hf.isDiagramFamily i) (hf.isDiagramFamily l) (hf.crosses i l hil) Z}
    {r' : CirclePath S' (hf'.isDiagramFamily j') (hf'.isDiagramFamily l') (hf'.crosses j' l' hjl')
      Z'}
    {q' : CirclePath T' (hf'.isDiagramFamily i') (hf'.isDiagramFamily l') (hf'.crosses i' l' hil')
      Z'} {t t'}
    (ht : IsSurfaceLowerHom (M := hf.multi) W A m hij hjl hil (hf.gens S j l) (hf.gens T i l) Δ
      r.2.1 q.2.1 t)
    (ht' : IsSurfaceLowerHom (M := hf'.multi) W' A' m' hij' hjl' hil' (hf'.gens S' j' l')
      (hf'.gens T' i' l') Δ' r'.2.1 q'.2.1 t')
    (U : (sideRule (M := hf.multi) W A Z).HasLowerHoms (D := markedMulti hf.multi Z) m hij hjl hil
      (markedPoint hf.multi Z j l '' hf.gens S j l) (markedPoint hf.multi Z i l '' hf.gens T i l))
    (U' : (sideRule (M := hf'.multi) W' A' Z').HasLowerHoms (D := markedMulti hf'.multi Z') m' hij'
      hjl' hil' (markedPoint hf'.multi Z' j' l' '' hf'.gens S' j' l')
      (markedPoint hf'.multi Z' i' l' '' hf'.gens T' i' l'))
    (hr : (markedMultiData (M := hf.multi) Z Δ).IsRegularPath 3 j l hjl r.2.1)
    (hq : (markedMultiData (M := hf.multi) Z Δ).IsRegularPath 3 i l hil q.2.1)
    (hr' : (markedMultiData (M := hf'.multi) Z' Δ').IsRegularPath 3 j' l' hjl' r'.2.1)
    (hq' : (markedMultiData (M := hf'.multi) Z' Δ').IsRegularPath 3 i' l' hil' q'.2.1)
    (h : IsCarried Φ r r') (h' : IsCarried Φ q q') {hW hW'}
    {p : (markedMulti hf.multi Z).Generator j l → ℤˣ}
    {s : (markedMulti hf.multi Z).Generator i l → ℤˣ}
    (H₂ : HasCarriedSigns κ ((markedMulti hf.multi Z).curve j) ((markedMulti hf.multi Z).curve l)
      (sideTwist (M := hf.multi) W A Z) p ((markedMulti hf'.multi Z').curve j')
      ((markedMulti hf'.multi Z').curve l') (sideTwist (M := hf'.multi) W' A' Z'))
    (H₃ : HasCarriedSigns κ ((markedMulti hf.multi Z).curve i) ((markedMulti hf.multi Z).curve l)
      (sideTwist (M := hf.multi) W A Z) s ((markedMulti hf'.multi Z').curve i')
      ((markedMulti hf'.multi Z').curve l') (sideTwist (M := hf'.multi) W' A' Z'))
    (hi : i ∈ A) (hj : j ∈ A) (hl : l ∉ A) (hi' : i' ∈ A') (hj' : j' ∈ A') (hl' : l' ∉ A')
    (hsq : ∀ {ι₂ : markedPoint hf.multi Z j l '' hf.gens S j l →
          markedPoint hf'.multi Z' j' l' '' hf'.gens S' j' l'}
        {ι₃ : markedPoint hf.multi Z i l '' hf.gens T i l →
          markedPoint hf'.multi Z' i' l' '' hf'.gens T' i' l'},
      (∀ x, Carries κ x.1.1 (ι₂ x).1.1) → (∀ x, Carries κ x.1.1 (ι₃ x).1.1) →
        SignRule.HasLowerSquare (D := markedMulti hf.multi Z) (D' := markedMulti hf'.multi Z')
          (sideRule (M := hf.multi) W A Z) (sideRule (M := hf'.multi) W' A' Z') m m' hij hij' ι₂ ι₃
          (fun x => p x.1) (fun x => s x.1) (markedMultiData Z Δ) (markedMultiData Z' Δ') r.2.1
          q.2.1 r'.2.1 q'.2.1) :
    t ≫ circleCarry m m' h' hW' = circleCarry m m' h hW ≫ t' := by
  obtain ⟨ι₂, hι₂, e₂⟩ := h.exists_points (hij := hjl) (hij' := hjl') hκ
  obtain ⟨ι₃, hι₃, e₃⟩ := h'.exists_points (hij := hil) (hij' := hil') hκ
  have k₂ := H₂.isCarrySign (hij := hjl) (hij' := hjl') hκ hj hl hj' hl'
  have k₃ := H₃.isCarrySign (hij := hil) (hij' := hil') hκ hi hl hi' hl'
  rw [circleCarry_eq k₂, circleCarry_eq k₃]
  exact comp_hom_eq (hsq hι₂ hι₃) (U.eq _ hr hq) (U'.eq _ hr' hq') ht ht' e₂ e₃ (fun _ => rfl)
    (fun _ => rfl) (k₂.isCarriedBy h m m') (k₃.isCarriedBy h' m m')

end RefinedNotions.SignedNaturality
