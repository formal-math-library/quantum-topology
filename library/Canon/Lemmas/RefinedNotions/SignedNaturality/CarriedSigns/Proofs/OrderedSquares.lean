/-
Squares of the morphisms of hat tops for families of circles that are carried in their order.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.Proofs.CarriedSquares
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.Proofs.OrderedTriangles

/-!
# Squares for circles carried in their order

A biholomorphism of surfaces carries three families of circles with their order and parameters.  No
two of them need to have the same windings.  Then the morphisms of hat tops in the second corner
commute with the maps of the complexes.

## Main results

* `RefinedNotions.SignedNaturality.hasUpperSquare_image`: the squares.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Bruschlinsky
open FurtherProofs.FloerNaturality
open Supplements.TriangleRatio (isTamedTriangleFamily_of_mem)
open FurtherTheory.FloerNaturality (injective_three)
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N N' : ℕ} {D : MultiDiagram N} {D' : MultiDiagram N'} {m : Fin D.k} {m' : Fin D'.k}
  {g : C(D.Surface, D'.Surface)} {i j l : Fin N} {i' j' l' : Fin N'} {W : C(D.Surface, Circle)}
  {W' : C(D'.Surface, Circle)} {F : Set (Fin D.d → Circle → D.Surface)}
  {F' : Set (Fin D'.d → Circle → D'.Surface)} {p : D.Generator i j → ℤˣ}
  {q : D.Generator j l → ℤˣ} {r : D.Generator i l → ℤˣ} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {Δ : MultiAnalyticData D} {Δ' : MultiAnalyticData D'} {J : Fin N → Fin N → D.PathOn}
  {J' : Fin N' → Fin N' → D'.PathOn} {K : D.FamilyOn} {L : D'.FamilyOn} {hij : i ≠ j}
  {hjl : j ≠ l} {hil : i ≠ l} {hij' : i' ≠ j'} {hjl' : j' ≠ l'} {hil' : i' ≠ l'}

/-- **Squares of the second corner** for the images of three families of circles. -/
theorem hasUpperSquare_image (hd : D'.d = D.d)
    (ei : ∀ k, D'.curve i' k = g ∘ D.curve i (Fin.cast hd k))
    (ej : ∀ k, D'.curve j' k = g ∘ D.curve j (Fin.cast hd k))
    (el : ∀ k, D'.curve l' k = g ∘ D.curve l (Fin.cast hd k))
    (H₁ : HasCarriedSigns g (D.curve i) (D.curve j) (classTwist W F) p (D'.curve i') (D'.curve j')
      (classTwist W' F'))
    (H₂ : HasCarriedSigns g (D.curve j) (D.curve l) (classTwist W F) q (D'.curve j') (D'.curve l')
      (classTwist W' F'))
    (H₃ : HasCarriedSigns g (D.curve i) (D.curve l) (classTwist W F) r (D'.curve i') (D'.curve l')
      (classTwist W' F'))
    (hW : ∀ s ∈ windingSpan (range (range ∘ D.curve i)) ⊓
      (windingSpan (range (range ∘ D.curve j)) ⊔ windingSpan (range (range ∘ D.curve l))),
      s (cls (W'.comp g)) ≡ s (cls W) [ZMOD 2])
    (hi : D.curve i ∈ F) (hj : D.curve j ∉ F) (hl : D.curve l ∉ F) (hi' : D'.curve i' ∈ F')
    (hj' : D'.curve j' ∉ F') (hl' : D'.curve l' ∉ F') (hw : g (D.w m) = D'.w m')
    (h₁ : Δ.IsRegularPath 3 i j hij (J i j)) (h₂ : Δ.IsRegularPath 3 j l hjl (J j l))
    (h₃ : Δ.IsRegularPath 3 i l hil (J i l)) (hK : Δ.IsRegularFamily 3 J i j l K)
    (h₁' : Δ'.IsRegularPath 3 i' j' hij' (J' i' j'))
    (h₂' : Δ'.IsRegularPath 3 j' l' hjl' (J' j' l'))
    (h₃' : Δ'.IsRegularPath 3 i' l' hil' (J' i' l')) (hL : Δ'.IsRegularFamily 3 J' i' j' l' L)
    (hi₁ : IntertwinesPaths g (J i j) (J' i' j')) (hi₂ : IntertwinesPaths g (J j l) (J' j' l'))
    (hi₃ : IntertwinesPaths g (J i l) (J' i' l'))
    (hKL : ∀ z, IntertwinesPaths g (fun _ => K z) fun _ => L z) {S₁ : Set (D.Generator i j)}
    {S₃ : Set (D.Generator i l)} {S₁' : Set (D'.Generator i' j')} {S₃' : Set (D'.Generator i' l')}
    (C : IsUpperCorner D m S₁ S₃) (C' : IsUpperCorner D' m' S₁' S₃')
    (hS : ∀ v, ∀ v' ∈ S₃', Carries g v.1 v'.1 → v ∈ S₃) {ι₁ : S₁ → S₁'} {ι₃ : S₃ → S₃'}
    (hι₁ : ∀ x, Carries g x.1.1 (ι₁ x).1.1) (hι₃ : ∀ x, Carries g x.1.1 (ι₃ x).1.1)
    {θ : torsionGenerators D m j l →₀ ℤ}
    (hθ : ((absoluteRule _ _).twist (classTwist W F)).IsHatTop m (J j l) θ) :
    SignRule.HasUpperSquare ((absoluteRule _ _).twist (classTwist W F))
      ((absoluteRule _ _).twist (classTwist W' F')) m m' hjl hjl' ι₁ ι₃ (fun x => p x.1)
      (fun x => r x.1) Δ Δ' (J i j) (J i l) (J' i' j') (J' i' l') := by
  refine hasUpperSquare_of_triangles H₁ H₂ H₃ hw h₁ h₂ h₃ hK h₁' h₂' h₃' hL hi₁ hi₂ hi₃ C C'
    (fun _ _ _ v _ _ v' hv' hc => hS v v' hv' hc) (fun x₀ v₀ => ?_) hι₁ hι₃ hθ
  obtain ⟨κ, hκ⟩ := exists_levelCount_triangle_image hd ei ej el
    ((areCrossing_comp_curve (D := D) (injective_three hij hjl hil)).three (i := 0) (j := 1)
      (l := 2) (by decide) (by decide)) (isTamedTriangleFamily_of_mem Δ (hK.2.imp fun _ h => h.2))
    (isTamedTriangleFamily_of_mem Δ' (hL.2.imp fun _ h => h.2)) hKL H₁ H₂ H₃ hW hi hj hl hi' hj' hl'
    (rel_of_mem_class _ x₀) (Y := torsionGenerators D m j l) (fun y hy y' hy' =>
      joinedPoints_of_hasOneTorsionClass hθ.hasOneTorsionClass ⟨y, hy⟩ ⟨y', hy'⟩)
    (rel_of_mem_class _ v₀)
  refine ⟨κ, 0, fun x hx y hy v hv x' y' v' hx' hy' hv' => ?_⟩
  rw [pow_zero, mul_one]
  exact hκ x hx y hy v hv hx' hy' hv' _ _ hw

end RefinedNotions.SignedNaturality
