/-
Lemmas only: corners between related families of circles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CornerComposites
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.Composition
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.TorsionSides

/-!
# Corners between related families

Some families of a multi-diagram may be related by isotopies and handleslides, with closed sets of
generators of their pairs with other families that triangles respect and that have guards against
periodic domains.  Then torsion generators of two related families can stand in a corner of signed
triangles and in two corners of rectangles.

## Main results

* `RefinedNotions.SignedNaturality.isUpperCorner`, `RefinedNotions.SignedNaturality.isLowerCorner`,
  `RefinedNotions.SignedNaturality.isProductSetting_torsionGenerators`: triangles.
* `RefinedNotions.SignedNaturality.isRectangleSetting_upper`,
  `RefinedNotions.SignedNaturality.isRectangleSetting_lower`,
  `RefinedNotions.SignedNaturality.isRectangleSetting_outer`: rectangles.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {f : Flavour} {i j l o : Fin N}
  {T T' : Set (Fin N)}

/-- The antichains of any flavours are those of the counts that avoid the basepoint. -/
theorem isProductSetting_hat_of {f₁ f₂ f₃ : Flavour} {S₁ : Set (D.Generator i j)}
    {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}
    (H : IsProductSetting D m f₁ f₂ f₃ S₁ S₂ S₃) :
    IsProductSetting D m .hat .hat .hat S₁ S₂ S₃ where
  ne := H.ne
  one := H.one
  fst := ⟨H.fst.closed, H.fst.antichain, fun h => absurd (show (-1 : ℤ) = 0 from h) (by norm_num)⟩
  snd := ⟨H.snd.closed, H.snd.antichain, fun h => absurd (show (-1 : ℤ) = 0 from h) (by norm_num)⟩
  top := ⟨H.top.closed, H.top.antichain, fun h => absurd (show (-1 : ℤ) = 0 from h) (by norm_num)⟩
  triangles := H.triangles
  finite h := absurd (show (-1 : ℤ) = 0 from h) (by norm_num)

/-- **Triangles between three related families.** -/
theorem isProductSetting_torsionGenerators (hk : D.k = 1) (Δ : MultiAnalyticData D)
    (h : IsSide D m T) (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) : IsProductSetting D m .hat .hat .hat (torsionGenerators D m i j)
      (torsionGenerators D m j l) (torsionGenerators D m i l) :=
  isProductSetting_hat_of (f₁ := .hat) (isProductSetting_upper Δ hk hij hjl hil h.isBlock
    (isClassClosed_torsionGenerators m _) (h.hasBlockGuard hk hil hi hl _)
    (fun _ => h.hasBlockGuard hk hil hi hl _) hj hl (isClassClosed_torsionGenerators m _)
    (h.hasBlockGuard hk hij hi hj _) (fun _ => h.hasBlockGuard hk hij hi hj _)
    (h.hasBlockGuard hk hjl hj hl _))

section Half

variable {S : ∀ b : Fin N, Set (D.Generator i b)} (H : IsHalfSetting D m f i T S)
include H

/-- **Triangles of a change of the upper circles.** -/
theorem isUpperCorner (Δ : MultiAnalyticData D) (hj : j ∈ T) (hl : l ∈ T) (hjl : j ≠ l) :
    IsUpperCorner D m (S j) (S l) where
  product := isProductSetting_hat_of (H.product_upper Δ hj hl hjl)
  joined _ _ h ψ ψ' :=
    (joinedPoints_iff_upper H.one (H.ne j hj) hjl (H.ne l hl) (H.side.isBlock j hj l hl) h ψ ψ').1

/-- **Triangles of a change of the lower circles.** -/
theorem isLowerCorner (Δ : MultiAnalyticData D) (hj : j ∈ T) (hl : l ∈ T) (hjl : j ≠ l) :
    IsLowerCorner D m (swapSet (S l)) (swapSet (S j)) where
  product := isProductSetting_hat_of (H.product_lower Δ hj hl hjl)
  joined _ _ h ψ ψ' := (joinedPoints_iff_lower H.one hjl (H.ne l hl).symm (H.ne j hj).symm
    (H.side.isBlock j hj l hl) h ψ ψ').1

/-- **Rectangles of two changes of the upper circles**, one of which respects the sets. -/
theorem isRectangleSetting_upper (hj : j ∈ T) (hl : l ∈ T) (ho : o ∈ T) (hjl : j ≠ l) (hlo : l ≠ o)
    (hjo : j ≠ o) (hS : (∀ y ∈ torsionGenerators D m j l, MatchesAlong y (S j) (S l)) ∨
      ∀ y ∈ torsionGenerators D m l o, MatchesAlong y (S l) (S o)) :
    IsRectangleSetting D (S j) (torsionGenerators D m j l) (torsionGenerators D m l o) (S l)
      (torsionGenerators D m j o) (S o) where
  one := H.one
  closed₁ := H.closed j hj
  closed₂ := isClassClosed_torsionGenerators m
  closed₃ := isClassClosed_torsionGenerators m
  closed := H.closed o ho
  mem {x y z v p} hx hy hz hv ψ ψ' :=
    hS.elim (fun h => (h y hy x p ⟨ψ⟩).1 hx) fun h => (h z hz p v ⟨ψ'⟩).2 hv
  mem' _ hy hz _ ψ _ :=
    (mem_torsionGenerators_iff H.one m hjl hlo hjo H.side.isBlock hl ho hz ψ).1 hy
  antichain _ hy hz hv := (H.guard o ho).hasRectangleAntichain hv (differByLoops_upper H.one m
    (H.ne j hj) hjl hlo (H.ne o ho) (H.ne l hl) hjo H.side.isBlock hj hl ho hy hz)

/-- **Rectangles of two changes of the lower circles**, one of which respects the sets. -/
theorem isRectangleSetting_lower (hj : j ∈ T) (hl : l ∈ T) (ho : o ∈ T) (hjl : j ≠ l) (hlo : l ≠ o)
    (hjo : j ≠ o) (hS : (∀ y ∈ torsionGenerators D m j l, MatchesAlong y (S j) (S l)) ∨
      ∀ y ∈ torsionGenerators D m l o, MatchesAlong y (S l) (S o)) :
    IsRectangleSetting D (torsionGenerators D m j l) (torsionGenerators D m l o) (swapSet (S o))
      (torsionGenerators D m j o) (swapSet (S l)) (swapSet (S j)) where
  one := H.one
  closed₁ := isClassClosed_torsionGenerators m
  closed₂ := isClassClosed_torsionGenerators m
  closed₃ h := isClassClosed_swap h.symm (H.closed o ho h.symm)
  closed h := isClassClosed_swap h.symm (H.closed j hj h.symm)
  mem hx hy _ _ ψ _ :=
    (mem_torsionGenerators_iff H.one m hjl hlo hjo H.side.isBlock hl ho hy ψ).1 hx
  mem' {x y z v q} hx hy hz hv ψ ψ' := hS.elim
    (fun h => (h x hx (swapGenerator v) (swapGenerator q) ⟨rotateClass ψ'⟩).1 hv)
    fun h => (h y hy (swapGenerator q) (swapGenerator z) ⟨rotateClass ψ⟩).2 hz
  antichain hx hy _ hv := (hasDomainGuard_swap (H.ne j hj) (H.guard j hj)).hasRectangleAntichain hv
    (differByLoops_lower H.one m hjl hlo (H.ne o ho).symm (H.ne j hj).symm hjo (H.ne l hl).symm
      H.side.isBlock hj hl ho hx hy)

end Half

section Sides

variable {S : ∀ a b : Fin N, Set (D.Generator a b)} (H : IsSideSetting D m f T T' S)
include H

/-- **Rectangles of a change of the lower and one of the upper circles.** -/
theorem isRectangleSetting_outer (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T') (ho : o ∈ T')
    (hij : i ≠ j) (hlo : l ≠ o) :
    IsRectangleSetting D (torsionGenerators D m i j) (S j l) (torsionGenerators D m l o) (S i l)
      (S j o) (S i o) where
  one := H.one
  closed₁ := isClassClosed_torsionGenerators m
  closed₂ := H.closed j hj l hl
  closed₃ := isClassClosed_torsionGenerators m
  closed := H.closed i hi o ho
  mem {x y _ _ p} hx hy _ _ ψ _ := (H.mem_lower i hi j hj l hl hij x hx y p ⟨ψ⟩).1 hy
  mem' {_ y z _ q} _ hy hz _ ψ _ := (H.mem_upper j hj l hl o ho hlo z hz y q ⟨ψ⟩).1 hy
  antichain hx _ hz hv := (H.guard i hi o ho).hasRectangleAntichain hv (differByLoops_outer H.one m
    hij (H.ne j hj l hl) hlo (H.ne i hi o ho) (H.ne i hi l hl) (H.ne j hj o ho) H.lower.isBlock hi
      hj H.upper.isBlock hl ho hx hz)

end Sides

end RefinedNotions.SignedNaturality
