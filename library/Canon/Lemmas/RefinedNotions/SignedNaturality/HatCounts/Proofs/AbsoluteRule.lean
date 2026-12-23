/-
Lemmas only: the sign rule of the absolute orientations.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.Proofs.TriangleSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.SignRule

/-!
# The absolute sign rule

The absolute orientations of the discs and triangles of families of circles on a surface form one
sign rule.  Its values are the signs in the frames of any families that cross.

## Main definitions

* `RefinedNotions.SignedNaturality.absoluteRule`: the rule.

## Main results

* `RefinedNotions.SignedNaturality.absoluteRule_disc`,
  `RefinedNotions.SignedNaturality.absoluteRule_triangle`: its values.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FarFloer.Signs
open FarFloer.ContactIndependence (TriangleOrientation)
open FloerAnalysis.Degeneration (Gen Disc)
open FloerAnalysis.Orientation (IsTamedPath)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  (d : ℕ)

open Classical in
/-- The *absolute sign rule*: the signs of the discs and triangles of families of circles that cross
by their absolute orientations. -/
def absoluteRule : SignRule S d where
  parity a b x := endParity (crossingFrame a b x.1).1
  disc {a b P x x'} t :=
    if h : IsSmoothFamily a ∧ IsSmoothFamily b ∧ Crosses a b then
      (discOrientation h.1 h.2.1 h.2.2).diskSign (x := x) (y := x') P t.1.1 t.2.1
    else 0
  triangle {a b c K x y v} t :=
    if h : AreCrossing ![a, b, c] ∧ ∃ J, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J then
      (triangleOrientation h.1 h.2.choose_spec h.2.choose h.2.choose).triangleSign (x := x) (y := y)
        (v := v) K t.1.1 t.2.1
    else 0

variable {S d} {n : ℕ} {C : Fin n → Fin d → Circle → S} (h : AreCrossing C) {i j l : Fin n}
  (hij : i < j) (hjl : j < l)
  {𝒥 𝒥₂ 𝒥₃ : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}

include h hij in
/-- **The sign of a disc** in the frames of families that cross. -/
theorem absoluteRule_disc
    (h𝒥 : ∀ J ∈ 𝒥, IsTamedPath (torus (range ∘ C i)) (torus (range ∘ C j)) J)
    {P : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} (hP : P ∈ 𝒥)
    {x x' : Gen (C i) (C j)} (t : Disc (C i) (C j) P x x') :
    (absoluteRule S d).disc t =
      (orientationOfSigns (isSignSystem_stripSigns d) (isNormalised_stripSigns d)
        (h.extendsLocally_tori hij) h𝒥).diskSign (x := x) (y := x') P t.1.1 t.2.1 :=
  (dif_pos ⟨h.isSmoothFamily i, h.isSmoothFamily j, h.crosses i j hij⟩).trans
    (diskSign_discOrientation _ _ _ (h.frame i) (h.frame j) ⟨j, hij, rfl⟩ ⟨i, hij, rfl⟩ h𝒥 hP t.2.1)

include h hij hjl in
/-- **The sign of a triangle** in the frames of families that cross. -/
theorem absoluteRule_triangle
    {o₁ : CoherentOrientation 𝒥 (torus (range ∘ C i)) (torus (range ∘ C j))}
    {o₂ : CoherentOrientation 𝒥₂ (torus (range ∘ C j)) (torus (range ∘ C l))}
    {o₃ : CoherentOrientation 𝒥₃ (torus (range ∘ C i)) (torus (range ∘ C l))}
    {J₁ J₂ J₃ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {G : Set (Gen (C i) (C j))} (O : TriangleOrientation o₁ o₂ o₃ J₁ J₂ J₃ 𝒦 G)
    (hJ : IsTamedPath (torus (range ∘ C i)) (torus (range ∘ C j)) J)
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} (hK : K ∈ 𝒦)
    (hK' : IsTamedTriangleFamily (torus (range ∘ C i)) (torus (range ∘ C j))
      (torus (range ∘ C l)) K)
    {x : Gen (C i) (C j)} {y : Gen (C j) (C l)} {v : Gen (C i) (C l)}
    (t : Weighted.Triangle (C i) (C j) (C l) K x y v)
    (hO : ∀ r β, O.sign (x := x) (y := y) (v := v) t.1.1 K r β =
      triangleOrientationSign (triangleSigns d) (h.triple hij hjl) x.1 y v K r β) :
    (absoluteRule S d).triangle t = O.triangleSign (x := x) (y := y) (v := v) K t.1.1 t.2.1 := by
  have hex : ∃ J, IsTamedPath (torus (range ∘ C i)) (torus (range ∘ C j)) J := ⟨J, hJ⟩
  exact (dif_pos ⟨h.three hij hjl, hex⟩).trans
    (triangleSign_triangleOrientation h hij hjl O hex.choose_spec hK hK' hO t.2.1).symm

end RefinedNotions.SignedNaturality
