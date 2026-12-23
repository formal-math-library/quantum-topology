/-
Composites of the changes of circles of a system of tuples.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CircleLowerHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.SideHomComposites

/-!
# Composites of morphisms of circles with signs

The changes of circles of three families are those of any multi-diagram to which these belong.  So
they compose, and changes of the lower circles commute with changes of the upper ones.

## Main results

* `RefinedNotions.SignedNaturality.circleUpperHom_comp`: two changes of the upper circles.
* `RefinedNotions.SignedNaturality.circleLowerHom_comp`: two changes of the lower circles.
* `RefinedNotions.SignedNaturality.circleLowerHom_comp_circleUpperHom`: a change of the lower and one
  of the upper circles.
-/

open CategoryTheory Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding circleComplex
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

section Category

variable {C : Type*} [Category* C] {A A' B B' V : C}

/-- Morphisms are equal if they are so after changes of both objects. -/
theorem eq_of_changed {a : A ⟶ A'} {b : B' ⟶ B} {f f' : A ⟶ B} {f₁ f₁' : A' ⟶ B}
    {f₂ f₂' : A' ⟶ B'} (e : f₂ = f₂') (e₁ : a ≫ f₁ = f) (e₂ : f₂ ≫ b = f₁) (e₁' : a ≫ f₁' = f')
    (e₂' : f₂' ≫ b = f₁') : f = f' := by
  rw [← e₁, ← e₁', ← e₂, ← e₂', e]

/-- Composites of equal morphisms. -/
theorem comp_eq_of_eq {f f' : A ⟶ B} {g g' : B ⟶ V} {h h' : A ⟶ V} (e : f' ≫ g' = h')
    (e₁ : f = f') (e₂ : g = g') (e₃ : h = h') : f ≫ g = h := by
  rw [e₁, e₂, e₃, e]

end Category

variable [Fact (1 ≤ (3 : ℝ≥0∞))]
  {E : PointedDiagram} (W : C(E.Surface, Circle)) (m : Fin E.k) {S : TupleSystem E} {N : ℕ}
  {c : Fin N → CircleFamily E} (hc : AreFamilies E c) {i j l o : Fin N}
  {Z : MarkedSurface E.Surface}

/-- There are regular paths of two of some families. -/
theorem exists_circlePath (Δ : MultiAnalyticData hc.multi) (hij : i ≠ j) (S : TupleSystem E)
    (Z : MarkedSurface E.Surface) : ∃ r : CirclePath S (hc.isDiagramFamily i) (hc.isDiagramFamily j)
      (hc.crosses i j hij) Z, (markedMultiData (M := hc.multi) Z Δ).IsRegularPath 3 i j hij r.2.1 :=
  exists_pathDatum Δ hij (hc.gens S i j) Z

variable {T T' : Set (Fin N)} (H : IsSideSetting hc.multi m .hat T T' (hc.gens S))

/-- **The changes of the upper circles** of three of some families. -/
theorem circleUpperHom_eq_sideUpperHom (hi : i ∈ T) (hj : j ∈ T') (hl : l ∈ T') (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) (h : IsSided m .hat S ![c i, c j, c l] {0} {1, 2})
    (r : CirclePath S (hc.isDiagramFamily i) (hc.isDiagramFamily j) (hc.crosses i j hij) Z)
    (q : CirclePath S (hc.isDiagramFamily i) (hc.isDiagramFamily l) (hc.crosses i l hil) Z) :
    circleUpperHom W m h r q = sideUpperHom H W hi hj hl hij hjl hil r q := by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (D := hc.multi)
  obtain ⟨r', hr⟩ := exists_circlePath hc Δ hij S Z
  obtain ⟨q', hq⟩ := exists_circlePath hc Δ hil S Z
  have e := circleUpperHom_eq W m hc h (mem_singleton i) hij.symm hil.symm hr hq
    (isSurfaceUpperHom_sideUpperHom H W hi hj hl hij hjl hil hr hq)
  have h₁ := H.isDiscSetting hi hj hij
  have h₂ := H.isDiscSetting hi hl hil
  exact eq_of_changed e
    (circlePathIso_comp_circleUpperHom W m h (hk := H.one) (hS := h₁) r r' q)
    (circleUpperHom_comp_circlePathIso W m h (hk := H.one) (hS := h₂) r' q' q)
    (signedPathIso_comp_sideUpperHom H W hi hj hl hij hjl hil h₁ r r' q)
    (sideUpperHom_comp_signedPathIso H W hi hj hl hij hjl hil h₂ r' q' q)

/-- **The changes of the lower circles** of three of some families. -/
theorem circleLowerHom_eq_sideLowerHom (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T') (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) (h : IsSided m .hat S ![c i, c j, c l] {0, 1} {2})
    (r : CirclePath S (hc.isDiagramFamily j) (hc.isDiagramFamily l) (hc.crosses j l hjl) Z)
    (q : CirclePath S (hc.isDiagramFamily i) (hc.isDiagramFamily l) (hc.crosses i l hil) Z) :
    circleLowerHom W m h r q = sideLowerHom H W hi hj hl hij hjl hil r q := by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (D := hc.multi)
  obtain ⟨r', hr⟩ := exists_circlePath hc Δ hjl S Z
  obtain ⟨q', hq⟩ := exists_circlePath hc Δ hil S Z
  have hi' : i ∈ ({i, j} : Set (Fin N)) := by simp
  have hj' : j ∈ ({i, j} : Set (Fin N)) := by simp
  have hl' : l ∉ ({i, j} : Set (Fin N)) := by simp [hil.symm, hjl.symm]
  have e := circleLowerHom_eq W m hc h hi' hj' hl' hr hq
    (isSurfaceLowerHom_sideLowerHom H W hi hj hl hij hjl hil hi' hj' hl' hr hq)
  have h₁ := H.isDiscSetting hj hl hjl
  have h₂ := H.isDiscSetting hi hl hil
  exact eq_of_changed e
    (circlePathIso_comp_circleLowerHom W m h (hk := H.one) (hS := h₁) r r' q)
    (circleLowerHom_comp_circlePathIso W m h (hk := H.one) (hS := h₂) r' q' q)
    (signedPathIso_comp_sideLowerHom H W hi hj hl hij hjl hil h₁ r r' q)
    (sideLowerHom_comp_signedPathIso H W hi hj hl hij hjl hil h₂ r' q' q)

include H

/-- **Two changes of the upper circles** are one change. -/
theorem circleUpperHom_comp (hi : i ∈ T) (hj : j ∈ T') (hl : l ∈ T') (ho : o ∈ T') (hij : i ≠ j)
    (hil : i ≠ l) (hio : i ≠ o) (hjl : j ≠ l) (hlo : l ≠ o) (hjo : j ≠ o)
    (h₁ : IsSided m .hat S ![c i, c j, c l] {0} {1, 2})
    (h₂ : IsSided m .hat S ![c i, c l, c o] {0} {1, 2})
    (h₃ : IsSided m .hat S ![c i, c j, c o] {0} {1, 2})
    (r : CirclePath S (hc.isDiagramFamily i) (hc.isDiagramFamily j) (hc.crosses i j hij) Z)
    (q : CirclePath S (hc.isDiagramFamily i) (hc.isDiagramFamily l) (hc.crosses i l hil) Z)
    (t : CirclePath S (hc.isDiagramFamily i) (hc.isDiagramFamily o) (hc.crosses i o hio) Z) :
    circleUpperHom W m h₁ r q ≫ circleUpperHom W m h₂ q t = circleUpperHom W m h₃ r t :=
  comp_eq_of_eq (sideUpperHom_comp H W hi hj hl ho hij hjl hil hlo hjo hio r q t)
    (circleUpperHom_eq_sideUpperHom W m hc H hi hj hl hij hjl hil h₁ r q)
    (circleUpperHom_eq_sideUpperHom W m hc H hi hl ho hil hlo hio h₂ q t)
    (circleUpperHom_eq_sideUpperHom W m hc H hi hj ho hij hjo hio h₃ r t)

/-- **Two changes of the lower circles** are one change. -/
theorem circleLowerHom_comp (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T) (ho : o ∈ T') (hij : i ≠ j)
    (hil : i ≠ l) (hio : i ≠ o) (hjl : j ≠ l) (hlo : l ≠ o) (hjo : j ≠ o)
    (h₁ : IsSided m .hat S ![c j, c l, c o] {0, 1} {2})
    (h₂ : IsSided m .hat S ![c i, c j, c o] {0, 1} {2})
    (h₃ : IsSided m .hat S ![c i, c l, c o] {0, 1} {2})
    (r : CirclePath S (hc.isDiagramFamily l) (hc.isDiagramFamily o) (hc.crosses l o hlo) Z)
    (q : CirclePath S (hc.isDiagramFamily j) (hc.isDiagramFamily o) (hc.crosses j o hjo) Z)
    (t : CirclePath S (hc.isDiagramFamily i) (hc.isDiagramFamily o) (hc.crosses i o hio) Z) :
    circleLowerHom W m h₁ r q ≫ circleLowerHom W m h₂ q t = circleLowerHom W m h₃ r t :=
  comp_eq_of_eq (sideLowerHom_comp H W hi hj hl ho hij hjl hil hlo hjo hio r q t)
    (circleLowerHom_eq_sideLowerHom W m hc H hj hl ho hjl hlo hjo h₁ r q)
    (circleLowerHom_eq_sideLowerHom W m hc H hi hj ho hij hjo hio h₂ q t)
    (circleLowerHom_eq_sideLowerHom W m hc H hi hl ho hil hlo hio h₃ r t)

/-- **Changes of the lower circles commute with changes of the upper ones.** -/
theorem circleLowerHom_comp_circleUpperHom (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T') (ho : o ∈ T')
    (hij : i ≠ j) (hil : i ≠ l) (hio : i ≠ o) (hjl : j ≠ l) (hlo : l ≠ o) (hjo : j ≠ o)
    (h₁ : IsSided m .hat S ![c i, c j, c l] {0, 1} {2})
    (h₂ : IsSided m .hat S ![c i, c l, c o] {0} {1, 2})
    (h₃ : IsSided m .hat S ![c j, c l, c o] {0} {1, 2})
    (h₄ : IsSided m .hat S ![c i, c j, c o] {0, 1} {2})
    (r : CirclePath S (hc.isDiagramFamily j) (hc.isDiagramFamily l) (hc.crosses j l hjl) Z)
    (q : CirclePath S (hc.isDiagramFamily i) (hc.isDiagramFamily l) (hc.crosses i l hil) Z)
    (q' : CirclePath S (hc.isDiagramFamily j) (hc.isDiagramFamily o) (hc.crosses j o hjo) Z)
    (t : CirclePath S (hc.isDiagramFamily i) (hc.isDiagramFamily o) (hc.crosses i o hio) Z) :
    circleLowerHom W m h₁ r q ≫ circleUpperHom W m h₂ q t =
      circleUpperHom W m h₃ r q' ≫ circleLowerHom W m h₄ q' t :=
  comp_eq_of_eq
    (sideLowerHom_comp_sideUpperHom H W hi hj hl ho hij hjl hil hlo hjo hio r q q' t)
    (circleLowerHom_eq_sideLowerHom W m hc H hi hj hl hij hjl hil h₁ r q)
    (circleUpperHom_eq_sideUpperHom W m hc H hi hl ho hil hlo hio h₂ q t)
    (comp_eq_of_eq rfl (circleUpperHom_eq_sideUpperHom W m hc H hj hl ho hjl hlo hjo h₃ r q')
      (circleLowerHom_eq_sideLowerHom W m hc H hi hj ho hij hjo hio h₄ q' t) rfl)

end RefinedNotions.SignedNaturality
