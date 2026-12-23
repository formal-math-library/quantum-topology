/-
Theories of circles whose exchanges count triangles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.SignedCircles
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.ZeroExchanges

/-!
# Exchanges that count triangles

In a theory of circles with values in groups modulo signs the exchanges of the upper circles may
count triangles.  Then an exchange without triangles is zero, so are two exchanges in a row when no
two triangles follow each other, and on an admissible multi-diagram two exchanges in a row are one
exchange as soon as the generators are a setting for the associativity of triangles and the product
of the tops is the top.

## Main definitions

* `RefinedNotions.SignedNaturality.CircleTheory.CountsTriangles`: such theories.

## Main results

* `RefinedNotions.SignedNaturality.countsTriangles_circleTheory`: the theory of the signed groups.
-/

open CategoryTheory Limits Set HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerAnalysis.Isotopy (IsDiagramFamily)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **Settings on a marked surface.** -/
theorem IsRectangleSetting.marked {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l o : Fin N}
    {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator i l)} {S₃ : Set (D.Generator i o)}
    (H : IsRectangleSetting D S₁ (torsionGenerators D m j l) (torsionGenerators D m l o) S₂
      (torsionGenerators D m j o) S₃) (hD : D.IsAdmissible) (hij : i ≠ j) (hjl : j ≠ l)
    (hlo : l ≠ o) (hjo : j ≠ o) (hio : i ≠ o) (Z : MarkedSurface D.Surface) :
    IsRectangleSetting (markedMulti D Z) (markedPoint D Z i j '' S₁)
      (torsionGenerators (markedMulti D Z) m j l) (torsionGenerators (markedMulti D Z) m l o)
      (markedPoint D Z i l '' S₂) (torsionGenerators (markedMulti D Z) m j o)
      (markedPoint D Z i o '' S₃) where
  one := H.one
  closed₁ _ := isClassClosed_markedPoint Z (H.closed₁ _)
  closed₂ := isClassClosed_torsionGenerators (D := markedMulti D Z) m
  closed₃ := isClassClosed_torsionGenerators (D := markedMulti D Z) m
  closed _ := isClassClosed_markedPoint Z (H.closed _)
  mem {_ _ _ _ p} := by
    rw [← image_markedPoint_torsionGenerators (M := D) m hjl Z,
      ← image_markedPoint_torsionGenerators (M := D) m hlo Z]
    rintro ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩ ⟨v, hv, rfl⟩ ψ ψ'
    obtain ⟨p, rfl⟩ := (markedPoint D Z i l).surjective p
    exact ⟨p, H.mem hx hy hz hv (nonempty_triangleClass_of_marked Z ψ).some
      (nonempty_triangleClass_of_marked Z ψ').some, rfl⟩
  mem' {_ _ _ _ q} := by
    rw [← image_markedPoint_torsionGenerators (M := D) m hjl Z,
      ← image_markedPoint_torsionGenerators (M := D) m hlo Z,
      ← image_markedPoint_torsionGenerators (M := D) m hjo Z]
    rintro ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩ ⟨v, hv, rfl⟩ ψ ψ'
    obtain ⟨q, rfl⟩ := (markedPoint D Z j o).surjective q
    exact ⟨q, H.mem' hx hy hz hv (nonempty_triangleClass_of_marked Z ψ).some
      (nonempty_triangleClass_of_marked Z ψ').some, rfl⟩
  antichain {x y z v} _ _ _ _ :=
    hasRectangleAntichain_of_isAdmissible (isAdmissible_marked hD Z) hij hjl hlo hio x y z v

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {E : PointedDiagram} {m : Fin E.k}

/-- In the theory `K` the exchanges of the upper circles *count triangles*: without triangles they
are zero, and two exchanges in a row are zero when no two triangles follow each other.  On an
admissible multi-diagram they are one exchange, when triangles are associative for the generators
and the product of the tops is the top. -/
structure CircleTheory.CountsTriangles (K : CircleTheory .hat m SignedGroup.{0}) : Prop where
  turnHom_eq_zero {S S' : TupleSystem E} {a b b' : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hb' : IsDiagramFamily E b'} {hx : CurveFamily.Crosses a b}
    {hx' : CurveFamily.Crosses a b'} {Z : MarkedSurface E.Surface} (hc : AreFamilies E ![a, b, b'])
    (h₀ : ∀ x ∈ hc.gens S 0 1, ∀ y ∈ torsionGenerators hc.multi m 1 2, ∀ v ∈ hc.gens S' 0 2,
      IsEmpty (hc.multi.TriClass x y v)) (h : K.Exchanged S S' ![a, b, b'] ![0, 1, 2])
    (r : CirclePath S ha hb hx Z) (q : CirclePath S' ha hb' hx' Z) : K.turnHom h r q = 0
  comp_eq_zero {S S' S'' : TupleSystem E} {a b b' b'' : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hb' : IsDiagramFamily E b'} {hb'' : IsDiagramFamily E b''}
    {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a b'}
    {hx'' : CurveFamily.Crosses a b''} {Z : MarkedSurface E.Surface}
    (hc : AreFamilies E ![a, b, b', b'']) (hD : hc.multi.IsAdmissible)
    (h₀ : ∀ x ∈ hc.gens S 0 1, ∀ y ∈ torsionGenerators hc.multi m 1 2, ∀ p ∈ hc.gens S' 0 2,
      ∀ z ∈ torsionGenerators hc.multi m 2 3, ∀ v ∈ hc.gens S'' 0 3, hc.multi.TriClass x y p →
        IsEmpty (hc.multi.TriClass p z v)) (h₁ : K.Exchanged S S' ![a, b, b'] ![0, 1, 2])
    (h₂ : K.Exchanged S' S'' ![a, b', b''] ![0, 1, 2]) (r : CirclePath S ha hb hx Z)
    (q : CirclePath S' ha hb' hx' Z) (t : CirclePath S'' ha hb'' hx'' Z) :
    K.turnHom h₁ r q ≫ K.turnHom h₂ q t = 0
  comp_eq {S S' S'' : TupleSystem E} {a b b' b'' : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hb' : IsDiagramFamily E b'} {hb'' : IsDiagramFamily E b''}
    {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a b'}
    {hx'' : CurveFamily.Crosses a b''} {Z : MarkedSurface E.Surface}
    (hc : AreFamilies E ![a, b, b', b'']) (hD : hc.multi.IsAdmissible)
    (H : IsRectangleSetting hc.multi (hc.gens S 0 1) (torsionGenerators hc.multi m 1 2)
      (torsionGenerators hc.multi m 2 3) (hc.gens S' 0 2) (torsionGenerators hc.multi m 1 3)
      (hc.gens S'' 0 3))
    (span : familySpan hc.multi 2 ≤ familySpan hc.multi 1 ⊔ familySpan hc.multi 3)
    (pure : IsPureIn (familySpan hc.multi 2 ⊔ familySpan hc.multi 3))
    (ht : K.TopTriple ![b, b', b''] Z) (h₁ : K.Exchanged S S' ![a, b, b'] ![0, 1, 2])
    (h₂ : K.Exchanged S' S'' ![a, b', b''] ![0, 1, 2])
    (h₃ : K.Exchanged S S'' ![a, b, b''] ![0, 1, 2]) (r : CirclePath S ha hb hx Z)
    (q : CirclePath S' ha hb' hx' Z) (t : CirclePath S'' ha hb'' hx'' Z) :
    K.turnHom h₁ r q ≫ K.turnHom h₂ q t = K.turnHom h₃ r t

section Rectangle

variable {S S' S'' : TupleSystem E} {a b b' b'' : CircleFamily E} {ha : IsDiagramFamily E a}
  {hb : IsDiagramFamily E b} {hb' : IsDiagramFamily E b'} {hb'' : IsDiagramFamily E b''}
  {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a b'} {hx'' : CurveFamily.Crosses a b''}
  {W : C(E.Surface, Circle)} {Z : MarkedSurface E.Surface} (hc : AreFamilies E ![a, b, b', b''])
  (hD : hc.multi.IsAdmissible)
include hD

/-- **Two exchanges of the upper circles** of an admissible multi-diagram are one exchange. -/
theorem circleTurnHom_comp_of_isRectangleSetting
    (H : IsRectangleSetting hc.multi (hc.gens S 0 1) (torsionGenerators hc.multi m 1 2)
      (torsionGenerators hc.multi m 2 3) (hc.gens S' 0 2) (torsionGenerators hc.multi m 1 3)
      (hc.gens S'' 0 3))
    (span : familySpan hc.multi 2 ≤ familySpan hc.multi 1 ⊔ familySpan hc.multi 3)
    (pure : IsPureIn (familySpan hc.multi 2 ⊔ familySpan hc.multi 3))
    (ht : IsIntegralTriple m ![b, b', b''] Z) (h₁ : AreTurned W m S S' ![a, b, b'] ![0, 1, 2])
    (h₂ : AreTurned W m S' S'' ![a, b', b''] ![0, 1, 2])
    (h₃ : AreTurned W m S S'' ![a, b, b''] ![0, 1, 2]) (r : CirclePath S ha hb hx Z)
    (q : CirclePath S' ha hb' hx' Z) (t : CirclePath S'' ha hb'' hx'' Z) :
    circleTurnHom W m h₁ r q ≫ circleTurnHom W m h₂ q t = circleTurnHom W m h₃ r t := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have hZ := isAdmissible_marked hD Z
  have tors {i j : Fin 4} := isClassClosed_torsionGenerators (D := markedMulti hc.multi Z) m
    (a := i) (b := j)
  have H' := H.marked hD h01 h12 h23 h13 h03 Z
  have k₂ := isClassClosed_markedPoint (M := hc.multi) (i := 0) (j := 2) (hij := h02) Z
    (h₁.isUpperCorner (i := 0) (j := 1) (l := 2) rfl rfl rfl).product.top.closed
  exact circleTurnHom_comp hc h01 h02 h03 H'
    (isProductSetting_hat (D := markedMulti hc.multi Z) H.one hZ (H'.closed₁ h01) (tors h12) k₂)
    (isProductSetting_hat (D := markedMulti hc.multi Z) H.one hZ k₂ (tors h23) (H'.closed h03))
    (isProductSetting_hat (D := markedMulti hc.multi Z) H.one hZ (H'.closed₁ h01) (tors h13)
      (H'.closed h03))
    (ht.hasTopCycles hc H.one h12 h23 h13 span pure) h₁ h₂ h₃ r q t

end Rectangle

/-- **The exchanges of the signed groups** count triangles. -/
theorem countsTriangles_circleTheory (W : C(E.Surface, Circle)) :
    (circleTheory W m).CountsTriangles where
  turnHom_eq_zero hc h₀ h r q := circleTurnHom_eq_zero hc h₀ (h W) r q
  comp_eq_zero hc hD h₀ h₁ h₂ r q t :=
    show circleTurnHom W m (h₁ W) r q ≫ circleTurnHom W m (h₂ W) q t = 0 from
      circleTurnHom_comp_eq_zero hc hD (i := 0) (j := 1) (l := 2) (o := 3) (by decide)
        (by decide) (by decide) (by decide) (by decide) h₀ (h₁ W) (h₂ W) r q t
  comp_eq hc hD H span pure ht h₁ h₂ h₃ r q t :=
    circleTurnHom_comp_of_isRectangleSetting hc hD H span pure ht (h₁ W) (h₂ W) (h₃ W) r q t

end RefinedNotions.SignedNaturality
