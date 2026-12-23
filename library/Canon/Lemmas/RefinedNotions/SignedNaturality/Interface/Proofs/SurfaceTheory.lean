/-
Theories of the complexes of pairs of families of circles on all surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.CircleTheory
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.CarriedDiagrams
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.ImageCircles
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PositiveDatum

/-!
# Theories of circles on all surfaces

Over the integers a complex of two families of circles is formed with signs, and characters of the
first homology of the surface change them.  So a theory of surfaces has for each surface and each
class of degree one a theory of circles.  A diffeomorphism that carries circles, generators and path
to those of another surface gives a morphism of the objects, when the two classes have the same
values on the windings that the lower and the upper circles have in common.

## Main definitions

* `RefinedNotions.SignedNaturality.IsCarried`: a diffeomorphism carries one path to another one.
* `RefinedNotions.SignedNaturality.SurfaceTheory`: theories of circles on all surfaces.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open FurtherProofs.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {P Q R : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- The diffeomorphism `Φ` carries the circles of the path `r`, in any order and with any
parameters, to those of the path `r'`, and its generators to generators.  A biholomorphism of the
surfaces of the two paths that fits to `Φ` carries the one path to the other. -/
structure IsCarried (Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface) {S : TupleSystem P}
    {a b : CircleFamily P} {ha : IsDiagramFamily P a} {hb : IsDiagramFamily P b}
    {hx : CurveFamily.Crosses a b} {Z : MarkedSurface P.Surface} (r : CirclePath S ha hb hx Z)
    {S' : TupleSystem Q} {a' b' : CircleFamily Q} {ha' : IsDiagramFamily Q a'}
    {hb' : IsDiagramFamily Q b'} {hx' : CurveFamily.Crosses a' b'} {Z' : MarkedSurface Q.Surface}
    (r' : CirclePath S' ha' hb' hx' Z') : Prop where
  /-- The circles. -/
  diagram : IsCarriedDiagram (withCircles ha hb hx) (withCircles ha' hb' hx') Φ
  /-- The generators. -/
  mem : ∀ x ∈ {x | x.1 ∈ S a b}, diagram.generatorEquiv x ∈ {x | x.1 ∈ S' a' b'}
  /-- The generators of the first path are closed under classes. -/
  isClassClosed : IsClassClosed (withCircles ha hb hx) {x | x.1 ∈ S a b}
  /-- The paths. -/
  path : ∃ κ : Z.Carrier ≃ₜ Z'.Carrier,
    (MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ.symm) ∧
      (∀ p, κ (Z.map p) = Z'.map (Φ p)) ∧ IntertwinesPaths κ r.2.1 r'.2.1

/-- The classes `κ` on the one surface and `κ'` on the other one have the same values modulo two on
the windings in `L`. -/
def AgreeOn (Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface)
    (L : Submodule ℤ (H1 P.Surface →ₗ[ℤ] ℤ)) (κ : H1 P.Surface) (κ' : H1 Q.Surface) : Prop :=
  ∀ l ∈ L, l κ ≡ l (pullback (Φ.toHomeomorph : C(P.Surface, Q.Surface)) κ') [ZMOD 2]

/-- The windings along the circles of a family. -/
abbrev circleSpan (a : CircleFamily P) : Submodule ℤ (H1 P.Surface →ₗ[ℤ] ℤ) :=
  windingSpan (range (range ∘ a))

/-- A *theory of surfaces* for the flavour `f` with values in the category `C`: a theory of circles
for each surface and each class of degree one, and morphisms between the objects of paths that a
diffeomorphism carries to each other. -/
structure SurfaceTheory (f : Flavour) (C : Type u) [Category.{v} C] where
  /-- The theory of circles of one surface. -/
  on (P : PointedDiagram) (m : Fin P.k) (κ : H1 P.Surface) : CircleTheory f m C
  /-- The morphism of a diffeomorphism. -/
  carry {P Q : PointedDiagram} (m : Fin P.k) (m' : Fin Q.k) {κ : H1 P.Surface} {κ' : H1 Q.Surface}
    {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface} {S : TupleSystem P} {a b : CircleFamily P}
    {ha : IsDiagramFamily P a} {hb : IsDiagramFamily P b} {hx : CurveFamily.Crosses a b}
    {Z : MarkedSurface P.Surface} {r : CirclePath S ha hb hx Z} {S' : TupleSystem Q}
    {a' b' : CircleFamily Q} {ha' : IsDiagramFamily Q a'} {hb' : IsDiagramFamily Q b'}
    {hx' : CurveFamily.Crosses a' b'} {Z' : MarkedSurface Q.Surface}
    {r' : CirclePath S' ha' hb' hx' Z'} (h : IsCarried Φ r r')
    (hκ : AgreeOn Φ (circleSpan a ⊓ circleSpan b) κ κ') : (on P m κ).obj r ⟶ (on Q m' κ').obj r'
  mono_carry {P Q : PointedDiagram} {m : Fin P.k} {m' : Fin Q.k} {κ : H1 P.Surface}
    {κ' : H1 Q.Surface} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface} {S : TupleSystem P}
    {a b : CircleFamily P} {ha : IsDiagramFamily P a} {hb : IsDiagramFamily P b}
    {hx : CurveFamily.Crosses a b} {Z : MarkedSurface P.Surface} {r : CirclePath S ha hb hx Z}
    {S' : TupleSystem Q} {a' b' : CircleFamily Q} {ha' : IsDiagramFamily Q a'}
    {hb' : IsDiagramFamily Q b'} {hx' : CurveFamily.Crosses a' b'} {Z' : MarkedSurface Q.Surface}
    {r' : CirclePath S' ha' hb' hx' Z'} (h : IsCarried Φ r r')
    (hκ : AgreeOn Φ (circleSpan a ⊓ circleSpan b) κ κ') : Mono (carry m m' h hκ)
  isIso_carry {P Q : PointedDiagram} {m : Fin P.k} {m' : Fin Q.k} {κ : H1 P.Surface}
    {κ' : H1 Q.Surface} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface} {S : TupleSystem P}
    {a b : CircleFamily P} {ha : IsDiagramFamily P a} {hb : IsDiagramFamily P b}
    {hx : CurveFamily.Crosses a b} {Z : MarkedSurface P.Surface} {r : CirclePath S ha hb hx Z}
    {S' : TupleSystem Q} {a' b' : CircleFamily Q} {ha' : IsDiagramFamily Q a'}
    {hb' : IsDiagramFamily Q b'} {hx' : CurveFamily.Crosses a' b'} {Z' : MarkedSurface Q.Surface}
    {r' : CirclePath S' ha' hb' hx' Z'} (h : IsCarried Φ r r')
    (hκ : AgreeOn Φ (circleSpan a ⊓ circleSpan b) κ κ')
    (hS : ∀ x, h.diagram.generatorEquiv x ∈ {x | x.1 ∈ S' a' b'} → x ∈ {x | x.1 ∈ S a b}) :
    IsIso (carry m m' h hκ)
  carry_comp {P Q R : PointedDiagram} {m : Fin P.k} {m' : Fin Q.k} {m'' : Fin R.k}
    {κ : H1 P.Surface} {κ' : H1 Q.Surface} {κ'' : H1 R.Surface}
    {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface}
    {Ψ : Q.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R.Surface} {S : TupleSystem P} {a b : CircleFamily P}
    {ha : IsDiagramFamily P a} {hb : IsDiagramFamily P b} {hx : CurveFamily.Crosses a b}
    {Z : MarkedSurface P.Surface} {r : CirclePath S ha hb hx Z} {S' : TupleSystem Q}
    {a' b' : CircleFamily Q} {ha' : IsDiagramFamily Q a'} {hb' : IsDiagramFamily Q b'}
    {hx' : CurveFamily.Crosses a' b'} {Z' : MarkedSurface Q.Surface}
    {r' : CirclePath S' ha' hb' hx' Z'} {S'' : TupleSystem R} {a'' b'' : CircleFamily R}
    {ha'' : IsDiagramFamily R a''} {hb'' : IsDiagramFamily R b''}
    {hx'' : CurveFamily.Crosses a'' b''} {Z'' : MarkedSurface R.Surface}
    {r'' : CirclePath S'' ha'' hb'' hx'' Z''} (h : IsCarried Φ r r') (h' : IsCarried Ψ r' r'')
    (h'' : IsCarried (Φ.trans Ψ) r r'') (hκ : AgreeOn Φ (circleSpan a ⊓ circleSpan b) κ κ')
    (hκ' : AgreeOn Ψ (circleSpan a' ⊓ circleSpan b') κ' κ'')
    (hκ'' : AgreeOn (Φ.trans Ψ) (circleSpan a ⊓ circleSpan b) κ κ'') :
    carry m m' h hκ ≫ carry m' m'' h' hκ' = carry m m'' h'' hκ''
  transport_comp_carry {P Q : PointedDiagram} {m : Fin P.k} {m' : Fin Q.k} {κ : H1 P.Surface}
    {κ' : H1 Q.Surface} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface} {S : TupleSystem P}
    {a b : CircleFamily P} {ha : IsDiagramFamily P a} {hb : IsDiagramFamily P b}
    {hx : CurveFamily.Crosses a b} {Y Z : MarkedSurface P.Surface} {r : CirclePath S ha hb hx Y}
    {q : CirclePath S ha hb hx Z} {S' : TupleSystem Q} {a' b' : CircleFamily Q}
    {ha' : IsDiagramFamily Q a'} {hb' : IsDiagramFamily Q b'} {hx' : CurveFamily.Crosses a' b'}
    {Y' Z' : MarkedSurface Q.Surface} {r' : CirclePath S' ha' hb' hx' Y'}
    {q' : CirclePath S' ha' hb' hx' Z'} (h : IsCarried Φ r r') (h' : IsCarried Φ q q')
    (hκ : AgreeOn Φ (circleSpan a ⊓ circleSpan b) κ κ') {hk hS hord hk' hS' hord'} :
    ((on P m κ).transport hk hS hord r q).hom ≫ carry m m' h' hκ =
      carry m m' h hκ ≫ ((on Q m' κ').transport hk' hS' hord' r' q').hom
  upperHom_comp_carry {P Q : PointedDiagram} {m : Fin P.k} {m' : Fin Q.k} {κ : H1 P.Surface}
    {κ' : H1 Q.Surface} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface} {S : TupleSystem P}
    {a b c : CircleFamily P} {ha : IsDiagramFamily P a} {hb : IsDiagramFamily P b}
    {hc : IsDiagramFamily P c} {hab : CurveFamily.Crosses a b} {hac : CurveFamily.Crosses a c}
    {Z : MarkedSurface P.Surface} {r : CirclePath S ha hb hab Z} {q : CirclePath S ha hc hac Z}
    {S' : TupleSystem Q} {a' b' c' : CircleFamily Q} {ha' : IsDiagramFamily Q a'}
    {hb' : IsDiagramFamily Q b'} {hc' : IsDiagramFamily Q c'} {hab' : CurveFamily.Crosses a' b'}
    {hac' : CurveFamily.Crosses a' c'} {Z' : MarkedSurface Q.Surface}
    {r' : CirclePath S' ha' hb' hab' Z'} {q' : CirclePath S' ha' hc' hac' Z'}
    (h : IsCarried Φ r r') (h' : IsCarried Φ q q')
    (hκ : AgreeOn Φ (circleSpan a ⊓ circleSpan b) κ κ')
    (hκ' : AgreeOn Φ (circleSpan a ⊓ circleSpan c) κ κ') (H : IsSided m f S ![a, b, c] {0} {1, 2})
    (H' : IsSided m' f S' ![a', b', c'] {0} {1, 2}) :
    (on P m κ).upperHom H r q ≫ carry m m' h' hκ' =
      carry m m' h hκ ≫ (on Q m' κ').upperHom H' r' q'
  lowerHom_comp_carry {P Q : PointedDiagram} {m : Fin P.k} {m' : Fin Q.k} {κ : H1 P.Surface}
    {κ' : H1 Q.Surface} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface} {S : TupleSystem P}
    {a b c : CircleFamily P} {ha : IsDiagramFamily P a} {hb : IsDiagramFamily P b}
    {hc : IsDiagramFamily P c} {hbc : CurveFamily.Crosses b c} {hac : CurveFamily.Crosses a c}
    {Z : MarkedSurface P.Surface} {r : CirclePath S hb hc hbc Z} {q : CirclePath S ha hc hac Z}
    {S' : TupleSystem Q} {a' b' c' : CircleFamily Q} {ha' : IsDiagramFamily Q a'}
    {hb' : IsDiagramFamily Q b'} {hc' : IsDiagramFamily Q c'} {hbc' : CurveFamily.Crosses b' c'}
    {hac' : CurveFamily.Crosses a' c'} {Z' : MarkedSurface Q.Surface}
    {r' : CirclePath S' hb' hc' hbc' Z'} {q' : CirclePath S' ha' hc' hac' Z'}
    (h : IsCarried Φ r r') (h' : IsCarried Φ q q')
    (hκ : AgreeOn Φ (circleSpan b ⊓ circleSpan c) κ κ')
    (hκ' : AgreeOn Φ (circleSpan a ⊓ circleSpan c) κ κ') (H : IsSided m f S ![a, b, c] {0, 1} {2})
    (H' : IsSided m' f S' ![a', b', c'] {0, 1} {2}) :
    (on P m κ).lowerHom H r q ≫ carry m m' h' hκ' =
      carry m m' h hκ ≫ (on Q m' κ').lowerHom H' r' q'
  turnHom_comp_carry {P Q : PointedDiagram} {m : Fin P.k} {m' : Fin Q.k} {κ : H1 P.Surface}
    {κ' : H1 Q.Surface} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface} {hd : Q.d = P.d}
    {S T : TupleSystem P} {a b c : CircleFamily P} {ha : IsDiagramFamily P a}
    {hb : IsDiagramFamily P b} {hc : IsDiagramFamily P c} {hab : CurveFamily.Crosses a b}
    {hac : CurveFamily.Crosses a c} {Z : MarkedSurface P.Surface} {r : CirclePath S ha hb hab Z}
    {q : CirclePath T ha hc hac Z} {S' T' : TupleSystem Q}
    {ha' : IsDiagramFamily Q (imageCircles Φ hd a)} {hb' : IsDiagramFamily Q (imageCircles Φ hd b)}
    {hc' : IsDiagramFamily Q (imageCircles Φ hd c)}
    {hab' : CurveFamily.Crosses (imageCircles Φ hd a) (imageCircles Φ hd b)}
    {hac' : CurveFamily.Crosses (imageCircles Φ hd a) (imageCircles Φ hd c)}
    {Z' : MarkedSurface Q.Surface} {r' : CirclePath S' ha' hb' hab' Z'}
    {q' : CirclePath T' ha' hc' hac' Z'} (h : IsCarried Φ r r') (h' : IsCarried Φ q q')
    (hT : ∀ x, h'.diagram.generatorEquiv x ∈
      {x | x.1 ∈ T' (imageCircles Φ hd a) (imageCircles Φ hd c)} → x ∈ {x | x.1 ∈ T a c})
    (hκ : AgreeOn Φ (circleSpan a ⊓ (circleSpan b ⊔ circleSpan c)) κ κ') (hκb hκc)
    (H : (on P m κ).Exchanged S T ![a, b, c] ![0, 1, 2])
    (H' : (on Q m' κ').Exchanged S' T'
      ![imageCircles Φ hd a, imageCircles Φ hd b, imageCircles Φ hd c] ![0, 1, 2]) :
    (on P m κ).turnHom H r q ≫ carry m m' h' hκc =
      carry m m' h hκb ≫ (on Q m' κ').turnHom H' r' q'
  carry_eq_transport {P : PointedDiagram} {m : Fin P.k} {κ : H1 P.Surface} {S : TupleSystem P}
    {a b : CircleFamily P} {ha : IsDiagramFamily P a} {hb : IsDiagramFamily P b}
    {hx : CurveFamily.Crosses a b} {Y Z : MarkedSurface P.Surface} {r : CirclePath S ha hb hx Y}
    {q : CirclePath S ha hb hx Z} (h : IsCarried (.refl _ _ _) r q) {hκ hk hS hord} :
    carry m m (κ := κ) (κ' := κ) h hκ = ((on P m κ).transport hk hS hord r q).hom
  exists_carry_eq_transport {P : PointedDiagram} {m : Fin P.k} {κ : H1 P.Surface}
    {S : TupleSystem P} {a b : CircleFamily P} {ha : IsDiagramFamily P a}
    {hb : IsDiagramFamily P b} {hx : CurveFamily.Crosses a b}
    {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P.Surface} (hΦ : IsOrientationPreservingOn Φ univ)
    (hw : ∀ j, Φ (P.w j) = P.w j) (hl : ∀ i t, Φ (a i t) = a i t) (hu : ∀ i t, Φ (b i t) = b i t)
    {Z : MarkedSurface P.Surface} {A A' : AnalyticData (withCircles ha hb hx)}
    {J : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace Z.Carrier P.d)} {h₀ h₁ h₂ h₃}
    (h : PositiveDatum.IsJoined (D := withCircles ha hb hx) (S := {x | x.1 ∈ S a b})
      ⟨Z, A, J, h₀, h₁⟩ ⟨markedThrough ⟨P.Surface, Φ, hΦ⟩ Z, A', J, h₂, h₃⟩) (hk hS hord) :
    ∃ (r : CirclePath S ha hb hx Z)
      (q : CirclePath S ha hb hx (markedThrough ⟨P.Surface, Φ, hΦ⟩ Z)) (h : IsCarried Φ q r),
      ∀ hκ, carry m m (κ := κ) (κ' := κ) h hκ = ((on P m κ).transport hk hS hord q r).hom

end RefinedNotions.SignedNaturality
