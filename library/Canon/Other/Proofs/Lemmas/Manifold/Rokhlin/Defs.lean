import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EvenPresentation.Characteristic
import Canon.Other.Proofs.Manifold.Rokhlin.SpinExtension
import Canon.Other.Proofs.Manifold.Surgery.Gluing
import Canon.Other.Proofs.Manifold.Surgery.KirbyMove
import Canon.Other.Proofs.Manifold.Morse

/-!
# The Rokhlin residue of a framed link and the levels of a bordism

A framed link with a characteristic sublink is completed by further components to one of odd
determinant, which is Kirby equivalent to an even one; the signatures give a residue modulo
sixteen. A presentation carries the spin structure of a characteristic sublink when a framed knot
off the link has the parity of its framing number and of its linking with the sublink. The regular
levels of a function on a filling are oriented as boundaries of the sublevels.

## Main definitions

* `Canon.SpatialFramedLink.IsExtension`, `Canon.SpatialFramedLink.HasRokhlinResidue`;
* `Canon.SpatialFramedLink.HasSublinkParity`, `Canon.SpatialFramedLink.PresentsSpin`;
* `Canon.Bordism.IsRegularLevel`, `Canon.Bordism.IsOrderedMorse`, `Canon.Bordism.RestrictsTo`.
-/

noncomputable section

open Module Set
open scoped Manifold ContDiff

namespace Canon

namespace SpatialFramedLink

/-- The link `G` consists of the components of `F`, numbered by `e`, and further ones. -/
def IsExtension (F G : SpatialFramedLink) (e : Fin F.numComponents ↪ Fin G.numComponents) : Prop :=
  ∀ i, G.curve (e i) = F.curve i ∧ G.framing (e i) = F.framing i

/-- The residue `m` belongs to the characteristic sublink `C` of `F`: some extension `G` of `F` by
components outside `C` has `C` as a characteristic set, odd determinant, and a Kirby equivalent
link `E` with even framings, and `m = σ(E) - σ(G) + σ(F)`. -/
def HasRokhlinResidue (F : SpatialFramedLink) (C : Finset (Fin F.numComponents)) (m : ZMod 16) :
    Prop :=
  ∃ (G E : SpatialFramedLink) (e : Fin F.numComponents ↪ Fin G.numComponents),
    F.IsExtension G e ∧ IsCharacteristicSet G.linkingMatrix (C.map e) ∧
      Odd G.linkingMatrix.det ∧ (∀ i, Even (E.framingNumber i)) ∧ G.IsKirbyEquivalent E ∧
      m = ((IntegralForm.signature E.linkingMatrix - IntegralForm.signature G.linkingMatrix +
        IntegralForm.signature F.linkingMatrix : ℤ) : ZMod 16)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}

/-- The closed curve of frames `γ` starts, along the map `f`, with the tangent and the framing of
component `i` of `K`. -/
def IsFrameCurve (K : SpatialFramedLink) (f : EuclideanSpace ℝ (Fin 3) → M)
    (i : Fin K.numComponents) (γ : C(Circle, PositiveFrames o 3)) : Prop :=
  ∀ t : ℝ, (γ (Circle.exp (2 * Real.pi * t))).1 0 =
      tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) f ⟨K.curve i t, deriv (K.curve i) t⟩ ∧
    (γ (Circle.exp (2 * Real.pi * t))).1 1 =
      tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) f ⟨K.curve i t, K.framing i t⟩

/-- Off `F`, carried to the manifold by `ψ`, the monodromy of `s` along the frames of a framed
knot is one more than its framing number and its linking number with the sublink `C`. -/
def HasSublinkParity (F : SpatialFramedLink) (C : Finset (Fin F.numComponents))
    (s : ManifoldSpinStructure o 3) (ψ : SphereThree → M) : Prop :=
  ∀ (K : SpatialFramedLink) (i : Fin K.numComponents),
    (∀ t, K.curve i t ∉ F.toLink.image) →
    ∀ γ : C(Circle, PositiveFrames o 3), K.IsFrameCurve (ψ ∘ toSphereThree) i γ →
    ∀ lk : Fin F.numComponents → ℤ,
      (∀ j, (lk j : ℝ) = gaussLinkingIntegral (K.curve i) (F.curve j)) →
      s.monodromy (closedCurveClass γ) =
        1 + (K.framingNumber i : ZMod 2) + ∑ j ∈ C, (lk j : ZMod 2)

/-- Surgery on `F` gives the manifold with the spin structure `s` of the sublink `C`. -/
def PresentsSpin (F : SpatialFramedLink) (C : Finset (Fin F.numComponents))
    (s : ManifoldSpinStructure o 3) : Prop :=
  ∃ τ ψ σ, F.toLink.HasTubeFramings τ F.framingNumber ∧ F.toLink.IsSurgeryGluing o τ ψ σ ∧
    F.HasSublinkParity C s ψ

end SpatialFramedLink

/-- The index of a critical point: the number of negative squares of the Hessian in the chart. -/
def hessianIndex {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace X] [ChartedSpace H X] (f : X → ℝ) (x : X) : ℕ :=
  sigNeg (LinearMap.BilinMap.toQuadraticMap (chartHessian I f x).toLinearMap₁₂)

namespace Bordism

variable {M : ClosedOrientedManifold 3} (W : Bordism M (ClosedOrientedManifold.empty 3))
  {N : ClosedOrientedManifold 3}

/-- The embedding `ι` identifies `N` with the regular interior level `c` of `f`, oriented as
boundary of the sublevel: a positive frame followed by a vector down which `f` decreases is
positive in `W`. -/
structure IsRegularLevel (f : W.carrier → ℝ) (c : ℝ) (ι : N.carrier → W.carrier) : Prop where
  /-- The level is in the interior. -/
  isInteriorPoint : ∀ x, f x = c → (collarModel 3).IsInteriorPoint x
  /-- No point of the level is critical. -/
  regular : ∀ x, f x = c → ¬ IsCriticalPoint (collarModel 3) f x
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡 3) (collarModel 3) ∞ ι
  /-- The map is a topological embedding. -/
  isEmbedding : Topology.IsEmbedding ι
  /-- The image is the level. -/
  range_eq : range ι = f ⁻¹' {c}
  /-- The differential is injective. -/
  differential_injective : ∀ x, Function.Injective (differential (𝓡 3) (collarModel 3) ι x)
  /-- Positive frames are completed by descending vectors. -/
  oriented : ∀ (x : N.carrier) (e : Fin 3 → TangentBundle (𝓡 3) N.carrier)
    (w : TangentBundle (collarModel 3) W.carrier), (∀ i, (e i).proj = x) →
      IsPositiveTangentFrame N.orientation e → w.proj = ι x →
      differential (collarModel 3) 𝓘(ℝ, ℝ) f w.proj w.2 < 0 →
      IsPositiveTangentFrame W.orientation
        (Fin.snoc (fun i => tangentMap (𝓡 3) (collarModel 3) ι (e i)) w)

/-- An adapted Morse function on a filling whose critical points below `a` have index at most one,
those between `a` and `b` index two and those above `b` index at least three. -/
structure IsOrderedMorse (f : W.carrier → ℝ) (a b : ℝ) : Prop where
  /-- The function is Morse, zero nowhere and one exactly on the boundary. -/
  isAdapted : IsAdaptedMorseFunction (collarModel 3) f ∅ W.inBoundary
  /-- The first dividing value is positive. -/
  zero_lt : 0 < a
  /-- The dividing values are ordered. -/
  lt : a < b
  /-- The second dividing value is below the boundary. -/
  lt_one : b < 1
  /-- No critical value divides. -/
  ne_value : ∀ x, IsCriticalPoint (collarModel 3) f x → f x ≠ a ∧ f x ≠ b
  /-- Index at most one below `a`. -/
  index_low : ∀ x, IsCriticalPoint (collarModel 3) f x → f x < a →
    hessianIndex (collarModel 3) f x ≤ 1
  /-- Index two in between. -/
  index_middle : ∀ x, IsCriticalPoint (collarModel 3) f x → f x ∈ Ioo a b →
    hessianIndex (collarModel 3) f x = 2
  /-- Index at least three above `b`. -/
  index_high : ∀ x, IsCriticalPoint (collarModel 3) f x → b < f x →
    3 ≤ hessianIndex (collarModel 3) f x

/-- The spin structure `τ` restricts to `s` along the level `ι` of `f`, frames of the level being
completed by a descending vector. -/
def RestrictsTo (τ : ManifoldSpinStructure W.orientation 4) (f : W.carrier → ℝ)
    (ι : N.carrier → W.carrier) (s : ManifoldSpinStructure N.orientation 3) : Prop :=
  ∀ (γ : C(Circle, PositiveFrames N.orientation 3)) (δ : C(Circle, PositiveFrames W.orientation 4)),
    (∀ z i, (δ z).1 (Fin.castSucc i) = tangentMap (𝓡 3) (collarModel 3) ι ((γ z).1 i)) →
    (∀ z, differential (collarModel 3) 𝓘(ℝ, ℝ) f ((δ z).1 (Fin.last 3)).proj
      ((δ z).1 (Fin.last 3)).2 < 0) →
    τ.monodromy (closedCurveClass δ) = s.monodromy (closedCurveClass γ)

end Bordism

end Canon

end
