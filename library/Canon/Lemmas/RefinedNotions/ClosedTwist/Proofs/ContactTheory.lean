/-
Theories of classes with contact classes and classes of fibred manifolds.
-/
import Canon.HeegaardFloer.ContactClass.Cobordism
import Canon.Lemmas.RefinedNotions.ClosedTwist.InfiniteCore
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.OneTriangle
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TubeSides
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.SquareClasses
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.TwistedBook

/-!
# Contact classes and classes of fibred manifolds

The surgery on the binding of an open book carries the fundamental class of the fibred manifold to
the class of the contact structure, if it does so for the open book with one twist more.  This is so
in any theory of classes where the laws below hold.

## Main definitions

* `RefinedNotions.CarriesContactClass`: two-handles that carry contact classes.
* `RefinedNotions.ContactClasses`: theories of classes with contact classes.
* `RefinedNotions.ContactClasses.IsCompatible`: the laws.
* `RefinedNotions.ContactClasses.HasValue`: fundamental classes go to contact classes.
-/

noncomputable section

open Set Function FloerAnalysis HeegaardFloer Manifold3 FurtherProofs.ContactClass
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality GaugeAnalysis.KnotExterior
open FloerAnalysis.AnalyticBridge (IsRegular)
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff Real Topology

namespace RefinedNotions

open OpenBookClass

/-- The tube `T` of a knot in `X'` and the identification of `X` with the manifold surgered along it
*carry the contact class* of `α` to that of `α'`: there are contact diagrams such that with regular
paths near the complex structure some triple of each two-handle along `T` carries the class of the
first to that of the second. -/
def CarriesContactClass {X X' : BasedThreeManifold} {C : Knot.Link (𝓡 3) X'.carrier 1}
    {T : Knot.Tube C} (E : DualTube X' X T)
    (α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (α' : (x : X'.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) : Prop :=
  ∃ (D₀ : AnalyticDiagram (-X.orientation)) (x : D₀.Generator)
    (D : AnalyticDiagram (-X'.orientation)) (y : D.Generator) (hd : 0 < D₀.genus + 1 - 1)
    (hd' : 0 < D.genus + 1 - 1),
    IsContactDiagram X.orientation α D₀ x ∧ IsContactDiagram X'.orientation α' D y ∧
    D₀.inclusion D₀.basepoint = X.basepoint ∧ D.inclusion D.basepoint = X'.basepoint ∧
    ∃ O₀ ∈ 𝓝 (complexStructurePath D₀.SymProduct), ∃ O ∈ 𝓝 (complexStructurePath D.SymProduct),
      ∀ J₀ ∈ O₀, ∀ J ∈ O, IsRegular D₀ hd J₀ → IsRegular D hd' J →
      ∀ {W : BasedCobordism X' X} {c : X'.carrier × unitInterval → W.bordism.carrier}
        (hW : W.IsTwoHandle T c),
        (∀ q, E.toBase q ∉ T.closedTube → W.bordism.outEnd q = c (E.toBase q, 1)) →
        ∃ σ : TurnedTwoHandleTriple hW D₀ J₀ D J, CarriesClass σ x y

/-- A theory of classes *with contact classes*: contact structures have classes, and the manifolds
fibred by capped pages have fundamental classes. -/
structure ContactClasses extends ClassTheory where
  /-- The class is a fundamental class of its structure. -/
  IsFundamental {Y : BasedThreeManifold} {s : Y.SpinClass} (a : Class s) : Prop
  /-- The class is that of the contact structure of the form, in the manifold turned around. -/
  IsContact {X : BasedThreeManifold}
    (α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) {s : (reversed X).SpinClass}
    (c : Class s) : Prop

/-- The surgeries that take away a twist of the monodromy are *compatible* with contact classes and
fundamental classes. -/
structure ContactClasses.IsCompatible (H : ContactClasses) : Prop where
  exists_isFundamental {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}
    {ρ : X.carrier → ℂ} (hB : IsSupportingOpenBook.IsOpenBook X.orientation K ρ)
    (S : BindingSurgery X K ρ) (hS : IsCobordismClass.HasHighGenus ↥{q | S.fibration q = 1}) :
    ∃ a : H.Class (Y := reversed S.result) S.canonicalClass, H.IsFundamental a
  exists_isContact {X : BasedThreeManifold}
    {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsContactForm X.orientation α) :
    ∃ (s : (reversed X).SpinClass) (c : H.Class s), H.IsContact α c
  /-- The surgery on a binding is the same at all sides below the tube. -/
  goesTo_binding {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
    (hB : IsSupportingOpenBook.IsOpenBook X.orientation K ρ) (S : BindingSurgery X K ρ)
    (E : DualTube X S.result S.tube.1) (hE : ∀ y, E.toBase y ∉ S.tube.1.closedTube →
      S.cobordism.bordism.outEnd y = S.cylinder (E.toBase y, 1)) {k : (reversed S.result).SpinClass}
    {s : (reversed X).SpinClass} {a : H.Class k} {c : H.Class s} {W W' : BasedSide X}
    (hW : IsTubeSide S.tube.1 W) (hW' : IsTubeSide S.tube.1 W') (h : H.GoesTo E W a c) :
    H.GoesTo E W' a c
  /-- The surgery on a knot of infinite order is the same at all sides below the tube. -/
  goesTo_core {X X₀ : BasedThreeManifold} {C : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube C}
    (E : DualTube X X₀ T) (hC : HasInfiniteCore C) (hw : X.basepoint ∉ T.closedTube)
    {k : (reversed X₀).SpinClass} {s : (reversed X).SpinClass} {a : H.Class k} {c : H.Class s}
    {W W' : BasedSide X} (hW : IsTubeSide T W) (hW' : IsTubeSide T W') (h : H.GoesTo E W a c) :
    H.GoesTo E W' a c
  /-- Contact classes that triples of the two-handle carry to each other. -/
  goesTo_contact {X X' : BasedThreeManifold} {C : Knot.Link (𝓡 3) X'.carrier 1} {T : Knot.Tube C}
    {E : DualTube X' X T} {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {α' : (x : X'.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (h : CarriesContactClass E α α') (hC : HasInfiniteCore C) (hw : X'.basepoint ∉ T.closedTube)
    {s : (reversed X).SpinClass} {s' : (reversed X').SpinClass} {c : H.Class s} {c' : H.Class s'}
    (hc : H.IsContact α c) (hc' : H.IsContact α' c') : ∃ W, IsTubeSide T W ∧ H.GoesTo E W c c'
  /-- The surgery that takes away a twist of a fibred manifold. -/
  goesTo_fibred {X X' : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}
    {K' : Knot.Link (𝓡 3) X'.carrier 1} {ρ : X.carrier → ℂ} {ρ' : X'.carrier → ℂ}
    (hB : IsSupportingOpenBook.IsOpenBook X.orientation K ρ)
    (hB' : IsSupportingOpenBook.IsOpenBook X'.orientation K' ρ') (S : BindingSurgery X K ρ)
    (S' : BindingSurgery X' K' ρ') {C : Knot.Link (𝓡 3) S'.result.carrier 1} {P : Knot.Tube C}
    (E : DualTube S'.result S.result (backTurn P))
    (hP : ∀ t w, S'.fibration (P 0 (t, w)) = Complex.I *
      Complex.exp (Complex.I * (Knot.radialShrink 1 (2 * Knot.radialShrink 1 w)).re))
    (hC : IsConnected ({y | S'.fibration y = Complex.I} \ range (C 0))) (hi : HasInfiniteCore C)
    (hw : S'.result.basepoint ∉ (backTurn P).closedTube) {v : S.result.carrier → ℝ}
    (hv : ContinuousOn v (range (E.knot 0))ᶜ) (hSv : ∀ z ∉ range (E.knot 0),
      S.fibration z = S'.fibration (E.toBase z) * Complex.exp (v z * Complex.I)) {g : ℕ}
    (hg : 3 ≤ g) (hS : Surface.IsOfType ↥{q | S.fibration q = 1} g 0 0)
    (hS' : Surface.IsOfType ↥{q | S'.fibration q = 1} g 0 0)
    {a : H.Class (Y := reversed S.result) S.canonicalClass}
    {b : H.Class (Y := reversed S'.result) S'.canonicalClass} (ha : H.IsFundamental a)
    (hb : H.IsFundamental b) {W : BasedSide S'.result} (hW : IsTubeSide (backTurn P) W) :
    H.GoesTo E W a b
  /-- The surgery on a binding and that on a knot of infinite order commute. -/
  hasTotals {X X₁ X₂ Z : BasedThreeManifold} {K C : Knot.Link (𝓡 3) X.carrier 1}
    {T : Knot.Tube K} {S : Knot.Tube C} {C₁ : Knot.Link (𝓡 3) X₁.carrier 1} {S₁ : Knot.Tube C₁}
    {K₂ : Knot.Link (𝓡 3) X₂.carrier 1} {T₂ : Knot.Tube K₂} {E₁ : DualTube X X₁ T}
    {E₂ : DualTube X X₂ S} {E₃ : DualTube X₁ Z S₁} {E₄ : DualTube X₂ Z T₂}
    (Q : IsSurgerySquare E₁ E₂ E₃ E₄) {ρ : X.carrier → ℂ}
    (hB : IsSupportingOpenBook.IsOpenBook X.orientation K ρ) (hT : IsPageFramed K ρ T)
    {ρ₂ : X₂.carrier → ℂ} (hB₂ : IsSupportingOpenBook.IsOpenBook X₂.orientation K₂ ρ₂)
    (hT₂ : IsPageFramed K₂ ρ₂ T₂) (hC : HasInfiniteCore C) (D : LinkSide T S) {f : X.carrier → ℝ}
    (hD : D.side.IsBelow f (T.closedTube ∪ S.closedTube))
    (hfT : ∀ x, levelFn T x = 0 → f =ᶠ[𝓝 x] fun y => 1 - levelFn T y)
    (hfS : ∀ x, levelFn S x = 0 → f =ᶠ[𝓝 x] fun y => 1 - levelFn S y)
    (hwT : X.basepoint ∉ T.closedTube) (hwS : X.basepoint ∉ S.closedTube) :
    H.HasTotals E₁ E₂ E₃ D.side

/-- The surgery on the binding carries the fundamental class of the fibred manifold to the class of
the contact structure, at all sides below the tube. -/
def ContactClasses.HasValue (H : ContactClasses) {X : BasedThreeManifold}
    {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ} (S : BindingSurgery X K ρ)
    (α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) : Prop :=
  ∀ E : DualTube X S.result S.tube.1, (∀ y, E.toBase y ∉ S.tube.1.closedTube →
      S.cobordism.bordism.outEnd y = S.cylinder (E.toBase y, 1)) →
    ∀ {k : (reversed S.result).SpinClass}, k = S.canonicalClass →
      ∀ {s : (reversed X).SpinClass} {a : H.Class k} {c : H.Class s}, H.IsFundamental a →
        H.IsContact α c → ∀ W, IsTubeSide S.tube.1 W → H.GoesTo E W a c

end RefinedNotions

end
