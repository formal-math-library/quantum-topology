import Canon.Other.Proofs.Knot.Manifold.ProperLink
import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.Data.Int.Order.Units

/-!
# The Vassiliev–Goussarov filtration of links in a three-manifold

Singular links with arcs in an oriented three-manifold with boundary, the resolution of their
double points, the filtration of the free abelian group on isotopy classes of links that they
define, invariants of type `k` and `Vₖ`-equivalence.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type v} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
  {c a : ℕ}

/-- The parameters of the components: a component, circle or arc, and a real number. -/
abbrev ComponentParam (c a : ℕ) := (Fin c ⊕ Fin a) × ℝ

namespace ComponentParam

/-- A parameter belongs to its component: any number for a circle, one in `[0, 1]` for an arc. -/
def IsValid (p : ComponentParam c a) : Prop :=
  Sum.elim (fun _ => True) (fun _ => p.2 ∈ Set.Icc (0 : ℝ) 1) p.1

/-- Two parameters name the same point of the source: the same component, and numbers that are
equal, or differ by an integer on a circle. -/
def IsSame (p q : ComponentParam c a) : Prop :=
  p.1 = q.1 ∧ Sum.elim (fun _ => ∃ k : ℤ, q.2 = p.2 + k) (fun _ => q.2 = p.2) p.1

/-- The curve that carries a parameter. -/
def curve (circle : Fin c → ℝ → M) (arc : Fin a → ℝ → M) (p : ComponentParam c a) : ℝ → M :=
  Sum.elim circle arc p.1

/-- The point with a parameter. -/
def point (circle : Fin c → ℝ → M) (arc : Fin a → ℝ → M) (p : ComponentParam c a) : M :=
  p.curve circle arc p.2

variable (J) in
/-- The velocity at a parameter, as a vector of the model space read in the chart at the point; on
an arc it is taken within `[0, 1]`. -/
def velocity (circle : Fin c → ℝ → M) (arc : Fin a → ℝ → M) : ComponentParam c a → E
  | (Sum.inl i, t) => curveVelocity J (circle i) t
  | (Sum.inr i, t) => mfderivWithin 𝓘(ℝ) J (arc i) (Set.Icc 0 1) t (1 : ℝ)

variable (J) in
/-- The velocity at time `0` with which a family of components moves the point of a parameter. -/
def shift (Φ : Fin c → ℝ × ℝ → M) (Ψ : Fin a → ℝ × ℝ → M) (p : ComponentParam c a) : E :=
  curveVelocity J (fun u => Sum.elim Φ Ψ p.1 (u, p.2)) 0

end ComponentParam

open ComponentParam

variable (J M c a) in
/-- A singular link with `c` circles and `a` arcs: a proper immersion whose singularities are
finitely many transverse double points, all in the interior.

-/
structure SingularProperLink where
  /-- The circle components. -/
  circle : Fin c → ℝ → M
  /-- The arc components, on `[0, 1]`. -/
  arc : Fin a → ℝ → M
  isProperImmersionFamily : IsProperImmersionFamily J circle arc
  eq_or_eq : ∀ p q r : ComponentParam c a, p.IsValid → q.IsValid → r.IsValid →
    p.point circle arc = q.point circle arc → p.point circle arc = r.point circle arc →
    p.IsSame q ∨ p.IsSame r ∨ q.IsSame r
  interior_of_double : ∀ p q : ComponentParam c a, p.IsValid → q.IsValid →
    p.point circle arc = q.point circle arc → ¬p.IsSame q →
    J.IsInteriorPoint (p.point circle arc)
  transverse : ∀ p q : ComponentParam c a, p.IsValid → q.IsValid →
    p.point circle arc = q.point circle arc → ¬p.IsSame q →
    LinearIndependent ℝ ![p.velocity J circle arc, q.velocity J circle arc]
  finite_doublePoints : {x | ∃ p q : ComponentParam c a, p.IsValid ∧ q.IsValid ∧ ¬p.IsSame q ∧
    p.point circle arc = x ∧ q.point circle arc = x}.Finite

variable [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M]

variable (J M c a) in
/-- Isotopy classes of links, relative to the ends of the arcs.
-/
def ProperLinkType : Type w := Quot (ProperLink.IsIsotopic (J := J) (M := M) (c := c) (a := a))

/-- The isotopy class of a link. -/
def ProperLink.type (L : ProperLink J M c a) : ProperLinkType J M c a :=
  Quot.mk ProperLink.IsIsotopic L

namespace SingularProperLink

/-- The double points of a singular link. -/
def doublePoints (S : SingularProperLink J M c a) : Finset M :=
  S.finite_doublePoints.toFinset

/-- `(Φ, Ψ)` is a resolving family of `S` for the signs `ε`: a smooth family that starts at `S`,
keeps the ends of the arcs, consists of links at the times in `(0, 1]`, and moves the two branches
through each double point `x` apart, at first order, so that they form a crossing of sign `ε x`:
the velocity of the over-branch, that of the under-branch and the vector from the under- to the
over-branch form a positive frame for the sign `+1`. -/
def IsResolvingFamily (S : SingularProperLink J M c a) (o : ManifoldOrientation J M)
    (ε : S.doublePoints → ℤˣ) (Φ : Fin c → ℝ × ℝ → M) (Ψ : Fin a → ℝ × ℝ → M) : Prop :=
  (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ (Φ i)) ∧
    (∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (Ψ i) (Set.univ ×ˢ Set.Icc 0 1)) ∧
    (∀ i t, Φ i (0, t) = S.circle i t) ∧
    (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, Ψ i (0, t) = S.arc i t) ∧
    (∀ i, ∀ u ∈ Set.Icc (0 : ℝ) 1, Ψ i (u, 0) = S.arc i 0 ∧ Ψ i (u, 1) = S.arc i 1) ∧
    (∀ u ∈ Set.Ioc (0 : ℝ) 1,
      IsProperLinkFamily J (fun i t => Φ i (u, t)) fun i t => Ψ i (u, t)) ∧
    ∀ (x : S.doublePoints) (p q : ComponentParam c a), p.IsValid → q.IsValid →
      p.point S.circle S.arc = x → q.point S.circle S.arc = x → ¬p.IsSame q →
        ∃ h : Module.finrank ℝ E = 3,
          IsPositiveFrame (if ε x = 1 then o.orient x else -o.orient x)
            (![p.velocity J S.circle S.arc, q.velocity J S.circle S.arc,
              p.shift J Φ Ψ - q.shift J Φ Ψ] ∘ Fin.cast h)

/-- `S.IsResolution o ε k` says that `k` is the class of the link obtained from `S` by replacing
every double point `x` with a crossing of sign `ε x`.

-/
def IsResolution (S : SingularProperLink J M c a) (o : ManifoldOrientation J M)
    (ε : S.doublePoints → ℤˣ) (k : ProperLinkType J M c a) : Prop :=
  ∃ Φ Ψ, S.IsResolvingFamily o ε Φ Ψ ∧ ∃ L : ProperLink J M c a,
    (∀ i t, L.circle i t = Φ i (1, t)) ∧
    (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, L.arc i t = Ψ i (1, t)) ∧ L.type = k

end SingularProperLink

variable (c a) in
open scoped Classical in
/-- The `k`-th step of the Vassiliev–Goussarov filtration: the subgroup of the free abelian group
on link classes generated by the alternating sums over all resolutions of the singular links with
`k` double points.

-/
def vassilievFiltration (o : ManifoldOrientation J M) (k : ℕ) :
    AddSubgroup (ProperLinkType J M c a →₀ ℤ) :=
  AddSubgroup.closure {x | ∃ S : SingularProperLink J M c a, S.doublePoints.card = k ∧
    ∃ K : (S.doublePoints → ℤˣ) → ProperLinkType J M c a, (∀ ε, S.IsResolution o ε (K ε)) ∧
      x = ∑ ε : S.doublePoints → ℤˣ, Finsupp.single (K ε) ((∏ y, ε y : ℤˣ) : ℤ)}

/-- An invariant of type `k`: a homomorphism on the free abelian group on link classes that
vanishes on the `(k + 1)`-st step of the Vassiliev–Goussarov filtration.
-/
def IsProperLinkTypeInvariant {A : Type*} [AddCommGroup A] (o : ManifoldOrientation J M) (k : ℕ)
    (v : (ProperLinkType J M c a →₀ ℤ) →+ A) : Prop :=
  vassilievFiltration c a o (k + 1) ≤ v.ker

/-- `Vₖ`-equivalence of links: the difference of their classes lies in the `(k + 1)`-st step of
the Vassiliev–Goussarov filtration.
-/
def IsVkEquivalent (o : ManifoldOrientation J M) (k : ℕ) (L L' : ProperLink J M c a) : Prop :=
  Finsupp.single L.type 1 - Finsupp.single L'.type 1 ∈ vassilievFiltration c a o (k + 1)

end Canon
