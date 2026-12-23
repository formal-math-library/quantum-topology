import Canon.Other.Proofs.Knot.LinkingNumber
import Canon.Other.Proofs.Knot.SeifertSurface
import Canon.Other.Proofs.KnotPolynomial.SeifertForm
import Canon.Other.Proofs.Manifold.FirstHomology

/-!
# Seifert matrices of links and the invariants read from them

A Seifert surface and a basis of its first homology give an integer matrix of linking numbers of
basis loops with their positive push-offs. The determinant and the Arf invariant
of a link are those of any such matrix; each is a relation between a link and a value, its
independence of the surface and of the basis being a theorem.
-/

noncomputable section

namespace Canon

open Topology Filter

namespace SeifertSurface

variable {L : Link} (F : SeifertSurface L)

/-- The homology class of a closed curve on a Seifert surface that starts at `x`. -/
def loopClass {x : F.carrier} (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (hc : Continuous γ)
    (hp : Function.Periodic γ 1) (hm : ∀ t, γ t ∈ F.carrier) (h0 : γ 0 = x) :
    AbelianizedFundamentalGroup F.carrier x :=
  abelianizedClass <| FundamentalGroup.fromPath ⟦{
    toFun := fun t => ⟨γ t, hm t⟩
    continuous_toFun := (hc.comp continuous_subtype_val).subtype_mk _
    source' := Subtype.ext (by simpa using h0)
    target' := Subtype.ext (by simpa [show γ 1 = γ 0 by simpa using hp 0] using h0) }⟧

/-- The linking numbers of curves on the surface with their push-offs along the positive normal:
for every small positive amount `lk(γ i, γ j⁺) = S i j`. -/
def HasLinkingMatrix {n : ℕ} (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
    (S : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∃ h : AreDisjointLoops (γ i) (fun t => F.pushOff ε (γ j t)), linkingNumber h = S i j

/-- `S` is a Seifert matrix of the surface `F`: loops `γ i` on `F` from a common point give a
basis of the first homology of the surface, and each entry `S i j` is the linking number of `γ i`
with the push-off of `γ j` by any small positive amount along the normal.

-/
def IsSeifertMatrix {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ (x : F.carrier) (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
    (hc : ∀ i, ContDiff ℝ 1 (γ i)) (hp : ∀ i, Function.Periodic (γ i) 1)
    (hm : ∀ i t, γ i t ∈ F.carrier) (h0 : ∀ i, γ i 0 = x),
    Function.Bijective (fun c : Fin n → ℤ =>
      ∑ i, c i • F.loopClass (γ i) (hc i).continuous (hp i) (hm i) (h0 i)) ∧
    F.HasLinkingMatrix γ S

end SeifertSurface

/-- The number that a Seifert matrix `S` contributes to the determinant of its link: the absolute
value of `det (S + Sᵀ)`, which is `1` for the empty matrix. The determinant of a link is
`Link.IsDeterminant`. -/
def SeifertForm.determinant {n : Type*} [Fintype n] [DecidableEq n] (S : Matrix n n ℤ) : ℕ :=
  (S + S.transpose).det.natAbs

namespace Link

variable (L : Link)

/-- A Seifert matrix of an oriented link: a Seifert matrix of some connected Seifert surface of
the link.
-/
def IsSeifertMatrix {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ F : SeifertSurface L, F.IsSeifertMatrix S

/-- `d` is the determinant of an oriented link: the absolute value of `det (S + Sᵀ)` for a Seifert
matrix `S`.

-/
def IsDeterminant (d : ℕ) : Prop :=
  ∃ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℤ), L.IsSeifertMatrix S ∧ SeifertForm.determinant S = d

/-- `a` is the Arf invariant of an oriented link: the Arf invariant of the quadratic form modulo
two of a Seifert matrix. A link has one exactly when it is non-empty and proper, that is, when
each component has even linking number with all the others together.

-/
def IsArfInvariant (a : ZMod 2) : Prop :=
  ∃ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℤ),
    L.IsSeifertMatrix S ∧ IsArfOfForm (SeifertForm.mod2Form S) a

end Link

end Canon
