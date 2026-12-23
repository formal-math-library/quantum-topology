/-
The laws of the signed numbers of discs and triangles that avoid the basepoint.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.SignRule
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.RestrictedCounts

/-!
# Laws of signed counts

For regular paths and families the matrices of the discs of two families of circles square to zero,
those of the triangles of three families obey the Leibniz rule, and for four families the two ways
of composing triangles agree up to a null homotopy.  The signs in these equations depend on the
parities of the corners alone (Ozsváth and Szabó, *Holomorphic disks and topological invariants for
closed three-manifolds*, Theorems 8.12 and 8.16, with signs).

## Main definitions

* `RefinedNotions.SignedNaturality.SignRule.IsLawful`: the laws on a multi-diagram.
-/

open Set HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality.Associativity (HasRectangleAntichain)
open FurtherProofs.FloerNaturality (IsDiscSetting IsProductSetting)
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality.SignRule

variable {N : ℕ} {D : MultiDiagram N} [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- The laws of the signed numbers of discs and triangles on the multi-diagram `D` that avoid the
basepoint. -/
structure IsLawful (σ : SignRule D.Surface D.d) (m : Fin D.k) : Prop where
  /-- Discs change the parity. -/
  parity_disc {Δ : MultiAnalyticData D} {i j : Fin N} {hij : i ≠ j} {P : D.PathOn}
    (hP : Δ.IsRegularPath 3 i j hij P) {x y : D.Generator i j} (h : σ.discs m P x y ≠ 0) :
    σ.parity _ _ y = σ.parity _ _ x + 1
  /-- The parity of a product. -/
  parity_triangle {Δ : MultiAnalyticData D} {i j l : Fin N} {J : Fin N → Fin N → D.PathOn}
    {K : D.FamilyOn} (hK : Δ.IsRegularFamily 3 J i j l K) {x : D.Generator i j}
    {y : D.Generator j l} {v : D.Generator i l} (h : σ.triangles m K x y v ≠ 0) :
    σ.parity _ _ v = σ.parity _ _ x + σ.parity _ _ y + D.d
  /-- The matrix of the discs squares to zero. -/
  square (hk : D.k = 1) {Δ : MultiAnalyticData D} {i j : Fin N} {hij : i ≠ j} {P : D.PathOn}
    (hP : Δ.IsRegularPath 3 i j hij P) {f : Flavour} {S : Set (D.Generator i j)}
    (hS : IsDiscSetting (D.pair i j hij) f S) {x z : D.Generator i j} (hx : x ∈ S) (hz : z ∈ S) :
    ∑ᶠ y, σ.discs m P x y * σ.discs m P y z = 0
  /-- The Leibniz rule. -/
  leibniz {Δ : MultiAnalyticData D} {i j l : Fin N} {J : Fin N → Fin N → D.PathOn}
    {f₁ f₂ f₃ : Flavour} {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator j l)}
    {S₃ : Set (D.Generator i l)} (H : IsProductSetting D m f₁ f₂ f₃ S₁ S₂ S₃)
    (h₁ : Δ.IsRegularPath 3 i j H.ne.1 (J i j)) (h₂ : Δ.IsRegularPath 3 j l H.ne.2.1 (J j l))
    (h₃ : Δ.IsRegularPath 3 i l H.ne.2.2 (J i l)) {K : D.FamilyOn}
    (hK : Δ.IsRegularFamily 3 J i j l K) {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} (hx : x ∈ S₁) (hy : y ∈ S₂) (hv : v ∈ S₃) :
    ∑ᶠ x', σ.discs m (J i j) x x' * σ.triangles m K x' y v +
      (-1) ^ (σ.parity _ _ x).val * ∑ᶠ y', σ.discs m (J j l) y y' * σ.triangles m K x y' v =
        ∑ᶠ v', σ.triangles m K x y v' * σ.discs m (J i l) v' v
  /-- Associativity up to a null homotopy. -/
  assoc (hk : D.k = 1) {Δ : MultiAnalyticData D} {i j l o : Fin N} (hij : i ≠ j) (hjl : j ≠ l)
    (hlo : l ≠ o) (hil : i ≠ l) (hjo : j ≠ o) (hio : i ≠ o) {J : Fin N → Fin N → D.PathOn}
    (h₁ : Δ.IsRegularPath 3 i j hij (J i j)) (h₂ : Δ.IsRegularPath 3 j l hjl (J j l))
    (h₃ : Δ.IsRegularPath 3 l o hlo (J l o)) (h₄ : Δ.IsRegularPath 3 i l hil (J i l))
    (h₅ : Δ.IsRegularPath 3 j o hjo (J j o)) (h₆ : Δ.IsRegularPath 3 i o hio (J i o))
    {K₁ K₂ K₃ K₄ : D.FamilyOn} (hK₁ : Δ.IsRegularFamily 3 J i j l K₁)
    (hK₂ : Δ.IsRegularFamily 3 J i l o K₂) (hK₃ : Δ.IsRegularFamily 3 J j l o K₃)
    (hK₄ : Δ.IsRegularFamily 3 J i j o K₄) :
    ∃ (μ : ℤˣ) (r : D.Generator i j → D.Generator j l → D.Generator l o → D.Generator i o → ℤ),
      ∀ x y z v, HasRectangleAntichain x y z v →
        ∑ᶠ p, σ.triangles m K₁ x y p * σ.triangles m K₂ p z v +
          μ * (-1) ^ (D.d * σ.parity _ _ z).val *
            ∑ᶠ q, σ.triangles m K₃ y z q * σ.triangles m K₄ x q v +
          ∑ᶠ x', σ.discs m (J i j) x x' * r x' y z v +
          (-1) ^ (σ.parity _ _ x).val * ∑ᶠ y', σ.discs m (J j l) y y' * r x y' z v +
          (-1) ^ (σ.parity _ _ x + σ.parity _ _ y + D.d).val *
            ∑ᶠ z', σ.discs m (J l o) z z' * r x y z' v +
          ∑ᶠ v', r x y z v' * σ.discs m (J i o) v' v = 0

end RefinedNotions.SignedNaturality.SignRule
