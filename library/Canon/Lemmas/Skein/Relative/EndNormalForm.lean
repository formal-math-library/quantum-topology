/-
Collared relative framed links and the normal form of a relative framed link near a piece of a
framed point, as an interface.
-/
import Canon.Lemmas.Skein.Relative.EndCollar

/-!
# End normal form

A relative framed link is *collared* at a piece of a framed point when the rectangle which ends
on the framed point is, near that piece, a given collar of the piece.  This file states what the
operations on collared links (cutting a shoulder off the end of a band, adding a wing) need of
collared links, as one structure.

## Main definitions

* `Skein.IsCollaredAt ξ i κ c ε a j e`: the end `e` of the rectangle `a j` is the framed point
  `ξ i`, and the rectangle is the collar `κ` to the depth `ε` over the piece `[c, 1]`.
* `Skein.IsCollaredLink I ξ i κ c ε L`: the set `L` is swept out by a parametrised relative
  framed link which is collared in this sense.
* `Skein.HasEndNormalForm o ξ i κ c R A M`: every parametrised relative framed link is joined by
  a family to a collared one, and the functions of collared links with values in `M` which respect
  families of collared links and the skein relations of collared links come from linear maps on the
  relative skein module.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {k n m : ℕ}

/-- The parametrised rectangles `a` are *collared at the end* `(j, e)`: the end `e` of the
rectangle `a j` is the framed point `ξ i`, and the rectangle, read from that end, is the collar
`κ` to the depth `ε` over the piece `[c, 1]` of the framed point. -/
def IsCollaredAt (ξ : Fin k → ℝ → W) (i : Fin k) (κ : ℝ × ℝ → W) (c ε : ℝ)
    (a : Fin m → ℝ × ℝ → W) (j : Fin m) (e : Bool) : Prop :=
  (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t) ∧ IsCollarEnd κ c 1 ε (a j) e

variable (I) in
/-- The set `L` is a relative framed link with a parametrisation which is collared, at the end
on the framed point `ξ i`, to the depth `ε` over the piece `[c, 1]`. -/
def IsCollaredLink (ξ : Fin k → ℝ → W) (i : Fin k)
    (κ : ℝ × ℝ → W) (c ε : ℝ) (L : Set W) : Prop :=
  ∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (j : Fin m) (e : Bool),
    IsRelLinkParam I univ ξ b a ∧ L = bandSet b ∪ arcSet a ∧ IsCollaredAt ξ i κ c ε a j e

omit [TopologicalSpace W] [T2Space W] in
/-- Rectangles which are collared to some depth are collared to every smaller depth. -/
theorem IsCollaredAt.mono {ξ : Fin k → ℝ → W} {i : Fin k} {κ : ℝ × ℝ → W} {c ε ε' : ℝ}
    {a : Fin m → ℝ × ℝ → W} {j : Fin m} {e : Bool} (h : IsCollaredAt ξ i κ c ε a j e)
    (hε : ε' ≤ ε) : IsCollaredAt ξ i κ c ε' a j e :=
  ⟨h.1, h.2.mono le_rfl le_rfl hε⟩

/-- A link which is collared to some depth is collared to every smaller depth. -/
theorem IsCollaredLink.mono {ξ : Fin k → ℝ → W} {i : Fin k} {κ : ℝ × ℝ → W} {c ε ε' : ℝ}
    {L : Set W} (h : IsCollaredLink I ξ i κ c ε L) (hε : ε' ≤ ε) :
    IsCollaredLink I ξ i κ c ε' L := by
  obtain ⟨n, m, b, a, j, e, hp, hL, hc⟩ := h
  exact ⟨n, m, b, a, j, e, hp, hL, hc.mono hε⟩

/-- **End normal form** at the piece `[c, 1]` of the framed point `ξ i`, for the collar `κ` and
values in the module `M`: every parametrised relative framed link is joined, by a family which
keeps the closed bands and the ends of the rectangles, to one which is collared at its end on
`ξ i`; and a function of subsets with values in `M` which is constant along the families of
collared links and satisfies the two skein relations for collared links induces a linear map on
the relative skein module. -/
structure HasEndNormalForm (o : Manifold.Orientation I W) (ξ : Fin k → ℝ → W) (i : Fin k)
    (κ : ℝ × ℝ → W) (c : ℝ) (R : Type*) [CommRing R] (A : Rˣ) (M : Type*) [AddCommGroup M]
    [Module R M] : Prop where
  /-- Every parametrised relative framed link is joined to a collared one. -/
  exists_family : ∀ {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {j : Fin m}
    {e : Bool}, IsRelLinkParam I univ ξ b a →
    (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t) →
    ∃ (ε : ℝ) (a' : ℝ → Fin m → ℝ × ℝ → W), 0 < ε ∧ IsRelFamily I univ ξ (fun _ => b) a' ∧
      (∀ j', ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a' 0 j' q = a j' q) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ j', ∀ t ∈ Icc (-1 : ℝ) 1,
        a' u j' (0, t) = a j' (0, t) ∧ a' u j' (1, t) = a j' (1, t)) ∧
      IsCollarEnd κ c 1 ε (a' 1 j) e
  /-- A function of collared links which respects their families and the skein relations
  induces a linear map. -/
  exists_lift : ∀ Φ : Set W → M,
    (∀ ε : ℝ, 0 < ε → ∀ (n m : ℕ) (b : ℝ → Fin n → ℝ × ℝ → W) (a : ℝ → Fin m → ℝ × ℝ → W)
      (j : Fin m) (e : Bool), IsRelFamily I univ ξ b a →
      (∀ u ∈ Icc (0 : ℝ) 1, IsCollaredAt ξ i κ c ε (a u) j e) →
      Φ (bandSet (b 0) ∪ arcSet (a 0)) = Φ (bandSet (b 1) ∪ arcSet (a 1))) →
    (∀ ε : ℝ, 0 < ε → ∀ φ : EuclideanSpace ℝ (Fin 3) → W, IsOrientedBall o φ →
      ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (j : Fin m) (e : Bool),
      IsRelLinkParam I univ ξ b a → IsCollaredAt ξ i κ c ε a j e →
      (IsCrossStrip b φ overStrip ∨ IsArcCrossStrip a φ overStrip) →
      (IsCrossStrip b φ underStrip ∨ IsArcCrossStrip a φ underStrip) →
      ∀ L0 Li : Set W, IsCollaredLink I ξ i κ c ε L0 → IsCollaredLink I ξ i κ c ε Li →
      (bandSet b ∪ arcSet a) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) →
      L0 ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall) →
      Li ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall) →
      (bandSet b ∪ arcSet a) \ φ '' standardBall = L0 \ φ '' standardBall →
      (bandSet b ∪ arcSet a) \ φ '' standardBall = Li \ φ '' standardBall →
      Φ (bandSet b ∪ arcSet a) = (A : R) • Φ L0 + ((A⁻¹ : Rˣ) : R) • Φ Li) →
    (∀ ε : ℝ, 0 < ε → ∀ L L' : Set W, Directed.IsRelTrivialUnion o univ ξ L L' →
      IsCollaredLink I ξ i κ c ε L → IsCollaredLink I ξ i κ c ε L' →
      Φ L' = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • Φ L)) →
    ∃ f : Directed.RelSkeinModule o univ ξ R A →ₗ[R] M, ∀ ε : ℝ, 0 < ε → ∀ L,
      IsCollaredLink I ξ i κ c ε L → f (Directed.RelSkeinModule.mk o univ ξ R A L) = Φ L

end Skein
