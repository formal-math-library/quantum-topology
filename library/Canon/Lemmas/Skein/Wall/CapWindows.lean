/-
The surgery at the cap, with the pieces as windows of the new parametrisation.
-/
import Canon.Lemmas.Skein.RibbonSurgery.PieceSystem
import Canon.Lemmas.Skein.Wall.CapSurgery

/-!
# The surgery at the cap: the pieces are windows of the new parametrisation

In the picture `(ψ, f)` of an exchange of states let `(c, a)` be a parametrisation with standard
strands of the first tangle (`Skein.KRel.IsStrandParam`).  The surgery at the cap
(`Skein.KRel.IsStrandParam.hasCapParam`) gives the third tangle a parametrisation which runs
along `(c, a)` away from the half-ball.  This file keeps what the gluing of the pieces knows
about this parametrisation: every piece of the surgery (`Skein.KRel.capPieceMap`) — a closed
band of `(c, a)`, a rectangle of `(c, a)` without the parts of the two strands as far as
`x₀ = 19/8`, or the cap `Skein.KRel.capPiece` — is a *window* of one of its bands, run through
at a constant speed with the same transversals, on its length and a little beyond its mated
ends.  So the part of the third tangle in the half-ball has explicit parameters: the cap is the
map `(x, t) ↦ capPiece ψ f q ((μu + μl) * (x - 1 / (8 * μu)), t)` on an interval of the
lengthwise parameter of one band.

## Main statement

* `Skein.KRel.IsStrandParam.exists_capParam_windows`: the parametrisation of the third tangle
  with the pieces of the surgery as windows.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

open RibbonSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {ju jl : Fin m} {eu el : Bool}
  {μu μl : ℝ}

/-- **The surgery at the cap, with the pieces as windows.**  In the picture `(ψ, f)` let
`(c, a)` be a parametrisation with standard strands of a tangle, and let `T₃` be the stated
tangle which has the standard cap in the half-ball of the picture and the bands of `(c, a)`
outside it.  Then there are a lengthwise parameter `q` of the cap and a parametrisation
`(c₃, a₃)` of `T₃` such that:

* every piece of the surgery at the cap is a window of a band of `(c₃, a₃)`: the band is the
  piece, run through at a constant speed `w` with the same transversals, on the length of the
  piece and as far as `1 / (8 (μu + μl))` beyond its mated ends;
* every transversal of `(c₃, a₃)` is a transversal of a piece;
* the ends of the rectangles of `(c₃, a₃)` are the ends of the rectangles of `(c, a)` other
  than the two ends of the strands;
* the transversals through the points of the part `x₀ ≤ 5/2` of the half-ball lie in this part,
  and `(c₃, a₃)` and `(c, a)` run along each other at the parameters whose core point is not in
  this part and not over the boundary. -/
theorem IsStrandParam.exists_capParam_windows [FiniteDimensional ℝ E] [T2Space S]
    (h : IsStrandParam o ψ f c a ju jl eu el μu μl) {T₃ : StatedSurfaceTangle I S}
    (h₃ : T₃.1.1 ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (endCap ∩ standardHalfBall))
    (hout : bandSystemSet c a \ Prod.map ψ f '' standardHalfBall =
      T₃.1.1 \ Prod.map ψ f '' standardHalfBall) :
    ∃ (q : ℝ → ℝ) (n₃ m₃ : ℕ) (c₃ : Fin n₃ → ℝ × ℝ → S × ℝ) (a₃ : Fin m₃ → ℝ × ℝ → S × ℝ)
      (σ₃ : Fin m₃ → Bool → ℤˣ) (hp₃ : IsTangleParam I (I.boundary S) c₃ a₃),
      ContDiff ℝ ∞ q ∧ (∀ w, 0 < deriv q w) ∧
      (∀ w ≤ 0, q w = -√(3 / 4 - μu / (μu + μl) * w)) ∧
      (∀ w, 1 / 2 ≤ w → q w = √(3 / 4 + μl / (μu + μl) * (w - 1 / 2))) ∧
      T₃ = StatedTangle.ofParam hp₃ σ₃ ∧
      (∀ p, ∃ (k : Fin n₃ ⊕ Fin m₃) (s₀ w : ℝ), w ≠ 0 ∧
        ∀ x, (0 ≤ x ∨ (capPieceMate (n := n) ju jl eu el (p, false) ≠ none ∧
            -(1 / (8 * (μu + μl))) < x)) →
          (x ≤ capPieceLen ju jl eu el μu μl p ∨
            (capPieceMate (n := n) ju jl eu el (p, true) ≠ none ∧
              x < capPieceLen ju jl eu el μu μl p + 1 / (8 * (μu + μl)))) →
          s₀ + w * x ∈ coreDom (n := n₃) (m := m₃) k ∧
          ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim c₃ a₃ k (s₀ + w * x, t) =
            capPieceMap ju jl eu el μu μl ψ f q c a p (x, t)) ∧
      (∀ x, ∀ s ∈ coreDom (n := n₃) (m := m₃) x,
        ∃ p, ∃ y ∈ Icc 0 (capPieceLen ju jl eu el μu μl p), ∀ t ∈ Icc (-1 : ℝ) 1,
          Sum.elim c₃ a₃ x (s, t) = capPieceMap ju jl eu el μu μl ψ f q c a p (y, t)) ∧
      (∀ (j : Fin m₃) (η : Bool), ∃ (j₀ : Fin m) (η₀ : Bool), (j₀, η₀) ≠ (ju, eu) ∧
        (j₀, η₀) ≠ (jl, el) ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
          a₃ j (if η then 1 else 0, t) = a j₀ (if η₀ then 1 else 0, t)) ∧
      (∀ (j₀ : Fin m) (η₀ : Bool), (j₀, η₀) ≠ (ju, eu) → (j₀, η₀) ≠ (jl, el) →
        ∃ (j : Fin m₃) (η : Bool), ∀ t ∈ Icc (-1 : ℝ) 1,
          a₃ j (if η then 1 else 0, t) = a j₀ (if η₀ then 1 else 0, t)) ∧
      (∀ x, ∀ s ∈ coreDom (n := n₃) (m := m₃) x, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
        Sum.elim c₃ a₃ x (s, t) ∈
          Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2}) →
        Sum.elim c₃ a₃ x (s, t') ∈
          Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2})) ∧
      (∀ x, ∀ s ∈ coreDom (n := n) (m := m) x,
        core c a x s ∉ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2}) →
        (core c a x s).1 ∉ I.boundary S → RunsAlongAt c a c₃ a₃ x s) ∧
      ∀ x, ∀ s ∈ coreDom (n := n₃) (m := m₃) x,
        core c₃ a₃ x s ∉ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2}) →
        (core c₃ a₃ x s).1 ∉ I.boundary S → RunsAlongAt c₃ a₃ c a x s := by
  have hμu := h.speed_upper_pos
  have hμl := h.speed_lower_pos
  have hμ : 0 < μu + μl := add_pos hμu hμl
  obtain ⟨q, hq, hq', hq0, hq1⟩ := exists_capParam (div_pos hμu hμ)
    ((div_le_one hμ).2 (by linarith)) (div_pos hμl hμ) ((div_le_one hμ).2 (by linarith))
  have hsys := h.isPieceSystem_capPieceMap hq hq' hq0 hq1
  have hT := h.iUnion_image_capPieceMap hq hq' hq0 hq1 h₃ hout
  obtain ⟨n₃, m₃, c₃, a₃, hbs, hset, hwin, hend, hend'⟩ :=
    exists_isBandSystem_of_isPieceSystem hsys
  obtain ⟨hp₃, hset', he, he', hcov, htr, hrun, hrun₃⟩ :=
    h.isTangleParam_of_windows hq' hq0 hq1 hsys hT hbs hset hwin hend hend'
  obtain ⟨σ₃, hσ₃⟩ := T₃.exists_labels_of_bands_eq hp₃ hset'.symm
  exact ⟨q, n₃, m₃, c₃, a₃, σ₃, hp₃, hq, hq', hq0, hq1,
    Subtype.ext (Prod.ext hset'.symm hσ₃), hwin, hcov, he, he', htr, hrun, hrun₃⟩

end Skein.KRel
