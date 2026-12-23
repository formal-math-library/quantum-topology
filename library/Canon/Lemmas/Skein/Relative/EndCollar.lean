/-
Ends of the rectangles of a relative framed link, collars of framed points in a chart.
-/
import Canon.Lemmas.Skein.Relative.Directed

/-!
# End germs, families and chart collars

Definitions for the normal form of a relative framed link near a piece of a framed point.

## Main definitions

* `Skein.endGerm a e`: the rectangle `a` read from one of its two ends, so that the end arc
  `t ↦ endGerm a e (0, t)` is the framed point run through along its direction.
* `Skein.IsRelFamily I N ξ b a`: a smooth one-parameter family of parametrised relative
  framed links, the families of `Skein.Directed.RelBandIsotopic`.
* `Skein.IsChartCollar I ξ i x₀ c d G`: the map `G`, read in the chart at `x₀`, is a collar of
  the piece `[c, d]` of the framed point `ξ i`: an embedded rectangle which starts on the piece,
  runs into the interior of the manifold and leaves the boundary strictly inward.
* `Skein.collarMap I x₀ G`: the collar as a map into the manifold.
* `Skein.IsCollarEnd κ c d ε a e`: the rectangle `a`, read from its end `e`, is the collar `κ`
  to the depth `ε` over `[c, d]`.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- The rectangle `a` read from its end `e`: from the end `s = 0` (`e = false`) the point of
depth `s` and parameter `t` is `a (s, -t)`, from the end `s = 1` (`e = true`) it is
`a (1 - s, t)`.  For a rectangle of a relative framed link the end arc
`t ↦ endGerm a e (0, t)` is then a framed point, run through along its direction. -/
def endGerm (a : ℝ × ℝ → W) (e : Bool) (q : ℝ × ℝ) : W :=
  if e then a (1 - q.1, q.2) else a (q.1, -q.2)

omit [TopologicalSpace W] in
/-- The rectangle read from its end `s = 0`. -/
theorem endGerm_false (a : ℝ × ℝ → W) (s t : ℝ) : endGerm a false (s, t) = a (s, -t) := rfl

omit [TopologicalSpace W] in
/-- The rectangle read from its end `s = 1`. -/
theorem endGerm_true (a : ℝ × ℝ → W) (s t : ℝ) : endGerm a true (s, t) = a (1 - s, t) := rfl

/-- The maps `b u i` and `a u j`, depending on the real parameter `u`, are a smooth family of
parametrised relative framed links in the region `N` with the framed points `ξ`: they are smooth
in `u` jointly with the variables of the bands, and for every `u` in `[0, 1]` they parametrise
a relative framed link.  These are the families of `Skein.Directed.RelBandIsotopic`. -/
def IsRelFamily [T2Space W] [IsManifold I ∞ W] (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W)
    {n m : ℕ} (b : ℝ → Fin n → ℝ × ℝ → W) (a : ℝ → Fin m → ℝ × ℝ → W) : Prop :=
  (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => b q.1 i q.2) ∧
  (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
    (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1))) ∧
  ∀ u ∈ Icc (0 : ℝ) 1, IsRelLinkParam I N ξ (b u) (a u)

/-- The two ends of a family of relative framed links are joined by an isotopy of bands. -/
theorem IsRelFamily.relBandIsotopic [T2Space W] [IsManifold I ∞ W] {N : Set W} {k : ℕ}
    {ξ : Fin k → ℝ → W} {n m : ℕ} {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (h : IsRelFamily I N ξ b a) :
    Directed.RelBandIsotopic I N ξ (bandSet (b 0) ∪ arcSet (a 0)) (bandSet (b 1) ∪ arcSet (a 1)) :=
  ⟨n, m, b, a, h.1, h.2.1, h.2.2, rfl, rfl⟩

/-- A parametrised relative framed link is a constant family. -/
theorem IsRelLinkParam.isRelFamily_const [T2Space W] [IsManifold I ∞ W] {N : Set W} {k : ℕ}
    {ξ : Fin k → ℝ → W} {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) : IsRelFamily I N ξ (fun _ => b) fun _ => a :=
  ⟨fun i => (h.1.1 i).comp contDiff_snd.contMDiff,
    fun j => (h.2.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun _ hq => hq.2, fun _ _ => h⟩

/-- The map `G : ℝ × ℝ → E`, read in the chart of `W` at `x₀`, is a *collar* of the piece
`[c, d]` of the framed point `ξ i`: the piece lies in the domain of the chart; on the rectangle
`[0, 1] × [c, d]` the map `G` is smooth, injective and immersed, with values in the image of the
chart; `G (0, t)` is the point `ξ i t` read in the chart; the points `G (s, t)` with `s > 0` are
interior points of the model; and the collar leaves the boundary strictly inward: a positive
multiple of its velocity in `s` at `(0, t)` leads from `G (0, t)` to an interior point of the
range of the model. -/
structure IsChartCollar {k : ℕ} (ξ : Fin k → ℝ → W) (i : Fin k) (x₀ : W) (c d : ℝ)
    (G : ℝ × ℝ → E) : Prop where
  /-- The piece is a nondegenerate part of `[-1, 1]`. -/
  lt : c < d
  /-- The piece begins in `[-1, 1]`. -/
  le_left : -1 ≤ c
  /-- The piece ends in `[-1, 1]`. -/
  le_right : d ≤ 1
  /-- The piece lies in the domain of the chart. -/
  source : ∀ t ∈ Icc c d, ξ i t ∈ (chartAt H x₀).source
  /-- The collar is smooth on the rectangle. -/
  contDiffOn : ContDiffOn ℝ ∞ G (Icc 0 1 ×ˢ Icc c d)
  /-- The collar starts on the piece. -/
  zero : ∀ t ∈ Icc c d, G (0, t) = extChartAt I x₀ (ξ i t)
  /-- The collar lies in the image of the chart. -/
  target : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c d, G q ∈ (extChartAt I x₀).target
  /-- Off the piece the collar consists of interior points. -/
  mem_interior : ∀ q ∈ Ioc (0 : ℝ) 1 ×ˢ Icc c d, G q ∈ interior (range I)
  /-- The collar is injective. -/
  injOn : InjOn G (Icc 0 1 ×ˢ Icc c d)
  /-- The collar is immersed. -/
  immersion : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c d,
    Function.Injective (fderivWithin ℝ G (Icc 0 1 ×ˢ Icc c d) q)
  /-- The collar leaves the boundary strictly inward. -/
  inward : ∀ t ∈ Icc c d, ∃ τ : ℝ, 0 < τ ∧
    G (0, t) + τ • fderivWithin ℝ G (Icc 0 1 ×ˢ Icc c d) (0, t) (1, 0) ∈ interior (range I)

/-- The collar `G`, given in the chart of `W` at `x₀`, as a map into `W`. -/
def collarMap (x₀ : W) (G : ℝ × ℝ → E) (q : ℝ × ℝ) : W :=
  (extChartAt I x₀).symm (G q)

variable {I}

/-- The collar map starts on the piece of the framed point. -/
theorem IsChartCollar.collarMap_zero {k : ℕ} {ξ : Fin k → ℝ → W} {i : Fin k} {x₀ : W}
    {c d : ℝ} {G : ℝ × ℝ → E} (h : IsChartCollar I ξ i x₀ c d G) {t : ℝ} (ht : t ∈ Icc c d) :
    collarMap I x₀ G (0, t) = ξ i t := by
  rw [collarMap, h.zero t ht]
  exact (extChartAt I x₀).left_inv (by rw [extChartAt_source]; exact h.source t ht)

/-- The rectangle `a`, read from its end `e`, is the collar `κ` to the depth `ε` over
`[c, d]`. -/
def IsCollarEnd (κ : ℝ × ℝ → W) (c d ε : ℝ) (a : ℝ × ℝ → W) (e : Bool) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc c d, endGerm a e (s, t) = κ (s, t)

omit [TopologicalSpace W] in
/-- A rectangle which is the collar to some depth is the collar to every smaller depth and over
every smaller piece. -/
theorem IsCollarEnd.mono {κ : ℝ × ℝ → W} {c d ε c' d' ε' : ℝ} {a : ℝ × ℝ → W} {e : Bool}
    (h : IsCollarEnd κ c d ε a e) (hc : c ≤ c') (hd : d' ≤ d) (hε : ε' ≤ ε) :
    IsCollarEnd κ c' d' ε' a e :=
  fun s hs t ht => h s ⟨hs.1, hs.2.trans hε⟩ t ⟨hc.trans ht.1, ht.2.trans hd⟩

end Skein
