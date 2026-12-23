import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Comap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Screen
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Strip

/-!
# Slides of a frame

A family of slide charts at disjoint places for the crossed cores of a frame, and the frame that
the translations make of it, with the sheet afterwards. The arcs that contain copies of the top
arcs screen the cores; kept are these arcs and the strips beyond the copies.

## Main definitions

* `Canon.Sutured.Frame.Slides`, `Canon.Sutured.Frame.Slides.IsSlid`
* `Canon.Sutured.Frame.Slides.screen`,
  `Canon.Sutured.Frame.Slides.screenOn`, `Canon.Sutured.Frame.Slides.keptOn`,
  `Canon.Sutured.Frame.Slides.farSide`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}

/-- Slide charts at disjoint places, one for each core that the sheet crosses. -/
structure Frame.Slides (F : Frame O P) (φ : N → ℂ) where
  /-- The crossed cores, indexed. -/
  Index : Type
  [fintype : Fintype Index]
  /-- The core of an index. -/
  core : Index → Fin F.card
  /-- The lengths of the boxes. -/
  len : Index → ℝ
  /-- The shapes of the fingers. -/
  shape : Index → ℂ ≃L[ℝ] ℂ
  /-- The slopes of the rays. -/
  slopes : Index → Finset ℝ
  /-- The levels. -/
  levels : Index → Finset ℝ
  /-- The sutures to be crossed. -/
  cuts : Index → Finset ℝ
  /-- The top level. -/
  top : Index → ℝ
  /-- The place where the top arc reaches the edge. -/
  reach : Index → ℝ
  /-- The sheet in the coordinates. -/
  sheet : Index → ℝ × ℝ → ℝ
  /-- The top arc. -/
  arc : Index → ℝ → ℝ
  /-- The translations. -/
  shift : Index → ℝ → ℝ
  /-- The charts. -/
  chart : Index → OpenPartialHomeomorph (ℂ × ℝ) N
  core_injective : Injective core
  exists_core : ∀ j, (∃ y, 0 ≤ P.height y ∧ 0 ≤ F.core j y ∧ φ y = 1) → ∃ b, core b = j
  isSlideChart : ∀ b, F.IsSlideChart φ (core b) (len b) (shape b) (slopes b) (levels b) (top b)
    (reach b) (cuts b) (sheet b) (arc b) (shift b) (chart b)
  pairwise_disjoint : Pairwise fun b b' =>
    Disjoint (chart b '' slideBox (len b)) (chart b' '' slideBox (len b'))

namespace Frame.Slides

variable {F : Frame O P} {φ : N → ℂ} (S : F.Slides φ)

/-- The index set of a family of slides is finite. -/
instance : Fintype S.Index := S.fintype

/-- The point of parameters `q` on the ray of slope `m` after the slide. -/
def point (b : S.Index) (m : ℝ) (q : ℝ × ℝ) : N :=
  S.chart b (slidRay (S.shift b) m q)

/-- The arc of the sheet through the copy of a top arc. -/
def screenArc (F₂ : Frame O P) (φ' : N → ℂ) (b : S.Index) (m : ℝ) : Set N :=
  connectedComponentIn (discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1}) (S.point b m (5 / 2, S.top b))

/-- The arcs of the sheet through the copies of the top arcs. -/
def screen (F₂ : Frame O P) (φ' : N → ℂ) : Set N :=
  ⋃ b, ⋃ m ∈ S.slopes b, S.screenArc F₂ φ' b m

/-- The side of an arc of the screen on which the strip below the copy lies. -/
def farSide (F₂ : Frame O P) (φ' : N → ℂ) (b : S.Index) (m : ℝ) : Set N :=
  connectedComponentIn (discSet P F₂.core F₂.disc \ S.screenArc F₂ φ' b m)
    (S.point b m (5 / 2, 0))

/-- The boxes of the slides. -/
def boxes : Set N :=
  ⋃ b, S.chart b '' slideBox (S.len b)

/-- A cut makes a crossing on the side of the finger where the copy of the top arc ends. -/
def FacesBody (b : S.Index) : Prop :=
  ∀ᶠ y in 𝓝[>] S.reach b, 0 < P.sign (S.chart b (((y : ℝ) : ℂ), 0)) *
    (φ (S.chart b (((y : ℝ) : ℂ), 0))).im

/-- The arcs of the screen of the cores in `B`. -/
def screenOn (F₂ : Frame O P) (φ' : N → ℂ) (B : Set S.Index) : Set N :=
  ⋃ b ∈ B, ⋃ m ∈ S.slopes b, S.screenArc F₂ φ' b m

/-- The screen of the cores in `B` and the strips beyond it. -/
def keptOn (F₂ : Frame O P) (φ' : N → ℂ) (B : Set S.Index) : Set N :=
  S.screenOn F₂ φ' B ∪ ⋃ b ∈ B, ⋃ m ∈ S.slopes b,
    S.point b m '' {q ∈ slidStrip (S.shape b) m | S.arc b (slidRay (S.shift b) m q).1.re ≤ q.2}

/-- `F₂` is `F` moved by the translations `G` of the slides, `ψ` carries a lift of `φ` along `G`,
and `φ'` is the sheet afterwards: that of `φ` near the edge and near its arcs on the discs. -/
structure IsSlid (F₂ : Frame O P) (G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (σ : Fin F₂.card ≃ Fin F.card)
    (ψ : N → ℝ) (φ' : N → ℂ) : Prop where
  keepsHeight : Frame.KeepsHeight P P G
  core_eq : ∀ k x, F₂.core k x = F.core (σ k) (G.symm x)
  discSet_eq : discSet P F₂.core F₂.disc = G '' discSet P F.core F.disc
  disc_eq : ∀ x, F₂.disc x = F.disc (G.symm x)
  fix_outside : ∀ x, (∀ b, x ∉ S.chart b '' slideBox (S.len b)) → G x = x
  chart_map : ∀ b, ∀ p ∈ slideBox (S.len b),
    G (S.chart b p) ∈ S.chart b '' slideBox (S.len b) ∧
    (2 ≤ |p.1.im| ∨ 3 / 4 ≤ p.2 → G (S.chart b p) = S.chart b p) ∧
    (0 ≤ p.2 → -(S.len b / 2) ≤ p.1.re → p.1.re ≤ 1 / 4 → -1 ≤ p.1.im → G (S.chart b p) =
      S.chart b (p.1 + ((S.shift b p.2 * Real.smoothTransition (2 - p.1.im) : ℝ) : ℂ), p.2))
  continuousOn_angle : ContinuousOn ψ P.side
  angle_eq_zero : ∀ x ∈ P.side, G x = x → ψ x = 0
  exp_angle : ∀ x ∈ P.side, Complex.exp (ψ x * Complex.I) * φ x = φ (G x)
  box : ∀ b, ∀ p ∈ slideBox (S.len b), 0 ≤ p.2 → ∃ j, σ j = S.core b ∧
    (0 ≤ F₂.core j (S.chart b p) ↔ ‖S.shape b (p.1 - S.shift b p.2)‖ ≤ 1) ∧
    (F₂.core j (S.chart b p) = 0 ↔ ‖S.shape b (p.1 - S.shift b p.2)‖ = 1) ∧
    (∀ k ≠ j, F₂.core k (S.chart b p) < 0) ∧
    (S.chart b p ∈ discSet P F₂.core F₂.disc ↔ 1 ≤ ‖S.shape b (p.1 - S.shift b p.2)‖ ∧
      0 < p.1.im ∧ ∃ m ∈ S.slopes b,
        p.1.re = -m * p.1.im + S.shift b p.2 * Real.smoothTransition (2 - p.1.im))
  mouth_subset : ∀ b j x, σ j = S.core b → P.height x = 0 → 0 ≤ F₂.core j x →
    x ∈ S.chart b '' slideBox (S.len b)
  isSheet : P.IsSheet φ'
  eqOn_edge : EqOn φ' φ P.edge
  eventuallyEq : ∀ z ∈ P.sheet φ', (z ∈ discSet P F₂.core F₂.disc ∨ z ∈ P.edge) → φ' =ᶠ[𝓝 z] φ
  arcs_kept : ∀ z ∈ discSet P F₂.core F₂.disc, φ z = 1 →
    (connectedComponentIn (discSet P F₂.core F₂.disc ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty → φ' z = 1
  isTransversal : F₂.IsTransversal φ'

variable {S} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ}
  {φ' : N → ℂ}

/-- The points of the strips lie in the discs. -/
theorem IsSlid.point_mem (h : S.IsSlid F₂ G σ ψ φ') {b : S.Index} {m : ℝ} (hm : m ∈ S.slopes b)
    {q : ℝ × ℝ} (hq : q ∈ slidStrip (S.shape b) m) :
    S.point b m q ∈ discSet P F₂.core F₂.disc := by
  obtain ⟨hbox, hn, -, -⟩ := (S.isSlideChart b).slidRay_mem hm hq
  obtain ⟨j, -, -, -, -, hdisc⟩ := h.box b _ hbox hq.2.1
  refine hdisc.2 ⟨hn, ?_, m, hm, rfl⟩
  exact ((S.isSlideChart b).norm_ray_mem (m := m)).1.trans_le hq.1.1

end Frame.Slides

end Canon.Sutured

end
