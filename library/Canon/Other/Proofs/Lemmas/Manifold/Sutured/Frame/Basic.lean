import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageImage
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.CoreStep
import Mathlib.Analysis.Complex.Basic

/-!
# Frames of sutured pieces

A frame of a piece consists of cores, each sticking out of the piece through one disc of the edge
off the sutures and holding a loop that bounds no disc in the piece, and of a sheet outside the
cores all components of which are discs and which cuts the rest into simply connected regions. A
loop of a core that bounds a disc in the piece bounds one in the core. A disc that reaches a core
is a square; of it only the crossings with the sutures count. The index of any other disc is its
number of crossings less two, and no index is negative.

The measure of a frame is what drops along a hierarchy: lexicographically the family of cores, the
crossings of the squares, the total index, bounded counts that refine, the rank of all classes of
the piece and of those that vanish on the sutures, the filled sutures and the discs of index zero.

## Main definitions

* `Canon.Sutured.Frame`
* `Canon.Sutured.Piece.classRank`
* `Canon.Sutured.Frame.measure`

## Main results

* `Canon.Sutured.Frame.wellFounded_measureLT`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}

/-- The part of the piece outside the cores. -/
def offCores (P : Piece N) {n : ℕ} (k : Fin n → N → ℝ) : Set N :=
  {x | 0 ≤ P.height x ∧ ∀ i, k i x ≤ 0}

/-- The sheet of `ψ` outside the cores. -/
def discSet (P : Piece N) {n : ℕ} (k : Fin n → N → ℝ) (ψ : N → ℂ) : Set N :=
  offCores P k ∩ ψ ⁻¹' {1}

/-- The greatest number of classes of the piece without relations that vanish on `S`. -/
def Piece.classRank (P : Piece N) (S : Set N) : ℕ :=
  sSup {n | ∃ g : Fin n → N → Circle, (∀ i, ContinuousOn (g i) P.side ∧ HasLiftOn (g i) S) ∧
    ∀ m : Fin n → ℤ, HasLiftOn (fun x => ∏ i, g i x ^ m i) P.side → m = 0}

/-- A frame of a piece in `O`. -/
structure Frame (O : Set N) (P : Piece N) where
  /-- The number of cores. -/
  card : ℕ
  /-- The cores. -/
  core : Fin card → N → ℝ
  /-- Cores of an earlier piece, of which the cores, carried by diffeomorphisms, are shrunk
  copies. -/
  label : Fin card → N → ℝ
  /-- The discs are the components of `disc = 1` off the cores. -/
  disc : N → ℂ
  isStage_label : ∀ i, Chartwise.IsStage O (label i)
  /-- A diffeomorphism carries each core to a stage in `O` that is a shrunk copy of its label. -/
  isShrunk : ∀ i, ∃ G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, Chartwise.IsStage O (core i ∘ G) ∧
    IsShrunkCore (core i ∘ G) (label i) ∧ {x | 0 < core i (G x)} ⊆ {x | 0 < label i x}
  disjoint : Pairwise fun i j => Disjoint {x | 0 ≤ core i x} {x | 0 ≤ core j x}
  core_transverse : ∀ i x, P.height x = 0 → core i x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, core i y)) x)
  mouth : ∀ i, Nonempty ({x | P.height x = 0 ∧ 0 ≤ core i x} ≃ₜ closedBall (0 : ℂ) 1)
  mouth_off_sutures : ∀ i x, P.height x = 0 → 0 ≤ core i x → P.sign x ≠ 0
  /-- A loop of a core that bounds a disc in the piece bounds one in the core. -/
  discsRetreat : ∀ i, Chartwise.DiscsRetreat P.side {x | 0 ≤ P.height x ∧ 0 ≤ core i x}
  /-- Each core holds in the piece a loop that bounds no disc there. -/
  exists_loop : ∀ i, ∃ f : ℂ → N, ContinuousOn f (sphere 0 1) ∧
    MapsTo f (sphere 0 1) {x | 0 ≤ P.height x ∧ 0 ≤ core i x} ∧
    ¬ ∃ g : ℂ → N, ContinuousOn g (closedBall 0 1) ∧ MapsTo g (closedBall 0 1) P.side ∧
      (sphere 0 1).EqOn g f
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ disc
  norm_eq_one : ∀ x ∈ offCores P core, ‖disc x‖ = 1
  regular : ∀ x ∈ discSet P core disc,
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (disc y).im) x ≠ 0
  transverse_edge : ∀ x ∈ discSet P core disc, P.height x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (disc y).im)) x)
  transverse_sutures : ∀ x ∈ discSet P core disc, P.height x = 0 → P.sign x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, P.sign y, (disc y).im)) x)
  transverse_core : ∀ i, ∀ x ∈ discSet P core disc, core i x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (core i y, (disc y).im)) x)
  transverse_mouth : ∀ i, ∀ x ∈ discSet P core disc, P.height x = 0 → core i x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, core i y, (disc y).im)) x)
  isDisc : ∀ x ∈ discSet P core disc,
    Nonempty (connectedComponentIn (discSet P core disc) x ≃ₜ closedBall (0 : ℂ) 1)
  simplyConnected : ∀ x, 0 < P.height x → (∀ i, core i x < 0) → disc x ≠ 1 →
    SimplyConnectedSpace
      (connectedComponentIn {y | 0 < P.height y ∧ (∀ i, core i y < 0) ∧ disc y ≠ 1} x)
  /-- The edge of each core in the piece, cut along the discs, is connected. -/
  isPreconnected_collar :
    ∀ i, IsPreconnected {x | 0 < P.height x ∧ core i x = 0 ∧ disc x ≠ 1}
  /-- Each disc meets the cores in a connected set. -/
  isPreconnected_bottom : ∀ x ∈ discSet P core disc,
    IsPreconnected (connectedComponentIn (discSet P core disc) x ∩ {y | ∃ i, core i y = 0})
  /-- A disc that reaches no core crosses the sutures at least twice. -/
  two_le_crossings : ∀ x ∈ discSet P core disc,
    (∀ i, Disjoint (connectedComponentIn (discSet P core disc) x) {y | core i y = 0}) →
      2 ≤ (connectedComponentIn (discSet P core disc) x ∩ P.sutures).ncard

namespace Frame

variable (F : Frame O P)

/-- Each core is a stage in itself. -/
theorem isStage (i : Fin F.card) :
    Chartwise.IsStage {x | 0 ≤ F.core i x} (F.core i) := by
  obtain ⟨G, hG, -, -⟩ := F.isShrunk i
  simpa [comp_def] using (hG.image G).self

/-- The discs, as sets. -/
def discs : Set (Set N) :=
  connectedComponentIn (discSet P F.core F.disc) '' discSet P F.core F.disc

/-- The squares: the discs that reach a core. -/
def squares : Set (Set N) := {D ∈ F.discs | ∃ i, (D ∩ {y | F.core i y = 0}).Nonempty}

/-- The discs off the cores. -/
def freeDiscs : Set (Set N) := F.discs \ F.squares

/-- The positive discs. -/
def posDiscs : Set (Set N) := {D ∈ F.freeDiscs | 2 < (D ∩ P.sutures).ncard}

/-- The crossings of the squares. -/
def collarIndex : ℕ := ∑ᶠ D ∈ F.squares, (D ∩ P.sutures).ncard

/-- The sum of the indices of the free discs. -/
def total : ℕ := ∑ᶠ D ∈ F.freeDiscs, ((D ∩ P.sutures).ncard - 2)

/-- The open regions between the discs. -/
def regions : Set (Set N) :=
  let U := {y | 0 < P.height y ∧ (∀ i, F.core i y < 0) ∧ F.disc y ≠ 1}
  connectedComponentIn U '' U

/-- The regions beside positive discs. -/
def posRegions : Set (Set N) := {R ∈ F.regions | ∃ D ∈ F.posDiscs, (closure R ∩ D).Nonempty}

/-- The filled sutures, as sets. -/
def filledCircles (P : Piece N) : Set (Set N) := connectedComponentIn P.filled '' P.filled

/-- The bands: the discs of index zero that cross only filled sutures. -/
def bands : Set (Set N) := {D ∈ F.freeDiscs \ F.posDiscs | D ∩ P.sutures ⊆ P.filled}

/-- The measure of a frame: labels, crossings of the squares, total index, the deficit of positive
discs, the deficit of regions beside them, the rank of all classes and of those that vanish on the
sutures, filled sutures and discs of index zero. -/
def measure : Multiset (N → ℝ) × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (Finset.univ.val.map F.label, F.collarIndex, F.total, F.total - F.posDiscs.ncard,
    2 * F.total - F.posRegions.ncard, P.classRank ∅, P.classRank P.sutures, (filledCircles P).ncard,
    (F.freeDiscs \ F.posDiscs).ncard)

/-- The order of measures. -/
def MeasureLT (O : Set N) :
    Multiset (N → ℝ) × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ →
      Multiset (N → ℝ) × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → Prop :=
  Prod.Lex (CoreFamilyLT O) <| Prod.Lex (· < ·) <| Prod.Lex (· < ·) <| Prod.Lex (· < ·) <|
    Prod.Lex (· < ·) <| Prod.Lex (· < ·) <| Prod.Lex (· < ·) <| Prod.Lex (· < ·) (· < ·)

/-- The order of measures is well-founded. -/
theorem wellFounded_measureLT
    (hchain : ∀ (s : ℕ → N → ℝ) (g : ℕ → N → Circle),
      ¬ ∀ n, Chartwise.IsStageChain O s g n) : WellFounded (MeasureLT O) :=
  have h : WellFounded (fun a b : ℕ => a < b) := wellFounded_lt
  (wellFounded_coreFamilies hchain).prod_lex <| h.prod_lex <| h.prod_lex <| h.prod_lex <|
    h.prod_lex <| h.prod_lex <| h.prod_lex <| h.prod_lex h

end Frame

end Canon.Sutured

end
