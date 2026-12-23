/-
Gropes recorded by their cores, the form in which they are built.
-/
import Canon.Lemmas.Surface.TypeCompact
import Canon.TopologicalFour.Tower.CappedGrope

/-!
# Capped gropes at the level of cores

While a capped grope is built, only the cores of its pieces are controlled and every tube may be
thinned.  In this form a piece is attached to the core curve of the piece below and leaves it
linearly in the fibre, to the positive side at the first curve of a pair and to the negative side
at the second, so that no radius has to be carried through a construction.

## Main definitions

* `TopologicalFour.Sheet M`: a tube of a compact surface in `M`, forgetting all other data.
* `TopologicalFour.CorePlumbing D`: the cores of the sheets meet, over the interiors of the
  surfaces, only at the centres of finitely many exchanged pairs of discs.
* `TopologicalFour.Sheet.IsLeftBy P γ σ C`, `TopologicalFour.FramedPiece.IsAttachedAtCore C P k`:
  the attachment to a core curve.
* `TopologicalFour.CoreGrope M n`: a capped grope of height `n` at the level of cores.
* `TopologicalFour.CoreGrope.Spheres G`: transverse spheres for the top surfaces, at the level of
  cores.
-/

open scoped Manifold ContDiff
open Set Metric Topology

noncomputable section

namespace TopologicalFour

variable (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

/-- A tube of a compact surface in `M`, immersed. -/
@[nolint unusedArguments]
structure Sheet [IsManifold (𝓡∂ 4) ∞ M] where
  /-- The surface. -/
  carrier : Type
  /-- The topology of the surface. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- The charts of the surface. -/
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) carrier]
  /-- The surface is smooth. -/
  [isManifold : IsManifold (𝓡∂ 2) ∞ carrier]
  /-- The surface is compact. -/
  [compactSpace : CompactSpace carrier]
  /-- The surface is Hausdorff. -/
  [t2Space : T2Space carrier]
  /-- The tube. -/
  tube : carrier × EuclideanSpace ℝ (Fin 2) → M
  /-- The tube is smooth. -/
  contMDiff_tube : ContMDiff ((𝓡∂ 2).prod (𝓡 2)) (𝓡∂ 4) ∞ tube
  /-- The tube is an immersion. -/
  injective_mfderiv_tube : ∀ p,
    Function.Injective (mfderiv ((𝓡∂ 2).prod (𝓡 2)) (𝓡∂ 4) tube p)

variable {M} [IsManifold (𝓡∂ 4) ∞ M]

namespace Sheet

variable (P : Sheet M)

instance : TopologicalSpace P.carrier := P.topologicalSpace

instance : ChartedSpace (EuclideanHalfSpace 2) P.carrier := P.chartedSpace

instance : IsManifold (𝓡∂ 2) ∞ P.carrier := P.isManifold

instance : CompactSpace P.carrier := P.compactSpace

instance : T2Space P.carrier := P.t2Space

/-- The core of a sheet. -/
def core (s : P.carrier) : M := P.tube (s, 0)

theorem continuous_core : Continuous P.core :=
  P.contMDiff_tube.continuous.comp (continuous_id.prodMk continuous_const)

end Sheet

/-- The sheet of a framed piece. -/
def FramedPiece.toSheet (P : FramedPiece M) : Sheet M where
  carrier := P.carrier
  compactSpace := P.surface.isOfType.compactSpace
  t2Space := P.surface.isOfType.t2Space
  tube := P.tube
  contMDiff_tube := P.contMDiff_tube
  injective_mfderiv_tube := P.injective_mfderiv_tube

/-- The points at which the cores of a family of sheets may meet: finitely many pairs of open
discs, with different centres in the interiors of the surfaces, near whose centres base and
fibre are exchanged, and two interior points with the same image are equal or the centres of a pair. -/
structure CorePlumbing {ι : Type*} (D : ι → Sheet M) where
  /-- The number of double points. -/
  count : ℕ
  /-- The sheets at a double point, with their order. -/
  sheet : Fin count → Bool → ι
  /-- The discs about a double point. -/
  chart : ∀ k b, EuclideanSpace ℝ (Fin 2) → (D (sheet k b)).carrier
  /-- The discs are open. -/
  isOpenEmbedding_chart : ∀ k b, IsOpenEmbedding (chart k b)
  /-- The discs are smooth. -/
  contMDiff_chart : ∀ k b, ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (chart k b)
  /-- The discs are regular. -/
  injective_mfderiv_chart : ∀ k b a, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) (chart k b) a)
  /-- The double points lie in the interiors. -/
  chart_mem : ∀ k b, chart k b 0 ∈ (𝓡∂ 2).interior (D (sheet k b)).carrier
  /-- The preimages of the double points are different. -/
  injective_centre : Function.Injective fun p : Fin count × Bool =>
    (⟨sheet p.1 p.2, chart p.1 p.2 0⟩ : Σ i, (D i).carrier)
  /-- Near the centres of a pair of discs base and fibre are exchanged. -/
  tube_eq : ∀ k, ∀ᶠ q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) in 𝓝 0,
    (D (sheet k false)).tube (chart k false q.1, q.2) =
      (D (sheet k true)).tube (chart k true q.2, q.1)
  /-- There are no other coincidences of the cores. -/
  eq_or_centre : ∀ x y : Σ i, (D i).carrier, x.2 ∈ (𝓡∂ 2).interior (D x.1).carrier →
    y.2 ∈ (𝓡∂ 2).interior (D y.1).carrier →
    (D x.1).core x.2 = (D y.1).core y.2 → x = y ∨ ∃ k b,
      x = ⟨sheet k b, chart k b 0⟩ ∧ y = ⟨sheet k (!b), chart k (!b) 0⟩

/-- The piece `C` leaves the core of the sheet `P` linearly in the fibre to the side `σ` along
the annulus `c`: over a collar point `(θ, ρ)` of `C` the small normal vector `(w₀, w₁)` goes to
displacement `w₀` in the annulus and to the fibre vector `σ (ρ, w₁)`. -/
def Sheet.IsLeftVia (P : Sheet M) (c : Circle × ℝ → P.carrier) (σ : ℝ) (C : FramedPiece M) :
    Prop :=
  ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ c ∧ Function.Injective c ∧
    (∀ p, Function.Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) c p)) ∧
    (∀ p, c p ∈ (𝓡∂ 2).interior P.carrier) ∧
    ∃ (e : Circle × ℝ → C.carrier) (ε : ℝ),
      0 < ε ∧ ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ e (univ ×ˢ Ico 0 ε) ∧
      (∀ θ, e (θ, 0) = C.bound θ) ∧
      ∀ θ, ∀ ρ ∈ Ico 0 ε, ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) ε,
        C.tube (e (θ, ρ), w) = P.tube (c (θ, w 0), σ • !₂[ρ, w 1])

/-- The piece `C` leaves the curve `γ` in the core of the sheet `P` linearly in the fibre to the
side `σ`, along some annulus about the curve. -/
def Sheet.IsLeftBy (P : Sheet M) (γ : Circle → P.carrier) (σ : ℝ) (C : FramedPiece M) : Prop :=
  ∃ c : Circle × ℝ → P.carrier, (∀ θ, c (θ, 0) = γ θ) ∧ P.IsLeftVia c σ C

/-- Two annuli have a common square: a strip across the one is a strip along the other. -/
def HaveSquare {S : Type*} (c c' : Circle × ℝ → S) : Prop :=
  ∃ (a b : Circle) (μ ν : ℝ → ℝ), ContDiff ℝ ∞ μ ∧ ContDiff ℝ ∞ ν ∧
    (∀ y, deriv μ y ≠ 0) ∧ (∀ y, deriv ν y ≠ 0) ∧
    IsOpenEmbedding (fun y => Circle.exp (μ y)) ∧ IsOpenEmbedding (fun y => Circle.exp (ν y)) ∧
    ∀ u y, c (b * Circle.exp (ν y), u) = c' (a * Circle.exp (μ u), y)

/-- The piece `C` is attached to the curve `k` of the piece `P` at the core. -/
def FramedPiece.IsAttachedAtCore (C P : FramedPiece M) (k : Fin P.genus × Bool) : Prop :=
  P.toSheet.IsLeftBy (P.curve k) (P.side k) C

variable (M) in
/-- A capped grope of height `n` at the level of cores: its pieces in one family with their
stages, each of a stage above the first attached at the core to one curve below.  Away from the
boundaries of these upper pieces, which lie on the pieces below, the cores meet only at double
points of caps. -/
structure CoreGrope (n : ℕ) where
  /-- The indices of the pieces. -/
  Index : Type
  /-- There are finitely many pieces. -/
  finite_index : Finite Index
  /-- The stage of a piece. -/
  stage : Index → ℕ
  /-- The caps are the last stage. -/
  stage_le : ∀ i, stage i ≤ n
  /-- There is a first stage piece. -/
  exists_stage_zero : ∃ i, stage i = 0
  /-- The pieces. -/
  piece : Index → FramedPiece M
  /-- The surfaces have positive genus. -/
  genus_pos : ∀ i, stage i < n → 0 < (piece i).genus
  /-- The caps are discs. -/
  genus_cap : ∀ i, stage i = n → (piece i).genus = 0
  /-- The piece on a curve. -/
  child : (Σ i, Fin (piece i).genus × Bool) → Index
  /-- Different curves carry different pieces. -/
  injective_child : Function.Injective child
  /-- Every piece above the first stage sits on a curve. -/
  exists_child : ∀ i, stage i ≠ 0 → ∃ c, child c = i
  /-- The piece on a curve is one stage higher. -/
  stage_child : ∀ c, stage (child c) = stage c.1 + 1
  /-- Each piece is attached to its curve. -/
  isAttachedAtCore : ∀ c, (piece (child c)).IsAttachedAtCore (piece c.1) c.2
  /-- The first stage meets the boundary of the manifold exactly in its boundary. -/
  preimage_boundary : ∀ i, stage i = 0 →
    (piece i).tube ⁻¹' (𝓡∂ 4).boundary M = (𝓡∂ 2).boundary (piece i).carrier ×ˢ univ
  /-- The cores of the later stages miss the boundary of the manifold. -/
  core_mem_interior : ∀ i, stage i ≠ 0 → ∀ s, (piece i).core s ∈ (𝓡∂ 4).interior M
  /-- The double points of the cores. -/
  plumbing : CorePlumbing fun i => (piece i).toSheet
  /-- The attaching circles of the first stage are disjoint and embedded. -/
  eq_of_core_bound : ∀ i j, stage i = 0 → stage j = 0 → ∀ θ θ',
    (piece i).core ((piece i).bound θ) = (piece j).core ((piece j).bound θ') → i = j ∧ θ = θ'
  /-- Only caps have double points. -/
  stage_sheet : ∀ k b, stage (plumbing.sheet k b) = n

namespace CoreGrope

variable {n : ℕ} (G : CoreGrope M n)

/-- The pieces of the last surface stage. -/
def Top : Type := {i // G.stage i + 1 = n}

/-- The union of the cores of the surface stages. -/
def bodyCore : Set M := ⋃ (i) (_ : G.stage i < n), range (G.piece i).core

/-- The union of all cores. -/
def core : Set M := ⋃ i, range (G.piece i).core

/-- Transverse spheres for the top surfaces, at the level of cores: in the family of all pieces
and of one sphere for each top surface the cores meet only at double points of caps and spheres
and in one point of each sphere with its surface. -/
structure Spheres where
  /-- The spheres. -/
  sphere : G.Top → Sheet M
  /-- They are spheres. -/
  surface : ∀ t, Nonempty (Surface.CompactOriented (sphere t).carrier 0 0)
  /-- The spheres lie in the interior. -/
  tube_mem_interior : ∀ t p, (sphere t).tube p ∈ (𝓡∂ 4).interior M
  /-- The double points of the cores of pieces and spheres. -/
  plumbing : CorePlumbing (Sum.elim (fun i => (G.piece i).toSheet) sphere)
  /-- A double point involves caps and spheres only, or is the point of a sphere on its
  surface. -/
  sheet_cases : ∀ k b, (∃ t, plumbing.sheet k b = .inr t) ∨
    (∃ i, G.stage i = n ∧ plumbing.sheet k b = .inl i) ∨
      ∃ t : G.Top, plumbing.sheet k b = .inl t.1 ∧ plumbing.sheet k (!b) = .inr t
  /-- The two attachments on a pair of curves of a top surface have a common square. -/
  exists_square : ∀ (t : G.Top) (i : Fin (G.piece t.1).genus),
    ∃ c : Bool → Circle × ℝ → (G.piece t.1).carrier, HaveSquare (c false) (c true) ∧
      ∀ b, (∀ θ, c b (θ, 0) = (G.piece t.1).curve (i, b) θ) ∧
        (G.piece t.1).toSheet.IsLeftVia (c b) ((G.piece t.1).side (i, b))
          (G.piece (G.child ⟨t.1, (i, b)⟩))
  /-- A sphere meets its surface once. -/
  existsUnique_dual : ∀ t : G.Top, ∃! p : Fin plumbing.count × Bool,
    plumbing.sheet p.1 p.2 = .inl t.1
  /-- The curves of a top surface do not separate its interior. -/
  isPathConnected_compl : ∀ t : G.Top, IsPathConnected
    ((𝓡∂ 2).interior (G.piece t.1).carrier \ ⋃ k, range ((G.piece t.1).curve k))

end CoreGrope

end TopologicalFour
