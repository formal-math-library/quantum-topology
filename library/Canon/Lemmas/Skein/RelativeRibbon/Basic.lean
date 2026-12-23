/-
First properties of the relative skein module of a ribbon category.
-/
import Canon.Skein.Module.RelativeRibbon
import Canon.Lemmas.RibbonGraph.DeformationFamily
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.FamilyPieces
import Canon.Lemmas.RibbonGraph.InManifold
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# First properties of the relative skein module of a ribbon category

The ends of a ribbon graph compatible with labelled points `X` of the incoming part of the
boundary and `Y` of the outgoing part are exactly these points: each labelled point lies on its
part of the boundary and is a point of a ribbon with the colour and the framing of its label,
and each point of a ribbon on the boundary is a labelled point with the colour of the ribbon.
Isotopy of such graphs is an equivalence relation; the classes of the graphs span the relative
skein module, isotopic graphs have the same class, and the skein relations hold in it.

## Main results

* `RibbonSkein.RelativeGraph.fst_mem_of_mem_left`, `fst_mem_of_mem_right`: the labelled points
  lie on the incoming part, respectively the outgoing part, of the boundary.
* `RibbonSkein.RelativeGraph.finite_left`, `finite_right`: there are finitely many of them.
* `RibbonSkein.RelativeGraph.exists_mem_figure_of_mem_left`, `exists_mem_figure_of_mem_right`:
  every labelled point is a point of a ribbon, with its colour and framing.
* `RibbonSkein.RelativeGraph.exists_mem_left_of_mem_figure`, `exists_mem_right_of_mem_figure`:
  every point of a ribbon on the boundary is a labelled point.
* `RibbonSkein.RelativeGraph.eq_of_mem_left`: two labels at one point are equal.
* `RibbonSkein.relativeSkeinModule.mk_eq_of_isotopic`,
  `RibbonSkein.relativeSkeinModule.sum_smul_mk_eq_zero`,
  `RibbonSkein.relativeSkeinModule.span_range_mk`.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The heights of the two faces are different. -/
theorem level_eq_level_iff {e e' : Bool} : level e = level e' ↔ e = e' := by
  cases e <;> cases e' <;> simp [level]

namespace Diagram

variable {A B : Boundary V}

/-- A ribbon diagram of the cube lies in the closed slab. -/
theorem support_subset_closedSlab (D : Diagram A B) : D.support ⊆ closedSlab := fun _ hp =>
  (D.mem_openSquare_and_mem_Icc_of_mem_support hp).2

/-- Every point of the bottom or of the top of a ribbon diagram is the end of a ribbon, which
has the colour of the point, is directed as the point, and has the framing vector of the point
as framing there. -/
theorem exists_free_end (D : Diagram A B) (top : Bool)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool} (ha : a ∈ (if top then B else A).pts) :
    ∃ b : Fin D.graph.ribbons × Bool, D.graph.IsFree b ∧
      D.strand b.1 (level b.2) = (a.1.1, a.1.2, level top) ∧
      D.colouring.ribbon b.1 = a.2.2.1 ∧ a.2.2.2 = D.graph.upward b top ∧
      D.framing b.1 (level b.2) = (a.2.1.1, a.2.1.2, 0) := by
  obtain ⟨b, hb, hs⟩ := D.boundary_covered top a ha
  obtain ⟨top', a', ha', hcol, hdir, hv⟩ := D.free_end b hb
  have h1 : (a'.1.1, a'.1.2, level top') = (a.1.1, a.1.2, level top) := hv.1.symm.trans hs
  have htop : top' = top := level_eq_level_iff.1 (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h1)
  subst htop
  have hpos : a'.1 = a.1 :=
    Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) h1) (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h1)
  have haa : a' = a := by
    cases top'
    · exact A.position_injective a' ha' a ha hpos
    · exact B.position_injective a' ha' a ha hpos
  subst haa
  exact ⟨b, hb, hs, hcol, hdir, hv.2.1⟩

/-- Every point of the bottom or of the top of a ribbon diagram is a point of the diagram. -/
theorem end_mem_support (D : Diagram A B) (top : Bool)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool} (ha : a ∈ (if top then B else A).pts) :
    (a.1.1, a.1.2, level top) ∈ D.support := by
  obtain ⟨b, -, hs, -⟩ := D.exists_free_end top ha
  exact Or.inl (mem_iUnion.2 ⟨b.1, level b.2, level_mem_Icc b.2, hs⟩)

/-- Every point of the bottom or of the top of a ribbon diagram is a point of its figure, with
the colour of the point and its framing vector as framing. -/
theorem exists_mem_figure_of_mem_pts (D : Diagram A B) (top : Bool)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool} (ha : a ∈ (if top then B else A).pts) :
    ∃ τ : ℝ × ℝ × ℝ,
      ((a.1.1, a.1.2, level top), τ, (a.2.1.1, a.2.1.2, 0), a.2.2.1) ∈ D.figure.1 := by
  obtain ⟨b, -, hs, hcol, -, hν⟩ := D.exists_free_end top ha
  refine ⟨(1 * outward (D.graph.dir b.1)) • deriv (D.strand b.1) (level b.2),
    b.1, level b.2, level_mem_Icc b.2, 1, one_pos, 1, one_pos, 0, ?_⟩
  rw [hs, hν, hcol, one_smul, zero_smul, add_zero]

/-- A point of a ribbon of a diagram which lies at the height of the bottom or of the top face
is a point of the bottom or of the top of the diagram, and the ribbon has its colour. -/
theorem exists_mem_pts_of_mem_figure (D : Diagram A B) (top : Bool)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V} (hz : z ∈ D.figure.1)
    (h : z.1.2.2 = level top) :
    ∃ a ∈ (if top then B else A).pts, z.1 = (a.1.1, a.1.2, level top) ∧ z.2.2.2 = a.2.2.1 := by
  obtain ⟨r, s, hs, x, -, y, -, w, rfl⟩ := hz
  by_cases hfree : ∀ e, D.graph.IsFree (r, e) → s ≠ level e
  · have hc := D.strand_mem_openCube r s hs hfree
    exfalso
    have h2 : (D.strand r s).2.2 ∈ Ioo (0 : ℝ) 1 := hc.2
    have h3 : (D.strand r s).2.2 = level top := h
    rw [h3] at h2
    cases top <;> simp [level] at h2
  · push Not at hfree
    obtain ⟨e, he, rfl⟩ := hfree
    obtain ⟨top', a, ha, hcol, -, hv⟩ := D.free_end (r, e) he
    have h3 : (D.strand r (level e)).2.2 = level top := h
    rw [hv.1] at h3
    have htop : top' = top := level_eq_level_iff.1 h3
    subst htop
    exact ⟨a, ha, hv.1, hcol⟩

/-- In a ribbon diagram without coupons whose ends are all directed upwards, every ribbon runs
from the bottom to the top: if the bottom or the top has no point, neither has the other. -/
theorem pts_eq_empty_of_no_coupons (D : Diagram A B) (hc : D.figure.2 = ∅)
    (hA : ∀ a ∈ A.pts, a.2.2.2 = true) (hB : ∀ b ∈ B.pts, b.2.2.2 = true) (top : Bool)
    (h : (if top then A else B).pts = ∅) : (if top then B else A).pts = ∅ := by
  have hemp : IsEmpty (Fin D.graph.coupons) := range_eq_empty_iff.1 hc
  have hup : ∀ (top' : Bool) (a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool),
      a ∈ (if top' then B else A).pts → a.2.2.2 = true := by
    intro top' a ha
    cases top'
    · exact hA a ha
    · exact hB a ha
  rw [eq_empty_iff_forall_notMem]
  intro a ha
  obtain ⟨b, hb, -, -, hdir, -⟩ := D.exists_free_end top ha
  have hfree : D.graph.IsFree (b.1, !b.2) := ⟨hb.1, fun c => isEmptyElim c⟩
  obtain ⟨top', a', ha', -, hdir', -⟩ := D.free_end (b.1, !b.2) hfree
  have h1 : D.graph.upward b top = true := hdir ▸ hup top a ha
  have h2 : D.graph.upward (b.1, !b.2) top' = true := hdir' ▸ hup top' a' ha'
  have htop : top' = top := by
    by_contra hne
    have hne' : top' = !top := by
      cases top' <;> cases top <;> simp_all
    subst hne'
    have h3 : (if top then A else B).pts = (if (!top) = true then B else A).pts := by
      cases top <;> rfl
    rw [← h3, h] at ha'
    exact notMem_empty a' ha'
  subst htop
  simp only [RibbonGraphB.upward] at h1 h2
  cases hb2 : b.2 <;> cases hd : D.graph.dir b.1 <;> cases top' <;> simp_all

end Diagram

end RibbonGraphB

namespace RibbonSkein

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {Bin : Set M}
  {X Y : Set (Σ x : M, TangentSpace I x × V)}

namespace RelativeGraph

/-- Two ribbon graphs with the same figure are equal. -/
@[ext]
theorem ext {T T' : RelativeGraph V o Bin X Y} (h : T.figure = T'.figure) : T = T' :=
  Subtype.ext h

/-- The figure of a ribbon graph with ends on the boundary is empty, without labelled points, or
it is drawn by a ribbon diagram of the cube and an embedding of a part of the slab. -/
theorem exists_drawing (T : RelativeGraph V o Bin X Y) :
    (T.figure = (∅, ∅) ∧ X = ∅ ∧ Y = ∅) ∨
      ∃ (A B : Boundary V) (D : Diagram A B) (N : Set (ℝ × ℝ × ℝ)) (ψ : ℝ × ℝ × ℝ → M),
        IsSlabEmbedding o Bin N ψ ∧ D.support ⊆ N ∧
          (∀ a ∈ A.pts, a.2.2.2 = true) ∧ (∀ b ∈ B.pts, b.2.2.2 = true) ∧
          X = A.imageWithin I ψ (N ∩ closedSlab) false ∧
          Y = B.imageWithin I ψ (N ∩ closedSlab) true ∧
          T.figure = Figure.imageWithin I ψ (N ∩ closedSlab) D.figure :=
  T.2

/-- A labelled point of the incoming part lies on the boundary, in `Bin`. -/
theorem fst_mem_of_mem_left (T : RelativeGraph V o Bin X Y)
    {z : Σ x : M, TangentSpace I x × V} (hz : z ∈ X) : z.1 ∈ I.boundary M ∩ Bin := by
  rcases T.exists_drawing with ⟨-, hX, -⟩ | ⟨A, B, D, N, ψ, hψ, hDN, -, -, hX, -, -⟩
  · rw [hX] at hz
    exact absurd hz (notMem_empty z)
  · rw [hX] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    have hp := D.end_mem_support false (a := a) ha
    exact (hψ.2.2.2.2.2 _ ⟨hDN hp, D.support_subset_closedSlab hp⟩).1.2 (by simp [level])

/-- A labelled point of the outgoing part lies on the boundary, outside `Bin`. -/
theorem fst_mem_of_mem_right (T : RelativeGraph V o Bin X Y)
    {z : Σ x : M, TangentSpace I x × V} (hz : z ∈ Y) : z.1 ∈ I.boundary M \ Bin := by
  rcases T.exists_drawing with ⟨-, -, hY⟩ | ⟨A, B, D, N, ψ, hψ, hDN, -, -, -, hY, -⟩
  · rw [hY] at hz
    exact absurd hz (notMem_empty z)
  · rw [hY] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    have hp := D.end_mem_support true (a := a) ha
    exact (hψ.2.2.2.2.2 _ ⟨hDN hp, D.support_subset_closedSlab hp⟩).2.2 (by simp [level])

/-- There are finitely many labelled points on the incoming part. -/
theorem finite_left (T : RelativeGraph V o Bin X Y) : X.Finite := by
  rcases T.exists_drawing with ⟨-, hX, -⟩ | ⟨A, B, D, N, ψ, -, -, -, -, hX, -, -⟩
  · rw [hX]
    exact finite_empty
  · rw [hX]
    exact A.finite.image _

/-- There are finitely many labelled points on the outgoing part. -/
theorem finite_right (T : RelativeGraph V o Bin X Y) : Y.Finite := by
  rcases T.exists_drawing with ⟨-, -, hY⟩ | ⟨A, B, D, N, ψ, -, -, -, -, -, hY, -⟩
  · rw [hY]
    exact finite_empty
  · rw [hY]
    exact B.finite.image _

/-- Every labelled point of the incoming part is a point of a ribbon of the graph, which has
the label as colour and the framing vector of the point as framing there. -/
theorem exists_mem_figure_of_mem_left (T : RelativeGraph V o Bin X Y)
    {z : Σ x : M, TangentSpace I x × V} (hz : z ∈ X) :
    ∃ τ : TangentSpace I z.1, (⟨z.1, τ, z.2.1, z.2.2⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × V) ∈ T.figure.1 := by
  rcases T.exists_drawing with ⟨-, hX, -⟩ | ⟨A, B, D, N, ψ, -, -, -, -, hX, -, hF⟩
  · rw [hX] at hz
    exact absurd hz (notMem_empty z)
  · rw [hX] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    obtain ⟨τ, hτ⟩ := D.exists_mem_figure_of_mem_pts false (a := a) ha
    rw [hF]
    exact ⟨_, mem_image_of_mem _ hτ⟩

/-- Every labelled point of the outgoing part is a point of a ribbon of the graph, which has
the label as colour and the framing vector of the point as framing there. -/
theorem exists_mem_figure_of_mem_right (T : RelativeGraph V o Bin X Y)
    {z : Σ x : M, TangentSpace I x × V} (hz : z ∈ Y) :
    ∃ τ : TangentSpace I z.1, (⟨z.1, τ, z.2.1, z.2.2⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × V) ∈ T.figure.1 := by
  rcases T.exists_drawing with ⟨-, -, hY⟩ | ⟨A, B, D, N, ψ, -, -, -, -, -, hY, hF⟩
  · rw [hY] at hz
    exact absurd hz (notMem_empty z)
  · rw [hY] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    obtain ⟨τ, hτ⟩ := D.exists_mem_figure_of_mem_pts true (a := a) ha
    rw [hF]
    exact ⟨_, mem_image_of_mem _ hτ⟩

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [IsManifold I ∞ M] in
/-- A labelled point over `y` is a labelled point over any point equal to `y`. -/
theorem exists_mem_of_eq {Z : Set (Σ x : M, TangentSpace I x × V)} {y x : M}
    {v : TangentSpace I y} {c : V} (h : (⟨y, v, c⟩ : Σ x : M, TangentSpace I x × V) ∈ Z)
    (hxy : y = x) : ∃ v' : TangentSpace I x, (⟨x, v', c⟩ : Σ x : M, TangentSpace I x × V) ∈ Z := by
  subst hxy
  exact ⟨v, h⟩

/-- Every point of a ribbon of the graph on the incoming part of the boundary is a labelled
point, whose label is the colour of the ribbon. -/
theorem exists_mem_left_of_mem_figure (T : RelativeGraph V o Bin X Y)
    {z : Σ x : M, TangentSpace I x × TangentSpace I x × V} (hz : z ∈ T.figure.1)
    (hx : z.1 ∈ I.boundary M ∩ Bin) :
    ∃ v : TangentSpace I z.1, (⟨z.1, v, z.2.2.2⟩ : Σ x : M, TangentSpace I x × V) ∈ X := by
  rcases T.exists_drawing with ⟨hF, -, -⟩ | ⟨A, B, D, N, ψ, hψ, hDN, -, -, hX, -, hF⟩
  · rw [hF] at hz
    exact absurd hz (notMem_empty z)
  · rw [hF] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := hz
    have hp := D.fst_mem_support_of_mem_figure hz₀
    have h0 : z₀.1.2.2 = level false :=
      ((hψ.2.2.2.2.2 _ ⟨hDN hp, D.support_subset_closedSlab hp⟩).1.1 hx).trans (by simp [level])
    obtain ⟨a, ha, hpa, hcol⟩ := D.exists_mem_pts_of_mem_figure false hz₀ h0
    have hmem : (⟨ψ (a.1.1, a.1.2, level false),
        mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (N ∩ closedSlab) (a.1.1, a.1.2, level false)
          (a.2.1.1, a.2.1.2, 0), a.2.2.1⟩ : Σ x : M, TangentSpace I x × V) ∈ X := by
      rw [hX]
      exact mem_image_of_mem _ ha
    rw [← hcol] at hmem
    exact exists_mem_of_eq hmem (congrArg ψ hpa.symm)

/-- Every point of a ribbon of the graph on the outgoing part of the boundary is a labelled
point, whose label is the colour of the ribbon. -/
theorem exists_mem_right_of_mem_figure (T : RelativeGraph V o Bin X Y)
    {z : Σ x : M, TangentSpace I x × TangentSpace I x × V} (hz : z ∈ T.figure.1)
    (hx : z.1 ∈ I.boundary M \ Bin) :
    ∃ v : TangentSpace I z.1, (⟨z.1, v, z.2.2.2⟩ : Σ x : M, TangentSpace I x × V) ∈ Y := by
  rcases T.exists_drawing with ⟨hF, -, -⟩ | ⟨A, B, D, N, ψ, hψ, hDN, -, -, -, hY, hF⟩
  · rw [hF] at hz
    exact absurd hz (notMem_empty z)
  · rw [hF] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := hz
    have hp := D.fst_mem_support_of_mem_figure hz₀
    have h0 : z₀.1.2.2 = level true :=
      ((hψ.2.2.2.2.2 _ ⟨hDN hp, D.support_subset_closedSlab hp⟩).2.1 hx).trans (by simp [level])
    obtain ⟨a, ha, hpa, hcol⟩ := D.exists_mem_pts_of_mem_figure true hz₀ h0
    have hmem : (⟨ψ (a.1.1, a.1.2, level true),
        mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (N ∩ closedSlab) (a.1.1, a.1.2, level true)
          (a.2.1.1, a.2.1.2, 0), a.2.2.1⟩ : Σ x : M, TangentSpace I x × V) ∈ Y := by
      rw [hY]
      exact mem_image_of_mem _ ha
    rw [← hcol] at hmem
    exact exists_mem_of_eq hmem (congrArg ψ hpa.symm)

/-- Two labelled points of the incoming part at the same point of the boundary are equal: a
point carries one framing and one label. -/
theorem eq_of_mem_left (T : RelativeGraph V o Bin X Y)
    {z z' : Σ x : M, TangentSpace I x × V} (hz : z ∈ X) (hz' : z' ∈ X) (h : z.1 = z'.1) :
    z = z' := by
  rcases T.exists_drawing with ⟨-, hX, -⟩ | ⟨A, B, D, N, ψ, hψ, hDN, -, -, hX, -, -⟩
  · rw [hX] at hz
    exact absurd hz (notMem_empty z)
  · rw [hX] at hz hz'
    obtain ⟨a, ha, rfl⟩ := hz
    obtain ⟨a', ha', rfl⟩ := hz'
    have hp := D.end_mem_support false (a := a) ha
    have hp' := D.end_mem_support false (a := a') ha'
    have h1 := hψ.2.2.1 ⟨hDN hp, D.support_subset_closedSlab hp⟩
      ⟨hDN hp', D.support_subset_closedSlab hp'⟩ h
    have hpos : a.1 = a'.1 :=
      Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) h1) (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h1)
    rw [A.position_injective a ha a' ha' hpos]

/-- A labelled point of the incoming part and a labelled point of the outgoing part are at
different points of the boundary. -/
theorem fst_ne_of_mem_left_of_mem_right (T : RelativeGraph V o Bin X Y)
    {z z' : Σ x : M, TangentSpace I x × V} (hz : z ∈ X) (hz' : z' ∈ Y) : z.1 ≠ z'.1 := fun h =>
  (T.fst_mem_of_mem_right hz').2 (h ▸ (T.fst_mem_of_mem_left hz).2)

omit [MonoidalCategory V] [RightRigidCategory V] [IsManifold I ∞ M] in
/-- The image of a figure in a manifold has no coupon exactly when the figure has none. -/
theorem _root_.RibbonGraphB.Figure.imageWithin_snd_eq_empty_iff (ψ : ℝ × ℝ × ℝ → M)
    (S : Set (ℝ × ℝ × ℝ)) (F : Figure V) :
    (Figure.imageWithin I ψ S F).2 = ∅ ↔ F.2 = ∅ := by
  constructor
  · intro h
    rw [eq_empty_iff_forall_notMem]
    intro w₀ hw₀
    have hmem : (ψ ∘ w₀.1, w₀.2) ∈ (Figure.imageWithin I ψ S F).2 :=
      ⟨w₀, hw₀, rfl, IsSameCoupon.refl _⟩
    rw [h] at hmem
    exact notMem_empty _ hmem
  · intro h
    rw [eq_empty_iff_forall_notMem]
    rintro w ⟨w₀, hw₀, -⟩
    rw [h] at hw₀
    exact notMem_empty _ hw₀

/-- In a manifold whose dimension is not three the only ribbon graph with ends on the boundary
is the empty one, which has no end: the differential of an embedding of a part of the slab is a
linear isomorphism of space onto a tangent space of the manifold. -/
theorem eq_empty_of_finrank_ne (h : Module.finrank ℝ E ≠ 3) (T : RelativeGraph V o Bin X Y) :
    T.figure = (∅, ∅) ∧ X = ∅ ∧ Y = ∅ := by
  rcases T.exists_drawing with h0 | ⟨A, B, D, N, ψ, hψ, hDN, -, -, hX, hY, hF⟩
  · exact h0
  · have hs : D.support = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => h ?_
      have hb := hψ.2.2.2.1 p ⟨hDN hp, D.support_subset_closedSlab hp⟩
      exact ((LinearEquiv.ofBijective (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (N ∩ closedSlab)
        p).toLinearMap hb).finrank_eq.symm.trans finrank_space)
    have hfig := D.support_eq_figure
    rw [hs] at hfig
    have h1 : D.figure.1 = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      have hmem : z.1 ∈ (∅ : Set (ℝ × ℝ × ℝ)) := by
        rw [hfig]
        exact Or.inl (mem_image_of_mem _ hz)
      exact hmem
    have h2 : D.figure.2 = ∅ := by
      refine eq_empty_of_forall_notMem fun w hw => ?_
      have hmem : w.1 ⟨(0, 0), ⟨le_refl _, zero_le_one⟩, ⟨le_refl _, zero_le_one⟩⟩ ∈
          (∅ : Set (ℝ × ℝ × ℝ)) := by
        rw [hfig]
        exact Or.inr (mem_iUnion₂.2 ⟨w, hw, mem_range_self _⟩)
      exact hmem
    have hA : A.pts = ∅ := eq_empty_of_forall_notMem fun a ha => by
      have := D.end_mem_support false (a := a) ha
      rw [hs] at this
      exact this
    have hB : B.pts = ∅ := eq_empty_of_forall_notMem fun b hb => by
      have := D.end_mem_support true (a := b) hb
      rw [hs] at this
      exact this
    refine ⟨?_, ?_, ?_⟩
    · rw [hF]
      refine Prod.ext ?_ ?_
      · show _ '' D.figure.1 = ∅
        rw [h1, image_empty]
      · refine eq_empty_of_forall_notMem ?_
        rintro w ⟨w₀, hw₀, -⟩
        rw [h2] at hw₀
        exact hw₀
    · rw [hX, Boundary.imageWithin, hA, image_empty]
    · rw [hY, Boundary.imageWithin, hB, image_empty]

/-- A ribbon graph without coupons and without ends on the outgoing part of the boundary has no
end on the incoming part: a ribbon that begins on the incoming part runs into the manifold, and
has to end at a coupon or on the outgoing part. -/
theorem left_eq_empty_of_no_coupons (T : RelativeGraph V o Bin X ∅) (h : T.figure.2 = ∅) :
    X = ∅ := by
  rcases T.exists_drawing with ⟨-, hX, -⟩ | ⟨A, B, D, N, ψ, -, -, hA, hB, hX, hY, hF⟩
  · exact hX
  · rw [hF, Figure.imageWithin_snd_eq_empty_iff] at h
    have hBe : B.pts = ∅ := image_eq_empty.1 hY.symm
    have hAe : A.pts = ∅ := D.pts_eq_empty_of_no_coupons h hA hB false hBe
    rw [hX, Boundary.imageWithin, hAe, image_empty]

/-- A ribbon graph without coupons and without ends on the incoming part of the boundary has no
end on the outgoing part: a ribbon that ends on the outgoing part runs out of the manifold, and
has to begin at a coupon or on the incoming part. -/
theorem right_eq_empty_of_no_coupons (T : RelativeGraph V o Bin ∅ Y) (h : T.figure.2 = ∅) :
    Y = ∅ := by
  rcases T.exists_drawing with ⟨-, -, hY⟩ | ⟨A, B, D, N, ψ, -, -, hA, hB, hX, hY, hF⟩
  · exact hY
  · rw [hF, Figure.imageWithin_snd_eq_empty_iff] at h
    have hAe : A.pts = ∅ := image_eq_empty.1 hX.symm
    have hBe : B.pts = ∅ := D.pts_eq_empty_of_no_coupons h hA hB true hAe
    rw [hY, Boundary.imageWithin, hBe, image_empty]

/-- There is no compatible ribbon graph when a labelled point of the incoming part does not lie
on the boundary in `Bin`. -/
theorem isEmpty_of_mem_left {z : Σ x : M, TangentSpace I x × V} (hz : z ∈ X)
    (h : z.1 ∉ I.boundary M ∩ Bin) : IsEmpty (RelativeGraph V o Bin X Y) :=
  ⟨fun T => h (T.fst_mem_of_mem_left hz)⟩

/-- There is no compatible ribbon graph when a labelled point of the outgoing part does not lie
on the boundary outside `Bin`. -/
theorem isEmpty_of_mem_right {z : Σ x : M, TangentSpace I x × V} (hz : z ∈ Y)
    (h : z.1 ∉ I.boundary M \ Bin) : IsEmpty (RelativeGraph V o Bin X Y) :=
  ⟨fun T => h (T.fst_mem_of_mem_right hz)⟩

/-- Ribbon graphs related by an ambient isotopy fixing the boundary are isotopic. -/
theorem IsAmbientIsotopy.isotopic {Φ : ℝ → M → M} {T T' : RelativeGraph V o Bin X Y}
    (h : IsAmbientIsotopy Φ T T') : Isotopic T T' :=
  Relation.EqvGen.rel _ _ (Or.inl ⟨Φ, h⟩)

/-- A deformation with fixed ends inside a drawing is given by a smooth family of diagrams,
inside the embedded part of the slab, whose ends are carried onto the two graphs. -/
theorem isDrawnIsotopy_iff {T T' : RelativeGraph V o Bin X Y} :
    IsDrawnIsotopy T T' ↔ ∃ (A B : Boundary V) (F : Diagram.Family A B (Icc (0 : ℝ) 1))
      (N : Set (ℝ × ℝ × ℝ)) (ψ : ℝ × ℝ × ℝ → M),
      IsSlabEmbedding o Bin N ψ ∧
        (∀ t (ht : t ∈ Icc (0 : ℝ) 1), (F.diagram t ht).support ⊆ N) ∧
        (∀ a ∈ A.pts, a.2.2.2 = true) ∧ (∀ b ∈ B.pts, b.2.2.2 = true) ∧
        X = A.imageWithin I ψ (N ∩ closedSlab) false ∧
        Y = B.imageWithin I ψ (N ∩ closedSlab) true ∧
        T.figure = Figure.imageWithin I ψ (N ∩ closedSlab)
          (F.diagram 0 (left_mem_Icc.2 zero_le_one)).figure ∧
        T'.figure = Figure.imageWithin I ψ (N ∩ closedSlab)
          (F.diagram 1 (right_mem_Icc.2 zero_le_one)).figure := by
  simp only [IsDrawnIsotopy, Diagram.isDeformationWithin_iff_exists_family]
  constructor
  · rintro ⟨A, B, E₀, E₁, N, ψ, hψ, ⟨F, hs, rfl, rfl⟩, h⟩
    exact ⟨A, B, F, N, ψ, hψ, hs, h⟩
  · rintro ⟨A, B, F, N, ψ, hψ, hs, h⟩
    exact ⟨A, B, _, _, N, ψ, hψ, ⟨F, hs, rfl, rfl⟩, h⟩

/-- Ribbon graphs related by a deformation with fixed ends inside one drawing are isotopic. -/
theorem IsDrawnIsotopy.isotopic {T T' : RelativeGraph V o Bin X Y} (h : IsDrawnIsotopy T T') :
    Isotopic T T' :=
  Relation.EqvGen.rel _ _ (Or.inr h)

/-- Every ribbon graph is isotopic to itself. -/
theorem Isotopic.refl (T : RelativeGraph V o Bin X Y) : Isotopic T T :=
  Relation.EqvGen.refl T

/-- Isotopy of ribbon graphs is symmetric. -/
theorem Isotopic.symm {T T' : RelativeGraph V o Bin X Y} (h : Isotopic T T') : Isotopic T' T :=
  Relation.EqvGen.symm _ _ h

/-- Isotopy of ribbon graphs is transitive. -/
theorem Isotopic.trans {T T' T'' : RelativeGraph V o Bin X Y} (h : Isotopic T T')
    (h' : Isotopic T' T'') : Isotopic T T'' :=
  Relation.EqvGen.trans _ _ _ h h'

/-- An ambient isotopy keeps the colours of the ribbons. -/
theorem IsAmbientIsotopy.colours_eq {Φ : ℝ → M → M} {T T' : RelativeGraph V o Bin X Y}
    (h : IsAmbientIsotopy Φ T T') :
    {c | ∃ z ∈ T'.figure.1, z.2.2.2 = c} = {c | ∃ z ∈ T.figure.1, z.2.2.2 = c} := by
  have h5 := congrArg Prod.fst h.2.2.2.2
  ext c
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [h5] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := hz
    exact ⟨z₀, hz₀, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨Φ 1 z.1, mfderiv I I (Φ 1) z.1 z.2.1, mfderiv I I (Φ 1) z.1 z.2.2.1, z.2.2.2⟩,
      ?_, rfl⟩
    rw [h5]
    exact mem_image_of_mem _ hz

/-- An ambient isotopy keeps the colours of the coupons. -/
theorem IsAmbientIsotopy.couponColours_eq {Φ : ℝ → M → M} {T T' : RelativeGraph V o Bin X Y}
    (h : IsAmbientIsotopy Φ T T') :
    {a | ∃ w ∈ T'.figure.2, w.2 = a} = {a | ∃ w ∈ T.figure.2, w.2 = a} := by
  have h5 := congrArg Prod.snd h.2.2.2.2
  ext a
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [h5] at hw
    obtain ⟨w₀, hw₀, rfl⟩ := hw
    exact ⟨w₀, hw₀, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(Φ 1 ∘ w.1, w.2), ?_, rfl⟩
    rw [h5]
    exact mem_image_of_mem _ hw

/-- A deformation inside a drawing keeps the colours of the ribbons. -/
theorem IsDrawnIsotopy.colours_eq {T T' : RelativeGraph V o Bin X Y} (h : IsDrawnIsotopy T T') :
    {c | ∃ z ∈ T.figure.1, z.2.2.2 = c} = {c | ∃ z ∈ T'.figure.1, z.2.2.2 = c} := by
  obtain ⟨A, B, F, N, ψ, -, -, -, -, -, -, h0, h1⟩ := isDrawnIsotopy_iff.1 h
  rw [h0, h1]
  ext c
  simp only [Figure.imageWithin, exists_mem_image, mem_ofPred_eq]
  change c ∈ Figure.colours _ ↔ c ∈ Figure.colours _
  rw [Diagram.colours_figure, Diagram.colours_figure]
  rfl

/-- A deformation inside a drawing keeps the colours of the coupons. -/
theorem IsDrawnIsotopy.couponColours_eq {T T' : RelativeGraph V o Bin X Y}
    (h : IsDrawnIsotopy T T') :
    {a | ∃ w ∈ T.figure.2, w.2 = a} = {a | ∃ w ∈ T'.figure.2, w.2 = a} := by
  obtain ⟨A, B, F, N, ψ, -, -, -, -, -, -, h0, h1⟩ := isDrawnIsotopy_iff.1 h
  rw [h0, h1]
  have key : ∀ (S : Set (ℝ × ℝ × ℝ)) (G : Figure V),
      {a | ∃ w ∈ (Figure.imageWithin I ψ S G).2, w.2 = a} = {a | ∃ w ∈ G.2, w.2 = a} := by
    intro S G
    ext a
    exact ⟨fun ⟨w, ⟨w₀, hw₀, hcol, _⟩, hw⟩ => ⟨w₀, hw₀, hcol.symm.trans hw⟩,
      fun ⟨w₀, hw₀, hw⟩ => ⟨(ψ ∘ w₀.1, a), ⟨w₀, hw₀, hw.symm, IsSameCoupon.refl _⟩, rfl⟩⟩
  rw [key, key, Diagram.couponColours_figure, Diagram.couponColours_figure]
  rfl

/-- Isotopic ribbon graphs have ribbons of the same colours. -/
theorem Isotopic.colours_eq {T T' : RelativeGraph V o Bin X Y} (h : Isotopic T T') :
    {c | ∃ z ∈ T.figure.1, z.2.2.2 = c} = {c | ∃ z ∈ T'.figure.1, z.2.2.2 = c} := by
  induction h with
  | rel a b h =>
    obtain ⟨Φ, hΦ⟩ | h := h
    · exact hΦ.colours_eq.symm
    · exact h.colours_eq
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- Isotopic ribbon graphs have coupons of the same colours. -/
theorem Isotopic.couponColours_eq {T T' : RelativeGraph V o Bin X Y} (h : Isotopic T T') :
    {a | ∃ w ∈ T.figure.2, w.2 = a} = {a | ∃ w ∈ T'.figure.2, w.2 = a} := by
  induction h with
  | rel a b h =>
    obtain ⟨Φ, hΦ⟩ | h := h
    · exact hΦ.couponColours_eq.symm
    · exact h.couponColours_eq
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- The constant family of identity maps is an ambient isotopy from a ribbon graph to itself. -/
theorem isAmbientIsotopy_id (T : RelativeGraph V o Bin X Y) :
    IsAmbientIsotopy (fun _ : ℝ => (id : M → M)) T T := by
  refine ⟨contMDiff_snd, fun _ => rfl, fun _ => ⟨Diffeomorph.refl I M ∞, rfl⟩, fun _ _ _ => rfl,
    Prod.ext ?_ ?_⟩
  · ext z
    simp only [mem_image]
    constructor
    · intro hz
      exact ⟨z, hz, by rw [mfderiv_id]; rfl⟩
    · rintro ⟨z', hz', rfl⟩
      have e : (⟨id z'.1, mfderiv I I id z'.1 z'.2.1, mfderiv I I id z'.1 z'.2.2.1,
          z'.2.2.2⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × V) = z' := by
        rw [mfderiv_id]
        rfl
      rw [e]
      exact hz'
  · ext w
    simp only [mem_image]
    constructor
    · intro hw
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w', hw', rfl⟩
      exact hw'

/-- Two ribbon graphs have the same isotopy class exactly when they are isotopic. -/
theorem Class.mk_eq_mk_iff {T T' : RelativeGraph V o Bin X Y} :
    Class.mk T = Class.mk T' ↔ Isotopic T T' :=
  Quotient.eq (r := isotopySetoid V o Bin X Y)

/-- Every isotopy class is the class of a ribbon graph. -/
theorem Class.mk_surjective :
    Function.Surjective (Class.mk : RelativeGraph V o Bin X Y → Class V o Bin X Y) :=
  Quotient.mk_surjective

end RelativeGraph

variable {k : Type*} [CommRing k] [BraidedCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V]
  {θ : 𝟭 V ≅ 𝟭 V}

namespace relativeSkeinModule

open RelativeGraph

/-- Isotopic ribbon graphs have the same class in the relative skein module. -/
theorem mk_eq_of_isotopic {T T' : RelativeGraph V o Bin X Y} (h : Isotopic T T') :
    mk k θ T = mk k θ T' := by
  unfold mk
  rw [Class.mk_eq_mk_iff.2 h]

/-- The quotient map from the free module on the isotopy classes of ribbon graphs with given ends
onto the relative skein module. -/
def toSkein (k : Type*) [CommRing k] [Linear k V] [MonoidalLinear k V] (θ : 𝟭 V ≅ 𝟭 V)
    (o : Manifold.Orientation I M) (Bin : Set M) (X Y : Set (Σ x : M, TangentSpace I x × V)) :
    (Class V o Bin X Y →₀ k) →ₗ[k] relativeSkeinModule k θ o Bin X Y :=
  (Submodule.span k (relativeRelations (k := k) θ o Bin X Y)).mkQ

/-- The quotient map sends the basis vector of the class of a graph to the class of the graph in
the relative skein module. -/
theorem toSkein_single (T : RelativeGraph V o Bin X Y) :
    toSkein k θ o Bin X Y (Finsupp.single (Class.mk T) 1) = mk k θ T :=
  rfl

/-- The quotient map onto the relative skein module is surjective. -/
theorem toSkein_surjective : Function.Surjective (toSkein k θ o Bin X Y) :=
  (Submodule.span k (relativeRelations (k := k) θ o Bin X Y)).mkQ_surjective

/-- The quotient map kills exactly the submodule generated by the skein relations. -/
theorem toSkein_eq_zero_iff {x : Class V o Bin X Y →₀ k} :
    toSkein k θ o Bin X Y x = 0 ↔
      x ∈ Submodule.span k (relativeRelations (k := k) θ o Bin X Y) :=
  Submodule.Quotient.mk_eq_zero _

/-- An instance of the skein relation in a cube holds in the relative skein module: the
combination of the classes of its graphs with its coefficients is zero. -/
theorem sum_smul_mk_eq_zero {n : ℕ} {c : Fin n → k} {T : Fin n → RelativeGraph V o Bin X Y}
    {β : ℝ × ℝ × ℝ → M} {P Q : FreeMonoidalCategory (V × Bool)} {D : Fin n → RibbonDiagramB V P Q}
    (h : IsCubeRelation θ o c (fun i => (T i).figure) β D) : ∑ i, c i • mk k θ (T i) = 0 := by
  have h1 : (∑ i, Finsupp.single (Class.mk (T i)) (c i) : Class V o Bin X Y →₀ k) ∈
      Submodule.span k (relativeRelations (k := k) θ o Bin X Y) :=
    Submodule.subset_span ⟨n, c, T, β, P, Q, D, h, rfl⟩
  rw [← toSkein_eq_zero_iff.2 h1, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← toSkein_single, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The classes of the ribbon graphs span the relative skein module. -/
theorem span_range_mk :
    Submodule.span k
      (range (mk k θ : RelativeGraph V o Bin X Y → relativeSkeinModule k θ o Bin X Y)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨f, rfl⟩ := toSkein_surjective x
  induction f using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add f g hf hg =>
    rw [map_add]
    exact Submodule.add_mem _ hf hg
  | single a b =>
    obtain ⟨T, rfl⟩ := Class.mk_surjective a
    have h : (Finsupp.single (Class.mk T) b : Class V o Bin X Y →₀ k) =
        b • Finsupp.single (Class.mk T) 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h, map_smul, toSkein_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, rfl⟩)

end relativeSkeinModule

/-- When `θ` is not a ribbon structure there are no skein relations between ribbon graphs with
ends on the boundary. -/
theorem relativeRelations_eq_empty_of_not_isRibbon (hθ : ¬ TensorCat.IsRibbon θ) :
    relativeRelations (k := k) θ o Bin X Y = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro x ⟨n, c, T, β, P, Q, D, h, -⟩
  exact hθ h.1

namespace relativeSkeinModule

open RelativeGraph

/-- When `θ` is not a ribbon structure the relative skein module is free on the isotopy classes
of the compatible ribbon graphs: the quotient map onto it is injective. -/
theorem toSkein_injective_of_not_isRibbon (hθ : ¬ TensorCat.IsRibbon θ) :
    Function.Injective (toSkein k θ o Bin X Y) := by
  intro x y hxy
  have h := toSkein_eq_zero_iff.1
    (show toSkein k θ o Bin X Y (x - y) = 0 by rw [map_sub, hxy, sub_self])
  rw [relativeRelations_eq_empty_of_not_isRibbon hθ, Submodule.span_empty, Submodule.mem_bot] at h
  exact sub_eq_zero.1 h

/-- When `θ` is not a ribbon structure the class of a ribbon graph is not zero, over a ring with
`1 ≠ 0`. -/
theorem mk_ne_zero_of_not_isRibbon [Nontrivial k] (hθ : ¬ TensorCat.IsRibbon θ)
    (T : RelativeGraph V o Bin X Y) : mk k θ T ≠ 0 := by
  intro h
  have h1 : toSkein k θ o Bin X Y (Finsupp.single (Class.mk T) 1) = toSkein k θ o Bin X Y 0 := by
    rw [toSkein_single, h, map_zero]
  have h2 := DFunLike.congr_fun (toSkein_injective_of_not_isRibbon hθ h1) (Class.mk T)
  rw [Finsupp.single_eq_same, Finsupp.zero_apply] at h2
  exact one_ne_zero h2

/-- Without compatible ribbon graphs the relative skein module is zero. -/
theorem subsingleton_of_isEmpty [IsEmpty (RelativeGraph V o Bin X Y)] :
    Subsingleton (relativeSkeinModule k θ o Bin X Y) := by
  refine ⟨fun x y => ?_⟩
  have h : ∀ z : relativeSkeinModule k θ o Bin X Y, z = 0 := by
    intro z
    have hz : z ∈ Submodule.span k
        (range (mk k θ : RelativeGraph V o Bin X Y → relativeSkeinModule k θ o Bin X Y)) := by
      rw [span_range_mk]
      exact Submodule.mem_top
    rw [range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hz
    exact hz
  rw [h x, h y]

end relativeSkeinModule

end RibbonSkein
