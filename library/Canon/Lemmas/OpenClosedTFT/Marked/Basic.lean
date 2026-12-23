/-
Surfaces with marked boundary circles and intervals.
-/
import Canon.Bordism.OpenClosed.Collared
import Canon.Lemmas.OpenClosedTFT.Smoothing.Surface
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.CircleExp

/-!
# Marked surfaces

A marked surface is a compact oriented surface with corners with collars of finitely many circles
and intervals in its boundary, all read as incoming, which contain all corners. An open-closed
cobordism with parametrised pieces of its two ends gives a marked surface: the incoming pieces
are read along the source and the outgoing pieces against the target.

## Main definitions

* `OpenClosedTFT.CurvePieces o γ α`: parametrisations of the pieces of an oriented one-manifold.
* `OpenClosedTFT.MarkedSurface γ α`: the marked surfaces.
* `OpenClosedTFT.MarkedSurface.ofBordism`: the marked surface of a cobordism.
* `OpenClosedTFT.MarkedSurface.openings`: the collars of its intervals as corner openings.
* `OpenClosedTFT.MarkedSurface.Equiv`: diffeomorphisms which respect the marks.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedTFT

/-- Parametrisations of the circles `γ` and the intervals `α` which make up an oriented
one-manifold: open embeddings which preserve orientation, do not meet and cover. -/
structure CurvePieces {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 1) X]
    [IsManifold (𝓡∂ 1) ∞ X] (o : Manifold.Orientation (𝓡∂ 1) X) (γ α : Type) where
  /-- The circle `c`. -/
  circle : γ → Manifold.OverHalfSpace 1 Circle → X
  /-- The interval `a`. -/
  interval : α → Icc (0 : ℝ) 1 → X
  isLocalDiffeomorph_circle : ∀ c, IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ (circle c)
  isLocalDiffeomorph_interval : ∀ a, IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ (interval a)
  injective_circle : ∀ c, Injective (circle c)
  injective_interval : ∀ a, Injective (interval a)
  preserves_circle : ∀ c,
    (Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation).Preserves o (circle c)
  preserves_interval : ∀ a, (Manifold.Orientation.icc 0 1).Preserves o (interval a)
  disjoint_circle : Pairwise fun c c' => Disjoint (range (circle c)) (range (circle c'))
  disjoint_interval : Pairwise fun a a' => Disjoint (range (interval a)) (range (interval a'))
  disjoint_circle_interval : ∀ c a, Disjoint (range (circle c)) (range (interval a))
  cover : ∀ x, (∃ c, x ∈ range (circle c)) ∨ ∃ a, x ∈ range (interval a)

/-- A compact oriented surface with corners with collars of the circles `γ` and the intervals `α`
in its boundary: local diffeomorphisms, injective, with pairwise disjoint ranges, preserving the
product orientation with the half line first; every corner is a corner of an interval collar. -/
structure MarkedSurface (γ α : Type) where
  /-- The points. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [chartedSpace :
    ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) carrier]
  [isManifold : IsManifold Manifold.quarterPlane ∞ carrier]
  /-- The orientation. -/
  orientation : Manifold.Orientation Manifold.quarterPlane carrier
  /-- The collar of the circle `c`. -/
  circleCollar : γ → EuclideanHalfSpace 1 × Manifold.OverHalfSpace 1 Circle → carrier
  /-- The collar of the interval `a`. -/
  intervalCollar : α → EuclideanHalfSpace 1 × Icc (0 : ℝ) 1 → carrier
  isLocalDiffeomorph_circleCollar : ∀ c,
    IsLocalDiffeomorph Manifold.quarterPlane Manifold.quarterPlane ∞ (circleCollar c)
  isLocalDiffeomorph_intervalCollar : ∀ a,
    IsLocalDiffeomorph Manifold.quarterPlane Manifold.quarterPlane ∞ (intervalCollar a)
  injective_circleCollar : ∀ c, Injective (circleCollar c)
  injective_intervalCollar : ∀ a, Injective (intervalCollar a)
  preserves_circleCollar : ∀ c,
    (BordismB.halfLine.prod (Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation)
      ).Preserves orientation (circleCollar c)
  preserves_intervalCollar : ∀ a,
    (BordismB.halfLine.prod (Manifold.Orientation.icc 0 1)).Preserves orientation (intervalCollar a)
  disjoint_circle : Pairwise fun c c' =>
    Disjoint (range (circleCollar c)) (range (circleCollar c'))
  disjoint_interval : Pairwise fun a a' =>
    Disjoint (range (intervalCollar a)) (range (intervalCollar a'))
  disjoint_circle_interval : ∀ c a,
    Disjoint (range (circleCollar c)) (range (intervalCollar a))
  corner_mem : ∀ w : carrier, Manifold.IsCornerPoint w →
    ∃ a, ∃ p ∈ stripCorners, intervalCollar a p = w

namespace MarkedSurface

variable {γ α : Type} (M : MarkedSurface γ α)

instance : TopologicalSpace M.carrier := M.topologicalSpace

instance : T2Space M.carrier := M.t2Space

instance : CompactSpace M.carrier := M.compactSpace

instance : ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) M.carrier :=
  M.chartedSpace

instance : IsManifold Manifold.quarterPlane ∞ M.carrier := M.isManifold

/-- The collars of the intervals contain all corners. -/
def openings : CornerOpenings M.carrier α where
  collar := M.intervalCollar
  isLocalDiffeomorph_collar := M.isLocalDiffeomorph_intervalCollar
  injective_collar := M.injective_intervalCollar
  disjoint_range := M.disjoint_interval
  exists_corner := M.corner_mem

/-- The marked circle `c`. -/
def circleEnd (c : γ) (z : Manifold.OverHalfSpace 1 Circle) : M.carrier :=
  M.circleCollar c (Manifold.halfLineMk 0, z)

/-- The marked interval `a`. -/
def intervalEnd (a : α) (s : Icc (0 : ℝ) 1) : M.carrier :=
  M.intervalCollar a (Manifold.halfLineMk 0, s)

/-- The free boundary: the boundary points outside the marked circles and the open marked
intervals. -/
def free : Set M.carrier :=
  Manifold.quarterPlane.boundary M.carrier \
    ((⋃ c, range (M.circleEnd c)) ∪ ⋃ a, M.intervalEnd a '' {s | (s : ℝ) ∈ Ioo (0 : ℝ) 1})

/-- Two marked surfaces are equivalent when an orientation-preserving diffeomorphism respects
all marks. -/
def Equiv (M M' : MarkedSurface γ α) : Prop :=
  ∃ ψ : M.carrier ≃ₘ^∞⟮Manifold.quarterPlane, Manifold.quarterPlane⟯ M'.carrier,
    M.orientation.Preserves M'.orientation ψ ∧
      (∀ c z, ψ (M.circleEnd c z) = M'.circleEnd c z) ∧
      ∀ a s, ψ (M.intervalEnd a s) = M'.intervalEnd a s

section OfBordism

variable {X Y : CompactOrientedCurve} {γ' α' : Type}

/-- An end point of a curve is an end point of one of its intervals. -/
theorem exists_interval_eq_of_mem_boundary {o : Manifold.Orientation (𝓡∂ 1) X.carrier}
    (P : CurvePieces o γ α) {x : X.carrier} (hx : x ∈ (𝓡∂ 1).boundary X.carrier) :
    ∃ a, ∃ s : Icc (0 : ℝ) 1, ((s : ℝ) = 0 ∨ (s : ℝ) = 1) ∧ P.interval a s = x := by
  rcases P.cover x with ⟨c, z, rfl⟩ | ⟨a, s, rfl⟩
  · have hz : z ∈ (𝓡∂ 1).boundary (Manifold.OverHalfSpace 1 Circle) :=
      ((P.isLocalDiffeomorph_circle c z).isBoundaryPoint_iff (by simp)).2 hx
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hz
    exact hz.elim
  · have hs : s ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) :=
      ((P.isLocalDiffeomorph_interval a s).isBoundaryPoint_iff (by simp)).2 hx
    rw [boundary_Icc] at hs
    rcases hs with h | h
    · exact ⟨a, s, Or.inl (by rw [h]; rfl), rfl⟩
    · exact ⟨a, s, Or.inr (by rw [h]; rfl), rfl⟩

/-- A collar read through a piece is a local diffeomorphism. -/
theorem isLocalDiffeomorph_piece {W N : Type} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) W] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 1) N] {c : EuclideanHalfSpace 1 × X.carrier → W}
    (hc : IsLocalDiffeomorph Manifold.quarterPlane Manifold.quarterPlane ∞ c) {f : N → X.carrier}
    (hf : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ f) :
    IsLocalDiffeomorph Manifold.quarterPlane Manifold.quarterPlane ∞ (c ∘ Prod.map id f) :=
  fun p => (IsLocalDiffeomorph.prodMap
    (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph hf p).comp _ _ (hc _)

/-- A collar read through an orientation-preserving piece preserves orientation. -/
theorem preserves_piece {W N : Type} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) W]
    [IsManifold Manifold.quarterPlane ∞ W] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 1) N] [IsManifold (𝓡∂ 1) ∞ N]
    {o : Manifold.Orientation Manifold.quarterPlane W}
    {oX : Manifold.Orientation (𝓡∂ 1) X.carrier} {oN : Manifold.Orientation (𝓡∂ 1) N}
    {c : EuclideanHalfSpace 1 × X.carrier → W}
    (hc : IsLocalDiffeomorph Manifold.quarterPlane Manifold.quarterPlane ∞ c)
    (hco : (BordismB.halfLine.prod oX).Preserves o c) {f : N → X.carrier}
    (hf : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ f) (hfo : oN.Preserves oX f) :
    (BordismB.halfLine.prod oN).Preserves o (c ∘ Prod.map id f) := fun p =>
  (hco _).comp
    (Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id BordismB.halfLine)
      hfo mdifferentiable_id (hf.mdifferentiable (by simp)) p)
    ((hc _).mdifferentiableAt (by simp))
    ((mdifferentiable_id.prodMap (hf.mdifferentiable (by simp))) p)

/-- The marked surface of a cobordism whose ends are cut into pieces, the incoming end along its
orientation and the outgoing end against it. -/
def ofBordism (W : OpenClosedBordism X Y) (P : CurvePieces X.orientation γ α)
    (Q : CurvePieces (-Y.orientation) γ' α') : MarkedSurface (γ ⊕ γ') (α ⊕ α') where
  carrier := W.carrier
  orientation := W.orientation
  circleCollar := Sum.elim (fun c => W.inCollar ∘ Prod.map id (P.circle c))
    fun c => W.outCollar ∘ Prod.map id (Q.circle c)
  intervalCollar := Sum.elim (fun a => W.inCollar ∘ Prod.map id (P.interval a))
    fun a => W.outCollar ∘ Prod.map id (Q.interval a)
  isLocalDiffeomorph_circleCollar := by
    rintro (c | c)
    · exact isLocalDiffeomorph_piece W.isLocalDiffeomorph_inCollar (P.isLocalDiffeomorph_circle c)
    · exact isLocalDiffeomorph_piece W.isLocalDiffeomorph_outCollar (Q.isLocalDiffeomorph_circle c)
  isLocalDiffeomorph_intervalCollar := by
    rintro (a | a)
    · exact isLocalDiffeomorph_piece W.isLocalDiffeomorph_inCollar (P.isLocalDiffeomorph_interval a)
    · exact isLocalDiffeomorph_piece W.isLocalDiffeomorph_outCollar
        (Q.isLocalDiffeomorph_interval a)
  injective_circleCollar := by
    rintro (c | c)
    · exact W.injective_inCollar.comp (injective_id.prodMap (P.injective_circle c))
    · exact W.injective_outCollar.comp (injective_id.prodMap (Q.injective_circle c))
  injective_intervalCollar := by
    rintro (a | a)
    · exact W.injective_inCollar.comp (injective_id.prodMap (P.injective_interval a))
    · exact W.injective_outCollar.comp (injective_id.prodMap (Q.injective_interval a))
  preserves_circleCollar := by
    rintro (c | c)
    · exact preserves_piece W.isLocalDiffeomorph_inCollar W.preserves_inCollar
        (P.isLocalDiffeomorph_circle c) (P.preserves_circle c)
    · refine preserves_piece W.isLocalDiffeomorph_outCollar ?_
        (Q.isLocalDiffeomorph_circle c) (Q.preserves_circle c)
      rw [Manifold.Orientation.prod_neg]
      exact Manifold.Orientation.neg_preserves_iff.2 W.reverses_outCollar
  preserves_intervalCollar := by
    rintro (a | a)
    · exact preserves_piece W.isLocalDiffeomorph_inCollar W.preserves_inCollar
        (P.isLocalDiffeomorph_interval a) (P.preserves_interval a)
    · refine preserves_piece W.isLocalDiffeomorph_outCollar ?_
        (Q.isLocalDiffeomorph_interval a) (Q.preserves_interval a)
      rw [Manifold.Orientation.prod_neg]
      exact Manifold.Orientation.neg_preserves_iff.2 W.reverses_outCollar
  disjoint_circle := by
    rintro (c | c) (c' | c') h
    · exact (disjoint_range_prodMap W.injective_inCollar
        (P.disjoint_circle fun e => h (congrArg _ e)))
    · exact W.disjoint_range.mono (range_comp_subset_range _ W.inCollar)
        (range_comp_subset_range _ W.outCollar)
    · exact W.disjoint_range.symm.mono (range_comp_subset_range _ W.outCollar)
        (range_comp_subset_range _ W.inCollar)
    · exact (disjoint_range_prodMap W.injective_outCollar
        (Q.disjoint_circle fun e => h (congrArg _ e)))
  disjoint_interval := by
    rintro (a | a) (a' | a') h
    · exact (disjoint_range_prodMap W.injective_inCollar
        (P.disjoint_interval fun e => h (congrArg _ e)))
    · exact W.disjoint_range.mono (range_comp_subset_range _ W.inCollar)
        (range_comp_subset_range _ W.outCollar)
    · exact W.disjoint_range.symm.mono (range_comp_subset_range _ W.outCollar)
        (range_comp_subset_range _ W.inCollar)
    · exact (disjoint_range_prodMap W.injective_outCollar
        (Q.disjoint_interval fun e => h (congrArg _ e)))
  disjoint_circle_interval := by
    rintro (c | c) (a | a)
    · exact disjoint_range_prodMap W.injective_inCollar (P.disjoint_circle_interval c a)
    · exact W.disjoint_range.mono (range_comp_subset_range _ W.inCollar)
        (range_comp_subset_range _ W.outCollar)
    · exact W.disjoint_range.symm.mono (range_comp_subset_range _ W.outCollar)
        (range_comp_subset_range _ W.inCollar)
    · exact disjoint_range_prodMap W.injective_outCollar (Q.disjoint_circle_interval c a)
  corner_mem := by
    intro w hw
    have key : ∀ s : Icc (0 : ℝ) 1, ((s : ℝ) = 0 ∨ (s : ℝ) = 1) →
        (Manifold.halfLineMk 0, s) ∈ stripCorners := by
      intro s hs
      have e : stripCoord (Manifold.halfLineMk 0, s) = ((s : ℝ) : ℂ) :=
        Complex.ext rfl (Manifold.halfLineCoord_mk_of_nonneg le_rfl)
      rcases hs with h | h
      · exact Or.inl (by rw [e, h]; simp)
      · exact Or.inr (by rw [e, h]; simp)
    rcases W.corner_mem w hw with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨a, s, hs, rfl⟩ := exists_interval_eq_of_mem_boundary P hx
      exact ⟨Sum.inl a, _, key s hs, W.inCollar_zero _⟩
    · obtain ⟨a, s, hs, rfl⟩ := exists_interval_eq_of_mem_boundary Q hy
      exact ⟨Sum.inr a, _, key s hs, W.outCollar_zero _⟩
where
  /-- Collars of disjoint pieces have disjoint ranges. -/
  disjoint_range_prodMap {S N N' W' : Type} {c : EuclideanHalfSpace 1 × S → W'}
      (hc : Injective c) {f : N → S} {g : N' → S} (h : Disjoint (range f) (range g)) :
      Disjoint (range (c ∘ Prod.map id f)) (range (c ∘ Prod.map id g)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact Set.disjoint_left.1 h ⟨p.2, rfl⟩ ⟨q.2, congrArg Prod.snd (hc hq)⟩

variable (W : OpenClosedBordism X Y) (P : CurvePieces X.orientation γ α)
  (Q : CurvePieces (-Y.orientation) γ' α')

/-- A marked circle of the incoming end is the incoming end read through its piece. -/
theorem circleEnd_ofBordism_inl (c : γ) (z : Manifold.OverHalfSpace 1 Circle) :
    (ofBordism W P Q).circleEnd (Sum.inl c) z = W.inEnd (P.circle c z) :=
  W.inCollar_zero _

/-- A marked circle of the outgoing end is the outgoing end read through its piece. -/
theorem circleEnd_ofBordism_inr (c : γ') (z : Manifold.OverHalfSpace 1 Circle) :
    (ofBordism W P Q).circleEnd (Sum.inr c) z = W.outEnd (Q.circle c z) :=
  W.outCollar_zero _

/-- A marked interval of the incoming end is the incoming end read through its piece. -/
theorem intervalEnd_ofBordism_inl (a : α) (s : Icc (0 : ℝ) 1) :
    (ofBordism W P Q).intervalEnd (Sum.inl a) s = W.inEnd (P.interval a s) :=
  W.inCollar_zero _

/-- A marked interval of the outgoing end is the outgoing end read through its piece. -/
theorem intervalEnd_ofBordism_inr (a : α') (s : Icc (0 : ℝ) 1) :
    (ofBordism W P Q).intervalEnd (Sum.inr a) s = W.outEnd (Q.interval a s) :=
  W.outCollar_zero _

end OfBordism

end MarkedSurface

end OpenClosedTFT
