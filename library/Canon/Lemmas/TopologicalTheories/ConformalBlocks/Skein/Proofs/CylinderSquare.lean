/-
Cobordisms read through diffeomorphisms of their ends in a graph functor.
-/
import Canon.DGGPR.Proofs.StateSpace.Cylinder.Retarget
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Rays
import Canon.Lemmas.DefectTQFT.RT.MiddleRays

/-!
# Squares of cobordisms in a graph functor

Diffeomorphisms of the ends which carry orientations and framings up to positive factors carry a
graph of a bordism to one of the relabelled bordism, whatever the Lagrangian subspaces.  A
diffeomorphism of two cobordisms over such diffeomorphisms makes a square with weighted mapping
cylinders of the ends which commutes in every graph functor, when the gluings along its two ways
have one weight.

## Main results

* `FarTopology.ConformalBlocks.Skein.exists_carriedGraph`: the carried graph.
* `FarTopology.ConformalBlocks.Skein.map_square_of_diffeomorph`: the square.
-/

open AlgebraicTopology BordismB CategoryTheory DGGPR MonoidalCategory Set
open DefectTQFT.MappingCylinder
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FarTopology.ConformalBlocks.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R R' S S' : DecoratedSurface C}
  {f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ R'.surface.carrier}
  {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}

/-- A graph carried by diffeomorphisms of the ends which carry the marked points exactly. -/
theorem exists_carriedGraph_of_image_marks {W : BordismB R.surface S.surface}
    (G : CobordismGraph (S := R) (S' := S) W)
    (hf : R.surface.orientation.Preserves R'.surface.orientation f)
    (hg : S.surface.orientation.Preserves S'.surface.orientation g)
    (hfm : MarkedPoint.map f '' R.marks = R'.marks)
    (hgm : MarkedPoint.map g '' S.marks = S'.marks) :
    ∃ G' : CobordismGraph (S := R') (S' := S')
        ((W.relabelIn f.symm hf.diffeomorph_symm).relabelOut g hg),
      G'.figure = G.figure := by
  obtain ⟨LR, hLR, f', rfl⟩ := exists_surfaceIso_withLagrangian f hf hfm
  obtain ⟨LS, hLS, g', rfl⟩ := exists_surfaceIso_withLagrangian g hg hgm
  let M : DecoratedCobordism R S := ⟨W, G, 0⟩
  exact ⟨(((M.retarget LR hLR LS hLS 0).relabelIn f'.symm).relabelOut g').graph, rfl⟩

/-- A graph between surfaces whose marks span the rays of those of others is one between the
others, with the same figure. -/
theorem exists_graph_of_withMarks {T U : DecoratedSurface C} {m : Set (MarkedPoint C T.surface)}
    {n : Set (MarkedPoint C U.surface)} {hm : m.Finite} {hm' : InjOn MarkedPoint.pt m}
    {hn : n.Finite} {hn' : InjOn MarkedPoint.pt n} (r : SameRays m T.marks)
    (r' : SameRays n U.marks) {W : BordismB T.surface U.surface}
    (G : CobordismGraph (S := withMarks T m hm hm') (S' := withMarks U n hn hn') W) :
    ∃ G' : CobordismGraph (S := T) (S' := U) W, G'.figure = G.figure := by
  obtain ⟨G₁, hG₁⟩ : ∃ G₁ : CobordismGraph (S := T) (S' := withMarks U n hn hn') W,
      G₁.figure = G.figure :=
    ⟨(reframeIn (S := withMarks T m hm hm') (T := withMarks U n hn hn') ⟨W, G, 0⟩
        T.finite_marks T.injOn_pt r).graph,
      figure_reframeIn (S := withMarks T m hm hm') (T := withMarks U n hn hn') ⟨W, G, 0⟩
        T.finite_marks T.injOn_pt r⟩
  exact ⟨(reframeOut (S := T) (T := withMarks U n hn hn') ⟨W, G₁, 0⟩ U.finite_marks U.injOn_pt
      r').graph,
    (figure_reframeOut (S := T) (T := withMarks U n hn hn') ⟨W, G₁, 0⟩ U.finite_marks U.injOn_pt
      r').trans hG₁⟩

/-- **A graph carried by diffeomorphisms of the ends**: the same figure in the relabelled
bordism. -/
theorem exists_carriedGraph {W : BordismB R.surface S.surface}
    (G : CobordismGraph (S := R) (S' := S) W)
    (hf : R.surface.orientation.Preserves R'.surface.orientation f)
    (hg : S.surface.orientation.Preserves S'.surface.orientation g)
    (rf : SameRays (MarkedPoint.map f '' R.marks) R'.marks)
    (rg : SameRays (MarkedPoint.map g '' S.marks) S'.marks) :
    ∃ G' : CobordismGraph (S := R') (S' := S')
        ((W.relabelIn f.symm hf.diffeomorph_symm).relabelOut g hg),
      G'.figure = G.figure := by
  obtain ⟨G₁, hG₁⟩ := exists_carriedGraph_of_image_marks (R' := rayTarget R' f)
    (S' := rayTarget S' g) (f := f) (g := g) G hf hg rfl rfl
  obtain ⟨G₂, hG₂⟩ := exists_graph_of_withMarks rf rg G₁
  exact ⟨G₂, hG₂.trans hG₁⟩

/-- A diffeomorphism over diffeomorphisms of the ends which carry the marked points exactly, and
gluings with cylinders of one weight: the gluings are diffeomorphic. -/
theorem isDiffeomorphic_of_square {M : DecoratedCobordism R S} {M' : DecoratedCobordism R' S'}
    (hf : R.surface.orientation.Preserves R'.surface.orientation f)
    (hg : S.surface.orientation.Preserves S'.surface.orientation g)
    (hfm : MarkedPoint.map f '' R.marks = R'.marks)
    (hgm : MarkedPoint.map g '' S.marks = S'.marks)
    (ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier)
    (hψ : M.toBordismB.orientation.Preserves M'.toBordismB.orientation ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × R.surface.carrier, p.1.1 0 < ε →
      ψ (M.toBordismB.inCollar p) = M'.toBordismB.inCollar (p.1, f p.2))
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, p.1.1 0 < ε →
      ψ (M.toBordismB.outCollar p) = M'.toBordismB.outCollar (p.1, g p.2))
    (hfig : M.graph.figure.map ψ = M'.graph.figure)
    {A : DecoratedCobordism R R'} {B : DecoratedCobordism S S'}
    (hA : (reweight A 0).IsMappingCylinder f) (hB : (reweight B 0).IsMappingCylinder g)
    {X Y : DecoratedCobordism R S'} (hX : M.IsGluing B X) (hY : A.IsGluing M' Y)
    (hw : X.weight = Y.weight) : X.IsDiffeomorphic Y := by
  obtain ⟨LR, hLR, f', rfl⟩ := exists_surfaceIso_withLagrangian f hf hfm
  obtain ⟨LS, hLS, g', rfl⟩ := exists_surfaceIso_withLagrangian g hg hgm
  obtain ⟨nX, hX'⟩ :=
    hX.exists_retarget M.weight 0 LR hLR LS hLS S'.lagrangian S'.isLagrangian
  obtain ⟨nY, hY'⟩ := hY.exists_retarget 0 M'.weight LR hLR R'.lagrangian R'.isLagrangian
    S'.lagrangian S'.isLagrangian
  have h₁ := (DecoratedCobordism.IsMappingCylinder.gluing_right (g := g')
    (hB.retarget LS hLS S'.lagrangian S'.isLagrangian) hX').withWeight Y.weight
  have h₂ := (DecoratedCobordism.IsMappingCylinder.gluing_left (g := f')
    (hA.retarget LR hLR R'.lagrangian R'.isLagrangian) hY').withWeight Y.weight
  have h₃ : ({ (M.retarget LR hLR LS hLS M.weight).relabelOut g' with weight := Y.weight } :
      DecoratedCobordism (R.withLagrangian LR hLR) S').IsDiffeomorphic
      { (M'.retarget R'.lagrangian R'.isLagrangian S'.lagrangian S'.isLagrangian
        M'.weight).relabelIn f' with weight := Y.weight } := by
    obtain ⟨ε, hε, hout⟩ := hout
    exact ⟨ψ, ⟨hψ, hin, ε, hε, fun p hp => (hout (p.1, g'.toDiffeomorph.symm p.2) hp).trans
      (congrArg M'.toBordismB.outCollar
        (Prod.ext rfl (g'.toDiffeomorph.apply_symm_apply p.2)))⟩, hfig, rfl⟩
  obtain ⟨θ, hθ, hfigθ, -⟩ := (h₁.trans h₃).trans h₂.symm
  exact ⟨θ, hθ, hfigθ, hw⟩

/-- The same with framings carried up to positive factors. -/
theorem isDiffeomorphic_of_square_of_sameRays {M : DecoratedCobordism R S}
    {M' : DecoratedCobordism R' S'} {m : Set (MarkedPoint C R'.surface)}
    {n : Set (MarkedPoint C S'.surface)} (hm : m.Finite) (hm' : InjOn MarkedPoint.pt m)
    (hn : n.Finite) (hn' : InjOn MarkedPoint.pt n) (r : SameRays R'.marks m)
    (r' : SameRays S'.marks n) (hfm : MarkedPoint.map f '' R.marks = m)
    (hgm : MarkedPoint.map g '' S.marks = n)
    (hf : R.surface.orientation.Preserves R'.surface.orientation f)
    (hg : S.surface.orientation.Preserves S'.surface.orientation g)
    (ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier)
    (hψ : M.toBordismB.orientation.Preserves M'.toBordismB.orientation ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × R.surface.carrier, p.1.1 0 < ε →
      ψ (M.toBordismB.inCollar p) = M'.toBordismB.inCollar (p.1, f p.2))
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, p.1.1 0 < ε →
      ψ (M.toBordismB.outCollar p) = M'.toBordismB.outCollar (p.1, g p.2))
    (hfig : M.graph.figure.map ψ = M'.graph.figure)
    {A : DecoratedCobordism R R'} {B : DecoratedCobordism S S'}
    (hA : (reweight A 0).IsMappingCylinder f) (hB : (reweight B 0).IsMappingCylinder g)
    {X Y : DecoratedCobordism R S'} (hX : M.IsGluing B X) (hY : A.IsGluing M' Y)
    (hw : X.weight = Y.weight) : X.IsDiffeomorphic Y := by
  have hA₁ := isMappingCylinder_reframeOut (T := R') hm hm' r hA
  have hB₁ := isMappingCylinder_reframeOut (T := S') hn hn' r' hB
  have hX₁ := isGluing_reframeOut (T := S') hn hn' r' hX
  have hY₁ := isGluing_reframeOut (T := S') hn hn' r'
    (isGluing_reframe_middle (S := R') hm hm' r hY)
  obtain ⟨θ, hθ, hfigθ, -⟩ := isDiffeomorphic_of_square (R' := withMarks R' m hm hm')
    (S' := withMarks S' n hn hn') (M := M)
    (M' := reframeOut (T := S') (reframeIn (S := R') M' hm hm' r) hn hn' r')
    (A := reframeOut (T := R') A hm hm' r) (B := reframeOut (T := S') B hn hn' r')
    (X := reframeOut (T := S') X hn hn' r') (Y := reframeOut (T := S') Y hn hn' r')
    hf hg hfm hgm ψ hψ hin hout
    (hfig.trans ((figure_reframeOut (T := S') (reframeIn (S := R') M' hm hm' r) hn hn' r').trans
      (figure_reframeIn (S := R') M' hm hm' r)).symm) hA₁ hB₁ hX₁ hY₁ hw
  refine ⟨θ, hθ, ?_, hw⟩
  rw [← figure_reframeOut (T := S') X hn hn' r', ← figure_reframeOut (T := S') Y hn hn' r']
  exact hfigθ

variable {k : Type w} [Field k] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε)

include hZ

/-- **Squares.**  A diffeomorphism of cobordisms over diffeomorphisms of the ends which carry
framings up to positive factors makes the square with weighted cylinders commute, if the gluings
along the two ways round it have one weight. -/
theorem map_square_of_diffeomorph {M : DecoratedCobordism R S} {M' : DecoratedCobordism R' S'}
    (hf : R.surface.orientation.Preserves R'.surface.orientation f)
    (hg : S.surface.orientation.Preserves S'.surface.orientation g)
    (rf : SameRays (MarkedPoint.map f '' R.marks) R'.marks)
    (rg : SameRays (MarkedPoint.map g '' S.marks) S'.marks)
    (ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier)
    (hψ : M.toBordismB.orientation.Preserves M'.toBordismB.orientation ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × R.surface.carrier, p.1.1 0 < ε →
      ψ (M.toBordismB.inCollar p) = M'.toBordismB.inCollar (p.1, f p.2))
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, p.1.1 0 < ε →
      ψ (M.toBordismB.outCollar p) = M'.toBordismB.outCollar (p.1, g p.2))
    (hfig : M.graph.figure.map ψ = M'.graph.figure)
    {A : DecoratedCobordism R R'} {B : DecoratedCobordism S S'}
    (hA : (reweight A 0).IsMappingCylinder f) (hB : (reweight B 0).IsMappingCylinder g)
    (hweight : ∀ X Y : DecoratedCobordism R S', M.IsGluing B X → A.IsGluing M' Y →
      X.weight = Y.weight) :
    map A ≫ map M' = map M ≫ map B := by
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing M B
  obtain ⟨Y, hY⟩ := DecoratedCobordism.exists_isGluing A M'
  have hw : X.weight = Y.weight := hweight X Y hX hY
  rw [← hZ.map_comp A M' Y hY, ← hZ.map_comp M B X hX]
  refine (hZ.map_congr X Y ?_).symm
  exact isDiffeomorphic_of_square_of_sameRays (R' := R') (S' := S') (R.finite_marks.image _)
    (rayTarget R' f).injOn_pt (S.finite_marks.image _) (rayTarget S' g).injOn_pt rf.symm rg.symm
    rfl rfl hf hg ψ hψ hin hout hfig hA hB hX hY hw

end FarTopology.ConformalBlocks.Skein

end
