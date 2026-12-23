import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.GroundValue
import Canon.Lemmas.SSet.ArrowVertex
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.QuotientDetection
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothPoints.CommonRefinement
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.ProductBaseChange

/-!
# Pullback along the trivial torsor in one factor detects isomorphisms

As torsors are locally trivial, every point of the product of a prestack `W` with a classifying
stack is, over a faithfully flat map of algebras, the image of a point of `W × pt`.  So pullback
to `W × pt` detects zero sheaves, and being exact it detects isomorphisms.

## Main results

* `InfinityCat.reflectsIsomorphisms_of_isZero`: exact functors detecting zero detect isomorphisms.
* `DerivedGeometry.Prestack.reflectsIsomorphisms_pullback_prodMap_trivialTorsor`.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory InfinityFoundations

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat

/-- A functor of stable categories that preserves small colimits and detects zero objects detects
isomorphisms. -/
theorem reflectsIsomorphisms_of_isZero [UnivLE.{w, u}] {C D : SSet.{u}} [Quasicategory C]
    [Quasicategory D] {F : C ⟶ D} (hC : IsStableCategory C) (hD : IsStableCategory D)
    (hco : SSet.IsCocomplete.{w} C) (hF : SSet.PreservesSmallColimits.{w} F)
    (h : ∀ c, IsZero ((hoFunctor.map F).toFunctor.obj c) → IsZero c) :
    (hoFunctor.map F).toFunctor.ReflectsIsomorphisms := by
  obtain ⟨_, _, _, _, _, φ, -, hdC⟩ := exists_isTriangulated_hoFunctor C hC
  obtain ⟨_, _, _, _, _, ψ, -, hdD⟩ := exists_isTriangulated_hoFunctor D hD
  obtain ⟨_, _⟩ := exists_isTriangulated_of_preservesSmallColimits hF hD.exists_zero φ ψ
    hC.exists_zero (hasColimitsOfShape_of_isCocomplete hco fun _ => inferInstance) hdC hdD
  refine ⟨fun {X Y} f hf => ?_⟩
  obtain ⟨Z, g, h', hT⟩ := Pretriangulated.distinguished_cocone_triangle f
  let P := (hoFunctor.map F).toFunctor
  have hPT := P.map_distinguished _ hT
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1
    (h _ ((Triangle.isZero₃_iff_isIso₁ _ hPT).2 hf))

end SatakeTheory.RankOne.InfinityCat

namespace SatakeTheory.RankOne.SSet

/-- An edge of a pullback from edges with the same image. -/
theorem exists_pullback_edge_components {A B C : SSet.{u}} (f : A ⟶ C) (g : B ⟶ C)
    {v w : (pullback f g : SSet.{u}) _⦋0⦌}
    (a : Edge ((pullback.fst f g).app _ v) ((pullback.fst f g).app _ w))
    (b : Edge ((pullback.snd f g).app _ v) ((pullback.snd f g).app _ w))
    (h : f.app _ a.edge = g.app _ b.edge) :
    ∃ e : Edge v w, (pullback.fst f g).app _ e.edge = a.edge ∧
      (pullback.snd f g).app _ e.edge = b.edge := by
  let l : (Δ[1] : SSet.{u}) ⟶ pullback f g :=
    pullback.lift (SSet.yonedaEquiv.symm a.edge) (SSet.yonedaEquiv.symm b.edge) (by
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact h)
  have h₁ : (pullback.fst f g).app _ (SSet.yonedaEquiv l) = a.edge := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have h₂ : (pullback.snd f g).app _ (SSet.yonedaEquiv l) = b.edge := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  refine ⟨Edge.mk (SSet.yonedaEquiv l) ?_ ?_, h₁, h₂⟩
  · refine SSet.ArrowVertex.pullback_vertex_ext ?_ ?_
    · rw [δ_naturality_apply, h₁, a.src_eq]
    · rw [δ_naturality_apply, h₂, b.src_eq]
  · refine SSet.ArrowVertex.pullback_vertex_ext ?_ ?_
    · rw [δ_naturality_apply, h₁, a.tgt_eq]
    · rw [δ_naturality_apply, h₂, b.tgt_eq]

end SatakeTheory.RankOne.SSet

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

section Covering

variable {k : Type u} [CommRing k] [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj} {π : Prestack.point k ⟶ Z}

/-- Every point of a classifying stack is locally the trivial torsor. -/
theorem exists_covering_edge_point (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hη : IsUniversalMapTo IsDerivedStack η) (hπ : IsTrivialTorsorPoint k H η π)
    (x : Z.points _⦋0⦌) :
    ∃ (S : (Prestack.point k).points _⦋0⦌) (e : SSet.Edge x ((Hom.points π).app _ S)),
      animatedAlgebras.IsFaithfullyFlat (e.map Z.proj).edge := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration Z.proj := Z.property.innerFibration
  have : Quasicategory Z.points := quasicategory_of_innerFibration Z.proj
  obtain ⟨y, ε, hε, ⟨a⟩⟩ := exists_covering_edge_trivialTorsor hT hη x
  obtain ⟨j⟩ := hπ
  have hg : IsStronglyInitial ((toAnimated k).app _ (algebraVertex (groundSemifree k))) :=
    hT.isStronglyInitial_app (isStronglyInitial_groundSemifree k)
  obtain ⟨d₀⟩ := hg.nonempty_edge (Z.proj.app _ y)
  obtain ⟨b, -⟩ := InfinityCat.exists_compStruct j (d₀.map (Hom.points π))
  have he₀ : IsStronglyInitial (Z.proj.app _ (η.left.app _ (trivialTorsor k H))) := by
    refine Eq.mpr (congrArg IsStronglyInitial ?_) (isStronglyInitial_ofAlgebraFunctor_self hT)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌))
      (trivialTorsor k H)).trans
        (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  have hS : Z.proj.app _ ((Hom.points π).app _ (Z.proj.app _ y)) = Z.proj.app _ y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj π) (op ⦋0⦌)) _
  -- the trivial torsor and the local trivialisation are joined over the identity
  let i : SSet.Edge (Z.proj.app _ y) (Z.proj.app _ ((Hom.points π).app _ (Z.proj.app _ y))) :=
    (SSet.Edge.id (Z.proj.app _ y)).ofEq rfl hS.symm
  obtain ⟨s⟩ := he₀.nonempty_compStruct (a.map Z.proj) i (b.map Z.proj)
  obtain ⟨l, hl⟩ := Z.property.exists_edge_over_compStruct a b s rfl rfl
  obtain ⟨e, ⟨t⟩⟩ := InfinityCat.exists_compStruct ε l
  refine ⟨_, e, animatedAlgebras.IsFaithfullyFlat.comp (t.map Z.proj) hε.2
    (animatedAlgebras.isFaithfullyFlat_of_isInvertibleEdge _ ?_)⟩
  exact isInvertibleEdge_of_edge_eq (f := SSet.Edge.id (Z.proj.app _ y))
    ((rfl : _ = i.edge).trans hl.symm) (isInvertibleEdge_id _)

/-- **Every point of `W × Z` is locally one of `W × pt`.** -/
theorem exists_covering_point_prodMap (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hη : IsUniversalMapTo IsDerivedStack η) (hπ : IsTrivialTorsorPoint k H η π) {W : Prestack k}
    (z : (Prestack.prod W Z).points _⦋0⦌) :
    ∃ (c : (Prestack.prod W (Prestack.point k)).points _⦋0⦌)
      (e : SSet.Edge z ((Hom.points (Prestack.prod.map (𝟙 W) π)).app _ c)),
      animatedAlgebras.IsFaithfullyFlat (e.map (Prestack.prod W Z).proj).edge := by
  let w := (pullback.fst W.proj Z.proj).app _ z
  obtain ⟨S, e', he'⟩ := exists_covering_edge_point hT hη hπ ((pullback.snd W.proj Z.proj).app _ z)
  let n : SSet.Edge (W.proj.app _ w) (Z.proj.app _ ((Hom.points π).app _ S)) :=
    (e'.map Z.proj).ofEq (SSet.ArrowVertex.pullback_vertex_condition z).symm rfl
  obtain ⟨w', d, hw', hd⟩ := SSet.leftFibrations.exists_edge_lift (q := W.proj) W.property w n
  have hπS : Z.proj.app _ ((Hom.points π).app _ S) = S :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj π) (op ⦋0⦌)) S
  obtain ⟨c, hc₁, hc₂⟩ := SSet.exists_pullback_vertex W.proj (Prestack.point k).proj w' S
    (hw'.trans hπS)
  let v := (Hom.points (Prestack.prod.map (𝟙 W) π)).app _ c
  have hv₁ : (pullback.fst W.proj Z.proj).app _ v = w' :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg
      (fun m : Prestack.prod W (Prestack.point k) ⟶ W => Hom.points m)
        ((prod.map_fst (𝟙 W) π).trans (Category.comp_id _))) (op ⦋0⦌)) c).trans hc₁
  have hv₂ : (pullback.snd W.proj Z.proj).app _ v = (Hom.points π).app _ S :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg
      (fun m : Prestack.prod W (Prestack.point k) ⟶ Z => Hom.points m) (prod.map_snd (𝟙 W) π))
      (op ⦋0⦌)) c).trans
        ((rfl : _ = (Hom.points π).app (op ⦋0⦌)
          ((pullback.snd W.proj (Prestack.point k).proj).app _ c)).trans
          (congrArg ((Hom.points π).app (op ⦋0⦌)) hc₂))
  obtain ⟨e, -, he⟩ := SSet.exists_pullback_edge_components W.proj Z.proj (v := z) (w := v)
    (d.ofEq rfl hv₁.symm) (e'.ofEq rfl hv₂.symm) hd
  refine ⟨c, e, (congrArg animatedAlgebras.IsFaithfullyFlat ?_).mpr he'⟩
  exact congrArg (Z.proj.app (op ⦋1⦌)) he

end Covering

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj} {π : Prestack.point k ⟶ Z}

/-- **Pullback along the trivial torsor in one factor detects isomorphisms.** -/
theorem reflectsIsomorphisms_pullback_prodMap_trivialTorsor
    (hη : IsUniversalMapTo IsDerivedStack η) (hπ : IsTrivialTorsorPoint k H η π)
    (W : Prestack k) :
    (hoFunctor.map (underlyingPullback (Prestack.prod.map (𝟙 W) π))).toFunctor.ReflectsIsomorphisms
    := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hT := isEquivalence_toAnimated (k := k)
  have hdet := fun Y : Prestack k => (qcoh_stable_cocomplete
    (isCoCartesianFibration_moduleFamilyProj k) exists_isPresentable_moduleCategory
    (fun R => isStableCategory_moduleCategory R) exists_adjunction_baseChange Y).2.2
  have hS := fun Y : Prestack k => isStableCategory_qcoh Y
  have := fun Y : Prestack k => (hS Y).quasicategory
  refine InfinityCat.reflectsIsomorphisms_of_isZero.{u, u + 1} (hS _) (hS _) (isCocomplete_qcoh _)
    (preservesSmallColimits_underlyingPullback_field _) fun c hc => ?_
  obtain ⟨F, rfl⟩ := Truncated.HomotopyCategory.mk_surjective c
  have hvan := (isZero_hoObj_iff_forall_homologyVanishes (hS _) (hdet _) _).1 hc
  exact (isZero_hoObj_iff_forall_homologyVanishes (hS _) (hdet _) F).2 fun y n =>
    forall_homologyVanishes_of_covered hT (Prestack.prod.map (𝟙 W) π)
      (exists_covering_point_prodMap hT hη hπ) F (fun x a => hvan x n a) y

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
