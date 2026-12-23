import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Subgroup.Cosets
import Canon.Lemmas.DerivedGeometry.CorepresentedPoints
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.UniversalMapUnique
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.BaseChange.DiscretePiZero
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.QuotientFibre.Framed

/-!
# The classifying stack of a subgroup fibred over that of the group

For a closed subgroup `G ⊂ G'` with `G'/G = Spec B`, a model of the classifying stack of `G` fibred
over a stack whose loops at the trivial torsor are `G'` has `Spec B` as its fibre over the trivial
torsor: the fibre has a strongly initial vertex over `B`, with an edge to each framed coset over
the map of algebras that gives the coset translated by the inverse frame.

## Main result

* `DerivedGeometry.exists_isStronglyInitial_cosetFibre`
-/

universe u

open CategoryTheory Limits Simplicial Opposite
open MonoidalCategory CartesianMonoidalCategory SSet InfinityCat SatakeTheory.RankOne.InfinityCat
  InfinityCat.LeftLocalization InfinityCat.mappingFibration

noncomputable section

namespace SatakeTheory.RankOne

/-- An edge followed by one over a degenerate edge gives one over the image of the first. -/
theorem InfinityCat.exists_edge_over_of_degenerate {X S : SSet.{u}} (q : X ⟶ S) [InnerFibration q]
    {x y z : X _⦋0⦌} (a : SSet.Edge x y) (b : SSet.Edge y z)
    (hb : q.app _ b.edge = S.σ 0 (q.app _ y)) :
    ∃ c : SSet.Edge x z, q.app _ c.edge = q.app _ a.edge := by
  obtain ⟨s, h₂, h₀, hs⟩ := exists_triangle_over q a.edge b.edge (a.tgt_eq.trans b.src_eq.symm)
    (S.σ 1 (q.app _ a.edge)) (δ_comp_σ_succ_apply (i := (1 : Fin 2)) (q.app _ a.edge)) (by
      refine (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl
        (q.app _ a.edge)).trans ((congrArg (S.σ 0) ?_).trans hb.symm)
      exact (δ_naturality_apply q 0 a.edge).symm.trans (congrArg (q.app _) a.tgt_eq))
  refine ⟨SSet.Edge.mk (X.δ 1 s) ?_ ?_, ?_⟩
  · exact ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl s).symm.trans
      (congrArg (X.δ 1) h₂)).trans a.src_eq
  · exact ((δ_comp_δ_self_apply (i := (0 : Fin 2)) s).symm.trans
      (congrArg (X.δ 0) h₀)).trans b.tgt_eq
  · change q.app _ (X.δ 1 s) = _
    rw [δ_naturality_apply, hs]
    exact δ_comp_σ_self_apply (i := (1 : Fin 2)) (q.app _ a.edge)

/-- The component edge of a transformation over the base lies over a degenerate edge. -/
theorem InfinityCat.app_componentEdge_eq {X C S : SSet.{u}} {q : X ⟶ S}
    {K : C ⊗ Δ[1] ⟶ X} {F F' : C ⟶ X} (K₀ : ι₀ ≫ K = F) (K₁ : ι₁ ≫ K = F')
    (hK : K ≫ q = fst C Δ[1] ≫ F ≫ q) (x : C _⦋0⦌) :
    q.app _ (InfinityCat.componentEdge K K₀ K₁ x).edge = S.σ 0 (q.app _ (F.app _ x)) :=
  (congrArg (q.app _) (component_eq_app_σ K x).symm).trans (app_component_eq hK x)

/-- A map over the base takes an edge over a degenerate edge to one. -/
theorem InfinityCat.app_map_edge_eq {S : SSet.{u}} {T F : Over S} (Φ : T ⟶ F) {a b : T.left _⦋0⦌}
    (e : SSet.Edge a b) (he : T.hom.app _ e.edge = S.σ 0 (T.hom.app _ a)) :
    F.hom.app _ (Φ.left.app _ e.edge) = S.σ 0 (F.hom.app _ (Φ.left.app _ a)) :=
  (congrArg (fun f : T.left ⟶ S => f.app (op ⦋1⦌) e.edge) (Over.w Φ)).trans (he.trans
    (congrArg (fun f : T.left ⟶ S => S.σ 0 (f.app (op ⦋0⦌) a)) (Over.w Φ)).symm)

end SatakeTheory.RankOne

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry

variable {k : Type u} [CommRing k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] (π : H' →ₐc[k] H) {S W : Over (animatedAlgebras k)}
  (η : classifyingPoints k H' ⟶ S)
  (η' : (ClassicalPrestack.quotient (cosetAction π)).animatedPoints ⟶ W) (φ : W ⟶ S)
  (hfac : η'.left ≫ φ.left = nerveMap (cosetAction π).torsorFunctor ≫ η.left)

/-- A morphism of quotient points over the identity of the algebra lies over a degenerate edge. -/
theorem animatedPoints_edgeMk {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {A : ActedFunctor G}
    (R : CommAlgCat.{u} k) (x y : A.space.obj R)
    (f : (⟨R, x⟩ : A.QuotientPoint) ⟶ ⟨R, y⟩) (hf : f.base = 𝟙 R) :
    (ClassicalPrestack.quotient A).animatedPoints.hom.app _ (nerve.edgeMk f).edge =
      (animatedAlgebras k).σ 0 ((ClassicalPrestack.quotient A).animatedPoints.hom.app _
        (ComposableArrows.mk₀ (⟨R, x⟩ : A.QuotientPoint))) := by
  have e : (nerveMap (ActedFunctor.QuotientPoint.forget A)).app (op ⦋1⦌) (nerve.edgeMk f).edge =
      (nerve (CommAlgCat.{u} k)).σ 0
        ((nerveMap (ActedFunctor.QuotientPoint.forget A)).app (op ⦋0⦌)
          (ComposableArrows.mk₀ (⟨R, x⟩ : A.QuotientPoint))) := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact hf.trans (by simp; rfl)
  exact (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌)) e).trans
    (σ_naturality_apply (animatedAlgebras.ofAlgebraFunctor k) 0 _)

/-- An edge to the point with the translated coset continues to the framed point over the same
edge of the base. -/
theorem exists_edge_framedFibreMap
    {q : pullback φ.left (sliceEnd (torsorVertex H' η)) ⟶ animatedAlgebras k}
    (hq : (framedFibreMap η η' φ hfac).left ≫ q =
      (ClassicalPrestack.quotient (cosetAction π).framed).animatedPoints.hom) [InnerFibration q]
    (t : (cosetAction π).QuotientPoint) (g : (affineGroupFunctor k H').obj t.base)
    {u : (pullback φ.left (sliceEnd (torsorVertex H' η))) _⦋0⦌}
    (a : SSet.Edge u ((quotientFibreMap η η' φ hfac).left.app _ (ComposableArrows.mk₀
      (⟨t.base, (cosetAction π).act t.base g⁻¹ t.point⟩ : (cosetAction π).space.Elements)))) :
    ∃ c : SSet.Edge u ((framedFibreMap η η' φ hfac).left.app _
        (ComposableArrows.mk₀ (⟨t.base, (t.point, g)⟩ : (cosetAction π).framed.QuotientPoint))),
      q.app _ c.edge = q.app _ a.edge := by
  let μ := nerve.edgeMk ((cosetAction π).framePoint t g)
  have hμ := animatedPoints_edgeMk t.base _ _ ((cosetAction π).framePoint t g) rfl
  exact exists_edge_over_of_degenerate q a
    ((μ.map (framedFibreMap η η' φ hfac).left).ofEq
      (framedFibreMap_unit η η' φ hfac ⟨t.base, (cosetAction π).act t.base g⁻¹ t.point⟩) rfl)
    ((app_map_edge_eq
      (Over.homMk (U := (ClassicalPrestack.quotient (cosetAction π).framed).animatedPoints)
        (V := Over.mk q) (framedFibreMap η η' φ hfac).left hq) μ hμ).trans
      (congrArg (fun z => (animatedAlgebras k).σ 0 (q.app _ z))
        (framedFibreMap_unit η η' φ hfac ⟨t.base, (cosetAction π).act t.base g⁻¹ t.point⟩)))

/-- **The fibre over the trivial torsor of the classifying stack of a subgroup is `Spec B`**, a
framed coset being the point of the coset translated by the inverse frame. -/
theorem exists_isStronglyInitial_cosetFibre (hS : IsDerivedStack S)
    (hη' : IsUniversalMapTo IsDerivedStack η') (hφ : leftFibrations φ.left)
    (hk : IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k))))
    (hM : ∀ V : Over (animatedAlgebras k), IsDerivedStack V →
      IsDerivedStack (relativeMaps (Over.mk (sliceEnd (torsorVertex H' η))) V))
    (hloop : ∀ R : TrivialTorsors k H', IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H' η)) (arrowTarget S.left) ≫ arrowSource S.left)
      ((torsorArrows η).app _ (universalPair R)))
    {B : CommAlgCat.{u} k} (ι : B →ₐ[k] H')
    (hfib : ∀ (R : CommAlgCat.{u} k) (g₁ g₂ : HopfAlgebra.Points k H' R),
      (g₁ : WithConv (H' →ₐ[k] R)).ofConv.comp ι = (g₂ : WithConv (H' →ₐ[k] R)).ofConv.comp ι ↔
        g₁⁻¹ * g₂ ∈ subgroupPoints π R)
    (hcover : ∀ (R : CommAlgCat.{u} k) (y : B ⟶ R), ∃ (R' : CommAlgCat.{u} k) (f : R ⟶ R')
      (g : HopfAlgebra.Points k H' R'), f.hom.toRingHom.Etale ∧ f.hom.toRingHom.FaithfullyFlat ∧
        (g : WithConv (H' →ₐ[k] R')).ofConv.comp ι = (y ≫ f).hom)
    (hconerve : ∀ F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k, IsEtaleConerve F →
      ∃ (A B : (animatedAlgebras k) _⦋0⦌) (f : SSet.Edge A B),
        animatedAlgebras.IsEtale f.edge ∧ animatedAlgebras.IsFaithfullyFlat f.edge ∧
          IsAugmentedCechConerve f (conerveDiagram F ≫ animatedAlgebras.ofAlgebraFunctor k))
    (hB : IsDerivedStack (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ B))).obj) :
    ∃ u : (pullback φ.left (sliceEnd (torsorVertex H' η))) _⦋0⦌, IsStronglyInitial u ∧
      (pullback.snd φ.left (sliceEnd (torsorVertex H' η)) ≫
          sliceEnd (torsorVertex H' η) ≫ S.hom).app _ u =
        (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ B) ∧
      ∀ (t : (cosetAction π).QuotientPoint) (g : (affineGroupFunctor k H').obj t.base),
        ∃ a : SSet.Edge u ((framedFibreMap η η' φ hfac).left.app _
            (ComposableArrows.mk₀ (⟨t.base, (t.point, g)⟩ : (cosetAction π).framed.QuotientPoint))),
          (pullback.snd φ.left (sliceEnd (torsorVertex H' η)) ≫
              sliceEnd (torsorVertex H' η) ≫ S.hom).app _ a.edge =
            (ofAlgebraEdge k
              (cosetBase π ι hfib t.base ((cosetAction π).act t.base g⁻¹ t.point))).edge := by
  have := animatedAlgebras.quasicategory k
  let X := ClassicalPrestack.ofFunctor (coyoneda.obj (op B))
  let o : X.obj := (coyoneda.obj (op B)).elementsMk B (𝟙 B)
  have ho : IsInitial o := IsInitial.ofUniqueHom
    (fun a ↦ CategoryOfElements.homMk _ a a.2 (Category.id_comp (obj := CommAlgCat.{u} k) a.2))
    fun a f ↦ CategoryOfElements.ext _ _ _
      ((Category.id_comp (obj := CommAlgCat.{u} k) f.val).symm.trans f.2)
  obtain ⟨ηB, hηB, hu⟩ := X.exists_isUniversalMapTo_spec ho IsDerivedStack hB
  let F := Over.mk (pullback.snd φ.left (sliceEnd (torsorVertex H' η)) ≫
    sliceEnd (torsorVertex H' η) ≫ S.hom)
  have hF := isUniversalMapTo_quotientFibreMap η φ hfac hS hη' hφ hk hM hloop
  obtain ⟨e, he, hcomp⟩ :=
    (isUniversalMapTo_cosetsToBase_comp π ι hfib hcover hconerve hu).exists_isEquivalenceOver hF
  have : InnerFibration F.hom := hF.1.innerFibration
  have : Quasicategory F.left := quasicategory_of_innerFibration F.hom
  let Sp := (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (X.p.obj o)))).obj
  have : InnerFibration Sp.hom := hu.1.innerFibration
  have : Quasicategory Sp.left := quasicategory_of_innerFibration Sp.hom
  let u₀ := e.left.app _ (Prestack.Spec.identityPoint
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ B)))
  refine ⟨u₀, he.isEquivalence.isStronglyInitial_app
    (AffineOpenPoints.isStronglyInitial_identityPoint _),
    ?_, fun t g => ?_⟩
  · exact (congrArg (fun f : Sp.left ⟶ animatedAlgebras k => f.app (op ⦋0⦌) _) (Over.w e)).trans
      (Prestack.Spec.proj_identityPoint _)
  -- the point with the identity frame
  let y : (cosetAction π).space.Elements :=
    ⟨t.base, (cosetAction π).act t.base g⁻¹ t.point⟩
  let c := (cosetsToBase π ι hfib).obj y
  let m : o ⟶ c := ho.to c
  have hm : m.1 = cosetBase π ι hfib t.base y.2 :=
    (Category.id_comp (obj := CommAlgCat.{u} k) m.1).symm.trans m.2
  let G := ηB ≫ e
  let a₁ : SSet.Edge u₀ (G.left.app _ (ComposableArrows.mk₀ c)) :=
    (((nerve.edgeMk m).map ηB.left).map e.left).ofEq (congrArg (e.left.app _) hηB) rfl
  have ha₁ : F.hom.app _ a₁.edge = (ofAlgebraEdge k (cosetBase π ι hfib t.base y.2)).edge := by
    rw [← hm]
    exact (congrArg (fun f : X.animatedPoints.left ⟶ animatedAlgebras k =>
        f.app (op ⦋1⦌) (nerve.edgeMk m).edge) (Over.w G)).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))
  -- to the points of the cosets
  obtain ⟨K, K₀, K₁, hK, -⟩ := hcomp.exists_invertibleTransformation
  obtain ⟨a₂, ha₂⟩ := exists_edge_over_of_degenerate F.hom a₁
    ((InfinityCat.componentEdge K K₀ K₁ (ComposableArrows.mk₀ y)).ofEq rfl rfl)
    (app_componentEdge_eq K₀ K₁ hK (ComposableArrows.mk₀ y))
  -- to the framed point
  obtain ⟨a₃, ha₃⟩ := exists_edge_framedFibreMap π η η' φ hfac (q := F.hom) (Over.w _) t g a₂
  exact ⟨a₃, ha₃.trans (ha₂.trans ha₁)⟩

end SatakeTheory.RankOne.DerivedGeometry
