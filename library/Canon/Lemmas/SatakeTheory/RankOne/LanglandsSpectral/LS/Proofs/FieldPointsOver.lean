import Canon.Lemmas.DerivedGeometry.CotangentSpacePoint
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.PointedLifts
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.OpenLocus.Proofs.FiniteType
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.Proofs.FieldPointsEquivalence

/-!
# Field points of local systems with their comparison of base points

A classifying family of bundles with connection over fields lies over discrete algebras, the
points over fields over constant simplicial algebras.  The equivalence of the two can be chosen
with a homotopy from the family that lies over a comparison of these two functors on all algebras,
so that at each bundle it gives an edge of points over the comparison edge of its field.

## Main definitions

* `LanglandsSpectral.IsComparedFieldPoints`: the family and the points with their comparison.

## Main results

* `LanglandsSpectral.exists_fieldPoints_over`.
* `LanglandsSpectral.fieldPoint_proj`: the points lie over the constant simplicial algebras.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  InfinityCat LanglandsStatement SatakeTheory.RankOne.LanglandsStatement
open InfinityCat.mappingFibration InfinityCat.LeftLocalization SSet.ArrowRetraction
open SSet (leftFibrations overFibreMap)
open DerivedGeometry.CotangentSpacePoint (pointVertex)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]

/-- The algebras over constant simplicial algebras. -/
abbrev constantPoints (k : Type u) [Field k] :
    (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶ animatedAlgebras k :=
  nerveMap (Functor.const SimplexCategoryᵒᵖ) ≫ animatedAlgebras.ofSimplicialAlgebraFunctor k

/-- The constant simplicial algebras of fields. -/
abbrev fieldConstants (k : Type u) [Field k] :
    (nerve (fieldAlgebras k).FullSubcategory : SSet.{u + 1}) ⟶ animatedAlgebras k :=
  nerveMap ((fieldAlgebras k).ι ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
    animatedAlgebras.ofSimplicialAlgebraFunctor k

/-- The points of a map to the points over fields lie over the constant simplicial algebras. -/
theorem fieldPoint_proj {BG : Prestack k}
    {e : (nerve (fieldBundles X H).FullSubcategory : SSet.{u + 1}) ⟶
      pullback (localSystems X BG).proj (fieldConstants k)}
    (he : e ≫ pullback.snd _ _ = nerveMap (toField X H))
    (A : (fieldBundles X H).FullSubcategory) :
    (localSystems X BG).proj.app _
        ((e ≫ pullback.fst _ _).app (op ⦋0⦌) (ComposableArrows.mk₀ A)) =
      CotangentSpacePoint.pointVertex A.1.toBunPoint.algebra := by
  have h : (e ≫ pullback.fst _ _) ≫ (localSystems X BG).proj =
      nerveMap (toField X H) ≫ fieldConstants k := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, he]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
    (ComposableArrows.mk₀ A)).trans ?_
  exact congrArg ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app _)
    (ComposableArrows.ext₀ rfl)

/-- **The end of a lift along an invertible transformation is an equivalence over the index**
when its start is a weak equivalence on every fibre. -/
theorem isEquivalenceOver_lift_end {A B : SSet.{u + 1}} [SSet.Quasicategory A]
    [SSet.Quasicategory B] {F : Over B} (hF : leftFibrations F.hom) {W : Over A}
    (hW : leftFibrations W.hom) (G : A ⊗ Δ[1] ⟶ B) (hG : IsInvertibleTransformation G)
    {w₀ w₁ : A ⟶ B} (hw₀ : SSet.ι₀ ≫ G = w₀) (hw₁ : SSet.ι₁ ≫ G = w₁)
    (L : W.left ⊗ Δ[1] ⟶ F.left) (hL : L ≫ F.hom = W.hom ▷ Δ[1] ≫ G) {g₀ : W.left ⟶ F.left}
    (hL₀ : SSet.ι₀ ≫ L = g₀) (h₀ : g₀ ≫ F.hom = W.hom ≫ w₀)
    (h₁ : (SSet.ι₁ ≫ L) ≫ F.hom = W.hom ≫ w₁)
    (hfib : ∀ b, HigherCat.IsWeakEquivalence
      (mapOver.fibrePushforward g₀ h₀ (rfl : w₀.app _ b = _))) :
    IsEquivalenceOver W.hom (pullback.snd F.hom w₁)
      (pullback.lift (SSet.ι₁ ≫ L) W.hom h₁) := by
  let P₁ : Over A := Over.mk (pullback.snd F.hom w₁)
  have hP₁ : leftFibrations P₁.hom :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback F.hom w₁) hF
  let e₁ : W ⟶ P₁ := Over.homMk (pullback.lift (SSet.ι₁ ≫ L) W.hom h₁) (pullback.lift_snd _ _ _)
  refine isEquivalenceOver_of_isWeakEquivalence_fibres hW hP₁ e₁ fun b => ?_
  have h := isWeakEquivalence_fibrePushforward_end hF G hG L hL hw₀ hw₁ hL₀ rfl h₀ h₁ b (hfib b)
  have hP : HigherCat.IsWeakEquivalence (mapOver.fibrePushforward (P := P₁) (F := F)
      (pullback.fst F.hom w₁) pullback.condition (rfl : w₁.app _ b = _)) := by
    have sq := (IsPullback.of_hasPullback P₁.hom (SSet.const (X := Δ[0]) b)).paste_horiz
      (IsPullback.of_hasPullback F.hom w₁)
    rw [SSet.const_comp] at sq
    have : IsIso (mapOver.fibrePushforward (P := P₁) (F := F)
        (pullback.fst F.hom w₁) pullback.condition (rfl : w₁.app _ b = _)) := by
      convert (inferInstance : IsIso sq.isoPullback.hom) using 1
      exact pullback.hom_ext ((pullback.lift_fst _ _ _).trans sq.isoPullback_hom_fst.symm)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    exact HigherCat.isWeakEquivalence_of_isIso _
  refine HigherCat.IsWeakEquivalence.of_comp_right hP
    ((congrArg HigherCat.IsWeakEquivalence ?_).mpr h)
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
    ((pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (pullback.fst _ _ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (pullback.lift_fst _ _ _).symm))))

/-- A family that is a weak equivalence over every field is one on the fibres over fields. -/
theorem isWeakEquivalence_fibrePushforward_fields {BG : Prestack k}
    (f : Over.mk (nerveMap (propertyAlgebras (fieldBundles X H)) ≫
      animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj)
    (hf : ∀ R : CommAlgCat.{u} k, IsField R → HigherCat.IsWeakEquivalence
      (familyAt (propertyAlgebras (fieldBundles X H)) R Functor.Fiber.fiberInclusion
        Functor.Fiber.fiberInclusion_comp_eq_const f))
    (h : f.left ≫ (localSystems X BG).proj = nerveMap (toField X H) ≫
      nerveMap (fieldAlgebras k).ι ≫ animatedAlgebras.ofAlgebraFunctor k)
    (b : (nerve (fieldAlgebras k).FullSubcategory : SSet.{u + 1}) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (mapOver.fibrePushforward
      (P := Over.mk (nerveMap (toField X H))) (F := (localSystems X BG).obj) f.left h
      (rfl :
        (nerveMap (fieldAlgebras k).ι ≫ animatedAlgebras.ofAlgebraFunctor k).app _ b = _)) := by
  obtain ⟨R, rfl⟩ := nerveEquiv.symm.surjective b
  obtain ⟨Φ, hΦ, hΦx⟩ := exists_fibreEquivalence (X := X) (H := H) R
  have h' := (HigherCat.isWeakEquivalence_nerveMap_of_isEquivalence Φ).comp (hf R.obj R.2)
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.isWeakEquivalence_of_isIso (nerveFiberToPullback (toField X H) R)) ?_
  refine (congrArg HigherCat.IsWeakEquivalence ?_).mpr h'
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
    ((pullback.lift_fst_assoc _ _ _ _).trans ?_))
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (nerveMap Φ ≫ ·) (pullback.lift_fst _ _ _))).symm
  exact (congrArg (fun Ψ => nerveMap Ψ ≫ f.left) hΦx.symm).trans
    (Category.assoc (nerveMap Φ) (nerveMap Functor.Fiber.fiberInclusion) f.left)

variable [CharZero k] [IsAlgClosed k]
  [Algebra.FiniteType k H]

/-- A classifying family over fields and the points over fields **with their comparison**: the
map of torsors is a weak equivalence over algebras and a homotopy from the family to the points
lies over a comparison of discrete and constant algebras. -/
structure IsComparedFieldPoints {BG : Prestack k}
    (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
    (f : Over.mk (nerveMap (propertyAlgebras (fieldBundles X H)) ≫
        animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj)
    (e : (nerve (fieldBundles X H).FullSubcategory : SSet.{u + 1}) ⟶
      pullback (localSystems X BG).proj (fieldConstants k)) : Prop where
  /-- The map of torsors is a weak equivalence over algebras. -/
  fibrewise : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
    (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
      (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
      (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
      ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
      ((SSet.const_comp _ _).trans (Category.id_comp _).symm))
  /-- The homotopy from the family to the points. -/
  comparison : ∃ (G : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k)
      (L : (nerve (fieldBundles X H).FullSubcategory : SSet.{u + 1}) ⊗ Δ[1] ⟶
        (localSystems X BG).points),
    SSet.ι₀ ≫ G = animatedAlgebras.ofAlgebraFunctor k ∧ SSet.ι₁ ≫ G = constantPoints k ∧
      IsInvertibleTransformation G ∧
      L ≫ (localSystems X BG).proj =
        nerveMap (propertyAlgebras (fieldBundles X H)) ▷ Δ[1] ≫ G ∧
      SSet.ι₀ ≫ L = f.left ∧ SSet.ι₁ ≫ L = e ≫ pullback.fst _ _

/-- **The points over fields are the bundles with connection, over a comparison of the base
points.** -/
theorem exists_fieldPoints_over {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η) :
    ∃ (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
      (ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left)
      (hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _))
      (f : Over.mk (nerveMap (propertyAlgebras (fieldBundles X H)) ≫
          animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj)
      (e : (nerve (fieldBundles X H).FullSubcategory : SSet.{u + 1}) ⟶
        pullback (localSystems X BG).proj (fieldConstants k)),
      (AreNaturallyEquivalentOver BG.obj.hom
          (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left ∧
        constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
          pullback.fst (schemeDeRham X).obj.hom (𝟙 _)) ∧
      IsEquivalenceOver (nerveMap (toField X H)) (pullback.snd _ _) e ∧
      IsComparedFieldPoints ψ f e ∧
      AreNaturallyEquivalent f.left (e ≫ pullback.fst _ _) ∧
      IsClassifyingFamily (propertyAlgebras (fieldBundles X H)) (ReductionPoint.forget X) ψ ρ hρ
        (LanglandsStatement.classicalPointsMap X) (propertyTorsors (fieldBundles X H)) f := by
  have hT := isEquivalence_toAnimated k
  have := animatedAlgebras.quasicategory k
  obtain ⟨ψ, hψη, hψ⟩ :=
    exists_torsorsMap_fibrewise hT hη (isInitialOver_torsorArrows_of_finiteType hη)
  obtain ⟨ρ, hρ, hρc⟩ := exists_transport (schemeDeRham X).property
  obtain ⟨f, hf, hfR⟩ :=
    exists_classifyingFamily_connectionTorsors (fieldBundles X H) ψ hψ ρ hρ hρc
  obtain ⟨G, hG₀, hG₁, hGi⟩ := areNaturallyEquivalent_ofAlgebraFunctor_const k
  let LS := localSystems X BG
  let r := nerveMap (propertyAlgebras (fieldBundles X H))
  have hq : leftFibrations LS.proj := LS.property
  have := hq.innerFibration
  have : SSet.Quasicategory (localSystems X BG).obj.left :=
    SSet.quasicategory_of_innerFibration LS.proj
  have hw : f.left ≫ LS.proj = r ≫ animatedAlgebras.ofAlgebraFunctor k := Over.w f
  let Z : SSet.{u + 1} := nerve (fieldBundles X H).FullSubcategory
  obtain ⟨L, hL, -, hL₀⟩ := hq.exists_homotopy_lift (⊥ : Z.Subcomplex).ι (r ▷ Δ[1] ≫ G)
    (fst _ _ ≫ (⊥ : Z.Subcomplex).ι ≫ f.left) f.left
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim)
    (by rw [SSet.ι₀_comp_assoc, hG₀, hw])
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2.elim)
  have hL₁ : (SSet.ι₁ ≫ L) ≫ LS.proj = nerveMap (toField X H) ≫ fieldConstants k := by
    rw [Category.assoc, hL, SSet.ι₁_comp_assoc, hG₁]
    rfl
  let e := pullback.lift (f := LS.proj) (g := fieldConstants k) (SSet.ι₁ ≫ L)
    (nerveMap (toField X H)) hL₁
  have hef : SSet.ι₁ ≫ L = e ≫ pullback.fst _ _ := (pullback.lift_fst _ _ _).symm
  have hGk : IsInvertibleTransformation (nerveMap (fieldAlgebras k).ι ▷ Δ[1] ≫ G) := fun a => by
    rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
    exact hGi _
  have hr : r = nerveMap (toField X H) ≫ nerveMap (fieldAlgebras k).ι := rfl
  have hLk : L ≫ LS.proj =
      nerveMap (toField X H) ▷ Δ[1] ≫ nerveMap (fieldAlgebras k).ι ▷ Δ[1] ≫ G := by
    rw [hL, hr, comp_whiskerRight, Category.assoc]
  have hwk : f.left ≫ LS.proj =
      nerveMap (toField X H) ≫ nerveMap (fieldAlgebras k).ι ≫
        animatedAlgebras.ofAlgebraFunctor k := by
    rw [hw, hr, Category.assoc]
  refine ⟨ψ, ρ, hρ, f, e,
    ⟨hψη, hρc⟩, ?_, ⟨hψ, G, L, hG₀, hG₁, hGi, hL, hL₀, hef⟩,
    ⟨L, hL₀, hef, fun x => (InfinityCat.isInvertibleEdge_iff_edge _).2
      (hq.isInvertibleEdge_of_map ?_)⟩, hf⟩
  · exact isEquivalenceOver_lift_end (A := nerve (fieldAlgebras k).FullSubcategory) hq
      (W := Over.mk (nerveMap (toField X H))) leftFibrations_toField
      (nerveMap (fieldAlgebras k).ι ▷ Δ[1] ≫ G) hGk
      (w₀ := nerveMap (fieldAlgebras k).ι ≫ animatedAlgebras.ofAlgebraFunctor k)
      (w₁ := fieldConstants k) (by rw [SSet.ι₀_comp_assoc, hG₀])
      (by rw [SSet.ι₁_comp_assoc, hG₁]; rfl) L hLk hL₀ hwk hL₁
      (isWeakEquivalence_fibrePushforward_fields f (fun R hR => hfR R fun A hA => by
        change IsField A.toBunPoint.algebra
        rw [hA]
        exact hR) hwk)
  · change (animatedAlgebras k).IsInvertibleEdge
      (LS.proj.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 _) ≫ L)))
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hL, ← Category.assoc, lift_whiskerRight,
      SSet.const_comp]
    exact (InfinityCat.isInvertibleEdge_iff_edge _).1 (hGi _)

end SatakeTheory.RankOne.LanglandsSpectral
