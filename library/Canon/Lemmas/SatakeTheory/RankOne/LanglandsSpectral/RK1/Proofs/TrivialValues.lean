import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.ModuliFamily
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.RigidifiedDiscretePoints.FibreSections

/-!
# Bundles whose value at the rational point is trivial

The classifying map of all bundles with connection, evaluated at a rational point `p` on a bundle
over `R`, gives the torsor of the bundle at `p`, carried to `R`.  So if this value is that of the
trivial torsor the bundle is trivialised at `p`.

## Main results

* `LanglandsSpectral.π₀_mk_eq_of_areNaturallyEquivalentOver`
* `LanglandsSpectral.exists_fiberHom_of_π₀_eq`
* `LanglandsSpectral.π₀_mk_trivialVertex_eq`
* `LanglandsSpectral.exists_trivialisation_of_value`
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  InfinityCat InfinityCat.mappingFibration SatakeTheory.RankOne.InfinityCat.mappingFibration
open LanglandsStatement SatakeTheory.RankOne.LanglandsStatement DeRhamCrystal HopfAlgebra
  HopfAlgebra.AffineTorsor
open SatakeTheory.RankOne.LanglandsStatement.PointedPoints (vertex)
open scoped TensorProduct

attribute [local instance] uliftCategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

/-- Equivalent points of a fibre lie in one component. -/
theorem π₀_mk_eq_of_areNaturallyEquivalentOver {B D : SSet.{u}} {q : D ⟶ B} {s : B _⦋0⦌}
    {x y : Δ[0] ⟶ pullback q (SSet.const (X := Δ[0]) s)}
    (h : AreNaturallyEquivalentOver q (x ≫ pullback.fst _ _) (y ≫ pullback.fst _ _)) :
    SSet.π₀.mk (SSet.yonedaEquiv x) = SSet.π₀.mk (SSet.yonedaEquiv y) := by
  let W : Over B := Over.mk (SSet.const (X := Δ[0]) s)
  have hw : ∀ z : Δ[0] ⟶ pullback q (SSet.const (X := Δ[0]) s),
      (z ≫ pullback.fst _ _) ≫ q = W.hom := fun z => by
    refine (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) pullback.condition).trans ?_)
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ SSet.const s)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _)))).trans (Category.id_comp _)
  let f : W ⟶ Over.mk q := Over.homMk (x ≫ pullback.fst _ _) (hw x)
  let g : W ⟶ Over.mk q := Over.homMk (y ≫ pullback.fst _ _) (hw y)
  let z : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) s) := pullback.lift (𝟙 _) (𝟙 _) rfl
  have key := congrFun (mapπ₀_overFibreMap_eq (f := f) (g := g) h s)
    (SSet.π₀.mk (SSet.yonedaEquiv z))
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp] at key
  have e : ∀ (m : W ⟶ Over.mk q) (x : Δ[0] ⟶ pullback q (SSet.const (X := Δ[0]) s)),
      m.left = x ≫ pullback.fst _ _ → z ≫ SSet.overFibreMap m s = x := fun m x hm =>
    pullback.hom_ext ((Category.assoc _ _ _).trans
      ((congrArg (z ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst_assoc _ _ _ _).trans ((Category.id_comp _).trans hm))))
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rwa [e f x rfl, e g y rfl] at key

/-- Points of one component of the fibre of a nerve are joined by a map over the identity. -/
theorem exists_fiberHom_of_π₀_eq {D I : Type u} [Category.{v} D] [Category.{v} I] (p : D ⥤ I)
    (i : I) [SSet.KanComplex (pullback (nerveMap p) (SSet.const (X := Δ[0]) (nerveEquiv.symm i)))]
    {x y : p.Fiber i}
    (h : SSet.π₀.mk ((nerveFiberToPullback p i).app (op ⦋0⦌) (nerveEquiv.symm x)) =
      SSet.π₀.mk ((nerveFiberToPullback p i).app (op ⦋0⦌) (nerveEquiv.symm y))) :
    Nonempty (x ⟶ y) := by
  obtain ⟨e⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ h
  have hinv : ∀ z : (nerve (p.Fiber i)) _⦋0⦌,
      (inv (nerveFiberToPullback p i)).app _ ((nerveFiberToPullback p i).app _ z) = z := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id (nerveFiberToPullback p i))
      (op ⦋0⦌)) z
  exact ⟨nerve.homEquiv ((e.map (inv (nerveFiberToPullback p i))).ofEq (hinv _) (hinv _))⟩

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ Z.obj}
  (e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj)

omit [CharZero k] in
/-- The trivial torsor over `R` and the value of the section have one class. -/
theorem π₀_mk_trivialVertex_eq
    (hψη : AreNaturallyEquivalentOver Z.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (he : e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k k))) = η.left.app (op ⦋0⦌) (trivialTorsor k H))
    (R : CommAlgCat.{u} k) :
    SSet.π₀.mk (SSet.yonedaEquiv (ProjectiveLine.trivialVertex H R ≫ torsorValue R ψ)) =
      SSet.π₀.mk (SSet.yonedaEquiv (sectionVertex R e)) := by
  refine π₀_mk_eq_of_areNaturallyEquivalentOver ?_
  have h := CatTransfer.areNaturallyEquivalentOver_comp_left
    (SSet.const (X := Δ[0]) (nerveEquiv.symm R))
    (areNaturallyEquivalentOver_trivialTorsors e hψη he)
  refine (congrArg₂ (AreNaturallyEquivalentOver Z.obj.hom) ?_ ?_).mp h
  · refine (SSet.const_comp _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ψ.left) (pullback.lift_fst _ _ _)).trans (SSet.const_comp _ _))))).symm)
    exact congrArg SSet.const (congrArg (ψ.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  · exact (SSet.const_comp _ _).trans (pullback.lift_fst _ _ _).symm

variable [IsAlgClosed k] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
  {ρ : SSet.ArrowRetraction.arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶
    (schemeDeRham X).obj.left}
  {hρ : ρ ≫ (schemeDeRham X).obj.hom =
    SSet.ArrowRetraction.arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}

/-- **A bundle whose value at the rational point is that of the section is trivialised there.** -/
theorem exists_trivialisation_of_value
    (hρc : SSet.ArrowRetraction.constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
      pullback.fst (schemeDeRham X).obj.hom (𝟙 _))
    (hψη : AreNaturallyEquivalentOver Z.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence (torsorValue A ψ))
    (he : e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k k))) = η.left.app (op ⦋0⦌) (trivialTorsor k H))
    {P : ObjectProperty (LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))}
    {f : Over.mk (nerveMap (propertyAlgebras P) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      (localSystems X Z).obj}
    (hf : IsClassifyingFamily (propertyAlgebras P) (ReductionPoint.forget X) ψ ρ hρ
      (LanglandsStatement.classicalPointsMap X) (propertyTorsors P) f) (A : P.FullSubcategory)
    (hA : AreNaturallyEquivalentOver Z.obj.hom
      (SSet.const (X := Δ[0]) (nerveEquiv.symm A) ≫
        (f ≫ evalSection (LanglandsStatement.pointSection p) Z.obj).left)
      (SSet.const (X := Δ[0]) (e.left.app (op ⦋0⦌) (vertex A.obj.toBunPoint.algebra)))) :
    ∃ E : (trivialTorsorsFunctor k H).obj A.obj.toBunPoint.algebra ⟶
        (connectionTorsors k H X).obj (A.obj, rationalPoint p),
      E.base = CommAlgCat.ofHom (groundInclusion A.obj.toBunPoint.algebra) := by
  have := animatedAlgebras.quasicategory k
  let R := A.obj.toBunPoint.algebra
  let r := rationalRestriction p A.obj
  let rid : (R ⊗[k] k) →ₐ[k] R := (Algebra.TensorProduct.rid k k R).toAlgHom
  let T : LocallyTrivialTorsor k H := ⟨R, r.torsor.baseChange rid,
    ((connectionTorsors k H X).obj (A.obj, rationalPoint p)).isLocallyTrivial.of_hom
      (r.torsor.baseChangeHom rid)⟩
  obtain ⟨t, -⟩ := ((r.torsor.baseChangeHom rid).existsUnique_extend
    (χ := groundInclusion R) (χ' := AlgHom.id k (R ⊗[k] k))
    (fun b => ((Algebra.TensorProduct.rid k k R).symm_apply_apply b).symm.trans
      (Algebra.TensorProduct.rid_symm_apply k k _)) (Hom.id r.torsor)).exists
  let C := ULift.{u + 1} (Discrete PUnit.{u + 1})
  let F : C ⥤ P.FullSubcategory := (Functor.const C).obj A
  have hC : ∀ {a b : C} (m m' : a ⟶ b), m = m' := fun m m' => by
    exact ULift.ext _ _ (Subsingleton.elim _ _)
  let G : C ⥤ LocallyTrivialTorsor k H := (Functor.const C).obj T
  let θ : G ⟶ Prod.sectL C (rationalPoint p) ⋙ (F.prod (𝟭 _) ⋙ propertyTorsors P) :=
    { app := fun _ => ⟨CommAlgCat.ofHom (groundInclusion R), t⟩
      naturality := fun a b m => by
        obtain rfl : a = b := ULift.ext _ _ (Discrete.ext rfl)
        obtain rfl := hC m (𝟙 a)
        exact (congrArg (· ≫ _) (G.map_id a)).trans ((Category.id_comp _).trans
          ((congrArg (_ ≫ ·) ((Prod.sectL C (rationalPoint p) ⋙ (F.prod (𝟭 _) ⋙
            propertyTorsors P)).map_id a)).trans (Category.comp_id _)).symm) }
  have key := areNaturallyEquivalentOver_evalSection_classifying ψ hρc
    (isClassifyingFamily_comp hf F) (LanglandsStatement.pointSection p) (rationalPoint p)
    (classicalPointsMap_rationalPoint X p) (G := G)
    (CategoryTheory.Functor.ext (fun _ => rfl) fun a b m => by
      obtain rfl : a = b := ULift.ext _ _ (Discrete.ext rfl)
      obtain rfl := hC m (𝟙 a)
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; simp
      exact ((eqToHom_trans _ _).trans (eqToHom_refl _ _)).symm) rfl θ
    (fun _ => HEq.rfl)
    fun _ => (CommAlgCat.isoMk (AlgEquiv.ofBijective _ (bijective_groundInclusion R))).isIso_hom
  -- at the one object
  let o : C := ⟨⟨⟨⟩⟩⟩
  have key₁ := CatTransfer.areNaturallyEquivalentOver_comp_left
    (SSet.const (X := Δ[0]) (nerveEquiv.symm o)) key
  have hq := Z.property.isCoCartesianFibration
  have h₁ : AreNaturallyEquivalentOver Z.obj.hom
      (SSet.const (X := Δ[0]) (ψ.left.app (op ⦋0⦌) (nerveEquiv.symm T)))
      (SSet.const (X := Δ[0]) (e.left.app (op ⦋0⦌) (vertex R))) := by
    refine CatTransfer.areNaturallyEquivalentOver_trans hq ?_ hA
    have e₁ : SSet.const (X := Δ[0]) (nerveEquiv.symm o) ≫
        ((restrictionMap (propertyAlgebras P) F ≫ f) ≫
          evalSection (LanglandsStatement.pointSection p) Z.obj).left =
        SSet.const (nerveEquiv.symm A) ≫ (f ≫
          evalSection (LanglandsStatement.pointSection p) Z.obj).left :=
      (congrArg (SSet.const (X := Δ[0]) (nerveEquiv.symm o) ≫ ·)
        (show _ = nerveMap F ≫ (f ≫ evalSection (LanglandsStatement.pointSection p) Z.obj).left from
          congrArg Over.Hom.left (Category.assoc _ _ _))).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
          ((SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl)))))
    have e₂ : SSet.const (X := Δ[0]) (nerveEquiv.symm o) ≫ nerveMap G ≫ ψ.left =
        SSet.const (ψ.left.app (op ⦋0⦌) (nerveEquiv.symm T)) :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ψ.left) (SSet.const_comp _ _)).trans
        ((SSet.const_comp _ _).trans (congrArg (fun z => SSet.const (ψ.left.app (op ⦋0⦌) z))
          (ComposableArrows.ext₀ rfl))))
    exact CatTransfer.areNaturallyEquivalentOver_symm hq
      ((congrArg₂ (AreNaturallyEquivalentOver Z.obj.hom) e₁ e₂).mp key₁)
  -- compare with the trivial torsor
  have hT := (ClassicalPrestack.torsors k H).leftFibrations_pointsProjection
  let iT : (LocallyTrivialTorsor.forget k H).Fiber R := Functor.Fiber.mk (a := T) rfl
  let i₀ : (LocallyTrivialTorsor.forget k H).Fiber R :=
    Functor.Fiber.mk (a := ProjectiveLine.trivialPoint H R) rfl
  let pt : (LocallyTrivialTorsor.forget k H).Fiber R → (Δ[0] ⟶ pullback
      (ClassicalPrestack.torsors k H).pointsProjection
      (SSet.const (X := Δ[0]) (nerveEquiv.symm R))) := fun i =>
    SSet.const (nerveEquiv.symm i) ≫ nerveFiberToPullback (LocallyTrivialTorsor.forget k H) R
  have hfst : ∀ i, (pt i ≫ torsorValue R ψ) ≫ pullback.fst _ _ =
      SSet.const (ψ.left.app (op ⦋0⦌) (nerveEquiv.symm i.1)) := fun i => by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ ψ.left) (pullback.lift_fst _ _ _))))).trans ?_
    exact (SSet.const_comp _ _).trans (congrArg (fun z => SSet.const (ψ.left.app (op ⦋0⦌) z))
      (ComposableArrows.ext₀ rfl))
  have h₂ : SSet.π₀.mk (SSet.yonedaEquiv (pt i₀ ≫ torsorValue R ψ)) =
      SSet.π₀.mk (SSet.yonedaEquiv (pt iT ≫ torsorValue R ψ)) := by
    have e₀ : pt i₀ = ProjectiveLine.trivialVertex H R := pullback.hom_ext
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((SSet.const_comp _ _).trans ((congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans
          (pullback.lift_fst _ _ _).symm))))
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine (congrArg (fun z => SSet.π₀.mk (SSet.yonedaEquiv (z ≫ torsorValue R ψ))) e₀).trans
      ((π₀_mk_trivialVertex_eq e hψη he R).trans ?_)
    refine (π₀_mk_eq_of_areNaturallyEquivalentOver ?_).symm
    rw [hfst iT, show sectionVertex R e ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _]
    exact h₁
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk] at h₂
  have := InfinityCat.kanComplex_fibre_of_leftFibration hT (nerveEquiv.symm R)
  have h₃ := (hψ R).bijective_mapπ₀.1 h₂
  have hpt : ∀ i, SSet.yonedaEquiv (pt i) =
      (nerveFiberToPullback (LocallyTrivialTorsor.forget k H) R).app (op ⦋0⦌)
        (nerveEquiv.symm i) := fun i => by
    rw [show pt i = _ from SSet.const_comp _ _, SSet.yonedaEquiv_const]
    rfl
  rw [hpt, hpt] at h₃
  have : SSet.KanComplex (pullback (nerveMap (LocallyTrivialTorsor.forget k H))
      (SSet.const (X := Δ[0]) (nerveEquiv.symm R))) := this
  obtain ⟨m⟩ := exists_fiberHom_of_π₀_eq (LocallyTrivialTorsor.forget k H) R h₃
  refine ⟨m.1 ≫ (⟨CommAlgCat.ofHom (groundInclusion R), t⟩ :
    T ⟶ (connectionTorsors k H X).obj (A.obj, rationalPoint p)), ?_⟩
  have := m.2
  change m.1.base ≫ CommAlgCat.ofHom (groundInclusion R) = _
  rw [show m.1.base = 𝟙 R from (IsHomLift.fac' (LocallyTrivialTorsor.forget k H) (𝟙 R) m.1).trans
    (by simp [i₀, iT]; rfl)]
  exact Category.id_comp _

end SatakeTheory.RankOne.LanglandsSpectral
