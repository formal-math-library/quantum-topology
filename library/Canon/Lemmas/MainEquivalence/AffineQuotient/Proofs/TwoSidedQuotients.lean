import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.UniversalPushedFamily
import Canon.Lemmas.SatakeTheory.Unique.Proofs.CentralPullback
import Canon.MainEquivalence.AffineQuotient
import Canon.MainEquivalence.TwoSidedMap

/-!
# The two torsors on a quotient by two copies of a group

Let `G × G` act on an affine scheme `X` over a field, and let `Z` be the quotient stack.  Each
factor gives a torsor of `G` on `Z`, that is, a map from `Z` to the classifying stack `BG`.  A map
from `X` to `G` that takes `(g, h) x` to `g α(x) h⁻¹` is an isomorphism of the two torsors.  A
rational point of `X` that the diagonal fixes gives a map from `BG` to `Z`, on which the torsor of
the second factor is the universal one.

## Main definitions

* `MainEquivalence.twoSidedIso`: the isomorphism of the torsors on the quotient prestack.
* `MainEquivalence.fixedDiagonal`: the points of the quotient prestack at a point that the diagonal
  fixes.

## Main results

* `MainEquivalence.IsAffineQuotient.areNaturallyEquivalentOver_fst_snd`: the two torsors agree.
* `MainEquivalence.IsAffineQuotient.exists_diagonal_map`: the map from the classifying stack.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack FDComod HopfAlgebra InfinityCat
  SatakeTheory SatakeTheory.DerivedFoundations TensorProduct

namespace MainEquivalence

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R]
  [Algebra k R] {BG Z : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {c : AffineCoaction k (H ⊗[k] H) R}
  {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj}
  {f : Z ⟶ Prestack.prod BG BG}

/-- The isomorphism of the two torsors of the points of the quotient prestack. -/
def twoSidedIso {α : H →ₐ[k] R} (hα : IsTwoSidedMap c α) :
    (affineAction c).torsorFunctor ⋙ (classifyingFunctor (includeRightBialgHom k H H)).toFunctor ⟶
      (affineAction c).torsorFunctor ⋙
        (classifyingFunctor (includeLeftBialgHom k H H)).toFunctor where
  app x := ⟨𝟙 x.base, Points.ofAlgHom k H (x.point.hom.comp α), rfl⟩
  naturality x y γ := by
    have h := hα y.base γ.elem (x.point ≫ γ.base).hom
    have e : translate c.coact (algHom γ.elem) (x.point ≫ γ.base).hom = y.point.hom :=
      congrArg CommAlgCat.Hom.hom γ.act_map
    rw [e] at h
    refine ActedFunctor.QuotientPoint.Hom.ext
      ((Category.comp_id γ.base).trans (Category.id_comp γ.base).symm) ?_
    exact (congrArg (· * pointsPrecomp (includeRightBialgHom k H H) y.base γ.elem) h).trans
      (inv_mul_cancel_right _ _)

/-- The torsors that a homomorphism gives lie over the same algebras as the points. -/
theorem torsorFunctor_comp_forget (π : H →ₐc[k] H ⊗[k] H) :
    ((affineAction c).torsorFunctor ⋙ (classifyingFunctor π).toFunctor) ⋙
      ActedFunctor.QuotientPoint.forget _ = ActedFunctor.QuotientPoint.forget (affineAction c) :=
  rfl

/-- The isomorphism of the two torsors lies over the identity of the algebras. -/
theorem whiskerRight_twoSidedIso {α : H →ₐ[k] R} (hα : IsTwoSidedMap c α) :
    Functor.whiskerRight (twoSidedIso hα) (ActedFunctor.QuotientPoint.forget _) =
      eqToHom ((torsorFunctor_comp_forget _).trans (torsorFunctor_comp_forget _).symm) := by
  refine NatTrans.ext (funext fun x => ?_)
  rw [eqToHom_app]
  exact (eqToHom_refl x.base rfl).symm

/-- The map of the quotient, followed by a projection. -/
theorem IsAffineQuotient.comp_points_fst
    (h : IsAffineQuotient (productClassifyingMap η η) c ζ f) :
    (ζ ≫ (f ≫ Prestack.prod.fst BG BG).hom).left =
      nerveMap ((affineAction c).torsorFunctor ⋙
        (classifyingFunctor (includeLeftBialgHom k H H)).toFunctor) ≫ η.left := by
  have h₁ := congrArg (· ≫ Hom.points (Prestack.prod.fst BG BG)) h.comp_points
  refine ((Category.assoc _ _ _).symm.trans h₁).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (nerveMap _ ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans ?_
  exact (Category.assoc _ _ _).symm

/-- The map of the quotient, followed by the other projection. -/
theorem IsAffineQuotient.comp_points_snd
    (h : IsAffineQuotient (productClassifyingMap η η) c ζ f) :
    (ζ ≫ (f ≫ Prestack.prod.snd BG BG).hom).left =
      nerveMap ((affineAction c).torsorFunctor ⋙
        (classifyingFunctor (includeRightBialgHom k H H)).toFunctor) ≫ η.left := by
  have h₁ := congrArg (· ≫ Hom.points (Prestack.prod.snd BG BG)) h.comp_points
  refine ((Category.assoc _ _ _).symm.trans h₁).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (nerveMap _ ≫ ·) (Limits.pullback.lift_snd _ _ _)).trans ?_
  exact (Category.assoc _ _ _).symm

/-- **A map to the group that is equivariant from two sides identifies the two torsors.** -/
theorem IsAffineQuotient.areNaturallyEquivalentOver_fst_snd (hη : IsClassifyingStack k H η)
    (h : IsAffineQuotient (productClassifyingMap η η) c ζ f) {α : H →ₐ[k] R}
    (hα : IsTwoSidedMap c α) :
    AreNaturallyEquivalentOver BG.proj (Hom.points (f ≫ Prestack.prod.fst BG BG))
      (Hom.points (f ≫ Prestack.prod.snd BG BG)) := by
  have := animatedAlgebras.quasicategory k
  refine SSet.IsUniversalMapTo.areNaturallyEquivalentOver h.isUniversalMapTo BG.property hη.2.1
    (f := (f ≫ Prestack.prod.fst BG BG).hom) (f' := (f ≫ Prestack.prod.snd BG BG).hom) ?_
  rw [h.comp_points_fst, h.comp_points_snd]
  exact CatTransfer.areNaturallyEquivalentOver_symm
    (SSet.leftFibrations.isCoCartesianFibration BG.property)
    (LanglandsStatement.ProjectiveLine.areNaturallyEquivalentOver_of_natTrans
      (ActedFunctor.QuotientPoint.forget _) BG.property η (twoSidedIso hα)
        (torsorFunctor_comp_forget _) (torsorFunctor_comp_forget _) (whiskerRight_twoSidedIso hα))

/-- The diagonal of the group fixes the points over all algebras. -/
theorem IsDiagonalPoint.translate_eq {p : R →ₐ[k] k} (hp : IsDiagonalPoint c p)
    {S T : CommAlgCat.{u} k} (φ : S ⟶ T) (g : Points k H T) :
    translate c.coact (algHom (pointsPrecomp (Bialgebra.mulBialgHom k H) T g))
      (φ.hom.comp ((Algebra.ofId k S).comp p)) = (Algebra.ofId k T).comp p := by
  have e {S : Type u} [CommRing S] [Algebra k S] (φ : S →ₐ[k] T) :
      φ.comp ((Algebra.ofId k S).comp p) = (Algebra.ofId k T).comp p :=
    AlgHom.ext fun a => φ.commutes (p a)
  have e' : algHom (pointsPrecomp (Bialgebra.mulBialgHom k H) T g) =
      (algHom g).comp (Algebra.TensorProduct.lmul' k) := AlgHom.ext fun _ => rfl
  rw [e, e', ← e (algHom g), ← DerivedFoundations.comp_translate]
  exact congrArg (algHom g).comp hp

/-- The points that the diagonal fixes, over the trivial torsors. -/
def fixedDiagonal {p : R →ₐ[k] k} (hp : IsDiagonalPoint c p) :
    (ClassicalPrestack.classifying (affineGroupFunctor k H)).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.quotient (affineAction c)).toBasedCategory where
  obj T := ⟨T.base, CommAlgCat.ofHom ((Algebra.ofId k T.base).comp p)⟩
  map {_ T} g := ⟨g.base, pointsPrecomp (Bialgebra.mulBialgHom k H) T.base g.elem,
    CommAlgCat.hom_ext (hp.translate_eq g.base g.elem)⟩
  map_id T := ActedFunctor.QuotientPoint.Hom.ext rfl (map_one (pointsPrecomp _ T.base))
  map_comp {_ _ T} _ g := ActedFunctor.QuotientPoint.Hom.ext rfl
    (map_mul (pointsPrecomp _ T.base) g.elem _)
  w := rfl

/-- Both torsors of the points that the diagonal fixes are the given one. -/
theorem diagonalPoints_comp {p : R →ₐ[k] k} (hp : IsDiagonalPoint c p) :
    (fixedDiagonal hp).toFunctor ⋙ (affineAction c).torsorFunctor ⋙
      (classifyingFunctor (includeRightBialgHom k H H)).toFunctor = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ g => heq_of_eq <|
    ActedFunctor.QuotientPoint.Hom.ext rfl (algHom_injective (AlgHom.ext fun a =>
      congrArg (algHom g.elem) (one_mul a)))

/-- **A point that the diagonal fixes is a point of the quotient for each torsor.** -/
theorem IsAffineQuotient.exists_diagonal_map (hη : IsClassifyingStack k H η)
    (h : IsAffineQuotient (productClassifyingMap η η) c ζ f) {p : R →ₐ[k] k}
    (hp : IsDiagonalPoint c p) :
    ∃ δ : BG ⟶ Z, AreNaturallyEquivalentOver BG.proj
      (Hom.points (δ ≫ f ≫ Prestack.prod.snd BG BG)) (𝟙 BG.points) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨δ, hδ⟩ := (hη.2.2 Z.obj Z.property h.isUniversalMapTo.2.1
    ).exists_comp_areNaturallyEquivalentOver Z.property
      (ClassicalPrestack.animatedPointsMap (fixedDiagonal hp) ≫ ζ)
  refine ⟨ObjectProperty.homMk δ, ?_⟩
  refine SSet.IsUniversalMapTo.areNaturallyEquivalentOver hη BG.property hη.2.1
    (f := δ ≫ (f ≫ Prestack.prod.snd BG BG).hom) (f' := 𝟙 BG.obj) ?_
  have h₁ := InfinityCat.areNaturallyEquivalentOver_comp_overHom BG.property
    (f ≫ Prestack.prod.snd BG BG).hom hδ
  have h₂ : (ClassicalPrestack.animatedPointsMap (fixedDiagonal hp) ≫ ζ).left ≫
      (f ≫ Prestack.prod.snd BG BG).hom.left = (η ≫ 𝟙 BG.obj).left := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h.comp_points_snd).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ η.left) (congrArg nerveMap (diagonalPoints_comp hp))).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  rw [h₂] at h₁
  exact h₁

end MainEquivalence

end
