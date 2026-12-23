import Canon.Lemmas.LanglandsStatement.RankOne.TensorMapExists
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.TimesGmFrames

/-!
# The classifying stack of the multiplicative group on algebras

The prestack of line bundles on affine schemes, with the trivial bundle as a point whose
automorphisms are the units and that every point receives Zariski locally, the tensor product,
and the evaluation of the Picard stack at a point.

## Main definitions

* `LanglandsSpectral.RK1.classifyingGm k`, with its point `trivialPointGm k`;
* `LanglandsSpectral.RK1.autTrivialPointGmEquiv`: the automorphisms of the point;
* `LanglandsSpectral.RK1.evaluationAt x`: the line bundle at a point.

## Main results

* `LanglandsSpectral.RK1.exists_smooth_reach_trivialPointGm`;
* `LanglandsSpectral.RK1.exists_tensorGm`.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry Opposite
  DerivedGeometry SatakeTheory.RankOne.DerivedGeometry ClassicalLanglands
open SatakeTheory.RankOne.LanglandsStatement.RankOne (exists_away_trivial gmSpec gmPointsEquiv
  functionUnitsEquiv gmPointsEquiv_map functionUnitsEquiv_map)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

variable (k : CommRingCat.{u})

/-- The groupoids of line bundles on the `Spec R`. -/
def classifyingGmPoints : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1} :=
  (algSpec k).rightOp.toPseudofunctor.comp (classifyingStackGm (Spec k))

/-- The values are groupoids. -/
theorem isGroupoid_classifyingGmPoints (R : LocallyDiscrete (CommAlgCat.{u} k)) :
    IsGroupoid ((classifyingGmPoints k).obj R) :=
  inferInstanceAs (IsGroupoid (Core _))

/-- The classifying stack of `𝔾ₘ` as a prestack on algebras. -/
def classifyingGm : ClassicalPrestack k :=
  ClassicalPrestack.ofPseudofunctor (classifyingGmPoints k) (isGroupoid_classifyingGmPoints k)

/-- The final scheme. -/
abbrev finalScheme : Over (Spec k) :=
  Over.mk (𝟙 (Spec k))

/-- The trivial line bundle on the final scheme. -/
def trivialBundleGm : (classifyingStackGm (Spec k)).obj ⟨op (finalScheme k)⟩ :=
  ⟨⟨_, (Scheme.LineBundle.trivial (Spec k)).2⟩⟩

/-- The prestack with one point over each algebra maps to that of the constant functor. -/
def baseToConst : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.ofFunctor
      ((CategoryTheory.Functor.const (CommAlgCat.{u} k)).obj PUnit.{u + 1})).toBasedCategory where
  toFunctor :=
    { obj R := ⟨R, PUnit.unit⟩
      map f := CategoryOfElements.homMk _ _ f rfl }
  w := rfl

/-- The trivial line bundles. -/
def trivialPointGm : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ
    (classifyingGm k).toBasedCategory :=
  (baseToConst k).comp (ClassicalPrestack.ofElementsMap
    (P := (CategoryTheory.Functor.const (CommAlgCat.{u} k)).obj PUnit.{u + 1}) (algSpec k).rightOp
    (classifyingStackGm (Spec k)) (isGroupoid_classifyingGmPoints k) (trivialBundleGm k)
    (fun p => Quiver.Hom.op (Over.homMk ((algSpec k).obj (op p.1)).hom (Category.comp_id _) :
      (algSpec k).obj (op p.1) ⟶ finalScheme k))
    fun φ => congrArg Quiver.Hom.op (Over.OverMorphism.ext (Over.w ((algSpec k).map φ.1.op))))

variable {k}

/-- The line bundle of a point of the classifying stack. -/
abbrev gmBundle (x : (classifyingGm k).obj) : ((algSpec k).obj (op x.base)).left.LineBundle :=
  x.fiber.of

/-- Isomorphic line bundles on the spectrum are joined by a morphism in the fibre. -/
theorem nonempty_hom_of_modules {R : CommAlgCat.{u} k} (a b : (classifyingGmPoints k).obj ⟨R⟩)
    {M N : ((algSpec k).obj (op R)).left.Modules} (e : M ≅ N) (hM : a.of.obj = M)
    (hN : b.of.obj = N) : Nonempty (a ⟶ b) := by
  subst hM hN
  exact ⟨⟨ObjectProperty.isoMk _ e⟩⟩

/-- **Every line bundle receives, Zariski locally, a morphism from the trivial one.** -/
theorem exists_smooth_reach_trivialPointGm (x : (classifyingGm k).obj)
    (p : PrimeSpectrum ((classifyingGm k).p.obj x)) :
    ∃ (R : (ClassicalPrestack.base k).obj) (b : (classifyingGm k).obj) (m : x ⟶ b),
      Nonempty ((trivialPointGm k).obj R ⟶ b) ∧
        ((classifyingGm k).p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap ((classifyingGm k).p.map m).hom.toRingHom) := by
  obtain ⟨t, ht, ⟨e⟩⟩ := exists_away_trivial (gmBundle x) (show PrimeSpectrum x.base from p)
  let S : CommAlgCat.{u} k := CommAlgCat.of k (Localization.Away t)
  let f : x.base ⟶ S := CommAlgCat.ofHom (IsScalarTower.toAlgHom k x.base (Localization.Away t))
  let b : (classifyingGm k).obj :=
    ⟨S, ((classifyingGmPoints k).map f.toLoc).toFunctor.obj x.fiber⟩
  let m : x ⟶ b := { base := f, fiber := 𝟙 _ }
  obtain ⟨φ⟩ : Nonempty (((trivialPointGm k).obj S).fiber ⟶ b.fiber) :=
    nonempty_hom_of_modules _ _ (Scheme.Modules.pullbackUnitIso _ ≪≫ e.symm) rfl rfl
  exact ⟨S, b, m, ⟨(Pseudofunctor.Grothendieck.fibreInclusion (classifyingGmPoints k) S).map φ⟩,
    (show (algebraMap x.base (Localization.Away t)).Smooth from
      RingHom.Smooth.holdsForLocalizationAway (Localization.Away t) t),
    (PrimeSpectrum.localization_away_comap_range (Localization.Away t) t).ge ht⟩

/-- The endomorphisms in the fibre of a point are the automorphisms of its line bundle. -/
def fibreEndEquivGm (x : (classifyingGm k).obj) :
    (x.fiber ⟶ x.fiber) ≃ ((gmBundle x).1 ≅ (gmBundle x).1) where
  toFun φ := (ObjectProperty.ι _).mapIso φ.iso
  invFun θ := ⟨ObjectProperty.isoMk _ θ⟩
  left_inv _ := CoreHom.ext rfl
  right_inv _ := Iso.ext rfl

/-- The automorphisms over an algebra of a point are those in the fibre. -/
def classifyingGmVerticalEquiv (x : (classifyingGm k).obj) :
    {g : x ⟶ x // (classifyingGm k).p.map g = 𝟙 _} ≃ (x.fiber ⟶ x.fiber) :=
  ClassicalPrestack.ofPseudofunctorVerticalEquiv (classifyingGmPoints k)
    (isGroupoid_classifyingGmPoints k) x

/-- **The automorphisms of the trivial line bundle on `Spec R` are the units of `R`.** -/
def autTrivialPointGmEquiv (R : (ClassicalPrestack.base k).obj) :
    {g : (trivialPointGm k).obj R ⟶ (trivialPointGm k).obj R //
        (classifyingGm k).p.map g = 𝟙 _} ≃
      ((Scheme.schemePoints k).obj (gmSpec k)).obj ((ClassicalPrestack.base k).p.obj R) :=
  (classifyingGmVerticalEquiv ((trivialPointGm k).obj R)).trans ((fibreEndEquivGm _).trans
    ((Scheme.Modules.trivialisationScalar
      (Scheme.Modules.pullbackUnitIso ((algSpec k).obj (op R)).hom)).trans
      ((functionUnitsEquiv R).trans (gmPointsEquiv R).symm)))

/-- The automorphisms of the line bundles of commuting endomorphisms in the fibres commute with
the comparison of the bundles. -/
theorem pullback_fibreEndEquivGm_comp {x y : (classifyingGm k).obj} (h : x ⟶ y)
    (φ : x.fiber ⟶ x.fiber) (ψ : y.fiber ⟶ y.fiber)
    (hc : h.fiber ≫ ψ = ((classifyingGmPoints k).map h.base.toLoc).toFunctor.map φ ≫ h.fiber) :
    (Scheme.Modules.pullback ((algSpec k).map h.base.op).left).map (fibreEndEquivGm x φ).hom ≫
        ((ObjectProperty.ι _).mapIso h.fiber.iso).hom =
      ((ObjectProperty.ι _).mapIso h.fiber.iso).hom ≫ (fibreEndEquivGm y ψ).hom :=
  (congrArg (fun t => t.iso.hom.hom) hc).symm

/-- The units of commuting automorphisms correspond. -/
theorem trivialisationScalar_fibreEndEquivGm {x y : (classifyingGm k).obj} (h : x ⟶ y)
    (φ : x.fiber ⟶ x.fiber) (ψ : y.fiber ⟶ y.fiber)
    (hc : h.fiber ≫ ψ = ((classifyingGmPoints k).map h.base.toLoc).toFunctor.map φ ≫ h.fiber)
    (e : (gmBundle x).1 ≅ SheafOfModules.unit _) (e' : (gmBundle y).1 ≅ SheafOfModules.unit _) :
    Scheme.Modules.trivialisationScalar e' (fibreEndEquivGm y ψ) =
      Units.map ((algSpec k).map h.base.op).left.appTop.hom.toMonoidHom
        (Scheme.Modules.trivialisationScalar e (fibreEndEquivGm x φ)) :=
  Scheme.Modules.trivialisationScalar_pullback _ e e' ((ObjectProperty.ι _).mapIso h.fiber.iso) _ _
    (pullback_fibreEndEquivGm_comp h φ ψ hc)

/-- **The units of the automorphisms are natural.** -/
theorem autTrivialPointGmEquiv_natural {R S : (ClassicalPrestack.base k).obj} (f : R ⟶ S)
    (g : (trivialPointGm k).obj R ⟶ (trivialPointGm k).obj R)
    (hg : (classifyingGm k).p.map g = 𝟙 _)
    (g' : (trivialPointGm k).obj S ⟶ (trivialPointGm k).obj S)
    (hg' : (classifyingGm k).p.map g' = 𝟙 _)
    (h : (trivialPointGm k).map f ≫ g' = g ≫ (trivialPointGm k).map f) :
    autTrivialPointGmEquiv S ⟨g', hg'⟩ = ((Scheme.schemePoints k).obj (gmSpec k)).map
      ((ClassicalPrestack.base k).p.map f) (autTrivialPointGmEquiv R ⟨g, hg⟩) := by
  have hc := ClassicalPrestack.ofPseudofunctorVerticalEquiv_comm (classifyingGmPoints k)
    (isGroupoid_classifyingGmPoints k) ((trivialPointGm k).map f) g hg g' hg' h
  have key := trivialisationScalar_fibreEndEquivGm ((trivialPointGm k).map f) _ _ hc
    (Scheme.Modules.pullbackUnitIso ((algSpec k).obj (op R)).hom)
    (Scheme.Modules.pullbackUnitIso ((algSpec k).obj (op S)).hom)
  apply (gmPointsEquiv S).injective
  refine (Equiv.apply_symm_apply _ _).trans (Eq.trans ?_ (gmPointsEquiv_map f _).symm)
  refine ((congrArg (functionUnitsEquiv S) key).trans (functionUnitsEquiv_map f _)).trans
    (congrArg _ ?_)
  exact ((gmPointsEquiv R).apply_symm_apply _).symm

variable (k) in
/-- **The tensor product of line bundles on affine schemes as a map of prestacks.** -/
theorem exists_tensorGm :
    ∃ μ : ((classifyingGm k).prod (classifyingGm k)).toBasedCategory ⥤ᵇ
        (classifyingGm k).toBasedCategory,
      ∀ P : ClassicalPrestack.FiberProductPoint (classifyingGm k).toFinal (classifyingGm k).toFinal,
        ∃ h : (P.snd : Pseudofunctor.Grothendieck (classifyingGmPoints k)).base =
            (P.fst : Pseudofunctor.Grothendieck (classifyingGmPoints k)).base,
          (μ.obj P : Pseudofunctor.Grothendieck (classifyingGmPoints k)) =
            ⟨(P.fst : Pseudofunctor.Grothendieck (classifyingGmPoints k)).base,
              LineBundleTensor.tensorFiber
                (P.fst : Pseudofunctor.Grothendieck (classifyingGmPoints k)).fiber
                (((classifyingGmPoints k).map (eqToHom h).toLoc).toFunctor.obj
                  (P.snd : Pseudofunctor.Grothendieck (classifyingGmPoints k)).fiber)⟩ :=
  LineBundleTensor.exists_tensorPrestackMap (Over.forget (Spec k)) (algSpec k).rightOp
    fun R => isGroupoid_classifyingGmPoints k R

/-- Evaluation of the Picard stack of `X` at a point `x`: the inverse image along `x`. -/
def evaluationAt {X : Over (Spec k)} (x : 𝟙_ (Over (Spec k)) ⟶ X) :
    (picardPrestack X).toBasedCategory ⥤ᵇ (classifyingGm k).toBasedCategory :=
  ClassicalPrestack.ofPseudofunctorMap
    (Pseudofunctor.StrongTrans.compLeft (algSpec k).rightOp.toPseudofunctor
      (lineBundleStackPullback (sectionAlongTrans x)))

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
