import Canon.Lemmas.CategoryTheory.Monoidal.StrictBaseChange
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.AssemblySteps
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.CrystalRules
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.LocalCovectors

/-!
# Projections that see isolated covectors

A smooth proper scheme is a covector factor if the projection from its product with any smooth
scheme sees isolated covectors. Products of covector factors are covector factors, and it is enough
to look at products with affine schemes that have coordinates.

## Main definition

* `SatakeTheory.CoarseFunctor.Joint.IsCovectorFactor`

## Main results

* `SatakeTheory.CoarseFunctor.Joint.IsCovectorFactor.of_affine`: affine schemes are enough.
* `SatakeTheory.CoarseFunctor.Joint.IsCovectorFactor.prod`: products.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

omit [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
/-- Inverse images along isomorphisms are equivalences. -/
theorem isEquivalence_inverse {F F' : CommAlgCat.{u} k ⥤ Type u} (f : F ⟶ F') [IsIso f] :
    (inverse f).IsEquivalence := by
  have h (G : CommAlgCat.{u} k ⥤ Type u) : inverse (𝟙 G) = 𝟭 _ :=
    (congrArg Prestack.sheafPullback ((functorDeRham k).map_id G)).trans
      (Prestack.sheafPullback_id _)
  exact (CategoryTheory.Equivalence.mk (inverse f) (inverse (inv f))
    (eqToIso (by rw [← inverse_comp, IsIso.inv_hom_id, h]))
    (eqToIso (by rw [← inverse_comp, IsIso.hom_inv_id, h]))).isEquivalence_functor

/-- **Isomorphisms see isolated covectors.** -/
theorem SeesIsolatedCovectors.of_isIso {X Y : Over (Spec (CommRingCat.of k))} (e : X ⟶ Y) [IsIso e]
    [Smooth Y.hom] [IsSeparated Y.hom] : SeesIsolatedCovectors (pointsMap e) := by
  intro A _ _ _ G N η α β hη hαβ K _ _ _ χ y ξ hξ
  have hK : IsField (CommAlgCat.of k K) := Field.toIsField K
  have : IsIso e.left := inferInstanceAs (IsIso ((Over.forget _).map e))
  have : IsSeparated X.hom := by
    rw [← Over.w e]
    infer_instance
  have := isEquivalence_inverse (pointsMap e)
  have := hη.isIso
  have h (x : ((Scheme.schemePoints (CommRingCat.of k)).obj X).obj (CommAlgCat.of k K))
      (hx : (pointsMap e).app _ x = y) := (isCharacteristic_iff_of_iso
        (x := (⟨_, x⟩ : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements)) (χ := χ)
        (β := ((inverse (pointsMap e)).mapEndAlgHom N).comp β) (ξ := ξ.comap (pointsMap e) hx)
        (asIso η) hαβ).trans (isCharacteristic_comap_iff_of_smooth hK χ e β hx ξ)
  refine ⟨fun h₁ => ⟨y ≫ inv e, ?_, (h _ _).2 h₁⟩, fun ⟨x, hx, h₁⟩ => (h x hx).1 h₁⟩
  exact (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) (IsIso.inv_hom_id e)).trans
    (Category.comp_id _))

/-- The smooth proper schemes `Q` for which the projection from the product of any smooth separated
scheme of finite type with `Q` sees isolated covectors. -/
def IsCovectorFactor ⦃Q : Scheme.{u}⦄ (t : Q ⟶ Spec (.of k)) : Prop :=
  IsProper t ∧ Smooth t ∧ ∀ U : Over (Spec (CommRingCat.of k)), Smooth U.hom →
    IsSeparatedFiniteType U → SeesIsolatedCovectors (pointsMap (productProjection U t))

variable {Q R : Scheme.{u}} {q : Q ⟶ Spec (CommRingCat.of k)} {r : R ⟶ Spec (CommRingCat.of k)}

omit [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
variable (q) in
/-- Projections from products with a scheme change base. -/
theorem exists_isPullback_productProjection {U V : Over (Spec (CommRingCat.of k))} (v : V ⟶ U) :
    ∃ a, IsPullback a (productProjection V q) (productProjection U q) v := by
  have h₁ := isPullback_productProjection V q
  have h₂ := isPullback_productProjection U q
  refine ⟨h₂.lift _ (productProjection V q ≫ v) (h₁.w.trans ?_),
    .of_right ?_ (h₂.lift_snd _ _ _) h₂⟩
  · rw [Category.assoc]
    exact congrArg (_ ≫ ·) (Over.mkIdTerminal.hom_ext _ _)
  · rw [h₂.lift_fst]
    convert h₁ using 1
    exact Over.mkIdTerminal.hom_ext _ _

/-- **Products with affine schemes are enough**, and the affine schemes may have coordinates. -/
theorem IsCovectorFactor.of_affine [IsProper q] [Smooth q]
    (h : ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra.Smooth k B] (n : ℕ),
      CoordinateSystem k B (Fin n) → SeesIsolatedCovectors (pointsMap (productProjection
        ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B))) q))) : IsCovectorFactor q := by
  refine ⟨inferInstance, inferInstance, fun U _ hU => ?_⟩
  have := hU.1
  have : Smooth (Over.mk (pullback.fst U.hom q ≫ U.hom)).hom :=
    inferInstanceAs (Smooth (pullback.fst U.hom q ≫ U.hom))
  have : IsSeparated (Over.mk (pullback.fst U.hom q ≫ U.hom)).hom :=
    inferInstanceAs (IsSeparated (pullback.fst U.hom q ≫ U.hom))
  refine .of_isOpenImmersion
    (LanglandsTheory.isUniversallyLeftAdjointable_schemeDeRham_of_isProper _ hU) fun K hK y => ?_
  obtain ⟨B, b, n, c, hb, g, hg⟩ := exists_scheme_chart hK y
  have := smooth_of_isOpenImmersion b
  obtain ⟨a, ha⟩ := exists_isPullback_productProjection q b
  exact ⟨_, _, a, _, b, hb, ha, ⟨_, hg⟩, h B n c⟩

/-- **Products of covector factors are covector factors.** -/
theorem IsCovectorFactor.prod (hq : IsCovectorFactor q) (hr : IsCovectorFactor r) :
    IsCovectorFactor (pullback.fst q r ≫ q) := by
  obtain ⟨_, _, hq⟩ := hq
  obtain ⟨_, _, hr⟩ := hr
  refine ⟨inferInstance, inferInstance, fun U _ hU => ?_⟩
  let P := Over.mk (pullback.fst U.hom q ≫ U.hom)
  have hP : IsSeparatedFiniteType P := .of_isProper (productProjection U q) hU
  have : Smooth P.hom := inferInstanceAs (Smooth (pullback.fst U.hom q ≫ U.hom))
  let T := Over.mk (pullback.fst P.hom r ≫ P.hom)
  have hT : IsSeparatedFiniteType T := .of_isProper (productProjection P r) hP
  have : IsSeparated T.hom := hT.1
  have : Smooth T.hom := inferInstanceAs (Smooth (pullback.fst P.hom r ≫ P.hom))
  obtain ⟨φ, hφ⟩ := exists_iso_pullback_assoc U.hom q r
  let e : Over.mk (pullback.fst U.hom (pullback.fst q r ≫ q) ≫ U.hom) ⟶ T :=
    Over.homMk φ.hom (by simpa [P, T] using congrArg (· ≫ U.hom) hφ)
  have h₁ : IsIso e.left := inferInstanceAs (IsIso φ.hom)
  have : IsIso ((Over.forget _).map e) := h₁
  have : IsIso e := isIso_of_reflects_iso e (Over.forget _)
  have h : productProjection U (pullback.fst q r ≫ q) =
    e ≫ productProjection P r ≫ productProjection U q := Over.OverMorphism.ext hφ.symm
  rw [h, pointsMap, Functor.map_comp, Functor.map_comp]
  exact (SeesIsolatedCovectors.of_isIso e).comp ((hr P inferInstance hP).comp (hq U ‹_› hU)
    (MainEquivalence.exists_schemeImage _ hP)) (MainEquivalence.exists_schemeImage e hT)

end SatakeTheory.CoarseFunctor.Joint

end
