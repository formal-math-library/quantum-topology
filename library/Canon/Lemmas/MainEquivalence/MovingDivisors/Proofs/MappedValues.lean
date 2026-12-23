import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.KernelPairs
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.PointSheaves
import Canon.Lemmas.MainEquivalence.MovingDivisors.ExtensionPoints
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SheafWeights

/-!
# Values of sheaves at the images of points

The value of an inverse image at a point is the value at the image of the point. So a product of
kernels at the image of a point is the product at the point.

## Main results

* `SatakeTheory.MainEquivalence.toSkeleton_eq_prod_of_map`: products of kernels.
* `SatakeTheory.MainEquivalence.nonempty_extensionPoint_iso`: points over an extension of the base.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry LanglandsSpectral HopfAlgebra
  SatakeTheory.OneLabel LanglandsStatement
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctor ofFunctorMap fiberProduct
  fiberProductSnd)
open DerivedGeometry.Prestack (SheafClasses pullbackClass)
open LaurentSeries (mapCoeffAlgHom)

namespace SatakeTheory.MainEquivalence

/-- Loops after two changes of coefficients. -/
theorem pointsMap_eq_loops {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {A B C : CommAlgCat.{u} k} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C} (e : f ≫ g = h)
    (l : LoopGroup k H A) :
    pointsMap k H (mapCoeffAlgHom g.hom) (pointsMap k H (mapCoeffAlgHom f.hom) l) =
      (DiscChange.ofUnit h 1).loops H l := by
  subst e
  rw [← DiscChange.loops_ofUnit_one, ← DiscChange.loops_ofUnit_one, DiscChange.ofUnit_comp_one,
    DiscChange.loops_comp]

/-- The map of algebras of a map of points. -/
theorem comp_map_comp_eq {k : Type u} [CommRing k] {Z T : ClassicalPrestack k}
    {F : Z.toBasedCategory ⥤ᵇ T.toBasedCategory} {x x' : Z.obj} (m : x ⟶ x') {A : CommAlgCat.{u} k}
    {a : Z.p.obj x ⟶ A} {φ : A ⟶ T.p.obj (F.obj x)} (h : a ≫ φ = eqToHom (F.w_obj x).symm) :
    a ≫ φ ≫ T.p.map (F.map m) = Z.p.map m ≫ eqToHom (F.w_obj x').symm := by
  have h' := Functor.congr_hom F.w m
  rw [reassoc_of% h]
  exact (congrArg (eqToHom _ ≫ ·) h').trans (by simp)

/-- The value of an inverse image at a point. -/
theorem toSkeleton_pointsTo_comp {k : Type u} [Field k] [CharZero k]
    {Z T : ClassicalPrestack k}
    (q : Z.toBasedCategory ⥤ᵇ T.toBasedCategory) (a : Z.obj) (K : sheafColours T.deRham) :
    (toSkeleton ((colourPullback (deRhamMap (pointsTo a))).obj
      ((colourPullback (deRhamMap q)).obj K)) : SheafClasses _) =
    pullbackClass (deRhamMap (ofFunctorMap (coyoneda.map (eqToHom (q.w_obj a)).op)))
      (toSkeleton ((colourPullback (deRhamMap (pointsTo (q.obj a)))).obj K)) := by
  let h : T.p.obj (q.obj a) ⟶ Z.p.obj a := eqToHom (q.w_obj a)
  let v : (coyoneda.obj (op (T.p.obj (q.obj a)))).Elements := ⟨_, h ≫ 𝟙 _⟩
  have hv : T.p.IsHomLift (h ≫ 𝟙 _) (pointLiftHom (q.obj a) v) :=
    (T.exists_lift (q.obj a) v.2).choose_spec.choose_spec
  have hv' : T.p.IsHomLift (𝟙 (Z.p.obj a)) (pointLiftHom (q.obj a) v) :=
    (IsHomLift.lift_eqToHom_comp_iff _ _ _ _).1 hv
  obtain ⟨α⟩ := nonempty_pointsTo_comp_natTrans q ((ofFunctorMap (coyoneda.map h.op)).comp
    (pointsTo (q.obj a))) hv'
  obtain ⟨i⟩ := nonempty_colourPullback_iso α
  have i := i.app K
  rw [colourPullback_deRhamMap_comp_obj, colourPullback_deRhamMap_comp_obj] at i
  exact (toSkeleton_eq_toSkeleton_iff.2 ⟨i⟩).trans (Tori.toSkeleton_colourPullback _ _)

/-- Values of inverse images along a composite. -/
theorem toSkeleton_eq_of_comp {k : Type u} [Field k] [CharZero k] {Z Y T : ClassicalPrestack k}
    {F : Z.toBasedCategory ⥤ᵇ Y.toBasedCategory} {G : Y.toBasedCategory ⥤ᵇ T.toBasedCategory}
    {x : Z.obj} {K : sheafColours T.deRham} {κ : SheafClasses (affineBase (Z.p.obj x)).deRham}
    (h : toSkeleton ((colourPullback (deRhamMap (pointsTo x))).obj
      ((colourPullback (deRhamMap (F.comp G))).obj K)) = κ) :
    toSkeleton ((colourPullback (deRhamMap (pointsTo x))).obj
      ((colourPullback (deRhamMap F)).obj ((colourPullback (deRhamMap G)).obj K))) = κ := by
  rw [← colourPullback_deRhamMap_comp_obj]
  exact h

section Extensions

variable {k : Type u} [Field k] [CharZero k] {Z V : ClassicalPrestack k} {S R : CommAlgCat.{u} k}
  {f : S ⟶ R} {q : Z.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory} {a : Z.obj}
  {g : R ⟶ Z.p.obj a} (h : f ≫ g = fromBase q a)

/-- Values of sheaves at points over an extension of the base. -/
theorem nonempty_extensionPoint_iso
    {E : (fiberProduct (ofFunctorMap (coyoneda.map f.op)) q).toBasedCategory ⥤ᵇ V.toBasedCategory}
    {G : V.toBasedCategory ⥤ᵇ Z.toBasedCategory} (θ : E.comp G ⟶ fiberProductSnd _ _)
    (K : sheafColours Z.deRham) :
    Nonempty ((colourPullback (deRhamMap (pointsTo a))).obj K ≅
      (colourPullback (deRhamMap (pointsTo
        (Z := fiberProduct (ofFunctorMap (coyoneda.map f.op)) q) (extensionPoint h)))).obj
        ((colourPullback (deRhamMap E)).obj ((colourPullback (deRhamMap G)).obj K))) := by
  have hm : Z.p.IsHomLift (𝟙 (Z.p.obj a)) (pointLiftHom a ⟨_, 𝟙 (Z.p.obj a)⟩) :=
    (Z.exists_lift a (𝟙 _)).choose_spec.choose_spec
  obtain ⟨α⟩ := nonempty_pointsTo_comp_natTrans
    (Z := fiberProduct (ofFunctorMap (coyoneda.map f.op)) q) (fiberProductSnd _ _)
      (a := extensionPoint h) (pointsTo a) hm
  obtain ⟨i⟩ := nonempty_colourPullback_iso α
  obtain ⟨j⟩ := nonempty_colourPullback_iso θ
  have i := i.app K
  have j := j.app K
  rw [colourPullback_deRhamMap_comp_obj] at i j
  exact ⟨i.symm ≪≫ (colourPullback (deRhamMap (pointsTo _))).mapIso j.symm⟩

end Extensions

section Kernels

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X}
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  (L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP)

/-- Values of kernels at equal pairs of loops. -/
theorem toSkeleton_satakeKernel_congr (V : ρ.SatakeCategory P) {A : CommAlgCat.{u} k}
    {a b a' b' : LoopGroup k H A} (ha : a = a') (hb : b = b') :
    (toSkeleton ((colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2)
      ⟨A, ![a, b]⟩))).obj (satakeKernel L V)) : SheafClasses (affineBase A).deRham) =
      toSkeleton ((colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2)
        ⟨A, ![a', b']⟩))).obj (satakeKernel L V)) := by
  subst ha hb
  rfl

/-- The value of a kernel at a pair of loops after a change of coefficients. -/
theorem pullbackClass_satakeKernel (V : ρ.SatakeCategory P) {A A' : CommAlgCat.{u} k} (f : A ⟶ A')
    {a b : LoopGroup k H A} {a' b' : LoopGroup k H A'}
    (ha : pointsMap k H (mapCoeffAlgHom f.hom) a = a')
    (hb : pointsMap k H (mapCoeffAlgHom f.hom) b = b') :
    pullbackClass (deRhamMap (ofFunctorMap (coyoneda.map f.op)))
      (toSkeleton ((colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2)
        ⟨A, ![a, b]⟩))).obj (satakeKernel L V))) =
      (toSkeleton ((colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2)
        ⟨A', ![a', b']⟩))).obj (satakeKernel L V)) : SheafClasses _) := by
  obtain ⟨i⟩ := nonempty_satakeKernel_iso L V f (l := ![a, b]) (l' := ![a', b']) 1
    (Fin.forall_fin_two.2 ⟨by simp [ha], by simp [hb]⟩)
  exact (Tori.toSkeleton_colourPullback _ _).symm.trans (toSkeleton_eq_toSkeleton_iff.2 ⟨i⟩)

/-- **Values of products of kernels at the image of a point.** -/
theorem toSkeleton_eq_prod_of_comp {Z T : ClassicalPrestack k}
    {F : Z.toBasedCategory ⥤ᵇ T.toBasedCategory} {x : Z.obj} {K : sheafColours T.deRham}
    {J : Type*} [Fintype J] {V : J → ρ.SatakeCategory P} {S : CommAlgCat.{u} k}
    {f : S ⟶ T.p.obj (F.obj x)} {f' : S ⟶ Z.p.obj x} (hf : f ≫ eqToHom (F.w_obj x) = f')
    {N : sheafColours (ofFunctor (coyoneda.obj (op S))).deRham}
    {a b : J → LoopGroup k H (T.p.obj (F.obj x))} {a' b' : J → LoopGroup k H (Z.p.obj x)}
    (ha : ∀ j, pointsMap k H (mapCoeffAlgHom (eqToHom (F.w_obj x)).hom) (a j) = a' j)
    (hb : ∀ j, pointsMap k H (mapCoeffAlgHom (eqToHom (F.w_obj x)).hom) (b j) = b' j)
    (h : toSkeleton ((colourPullback (deRhamMap (pointsTo (F.obj x)))).obj K) =
      pullbackClass (deRhamMap (ofFunctorMap (coyoneda.map f.op))) (toSkeleton N) *
      ∏ j, toSkeleton ((colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2)
        ⟨_, ![a j, b j]⟩))).obj (satakeKernel L (V j)))) :
    (toSkeleton ((colourPullback (deRhamMap (pointsTo x))).obj
      ((colourPullback (deRhamMap F)).obj K)) : SheafClasses _) =
      toSkeleton ((colourPullback (deRhamMap (ofFunctorMap (coyoneda.map f'.op)))).obj N) *
      ∏ j, toSkeleton ((colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2)
        ⟨_, ![a' j, b' j]⟩))).obj (satakeKernel L (V j))) := by
  subst hf
  rw [toSkeleton_pointsTo_comp, h, map_mul, map_prod]
  exact congrArg₂ (· * ·) ((Prestack.pullbackClass_pullbackClass _ _ _).trans
    (Tori.toSkeleton_colourPullback _ _).symm) (Finset.prod_congr rfl fun j _ =>
      pullbackClass_satakeKernel L (V j) _ (ha j) (hb j))

/-- **Values of products of kernels at the image of a map of points.** -/
theorem toSkeleton_eq_prod_of_map {Z T : ClassicalPrestack k}
    {F : Z.toBasedCategory ⥤ᵇ T.toBasedCategory} {x x' : Z.obj} (m : x ⟶ x')
    {A A' R S : CommAlgCat.{u} k} {a : Z.p.obj x ⟶ A} {φ : A ⟶ T.p.obj (F.obj x)}
    (h : a ≫ φ = eqToHom (F.w_obj x).symm) {g : R ⟶ Z.p.obj x} {g' : A' ⟶ Z.p.obj x} {p : R ⟶ S}
    {r : S ⟶ Z.p.obj x'} (hr : g ≫ Z.p.map m = p ≫ r) {K : sheafColours T.deRham} {J : Type*}
    [Fintype J] {V : J → ρ.SatakeCategory P} {l : J → LoopGroup k H R} {l' : J → LoopGroup k H A'}
    {N : sheafColours (ofFunctor (coyoneda.obj (op S))).deRham}
    (key : ∀ {f : S ⟶ T.p.obj (F.obj x')} {ψ : A ⟶ T.p.obj (F.obj x')},
      φ ≫ T.p.map (F.map m) = ψ → (g ≫ a) ≫ ψ = p ≫ f →
      toSkeleton ((colourPullback (deRhamMap (pointsTo (F.obj x')))).obj K) =
        pullbackClass (deRhamMap (ofFunctorMap (coyoneda.map f.op))) (toSkeleton N) *
        ∏ j, toSkeleton ((colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2)
          ⟨_, ![pointsMap k H (mapCoeffAlgHom (p ≫ f).hom) (l j),
            pointsMap k H (mapCoeffAlgHom ψ.hom)
              (pointsMap k H (mapCoeffAlgHom (g' ≫ a).hom) (l' j))]⟩))).obj
                (satakeKernel L (V j)))) :
    (toSkeleton ((colourPullback (deRhamMap (pointsTo x'))).obj
      ((colourPullback (deRhamMap F)).obj K)) : SheafClasses _) =
      toSkeleton ((colourPullback (deRhamMap (ofFunctorMap (coyoneda.map r.op)))).obj N) *
      ∏ j, toSkeleton ((colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2)
        ⟨_, ![(DiscChange.ofUnit (g ≫ Z.p.map m) 1).loops H (l j),
          (DiscChange.ofUnit (g' ≫ Z.p.map m) 1).loops H (l' j)]⟩))).obj
            (satakeKernel L (V j))) := by
  have h₀ := comp_map_comp_eq m h
  refine toSkeleton_eq_prod_of_comp L (f := r ≫ eqToHom (F.w_obj x').symm) (by simp)
    (fun j => ?_) (fun j => ?_) (key rfl ?_)
  · exact pointsMap_eq_loops (by simp [hr]) _
  · rw [pointsMap_eq_loops rfl, DiscChange.loops_ofUnit_one]
    exact pointsMap_eq_loops (by simp [reassoc_of% h₀]) _
  · rw [Category.assoc, h₀, ← Category.assoc, hr, Category.assoc]

end Kernels

end SatakeTheory.MainEquivalence

end
