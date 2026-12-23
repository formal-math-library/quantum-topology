import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.DirectImageSmoothLowest
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.CostalkPoints
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.LocalForm

/-!
# All the cohomology of a twisted product on a section chart

Let `π : S ⟶ T`, an open `W` of `T`, closed immersions `γ : S₀ ⟶ π⁻¹W` and `ι : T₀ ⟶ W` and
`h : S₀ ⟶ T₀` with `π γ = ι h`, where `h` is the product of `T₀` with a variety `J` of dimension
`d`, and `j : T₀ ⟶ X` an open immersion. If over `W` a module `E` is `γ_* h^* j^* N`, then every
cohomology module of `π_* E` is over `W` the direct image along `ι` of the restriction of a module
on `X`, the cohomology of `p_* p^! N` for the projection `p : J × X ⟶ X`, one for all the charts.

## Main results

* `LanglandsSatake.nonempty_localForm_homology`
* `LanglandsSatake.isZero_homology_of_localForm`
* `LanglandsSatake.isGE_push_of_localForms`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

omit [IsAlgClosed k] in
/-- The inverse image of a module along an open immersion is in degree zero. -/
theorem isGE_isLE_shriekPullback_openImmersion {Y X : SmoothVariety k} (j : Y ⟶ X)
    [IsOpenImmersion (toSchemeHom j)]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)) :
    ((shriekPullback j.hom).obj ((singleFunctor _ 0).obj M)).IsGE 0 ∧
      ((shriekPullback j.hom).obj ((singleFunctor _ 0).obj M)).IsLE 0 := by
  have := X.property.1
  have := Y.property.1
  have := Y.property.2.2
  have : IsOpenImmersion j.hom.left := ‹IsOpenImmersion (toSchemeHom j)›
  have : SmoothOfRelativeDimension 0 j.hom.left := inferInstance
  let e := (shriekPullbackSmoothIso j.hom 0 ≪≫
    Functor.isoWhiskerLeft _ (shiftFunctorZero _ ℤ) ≪≫ Functor.rightUnitor _).app
      ((singleFunctor _ 0).obj M) ≪≫
    (derivedInverseImageSingleIso j.hom 0).app M
  have : ((singleFunctor _ 0).obj ((transferBimodule j.hom).sheafTensorOnSheaves.obj M)).IsGE 0 :=
    inferInstance
  exact ⟨@Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _ e.symm 0 this,
    @Triangulated.TStructure.isLE_of_iso _ _ _ _ _ _ _ TStructure.t _ _ e.symm 0
      (inferInstanceAs (((singleFunctor _ 0).obj
        ((transferBimodule j.hom).sheafTensorOnSheaves.obj M)).IsLE 0))⟩

omit [IsAlgClosed k] in
/-- Restriction along an open immersion commutes with cohomology on holonomic complexes. -/
theorem nonempty_shriekPullback_homology_iso {Y X : SmoothVariety k} (j : Y ⟶ X)
    [IsOpenImmersion (toSchemeHom j)] (A : Hol.{w} X) (n : ℤ) :
    Nonempty ((singleFunctor _ 0).obj
        ((homologyFunctor _ n).obj ((shriekPullback j.hom).obj A.obj)) ≅
      (shriekPullback j.hom).obj ((singleFunctor _ 0).obj ((homologyFunctor _ n).obj A.obj))) := by
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, hA⟩ := A.property
  obtain ⟨e⟩ := nonempty_homology_obj_iso (shriekPullback j.hom) (S := IsHolonomicDModule)
    (fun M _ => (isGE_isLE_shriekPullback_openImmersion j M).1)
    (fun M _ => (isGE_isLE_shriekPullback_openImmersion j M).2)
    (fun M hM => isHolonomicDModule_of_isZero X hM) ha hb hA n
  have h := isGE_isLE_shriekPullback_openImmersion j ((homologyFunctor _ n).obj A.obj)
  have := h.1
  have := h.2
  obtain ⟨s⟩ := nonempty_iso_single_homology
    ((shriekPullback j.hom).obj ((singleFunctor _ 0).obj ((homologyFunctor _ n).obj A.obj))) 0
  exact ⟨(singleFunctor _ 0).mapIso e ≪≫ s.symm⟩

/-- The two sides of a square of functors agree on an object carried by one edge. -/
theorem nonempty_obj_iso_of_square {C₀ C₁ C₂ C₃ C₄ C₅ : Type*} [Category C₀] [Category C₁]
    [Category C₂] [Category C₃] [Category C₄] [Category C₅] {a : C₀ ⥤ C₁} {b : C₁ ⥤ C₂}
    {c : C₀ ⥤ C₃} {r : C₃ ⥤ C₂} {g : C₄ ⥤ C₃} {h : C₄ ⥤ C₅} {i : C₅ ⥤ C₂} {u v : C₄ ⥤ C₂}
    (e₁ : a ⋙ b ≅ c ⋙ r) (e₃ : g ⋙ r ≅ u) (huv : u = v) (e₄ : h ⋙ i ≅ v) {M : C₀} {N : C₄}
    (f : c.obj M ≅ g.obj N) : Nonempty (b.obj (a.obj M) ≅ i.obj (h.obj N)) :=
  ⟨e₁.app M ≪≫ r.mapIso f ≪≫ (e₃ ≪≫ eqToIso huv ≪≫ e₄.symm).app N⟩

variable {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

/-- A cohomology module of the direct image of a holonomic complex, as a holonomic complex. -/
abbrev pushHomology {S T : SmoothVariety k} (π : S ⟶ T) (M : Hol.{w} S) (n : ℤ) : Hol.{w} T :=
  ⟨(singleFunctor _ 0).obj ((homologyFunctor _ n).obj ((P.holPush π).obj M).obj),
    haveI := T.property.1
    holonomicComplexes_single T.obj (((P.holPush π).obj M).property.2 n)⟩

/-- The cohomology in degree `i` of `p_* p^! M` for the projection `p : J × X ⟶ X`. -/
abbrev productHomology (J : SmoothVariety k) {X : SmoothVariety k} (M : Hol.{w} X) (i : ℤ) :
    Hol.{w} X :=
  pushHomology (P := P) (pullbackSnd (toPoint J) (toPoint X))
    ((P.holPull (pullbackSnd (toPoint J) (toPoint X))).obj M) i

omit [IsAlgClosed k] in
/-- The inverse image of a module along a map smooth of relative dimension `d` is its inverse
image of modules in degree `-d`. -/
theorem nonempty_shriekPullback_single_shift_iso {Y X : SmoothVariety k} (h : Y ⟶ X) (d : ℕ)
    [SmoothOfRelativeDimension d (toSchemeHom h)]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)) :
    Nonempty ((shriekPullback h.hom).obj ((singleFunctor _ 0).obj M) ≅
      ((singleFunctor _ 0).obj ((transferBimodule h.hom).sheafTensorOnSheaves.obj M))⟦(d : ℤ)⟧) :=
          by
  have := X.property.1
  have := Y.property.1
  have := Y.property.2.2
  have : SmoothOfRelativeDimension d h.hom.left :=
    ‹SmoothOfRelativeDimension d (toSchemeHom h)›
  have : Smooth h.hom.left := SmoothOfRelativeDimension.smooth d _
  exact ⟨(shriekPullbackSmoothIso h.hom d).app _ ≪≫
    (shiftFunctor _ (d : ℤ)).mapIso ((derivedInverseImageSingleIso h.hom 0).app M)⟩

include I in
/-- **The direct image of the inverse image along a product.** For `h : S₀ ⟶ T₀` cartesian over
`J` and `j : T₀ ⟶ X`, `h_* h^! j^!` is `j^! p_* p^!`. -/
theorem nonempty_push_pull_product_iso {S₀ T₀ J X : SmoothVariety k} (h : S₀ ⟶ T₀) (q : S₀ ⟶ J)
    (hq : IsPullback (toSchemeHom q) (toSchemeHom h) J.obj.hom T₀.obj.hom) (j : T₀ ⟶ X)
    (M : Hol.{w} X) :
    Nonempty ((P.holPush h).obj ((P.holPull h).obj ((P.holPull j).obj M)) ≅
      (P.holPull j).obj ((P.holPush (pullbackSnd (toPoint J) (toPoint X))).obj
        ((P.holPull (pullbackSnd (toPoint J) (toPoint X))).obj M))) := zeta% clean% by
  let p := pullbackSnd (toPoint J) (toPoint X)
  obtain ⟨l, hl₁, hl₂⟩ := exists_lift (toPoint J) (toPoint X) q (h ≫ j)
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      ((Over.w q.hom).trans (Over.w (h ≫ j).hom).symm)))
  have hj : toSchemeHom j ≫ toSchemeHom (toPoint X) = T₀.obj.hom := Over.w j.hom
  have sq : IsPullback (toSchemeHom l) (toSchemeHom h) (toSchemeHom p) (toSchemeHom j) := by
    refine IsPullback.of_right ?_ (congrArg toSchemeHom hl₂)
      (isPullback_pullbackVariety (toPoint J) (toPoint X))
    have e₁ : toSchemeHom l ≫ toSchemeHom (pullbackFst (toPoint J) (toPoint X)) = toSchemeHom q :=
      congrArg toSchemeHom hl₁
    rw [e₁, hj]
    exact hq
  obtain ⟨b⟩ := I.operations.baseChange l h p j sq
  obtain ⟨c₁⟩ := P.nonempty_holPullComp h j
  obtain ⟨c₂⟩ := P.nonempty_holPullComp l p
  exact ⟨(P.holPush h).mapIso
    ((c₁ ≪≫ eqToIso (congrArg P.holPull hl₂.symm) ≪≫ c₂.symm).app M) ≪≫
      (b.app ((P.holPull p).obj M)).symm⟩

variable {S T S₀ T₀ J X : SmoothVariety k} (π : S ⟶ T) (W : T.obj.left.Opens)
  (γ : S₀ ⟶ restrictOpen S (toSchemeHom π ⁻¹ᵁ W)) (ι : T₀ ⟶ restrictOpen T W) (h : S₀ ⟶ T₀)
  (hcomm : γ ≫ restrictHom π W _ le_rfl = h ≫ ι)
  [IsClosedImmersion (toSchemeHom ι)]
  (d : ℕ) [SmoothOfRelativeDimension d (toSchemeHom h)] (q : S₀ ⟶ J)
  (hq : IsPullback (toSchemeHom q) (toSchemeHom h) J.obj.hom T₀.obj.hom)
  (j : T₀ ⟶ X) [IsOpenImmersion (toSchemeHom j)]
  {E : SheafOfModules.{u} (differentialOperatorSheaf S.obj)} (hE : IsHolonomicDModule E)
  {N : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hN : IsHolonomicDModule N)
  (f : (shriekPullback (openInclusion S (toSchemeHom π ⁻¹ᵁ W)).hom).obj
      ((singleFunctor _ 0).obj E) ≅
    (directImage γ.hom).obj ((singleFunctor _ 0).obj
      ((transferBimodule h.hom).sheafTensorOnSheaves.obj
        ((transferBimodule j.hom).sheafTensorOnSheaves.obj N))))

include I hcomm q hq hE hN f in
/-- **The cohomology of a twisted product on a section chart.** Over `W` each cohomology module of
`π_* E` is `ι_* j^!` of one of `p_* p^! N`. -/
theorem nonempty_localForm_homology (n : ℤ) :
    Nonempty ((P.holPull (openInclusion T W)).obj
        (pushHomology (P := P) π ⟨_, haveI := S.property.1; holonomicComplexes_single S.obj hE⟩ n) ≅
      (P.holPush ι).obj ((P.holPull j).obj (productHomology (P := P) J
        ⟨_, haveI := X.property.1; holonomicComplexes_single X.obj hN⟩ (n - d)))) := zeta% clean% by
  have := S.property.1
  have := S₀.property.1
  have := T₀.property.1
  have := X.property.1
  let W' := toSchemeHom π ⁻¹ᵁ W
  let M : Hol.{w} S := ⟨_, holonomicComplexes_single S.obj hE⟩
  let N₀ : Hol.{w} X := ⟨_, holonomicComplexes_single X.obj hN⟩
  let L := (transferBimodule h.hom).sheafTensorOnSheaves.obj
    ((transferBimodule j.hom).sheafTensorOnSheaves.obj N)
  -- the inverse image of `N` to `S₀` is a shift of `L`
  have : IsOpenImmersion j.hom.left := ‹IsOpenImmersion (toSchemeHom j)›
  have : SmoothOfRelativeDimension 0 (toSchemeHom j) :=
    inferInstanceAs (SmoothOfRelativeDimension 0 j.hom.left)
  obtain ⟨ej⟩ := nonempty_shriekPullback_single_shift_iso j 0 N
  obtain ⟨eh⟩ := nonempty_shriekPullback_single_shift_iso h d
    ((transferBimodule j.hom).sheafTensorOnSheaves.obj N)
  let e' : (shriekPullback h.hom).obj ((shriekPullback j.hom).obj ((singleFunctor _ 0).obj N)) ≅
      ((singleFunctor _ 0).obj L)⟦(d : ℤ)⟧ :=
    (shriekPullback h.hom).mapIso (ej ≪≫ (shiftFunctorZero _ ℤ).app _) ≪≫ eh
  have hL : holonomicComplexes S₀.obj ((singleFunctor _ 0).obj L) := by
    refine (holonomicComplexes S₀.obj).prop_of_iso ?_ ((holonomicComplexes S₀.obj).le_shift
      (-(d : ℤ)) _ ((P.holPull h).obj ((P.holPull j).obj N₀)).property)
    exact (shiftFunctor _ (-(d : ℤ))).mapIso e' ≪≫ (shiftEquiv _ (d : ℤ)).unitIso.symm.app _
  let N' : Hol.{w} S₀ := ⟨_, hL⟩
  let r : N'⟦(d : ℤ)⟧ ≅ (P.holPull h).obj ((P.holPull j).obj N₀) :=
    (holonomicComplexes _).fullyFaithfulι.preimageIso
      (((holonomicComplexes _).ι.commShiftIso (d : ℤ)).app N' ≪≫ e'.symm)
  let f' : (P.holPull (openInclusion S W')).obj M ≅ (P.holPush γ).obj N' :=
    (holonomicComplexes _).fullyFaithfulι.preimageIso f
  obtain ⟨e₁⟩ := I.operations.nonempty_push_pull π W
  obtain ⟨e₃⟩ := I.nonempty_pushComp γ (restrictHom π W _ le_rfl)
  obtain ⟨e₄⟩ := I.nonempty_pushComp h ι
  obtain ⟨e₂⟩ : Nonempty ((P.holPull (openInclusion T W)).obj ((P.holPush π).obj M) ≅
      (P.holPush ι).obj ((P.holPush h).obj N')) :=
    nonempty_obj_iso_of_square (a := P.holPush π) (b := P.holPull (openInclusion T W))
      (c := P.holPull (openInclusion S W')) (r := P.holPush (restrictHom π W _ le_rfl))
      e₁ e₃ (congrArg P.holPush hcomm) e₄ f'
  obtain ⟨e⟩ := nonempty_restrict_homology_iso_of_localForm W ι _ _ e₂ n
  obtain ⟨b⟩ := nonempty_push_pull_product_iso I h q hq j N₀
  let p := pullbackSnd (toPoint J) (toPoint X)
  let Ψ := (P.holPush p).obj ((P.holPull p).obj N₀)
  obtain ⟨s⟩ := nonempty_shriekPullback_homology_iso j Ψ (n - d)
  let a : (homologyFunctor _ n).obj ((P.holPush h).obj N').obj ≅
      (homologyFunctor _ (n - d)).obj ((shriekPullback j.hom).obj Ψ.obj) :=
    (((homologyFunctor _ 0).shiftIso (d : ℤ) (n - d) n (by omega)).app _).symm ≪≫
    (homologyFunctor _ (n - d)).mapIso (((holonomicComplexes _).ι.commShiftIso (d : ℤ)).symm.app
        ((P.holPush h).obj N') ≪≫
      (holonomicComplexes _).ι.mapIso ((((P.holPush h).commShiftIso (d : ℤ)).app N').symm ≪≫
        (P.holPush h).mapIso r ≪≫ b))
  exact ⟨(holonomicComplexes _).fullyFaithfulι.preimageIso
    (e ≪≫ (directImage ι.hom).mapIso ((singleFunctor _ 0).mapIso a ≪≫ s))⟩

omit [IsAlgClosed k] in
/-- The inverse image of a module along the projection from the product with `J` is in degrees
at least `-d`. -/
theorem isGE_pull_product [SmoothOfRelativeDimension d J.obj.hom]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)) :
    ((shriekPullback (pullbackSnd (toPoint J) (toPoint X)).hom).obj
      ((singleFunctor _ 0).obj M)).IsGE (-(d : ℤ)) := by
  have : SmoothOfRelativeDimension d (toSchemeHom (pullbackSnd (toPoint J) (toPoint X))) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback
      (isPullback_pullbackVariety (toPoint J) (toPoint X))
      ‹SmoothOfRelativeDimension d J.obj.hom›
  obtain ⟨e⟩ := nonempty_shriekPullback_single_shift_iso (pullbackSnd (toPoint J) (toPoint X)) d M
  have := TStructure.t.isGE_shift ((singleFunctor _ 0).obj
    ((transferBimodule (pullbackSnd (toPoint J) (toPoint X)).hom).sheafTensorOnSheaves.obj M))
    0 (d : ℤ) (-(d : ℤ)) (by omega)
  exact TStructure.t.isGE_of_iso e.symm _

/-- `p_* p^!` of a module, `p` the projection from the product with `J`, is in degrees at least
`-2d`. -/
theorem isGE_push_pull_product [SmoothOfRelativeDimension d J.obj.hom] {M : Hol.{w} X}
    {N : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
    (e : M.obj ≅ (singleFunctor _ 0).obj N) :
    ((P.holPush (pullbackSnd (toPoint J) (toPoint X))).obj
      ((P.holPull (pullbackSnd (toPoint J) (toPoint X))).obj M)).obj.IsGE
        (-(d : ℤ) + -(d : ℤ)) := zeta% clean% by
  let p := pullbackSnd (toPoint J) (toPoint X)
  have := (pullbackVariety (toPoint J) (toPoint X)).property.1
  have := X.property.1
  have : SmoothOfRelativeDimension d p.hom.left :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback
      (isPullback_pullbackVariety (toPoint J) (toPoint X))
      ‹SmoothOfRelativeDimension d J.obj.hom›
  have hge : ((P.holPull p).obj M).obj.IsGE (-(d : ℤ)) :=
    haveI := isGE_pull_product (J := J) d N
    TStructure.t.isGE_of_iso ((shriekPullback p.hom).mapIso e.symm) _
  obtain ⟨⟨-, b, hb⟩, hH⟩ := ((P.holPull p).obj M).property
  exact isGE_obj_of_single (directImage p.hom) IsHolonomicDModule
    (fun Y _ => isGE_directImage_single p.hom d Y) hge hb hH

include I hcomm q hq hE hN f in
/-- Below degree `-d` the cohomology of a twisted product vanishes on a section chart. -/
theorem isZero_homology_of_localForm [SmoothOfRelativeDimension d J.obj.hom] (n : ℤ)
    (hn : n < -(d : ℤ)) :
    I.operations.vanishesOn T W
      (pushHomology (P := P) π ⟨_, haveI := S.property.1; holonomicComplexes_single S.obj hE⟩ n) :=
          by
  obtain ⟨e⟩ := nonempty_localForm_homology I π W γ ι h hcomm d q hq j hE hN f n
  have := isGE_push_pull_product (P := P) (J := J) d
    (M := ⟨_, haveI := X.property.1; holonomicComplexes_single X.obj hN⟩) (Iso.refl _)
  have hz : IsZero (productHomology (P := P) J
      ⟨_, haveI := X.property.1; holonomicComplexes_single X.obj hN⟩ (n - d)) :=
    isZero_hol_of_isZero_obj ((singleFunctor _ 0).map_isZero
      (isZero_of_isGE _ (-(d : ℤ) + -(d : ℤ)) (n - d) (by omega)))
  exact ((P.holPush ι).map_isZero ((P.holPull j).map_isZero hz)).of_iso e

omit π W γ ι h d q j in
include I in
/-- **The lowest degree of a twisted product.** A direct image whose cohomology below `a`
vanishes on the members of a cover is in degrees at least `a`. -/
theorem isGE_push_of_localForms {S T : SmoothVariety k} (π : S ⟶ T) (M : Hol.{w} S) (a : ℤ)
    (hloc : ∀ n < a, ∀ p : T.obj.left, ∃ W : T.obj.left.Opens, p ∈ W ∧
      I.operations.vanishesOn T W (pushHomology (P := P) π M n)) :
    ((P.holPush π).obj M).obj.IsGE a := by
  refine (isGE_iff _ _).2 fun n hn => ?_
  choose W hW hv using hloc n hn
  have hz := (holonomicComplexes _).ι.map_isZero (I.operations.isZero_of_cover W
    (fun p => ⟨p, hW p⟩) (M := pushHomology (P := P) π M n) hv)
  exact ((homologyFunctor _ 0).map_isZero hz).of_iso
    ((singleFunctorCompHomologyFunctorIso _ 0).app _).symm

end SatakePackage.LanglandsSatake

end
