import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.ClosedPush
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairFamily
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ShriekBox
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SupportedBox

/-!
# Supported sections of a family with a further factor

Let `q` and `e` be the maps of a family over `S` and `q'`, `e'` the same with a factor `V` put in
before the parameter.  For a holonomic module `A` on `X` and `M` on `V` the sections with support
over a closed `E` of `q'^! e'_* fst^! (A ⊠ M)` are those of `q^! e_* pr^* A` on `E` boxed with `M`,
the parameter moved to the last place.  So they are one module as soon as those are.

## Main results

* `LanglandsSatake.nonempty_supportedSections_familyTransfer_box_iso`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated TopologicalSpace DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison DerivedCategory

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] smooth_smoothVariety smooth_prodObj quasiCompact_prodObj

section Transport

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

omit [CharZero k] in
/-- An inverse image of a module, for equal data. -/
theorem nonempty_shriekPullback_single_iso_of_heq {T T' S S' : Over (Spec (CommRingCat.of k))}
    [Smooth T.hom] [Smooth T'.hom] [Smooth S.hom] [Smooth S'.hom] [QuasiCompact T.hom]
    [QuasiCompact T'.hom] {f : T ⟶ S} {f' : T' ⟶ S'}
    {M : SheafOfModules.{u} (differentialOperatorSheaf S)}
    {M' : SheafOfModules.{u} (differentialOperatorSheaf S')}
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf T))}
    {N' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf T'))}
    (e : (shriekPullback f).obj ((singleFunctor _ 0).obj M) ≅ N) (hT : T = T') (hS : S = S')
    (hf : HEq f f') (hM : HEq M M') (hN : HEq N N') :
    Nonempty ((shriekPullback f').obj ((singleFunctor _ 0).obj M') ≅ N') := by
  subst hT hS
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hM
  obtain rfl := eq_of_heq hN
  exact ⟨e⟩

variable {T₀ T₁ T₂ : Over (Spec (CommRingCat.of k))} [Smooth T₀.hom] [Smooth T₁.hom]
  [QuasiCompact T₁.hom] (g : T₁ ⟶ T₀) (δ : ℕ) [SmoothOfRelativeDimension δ g.left]

/-- The inverse image along a map smooth of relative dimension `δ` of a module. -/
theorem nonempty_shriekPullback_single_shift_iso_over
    (K : SheafOfModules.{u} (differentialOperatorSheaf T₀)) :
    Nonempty ((shriekPullback g).obj ((singleFunctor _ 0).obj K) ≅
      ((singleFunctor _ 0).obj ((modulePullback g).obj K))⟦(δ : ℤ)⟧) := by
  have : Smooth g.left := SmoothOfRelativeDimension.smooth δ _
  exact ⟨(shriekPullbackSmoothIso g δ).app _ ≪≫
    (shiftFunctor _ (δ : ℤ)).mapIso ((derivedInverseImageSingleIso g 0).app K)⟩

/-- The direct image along a closed immersion of the inverse image of a module. -/
theorem nonempty_single_directImage_shriekPullback_iso [Smooth T₂.hom] (e : T₁ ⟶ T₂)
    [IsClosedImmersion e.left] {K : SheafOfModules.{u} (differentialOperatorSheaf T₀)}
    {K₁ : SheafOfModules.{u} (differentialOperatorSheaf T₁)}
    {M : SheafOfModules.{u} (differentialOperatorSheaf T₂)} (b : M ≅ (pushforwardDModule e).obj K₁)
    (ex : K₁ ≅ (modulePullback g).obj K)
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf T₀))}
    (eN : N ≅ ((singleFunctor _ 0).obj K)⟦-(δ : ℤ)⟧) :
    Nonempty ((singleFunctor _ 0).obj M ≅ (directImage e).obj ((shriekPullback g).obj N)) := by
  obtain ⟨b₁⟩ := nonempty_directImage_singleObj_iso e K₁
  obtain ⟨b₂⟩ := nonempty_shriekPullback_single_shift_iso_over g δ K
  exact ⟨(singleFunctor _ 0).mapIso b ≪≫ b₁.symm ≪≫ (directImage e).mapIso
    ((singleFunctor _ 0).mapIso ex ≪≫
      (shiftFunctorCompIsoId _ (δ : ℤ) (-(δ : ℤ)) (by omega)).symm.app _ ≪≫
      (shiftFunctor _ (-(δ : ℤ))).mapIso b₂.symm ≪≫
      ((shriekPullback g).commShiftIso (-(δ : ℤ))).symm.app _ ≪≫
      (shriekPullback g).mapIso eN.symm)⟩

/-- The inverse image along an étale map of a shifted module, for equal data. -/
theorem nonempty_shriekPullback_iso_of_heq {T : Over (Spec (CommRingCat.of k))}
    [SmoothOfRelativeDimension 0 g.left] {K : SheafOfModules.{u} (differentialOperatorSheaf T)}
    {K₀ : SheafOfModules.{u} (differentialOperatorSheaf T₀)}
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf T))}
    {N₀ : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf T₀))} {d : ℤ}
    (e : N ≅ ((singleFunctor _ 0).obj K)⟦d⟧) (hT : T = T₀) (hN : HEq N N₀) (hK : HEq K K₀) :
    Nonempty ((shriekPullback g).obj N₀ ≅
      ((singleFunctor _ 0).obj ((modulePullback g).obj K₀))⟦d⟧) := by
  subst hT
  obtain rfl := eq_of_heq hN
  obtain rfl := eq_of_heq hK
  obtain ⟨b⟩ := nonempty_shriekPullback_single_shift_iso_over g 0 K
  exact ⟨(shriekPullback g).mapIso e ≪≫ ((shriekPullback g).commShiftIso d).app _ ≪≫
    (shiftFunctor _ d).mapIso (b ≪≫ (shiftFunctorZero' _ ((0 : ℕ) : ℤ) rfl).app _)⟩

end Transport

section General

/-- An exchange of functors of two variables, at two objects. -/
theorem nonempty_exchange_iso {A A' B C C' : Type*} [Category A] [Category A'] [Category B]
    [Category C] [Category C'] {F : A ⥤ A'} {E' : A' ⥤ B ⥤ C'} {E : A ⥤ B ⥤ C} {G G' : C ⥤ C'}
    (θ : F ⋙ E' ≅ E ⋙ (Functor.whiskeringRight _ _ _).obj G) (hG : G = G') (a : A) (b : B) :
    Nonempty ((E'.obj (F.obj a)).obj b ≅ G'.obj ((E.obj a).obj b)) := by
  subst hG
  exact ⟨(θ.app a).app b⟩

/-- An exact functor takes a complex that is a shifted module to the shift of its value. -/
theorem nonempty_mapDerivedCategory_single_shift_iso {C D : Type*} [Category C] [Abelian C]
    [Category D] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] {N : DerivedCategory C} {L : C} {d : ℤ}
    (e : N ≅ (singleFunctor C (-d)).obj L) :
    Nonempty (F.mapDerivedCategory.obj N ≅ ((singleFunctor D 0).obj (F.obj L))⟦d⟧) :=
  ⟨F.mapDerivedCategory.mapIso e ≪≫ (F.mapDerivedCategorySingleFunctor (-d)).app L ≪≫
    (((singleFunctors D).shiftIso d (-d) 0 (by omega)).app (F.obj L)).symm⟩

end General

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]

/-- A product of three smooth varieties is smooth. -/
theorem smooth_tripleObj (A B C : SmoothVariety k) : Smooth ((A.obj ⨯ B.obj) ⨯ C.obj).hom :=
  (prodVariety (prodVariety A B) C).property.1

/-- A product of three smooth varieties is quasi-compact. -/
theorem quasiCompact_tripleObj (A B C : SmoothVariety k) :
    QuasiCompact ((A.obj ⨯ B.obj) ⨯ C.obj).hom :=
  (prodVariety (prodVariety A B) C).property.2.2

attribute [local instance] smooth_tripleObj quasiCompact_tripleObj

section Maps

/-- Exchanging the last two of three factors twice is the identity. -/
theorem lift_map_fst_comp_self {C : Type*} [Category C] [HasBinaryProducts C] (X Y Z : C) :
    (prod.lift (prod.map prod.fst (𝟙 Z)) (prod.fst ≫ prod.snd) : (X ⨯ Y) ⨯ Z ⟶ (X ⨯ Z) ⨯ Y) ≫
      prod.lift (prod.map prod.fst (𝟙 Y)) (prod.fst ≫ prod.snd) = 𝟙 _ := by
  apply Limits.prod.hom_ext
  · apply Limits.prod.hom_ext <;> simp [prod.lift_fst, prod.lift_snd, prod.lift_fst_assoc]
  · simp [prod.lift_snd, prod.lift_fst_assoc]

/-- A map over the last factor, a factor put in before it, is the map times the identity once the
last two factors are exchanged. -/
theorem lift_lift_comp_exchange {C : Type*} [Category C] [HasBinaryProducts C] {X Y Z S : C}
    (e : X ⨯ S ⟶ Y ⨯ S) (he : e ≫ prod.snd = prod.snd) :
    prod.lift (prod.lift (prod.lift (prod.fst ≫ prod.fst) prod.snd ≫ e ≫ prod.fst)
        (prod.fst ≫ prod.snd)) prod.snd ≫
        prod.lift (prod.map prod.fst (𝟙 S)) (prod.fst ≫ prod.snd) =
      (prod.lift (prod.map prod.fst (𝟙 S)) (prod.fst ≫ prod.snd) :
        (X ⨯ Z) ⨯ S ⟶ (X ⨯ S) ⨯ Z) ≫ prod.map e (𝟙 Z) := by
  have h : (prod.map prod.fst (𝟙 S) : (X ⨯ Z) ⨯ S ⟶ X ⨯ S) =
      prod.lift (prod.fst ≫ prod.fst) prod.snd := by
    apply Limits.prod.hom_ext <;> simp [prod.lift_fst, prod.lift_snd]
  apply Limits.prod.hom_ext
  · apply Limits.prod.hom_ext <;>
      simp [h, he, prod.lift_fst, prod.lift_snd, prod.lift_fst_assoc]
  · simp [prod.lift_fst, prod.lift_snd, prod.lift_fst_assoc]

variable {G Y V : SmoothVariety k}

/-- The parameter moved to the last place, as an isomorphism of varieties. -/
abbrev familySwapIso (G V : SmoothVariety k) :
    prodVariety (prodVariety G V) (parameterVariety k R) ≅
      prodVariety (prodVariety G (parameterVariety k R)) V where
  hom := ObjectProperty.homMk familySwap
  inv := ObjectProperty.homMk (prod.lift (prod.map prod.fst (𝟙 _)) (prod.fst ≫ prod.snd))
  hom_inv_id := ObjectProperty.hom_ext _ (lift_map_fst_comp_self G.obj V.obj (baseOver k R))
  inv_hom_id := ObjectProperty.hom_ext _ (lift_map_fst_comp_self G.obj (baseOver k R) V.obj)

/-- Moving the parameter keeps the graph and the parameter. -/
theorem familySwapIso_hom_fst :
    (familySwapIso (R := R) G V).hom ≫ prodVarietyFst _ _ =
      parameterFst G V (parameterVariety k R) :=
  ObjectProperty.hom_ext _ (prod.lift_fst _ _)

/-- Moving the parameter and forgetting it forgets it. -/
theorem familySwapIso_hom_map_fst :
    (familySwapIso (R := R) G V).hom ≫
        prodVarietyMap (prodVarietyFst G (parameterVariety k R)) V =
      prodVarietyFst (prodVariety G V) (parameterVariety k R) := by
  refine ObjectProperty.hom_ext _ ?_
  change familySwap ≫ prod.map prod.fst (𝟙 _) = prod.fst
  apply Limits.prod.hom_ext <;> simp [familySwap, prod.lift_fst, prod.lift_snd]

/-- A map over the parameter with a factor put in is the map times the factor. -/
theorem insertFactor_familySwap
    (q : prodVariety G (parameterVariety k R) ⟶ prodVariety Y (parameterVariety k R))
    (hq : q ≫ prodVarietySnd _ _ = prodVarietySnd _ _) :
    (ObjectProperty.homMk (insertFactor V.obj q.hom) :
        prodVariety (prodVariety G V) (parameterVariety k R) ⟶
          prodVariety (prodVariety Y V) (parameterVariety k R)) ≫ (familySwapIso Y V).hom =
      (familySwapIso G V).hom ≫ prodVarietyMap q V :=
  ObjectProperty.hom_ext _ (lift_lift_comp_exchange (Z := V.obj) q.hom (congrArg (·.hom) hq))

/-- An isomorphism of varieties is one of schemes. -/
theorem isIso_toSchemeHom_iso {A B : SmoothVariety k} (f : A ≅ B) : IsIso (toSchemeHom f.hom) :=
  inferInstanceAs (IsIso (((ObjectProperty.ι _) ⋙ Over.forget _).mapIso f).hom)

end Maps

variable [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P) {G X Y V : SmoothVariety k}

include I in
/-- Where a complex vanishes its inverse image does, read at points. -/
theorem vanishesOn_pull_of_points {A B : SmoothVariety k} (f : A ⟶ B) (W : B.obj.left.Opens)
    (D : A.obj.left.Opens)
    (hD : ∀ x : point (k := k) ⟶ A, pointImage x ∈ D → pointImage (x ≫ f) ∈ W) {N : Hol.{w} B}
    (hN : I.operations.vanishesOn B W N) :
    I.operations.vanishesOn A D ((P.holPull f).obj N) := by
  refine vanishesOn_of_isZero_costalk I D _ fun x hx => ?_
  obtain ⟨y, hy⟩ := exists_lift_openInclusion (x ≫ f) (hD x hx)
  obtain ⟨c⟩ := P.nonempty_holPullComp x f
  obtain ⟨c'⟩ := P.nonempty_holPullComp y (openInclusion B W)
  rw [hy] at c'
  exact ((P.holPull y).map_isZero hN).of_iso (c.app N ≪≫ (c'.app N).symm)

include I in
/-- A map inverted over `W`'s complement, whose source vanishes on `W`, pulls back to the part
supported off the preimage. -/
theorem isSupportPart_pull_of_points {A B : SmoothVariety k} (f : A ⟶ B) (W : B.obj.left.Opens)
    (D : A.obj.left.Opens)
    (hD : ∀ x : point (k := k) ⟶ A, pointImage x ∈ D ↔ pointImage (x ≫ f) ∈ W) {N₁ N₂ : Hol.{w} B}
    (β : N₁ ⟶ N₂) (hN : I.operations.vanishesOn B W N₁)
    (hβ : ∀ y : point (k := k) ⟶ B, pointImage y ∉ W → IsIso ((P.holPull y).map β)) {T : Hol.{w} A}
    (t : T ≅ (P.holPull f).obj N₂) :
    IsSupportPart I.operations D ((P.holPull f).map β ≫ t.inv) := by
  refine isSupportPart_of_points P I _
    (vanishesOn_pull_of_points P I f W D (fun x hx => (hD x).1 hx) hN) fun x hx => ?_
  obtain ⟨c⟩ := P.nonempty_holPullComp x f
  have : IsIso ((P.holPull x).map ((P.holPull f).map β)) :=
    (NatIso.isIso_map_iff c β).2 (hβ (x ≫ f) fun h => hx ((hD x).2 h))
  rw [Functor.map_comp]
  infer_instance

variable {B : SheafOfModules.{u} (differentialOperatorSheaf V.obj)} (hB : IsHolonomicDModule B)

include I in
/-- The box of the sections with support vanishes off the closed set. -/
theorem vanishesOn_holBox_holSupportedSections {Z : SmoothVariety k}
    (E : Closeds Z.obj.left.toTopCat) (N : Hol.{w} Z) :
    I.operations.vanishesOn (prodVariety Z V) (toSchemeHom (prodVarietyFst Z V) ⁻¹ᵁ E.compl)
      (⟨_, holonomicComplexes_box hB (holSupportedSections E N).property⟩ :
        Hol.{w} (prodVariety _ V)) := by
  let E₀ : Z.obj.left.Opens := E.compl
  let W := toSchemeHom (prodVarietyFst Z V) ⁻¹ᵁ E₀
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing E.compl (differentialOperatorSheaf Z.obj))) :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing W (differentialOperatorSheaf (prodVariety Z V).obj))) :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u} (restrictSheafRing
      ((prod.fst : Z.obj ⨯ V.obj ⟶ Z.obj).left ⁻¹ᵁ E₀)
      (differentialOperatorSheaf (Z.obj ⨯ V.obj)))) := by
    assumption
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing E₀ (differentialOperatorSheaf Z.obj))) := by assumption
  exact IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
    ((isZero_shriekPullback_openInclusion_iff (prodVariety Z V) W
        (⟨_, holonomicComplexes_box hB (holSupportedSections E N).property⟩ :
        Hol.{w} (prodVariety _ V)).property).2
      (isZero_restrict_mapDerived_box B (W := E₀) le_rfl
        (supportOutside_derivedSupportedSections E (differentialOperatorSheaf Z.obj) N.obj)))

include I in
/-- The supported sections of an inverse image of a box are the inverse image of the box of
those. -/
theorem nonempty_supportedSections_pull_holBox_iso {A Z : SmoothVariety k}
    (f : A ⟶ prodVariety Z V) (r : A ⟶ Z) (hr : f ≫ prodVarietyFst Z V = r)
    (E : Closeds Z.obj.left.toTopCat) (N : Hol.{w} Z) (T : Hol.{w} A)
    (t : T ≅ (P.holPull f).obj
      (⟨_, holonomicComplexes_box hB N.property⟩ : Hol.{w} (prodVariety _ V))) :
    Nonempty (holSupportedSections (E.preimage (toSchemeHom r).continuous) T ≅
      (P.holPull f).obj (⟨_, holonomicComplexes_box hB (holSupportedSections E N).property⟩ :
        Hol.{w} (prodVariety _ V))) := by
  subst hr
  let E' := E.preimage (toSchemeHom (f ≫ prodVarietyFst Z V)).continuous
  let D : A.obj.left.Opens := E'.compl
  let β : (⟨_, holonomicComplexes_box hB (holSupportedSections E N).property⟩ :
        Hol.{w} (prodVariety _ V)) ⟶
      (⟨_, holonomicComplexes_box hB N.property⟩ : Hol.{w} (prodVariety _ V)) :=
    ObjectProperty.homMk (((externalProduct Z.obj V.obj).flip.obj B).mapDerivedCategory.map
      ((derivedSupportedSectionsι E (differentialOperatorSheaf Z.obj)).app N.obj))
  have h₁ : IsSupportPart I.operations D ((P.holPull f).map β ≫ t.inv) :=
    isSupportPart_pull_of_points P I f (toSchemeHom (prodVarietyFst Z V) ⁻¹ᵁ E.compl) D
      (fun _ => Iff.rfl) β (vanishesOn_holBox_holSupportedSections P I hB E N)
      (fun y hy => isIso_holPull_map_box P hB E N y (not_not.1 hy)) t
  have h₂ : IsSupportPart I.operations D (holSupportedSectionsι E' T) :=
    isSupportPart_of_points P I _ (vanishesOn_holSupportedSections P I E' D rfl T)
      fun x hx => isIso_holPull_map_supportedSectionsι P E' T x (not_not.1 hx)
  exact ⟨h₂.iso h₁⟩

variable {q : prodVariety G (parameterVariety k R) ⟶ prodVariety Y (parameterVariety k R)}
  {e : prodVariety X (parameterVariety k R) ⟶ prodVariety Y (parameterVariety k R)}
  [Smooth q.hom.left] [Smooth (prodVarietyMap q V).hom.left] [IsClosedImmersion (toSchemeHom e)]
  (hq : q ≫ prodVarietySnd _ _ = prodVarietySnd _ _)
  (he : e ≫ prodVarietySnd _ _ = prodVarietySnd _ _)
  {q' : prodVariety (prodVariety G V) (parameterVariety k R) ⟶
    prodVariety (prodVariety Y V) (parameterVariety k R)}
  {e' : prodVariety (prodVariety X V) (parameterVariety k R) ⟶
    prodVariety (prodVariety Y V) (parameterVariety k R)}
  (hq' : q'.hom = insertFactor V.obj q.hom) (he' : e'.hom = insertFactor V.obj e.hom)
  (δ : ℕ) [SmoothOfRelativeDimension δ (parameterVariety k R).obj.hom]
  {A : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hA : IsHolonomicDModule A)
  {X₀ : Hol.{w} (prodVariety X V)}
  (eX : X₀.obj ≅ ((singleFunctor _ 0).obj
    (((externalProduct X.obj V.obj).obj A).obj B))⟦-(δ : ℤ)⟧)
  (N₀ : Hol.{w} (prodVariety G (parameterVariety k R)))
  (eN : N₀.obj ≅ (shriekPullback q.hom).obj ((singleFunctor _ 0).obj
    ((pushforwardDModule e.hom).obj
      ((modulePullback (prodVarietyFst X (parameterVariety k R)).hom).obj A))))

include I hA hB eX in
/-- The direct image of the box of the inverse image is the box of the direct image. -/
theorem nonempty_single_box_pushforward_iso :
    Nonempty ((singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf
        (prodVariety (prodVariety Y (parameterVariety k R)) V).obj)) 0).obj
          (((externalProduct (prodVariety Y (parameterVariety k R)).obj V.obj).obj
            ((pushforwardDModule e.hom).obj
              ((modulePullback (prodVarietyFst X (parameterVariety k R)).hom).obj A))).obj B) ≅
      (directImage (prodVarietyMap e V).hom).obj ((shriekPullback
        (prodVarietyMap (prodVarietyFst X (parameterVariety k R)) V).hom).obj X₀.obj)) := by
  have : IsClosedImmersion e.hom.left := ‹IsClosedImmersion (toSchemeHom e)›
  have : IsClosedImmersion (prodVarietyMap e V).hom.left := isClosedImmersion_prodVarietyMap e V
  have := smoothOfRelativeDimension_prodVarietyFst (S := parameterVariety k R) δ X
  have : Smooth (prodVarietyFst X (parameterVariety k R)).hom.left :=
    SmoothOfRelativeDimension.smooth δ (prodVarietyFst X (parameterVariety k R)).hom.left
  have : SmoothOfRelativeDimension δ
      (prodVarietyMap (prodVarietyFst X (parameterVariety k R)) V).hom.left :=
    haveI := smoothOfRelativeDimension_isStableUnderBaseChange.{u} (n := δ)
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension δ)
      (isPullback_prodVarietyFst _ _ V (prodVarietyFst X (parameterVariety k R))) ‹_›
  -- through the closed immersion and the projection
  obtain ⟨b⟩ := nonempty_externalProduct_pushforward_iso I e (Y := V)
    (isHolonomicDModule_transferPullback (prodVarietyFst X (parameterVariety k R)).hom hA) hB
  obtain ⟨ex⟩ := nonempty_exchange_iso (externalProductBaseExchange (Y := V.obj)
    (prodVarietyFst X (parameterVariety k R)).hom)
      (G' := modulePullback (prodVarietyMap (prodVarietyFst X (parameterVariety k R)) V).hom) rfl A
          B
  exact nonempty_single_directImage_shriekPullback_iso
    (T₀ := (prodVariety X V).obj) (T₁ := (prodVariety (prodVariety X (parameterVariety k R)) V).obj)
    (T₂ := (prodVariety (prodVariety Y (parameterVariety k R)) V).obj)
    (prodVarietyMap (prodVarietyFst X (parameterVariety k R)) V).hom δ (prodVarietyMap e V).hom b ex
        eX

omit [IsAlgClosed k] in
/-- The box of an inverse image of a module along a smooth map. -/
theorem nonempty_holBox_shriekPullback_iso {Z Y₁ : SmoothVariety k} (f : Z ⟶ Y₁)
    [Smooth f.hom.left] [Smooth (prodVarietyMap f V).hom.left] (N : Hol.{w} Z)
    (M : SheafOfModules.{u} (differentialOperatorSheaf Y₁.obj))
    (eN : N.obj ≅ (shriekPullback f.hom).obj ((singleFunctor _ 0).obj M)) :
    Nonempty ((⟨_, holonomicComplexes_box hB N.property⟩ : Hol.{w} (prodVariety _ V)).obj ≅
      (shriekPullback (prodVarietyMap f V).hom).obj
      ((singleFunctor _ 0).obj (((externalProduct Y₁.obj V.obj).obj M).obj B))) := by
  have : Smooth (prod.map f.hom (𝟙 V.obj)).left := ‹Smooth (prodVarietyMap f V).hom.left›
  obtain ⟨b₀⟩ := nonempty_shriekPullback_box_iso B f.hom M
  obtain ⟨b₁⟩ := nonempty_shriekPullback_single_iso_of_heq b₀ (T' := (prodVariety Z V).obj)
    (S' := (prodVariety Y₁ V).obj) rfl rfl (f' := (prodVarietyMap f V).hom) HEq.rfl HEq.rfl HEq.rfl
  exact ⟨((externalProduct Z.obj V.obj).flip.obj B).mapDerivedCategory.mapIso eN ≪≫ b₁.symm⟩

omit [IsAlgClosed k] in
/-- An identification of complexes with a transfer is one of holonomic complexes. -/
theorem nonempty_iso_transfer_of_iso {G₁ Y₁ W₁ X₂ : SmoothVariety k} (q₁ : G₁ ⟶ Y₁) (e₁ : W₁ ⟶ Y₁)
    (g₁ : W₁ ⟶ X₂) (N : Hol.{w} G₁) (M : Hol.{w} X₂)
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y₁.obj))}
    (a : N.obj ≅ (shriekPullback q₁.hom).obj K)
    (b : K ≅ (directImage e₁.hom).obj ((shriekPullback g₁.hom).obj M.obj)) :
    Nonempty (N ≅ (P.holPull q₁).obj ((P.holPush e₁).obj ((P.holPull g₁).obj M))) :=
  ⟨(holonomicComplexes _).fullyFaithfulι.preimageIso
    (a ≪≫ (shriekPullback q₁.hom).mapIso b)⟩

include I hA hB eX eN in
/-- The box of the transfer is the transfer along the maps times the identity. -/
theorem nonempty_holBox_transfer_iso :
    Nonempty ((⟨_, holonomicComplexes_box hB N₀.property⟩ : Hol.{w} (prodVariety _ V)) ≅
      (P.holPull (prodVarietyMap q V)).obj
      ((P.holPush (prodVarietyMap e V)).obj
        ((P.holPull (prodVarietyMap (prodVarietyFst X (parameterVariety k R)) V)).obj X₀))) := by
  obtain ⟨a⟩ := nonempty_holBox_shriekPullback_iso hB q N₀ _ eN
  obtain ⟨b⟩ := nonempty_single_box_pushforward_iso (P := P) I hB (e := e) δ hA eX
  exact nonempty_iso_transfer_of_iso P (prodVarietyMap q V) (prodVarietyMap e V)
    (prodVarietyMap (prodVarietyFst X (parameterVariety k R)) V)
    (⟨_, holonomicComplexes_box hB N₀.property⟩ : Hol.{w} (prodVariety _ V)) X₀ a b

include I in
/-- A transfer read through isomorphisms of its spaces. -/
theorem nonempty_pull_transfer_iso {G' G₁ W' W₁ Y' Y₁ X₂ : SmoothVariety k} {sG : G' ⟶ G₁}
    {sW : W' ⟶ W₁} {sY : Y' ⟶ Y₁} [IsIso (toSchemeHom sY)] [IsIso (toSchemeHom sW)] {q₁ : G₁ ⟶ Y₁}
    {e₁ : W₁ ⟶ Y₁} {g₁ : W₁ ⟶ X₂} {q₂ : G' ⟶ Y'} {e₂ : W' ⟶ Y'} {g₂ : W' ⟶ X₂}
    (hQ : q₂ ≫ sY = sG ≫ q₁) (hE : e₂ ≫ sY = sW ≫ e₁) (hg : sW ≫ g₁ = g₂) (M : Hol.{w} X₂) :
    Nonempty ((P.holPull sG).obj ((P.holPull q₁).obj ((P.holPush e₁).obj ((P.holPull g₁).obj M))) ≅
      (P.holPull q₂).obj ((P.holPush e₂).obj ((P.holPull g₂).obj M))) := by
  obtain ⟨bc⟩ := I.operations.baseChange sW e₂ e₁ sY
    (IsPullback.of_horiz_isIso ⟨(congrArg toSchemeHom hE).symm⟩)
  obtain ⟨c₁⟩ := P.nonempty_holPullComp sG q₁
  obtain ⟨c₂⟩ := P.nonempty_holPullComp q₂ sY
  obtain ⟨c₃⟩ := P.nonempty_holPullComp sW g₁
  subst hg
  exact ⟨c₁.app _ ≪≫ (eqToIso (congrArg P.holPull hQ.symm)).app _ ≪≫ (c₂.app _).symm ≪≫
    (P.holPull q₂).mapIso (bc.app _ ≪≫ (P.holPush e₂).mapIso (c₃.app M))⟩

include I hq' he' hq he hA eX eN in
/-- **The transfer of a box is the box of the transfer**, the parameter moved to the last place. -/
theorem nonempty_familyTransfer_box_iso :
    Nonempty (familyTransfer P (q := q') (e := e') X₀ ≅
      (P.holPull (familySwapIso G V).hom).obj
        (⟨_, holonomicComplexes_box hB N₀.property⟩ : Hol.{w} (prodVariety _ V))) := by
  obtain ⟨t⟩ := nonempty_holBox_transfer_iso (P := P) I hB (q := q) (e := e) δ hA eX N₀ eN
  have hQ : q' ≫ (familySwapIso Y V).hom = (familySwapIso G V).hom ≫ prodVarietyMap q V := by
    rw [show q' = ObjectProperty.homMk (insertFactor V.obj q.hom) from ObjectProperty.hom_ext _ hq']
    exact insertFactor_familySwap q hq
  have hE : e' ≫ (familySwapIso Y V).hom = (familySwapIso X V).hom ≫ prodVarietyMap e V := by
    rw [show e' = ObjectProperty.homMk (insertFactor V.obj e.hom) from ObjectProperty.hom_ext _ he']
    exact insertFactor_familySwap e he
  have := isIso_toSchemeHom_iso (familySwapIso (R := R) Y V)
  have := isIso_toSchemeHom_iso (familySwapIso (R := R) X V)
  obtain ⟨c⟩ := nonempty_pull_transfer_iso P I hQ hE familySwapIso_hom_map_fst X₀
  exact ⟨((P.holPull (familySwapIso (R := R) G V).hom).mapIso t ≪≫ c).symm⟩

variable (E : Closeds (prodVariety G (parameterVariety k R)).obj.left.toTopCat)

include I hq' he' hq he hA eX eN in
/-- **The supported sections of the transfer of a box** are the box of those of the transfer. -/
theorem nonempty_supportedSections_familyTransfer_box_iso :
    Nonempty (holSupportedSections
        (E.preimage (toSchemeHom (parameterFst G V (parameterVariety k R))).continuous)
        (familyTransfer P (q := q') (e := e') X₀) ≅
      (P.holPull (familySwapIso G V).hom).obj
        (⟨_, holonomicComplexes_box hB (holSupportedSections E N₀).property⟩ :
        Hol.{w} (prodVariety _ V))) := by
  obtain ⟨t⟩ := nonempty_familyTransfer_box_iso P I hB hq he hq' he' δ hA eX N₀ eN
  exact nonempty_supportedSections_pull_holBox_iso P I hB (familySwapIso (R := R) G V).hom
    (parameterFst G V (parameterVariety k R)) familySwapIso_hom_fst E N₀ _ t

variable {L : SheafOfModules.{u}
    (differentialOperatorSheaf (prodVariety G (parameterVariety k R)).obj)}
  {d : ℕ} (eL : (holSupportedSections E N₀).obj ≅ (singleFunctor _ (-(d : ℤ))).obj L)

include I hB hq' he' hq he hA eX eN eL in
/-- **When the supported sections of the family are one module, so are those with the factor.** -/
theorem nonempty_supportedSections_familyTransfer_box_single_iso :
    Nonempty ((holSupportedSections
        (E.preimage (toSchemeHom (parameterFst G V (parameterVariety k R))).continuous)
        (familyTransfer P (q := q') (e := e') X₀)).obj ≅
      ((singleFunctor _ 0).obj ((modulePullback familySwap).obj
        (((externalProduct (prodVariety G (parameterVariety k R)).obj V.obj).obj L).obj
          B)))⟦(d : ℤ)⟧) := by
  obtain ⟨u⟩ := nonempty_supportedSections_familyTransfer_box_iso P I hB hq he hq' he' δ hA eX N₀
    eN E
  let sG := (familySwapIso (R := R) G V).hom
  have : IsIso (toSchemeHom sG) := isIso_toSchemeHom_iso (familySwapIso (R := R) G V)
  have : Smooth (prodVariety (prodVariety G V) (parameterVariety k R)).obj.hom :=
    (prodVariety (prodVariety G V) (parameterVariety k R)).property.1
  have : Smooth (prodVariety (prodVariety G (parameterVariety k R)) V).obj.hom :=
    (prodVariety (prodVariety G (parameterVariety k R)) V).property.1
  have : QuasiCompact (prodVariety (prodVariety G V) (parameterVariety k R)).obj.hom :=
    (prodVariety (prodVariety G V) (parameterVariety k R)).property.2.2
  have : SmoothOfRelativeDimension 0 (toSchemeHom sG) := inferInstance
  obtain ⟨c⟩ := nonempty_mapDerivedCategory_single_shift_iso
    ((externalProduct (prodVariety G (parameterVariety k R)).obj V.obj).flip.obj B) eL
  obtain ⟨b⟩ := nonempty_shriekPullback_iso_of_heq sG.hom c rfl HEq.rfl
    (K₀ := ((externalProduct (prodVariety G (parameterVariety k R)).obj V.obj).obj L).obj B) HEq.rfl
  exact ⟨(holonomicComplexes _).ι.mapIso u ≪≫ b⟩

end SatakePackage.LanglandsSatake

end
