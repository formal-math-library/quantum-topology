import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.StructureUnit
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LineCuts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ProjectionConstant

/-!
# The cuts of the products of a family with a second variety

On the product of `W × 𝔸¹` with a variety `Y` let `s` be the pullback of `t - c`, whose zeros are
the product of the slice at `c` with `Y`. The cut by `s` is bijective on the classes out of the
functions of a module with constant direct image to the line whose fibre there is a module in
degree one: of inverse images along the products with `Y` of retractions onto the slice, and of
the products with a module of `Y` of the lift of a family on its torsor.

## Main results

* `LanglandsSatake.bijective_comp_cut_product_of_fibre`
* `LanglandsSatake.bijective_comp_cut_externalProduct`
* `LanglandsSatake.bijective_comp_cut_modulePullback_product`: for inverse images along the
  products of retractions.
* `LanglandsSatake.bijective_comp_cut_torsorPair_origin`,
  `LanglandsSatake.bijective_comp_cut_torsorPair_apart`: for the lift on the torsor.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory LanglandsStatement Abelian HopfAlgebra

open scoped Polynomial

open Polynomial (X C)

open AlgebraicGeometry (JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section Source

variable {C' : Type*} [Category* C'] [Abelian C'] [HasExt.{w} C']

/-- Following by a class stays bijective at an isomorphic source. -/
theorem bijective_comp_of_source_iso {O O' K L : C'} (a : O' ≅ O) {m : ℕ} (z : Ext.{w} K L 1)
    (h : Function.Bijective fun x : Ext.{w} O K m => x.comp z rfl) :
    Function.Bijective fun x : Ext.{w} O' K m => x.comp z rfl := by
  have ha : ∀ {A : C'} {n : ℕ}, Function.Bijective fun x : Ext.{w} O A n =>
      (Ext.mk₀ a.hom).comp x (zero_add n) := fun {A n} =>
    Function.bijective_iff_has_inverse.2 ⟨fun y => (Ext.mk₀ a.inv).comp y (zero_add n),
      fun x => by simp, fun y => by simp⟩
  rw [← Function.Bijective.of_comp_iff _ ha]
  have e : ((fun x : Ext.{w} O' K m => x.comp z rfl) ∘ fun x : Ext.{w} O K m =>
      (Ext.mk₀ a.hom).comp x (zero_add m)) =
        (fun y : Ext.{w} O L (m + 1) => (Ext.mk₀ a.hom).comp y (zero_add _)) ∘
          fun x => x.comp z rfl := funext fun x => by
    exact Ext.comp_assoc _ _ _ _ _ (by omega)
  rw [e]
  exact ha.comp h

end Source

variable {k : Type u} [Field k]

section Slice

variable {V Z Y : SmoothVariety k} (i : V ⟶ Z) {s : Γ(Z.obj.left, ⊤)}

/-- The product with `Y` of a slice in the zeros of `s` lies in the zeros of its pullback. -/
theorem preimage_prodVarietyMap_basicOpen
    (hs : toSchemeHom i ⁻¹ᵁ Z.obj.left.basicOpen s = ⊥) :
    toSchemeHom (prodVarietyMap i Y) ⁻¹ᵁ (prodVariety Z Y).obj.left.basicOpen
      ((prod.fst : Z.obj ⨯ Y.obj ⟶ Z.obj).left.appTop s) = ⊥ := by
  have e : prodVarietyMap i Y ≫ prodVarietyFst Z Y = prodVarietyFst V Y ≫ i :=
    ObjectProperty.hom_ext _ (prod.map_fst _ _)
  rw [← Scheme.preimage_basicOpen_top]
  change (toSchemeHom (prodVarietyMap i Y ≫ prodVarietyFst Z Y)) ⁻¹ᵁ Z.obj.left.basicOpen s = ⊥
  rw [e]
  change toSchemeHom (prodVarietyFst V Y) ⁻¹ᵁ toSchemeHom i ⁻¹ᵁ Z.obj.left.basicOpen s = ⊥
  rw [hs]
  rfl

/-- The zeros of the pullback are on the product of the slice with `Y` when those of `s` are on
the slice. -/
theorem exists_comp_prodVarietyMap_of_notMem
    (hscov : ∀ x : point ⟶ Z, pointImage x ∉ Z.obj.left.basicOpen s → ∃ x', x' ≫ i = x)
    (x : point ⟶ prodVariety Z Y) (hx : pointImage x ∉ (prodVariety Z Y).obj.left.basicOpen
      ((prod.fst : Z.obj ⨯ Y.obj ⟶ Z.obj).left.appTop s)) :
    ∃ x', x' ≫ prodVarietyMap i Y = x := by
  obtain ⟨x₁, hx₁⟩ := hscov (x ≫ prodVarietyFst Z Y) (fun h => hx (by
    rw [← Scheme.preimage_basicOpen_top]
    exact h))
  refine ⟨ObjectProperty.homMk (prod.lift x₁.hom (x ≫ prodVarietySnd Z Y).hom),
    ObjectProperty.hom_ext _ ((prod.lift_map _ _ _ _).trans
      (Limits.prod.hom_ext ((prod.lift_fst _ _).trans (congrArg (·.hom) hx₁))
        ((prod.lift_snd _ _).trans (Category.comp_id _))))⟩

/-- With a further factor a product with a second variety is again one. -/
theorem isPullback_prodVarietyMap_factor {S : SmoothVariety k} {q : Z ⟶ V} {π : Z ⟶ S}
    (H : IsPullback (toSchemeHom q) (toSchemeHom π) (toSchemeHom (toPoint V))
      (toSchemeHom (toPoint S))) :
    IsPullback (toSchemeHom (prodVarietyMap q Y)) (toSchemeHom (prodVarietyFst Z Y ≫ π))
      (toSchemeHom (toPoint (prodVariety V Y))) (toSchemeHom (toPoint S)) := by
  rw [← hom_ext_point (prodVarietyFst V Y ≫ toPoint V) (toPoint (prodVariety V Y))]
  exact (isPullback_prodVarietyFst _ _ Y q).flip.paste_vert H

end Slice

section Equality

variable [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
/-- The complexes of equal modules on equal spaces agree. -/
theorem heq_singleFunctor_obj [∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z))] (h : X = Y)
    {K : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {K' : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hK : HEq K K') (n : ℤ) :
    HEq ((singleFunctor _ n).obj K) ((singleFunctor _ n).obj K') := by
  subst h
  obtain rfl := eq_of_heq hK
  exact HEq.rfl

attribute [local instance] standardDModuleDerived

omit [CharZero k] in
/-- An equal fibre on equal spaces is isomorphic. The equalities are used, as the derived
categories of equal spaces are dear to compare. -/
theorem nonempty_shriekPullback_iso_of_eq {X' Y' : Over (Spec (CommRingCat.of k))} [Smooth X'.hom]
    [Smooth Y'.hom] [QuasiCompact X.hom] [QuasiCompact X'.hom] (hX : X = X') (hY : Y = Y')
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (hf : HEq f f')
    {K : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {K' : SheafOfModules.{u} (differentialOperatorSheaf Y')} (hK : HEq K K')
    {θ : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {θ' : SheafOfModules.{u} (differentialOperatorSheaf X')} (hθ : HEq θ θ') {n : ℤ}
    (e : (shriekPullback f).obj ((singleFunctor _ 0).obj K) ≅ (singleFunctor _ n).obj θ) :
    Nonempty ((shriekPullback f').obj ((singleFunctor _ 0).obj K') ≅
      (singleFunctor _ n).obj θ') := by
  subst hX hY
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hK
  obtain rfl := eq_of_heq hθ
  exact ⟨e⟩

end Equality

section Cuts

attribute [local instance] SheafOfModules.hasExt standardDModuleDerived

variable [IsAlgClosed k] [CharZero k]

attribute [local instance] smooth_prodVariety quasiCompact_prodVariety

section Product

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  (l : MvPolynomial (Fin 1) k ≃ₐ[k] R) {P : HolonomicPreservation.{u + 1} k}
  (I : HolonomicInputs P) {W Y Z : SmoothVariety k} [Smooth W.obj.hom] [Smooth Z.obj.hom]
  [Smooth Y.obj.hom] [Smooth (Z.obj ⨯ Y.obj).hom] {q : Z ⟶ W} {π : Z ⟶ parameterVariety k R}
  (H : IsPullback (toSchemeHom q) (toSchemeHom π) (toSchemeHom (toPoint W))
    (toSchemeHom (toPoint (parameterVariety k R))))
  (i : W ⟶ Z) [IsClosedImmersion (toSchemeHom i)] (φ : R →ₐ[k] k)
  (h0 : φ (l (MvPolynomial.X 0)) = 0) {s : Γ(Z.obj.left, ⊤)}
  (hsπ : s = π.hom.left.appTop
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (l (MvPolynomial.X 0))))
  (hs : toSchemeHom i ⁻¹ᵁ Z.obj.left.basicOpen s = ⊥)
  (hscov : ∀ x : point ⟶ Z, pointImage x ∉ Z.obj.left.basicOpen s → ∃ x', x' ≫ i = x)

omit [Smooth W.obj.hom] [Smooth Z.obj.hom] [Smooth Y.obj.hom] in
include I H h0 hsπ hs hscov in
/-- **The cut on a product with the parameters times a further factor** is bijective on the classes
out of the functions of a module with constant direct image whose fibre at the slice is a module in
degree one. -/
theorem bijective_comp_cut_product_of_fibre
    {K : SheafOfModules.{u} (differentialOperatorSheaf (Z.obj ⨯ Y.obj))}
    (hK : IsHolonomicDModule K)
    {θ : SheafOfModules.{u} (differentialOperatorSheaf (prodVariety W Y).obj)}
    (f : (shriekPullback (prodVarietyMap i Y).hom).obj ((singleFunctor _ 0).obj K) ≅
      (singleFunctor _ (1 : ℤ)).obj θ)
    (hKc : constantObjects I.operations (parameterVariety k R)
      ((I.operations.push (prodVarietyFst Z Y ≫ π)).obj
        ⟨(singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf (prodVariety Z Y).obj))
          0).obj K, holonomicComplexes_single _ hK⟩))
    (m : ℕ) :
    Function.Bijective fun x : Ext.{u} (structureModule (Z.obj ⨯ Y.obj)) K m =>
      x.comp (cut ((prod.fst : Z.obj ⨯ Y.obj ⟶ Z.obj).left.appTop s) K) rfl := by
  have := isClosedImmersion_prodVarietyMap i Y
  exact bijective_comp_cut_of_zeros I l φ h0 (W := prodVariety W Y) (Z := prodVariety Z Y)
    (isPullback_prodVarietyMap_factor H) (prodVarietyMap i Y)
    (s := (prod.fst : Z.obj ⨯ Y.obj ⟶ Z.obj).left.appTop s) (by subst hsπ; rfl)
    (preimage_prodVarietyMap_basicOpen (Y := Y) i hs)
    (exists_comp_prodVarietyMap_of_notMem (Y := Y) i hscov) hK f hKc (Y := Z.obj ⨯ Y.obj) rfl
    (s' := (prod.fst : Z.obj ⨯ Y.obj ⟶ Z.obj).left.appTop s) HEq.rfl (K' := K) HEq.rfl m

variable {N : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)}
  (u₀ : N ≅ structureModule Y.obj)

omit [Smooth W.obj.hom] in
include I H h0 hsπ hs hscov u₀ in
/-- **The cut on inverse images along the product of a projection** with a further factor, out of
a source isomorphic to the functions, is bijective. -/
theorem bijective_comp_cut_modulePullback_prodMap (hiq : i ≫ q = 𝟙 W) [Smooth (W.obj ⨯ Y.obj).hom]
    {L : SheafOfModules.{u} (differentialOperatorSheaf (W.obj ⨯ Y.obj))}
    (hL : IsHolonomicDModule L) (m : ℕ) :
    Function.Bijective fun x : Ext.{u}
      (((externalProduct Z.obj Y.obj).obj (structureModule Z.obj)).obj N)
      ((modulePullback (prod.map q.hom (𝟙 Y.obj))).obj L) m =>
        x.comp (cut ((prod.fst : Z.obj ⨯ Y.obj ⟶ Z.obj).left.appTop s) _) rfl := by
  have hd : SmoothOfRelativeDimension 1 (parameterVariety k R).obj.hom :=
    smoothOfRelativeDimension_of_algEquiv l
  have h' := isPullback_prodVarietyMap_factor (Y := Y) H
  obtain ⟨hK, hc⟩ := constant_push_modulePullback I (prodVarietyMap q Y) _ h' 1 (N := L) hL
  have : SmoothOfRelativeDimension 1 (toSchemeHom (prodVarietyMap q Y)) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback h'.flip hd
  obtain ⟨f⟩ := nonempty_holPull_section_iso I (prodVarietyMap i Y) (prodVarietyMap q Y)
    (ObjectProperty.hom_ext _ ((prod.map_map _ _ _ _).trans
      ((congrArg₂ prod.map (congrArg (·.hom) hiq) (Category.comp_id _)).trans prod.map_id_id)))
    1 (holonomicComplexes_single _ hL)
  exact bijective_comp_of_source_iso
    ((((externalProduct Z.obj Y.obj).obj (structureModule Z.obj)).mapIso u₀) ≪≫
      externalProductStructureIso _ _ _ ≪≫ transferPullbackEvalIso _) _
    (bijective_comp_cut_product_of_fibre l I H i φ h0 hsπ hs hscov hK f hc m)

include I H h0 hsπ hs hscov u₀ in
/-- **The cut on a product of modules** is bijective when the product has constant direct image and
the first module has a module in degree one for fibre at the slice. -/
theorem bijective_comp_cut_externalProduct
    {L : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)} (hL : IsHolonomicDModule L)
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} (hM : IsHolonomicDModule M)
    {θ : SheafOfModules.{u} (differentialOperatorSheaf W.obj)}
    (f : haveI := W.property.2.2
      (shriekPullback i.hom).obj ((singleFunctor _ 0).obj L) ≅ (singleFunctor _ (1 : ℤ)).obj θ)
    (hKc : constantObjects I.operations (parameterVariety k R)
      ((I.operations.push (prodVarietyFst Z Y ≫ π)).obj ⟨_, holonomicComplexes_single _
        (isHolonomicDModule_externalProduct (prodVariety Z Y).property.1 hL hM)⟩))
    (m : ℕ) :
    Function.Bijective fun x : Ext.{u}
      (((externalProduct Z.obj Y.obj).obj (structureModule Z.obj)).obj N)
      (((externalProduct Z.obj Y.obj).obj L).obj M) m =>
        x.comp (cut ((prod.fst : Z.obj ⨯ Y.obj ⟶ Z.obj).left.appTop s) _) rfl := by
  have := W.property.2.2
  obtain ⟨g⟩ := nonempty_shriekPullback_prod_map_externalProduct_iso_of_degree
    (T := Y.obj) i.hom 1 M f
  obtain ⟨g'⟩ := nonempty_shriekPullback_iso_of_eq (X := W.obj ⨯ Y.obj)
    (X' := (prodVariety W Y).obj) (Y := Z.obj ⨯ Y.obj) (Y' := (prodVariety Z Y).obj) rfl rfl
    (f' := (prodVarietyMap i Y).hom) HEq.rfl (K' := ((externalProduct Z.obj Y.obj).obj L).obj M)
    HEq.rfl (θ' := ((externalProduct W.obj Y.obj).obj θ).obj M) HEq.rfl g
  exact bijective_comp_of_source_iso
    ((((externalProduct Z.obj Y.obj).obj (structureModule Z.obj)).mapIso u₀) ≪≫
      externalProductStructureIso _ _ _ ≪≫ transferPullbackEvalIso _) _
    (bijective_comp_cut_product_of_fibre l I H i φ h0 hsπ hs hscov
      (isHolonomicDModule_externalProduct (prodVariety Z Y).property.1 hL hM) g' hKc m)

end Product

section Line

variable [Algebra.Smooth k k[X]] (W Y : SmoothVariety k) [Smooth W.obj.hom] [Smooth Y.obj.hom]
  [Smooth (prodVariety W (parameterVariety k k[X])).obj.hom]
  [Smooth ((prodVariety W (parameterVariety k k[X])).obj ⨯ Y.obj).hom] (c : k)

omit [Smooth W.obj.hom] in
/-- **The cut at `t - c` on inverse images along the product of a retraction** onto the slice. -/
theorem bijective_comp_cut_modulePullback_product
    (p : prodVariety W (parameterVariety k k[X]) ⟶ W)
    (h : IsPullback (toSchemeHom p) (toSchemeHom (prodVarietySnd W (parameterVariety k k[X])))
      (toSchemeHom (toPoint W)) (toSchemeHom (toPoint (parameterVariety k k[X]))))
    (hp : rationalSlice (Polynomial.aeval c) W.obj ≫ p.hom = 𝟙 W.obj)
    [Smooth (W.obj ⨯ Y.obj).hom]
    {L : SheafOfModules.{u} (differentialOperatorSheaf (W.obj ⨯ Y.obj))}
    (hL : IsHolonomicDModule L) {r : k[X]} (hr : r = X - C c)
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} (u₀ : N ≅ structureModule Y.obj)
    (m : ℕ) :
    Function.Bijective fun x : Ext.{u}
      (((externalProduct (prodVariety W (parameterVariety k k[X])).obj Y.obj).obj
        (structureModule (prodVariety W (parameterVariety k k[X])).obj)).obj N)
      ((modulePullback (prod.map p.hom (𝟙 Y.obj))).obj L) m =>
        x.comp (cut ((prod.fst : (prodVariety W (parameterVariety k k[X])).obj ⨯ Y.obj ⟶
          (prodVariety W (parameterVariety k k[X])).obj).left.appTop
            (parameterFunction W.obj r)) _) rfl := by
  subst hr
  obtain ⟨J⟩ := nonempty_holonomicInputs (holonomicPreservation.{u + 1} (k := k))
  obtain ⟨l, hl⟩ := exists_lineCoordinate c
  have h0 : (Polynomial.aeval c : k[X] →ₐ[k] k) (X - C c) = 0 := by simp
  let i : W ⟶ prodVariety W (parameterVariety k k[X]) :=
    ObjectProperty.homMk (rationalSlice (Polynomial.aeval c : k[X] →ₐ[k] k) W.obj)
  have : IsClosedImmersion (toSchemeHom i) := isClosedImmersion_rationalSlice _ _
  exact bijective_comp_cut_modulePullback_prodMap l J h i (Polynomial.aeval c)
    (by rw [hl]; exact h0) (s := parameterFunction W.obj (X - C c : k[X]))
    (by rw [hl]; rfl) (preimage_rationalSlice_basicOpen _ h0 W.obj)
    (exists_comp_rationalSlice_eq _ (eq_aeval_of_coordinate_eq_zero c) W) u₀
    (ObjectProperty.hom_ext _ hp) hL m

variable {P : HolonomicPreservation.{u + 1} k} (I : HolonomicInputs P)

omit [Smooth W.obj.hom] in
include I in
/-- **The cut at `t - c` on a product of modules** with constant direct image to the line, the
first with a module in degree one for fibre at `c`. -/
theorem bijective_comp_cut_externalProduct_line
    {L : SheafOfModules.{u} (differentialOperatorSheaf
      (prodVariety W (parameterVariety k k[X])).obj)} (hL : IsHolonomicDModule L)
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} (hM : IsHolonomicDModule M)
    {θ : SheafOfModules.{u} (differentialOperatorSheaf W.obj)}
    (f : haveI := W.property.1; haveI := W.property.2.2
      (shriekPullback (ObjectProperty.homMk (rationalSlice (Polynomial.aeval c : k[X] →ₐ[k] k)
          W.obj) : W ⟶ prodVariety W (parameterVariety k k[X])).hom).obj
        ((singleFunctor _ 0).obj L) ≅ (singleFunctor _ (1 : ℤ)).obj θ)
    (hKc : constantObjects I.operations (parameterVariety k k[X])
      ((I.operations.push (prodVarietyFst (prodVariety W (parameterVariety k k[X])) Y ≫
        prodVarietySnd W (parameterVariety k k[X]))).obj ⟨_, holonomicComplexes_single _
          (isHolonomicDModule_externalProduct
            (prodVariety (prodVariety W (parameterVariety k k[X])) Y).property.1 hL hM)⟩))
    {r : k[X]} (hr : r = X - C c)
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} (u₀ : N ≅ structureModule Y.obj)
    (m : ℕ) :
    Function.Bijective fun x : Ext.{u}
      (((externalProduct (prodVariety W (parameterVariety k k[X])).obj Y.obj).obj
        (structureModule (prodVariety W (parameterVariety k k[X])).obj)).obj N)
      (((externalProduct (prodVariety W (parameterVariety k k[X])).obj Y.obj).obj L).obj M) m =>
        x.comp (cut ((prod.fst : (prodVariety W (parameterVariety k k[X])).obj ⨯ Y.obj ⟶
          (prodVariety W (parameterVariety k k[X])).obj).left.appTop
            (parameterFunction W.obj r)) _) rfl := by
  subst hr
  have := W.property.1
  obtain ⟨l, hl⟩ := exists_lineCoordinate c
  have h0 : (Polynomial.aeval c : k[X] →ₐ[k] k) (X - C c) = 0 := by simp
  let i : W ⟶ prodVariety W (parameterVariety k k[X]) :=
    ObjectProperty.homMk (rationalSlice (Polynomial.aeval c : k[X] →ₐ[k] k) W.obj)
  have : IsClosedImmersion (toSchemeHom i) := isClosedImmersion_rationalSlice _ _
  exact bijective_comp_cut_externalProduct l I (isPullback_prodVariety _ _) i
    (Polynomial.aeval c) (by rw [hl]; exact h0)
    (s := parameterFunction W.obj (X - C c : k[X])) (by rw [hl]; rfl)
    (preimage_rationalSlice_basicOpen _ h0 W.obj)
    (exists_comp_rationalSlice_eq _ (eq_aeval_of_coordinate_eq_zero c) W) u₀ hL hM f hKc m

end Line

end Cuts

section Torsor

attribute [local instance] AlgebraicGeometry.zariskiTopologyPoints smooth_line
  smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver quasiCompact_graphAmbient_baseOver
  MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient smooth_latticeAmbient_jets
  SheafOfModules.hasExt standardDModuleDerived

variable [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (P : BorelTorus k H Λ) (ρ : MatrixRealisation k H) {N a : ℕ}
  (hf : (rootPolynomial (X : k[X]) a).Monic)
  (hfa : (rootPolynomial (X : k[X]) a).natDegree = a)
  {Y : SmoothVariety k}
  [Smooth ((prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj ⨯
    Y.obj).hom]
  [Smooth (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)}
  (hM : IsHolonomicDModule M)
  {O : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)}
  (u₀ : O ≅ structureModule Y.obj)

include hG in
omit [Smooth ((prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj ⨯
    Y.obj).hom] in
/-- The fibre at the origin, on the varieties. -/
theorem nonempty_shriekPullback_graphVariety_origin_iso (A : ρ.SatakeCategory P)
    (hA : HasSatakeLevel ρ P A N) :
    haveI := (graphVariety ρ a (N + a)).property.2.2
    Nonempty ((shriekPullback (ObjectProperty.homMk (rationalSlice
      (Polynomial.aeval (0 : k) : k[X] →ₐ[k] k) _) : graphVariety ρ a (N + a) ⟶
        prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).hom).obj
          ((singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf
            (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj)) 0).obj
              ((familyLift ρ (X ^ N : (k[X])[X]) (rootPolynomial (X : k[X]) a)
                (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa rfl
                  (familyTorsor ρ a (N + a) N (X : k[X]))).obj (StableSystem.obj A.obj N))) ≅
      (singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf
        (graphVariety ρ a (N + a)).obj)) (1 : ℤ)).obj ((graphLift ρ a (N + a)).obj
          ((pushforwardDModule (windowLevelHom ρ N a)).obj (StableSystem.obj A.obj N)))) := by
  obtain ⟨e⟩ := nonempty_shriekPullback_torsorLift_origin_iso hG P ρ hf hfa A hA
  have : QuasiCompact (graphAmbient ρ a (N + a)).hom := (graphVariety ρ a (N + a)).property.2.2
  exact nonempty_shriekPullback_iso_of_eq (X := graphAmbient ρ a (N + a))
    (X' := (graphVariety ρ a (N + a)).obj)
    (Y' := (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj) (by exact rfl)
    (by exact rfl) (by exact HEq.rfl) (by exact HEq.rfl) (by exact HEq.rfl) e

include hG hM u₀ in
/-- **The cut of the lift of an object times a module at the origin.** -/
theorem bijective_comp_cut_torsorPair_origin (A : ρ.SatakeCategory P)
    (hA : HasSatakeLevel ρ P A N) (m : ℕ) :
    Function.Bijective fun x : Ext.{u}
      (((externalProduct (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj
        Y.obj).obj (structureModule _)).obj O)
      (((externalProduct (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj
        Y.obj).obj
          ((familyLift ρ (X ^ N : (k[X])[X]) (rootPolynomial (X : k[X]) a)
            (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa rfl
              (familyTorsor ρ a (N + a) N (X : k[X]))).obj (StableSystem.obj A.obj N))).obj M) m =>
      x.comp (cut ((prod.fst : (prodVariety (graphVariety ρ a (N + a))
          (parameterVariety k k[X])).obj ⨯ Y.obj ⟶
            (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj).left.appTop
        (parameterFunction (graphVariety ρ a (N + a)).obj (X : k[X]))) _) rfl := by
  obtain ⟨J⟩ := nonempty_holonomicInputs (holonomicPreservation.{u + 1} (k := k))
  have : Algebra.Smooth k H := hG.1
  have : Algebra.Smooth k (JetAlgebra k H (2 * a)) := JetAlgebra.smooth k H (2 * a)
  obtain ⟨hA', -⟩ := hA.2 N le_rfl
  obtain ⟨e⟩ := nonempty_shriekPullback_graphVariety_origin_iso hG P ρ hf hfa A hA
  have hL := isHolonomicDModule_familyLift ρ (X ^ N : (k[X])[X]) (rootPolynomial (X : k[X]) a)
    (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa rfl
    (familyTorsor ρ a (N + a) N (X : k[X])) hA'.1
  exact bijective_comp_cut_externalProduct_line (graphVariety ρ a (N + a)) Y
    (0 : k) J hL hM e
    (constant_push_externalProduct_torsorLift hG ρ
      (fun j => (FDComod.exists_weightFrame P.torus (ρ.isComatrix j)).some) a hf hfa J _ rfl
      hA'.1 (isZeroOn_loopFreeOpen ρ hA') hM ⟨_, holonomicComplexes_single _
        (isHolonomicDModule_externalProduct
          (Y := (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj)
          (prodVariety (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X]))
            Y).property.1 hL hM)⟩ (eq_of_heq (heq_singleFunctor_obj
          (X := (prodVariety (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X]))
            Y).obj)
          (Y := (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj ⨯
            Y.obj) rfl HEq.rfl 0)))
    (r := X) (by simp) u₀ m

include hG P in
omit [Smooth ((prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj ⨯
    Y.obj).hom] in
/-- The fibre where the roots are apart, on the varieties. -/
theorem exists_shriekPullback_graphVariety_apart_iso
    [SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (affineJetScheme k H (2 * a)).hom]
    {R' : Type u} [CommRing R'] [Algebra k R'] {s' : R'} {r' q : R'[X]} (hs : IsUnit s')
    (hq : IsRootMultiplier N a s' r' q) (ψ : R' →ₐ[k] k) (c : k) (hψ : ψ s' = c)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : IsHolonomicDModule A) (hoff : IsZeroOn A (loopFreeOpen ρ N)) :
    haveI := (graphVariety ρ a (N + a)).property.2.2
    ∃ θ : SheafOfModules.{u} (differentialOperatorSheaf (graphVariety ρ a (N + a)).obj),
      Nonempty ((shriekPullback (ObjectProperty.homMk (rationalSlice
        (Polynomial.aeval c : k[X] →ₐ[k] k) _) : graphVariety ρ a (N + a) ⟶
          prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).hom).obj
            ((singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf
              (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj)) 0).obj
                ((familyLift ρ (X ^ N : (k[X])[X]) (rootPolynomial (X : k[X]) a)
                  (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa rfl
                    (familyTorsor ρ a (N + a) N (X : k[X]))).obj A)) ≅
        (singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf
          (graphVariety ρ a (N + a)).obj)) (1 : ℤ)).obj θ) := by
  have : Algebra.Smooth k H := hG.1
  have : Algebra.Smooth k (JetAlgebra k H (2 * a)) := JetAlgebra.smooth k H (2 * a)
  obtain ⟨φ, hφ⟩ : ∃ φ : k[X] →ₐ[k] k, φ = Polynomial.aeval c := ⟨_, rfl⟩
  obtain ⟨e⟩ := nonempty_shriekPullback_familyLift_familyTorsor_iso (R := k[X])
    (h := (X ^ N : (k[X])[X])) ρ hs hq ψ
    (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa φ
    (by simp [hφ]) (by simp [rootPolynomial, hψ, hφ]) (smoothOfRelativeDimension_line k) hA hG P
    (s := (X : k[X])) (by simpa [hφ] using hψ.symm) (lineTorsor_inter_closedPoints hG P ρ)
    (isZero_restrictModules_of_isZeroOn fun V hV => hoff V (hV.trans fun x hx hx' => hx
      (closure_mono (Set.image_mono fun _ hg => hg.1) hx')))
    (isZero_homology_lineTorsorLift hG P ρ hf hfa hA hoff)
  rw [Nat.cast_one] at e
  have : QuasiCompact (graphAmbient ρ a (N + a)).hom := (graphVariety ρ a (N + a)).property.2.2
  rw [← hφ]
  exact ⟨_, nonempty_shriekPullback_iso_of_eq (X := graphAmbient ρ a (N + a))
    (X' := (graphVariety ρ a (N + a)).obj)
    (Y' := (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj) (by exact rfl)
    (by exact rfl) (by exact HEq.rfl) (by exact HEq.rfl) (by exact HEq.rfl) e⟩

include hG P hM u₀ in
/-- **The cut of the lift times a module at a point where the roots are apart.** -/
theorem bijective_comp_cut_torsorPair_apart
    [SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (affineJetScheme k H (2 * a)).hom]
    {R' : Type u} [CommRing R'] [Algebra k R'] {s' : R'} {r' q : R'[X]} (hs : IsUnit s')
    (hq : IsRootMultiplier N a s' r' q) (ψ : R' →ₐ[k] k) (c : k) (hψ : ψ s' = c)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : IsHolonomicDModule A) (hoff : IsZeroOn A (loopFreeOpen ρ N)) (m : ℕ) :
    Function.Bijective fun x : Ext.{u}
      (((externalProduct (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj
        Y.obj).obj (structureModule _)).obj O)
      (((externalProduct (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj
        Y.obj).obj
          ((familyLift ρ (X ^ N : (k[X])[X]) (rootPolynomial (X : k[X]) a)
            (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa rfl
              (familyTorsor ρ a (N + a) N (X : k[X]))).obj A)).obj M) m =>
      x.comp (cut ((prod.fst : (prodVariety (graphVariety ρ a (N + a))
          (parameterVariety k k[X])).obj ⨯ Y.obj ⟶
            (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj).left.appTop
        (parameterFunction (graphVariety ρ a (N + a)).obj (X - C c : k[X]))) _) rfl := by
  obtain ⟨J⟩ := nonempty_holonomicInputs (holonomicPreservation.{u + 1} (k := k))
  have : Algebra.Smooth k H := hG.1
  have : Algebra.Smooth k (JetAlgebra k H (2 * a)) := JetAlgebra.smooth k H (2 * a)
  obtain ⟨θ, ⟨e⟩⟩ :=
    exists_shriekPullback_graphVariety_apart_iso hG P ρ hf hfa hs hq ψ c hψ hA hoff
  have hL := isHolonomicDModule_familyLift ρ (X ^ N : (k[X])[X]) (rootPolynomial (X : k[X]) a)
    (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa rfl
    (familyTorsor ρ a (N + a) N (X : k[X])) hA
  exact bijective_comp_cut_externalProduct_line (graphVariety ρ a (N + a)) Y
    c J hL hM e
    (constant_push_externalProduct_torsorLift hG ρ
      (fun j => (FDComod.exists_weightFrame P.torus (ρ.isComatrix j)).some) a hf hfa J _ rfl
      hA hoff hM ⟨_, holonomicComplexes_single _
        (isHolonomicDModule_externalProduct
          (Y := (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj)
          (prodVariety (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X]))
            Y).property.1 hL hM)⟩ (eq_of_heq (heq_singleFunctor_obj
          (X := (prodVariety (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X]))
            Y).obj)
          (Y := (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj ⨯
            Y.obj) rfl HEq.rfl 0)))
    rfl u₀ m

end Torsor

end SatakePackage.LanglandsSatake

end
