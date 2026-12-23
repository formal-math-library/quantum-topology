import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.ChartGenerator
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.SupportedQuasiIso
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.SheafHomPostcomp
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.TensorHomCochains
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ClosedDual.Congr

/-!
# Tensoring cochains with sections, out of the free module on an open

The comparison `T ⊗ Hom(L, I) ⟶ Hom(L, T ⊗ I)`, followed by a map `b : T ⊗ I ⟶ J` of complexes
with two actions, takes `t ⊗ z` to the cochain `z` tensored with `t` and mapped by `b`. At the free
module on an open `U` it is so `b` on the second action in the values on the generator, hence a
quasi-isomorphism over `U` when `b` is one and `T ⊗ -` is exact.

These are the statements of `SixOperations.TensorHomGenerator`, with the composite written out.
The values are computed through adjuncts and the steps are separate lemmas, so that the kernel
compares functors and not the complexes they produce.

## Main results

* `LanglandsSatake.tensorHomComparison_postcomp_generator_apply`
* `LanglandsSatake.quasiIso_supported_tensorHomComparison_postcomp_generator`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite Limits SheafOfModules LanglandsStatement
  CochainComplex

universe u

namespace SatakePackage.LanglandsSatake

open SatakePackage

open ClassicalLanglands _root_.ClassicalLanglands ClassicalLanglands.RelativeBimodule
  _root_.ClassicalLanglands.RelativeBimodule

/-- The adjunct of the adjunct of a transformation into complexes, degree by degree. -/
theorem homEquiv_transpose_f {Z : TopCat.{u}}
    {S S' : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
    {F : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S'} {hF : F.PreservesZeroMorphisms}
    {G : SheafOfModules.{u} S' ⥤ SheafOfModules.{u} S} [F.Additive] [G.Additive] (adj : F ⊣ G)
    {J : Type*} [Category* J] {P : J ⥤ CochainComplex (SheafOfModules.{u} S) ℤ}
    {P' : J ⥤ CochainComplex (SheafOfModules.{u} S') ℤ}
    (τ : P ⟶ P' ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ))
    {σ : P ⋙ @Functor.mapHomologicalComplex _ _ _ _ _ _ _ F hF (ComplexShape.up ℤ) ⟶ P'}
    (hσ : σ = adj.transposeComplexNatTrans τ) (j : J) (n : ℤ) :
    adj.homEquiv ((P.obj j).X n) ((P'.obj j).X n) ((σ.app j).f n) = (τ.app j).f n := by
  subst hσ
  exact (adj.homEquiv _ _).apply_symm_apply _

/-- A composite of transformations of functors into complexes, evaluated on a section. -/
theorem comp_app_f_apply {Z : TopCat.{u}} {S : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
    {J : Type*} [Category* J] {P P' P'' : J ⥤ CochainComplex (SheafOfModules.{u} S) ℤ}
    {σ : P ⟶ P'} (τ : P' ⟶ P'') {j : J} {n : ℤ} {U : Opens Z}
    {x : ((P.obj j).X n).val.obj (op U)} {y : ((P'.obj j).X n).val.obj (op U)}
    (hxy : ((σ.app j).f n).val.app (op U) x = y) :
    (((σ ≫ τ).app j).f n).val.app (op U) x = ((τ.app j).f n).val.app (op U) y :=
  congrArg (((τ.app j).f n).val.app (op U)) hxy

/-- An exact functor may be moved out of the homology of a map before a further functor. -/
theorem isIso_map_homologyMap_map {Z : TopCat.{u}}
    {S S' : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
    (G : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S') [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] {C : Type*} [Category* C] (F : SheafOfModules.{u} S' ⥤ C)
    {K L : HomologicalComplex (SheafOfModules.{u} S) (ComplexShape.up ℤ)} (g : K ⟶ L) (i : ℤ)
    (h : IsIso (F.map (G.map (HomologicalComplex.homologyMap g i)))) :
    IsIso (F.map (HomologicalComplex.homologyMap
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map g) i)) :=
  (NatIso.isIso_map_iff (Functor.isoWhiskerRight (G.mapHomologicalComplexHomologyIso i) F) g).2 h

/-- An exact functor that keeps the maps invertible on stalks keeps quasi-isomorphisms over an
open. -/
theorem quasiIso_supported_map_of_stalks {Z : TopCat.{u}}
    {S S' : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
    (G : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S') [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] {hG : G.PreservesZeroMorphisms}
    (hst : ∀ {M N : SheafOfModules.{u} S} (f : M ⟶ N) (x : Z), IsIso ((stalkAb S x).map f) →
      IsIso ((stalkAb S' x).map (G.map f)))
    {U : Opens Z} {K L : CochainComplex (SheafOfModules.{u} S) ℤ} (g : K ⟶ L)
    (hg : QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
      g)) :
    QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map g)) :=
  quasiIso_map_congr ((quasiIso_supported_iff (U := U)
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map g)).2 fun i x hx =>
    isIso_map_homologyMap_map G (stalkAb S' x) g i (hst _ x ((quasiIso_supported_iff (U := U) g).1
      (quasiIso_map_congr hg rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl) i x hx)))
    rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl

/-- An additive functor keeps its quasi-isomorphisms when the degrees are moved. -/
theorem quasiIso_map_reindexMap {Z : TopCat.{u}}
    {S S' : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
    (G : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S') [G.Additive]
    {K L : CochainComplex (SheafOfModules.{u} S) ℤ} (g : K ⟶ L) (n : ℤ)
    (h : QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map g)) :
    QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map (reindexMap g n)) :=
  quasiIso_reindexMap ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map g) n

section Functor

variable {Z : TopCat.{u}} {S S' : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  (G : HomologicalComplex (SheafOfModules.{u} S) (ComplexShape.up ℤ) ⥤
    HomologicalComplex (SheafOfModules.{u} S') (ComplexShape.up ℤ))
  {K L M N : HomologicalComplex (SheafOfModules.{u} S) (ComplexShape.up ℤ)}

/-- Composing with the inverse of an isomorphism keeps quasi-isomorphisms after a functor. -/
theorem quasiIso_map_comp_inv_of (a : K ⟶ L) (e : M ≅ L) (ha : QuasiIso (G.map a)) :
    QuasiIso (G.map (a ≫ e.inv)) := by
  have : IsIso (G.map e.inv) := Functor.map_isIso G _
  rw [G.map_comp]
  infer_instance

/-- The middle of three maps is a quasi-isomorphism after a functor when the composite and the
first are, if the last is an isomorphism. -/
theorem quasiIso_map_middle (a : K ⟶ L) {b : L ⟶ M} {c : M ⟶ N} {r : K ⟶ N}
    (e : a ≫ b ≫ c = r) (h : QuasiIso (G.map r)) (ha : QuasiIso (G.map a)) (hc : IsIso c) :
    QuasiIso (G.map b) := by
  subst e
  have : IsIso (G.map c) := Functor.map_isIso G _
  rw [G.map_comp, G.map_comp] at h
  have := quasiIso_of_comp_left (G.map a) (G.map b ≫ G.map c)
  exact quasiIso_of_comp_right (G.map b) (G.map c)

/-- A map whose degrees are moved lifts along an isomorphism, keeping quasi-isomorphisms. The
functor may be named in two ways. -/
theorem exists_reindex_lift (F : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S') [F.Additive]
    {G G' : HomologicalComplex (SheafOfModules.{u} S) (ComplexShape.up ℤ) ⥤
      HomologicalComplex (SheafOfModules.{u} S') (ComplexShape.up ℤ)}
    {K N C : CochainComplex (SheafOfModules.{u} S) ℤ} {w : K ⟶ N} {n : ℤ} {v : C ⟶ reindex N n}
    (hv : IsIso v) (hw : IsIso (G.map w)) (hG : G = F.mapHomologicalComplex (ComplexShape.up ℤ))
    (hG' : F.mapHomologicalComplex (ComplexShape.up ℤ) = G') :
    ∃ ω : reindex K n ⟶ C, ω ≫ v = reindexMap w n ∧ QuasiIso (G'.map ω) := by
  subst hG hG'
  exact ⟨reindexMap w n ≫ (asIso v).inv,
    (Category.assoc _ _ _).trans ((congrArg _ (asIso v).inv_hom_id).trans (Category.comp_id _)),
    quasiIso_map_comp_inv_of _ _ (asIso v) (quasiIso_map_reindexMap F w n inferInstance)⟩

end Functor

section Values

variable {Z : TopCat.{u}} {S S' S'' P E' : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  {F : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S'} {hF : F.PreservesZeroMorphisms}

/-- A transformation out of the values of a functor `F`, composed with an isomorphism `v` and
preceded by a quasi-isomorphism `ω`, is one if the composite `r` is, all after a functor `G`. Maps
out of the values of `F` are compared on the sections `value N t x`. -/
theorem quasiIso_map_app_of_values {J : Type*} [Category* J]
    {P₁ : J ⥤ CochainComplex (SheafOfModules.{u} S) ℤ}
    {P₂ : J ⥤ CochainComplex (SheafOfModules.{u} S') ℤ}
    (G : SheafOfModules.{u} S' ⥤ SheafOfModules.{u} S'') [G.Additive] {C : Opens Z → Type*}
    (value : ∀ (N : SheafOfModules.{u} S) {W : Opens Z}, C W → N.val.obj (op W) →
      (F.obj N).val.obj (op W))
    (ext : ∀ {N : SheafOfModules.{u} S} {M : SheafOfModules.{u} S'} {g g' : F.obj N ⟶ M},
      (∀ (W : Opens Z) (t : C W) (x : N.val.obj (op W)),
        g.val.app (op W) (value N t x) = g'.val.app (op W) (value N t x)) → g = g')
    (map_value : ∀ {N N' : SheafOfModules.{u} S} (g : N ⟶ N') {W : Opens Z} (t : C W)
      (x : N.val.obj (op W)),
        (F.map g).val.app (op W) (value N t x) = value N' t (g.val.app (op W) x))
    (τ : P₁ ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ) ⟶ P₂) (j : J)
    {K : CochainComplex (SheafOfModules.{u} S) ℤ} {N : CochainComplex (SheafOfModules.{u} S') ℤ}
    {ω : reindex K 0 ⟶ P₁.obj j} {v : P₂.obj j ⟶ reindex N 0}
    {r : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ N}
    (hω : QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map ω)))
    (hv : IsIso v) (hr : QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map r))
    (h : ∀ (a : ℤ) (W : Opens Z) (t : C W) (x : (K.X (0 + a)).val.obj (op W)),
      (v.f a).val.app (op W) (((τ.app j).f a).val.app (op W)
        (value ((P₁.obj j).X a) t ((ω.f a).val.app (op W) x))) =
          (r.f (0 + a)).val.app (op W) (value (K.X (0 + a)) t x)) :
    QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map (τ.app j)) := by
  refine quasiIso_map_middle _ ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map ω)
    (b := τ.app j) (c := v) (r := reindexMap r 0)
      (HomologicalComplex.hom_ext _ _ fun a => ext (N := K.X (0 + a)) fun W t x => ?_)
      (quasiIso_map_reindexMap _ r 0 hr) hω hv
  exact (congrArg (fun s => (v.f a).val.app (op W) (((τ.app j).f a).val.app (op W) s))
    (map_value (ω.f a) t x)).trans (h a W t x)

/-- Functors that agree on modules give maps of complexes out of either composite. -/
theorem exists_quasiIso_of_natIso {R : SheafOfModules.{u} E' ⥤ SheafOfModules.{u} S}
    {hR : R.PreservesZeroMorphisms} {F' : SheafOfModules.{u} E' ⥤ SheafOfModules.{u} P}
    {hF' : F'.PreservesZeroMorphisms} {R' : SheafOfModules.{u} P ⥤ SheafOfModules.{u} S'}
    {hR' : R'.PreservesZeroMorphisms} (s : F' ⋙ R' ≅ R ⋙ F)
    (G : HomologicalComplex (SheafOfModules.{u} S') (ComplexShape.up ℤ) ⥤
      HomologicalComplex (SheafOfModules.{u} S'') (ComplexShape.up ℤ))
    {I : CochainComplex (SheafOfModules.{u} E') ℤ} {J : CochainComplex (SheafOfModules.{u} P) ℤ}
    {N : CochainComplex (SheafOfModules.{u} S') ℤ}
    (b : (F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj I ⟶ J)
    (w : (R'.mapHomologicalComplex (ComplexShape.up ℤ)).obj J ⟶ N)
    (hb : QuasiIso (G.map ((R'.mapHomologicalComplex (ComplexShape.up ℤ)).map b)))
    (hw : IsIso (G.map w)) :
    ∃ r : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((R.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ⟶ N,
      QuasiIso (G.map r) ∧ ∀ q, r.f q = s.inv.app (I.X q) ≫ R'.map (b.f q) ≫ w.f q := by
  let e : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((R.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ⟶
      (R'.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
    { f := fun q => s.inv.app (I.X q)
      comm' := fun p q _ => (s.inv.naturality (I.d p q)).symm }
  have he' : ∀ q, IsIso (e.f q) := fun q => (s.app (I.X q)).isIso_inv
  have he : IsIso e := HomologicalComplex.Hom.isIso_of_components e
  refine ⟨e ≫ (R'.mapHomologicalComplex (ComplexShape.up ℤ)).map b ≫ w, ?_, fun _ => rfl⟩
  have := Functor.map_isIso G e
  rw [G.map_comp, G.map_comp]
  infer_instance

end Values

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj A.obj}

/-- A map out of the tensor product is its adjunct on the values of sections. -/
theorem tensorValue_of_homEquiv {N : SheafOfModules.{u} A}
    {M : SheafOfModules.{u} (inverseImageRing f R.obj)} {g : T.sheafTensorOnSheaves.obj N ⟶ M}
    {a : N ⟶ T.sheafHom.obj M} (ha : T.sheafTensorAdjunction.homEquiv N M g = a)
    {U : Opens X} (t : T.carrier.obj (op U)) (x : N.val.obj (op U)) :
    g.val.app (op U) (T.tensorValue N t x) =
      (show T.homSections M.val U from a.val.app (op U) x).1 ⟨U, le_refl U⟩ t := by
  subst ha
  exact (congrArg
    (fun ψ => (show T.homSections M.val U from ψ.val.app (op U) x).1 ⟨U, le_refl U⟩ t)
    (T.sheafTensorAdjunction.homEquiv_unit (f := g))).symm

/-- Maps out of a tensor product agreeing on the values of sections are equal. -/
theorem sheafTensor_hom_ext {N : SheafOfModules.{u} A}
    {M : SheafOfModules.{u} (inverseImageRing f R.obj)} {g g' : T.sheafTensorOnSheaves.obj N ⟶ M}
    (h : ∀ (U : Opens X) (t : T.carrier.obj (op U)) (x : N.val.obj (op U)),
      g.val.app (op U) (T.tensorValue N t x) = g'.val.app (op U) (T.tensorValue N t x)) :
    g = g' := by
  refine (T.sheafTensorAdjunction.homEquiv N M).injective ?_
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
    (LinearMap.ext fun x => T.homSections_ext fun V t => ?_))
  have key : ∀ e : T.sheafTensorOnSheaves.obj N ⟶ M,
      (show T.homSections M.val U.unop from
          (T.sheafTensorAdjunction.homEquiv N M e).val.app U x).1 V t =
        e.val.app (op V.1) (T.tensorValue N t (resHom N (show V.1 ≤ U.unop from V.2) x)) :=
    fun e => by
      refine Eq.trans ?_ (tensorValue_of_homEquiv (g := e) rfl t _).symm
      exact (congrArg (fun ψ : T.homSections M.val V.1 => ψ.1 ⟨V.1, le_refl V.1⟩ t)
        (PresheafOfModules.naturality_apply (T.sheafTensorAdjunction.homEquiv N M e).val
          (homOfLE (show V.1 ≤ U.unop from V.2)).op x)).symm
  exact (key g).trans ((h V.1 t _).trans (key g').symm)

/-- The adjunct of a transformation into complexes of homomorphisms out of `T`, on the value of a
section. -/
theorem transpose_tensorValue {J : Type*} [Category* J]
    {P : J ⥤ CochainComplex (SheafOfModules.{u} A) ℤ}
    {P' : J ⥤ CochainComplex (SheafOfModules.{u} (inverseImageRing f R.obj)) ℤ}
    {τ : P ⟶ P' ⋙ T.sheafHom.mapHomologicalComplex (ComplexShape.up ℤ)}
    {σ : P ⋙ T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ) ⟶ P'}
    (hσ : σ = T.sheafTensorAdjunction.transposeComplexNatTrans τ) (j : J) (n : ℤ) {W : Opens X}
    (t : T.carrier.obj (op W)) (x : ((P.obj j).X n).val.obj (op W)) :
    ((σ.app j).f n).val.app (op W) (T.tensorValue ((P.obj j).X n) t x) =
      (show T.homSections ((P'.obj j).X n).val W from
        ((τ.app j).f n).val.app (op W) x).1 ⟨W, le_refl W⟩ t :=
  tensorValue_of_homEquiv (homEquiv_transpose_f T.sheafTensorAdjunction τ hσ j n) t x

variable (T) in
/-- An exact tensor product keeps quasi-isomorphisms over an open. -/
theorem quasiIso_supported_map_sheafTensor [PreservesFiniteLimits T.sheafTensorOnSheaves]
    [PreservesFiniteColimits T.sheafTensorOnSheaves] {U : Opens X}
    {K L : CochainComplex (SheafOfModules.{u} A) ℤ} (g : K ⟶ L)
    (hg : QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
      g)) :
    QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)).map g)) :=
  quasiIso_supported_map_of_stalks T.sheafTensorOnSheaves (fun f x h =>
    (ConcreteCategory.isIso_iff_bijective _).2 (isStalkLocalAlong_sheafTensor T f x
      ((ConcreteCategory.isIso_iff_bijective _).1 h))) g hg

section Generator

variable {S E' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {φ' : A ⟶ E'} {ψ : S ⟶ E'}
  (hcomm : ∀ V r s, φ'.hom.app V r * ψ.hom.app V s = ψ.hom.app V s * φ'.hom.app V r)
  (I' : CochainComplex (SheafOfModules.{u} E') ℤ) (U : Opens X)

/-- Over `U` a complex maps by a quasi-isomorphism to the homomorphisms out of the free module on
`U`, restricting to `U` in the values on the generator. -/
theorem exists_generator_lift :
    ∃ ω : reindex (((SheafOfModules.restrictScalars ψ).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I') 0 ⟶
          (SheafHomComplex.functor hcomm I').obj (op (SheafHomComplex.generatorComplex A U 0)),
      (∀ (a : ℤ) (W : Opens X) (x : (I'.X (0 + a)).val.obj (op W)),
        (SheafHomComplex.generatorValueX hcomm I' (U := U) 0 a).val.app (op W)
          ((ω.f a).val.app (op W) x) = restrictSection (I'.X (0 + a)) inf_le_right x) ∧
        QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
          ω) := by
  let w : ((SheafOfModules.restrictScalars ψ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I' ⟶
    SheafHomComplex.secondTarget I' U ψ := complexToDirectImage U _
  have hv : IsIso (SheafHomComplex.generatorValue hcomm I' (U := U) 0) := inferInstance
  refine (exists_reindex_lift (sectionsSupportedInFunctor U) (w := w)
    (C := (SheafHomComplex.functor hcomm I').obj (op (SheafHomComplex.generatorComplex A U 0)))
    (v := SheafHomComplex.generatorValue hcomm I' (U := U) 0) hv
    (isIso_map_congr (f' := w) (isIso_supported_complexToDirectImage U
      (((SheafOfModules.restrictScalars ψ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I'))
        rfl HEq.rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl) rfl (by rfl)).imp fun ω h =>
      ⟨fun a W x => congrArg (fun g => g.val.app (op W) x) (congrArg (fun g => g.f a) h.1), h.2⟩

end Generator

variable (T) in
/-- An exact tensor product keeps complexes acyclic over an open. -/
theorem acyclic_supported_map_sheafTensor [PreservesFiniteLimits T.sheafTensorOnSheaves]
    [PreservesFiniteColimits T.sheafTensorOnSheaves] {U : Opens X}
    (C : CochainComplex (SheafOfModules.{u} A) ℤ)
    (h : (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      C).Acyclic) :
    (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)).Acyclic := by
  have h₁ := quasiIso_supported_map_sheafTensor T (0 : C ⟶ C)
    (HomologicalComplex.quasiIso_of_acyclic _ h h)
  rw [Functor.map_zero, Functor.map_zero] at h₁
  exact @HomologicalComplex.acyclic_of_quasiIso_zero _ _ _ _ _ _ h₁

variable {K : Type u} [CommRing K] {α : CentralConstants K R} {γ : CentralConstants K A}
  (hT : T.HasConstants (α.pullback f) γ)
  {Q : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {φ₀ π₀ : A.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ π : A ⟶ E}
  (h : IsTensorPair γ.toRingHom γ.toRingHom φ₀ π₀)
  (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)
  {I : CochainComplex (SheafOfModules.{u} E) ℤ}
  {J : CochainComplex (SheafOfModules.{u} (pairSheaf γ (α.pullback f))) ℤ}
  (b : ((secondTensor hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I ⟶ J)
  (L : CochainComplex (SheafOfModules.{u} A) ℤ) (n : ℤ)

/-- The comparison is the adjunct of tensoring cochains with sections. -/
theorem tensorHomComparison_eq : tensorHomComparison @hT h hφ hπ I =
    T.sheafTensorAdjunction.transposeComplexNatTrans (tensorCochainNatTrans @hT h hφ hπ I) := rfl

/-- The comparison on the value of a section is the cochain tensored with it. -/
theorem tensorHomComparison_tensorValue {W : Opens X} (t : T.carrier.obj (op W))
    (z : SheafHomComplex.Sections I L n φ W) :
    (((tensorHomComparison @hT h hφ hπ I).app (op L)).f n).val.app (op W)
        (T.tensorValue (((SheafHomComplex.functor (fun V => h.map_mul_comm hφ hπ V.unop) I).obj
          (op L)).X n) t z) = tensorCochainValue @hT h hφ hπ I L (le_refl W) z t :=
  transpose_tensorValue (tensorHomComparison_eq @hT h hφ hπ) (op L) n t z

/-- Followed by a map of targets it is that cochain, mapped. -/
theorem tensorHomComparison_postcomp_tensorValue {W : Opens X} (t : T.carrier.obj (op W))
    (z : SheafHomComplex.Sections I L n φ W) :
    (((tensorHomComparison @hT h hφ hπ I ≫
      SheafHomComplex.postcomp (pairFirst_mul_pairSecond γ (α.pullback f)) b).app
        (op L)).f n).val.app (op W) (T.tensorValue
          (((SheafHomComplex.functor (fun V => h.map_mul_comm hφ hπ V.unop) I).obj (op L)).X n)
            t z) =
      (((SheafHomComplex.postcomp (pairFirst_mul_pairSecond γ (α.pullback f)) b).app
        (op L)).f n).val.app (op W) (tensorCochainValue @hT h hφ hπ I L (le_refl W) z t) :=
  comp_app_f_apply (SheafHomComplex.postcomp (pairFirst_mul_pairSecond γ (α.pullback f)) b)
    (tensorHomComparison_tensorValue @hT h hφ hπ L n t z)

variable (U : Opens X)

/-- The value on the generator of a cochain tensored with a section and mapped by `b`. -/
theorem valueAt_tensorCochainValue_comp {W : Opens X} (t : T.carrier.obj (op W)) {a m : ℤ}
    (hm : 0 + a = m)
    (z : SheafHomComplex.Sections I (SheafHomComplex.generatorComplex A U 0) a φ W)
    (x : (I.X m).val.obj (op W))
    (hz : SheafHomComplex.valueAt I W z m hm = restrictSection (I.X m) inf_le_right x) :
    SheafHomComplex.valueAt J W ((tensorCochainValue hT h hφ hπ I _ (le_refl W) z t).comp
        (HomComplex.Cochain.ofHom (SheafHomComplex.targetMap b W)) (add_zero a)) m hm =
      restrictSection (J.X m) (inf_le_right : U ⊓ W ≤ W)
        ((b.f m).val.app (op W) (show ((secondTensor hT h hφ hπ).obj (I.X m)).val.obj (op W) from
          T.tensorValue ((SheafOfModules.restrictScalars π).obj (I.X m)) t x)) := by
  let N := (SheafOfModules.restrictScalars π).obj (I.X m)
  let y : (I.X m).val.obj (op (W ⊓ U)) :=
    (z.v 0 m hm).val.app (op U) (SheafHomComplex.generator U 0)
  have hv : ((tensorCochainValue hT h hφ hπ I _ (le_refl W) z t).comp
        (HomComplex.Cochain.ofHom (SheafHomComplex.targetMap b W)) (add_zero a)).v 0 m hm =
      (z.v 0 m hm ≫ (SheafHomComplex.targetRestrict φ I (le_refl W) ≫
        tensorTarget hT h hφ hπ I t).f m) ≫ (SheafHomComplex.targetMap b W).f m := by
    rw [HomComplex.Cochain.comp_zero_cochain_v, tensorCochainValue_v, HomComplex.Cochain.ofHom_v]
  refine (congrArg (fun g : (SheafHomComplex.generatorComplex A U 0).X 0 ⟶
      (SheafHomComplex.target (pairFirst γ (α.pullback f)) J W).X m =>
    restrictSection (J.X m) (le_inf inf_le_right inf_le_left : U ⊓ W ≤ W ⊓ U)
      (g.val.app (op U) (SheafHomComplex.generator U 0))) hv).trans ?_
  refine (restrictSection_app (b.f m) _ _).trans ?_
  refine Eq.trans ?_ (restrictSection_app (b.f m) (inf_le_right : U ⊓ W ≤ W) _).symm
  refine congrArg ((b.f m).val.app (op (U ⊓ W))) ?_
  refine (resHom_tensorValue (T := T) (N := N) (le_inf inf_le_right inf_le_left : U ⊓ W ≤ W ⊓ U)
    _ _).trans ?_
  refine Eq.trans ?_ (resHom_tensorValue (T := T) (N := N) (inf_le_right : U ⊓ W ≤ W) t x).symm
  refine congrArg₂ (fun s r => T.tensorValue N s r) (T.res_comp _ _ t).symm ?_
  exact ((restrictSection_restrictSection (I.X m) _ _ y).trans hz)

/-- At the free module on `U` the comparison followed by `b` is `b` on the second action. -/
theorem tensorHomComparison_postcomp_generator_apply (a : ℤ) {W : Opens X}
    (t : T.carrier.obj (op W))
    (z : SheafHomComplex.Sections I (SheafHomComplex.generatorComplex A U 0) a φ W)
    (x : (I.X (0 + a)).val.obj (op W))
    (hz : SheafHomComplex.valueAt I W z (0 + a) rfl =
      restrictSection (I.X (0 + a)) inf_le_right x) :
    (SheafHomComplex.generatorValueX (pairFirst_mul_pairSecond γ (α.pullback f)) J (U := U) 0
      a).val.app (op W) ((((tensorHomComparison @hT h hφ hπ I ≫
        SheafHomComplex.postcomp (pairFirst_mul_pairSecond γ (α.pullback f)) b).app
          (op (SheafHomComplex.generatorComplex A U 0))).f a).val.app (op W) (T.tensorValue
            (((SheafHomComplex.functor (fun V => h.map_mul_comm hφ hπ V.unop) I).obj
              (op (SheafHomComplex.generatorComplex A U 0))).X a) t z)) =
      restrictSection (J.X (0 + a)) (inf_le_right : U ⊓ W ≤ W)
        ((b.f (0 + a)).val.app (op W) (show ((secondTensor @hT h hφ hπ).obj
          (I.X (0 + a))).val.obj (op W) from
            T.tensorValue ((SheafOfModules.restrictScalars π).obj (I.X (0 + a))) t x)) :=
  (congrArg ((SheafHomComplex.generatorValueX (pairFirst_mul_pairSecond γ (α.pullback f)) J
    (U := U) 0 a).val.app (op W))
      (tensorHomComparison_postcomp_tensorValue @hT h hφ hπ b _ a t z)).trans
    (valueAt_tensorCochainValue_comp @hT h hφ hπ b U t rfl z x hz)

include hπ in
/-- **At the free module on `U` it is a quasi-isomorphism over `U`.** -/
theorem quasiIso_supported_tensorHomComparison_postcomp_generator
    [PreservesFiniteLimits T.sheafTensorOnSheaves]
    [PreservesFiniteColimits T.sheafTensorOnSheaves]
    (hb : QuasiIso (((SheafOfModules.restrictScalars
      (pairSecond γ (α.pullback f))).mapHomologicalComplex (ComplexShape.up ℤ)).map b)) :
    QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((tensorHomComparison @hT h hφ hπ I ≫
        SheafHomComplex.postcomp (pairFirst_mul_pairSecond γ (α.pullback f)) b).app
          (op (SheafHomComplex.generatorComplex A U 0)))) := by
  obtain ⟨ω, hω, hω'⟩ := exists_generator_lift (fun V => h.map_mul_comm hφ hπ V.unop) I U
  obtain ⟨r, hr, hr'⟩ := exists_quasiIso_of_natIso (secondTensorIso @hT h hφ hπ)
    ((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)) b
    (N := SheafHomComplex.secondTarget J U (pairSecond γ (α.pullback f)))
    (complexToDirectImage U _)
    (by refine quasiIso_map_congr (SheafHomComplex.quasiIso_supported_map (U := U)
          (((SheafOfModules.restrictScalars (pairSecond γ (α.pullback f))).mapHomologicalComplex
            (ComplexShape.up ℤ)).map b) (quasiIso_map_congr hb ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_))
              ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl)
    (by refine isIso_map_congr (isIso_supported_complexToDirectImage U
          (((SheafOfModules.restrictScalars (pairSecond γ (α.pullback f))).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj J))
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl)
  have hv : IsIso (SheafHomComplex.generatorValue (pairFirst_mul_pairSecond γ (α.pullback f)) J
    (U := U) 0) := inferInstance
  refine quasiIso_map_app_of_values (sectionsSupportedInFunctor U)
    (C := fun W => T.carrier.obj (op W)) (fun N _ t x => T.tensorValue N t x)
    sheafTensor_hom_ext (fun g _ t x => map_tensorValue g t x) _
    (op (SheafHomComplex.generatorComplex A U 0))
    (quasiIso_supported_map_sheafTensor T ω hω') hv hr fun a W t x => ?_
  refine (tensorHomComparison_postcomp_generator_apply @hT h hφ hπ b U a t _ x (hω a W x)).trans ?_
  exact congrArg (fun m => m.val.app (op W) (T.tensorValue _ t x)) (hr' (0 + a)).symm

end SatakePackage.LanglandsSatake

end
