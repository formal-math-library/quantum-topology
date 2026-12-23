import Canon.ClassicalLanglands.DModule.SheafHomComplex
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.EmbeddingLift
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.TensorSection

/-!
# Tensor products of complexes of homomorphisms into complexes with two actions

For a complex `I` of modules over `A ⊗ A` and a complex `K` of `A`-modules, tensoring with
sections of `T` gives a map from `T ⊗ Hom_A(K, I)`, the tensor product for the second action, to
`Hom_A(K, T ⊗ I)`, natural in `K`.

## Main definitions

* `ClassicalLanglands.RelativeBimodule.tensorEval`
* `ClassicalLanglands.RelativeBimodule.tensorCochainNatTrans`
* `ClassicalLanglands.RelativeBimodule.tensorHomComparison`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite Limits SheafOfModules LanglandsStatement
  CochainComplex

universe v v' v'' u u' u''

namespace SatakePackage

/-- Addition of integers can be cancelled. -/
private theorem integerCancel : IsRightCancelAdd ℤ :=
  inferInstance

end SatakePackage

namespace SatakePackage.CategoryTheory.Adjunction

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (adj : F ⊣ G) {J : Type u''}
  [Category.{v''} J] {P : J ⥤ CochainComplex C ℤ} {P' : J ⥤ CochainComplex D ℤ}

omit [F.Additive] in
/-- A transformation into the image of a functor of complexes, natural degree by degree. -/
def natTransOfDegreewise (app : ∀ j, P.obj j ⟶ (G.mapHomologicalComplex _).obj (P'.obj j))
    (h : ∀ {j j' : J} (g : j ⟶ j') (n : ℤ),
      (P.map g).f n ≫ (app j').f n = (app j).f n ≫ G.map ((P'.map g).f n)) :
    P ⟶ P' ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ) where
  app := app
  naturality _ _ g := HomologicalComplex.hom_ext _ _ fun n => h g n

/-- The adjunct of a natural transformation into complexes, degree by degree. -/
def transposeComplexNatTrans (τ : P ⟶ P' ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ)) :
    P ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ) ⟶ P' where
  app j := adj.transposeComplexHom (τ.app j)
  naturality {j j'} g := HomologicalComplex.hom_ext _ _ fun n => by
    refine (adj.homEquiv_naturality_left_symm _ _).symm.trans ?_
    refine (congrArg (adj.homEquiv _ _).symm
      (congrArg (fun φ => HomologicalComplex.Hom.f φ n) (τ.naturality g))).trans ?_
    exact adj.homEquiv_naturality_right_symm _ _

end SatakePackage.CategoryTheory.Adjunction

namespace SatakePackage.ClassicalLanglands.RelativeBimodule

open _root_.ClassicalLanglands

open SatakePackage

section Family

attribute [local instance 10000] integerCancel

variable {X : TopCat.{u}} {S A E E' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (T : RelativeBimodule (𝟙 X) S.obj A.obj) {φ π : A ⟶ E} {φ' : A ⟶ E'} {ψ' : S ⟶ E'}
  (hc : ∀ U r s, φ.hom.app U r * π.hom.app U s = π.hom.app U s * φ.hom.app U r)
  (hc' : ∀ U r s, φ'.hom.app U r * ψ'.hom.app U s = ψ'.hom.app U s * φ'.hom.app U r)
  (I : CochainComplex (SheafOfModules.{u} E) ℤ) (I' : CochainComplex (SheafOfModules.{u} E') ℤ)

/-- Maps between the targets of cochains, one for each section of a bimodule, compatible with
restriction and with the actions on the section. -/
structure TargetFamily where
  /-- The map of a section. -/
  map {U : Opens X} (t : T.carrier.obj (op U)) :
    SheafHomComplex.target φ I U ⟶ SheafHomComplex.target φ' I' U
  map_add' {U : Opens X} (t t' : T.carrier.obj (op U)) : map (t + t') = map t + map t'
  restrict_map {U U' : Opens X} (i : U' ≤ U) (t : T.carrier.obj (op U)) :
    SheafHomComplex.targetRestrict φ I i ≫ map (T.res (homOfLE i) t) =
      map t ≫ SheafHomComplex.targetRestrict φ' I' i
  action_map {U : Opens X} (r : A.obj.obj (op U)) (t : T.carrier.obj (op U)) :
    SheafHomComplex.targetAction hc I U r ≫ map t =
      map (T.act (U := U) (V := U) (le_refl U) (MulOpposite.op r) t)
  map_smul' {U : Opens X} (s : S.obj.obj (op U)) (t : T.carrier.obj (op U)) :
    map (s • t) = map t ≫ SheafHomComplex.targetAction hc' I' U s

namespace TargetFamily

variable {T hc hc' I I'} (θ : TargetFamily T hc hc' I I') {U U' : Opens X}
  (L : CochainComplex (SheafOfModules.{u} A) ℤ)

/-- A cochain followed by the map of a section over a smaller open. -/
def value {V : Opens X} {n : ℤ} (i : U ≤ V) (z : SheafHomComplex.Sections I L n φ V) :
    T.carrier.obj (op U) →+ SheafHomComplex.Sections I' L n φ' U :=
  AddMonoidHom.mk' (fun t => (SheafHomComplex.restrictCochain I L n i z).comp
    (HomComplex.Cochain.ofHom (θ.map t)) (add_zero n)) fun t t' => by
      rw [θ.map_add', HomComplex.Cochain.ofHom_add, HomComplex.Cochain.comp_add]

theorem value_v {V : Opens X} {n : ℤ} (i : U ≤ V) (z : SheafHomComplex.Sections I L n φ V)
    (t : T.carrier.obj (op U)) (p q : ℤ) (hpq : p + n = q) :
    (θ.value L i z t).v p q hpq =
      z.v p q hpq ≫ (SheafHomComplex.targetRestrict φ I i ≫ θ.map t).f q := by
  refine (HomComplex.Cochain.comp_zero_cochain_v _ _ _ _ _).trans ?_
  rw [SheafHomComplex.restrictCochain_v, HomComplex.Cochain.ofHom_v, HomologicalComplex.comp_f,
    Category.assoc]

theorem value_smul {V : Opens X} {n : ℤ} (i : U ≤ V) (z : SheafHomComplex.Sections I L n φ V)
    (s : S.obj.obj (op U)) (t : T.carrier.obj (op U)) :
    θ.value L i z (s • t) = (θ.value L i z t).comp
      (HomComplex.Cochain.ofHom (SheafHomComplex.targetAction hc' I' U s)) (add_zero n) :=
  HomComplex.Cochain.ext _ _ fun p q hpq => by
    rw [HomComplex.Cochain.comp_zero_cochain_v, HomComplex.Cochain.ofHom_v, value_v,
      value_v, map_smul', ← Category.assoc]
    simp only [HomologicalComplex.comp_f, Category.assoc]

theorem restrict_value {V : Opens X} {n : ℤ} (i : U ≤ V) (j : U' ≤ U)
    (z : SheafHomComplex.Sections I L n φ V) (t : T.carrier.obj (op U)) :
    SheafHomComplex.restrictCochain I' L n j (θ.value L i z t) =
      θ.value L (j.trans i) z (T.res (homOfLE j) t) :=
  HomComplex.Cochain.ext _ _ fun p q hpq => by
    rw [SheafHomComplex.restrictCochain_v, value_v, value_v,
      ← SheafHomComplex.targetRestrict_trans I i j, Category.assoc, Category.assoc,
      ← HomologicalComplex.comp_f, Category.assoc, restrict_map]

theorem value_restrict {V W : Opens X} {n : ℤ} (i : U ≤ W) (j : W ≤ V)
    (z : SheafHomComplex.Sections I L n φ V) (t : T.carrier.obj (op U)) :
    θ.value L i (SheafHomComplex.restrictCochain I L n j z) t = θ.value L (i.trans j) z t :=
  HomComplex.Cochain.ext _ _ fun p q hpq => by
    rw [value_v, value_v, SheafHomComplex.restrictCochain_v,
      ← SheafHomComplex.targetRestrict_trans I j i, Category.assoc]
    simp only [HomologicalComplex.comp_f, Category.assoc]

theorem value_action {V : Opens X} {n : ℤ} (i : U ≤ V) (r : A.obj.obj (op V))
    (z : SheafHomComplex.Sections I L n φ V) (t : T.carrier.obj (op U)) :
    θ.value L i (z.comp (HomComplex.Cochain.ofHom
        (SheafHomComplex.targetAction hc I V r)) (add_zero n)) t =
      θ.value L i z
        (T.act (V := V) (show U ≤ (Opens.map (𝟙 X)).obj V from i) (MulOpposite.op r) t) := by
  have e : T.act (U := U) (V := U) (le_refl U)
      (MulOpposite.op (A.obj.map (homOfLE i).op r)) t =
        T.act (V := V) (show U ≤ (Opens.map (𝟙 X)).obj V from i) (MulOpposite.op r) t :=
    T.act_map_right (homOfLE i) _ r t
  refine HomComplex.Cochain.ext _ _ fun p q hpq => ?_
  rw [value_v, value_v, HomComplex.Cochain.comp_zero_cochain_v,
    HomComplex.Cochain.ofHom_v, ← e, ← action_map, Category.assoc,
    ← HomologicalComplex.comp_f, ← Category.assoc (SheafHomComplex.targetAction _ _ _ _),
    SheafHomComplex.targetAction_restrict, Category.assoc]

/-- A cochain, as a homomorphism out of the bimodule into cochains. -/
def cochainSection {V : Opens X} {n : ℤ} (z : SheafHomComplex.Sections I L n φ V) :
    T.homSections (SheafHomComplex.cochainObj hc' I' L n) V :=
  ⟨fun U => LinearMap.mk (θ.value L (show U.1 ≤ V from U.2) z).toAddHom
      (θ.value_smul L (show U.1 ≤ V from U.2) z),
    fun U _ i t => (θ.restrict_value L (show U.1 ≤ V from U.2) i.le z t).symm⟩

/-- The maps of sections on cochains, in one degree. -/
def cochain (n : ℤ) : SheafHomComplex.cochainSheaf hc I L n ⟶
    T.sheafHom.obj (SheafHomComplex.cochainSheaf hc' I' L n) :=
  homOfApp
    (fun V => AddMonoidHom.mk' (fun z : SheafHomComplex.Sections I L n φ V =>
        θ.cochainSection L z)
      fun z z' => T.homSections_ext fun U t =>
        (congrArg (fun c : SheafHomComplex.Sections I L n φ U.1 =>
          c.comp (HomComplex.Cochain.ofHom (θ.map t)) (add_zero n))
            (map_add (SheafHomComplex.restrictCochain I L n (show U.1 ≤ V from U.2)) z z')).trans
              (HomComplex.Cochain.add_comp _ _ _ _))
    (fun {_ W'} i z => T.homSections_ext fun U t =>
      θ.value_restrict L (show U.1 ≤ W' from U.2) i z t)
    fun V r z => T.homSections_ext fun U t =>
      θ.value_action L (show U.1 ≤ V from U.2) r z t

/-- The maps of sections on cochains, as a map of complexes. -/
def cochainMap : SheafHomComplex.complex hc I L ⟶
    (T.sheafHom.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (SheafHomComplex.complex hc' I' L) where
  f n := θ.cochain L n
  comm' n m _ := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext
    (LinearMap.ext fun z : SheafHomComplex.Sections I L n φ V.unop =>
      T.homSections_ext fun U t =>
        (HomComplex.δ_comp_ofHom (SheafHomComplex.restrictCochain I L n
          (show U.1 ≤ V.unop from U.2) z) (θ.map t) m).trans
          (congrArg (fun c : SheafHomComplex.Sections I L m φ U.1 =>
            c.comp (HomComplex.Cochain.ofHom (θ.map t)) (add_zero m))
            (SheafHomComplex.δ_restrictCochain I L n m _ z))))

variable {L} in
theorem value_precomp {L' : CochainComplex (SheafOfModules.{u} A) ℤ} (g : L ⟶ L')
    {V : Opens X} {n : ℤ} (i : U ≤ V) (z : SheafHomComplex.Sections I L' n φ V)
    (t : T.carrier.obj (op U)) :
    θ.value L i ((HomComplex.Cochain.ofHom g).comp z (zero_add n)) t =
      (HomComplex.Cochain.ofHom g).comp (θ.value L' i z t) (zero_add n) :=
  HomComplex.Cochain.ext _ _ fun p q hpq => by
    rw [value_v, HomComplex.Cochain.zero_cochain_comp_v,
      HomComplex.Cochain.zero_cochain_comp_v, value_v, Category.assoc]

variable {L} in
theorem precomp_cochain {L' : CochainComplex (SheafOfModules.{u} A) ℤ} (g : L ⟶ L') (n : ℤ) :
    SheafHomComplex.precomp hc I g n ≫ θ.cochain L n =
      θ.cochain L' n ≫ T.sheafHom.map (SheafHomComplex.precomp hc' I' g n) :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext
    (LinearMap.ext fun z : SheafHomComplex.Sections I L' n φ V.unop =>
      T.homSections_ext fun U t => θ.value_precomp g (show U.1 ≤ V.unop from U.2) z t))

/-- The maps of sections on cochains, natural in the source. -/
def natTrans : SheafHomComplex.functor hc I ⟶
    SheafHomComplex.functor hc' I' ⋙ T.sheafHom.mapHomologicalComplex (ComplexShape.up ℤ) :=
  CategoryTheory.Adjunction.natTransOfDegreewise (fun L => θ.cochainMap L.unop)
    fun g n => θ.precomp_cochain g.unop n

end TargetFamily

end Family

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {K : Type u} [CommRing K]
  {α : CentralConstants K R} {γ : CentralConstants K A}
  {T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj A.obj}
  (hT : T.HasConstants (α.pullback f) γ)
  {Q : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {φ₀ π₀ : A.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ π : A ⟶ E}
  (h : IsTensorPair γ.toRingHom γ.toRingHom φ₀ π₀)
  (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)

section Instances

attribute [local instance 10000] integerCancel

private theorem preservesZeroMorphisms_secondTensor :
    (secondTensor @hT h hφ hπ).PreservesZeroMorphisms :=
  have : (secondTensor @hT h hφ hπ).Additive := IsTensorPair.liftFunctor_additive ..
  Functor.preservesZeroMorphisms_of_additive _

attribute [local instance 10000] preservesZeroMorphisms_secondTensor

/-- `m ↦ t ⊗ m` on the opens inside the one of `t`, linear for the first action. -/
def tensorEval (M : SheafOfModules.{u} E) {U : Opens X} (t : T.carrier.obj (op U)) :
    (openDirectImage U).obj ((SheafOfModules.restrictScalars φ).obj M) ⟶
      (openDirectImage U).obj ((SheafOfModules.restrictScalars (pairFirst γ (α.pullback f))).obj
        ((secondTensor @hT h hφ hπ).obj M)) :=
  homOfApp
    (M := (openDirectImage U).obj ((SheafOfModules.restrictScalars φ).obj M))
    (N := (openDirectImage U).obj ((SheafOfModules.restrictScalars (pairFirst γ (α.pullback f))).obj
      ((secondTensor @hT h hφ hπ).obj M)))
    (fun W => T.tensorValue ((SheafOfModules.restrictScalars π).obj M)
      (T.res (homOfLE (inf_le_left : U ⊓ W ≤ U)) t))
    (fun {W W'} i (x : M.val.obj (op (U ⊓ W))) => by
      refine Eq.trans ?_ (resHom_tensorValue (T := T)
        (N := (SheafOfModules.restrictScalars π).obj M) (inf_le_inf_left U i) _ x).symm
      rw [← T.res_comp]
      rfl)
    fun W r (x : M.val.obj (op (U ⊓ W))) =>
      (tensorValue_action (T := T) (h.symm.moduleAction hπ hφ M)
        (A.obj.map (homOfLE (inf_le_right : U ⊓ W ≤ W)).op r) _ x).trans
        ((isTensorPair_pairPresheaf γ (α.pullback f)).symm.liftModule_smul_right
          (toE := toPairSheaf γ (α.pullback f)) (π := (pairFirst γ (α.pullback f))) _ _ rfl (U ⊓ W)
          (A.obj.map (homOfLE (inf_le_right : U ⊓ W ≤ W)).op r) _).symm

variable {M M' : SheafOfModules.{u} E} {U U' : Opens X}

theorem tensorEval_natural (g : M ⟶ M') (t : T.carrier.obj (op U)) :
    (openDirectImage U).map ((SheafOfModules.restrictScalars φ).map g) ≫
        tensorEval @hT h hφ hπ M' t =
      tensorEval @hT h hφ hπ M t ≫ (openDirectImage U).map
        ((SheafOfModules.restrictScalars (pairFirst γ (α.pullback f))).map
            ((secondTensor @hT h hφ hπ).map g)) :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext
    (LinearMap.ext fun x => (map_tensorValue (T := T) ((SheafOfModules.restrictScalars π).map g)
      (T.res (homOfLE (inf_le_left : U ⊓ W.unop ≤ U)) t) x).symm))

/-- Tensoring with a section, on the targets of cochains. -/
def tensorTarget (I : CochainComplex (SheafOfModules.{u} E) ℤ) (t : T.carrier.obj (op U)) :
    SheafHomComplex.target φ I U ⟶ SheafHomComplex.target (pairFirst γ (α.pullback f))
      (((secondTensor @hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) U where
  f q := tensorEval @hT h hφ hπ (I.X q) t
  comm' p q _ := (tensorEval_natural @hT h hφ hπ (I.d p q) t).symm

variable (I : CochainComplex (SheafOfModules.{u} E) ℤ)

theorem tensorTarget_add (t t' : T.carrier.obj (op U)) :
    tensorTarget @hT h hφ hπ I (t + t') =
      tensorTarget @hT h hφ hπ I t + tensorTarget @hT h hφ hπ I t' :=
  HomologicalComplex.hom_ext _ _ fun q => SheafOfModules.hom_ext (PresheafOfModules.hom_ext
    fun W => ModuleCat.hom_ext (LinearMap.ext fun x =>
      (congrArg (fun s => T.tensorValue ((SheafOfModules.restrictScalars π).obj (I.X q)) s
          (show (I.X q).val.obj (op (U ⊓ W.unop)) from x))
        (map_add (T.res (homOfLE (inf_le_left : U ⊓ W.unop ≤ U))) t t')).trans
          (tensorValue_add (T := T) (N := (SheafOfModules.restrictScalars π).obj (I.X q)) _ _ _)))

theorem tensorTarget_restrict (i : U' ≤ U) (t : T.carrier.obj (op U)) :
    SheafHomComplex.targetRestrict φ I i ≫ tensorTarget @hT h hφ hπ I (T.res (homOfLE i) t) =
      tensorTarget @hT h hφ hπ I t ≫ SheafHomComplex.targetRestrict (pairFirst γ
          (α.pullback f)) _ i :=
  HomologicalComplex.hom_ext _ _ fun q => SheafOfModules.hom_ext (PresheafOfModules.hom_ext
    fun W => ModuleCat.hom_ext (LinearMap.ext fun x => by
      refine Eq.trans ?_ (resHom_tensorValue (T := T)
        (N := (SheafOfModules.restrictScalars π).obj (I.X q)) (inf_le_inf_right W.unop i)
        (T.res (homOfLE (inf_le_left : U ⊓ W.unop ≤ U)) t)
        (show (I.X q).val.obj (op (U ⊓ W.unop)) from x)).symm
      rw [← T.res_comp]
      refine congrArg (fun s => T.tensorValue _ s _) ?_
      exact (T.res_comp (homOfLE i) (homOfLE inf_le_left) t).symm))

theorem targetAction_tensorTarget (r : A.obj.obj (op U)) (t : T.carrier.obj (op U)) :
    SheafHomComplex.targetAction (fun V => h.map_mul_comm hφ hπ V.unop) I U r ≫
        tensorTarget @hT h hφ hπ I t =
      tensorTarget @hT h hφ hπ I
        (T.act (U := U) (V := U) (le_refl U) (MulOpposite.op r) t) :=
  HomologicalComplex.hom_ext _ _ fun q => SheafOfModules.hom_ext (PresheafOfModules.hom_ext
    fun W => ModuleCat.hom_ext (LinearMap.ext fun x => by
      refine (tensorValue_act (T := T) (N := (SheafOfModules.restrictScalars π).obj (I.X q))
        (A.obj.map (homOfLE (inf_le_left : U ⊓ W.unop ≤ U)).op r) _
        (show (I.X q).val.obj (op (U ⊓ W.unop)) from x)).trans ?_
      refine congrArg (fun s => T.tensorValue _ s _) ?_
      exact (T.act_map_right (homOfLE (inf_le_left : U ⊓ W.unop ≤ U)) (le_refl _) r _).trans
        (T.res_act (homOfLE (inf_le_left : U ⊓ W.unop ≤ U)) (V := U) (le_refl U) r t).symm))

theorem tensorTarget_smul (s : (inverseImageRing f R.obj).obj.obj (op U))
    (t : T.carrier.obj (op U)) :
    tensorTarget @hT h hφ hπ I (s • t) = tensorTarget @hT h hφ hπ I t ≫
      SheafHomComplex.targetAction (ψ := (pairSecond γ (α.pullback f))) (pairFirst_mul_pairSecond γ
          (α.pullback f)) _ U s :=
  HomologicalComplex.hom_ext _ _ fun q => SheafOfModules.hom_ext (PresheafOfModules.hom_ext
    fun W => ModuleCat.hom_ext (LinearMap.ext fun x => by
      refine (congrArg (fun s => T.tensorValue ((SheafOfModules.restrictScalars π).obj (I.X q)) s
        (show (I.X q).val.obj (op (U ⊓ W.unop)) from x))
          (T.res_smul (homOfLE (inf_le_left : U ⊓ W.unop ≤ U)) s t)).trans ?_
      refine (tensorValue_smul (T := T) _ _ _).trans ?_
      exact ((isTensorPair_pairPresheaf γ (α.pullback f)).symm.liftModule_smul_left
        (toE := toPairSheaf γ (α.pullback f)) (φ := (pairSecond γ (α.pullback f))) _ _ rfl
            (U ⊓ W.unop) _ _).symm))

/-- Tensoring with sections, as a family of maps of the targets of cochains. -/
def tensorFamily : TargetFamily T (fun V => h.map_mul_comm hφ hπ V.unop)
    (φ' := pairFirst γ (α.pullback f)) (ψ' := pairSecond γ (α.pullback f))
    (pairFirst_mul_pairSecond γ (α.pullback f)) I
    (((secondTensor @hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) where
  map t := tensorTarget @hT h hφ hπ I t
  map_add' t t' := tensorTarget_add @hT h hφ hπ I t t'
  restrict_map i t := tensorTarget_restrict @hT h hφ hπ I i t
  action_map r t := targetAction_tensorTarget @hT h hφ hπ I r t
  map_smul' s t := tensorTarget_smul @hT h hφ hπ I s t

end Instances

variable {U : Opens X} (I : CochainComplex (SheafOfModules.{u} E) ℤ)
  (L : CochainComplex (SheafOfModules.{u} A) ℤ)

/-- A cochain followed by tensoring with a section over a smaller open. -/
def tensorCochainValue {V : Opens X} {n : ℤ} (i : U ≤ V)
    (z : SheafHomComplex.Sections I L n φ V) :
    T.carrier.obj (op U) →+ SheafHomComplex.Sections
      (((secondTensor hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) L n
          (pairFirst γ (α.pullback f)) U :=
  (tensorFamily @hT h hφ hπ I).value L i z

theorem tensorCochainValue_v {V : Opens X} {n : ℤ} (i : U ≤ V)
    (z : SheafHomComplex.Sections I L n φ V) (t : T.carrier.obj (op U)) (p q : ℤ)
    (hpq : p + n = q) :
    (tensorCochainValue hT h hφ hπ I L i z t).v p q hpq =
      z.v p q hpq ≫ (SheafHomComplex.targetRestrict φ I i ≫ tensorTarget hT h hφ hπ I t).f q :=
  (tensorFamily @hT h hφ hπ I).value_v L i z t p q hpq

/-- Tensoring cochains with sections, natural in the source. -/
def tensorCochainNatTrans :
    SheafHomComplex.functor (fun V => h.map_mul_comm hφ hπ V.unop) I ⟶
      SheafHomComplex.functor (φ := (pairFirst γ (α.pullback f))) (ψ := (pairSecond γ
          (α.pullback f))) (pairFirst_mul_pairSecond γ (α.pullback f))
          (((secondTensor hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ⋙
        T.sheafHom.mapHomologicalComplex (ComplexShape.up ℤ) :=
  (tensorFamily @hT h hφ hπ I).natTrans

/-- **The comparison** `T ⊗ Hom_A(L, I) ⟶ Hom_A(L, T ⊗ I)`, natural in `L`. -/
def tensorHomComparison :
    SheafHomComplex.functor (fun V => h.map_mul_comm hφ hπ V.unop) I ⋙
        T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      SheafHomComplex.functor (φ := (pairFirst γ (α.pullback f))) (ψ := (pairSecond γ
          (α.pullback f))) (pairFirst_mul_pairSecond γ (α.pullback f))
          (((secondTensor hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  T.sheafTensorAdjunction.transposeComplexNatTrans (tensorCochainNatTrans hT h hφ hπ I)

end SatakePackage.ClassicalLanglands.RelativeBimodule

end
