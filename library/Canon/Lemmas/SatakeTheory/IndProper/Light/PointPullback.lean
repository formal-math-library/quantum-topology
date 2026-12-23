import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.FlatAdjunction
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferSections
import Canon.Lemmas.SatakeTheory.IndProper.Light.PointModules
import Mathlib.Algebra.Homology.DerivedCategory.Linear

/-!
# The inverse image of the structure module of the point

For a map to the point the derived inverse image of the structure module of the point is the
structure module, compatibly with scalars.

## Main results

* `SatakeTheory.Point.derivedInverseImageStructureIso`: `Lp^* O_pt ≅ O_X`.
* `SatakeTheory.Point.shriekPullback_map_smul_id`: `p^!` carries scalars to scalars.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands

namespace SatakeTheory

variable {A B C C' D D' : Type*} [Category* A] [Category* B] [Category* C] [Category* C']
  [Category* D] [Category* D'] {s : A ⥤ D} {s' : B ⥤ D'} {S : A ⥤ C} {S' : B ⥤ C'} {Q : C ⥤ D}
  {Q' : C' ⥤ D'} {L : D ⥤ D'} {F G : C ⥤ C'} {E : A ⥤ B}

/-- A functor induced by `F` takes the image of an object to that of its image under `E`, if `F`
maps to an extension `G` of `E` by a map invertible there after localisation. -/
def isoOfFactors (hs : s ≅ S ⋙ Q) (hs' : s' ≅ S' ⋙ Q') (hL : Q ⋙ L ≅ F ⋙ Q') (a : F ⟶ G)
    (c : S ⋙ G ≅ E ⋙ S') (M : A) {P : C → Prop} (hP : ∀ K, P K → IsIso (Q'.map (a.app K)))
    (h : P (S.obj M)) {N : B} (e : E.obj M ≅ N) : L.obj (s.obj M) ≅ s'.obj N :=
  have := hP (S.obj M) h
  L.mapIso (hs.app M) ≪≫ hL.app (S.obj M) ≪≫ asIso (Q'.map (a.app (S.obj M))) ≪≫
    Q'.mapIso (c.app M ≪≫ S'.mapIso e) ≪≫ (hs'.app N).symm

/-- `isoOfFactors` is natural. -/
theorem isoOfFactors_hom_naturality (hs : s ≅ S ⋙ Q) (hs' : s' ≅ S' ⋙ Q')
    (hL : Q ⋙ L ≅ F ⋙ Q') (a : F ⟶ G) (c : S ⋙ G ≅ E ⋙ S') {P : C → Prop}
    (hP : ∀ K, P K → IsIso (Q'.map (a.app K))) {M M' : A} {f : M ⟶ M'} (h : P (S.obj M))
    (h' : P (S.obj M')) {N N' : B} {e : E.obj M ≅ N} {e' : E.obj M' ≅ N'} {g : N ⟶ N'}
    (w : E.map f ≫ e'.hom = e.hom ≫ g) :
    L.map (s.map f) ≫ (isoOfFactors hs hs' hL a c M' hP h' e').hom =
      (isoOfFactors hs hs' hL a c M hP h e).hom ≫ s'.map g :=
  (((CommSq.mk (hs.hom.naturality f)).map L).vert_comp
    ((CommSq.mk (hL.hom.naturality (S.map f))).vert_comp
      (((CommSq.mk (a.naturality (S.map f))).map Q').vert_comp
        ((((CommSq.mk (c.hom.naturality f)).vert_comp ((CommSq.mk w).map S')).map Q').vert_comp
          (CommSq.mk (hs'.inv.naturality g)))))).w



attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)

/-- A section of `D_{X→Y}` on `U` applied to the functions on an open around the image. -/
def transferEvalAux (U : X.left.Opens) (V : RelativeBimodule.Nhds f.left.base U) :
    (transferBimodule f).carrier.obj (op U) →+
      (structureModule Y).val.obj (op V.1) →+ (structureModule X).val.obj (op U) :=
  AddMonoidHom.mk'
    (fun t : (functionSetting f).operators U =>
      (show Γ(Y.left, V.1) →+ Γ(X.left, U) from (t.1 ⟨(V.1, U), le_rfl, V.2⟩).toAddMonoidHom))
    fun _ _ => rfl

theorem transferEvalAux_act {U : X.left.Opens} (V : RelativeBimodule.Nhds f.left.base U)
    (P : (differentialOperatorSheaf Y).obj.obj (op V.1)) (t : (functionSetting f).operators U)
    (m : (structureModule Y).val.obj (op V.1)) :
    transferEvalAux f U V ((transferBimodule f).act V.2 (MulOpposite.op P) t) m =
      transferEvalAux f U V t (P • m) := by
  change t.1 (OperatorSetting.shrink V.2 ⟨(V.1, U), le_rfl, V.2⟩)
      ((P : differentialOperatorsOn Y V.1).1 ⟨V.1 ⊓ V.1, inf_le_right⟩
        (restrictSections Y inf_le_left m)) =
    t.1 ⟨(V.1, U), le_rfl, V.2⟩ ((P : differentialOperatorsOn Y V.1).1 ⟨V.1, le_rfl⟩ m)
  rw [← (P : differentialOperatorsOn Y V.1).2.1 ⟨V.1, le_rfl⟩ ⟨V.1 ⊓ V.1, inf_le_right⟩
    inf_le_left m]
  exact ((restrictSections_self X U _).symm.trans
    (t.2.1 ⟨(V.1, U), le_rfl, V.2⟩ (OperatorSetting.shrink V.2 ⟨(V.1, U), le_rfl, V.2⟩)
      inf_le_left le_rfl _)).symm

theorem transferEvalAux_map {U : X.left.Opens} (V V' : RelativeBimodule.Nhds f.left.base U)
    (h : V'.1 ≤ V.1) (t : (functionSetting f).operators U) (m : Γ(Y.left, V.1)) :
    transferEvalAux f U V t m = transferEvalAux f U V' t (restrictSections Y h m) :=
  (restrictSections_self X U _).symm.trans
    (t.2.1 ⟨(V.1, U), le_rfl, V.2⟩ ⟨(V'.1, U), le_rfl, V'.2⟩ h le_rfl m)

/-- Operators `f⁻¹O → O` on `U` applied to functions near the image of `U`. -/
def transferEval (U : X.left.Opens) :
    (transferBimodule f).TensorObj (structureModule Y).val U
      →ₗ[(differentialOperatorSheaf X).obj.obj (op U)] (structureModule X).val.obj (op U) :=
  (transferBimodule f).lift (RingHom.id _) (transferEvalAux f U) (fun _ _ _ _ => rfl)
    (fun V P t m => transferEvalAux_act f V P t m)
    fun V V' j t m => transferEvalAux_map f V V' j.le t m

theorem transferEval_tmul {U : X.left.Opens} (V : RelativeBimodule.Nhds f.left.base U)
    (t : (transferBimodule f).carrier.obj (op U)) (m : (structureModule Y).val.obj (op V.1)) :
    transferEval f U ((transferBimodule f).tmul (M := (structureModule Y).val) V t m) =
      transferEvalAux f U V t m :=
  RelativeBimodule.lift_tmul _ _ _ _ _ _ V t m

/-- The evaluation `D_{X→Y} ⊗ O_Y ⟶ O_X`, as a map of presheaves of modules. -/
def transferEvalHom :
    (transferBimodule f).tensor.obj (structureModule Y).val ⟶ (structureModule X).val :=
  PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (transferEval f U.unop).toAddMonoidHom
      naturality := fun U U' i => AddCommGrpCat.hom_ext
        ((transferBimodule f).tensor_ext fun V t m => by
          change transferEval f U'.unop ((transferBimodule f).restrict i.unop
              ((transferBimodule f).tmul (M := (structureModule Y).val) V t m)) =
            restrictSections X i.unop.le (transferEval f U.unop
              ((transferBimodule f).tmul (M := (structureModule Y).val) V t m))
          rw [RelativeBimodule.restrict_tmul, transferEval_tmul, transferEval_tmul]
          let t' : (functionSetting f).operators U.unop := t
          refine Eq.trans ?_ (t'.2.1 ⟨(V.1, U.unop), le_rfl, V.2⟩
            ⟨(V.1, U'.unop), i.unop.le, i.unop.le.trans V.2⟩ le_rfl i.unop.le m).symm
          exact congrArg (t'.1 _) (restrictSections_self Y V.1 m).symm) }
    fun U s x => (transferEval f U.unop).map_smul s x

section StalkFlat

open RelativeBimodule

variable {X Y : TopCat.{u}} {g : X ⟶ Y} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (α : constRing Y k ⟶ R.obj)
  {T : RelativeBimodule g S.obj R.obj} [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} S)]

omit [HasDerivedCategory.{w} (SheafOfModules.{u} R)] in
/-- For a bimodule with flat stalks the augmentation becomes invertible at complexes in degrees
`≤ 0`. -/
theorem isIso_Q_map_augmentation (hT : T.IsStalkFlat)
    (K : CochainComplex (SheafOfModules.{u} R) ℤ) (hK : ∀ q, 0 < q → IsZero (K.X q)) :
    IsIso (DerivedCategory.Q.map ((tensorComplexAugmentation α T).app K)) :=
  have := hT.quasiIso_tensorComplexAugmentation_app α K hK
  inferInstance

/-- The derived tensor product of a module with a bimodule with flat stalks is the tensor product
in degree zero. -/
def derivedTensorSingleIso (hT : T.IsStalkFlat) {M : SheafOfModules.{u} R}
    {N : SheafOfModules.{u} S} (e : T.sheafTensorOnSheaves.obj M ≅ N) :
    (derivedTensor α T).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      (DerivedCategory.singleFunctor _ 0).obj N :=
  isoOfFactors (S := HomologicalComplex.single (SheafOfModules.{u} R) (ComplexShape.up ℤ) 0)
    (S' := HomologicalComplex.single (SheafOfModules.{u} S) (ComplexShape.up ℤ) 0)
    (DerivedCategory.singleFunctorIsoCompQ _ 0) (DerivedCategory.singleFunctorIsoCompQ _ 0)
    (derivedTensorFactors α T)
    (tensorComplexAugmentation α T)
    (HomologicalComplex.singleMapHomologicalComplex T.sheafTensorOnSheaves (ComplexShape.up ℤ) 0)
    M (fun K => isIso_Q_map_augmentation α hT K)
    (fun _ hq => HomologicalComplex.isZero_single_obj_X _ _ _ _ hq.ne') e

/-- The comparison in degree zero is natural. -/
theorem derivedTensorSingleIso_hom_naturality (hT : T.IsStalkFlat)
    {M M' : SheafOfModules.{u} R} {φ : M ⟶ M'} {N N' : SheafOfModules.{u} S}
    {e : T.sheafTensorOnSheaves.obj M ≅ N} {e' : T.sheafTensorOnSheaves.obj M' ≅ N'} {ψ : N ⟶ N'}
    (w : T.sheafTensorOnSheaves.map φ ≫ e'.hom = e.hom ≫ ψ) :
    (derivedTensor α T).map ((DerivedCategory.singleFunctor _ 0).map φ) ≫
        (derivedTensorSingleIso α hT e').hom =
      (derivedTensorSingleIso α hT e).hom ≫ (DerivedCategory.singleFunctor _ 0).map ψ :=
  isoOfFactors_hom_naturality (S := HomologicalComplex.single (SheafOfModules.{u} R)
      (ComplexShape.up ℤ) 0)
    (S' := HomologicalComplex.single (SheafOfModules.{u} S) (ComplexShape.up ℤ) 0)
    (DerivedCategory.singleFunctorIsoCompQ _ 0) (DerivedCategory.singleFunctorIsoCompQ _ 0)
    (derivedTensorFactors α T) (tensorComplexAugmentation α T)
    (HomologicalComplex.singleMapHomologicalComplex T.sheafTensorOnSheaves (ComplexShape.up ℤ) 0)
    (fun K => isIso_Q_map_augmentation α hT K)
    (fun _ hq => HomologicalComplex.isZero_single_obj_X _ _ _ _ hq.ne')
    (fun _ hq => HomologicalComplex.isZero_single_obj_X _ _ _ _ hq.ne') w

end StalkFlat

namespace Point

variable (p : X ⟶ point k)

theorem transferEval_bijective (U : X.left.Opens) : Function.Bijective (transferEval p U) := by
  let T := transferBimodule p
  let M := (structureModule (point k)).val
  have zero_tmul : ∀ (V : RelativeBimodule.Nhds p.left.base U) m,
      T.tmul (M := M) V 0 m = 0 := fun V m => by
    simp [RelativeBimodule.tmul, RelativeBimodule.gen]
  -- sections of an empty open vanish
  have hbot : ∀ (t : (functionSetting p).operators U) (q : OperatorIndex p.left.base U),
      q.1.2 ≤ ⊥ → t.1 q = 0 := fun t q hq => LinearMap.ext fun m => by
    obtain hq' : q.1.2 = ⊥ := eq_bot_iff.2 hq
    have : Subsingleton Γ(X.left, q.1.2) := hq' ▸ inferInstanceAs (Subsingleton Γ(X.left, ⊥))
    exact Subsingleton.elim (α := Γ(X.left, q.1.2)) _ _
  let top : RelativeBimodule.Nhds p.left.base U := ⟨⊤, le_top⟩
  let one : M.obj (op ⊤) := (1 : Γ((point k).left, ⊤))
  have hone : ∀ t : (functionSetting p).operators U,
      t.1 ⟨(⊤, U), le_rfl, le_top⟩ (1 : Γ((point k).left, ⊤)) = 0 → t = 0 := fun t ht => by
    refine OperatorSetting.operators_ext fun q m => ?_
    obtain ⟨⟨V, U'⟩, hU', hV⟩ := q
    obtain rfl | rfl := eq_bot_or_eq_top V
    · rw [hbot t _ (hV.trans fun x hx => hx.elim)]
      rfl
    obtain ⟨c, hc⟩ := algebraMap_surjective ⊤ (m : Γ((point k).left, ⊤))
    obtain rfl := hc
    have h1 : t.1 ⟨(⊤, U'), hU', hV⟩ (1 : Γ((point k).left, ⊤)) = 0 := by
      have h := t.2.1 ⟨(⊤, U), le_rfl, le_top⟩ ⟨(⊤, U'), hU', hV⟩ le_rfl hU'
        (1 : Γ((point k).left, ⊤))
      refine ((congrArg (t.1 _) (restrictSections_self (point k) ⊤ 1)).symm.trans h.symm).trans ?_
      exact (congrArg ((functionSetting p).resN hU') ht).trans (map_zero _)
    let φ : Γ((point k).left, ⊤) →ₗ[k] Γ(X.left, U') := t.1 ⟨(⊤, U'), hU', hV⟩
    have h1' : φ 1 = 0 := h1
    change φ (algebraMap k Γ((point k).left, ⊤) c) = 0
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1', smul_zero]
  -- every class is an elementary tensor with `1`
  have helem : ∀ x : T.TensorObj M U, ∃ t, x = T.tmul (M := M) top t one := fun x => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0, (zero_tmul top one).symm⟩
    | of V z =>
      induction z using TensorProduct.induction_on with
      | zero =>
        exact ⟨0, by rw [map_zero, Submodule.Quotient.mk_zero]; exact (zero_tmul top one).symm⟩
      | tmul t m =>
        change ∃ t', T.tmul (M := M) V t m = _
        obtain ⟨V, hV⟩ := V
        obtain rfl | rfl := eq_bot_or_eq_top V
        · have ht : t = 0 := OperatorSetting.operators_ext
            (φ := (t : (functionSetting p).operators U))
            fun q m' => by
              rw [hbot (t : (functionSetting p).operators U) q
                (q.2.1.trans (hV.trans fun x hx => hx.elim))]
              rfl
          exact ⟨0, by rw [zero_tmul, ht]; exact zero_tmul ⟨⊥, hV⟩ m⟩
        · obtain ⟨c, hc⟩ := algebraMap_surjective ⊤ (m : Γ((point k).left, ⊤))
          refine ⟨T.act hV (MulOpposite.op (constantOperator (point k) (op ⊤) c)) t, ?_⟩
          refine Eq.trans ?_ (T.act_tmul (M := M) top _ t one).symm
          exact congrArg (T.tmul (M := M) top t)
            (hc.symm.trans (Algebra.algebraMap_eq_smul_one c))
      | add a b ha hb =>
        obtain ⟨t, ht⟩ := ha
        obtain ⟨t', ht'⟩ := hb
        refine ⟨t + t', ?_⟩
        rw [map_add, Submodule.Quotient.mk_add, ht, ht']
        exact (T.add_tmul (M := M) top t t' _).symm
    | add a b ha hb =>
      obtain ⟨t, ht⟩ := ha
      obtain ⟨t', ht'⟩ := hb
      refine ⟨t + t', ?_⟩
      rw [Submodule.Quotient.mk_add, ht, ht']
      exact (T.add_tmul (M := M) top t t' _).symm
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun (s : Γ(X.left, U)) => ?_⟩
  · obtain ⟨t, rfl⟩ := helem x
    rw [transferEval_tmul] at hx
    have ht : t = 0 := hone t hx
    rw [ht]
    exact zero_tmul top one
  · let φ : (functionSetting p).operators U :=
      transferLeftAction p U (mulOn X U s) (pullbackOperator p U)
    refine ⟨T.tmul (M := M) top φ one, (transferEval_tmul p top φ one).trans ?_⟩
    change restrictSections X le_rfl s * pullbackSections p le_top (1 : Γ((point k).left, ⊤)) = s
    rw [map_one, mul_one, restrictSections_self]

/-- `D_{X→pt} ⊗ O_pt ≅ O_X`. -/
def sheafTensorStructureIso :
    (transferBimodule p).sheafTensorOnSheaves.obj (structureModule (point k)) ≅
      structureModule X :=
  have h : IsIso (transferEvalHom p) := by
    have : ∀ U, IsIso ((transferEvalHom p).app U) := fun U =>
      (ConcreteCategory.isIso_iff_bijective _).2 (transferEval_bijective p U.unop)
    exact (PresheafOfModules.isoMk fun U => asIso ((transferEvalHom p).app U)).isIso_hom
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 (differentialOperatorSheaf X).obj)
  have hc : IsIso adj.counit := inferInstanceAs (IsIso
    (PresheafOfModules.sheafificationAdjunction (𝟙 (differentialOperatorSheaf X).obj)).counit)
  (PresheafOfModules.sheafification (𝟙 (differentialOperatorSheaf X).obj)).mapIso
      (@asIso _ _ _ _ (transferEvalHom p) h) ≪≫
    (@asIso _ _ _ _ adj.counit hc).app (structureModule X)

/-- The stalks of `D_{X→pt}` are flat over the constants. -/
theorem isStalkFlat_transferBimodule : (transferBimodule p).IsStalkFlat := by
  intro x N N' g hg
  let y := p.left.base x
  let R := (differentialOperatorSheaf (point k)).obj
  let σ := DerivedTensor.stalkScalar (constantsHom (point k)) y
  have hσ : ∀ r : DerivedTensor.ringStalk R y, ∃ c, σ c = r := fun r => by
    obtain ⟨V, hy, P, rfl⟩ := DerivedTensor.exists_ringGerm_eq r
    obtain ⟨c, rfl⟩ := exists_eq_algebraMap V P
    exact ⟨c, (DerivedTensor.ringGerm_scalar (constantsHom (point k)) hy c).symm⟩
  let _ := Module.compHom N σ
  let _ := Module.compHom N' σ
  let g' : N →ₗ[k] N' :=
    { toFun := g.hom
      map_add' := map_add g.hom
      map_smul' := fun c n => map_smul g.hom (σ c) n }
  obtain ⟨r, hr⟩ := g'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hg)
  let r' : N' ⟶ N := ModuleCat.ofHom
    { toFun := r
      map_add' := map_add r
      map_smul' := fun a n => by
        obtain ⟨c, rfl⟩ := hσ a
        exact map_smul r c n }
  have hgr : g ≫ r' = 𝟙 N := ModuleCat.hom_ext (LinearMap.ext fun n => LinearMap.congr_fun hr n)
  intro a b h
  have := congr(((transferBimodule p).stalkTensor x).map r' $h)
  rwa [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp, hgr,
    CategoryTheory.Functor.map_id] at this

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf (point k)))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]

open DerivedCategory

/-- **The inverse image of the structure module of the point is the structure module.** -/
def derivedInverseImageStructureIso :
    (derivedInverseImage p).obj ((singleFunctor _ 0).obj (structureModule (point k))) ≅
      (singleFunctor _ 0).obj (structureModule X) :=
  derivedTensorSingleIso (constantsHom (point k)) (isStalkFlat_transferBimodule p)
    (sheafTensorStructureIso p)

end Point

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

section Scalar

open DerivedCategory

/-- A sum of multiples of maps is the multiple of the sum. -/
theorem biproduct_map_smul {R : Type*} [Semiring R] {C : Type*} [Category C] [Preadditive C]
    [Linear R C] {ι : Type*} {F G : ι → C} [HasBiproduct F] [HasBiproduct G]
    (φ : ∀ i, F i ⟶ G i) (c : R) :
    biproduct.map (fun i => c • φ i) = c • biproduct.map φ :=
  biproduct.hom_ext _ _ fun i => by
    rw [Linear.smul_comp, biproduct.map_π, biproduct.map_π, Linear.comp_smul]

/-- The module in degree zero carries scalars to scalars. -/
theorem singleFunctor_map_smul_id {R : Type*} [Ring R] {C : Type*} [Category C] [Abelian C]
    [Linear R C] [HasDerivedCategory C] (c : R) (M : C) :
    (singleFunctor C 0).map (c • 𝟙 M) = c • 𝟙 ((singleFunctor C 0).obj M) := by
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

instance (D : X.left.Opens) :
    (extendFromOpen D (differentialOperatorSheaf X)).Linear k where
  map_smul {M N} f c := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun V =>
    ModuleCat.hom_ext <| LinearMap.ext fun (s : M.val.obj (op (D ⊓ V.unop))) => by
      change constantOperator X (op (D ⊓ V.unop)) c • f.val.app (op (D ⊓ V.unop)) s =
        (differentialOperatorSheaf X).obj.map (homOfLE (inf_le_right : D ⊓ V.unop ≤ V.unop)).op
          (constantOperator X V c) • f.val.app (op (D ⊓ V.unop)) s
      rw [map_constantOperator]

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

omit [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- Componentwise shifts are linear when the extensions from the parts are. -/
theorem componentShift_map_smul {T : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} [Linear k (SheafOfModules.{u} R)]
    [HasDerivedCategory.{w} (SheafOfModules.{u} R)] {ι : Type*} {W : ι → Opens T}
    [CompactSpace T] [∀ i, (extendFromOpen (W i) R).Linear k]
    (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥) (hcov : ⨆ i, W i = ⊤) (d : ι → ℤ)
    {A B : DerivedCategory (SheafOfModules.{u} R)} (f : A ⟶ B) (c : k) :
    (componentShift R hdisj hcov d).map (c • f) = c • (componentShift R hdisj hcov d).map f := by
  have := finite_nonempty_of_cover hdisj hcov
  let S := fun i : {i // W i ≠ ⊥} => shiftedPart R (isClosed_of_cover hdisj hcov i.1) (d i.1)
  have hS : ∀ i, (S i).map (c • f) = c • (S i).map f := fun i => by
    have := preservesHomology_extendFromOpen R (isClosed_of_cover hdisj hcov i.1)
    have := (extendFromOpen (W i.1) R).preservesFiniteLimits_of_preservesHomology
    have := (extendFromOpen (W i.1) R).preservesFiniteColimits_of_preservesHomology
    simp [S, shiftedPart, Functor.map_smul]
    rfl
  change biproduct.map (fun i => (S i).map (c • f)) = c • biproduct.map fun i => (S i).map f
  rw [funext hS]
  exact biproduct_map_smul _ c

variable [HasDerivedCategory.{w'}
    (SheafOfModules.{u} (differentialOperatorSheaf (Point.point k)))]

namespace Point

variable (p : X ⟶ point k)

omit [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf (point k)))] in
/-- Evaluating a scalar multiple of a function gives the multiple of the value. -/
theorem transferEvalHom_scalar (c : k) :
    (transferBimodule p).tensor.map (c • 𝟙 (structureModule (point k))).val ≫ transferEvalHom p =
      transferEvalHom p ≫ (c • 𝟙 (structureModule X)).val := by
  refine PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext <| LinearMap.ext fun x => ?_
  refine DFunLike.congr_fun ((transferBimodule p).tensor_ext (M := (structureModule (point k)).val)
    (φ := (((transferBimodule p).tensor.map (c • 𝟙 (structureModule (point k))).val ≫
      transferEvalHom p).app U).hom.toAddMonoidHom)
    (ψ := ((transferEvalHom p ≫ (c • 𝟙 (structureModule X)).val).app U).hom.toAddMonoidHom)
    fun V t m => ?_) x
  change transferEval p U.unop ((transferBimodule p).tensorMapApp _ U.unop
      ((transferBimodule p).tmul V t m)) =
    (c • 𝟙 (structureModule X)).val.app U (transferEval p U.unop
      ((transferBimodule p).tmul (M := (structureModule (point k)).val) V t m))
  rw [RelativeBimodule.tensorMapApp_tmul, transferEval_tmul, transferEval_tmul]
  let t' : (functionSetting p).operators U.unop := t
  exact map_smul (t'.1 ⟨(V.1, U.unop), le_rfl, V.2⟩) c (show Γ((point k).left, V.1) from m)

omit [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf (point k)))] in
/-- `D_{X→pt} ⊗ O_pt ≅ O_X` respects scalars. -/
theorem sheafTensorStructureIso_hom_scalar (c : k) :
    (transferBimodule p).sheafTensorOnSheaves.map (c • 𝟙 (structureModule (point k))) ≫
        (sheafTensorStructureIso p).hom =
      (sheafTensorStructureIso p).hom ≫ (c • 𝟙 (structureModule X)) := by
  let F := PresheafOfModules.sheafification (𝟙 (differentialOperatorSheaf X).obj)
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 (differentialOperatorSheaf X).obj)
  change F.map ((transferBimodule p).tensor.map (c • 𝟙 (structureModule (point k))).val) ≫
      F.map (transferEvalHom p) ≫ adj.counit.app (structureModule X) =
    (F.map (transferEvalHom p) ≫ adj.counit.app (structureModule X)) ≫
      (c • 𝟙 (structureModule X))
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ adj.counit.app (structureModule X))
    ((F.map_comp _ _).symm.trans ((congrArg F.map (transferEvalHom_scalar p c)).trans
      (F.map_comp _ _))))).trans ((Category.assoc _ _ _).trans
        ((congrArg (F.map (transferEvalHom p) ≫ ·)
          (adj.counit.naturality (c • 𝟙 (structureModule X)))).trans (Category.assoc _ _ _).symm))

/-- The comparison `Lp^* O_pt ≅ O_X` respects scalars. -/
theorem derivedInverseImageStructureIso_hom_scalar (c : k) :
    (derivedInverseImage p).map ((singleFunctor _ 0).map (c • 𝟙 (structureModule (point k)))) ≫
        (derivedInverseImageStructureIso p).hom =
      (derivedInverseImageStructureIso p).hom ≫
        (singleFunctor _ 0).map (c • 𝟙 (structureModule X)) :=
  derivedTensorSingleIso_hom_naturality (constantsHom (point k)) (isStalkFlat_transferBimodule p)
    (sheafTensorStructureIso_hom_scalar p c)

/-- The derived inverse image of a scalar is that scalar. -/
theorem derivedInverseImage_map_smul_id (c : k) :
    (derivedInverseImage p).map (c • 𝟙 ((singleFunctor _ 0).obj (structureModule (point k)))) =
      c • 𝟙 ((derivedInverseImage p).obj
        ((singleFunctor _ 0).obj (structureModule (point k)))) := by
  have h := derivedInverseImageStructureIso_hom_scalar p c
  rw [singleFunctor_map_smul_id, singleFunctor_map_smul_id] at h
  refine (cancel_mono (derivedInverseImageStructureIso p).hom).1 (h.trans ?_)
  exact ((Linear.comp_smul _ _ _ _ c _).trans (congrArg (c • ·) (Category.comp_id _))).trans
    ((Linear.smul_comp _ _ _ c _ _).trans (congrArg (c • ·) (Category.id_comp _))).symm

/-- The extraordinary inverse image of a scalar is that scalar. -/
theorem shriekPullback_map_smul_id [Smooth X.hom] [QuasiCompact X.hom] [Smooth (point k).hom]
    (c : k) :
    (shriekPullback p).map (c • 𝟙 ((singleFunctor _ 0).obj (structureModule (point k)))) =
      c • 𝟙 ((shriekPullback p).obj ((singleFunctor _ 0).obj (structureModule (point k)))) := by
  have : CompactSpace X.left := compactSpace_of_quasiCompact X
  let F := componentShift (differentialOperatorSheaf X) (pairwise_disjoint_dimensionPairLocus p)
    (iSup_dimensionPairLocus p) fun q => (q.1 : ℤ) - q.2
  exact ((congrArg F.map (derivedInverseImage_map_smul_id p c)).trans
    (componentShift_map_smul _ _ _ _ c)).trans (congrArg (c • ·) (F.map_id _))

end Point

end Scalar

end SatakeTheory
