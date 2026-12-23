import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.FreeOnTensor

/-!
# The sections of a direct image from a chart

For a map of spaces `g : X ⟶ Y` with a map of rings `P ⟶ g_* S`, a bimodule `T` over `S` and `R`
and opens `U ⊆ g⁻¹V`, the tensor product of `T(U)` with the sections on `U` of a summand of a sum
of copies of the free module on `U` computes the sections on `V` of the direct image from `U` of
the sheaf tensor product.

## Main results

* `SatakeTheory.ChartImage.nonempty_homology_sections_iso`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite BalancedTensorProduct
  SatakePackage.BalancedTensorProduct ClassicalLanglands SatakePackage.ClassicalLanglands
  SheafOfModules

namespace SatakePackage.SatakeTheory.ChartImage

open SatakePackage

/-- A functor's image of a resolution of an object resolves the image of the object. -/
theorem quasiIso_map_comp_singleMap {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] {P : CochainComplex C ℤ} {M : C}
    (ε : P ⟶ (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M)
    (h : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map ε)) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map ε ≫
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app M).hom) :=
  quasiIso_comp _ _

/-- The sections over `R₁` of a complex resolve those of an object, and the homology of their
tensor product is given by two isomorphisms; everything is carried over to rings equal to `R₁` and
`R₂`. The complexes are given up to equality, one functor at a time, so that the kernel need not
unfold them. -/
theorem exists_resolution_of_sections {𝒞 𝒴 : Type*} [Category* 𝒞] [Abelian 𝒞] [Category* 𝒴]
    [Abelian 𝒴] {R₁ R₂ : RingCat.{u}} {D₁ D₂ : Type u} [Ring D₁] [Ring D₂] (h₁ : R₁ = RingCat.of D₁)
    (h₂ : R₂ = RingCat.of D₂) (ev₁ : 𝒞 ⥤ ModuleCat.{u} R₁) [ev₁.Additive]
    (ev₂ : 𝒴 ⥤ ModuleCat.{u} R₂) [ev₂.Additive]
    {T : Type u} [AddCommGroup T] {m₂ : Module R₂ T} {m₁ : Module R₁ᵐᵒᵖ T}
    {hm : SMulCommClass R₂ R₁ᵐᵒᵖ T} [n₂ : Module D₂ T] [n₁ : Module D₁ᵐᵒᵖ T]
    [hn : SMulCommClass D₂ D₁ᵐᵒᵖ T] (hm₂ : HEq m₂ n₂) (hm₁ : HEq m₁ n₁)
    (P : CochainComplex 𝒞 ℤ) (b : ℤ) [P.IsStrictlyLE b] (hP : ∀ q, Projective (ev₁.obj (P.X q)))
    {M : 𝒞} {K : CochainComplex 𝒞 ℤ} (ε : P ⟶ K)
    {E₁ : CochainComplex 𝒞 ℤ ⥤ CochainComplex (ModuleCat.{u} R₁) ℤ}
    (hε : HomologicalComplex.quasiIso _ _ (E₁.map ε))
    {C : CochainComplex 𝒴 ℤ} {B : ModuleCat.{u} R₂} {Z Z' G : CochainComplex (ModuleCat.{u} R₂) ℤ}
    {N₀ : CochainComplex (ModuleCat.{u} R₁) ℤ} (p : ℤ)
    (e₁ : Nonempty (G.homology p ≅ Z.homology p)) (e₂ : Nonempty (Z'.homology p ≅ B))
    {E₂ E₂' : CochainComplex 𝒴 ℤ ⥤ CochainComplex (ModuleCat.{u} R₂) ℤ}
    {L : CochainComplex (ModuleCat.{u} R₁) ℤ ⥤ CochainComplex (ModuleCat.{u} R₂) ℤ}
    {s : 𝒞 ⥤ CochainComplex 𝒞 ℤ} {M₁ : ModuleCat.{u} D₁} {S : ModuleCat.{u} D₂}
    (hG : G = L.obj N₀) (hN₀ : N₀ = E₁.obj P) (hZ : Z = E₂.obj C) (hZ' : Z' = E₂'.obj C)
    (hK : K = s.obj M) (hM₁ : HEq M₁ (ev₁.obj M)) (hS : HEq S B)
    (hE₁ : E₁ = ev₁.mapHomologicalComplex (ComplexShape.up ℤ))
    (hE₂ : E₂ = E₂')
    (hs : s = HomologicalComplex.single _ (ComplexShape.up ℤ) 0)
    (hL : L = (@leftTensor R₂ R₁ _ _ T _ m₂ m₁ hm).mapHomologicalComplex (ComplexShape.up ℤ)) :
    ∃ (N : CochainComplex (ModuleCat.{u} D₁) ℤ) (_ : N.IsStrictlyLE b)
      (_ : ∀ q, Projective (N.X q))
      (ε' : N ⟶ (HomologicalComplex.single (ModuleCat.{u} D₁) (ComplexShape.up ℤ) 0).obj M₁)
      (_ : QuasiIso ε'), Nonempty (S ≅ ((((leftTensor D₂ D₁ T).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj N).homology p : ModuleCat.{u} D₂)) := by
  subst h₁ h₂ hG hN₀ hZ hZ' hK hE₁ hE₂ hs hL
  obtain rfl := eq_of_heq hm₂
  obtain rfl := eq_of_heq hm₁
  obtain rfl := eq_of_heq hM₁
  obtain rfl := eq_of_heq hS
  obtain ⟨e₁⟩ := e₁
  obtain ⟨e₂⟩ := e₂
  refine ⟨(ev₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj P, inferInstance, hP,
    (ev₁.mapHomologicalComplex (ComplexShape.up ℤ)).map ε ≫
      ((HomologicalComplex.singleMapHomologicalComplex ev₁ (ComplexShape.up ℤ) 0).app M).hom,
    quasiIso_map_comp_singleMap ev₁ ε hε, ⟨(e₁ ≪≫ e₂).symm⟩⟩

variable {X Y : TopCat.{u}} {P : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {S R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (T : RelativeBimodule (𝟙 X) S.obj R.obj) (g : X ⟶ Y)
  (φ : P ⟶ ((Opens.map g).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj S)
  {U : Opens X} {V : Opens Y}

attribute [local instance] RelativeBimodule.sectionsRightModule Abelian.hasFiniteBiproducts

/-- **On summands of finite sums of the free module on `U` the cohomology of the sections on `V`
of the direct image from `U` is that of the algebraic tensor product.** -/
theorem nonempty_homology_sections_iso (h : U ≤ (Opens.map g).obj V)
    [Module (P.obj.obj (op V)) (T.carrier.obj (op U))]
    [SMulCommClass (P.obj.obj (op V)) (R.obj.obj (op U))ᵐᵒᵖ (T.carrier.obj (op U))]
    (hsmul : ∀ (r : P.obj.obj (op V)) (x : T.carrier.obj (op U)),
      r • x = S.obj.map (homOfLE h).op (φ.hom.app (op V) r) • x)
    (hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf)
    (F : CochainComplex (SheafOfModules.{u} R) ℤ)
    (hF : ∀ p, ∃ m, Nonempty (Retract (F.X p) (⨁ fun _ : Fin m => freeOn R U))) (p : ℤ)
    [(T.sheafTensorOnSheaves ⋙ extendFromOpen U S ⋙ SheafOfModules.pushforward.{u} φ).Additive] :
    Nonempty ((((leftTensor (P.obj.obj (op V)) (R.obj.obj (op U))
        (T.carrier.obj (op U))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((SheafOfModules.evaluation R (op U)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            F)).homology p ≅
      (((SheafOfModules.evaluation P (op V)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((T.sheafTensorOnSheaves ⋙ extendFromOpen U S ⋙
          SheafOfModules.pushforward.{u} φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            F)).homology p) := by
  have := T.smulCommClass_sectionsRightModule U
  let W : Opens X := U ⊓ (Opens.map g).obj V
  let res : ∀ N : SheafOfModules.{u} R, (T.sheafTensorOnSheaves.obj N).val.obj (op U) →+
      (T.sheafTensorOnSheaves.obj N).val.obj (op W) := fun N =>
    resHom (T.sheafTensorOnSheaves.obj N) (inf_le_left : W ≤ U)
  let τ : ∀ N : SheafOfModules.{u} R, T.carrier.obj (op U) →+ N.val.obj (op U) →+
      ((T.sheafTensorOnSheaves ⋙ extendFromOpen U S ⋙
        SheafOfModules.pushforward.{u} φ).obj N).val.obj (op V) := fun N =>
    (AddMonoidHom.compHom (res N)).comp (T.sectionsTmul U N)
  have hbal : ∀ (N : SheafOfModules.{u} R) (t : T.carrier.obj (op U)) (Q : R.obj.obj (op U))
      (m : N.val.obj (op U)), τ N (MulOpposite.op Q • t) m = τ N t (Q • m) := fun N t Q m =>
    congrArg (fun z => res N (T.tensorSection N U z))
      (T.act_tmul (RelativeBimodule.openNhds U) Q t m)
  have hlin : ∀ (N : SheafOfModules.{u} R) (r : P.obj.obj (op V)) (t : T.carrier.obj (op U))
      (m : N.val.obj (op U)), τ N (r • t) m = r • τ N t m := fun N r t m => by
    let s : S.obj.obj (op U) := S.obj.map (homOfLE h).op (φ.hom.app (op V) r)
    have h₁ : T.sectionsTmul U N (s • t) m = s • T.sectionsTmul U N t m :=
      (congrArg (T.tensorSection N U) (T.smul_tmul (RelativeBimodule.openNhds U) s t m).symm).trans
        ((T.tensorSection N U).map_smul s _)
    refine (congrArg (fun x => τ N x m) (hsmul r t)).trans ?_
    refine ((congrArg (res N) h₁).trans
      (resHom_smul (T.sheafTensorOnSheaves.obj N) _ s _)).trans ?_
    exact congrArg (fun a : S.obj.obj (op W) => a • res N (T.sectionsTmul U N t m))
      ((ConcreteCategory.congr_hom (S.obj.map_comp _ _) _).symm.trans
        (congrArg (fun j : op ((Opens.map g).obj V) ⟶ op W => S.obj.map j (φ.hom.app (op V) r))
          (Subsingleton.elim _ _)))
  let η : ∀ N : SheafOfModules.{u} R,
      (leftTensor (P.obj.obj (op V)) (R.obj.obj (op U)) (T.carrier.obj (op U))).obj
          ((SheafOfModules.evaluation R (op U)).obj N) ⟶
        (SheafOfModules.evaluation P (op V)).obj ((T.sheafTensorOnSheaves ⋙ extendFromOpen U S ⋙
          SheafOfModules.pushforward.{u} φ).obj N) := fun N =>
    ModuleCat.ofHom
      (X := (leftTensor (P.obj.obj (op V)) (R.obj.obj (op U)) (T.carrier.obj (op U))).obj
        ((SheafOfModules.evaluation R (op U)).obj N))
      (Y := ((T.sheafTensorOnSheaves ⋙ extendFromOpen U S ⋙
        SheafOfModules.pushforward.{u} φ).obj N).val.obj (op V))
      { toFun := BalancedTensorProduct.lift (τ N) (hbal N)
        map_add' := map_add _
        map_smul' := fun r z => DFunLike.congr_fun (BalancedTensorProduct.addHom_ext
          (φ := (BalancedTensorProduct.lift (τ N) (hbal N)).comp
            (DistribSMul.toAddMonoidHom ((leftTensor (P.obj.obj (op V)) (R.obj.obj (op U))
              (T.carrier.obj (op U))).obj ((SheafOfModules.evaluation R (op U)).obj N)) r))
          (ψ := (DistribSMul.toAddMonoidHom (((T.sheafTensorOnSheaves ⋙ extendFromOpen U S ⋙
              SheafOfModules.pushforward.{u} φ).obj N).val.obj (op V)) r).comp
            (BalancedTensorProduct.lift (τ N) (hbal N)))
          fun t m => hlin N r t m) z }
  have hbij : ∀ q, IsIso (η (F.X q)) := fun q => by
    obtain ⟨m, ⟨r⟩⟩ := hF q
    rw [ConcreteCategory.isIso_iff_bijective]
    have := T.isIso_sectionsTensorHom_app U hT r
    have h₁ : Function.Bijective ((T.sectionsTensorHom U).app (F.X q)) :=
      ConcreteCategory.bijective_of_isIso ((T.sectionsTensorHom U).app (F.X q))
    have e : W = U := le_antisymm inf_le_left (le_inf le_rfl h)
    have h₂ : Function.Bijective (res (F.X q)) :=
      ConcreteCategory.bijective_of_isIso
        ((T.sheafTensorOnSheaves.obj (F.X q)).val.presheaf.map (eqToHom e).op)
    have h₃ : ((η (F.X q)).hom : _ → _) = fun z =>
        res (F.X q) ((T.sectionsTensorHom U).app (F.X q) z) :=
      funext fun z => DFunLike.congr_fun (BalancedTensorProduct.addHom_ext
        (φ := (η (F.X q)).hom.toAddMonoidHom)
        (ψ := (res (F.X q)).comp ((T.sectionsTensorHom U).app (F.X q)).hom.toAddMonoidHom)
        fun t m => rfl) z
    change Function.Bijective (η (F.X q)).hom
    rw [h₃]
    exact h₂.comp h₁
  refine ⟨(HomologicalComplex.homologyFunctor _ _ p).mapIso
    (HomologicalComplex.Hom.isoOfComponents (fun q => @asIso _ _ _ _ (η (F.X q)) (hbij q))
      fun i j _ => (leftTensor_hom_ext fun t m => ?_).symm)⟩
  change τ (F.X j) t ((F.d i j).val.app (op U) m) =
    ((T.sheafTensorOnSheaves ⋙ extendFromOpen U S ⋙
      SheafOfModules.pushforward.{u} φ).map (F.d i j)).val.app (op V) (τ (F.X i) t m)
  refine (congrArg (res (F.X j))
    (congr(($((T.sectionsTensorHom U).naturality (F.d i j))).hom (leftTmul t m)))).trans ?_
  exact (PresheafOfModules.naturality_apply (T.sheafTensorOnSheaves.map (F.d i j)).val
    (homOfLE (inf_le_left : W ≤ U)).op _).symm

/-- **On summands of finite sums of the free module on `U`** the sections on `V` of the homology of
the direct image from `U` have a property of modules if the homology of the algebraic tensor product
with every resolution of the sections on `U` has it, over rings equal to those of the sections. -/
theorem prop_of_chart (h : U ≤ (Opens.map g).obj V) {D₁ D₂ : Type u} [Ring D₁]
    [Ring D₂] {m₂ : Module (P.obj.obj (op V)) (T.carrier.obj (op U))}
    {hm : SMulCommClass (P.obj.obj (op V)) (R.obj.obj (op U))ᵐᵒᵖ (T.carrier.obj (op U))}
    (hsmul : ∀ (r : P.obj.obj (op V)) (x : T.carrier.obj (op U)),
      r • x = S.obj.map (homOfLE h).op (φ.hom.app (op V) r) • x)
    (hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf)
    {p : SheafOfModules.{u} S ⥤ SheafOfModules.{u} P} [p.Additive]
    (hp : p = SheafOfModules.pushforward.{u} φ)
    (F : CochainComplex (SheafOfModules.{u} R) ℤ) (b : ℤ) [F.IsStrictlyLE b]
    (hF : ∀ q, ∃ m, Nonempty (Retract (F.X q) (⨁ fun _ : Fin m => freeOn R U)))
    (hF' : ∀ q, Projective ((SheafOfModules.evaluation R (op U)).obj (F.X q)))
    {M : SheafOfModules.{u} R} {K : CochainComplex (SheafOfModules.{u} R) ℤ} (ε : F ⟶ K)
    {E : CochainComplex (SheafOfModules.{u} R) ℤ ⥤
      CochainComplex (ModuleCat.{u} (R.obj.obj (op U))) ℤ}
    (hε : HomologicalComplex.quasiIso _ _ (E.map ε)) (n : ℤ)
    {C : CochainComplex (SheafOfModules.{u} P) ℤ}
    {Z : CochainComplex (ModuleCat.{u} (P.obj.obj (op V))) ℤ}
    {B : ModuleCat.{u} (P.obj.obj (op V))} (e : Nonempty (Z.homology n ≅ B))
    {L : CochainComplex (SheafOfModules.{u} R) ℤ ⥤ CochainComplex (SheafOfModules.{u} P) ℤ}
    {E' : CochainComplex (SheafOfModules.{u} P) ℤ ⥤
      CochainComplex (ModuleCat.{u} (P.obj.obj (op V))) ℤ}
    {s : SheafOfModules.{u} R ⥤ CochainComplex (SheafOfModules.{u} R) ℤ}
    {n₂ : Module D₂ (T.carrier.obj (op U))} {n₁ : Module D₁ᵐᵒᵖ (T.carrier.obj (op U))}
    {hn : SMulCommClass D₂ D₁ᵐᵒᵖ (T.carrier.obj (op U))} {M' : ModuleCat.{u} D₁}
    {B' : ModuleCat.{u} D₂} (hC : C = L.obj F) (hZ : Z = E'.obj C) (hK : K = s.obj M)
    (hE : E = (SheafOfModules.evaluation R (op U)).mapHomologicalComplex (ComplexShape.up ℤ))
    (hE' : E' = (SheafOfModules.evaluation P (op V)).mapHomologicalComplex (ComplexShape.up ℤ))
    (hL : L = (T.sheafTensorOnSheaves ⋙ extendFromOpen U S ⋙ p).mapHomologicalComplex
      (ComplexShape.up ℤ)) (hs : s = HomologicalComplex.single _ (ComplexShape.up ℤ) 0)
    (h₁ : R.obj.obj (op U) = RingCat.of D₁) (h₂ : P.obj.obj (op V) = RingCat.of D₂)
    (hn₂ : HEq m₂ n₂) (hn₁ : HEq (T.sectionsRightModule U) n₁)
    (hM' : HEq M' ((SheafOfModules.evaluation R (op U)).obj M)) (hB' : HEq B' B)
    {G : ModuleCat.{u} D₂ → Prop} (hG : ∀ {A A' : ModuleCat.{u} D₂}, (A ≅ A') → G A' → G A)
    (h' : ∀ (N : CochainComplex (ModuleCat.{u} D₁) ℤ) [N.IsStrictlyLE b] [∀ q, Projective (N.X q)]
      (ε' : N ⟶ (HomologicalComplex.single (ModuleCat.{u} D₁) (ComplexShape.up ℤ) 0).obj M')
      [QuasiIso ε'], G ((((leftTensor D₂ D₁ (T.carrier.obj
        (op U))).mapHomologicalComplex (ComplexShape.up ℤ)).obj N).homology n)) : G B' := by
  subst hp hC hZ hL hE hE' hK hs
  obtain ⟨N, hN, hN', ε', hε', ⟨e'⟩⟩ := exists_resolution_of_sections h₁ h₂
    (SheafOfModules.evaluation R (op U))
    (SheafOfModules.evaluation P (op V)) hn₂ hn₁ F b hF' ε hε n
    (nonempty_homology_sections_iso T g φ h hsmul hT F hF n) e rfl rfl rfl rfl rfl hM' hB' rfl rfl
    rfl rfl
  exact hG e' (h' N ε')

end SatakePackage.SatakeTheory.ChartImage
