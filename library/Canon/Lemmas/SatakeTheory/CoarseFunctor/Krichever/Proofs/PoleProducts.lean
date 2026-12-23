import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.SupportedTensor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.PoleTensors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.FlatTensor

/-!
# Products of crystals of operators with poles

Products of functions with poles give maps from the crystal of the operators with poles of order at
most `n + m` to the tensor product of those for `n` and for `m`.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.quasicoherentProducts`: products of sections of D-modules.
* `SatakeTheory.CoarseFunctor.exists_poleProduct`: products of crystals of operators with poles.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  MonoidalCategory SSet LanglandsSatake Opposite
open ClassicalLanglands (extendFromOpen)
open DerivedCategory (singleFunctor)
open DerivedGeometry.SmoothCrystals (HasSectionsOn hasSectionsOn_extendFromOpen
  isKFlatDModuleComplex_extend)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open scoped CategoryTheory.Prod

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- A functor that takes products of certain objects to tensor products takes maps to products to
maps to tensor products. -/
theorem exists_map_tensor_of_product {D C : Type*} [Category* D] [Category* C]
    [MonoidalCategory C] {Q : ObjectProperty D} {T : D × D ⥤ D} {P : D ⥤ C}
    (θ : Q.ι.prod Q.ι ⋙ T ⋙ P ≅ (Q.ι ⋙ P).prod (Q.ι ⋙ P) ⋙ tensor C) {O J : D} (hO : Q O)
    (hJ : Q J) {N : ℤ → D} (hN : ∀ n, Q (N n)) {R : Type*} [Mul R] {φ : ∀ n, R → (N n ⟶ J)}
    {ι : O ⟶ J} (u : O ≅ T.obj (O, O)) (h : ∃ ω : J ⟶ T.obj (J, J),
      ι ≫ ω = u.hom ≫ T.map (ι ×ₘ ι) ∧ ∀ n m, ∃ ν : N (n + m) ⟶ T.obj (N n, N m), ∀ f g,
        ν ≫ T.map (φ n f ×ₘ φ m g) = φ (n + m) (f * g) ≫ ω) :
    ∃ (ω₀ : P.obj O ≅ P.obj O ⊗ P.obj O) (ω : P.obj J ⟶ P.obj J ⊗ P.obj J),
      P.map ι ≫ ω = ω₀.hom ≫ (P.map ι ⊗ₘ P.map ι) ∧
      ∀ n m, ∃ ν : P.obj (N (n + m)) ⟶ P.obj (N n) ⊗ P.obj (N m), ∀ f g,
        ν ≫ (P.map (φ n f) ⊗ₘ P.map (φ m g)) = P.map (φ (n + m) (f * g)) ≫ ω := by
  let i {A B : D} (hA : Q A) (hB : Q B) : P.obj (T.obj (A, B)) ≅ P.obj A ⊗ P.obj B :=
    θ.app (⟨A, hA⟩, ⟨B, hB⟩)
  have hi {A A' B B' : D} (hA : Q A) (hA' : Q A') (hB : Q B) (hB' : Q B') (f : A ⟶ A')
      (g : B ⟶ B') : P.map (T.map (f ×ₘ g)) ≫ (i hA' hB').hom =
        (i hA hB).hom ≫ (P.map f ⊗ₘ P.map g) :=
    θ.hom.naturality ((ObjectProperty.homMk f : (⟨A, hA⟩ : Q.FullSubcategory) ⟶ ⟨A', hA'⟩) ×ₘ
      (ObjectProperty.homMk g : (⟨B, hB⟩ : Q.FullSubcategory) ⟶ ⟨B', hB'⟩))
  obtain ⟨ω, hω, h⟩ := h
  refine ⟨P.mapIso u ≪≫ i hO hO, P.map ω ≫ (i hJ hJ).hom, ?_, fun n m => ?_⟩
  · rw [← P.map_comp_assoc, hω, P.map_comp_assoc, hi hO hJ hO hJ, Iso.trans_hom, Category.assoc,
      Functor.mapIso_hom]
  · obtain ⟨ν, hν⟩ := h n m
    refine ⟨P.map ν ≫ (i (hN n) (hN m)).hom, fun f g => ?_⟩
    rw [Category.assoc, ← hi (hN n) hJ (hN m) hJ, ← P.map_comp_assoc, hν, P.map_comp_assoc]

section DModules

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

variable (X) in
/-- **Functions are flat.** -/
theorem flatDModules_structureSheaf : flatDModules X (DModule.structureSheaf X) :=
  flatDModules_of_cover (W := fun U : X.left.affineOpens => U.1) (fun U => U.2)
    (fun x => (exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial).elim
      fun U h => ⟨⟨U, h.1⟩, h.2.1⟩) fun U =>
        let O : X.left.Modules := SheafOfModules.unit _
        have : Module.Projective Γ(X.left, U) Γ(O, U) :=
          inferInstanceAs (Module.Projective Γ(X.left, U) Γ(X.left, U))
        Scheme.projective_sections_of_iso (M := O) (forgetActionStructureModuleIso X).symm U

/-- **Extensions of flat D-modules from an affine open are flat.** -/
theorem flatDModules_extendAffine [X.left.IsSeparated] {W : X.left.Opens} (hW : IsAffineOpen W)
    {M : DModule X} (hM : flatDModules X M) : flatDModules X ((extendAffine hW).obj M) :=
  Scheme.isKFlatQuasicoherent_of_iso ((forgetActionComplex X).mapIso
    ((HomologicalComplex.singleMapHomologicalComplex (extendFromOpen W _) _ 0).app _))
    (isKFlatDModuleComplex_extend _ hW hM)

/-- Products of sections for a functor of two sheaves of modules over the differential operators
give products for quasi-coherent ones. -/
def SectionProducts.ofCurry {F : SheafOfModules.{u} (differentialOperatorSheaf X) ×
      SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf X)}
    {hF : ∀ M : DModule X × DModule X, isQuasicoherentDModule X (F.obj (M.1.obj, M.2.obj))}
    (μ : ∀ (M N : SheafOfModules.{u} (differentialOperatorSheaf X)) (U : X.left.Opens),
      DSections M U → DSections N U → DSections (F.obj (M, N)) U)
    (hμ : ∀ {M M' N N' : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : M ⟶ M')
      (g : N ⟶ N') {U : X.left.Opens} (m : DSections M U) (n : DSections N U),
        (F.map (f ×ₘ g)).val.app (op U) (μ M N U m n) =
          μ M' N' U (f.val.app (op U) m) (g.val.app (op U) n))
    (hres : ∀ {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} {U V : X.left.Opens}
      (h : V ≤ U) (m : DSections M U) (n : DSections N U),
        μ M N V (restrictDSection M h m) (restrictDSection N h n) =
          restrictDSection _ h (μ M N U m n))
    (hl : ∀ {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} {U : X.left.Opens}
      (a : Γ(X.left, U)) (m : DSections M U) (n : DSections N U),
        μ M N U (functionSMul M a m) n = functionSMul _ a (μ M N U m n))
    (hr : ∀ {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} {U : X.left.Opens}
      (a : Γ(X.left, U)) (m : DSections M U) (n : DSections N U),
        μ M N U m (functionSMul N a n) = functionSMul _ a (μ M N U m n))
    (u : structureModule X ≅ F.obj (structureModule X, structureModule X))
    (hu : ∀ {U : X.left.Opens} (a : Γ(X.left, U)), u.hom.val.app (op U) a =
      μ (structureModule X) (structureModule X) U a (1 : Γ(X.left, U))) :
    SectionProducts ((isQuasicoherentDModule X).lift
      ((isQuasicoherentDModule X).ι.prod (isQuasicoherentDModule X).ι ⋙
        Functor.uncurry.obj (Functor.curry.obj F)) hF) where
  mul M N {U} m n := μ M.obj N.obj U m n
  map_mul {_ N M' _} f g U m n :=
    (congrArg ((F.map (𝟙 M'.obj ×ₘ g.hom)).val.app (op U)) (hμ f.hom (𝟙 N.obj) m n)).trans
      (hμ (𝟙 M'.obj) g.hom _ _)
  resHom_mul h m n := (hres h m n).symm
  smul_mul_smul {M N U} a b m n :=
    (hl a m _).trans ((congrArg (functionSMul _ a) (hr b m n)).trans
      ((mul_smul (functionOperator U a) (functionOperator U b) _).symm.trans
        (congrArg (· • μ M.obj N.obj U m n) (_root_.map_mul (functionOperator U) a b).symm)))
  unit := (isQuasicoherentDModule X).isoMk u
  unit_app a := hu a

variable [CharZero k] [Smooth X.hom]

variable (X) in
/-- The products of sections of quasi-coherent D-modules. -/
def quasicoherentProducts : SectionProducts (quasicoherentTensor X) :=
  .ofCurry (fun M N U m n => sectionTensor M N U m n) tensorModules_map_sectionTensor
    sectionTensor_restrict sectionTensor_functionSMul_left sectionTensor_functionSMul_right
    (tensorFunctorUnit.app (structureModule X)) fun _ => rfl

/-- **The tensor product with a D-module that has its sections on an affine open** has its sections
there. -/
theorem hasSectionsOn_quasicoherentTensor [X.left.IsSeparated] {W : X.left.Opens}
    (hW : IsAffineOpen W) {M N : DModule X} (hN : HasSectionsOn W N.obj) :
    HasSectionsOn W ((quasicoherentTensor X).obj (M, N)).obj := fun V => by
  have : ((forgetAction X).obj M.obj).IsQuasicoherent := M.property
  have : ((forgetAction X).obj N.obj).IsQuasicoherent := N.property
  have : IsAffine W := hW
  have : IsAffineHom W.ι := MorphismProperty.of_postcomp (W := @IsAffineHom) (W' := @IsSeparated)
    W.ι (terminal.from X.left) inferInstance inferInstance
  have := isIso_tensorUnderlyingHom M.property N.property
  let e := tensorUnderlyingHom M.obj N.obj
  have h := (ConcreteCategory.bijective_of_isIso (e.app (V ⊓ W))).comp
    (Scheme.Modules.bijective_res_tensorObj_of_supported ((forgetAction X).obj M.obj)
      ((forgetAction X).obj N.obj) hN V)
  exact (Function.Bijective.of_comp_iff _ (ConcreteCategory.bijective_of_isIso (e.app V))).1
    ((congrArg Function.Bijective (funext (Scheme.Modules.res_app e inf_le_left))).mpr h)

end DModules

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}

/-- **Products of crystals of operators with poles.** -/
theorem exists_poleProduct (hE : ExtendsReductionPoints E) [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k))
    (X : (smoothSeparatedFiniteType k).FullSubcategory) [X.obj.left.IsSeparated]
    {W₀ W₁ : X.obj.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁) (hW : W₀ ⊔ W₁ = ⊤)
    {s : Γ(X.obj.left, W₁)} (hs : X.obj.left.basicOpen s = W₀ ⊓ W₁) :
    let P := singleFunctor (DModule X.obj) 0 ⋙ E X ⋙ toColours hm _
    let N := poleModules hs.ge h₀ h₁
    let ι := P.map (extendUnit h₁ (DModule.structureSheaf X.obj))
    ∃ (ω₀ : P.obj (DModule.structureSheaf X.obj) ≅
        P.obj (DModule.structureSheaf X.obj) ⊗ P.obj (DModule.structureSheaf X.obj))
      (ω : P.obj ((extendAffine h₁).obj (DModule.structureSheaf X.obj)) ⟶
        P.obj ((extendAffine h₁).obj (DModule.structureSheaf X.obj)) ⊗
          P.obj ((extendAffine h₁).obj (DModule.structureSheaf X.obj))),
      ι ≫ ω = ω₀.hom ≫ (ι ⊗ₘ ι) ∧
      ∀ n m : ℤ, ∃ ν : P.obj (N.obj (n + m)) ⟶ P.obj (N.obj n) ⊗ P.obj (N.obj m),
        ∀ f g : Γ(X.obj.left, W₁),
          ν ≫ (P.map (poleFunctional hs.ge h₀ h₁ n f) ⊗ₘ P.map (poleFunctional hs.ge h₀ h₁ m g)) =
            P.map (poleFunctional hs.ge h₀ h₁ (n + m) (f * g)) ≫ ω :=
  have hO := flatDModules_structureSheaf X.obj
  exists_map_tensor_of_product (nonempty_flatTensor_iso hE hm X).some hO
    (flatDModules_extendAffine h₁ hO) (flatDModules_poleModules hs.ge h₀ h₁ hW)
    (quasicoherentProducts X.obj).unit ((quasicoherentProducts X.obj).exists_poleProduct hs.ge h₀ h₁
      hW (hasSectionsOn_quasicoherentTensor h₁ (hasSectionsOn_extendFromOpen _)))

end SatakeTheory.CoarseFunctor

end
