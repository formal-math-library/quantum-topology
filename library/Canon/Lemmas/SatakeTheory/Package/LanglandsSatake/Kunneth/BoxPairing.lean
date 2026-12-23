import Canon.ClassicalLanglands.DModule.ExternalProduct
import Canon.ClassicalLanglands.DModule.ExternalTensor
import Canon.Lemmas.ClassicalLanglands.SixOperations.CechResolution
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Kunneth.LocalisingCriterion
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Kunneth.ProductChart
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.VectorFieldCalculus
import Canon.Lemmas.SatakeCategory.CoordinateVectorFields
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Pairings into an external product on the products of affine opens

Let `φ` be a natural pairing of the modules `M` on `X` with a fixed module on `Z` into `b M` on
a product `P` of `X` and `Z`, bijective from `M(U) ⊗ C(V)` to the sections over the product of
affine `U` and `V`. A vector field which is `D` on the first coordinates and kills the second acts
as `D ⊗ 1`, and `b` takes a module extended from an affine open `A` to one extended from the
preimage of `A`.

## Main results

* `LanglandsSatake.pairingLinear`, `LanglandsSatake.pairingTensor`
* `LanglandsSatake.operatorSMul_pairing_of_isVectorField`
* `LanglandsSatake.ops_pairing_prodFibreChart`
* `LanglandsSatake.isIso_extendFromOpenUnit_preimage_fst`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands ClassicalLanglands.SixOperations
  ClassicalLanglands.SixOperations.SheafRightQuotient

open scoped TensorProduct

namespace SatakePackage

/-- The semiring of the ring of a subalgebra is that of the subalgebra. -/
theorem Subalgebra.toRing_toSemiring {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (S : Subalgebra R A) : S.toRing.toSemiring = S.toSemiring :=
  rfl

end SatakePackage

namespace SatakePackage.LanglandsSatake

/-- The action of a bundled ring on a module. -/
abbrev ringSMul {R : RingCat.{u}} (M : ModuleCat.{u} R) (r : R) (m : M) : M :=
  r • m

/-- A sum of products acts as the sum of the composites, also if the sum is taken for an equal
semiring structure. -/
theorem ringSMul_sum_mul {R : RingCat.{u}} (M : ModuleCat.{u} R) {s : Semiring R}
    (hs : R.ring.toSemiring = s) {ι : Type*} [Fintype ι] {f d : ι → R} {w : R}
    (h : w = ∑ i, f i * d i) (m : M) :
    ringSMul M w m = ∑ i, ringSMul M (f i) (ringSMul M (d i) m) := by
  subst hs
  exact (congrArg (ringSMul M · m) h).trans
    (Finset.sum_smul.trans (Finset.sum_congr rfl fun i _ => mul_smul _ _ _))

attribute [local instance] sectionsAlgebra sectionsScalars

variable {k : Type u} [Field k]

section Linear

variable {X Z P : Over (Spec (CommRingCat.of k))} {p : P ⟶ X} {q : P ⟶ Z}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {C : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {E : SheafOfModules.{u} (differentialOperatorSheaf P)} (φ : DModulePairing p q M C E)
  {U : X.left.Opens} {V : Z.left.Opens}

/-- The zero function acts by zero. -/
theorem functionSMul_zero (N : SheafOfModules.{u} (differentialOperatorSheaf X))
    (m : DSections N U) : functionSMul N 0 m = 0 :=
  (congrArg (ringSMul (N.val.obj (op U)) · m) (map_zero (functionRingHom X U))).trans
    (zero_smul _ m)

/-- Constants act as the multiples of one by them. -/
theorem functionSMul_algebraMap (N : SheafOfModules.{u} (differentialOperatorSheaf X)) (c : k)
    (m : N.val.obj (op U)) :
    functionSMul N (algebraMap k Γ(X.left, U) c) m = c • m := by
  refine congrArg (fun r => operatorSMul N r m) (Subtype.ext (funext fun T => LinearMap.ext
    fun a => ?_))
  change restrictSections X T.2 (algebraMap k Γ(X.left, U) c) * a = c • a
  rw [AlgHom.commutes, ← Algebra.smul_def]

/-- A pairing is linear over the constants in both variables. -/
def pairingLinear (U : X.left.Opens) (V : Z.left.Opens) :
    M.val.obj (op U) →ₗ[k] C.val.obj (op V) →ₗ[k]
      E.val.obj (op (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V)) :=
  LinearMap.mk₂ k (fun m n => φ.app U V m n)
    (fun m m' n => (congrArg (fun g => g n) (map_add (φ.app U V) m m')).trans rfl)
    (fun c m n => by
      rw [← functionSMul_algebraMap M c m, φ.app_smul_left, Scheme.Hom.app_eq_appLE,
        appLE_base_algebraMap, AlgHom.commutes]
      exact functionSMul_algebraMap _ c _)
    (fun m n n' => map_add (φ.app U V m) n n')
    (fun c m n => by
      rw [← functionSMul_algebraMap C c n, φ.app_smul_right, Scheme.Hom.app_eq_appLE,
        appLE_base_algebraMap, AlgHom.commutes]
      exact functionSMul_algebraMap _ c _)

/-- The map out of the tensor product of sections given by a pairing. -/
def pairingTensor (U : X.left.Opens) (V : Z.left.Opens) :
    M.val.obj (op U) ⊗[k] C.val.obj (op V) →ₗ[k]
      E.val.obj (op (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V)) :=
  TensorProduct.lift (pairingLinear φ U V)

@[simp]
theorem pairingTensor_tmul (m : M.val.obj (op U)) (n : C.val.obj (op V)) :
    pairingTensor φ U V (m ⊗ₜ n) = φ.app U V m n :=
  rfl

/-- A vector field which is `D` on the coordinates of the first factor and kills those of the
second acts on `m ⊠ n` through `D m`. -/
theorem operatorSMul_pairing_of_isVectorField [CharZero k] {U₀ : X.left.Opens}
    (hU₀ : IsAffineOpen U₀) (hle : U ≤ U₀) (hV : IsAffineOpen V)
    {r s : ℕ} (x : CoordinateSystem k Γ(X.left, U₀) (Fin r))
    (y : CoordinateSystem k Γ(Z.left, V) (Fin s))
    {v : differentialOperatorsOn P (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V)} (hv : IsVectorField v)
    {D : differentialOperatorsOn X U} (hD : IsVectorField D)
    (hvx : ∀ i, v.1 ⟨_, le_rfl⟩
        (restrictSections P inf_le_left ((p.left.app U).hom (restrictSections X hle (x.coord i)))) =
      restrictSections P inf_le_left
        ((p.left.app U).hom (D.1 ⟨U, le_rfl⟩ (restrictSections X hle (x.coord i)))))
    (hvy : ∀ j, v.1 ⟨_, le_rfl⟩
      (restrictSections P inf_le_right ((q.left.app V).hom (y.coord j))) = 0)
    (m : DSections M U) (n : DSections C V) :
    operatorSMul E v (φ.app U V m n) = φ.app U V (operatorSMul M D m) n := by
  let a (i : Fin r) := restrictSections X hle (x.coord i)
  let m' (i : Fin r) :=
    operatorSMul M (restrictOperators X hle ((differentialFrameOn X hU₀ x).op i)) m
  have hm : RepresentsDerivative M U m a m' := fun U' hU' w hw => by
    refine (ringSMul_sum_mul (M.val.obj (op U')) (Subalgebra.toRing_toSemiring _)
      (vectorField_eq_sum hU₀ x (hU'.trans hle) hw) (restrictDSection M hU' m)).trans
        (Finset.sum_congr rfl fun i _ => ?_)
    refine (congrArg (functionSMul M _) ?_).trans
      (congrArg (fun q => functionSMul M (w.1 ⟨U', le_rfl⟩ q) _)
        (restrictSections_restrictSections X hle hU' _).symm)
    refine (congrArg (fun Q => operatorSMul M Q (restrictDSection M hU' m)) ?_).trans
      (restrictDSection_operatorSMul hU'
        (restrictOperators X hle ((differentialFrameOn X hU₀ x).op i)) m).symm
    rfl
  have hn := representsDerivative_coord (M := C) hV y n
  have h := φ.app_derivative U V m n _ _ _ _ hm hn _ le_rfl v hv
  have e : ∀ {T : Over (Spec (CommRingCat.of k))} (N : SheafOfModules.{u}
      (differentialOperatorSheaf T)) {W : T.left.Opens} (z : DSections N W),
      restrictDSection N (le_refl W) z = z := fun N W z => resHom_self N le_rfl z
  rw [e] at h
  refine h.trans ?_
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  have hD' := hm U le_rfl D hD
  rw [e] at hD'
  rw [hD', map_sum, AddMonoidHom.finsetSum_apply]
  refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_eq_zero fun j _ => ?_)).trans (add_zero _)
  · rw [e, e, φ.app_smul_left, restrictSections_self, hvx, restrictSections_self]
  · rw [restrictSections_self, hvy, functionSMul_zero]

end Linear

section Chart

variable [CharZero k] {X Y Z P Q : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] {f : X ⟶ Y}
  {p : P ⟶ X} {q : P ⟶ Z} (H : IsPullback p.left q.left X.hom Z.hom) {pY : Q ⟶ Y} {qY : Q ⟶ Z}
  (HY : IsPullback pY.left qY.left Y.hom Z.hom) {F : P ⟶ Q} (hp : F ≫ pY = p ≫ f)
  (hq : F ≫ qY = q) {d n : ℕ} (c : FibreChart f d) {W : Z.left.Opens} (hW : IsAffineOpen W)
  (e : CoordinateSystem k Γ(Z.left, W) (Fin n))
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {C : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {E : SheafOfModules.{u} (differentialOperatorSheaf P)}
  (φ : DModulePairing p q M C E)

/-- The derivations along the fibres of a product chart act on `m ⊠ n` through `m`, over every
open of the chart of `f`. -/
theorem ops_pairing_prodFibreChart_res {U : X.left.Opens} (hU : U ≤ c.source) (l : Fin d)
    (m : DSections M U) (t : DSections C W) :
    operatorSMul E (restrictOperators P
        (inf_le_inf_right _ (p.left.preimage_mono hU) :
          prodOpen p q U W ≤ prodOpen p q c.source W) ((prodFibreChart H HY hp hq c hW e).ops l))
        (φ.app U W m t) =
      φ.app U W (operatorSMul M (restrictOperators X hU (c.ops l)) m) t := by
  let c' := prodFibreChart H HY hp hq c hW e
  let hle : prodOpen p q U W ≤ prodOpen p q c.source W :=
    inf_le_inf_right _ (p.left.preimage_mono hU)
  have hop : ∀ {T S : Over (Spec (CommRingCat.of k))} {g : T ⟶ S} (c : FibreChart g d),
      IsVectorField (c.ops l) := fun c =>
    isVectorField_restrictOperators_op c.isAffineOpen_source c.sourceCoord le_rfl _
  have hval : ∀ {T S : Over (Spec (CommRingCat.of k))} {g : T ⟶ S} (c : FibreChart g d)
      {U : T.left.Opens} (hU : U ≤ c.source) (a : Γ(T.left, c.source)),
      (restrictOperators T hU (c.ops l)).1 ⟨U, le_rfl⟩ (restrictSections T hU a) =
        restrictSections T hU (c.sourceCoord.deriv (Fin.natAdd c.dim l) a) :=
    fun {T} _ _ c {U} hU a => ((c.ops l).2.1 ⟨c.source, le_rfl⟩ ⟨U, hU⟩ hU a).symm.trans
      (congrArg (restrictSections T hU)
        (differentialFrameOn_op_apply T c.isAffineOpen_source c.sourceCoord _ a))
  have hpa : ∀ a, restrictSections P (inf_le_left : prodOpen p q U W ≤ _)
      ((p.left.app U).hom (restrictSections X hU a)) =
        restrictSections P hle (fstSection p q c.source W a) := fun a => by
    rw [Scheme.Hom.app_eq_appLE]
    exact ((restrict_pullbackSections p le_rfl inf_le_left _).trans
      (pullbackSections_restrict p inf_le_left hU a).symm).trans
        (restrict_pullbackSections p inf_le_left hle a).symm
  have hqa : ∀ a, restrictSections P (inf_le_right : prodOpen p q U W ≤ _)
      ((q.left.app W).hom a) =
        restrictSections P hle (sndSection p q c.source W a) := fun a => by
    rw [Scheme.Hom.app_eq_appLE]
    exact (restrict_pullbackSections q le_rfl inf_le_right a).trans
      (restrict_pullbackSections q inf_le_right hle a).symm
  refine operatorSMul_pairing_of_isVectorField φ c.isAffineOpen_source hU hW c.sourceCoord e
    ((hop c').restrict hle) ((hop c).restrict hU) (fun i => ?_) (fun j => ?_) m t
  · refine Eq.trans (congrArg (fun z => (restrictOperators P hle (c'.ops l)).1
        ⟨prodOpen p q U W, le_rfl⟩ z) (hpa (c.sourceCoord.coord i))) (Eq.trans ?_
      ((congrArg (fun z => restrictSections P (inf_le_left : prodOpen p q U W ≤ _)
        ((p.left.app U).hom z))
          (hval c hU (c.sourceCoord.coord i))).trans (hpa _)).symm)
    exact (hval c' hle _).trans
      (congrArg _ (deriv_natAdd_prodFibreChart_fst H HY hp hq c hW e l (c.sourceCoord.coord i)))
  · rw [hqa (e.coord j)]
    exact (hval c' hle _).trans
      ((congrArg _ (deriv_natAdd_prodFibreChart_snd H HY hp hq c hW e l _)).trans (map_zero _))

/-- The derivations along the fibres of a product chart act on `m ⊠ n` through `m`. -/
theorem ops_pairing_prodFibreChart (l : Fin d) (m : DSections M c.source) (t : DSections C W) :
    operatorSMul E ((prodFibreChart H HY hp hq c hW e).ops l) (φ.app c.source W m t) =
      φ.app c.source W (operatorSMul M (c.ops l) m) t :=
  ops_pairing_prodFibreChart_res H HY hp hq c hW e φ le_rfl l m t

end Chart

section Unit

variable {X Z P : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] {p : P ⟶ X} {q : P ⟶ Z}
  {C : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {b : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf P)}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  (φ : DModulePairing p q M C (b.obj M))

/-- For a module extended from an affine open `A`, its box is extended from the preimage of `A`. -/
theorem isIso_extendFromOpenUnit_preimage_fst
    (H : IsPullback p.left q.left X.hom Z.hom) (hqc : isQuasicoherentDModule P (b.obj M))
    (hbij : ∀ U V, IsAffineOpen U → IsAffineOpen V → Function.Bijective (pairingTensor φ U V))
    {A : X.left.Opens} (hA : IsAffineOpen A)
    [IsIso ((extendFromOpenUnit A (differentialOperatorSheaf X)).app M)] :
    IsIso ((extendFromOpenUnit (p.left ⁻¹ᵁ A)
      (differentialOperatorSheaf P)).app (b.obj M)) := by
  have : X.left.IsSeparated := ⟨by rw [← terminal.comp_from X.hom]; infer_instance⟩
  have : ((forgetAction P).obj (b.obj M)).IsQuasicoherent := hqc
  refine isIso_of_isLocalizingOn (M := b.obj M)
    (N := (extendFromOpen _ (differentialOperatorSheaf P)).obj (b.obj M)) _ fun x => ?_
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (show p.left x ∈ (⊤ : X.left.Opens) from trivial)
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset
    (show q.left x ∈ (⊤ : Z.left.Opens) from trivial)
  let Q := p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V
  have he : p.left ⁻¹ᵁ A ⊓ Q = p.left ⁻¹ᵁ (A ⊓ U) ⊓ q.left ⁻¹ᵁ V := by
    rw [Scheme.Hom.preimage_inf, inf_assoc]
  have hAU : IsAffineOpen (A ⊓ U) := hA.inf hU
  refine ⟨Q, isAffineOpen_prodOpen H hU hV, ⟨hxU, hxV⟩,
    Scheme.Modules.isLocalizingOn_of_isAffineOpen (isAffineOpen_prodOpen H hU hV),
    isLocalizingOn_extendFromOpen (Scheme.Modules.isLocalizingOn_of_isAffineOpen
      (he ▸ isAffineOpen_prodOpen H hAU hV)), ?_⟩
  let res : M.val.obj (op U) →ₗ[k] M.val.obj (op (A ⊓ U)) :=
    { toFun := resHom M inf_le_right
      map_add' := map_add _
      map_smul' := fun c m => (linearRestrict (X := X) inf_le_right).app M |>.hom.map_smul c m }
  have hres : Function.Bijective res := ConcreteCategory.bijective_of_isIso ((sectionsAt U).map
    ((extendFromOpenUnit A (differentialOperatorSheaf X)).app M))
  let eT := TensorProduct.congr (LinearEquiv.ofBijective res hres)
    (LinearEquiv.refl k (C.val.obj (op V)))
  have hle : p.left ⁻¹ᵁ (A ⊓ U) ⊓ q.left ⁻¹ᵁ V ≤ Q :=
    inf_le_inf_right _ (p.left.preimage_mono inf_le_right)
  have key : ∀ t, resHom (b.obj M) hle (pairingTensor φ U V t) =
      pairingTensor φ (A ⊓ U) V (eT t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add t t' h h' => simp only [map_add, h, h']
    | tmul m n =>
      refine Eq.trans ?_ ((congrArg (φ.app (A ⊓ U) V (resHom M inf_le_right m))
        (resHom_self C le_rfl n)).symm.trans rfl).symm
      exact (φ.app_restrict (inf_le_right : A ⊓ U ≤ U) (le_refl V) m n).symm
  have h₁ : Function.Bijective (resHom (b.obj M) hle) := by
    refine (Function.Bijective.of_comp_iff _ (hbij U V hU hV)).1 ?_
    rw [show (resHom (b.obj M) hle) ∘ pairingTensor φ U V = pairingTensor φ (A ⊓ U) V ∘ eT from
      funext key]
    exact (hbij _ _ hAU hV).comp eT.bijective
  have h₂ : Function.Bijective (resHom (b.obj M) he.le) :=
    Function.bijective_iff_has_inverse.2 ⟨resHom (b.obj M) he.ge,
      fun z => (resHom_resHom _ _ _ z).trans (resHom_self _ _ z),
      fun z => (resHom_resHom _ _ _ z).trans (resHom_self _ _ z)⟩
  have e : ⇑(resHom (b.obj M) (inf_le_right : p.left ⁻¹ᵁ A ⊓ Q ≤ Q)) =
      resHom (b.obj M) he.le ∘ resHom (b.obj M) hle :=
    funext fun z => (resHom_resHom (b.obj M) he.le hle z).symm
  exact (show Function.Bijective (resHom (b.obj M) (inf_le_right : p.left ⁻¹ᵁ A ⊓ Q ≤ Q)) from
    e ▸ h₂.comp h₁)

end Unit

end SatakePackage.LanglandsSatake

end
