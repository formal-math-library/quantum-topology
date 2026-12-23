import Canon.Lemmas.ClassicalLanglands.InvariantAlong.Biproduct
import Canon.Lemmas.LanglandsSatake.Kunneth.LocalisingCriterion
import Canon.Lemmas.SatakeTheory.Unique.OpenModules.ChainRule
import Canon.Lemmas.SatakeTheory.Unique.OpenModules.FactorMap

/-!
# D-modules on a product as modules on a factor

A D-module `M` on `X × Y` has a direct image to `Y` on which the operators of `Y` act. For affine
`X` this keeps quasi-coherence, detects isomorphisms, and turns inverse images along `1 × f` into
inverse images along `f`, as flat base change does for the modules over the functions.

## Main definitions and results

* `SatakeTheory.isQuasicoherentDModule_factorModule`
* `SatakeTheory.isIso_of_isIso_factorModule_map`
* `SatakeTheory.factorMap`: a map over `1 × f` as one over `f`.
* `SatakeTheory.isUniversal_factorMap`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry LanglandsSatake Opposite
  TopologicalSpace

namespace SatakeTheory

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Over (Spec (CommRingCat.of k))}
  [Smooth Y.hom] {p : Z ⟶ X} {q : Z ⟶ Y} (H : IsPullback p.left q.left X.hom Y.hom)
  (M : SheafOfModules.{u} (differentialOperatorSheaf Z))

/-- Restriction of sections of the module on the factor. -/
theorem restrictDSection_factorModule {V V' : Y.left.Opens} (h : V' ≤ V)
    (m : DSections M (q.left ⁻¹ᵁ V)) :
    restrictDSection ((factorModule H).obj M) h m = restrictDSection M (q.left.preimage_mono h) m :=
  rfl

/-- The functions of `Y` act on a module on `Z` as on its direct image. -/
def forgetActionFactorModuleIso : (forgetAction Y).obj ((factorModule H).obj M) ≅
    (Scheme.Modules.pushforward q.left).obj ((forgetAction Z).obj M) :=
  have h (U : Y.left.Opens) (a : Γ(Y.left, U)) (s : DSections M (q.left ⁻¹ᵁ U)) :
      functionSMul ((factorModule H).obj M) a s = functionSMul M ((q.left.app U).hom a) s := by
    rw [Scheme.Hom.app_eq_appLE]
    exact functionSMul_factorModule H M a s
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    { hom := PresheafOfModules.homMk
        { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.id (DSections M (q.left ⁻¹ᵁ U.unop))) }
        fun U => h U.unop
      inv := PresheafOfModules.homMk
        { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.id (DSections M (q.left ⁻¹ᵁ U.unop))) }
        fun U a s => (h U.unop a s).symm }

variable {M} {M' : SheafOfModules.{u} (differentialOperatorSheaf Z)}

/-- A quasi-coherent D-module on `X × Y` is quasi-coherent as a module on `Y`, when `X` is
quasi-compact and quasi-separated. -/
theorem isQuasicoherentDModule_factorModule [QuasiCompact X.hom] [QuasiSeparated X.hom]
    (hM : isQuasicoherentDModule Z M) : isQuasicoherentDModule Y ((factorModule H).obj M) :=
  have : ((forgetAction Z).obj M).IsQuasicoherent := hM
  have : QuasiCompact q.left := MorphismProperty.of_isPullback H inferInstance
  have : QuasiSeparated q.left := MorphismProperty.of_isPullback H inferInstance
  (SheafOfModules.isQuasicoherent Y.left.ringCatSheaf).prop_of_iso
    (forgetActionFactorModuleIso H M).symm (Scheme.Modules.isQuasicoherent_pushforward_obj q.left)

/-- For affine `X` the module on the factor detects isomorphisms of quasi-coherent D-modules. -/
theorem isIso_of_isIso_factorModule_map [IsAffine X.left] (hM : isQuasicoherentDModule Z M)
    (hM' : isQuasicoherentDModule Z M') (f : M ⟶ M') [IsIso ((factorModule H).map f)] : IsIso f :=
  have : ((forgetAction Z).obj M).IsQuasicoherent := hM
  have : ((forgetAction Z).obj M').IsQuasicoherent := hM'
  have : IsAffineHom q.left := MorphismProperty.of_isPullback H inferInstance
  isIso_of_isLocalizingOn f fun z => by
    obtain ⟨V, hV, hz, -⟩ := exists_isAffineOpen_mem_and_subset
      (show q.left z ∈ (⊤ : Y.left.Opens) from trivial)
    have hQ := hV.preimage q.left
    refine ⟨_, hQ, hz, Scheme.Modules.isLocalizingOn_of_isAffineOpen hQ,
      Scheme.Modules.isLocalizingOn_of_isAffineOpen hQ, ?_⟩
    exact ConcreteCategory.bijective_of_isIso
      ((SheafOfModules.evaluation _ (op V)).map ((factorModule H).map f))

variable [Smooth X.hom] {Y' Z' : Over (Spec (CommRingCat.of k))} [Smooth Y'.hom] {p' : Z' ⟶ X}
  {q' : Z' ⟶ Y'} (H' : IsPullback p'.left q'.left X.hom Y'.hom) {f : Y' ⟶ Y} {F : Z' ⟶ Z}
  (hp : F ≫ p = p') (hq : F ≫ q = q' ≫ f) {N : SheafOfModules.{u} (differentialOperatorSheaf Z')}

omit [CharZero k] [Smooth Y.hom] [Smooth X.hom] [Smooth Y'.hom] in
/-- A map over `1 × f` is semilinear over the functions of the factors. -/
theorem restrict_app_functionSMul_pullback (ψ : DModuleMap F M N) (V : Y.left.Opens)
    (a : Γ(Y.left, V)) (m : DSections M (q.left ⁻¹ᵁ V)) :
    restrictDSection N (preimage_le_preimage hq le_rfl)
        (ψ.app _ (functionSMul M (pullbackSections q le_rfl a) m)) =
      functionSMul N (pullbackSections q' le_rfl (pullbackSections f le_rfl a))
        (restrictDSection N (preimage_le_preimage hq le_rfl) (ψ.app _ m)) := by
  rw [ψ.app_smul]
  refine (restrictDSection_operatorSMul _ _ _).trans ?_
  rw [restrictOperators_mulOn, Scheme.Hom.app_eq_appLE]
  refine congrArg (fun b => functionSMul N b _) ?_
  exact (restrict_pullbackSections F le_rfl _ _).trans (pullbackSections_swap hq _ _ _ _ a)

/-- A map of D-modules over `1 × f : X × Y' → X × Y` as one over `f`. -/
def factorMap (ψ : DModuleMap F M N) :
    DModuleMap f ((factorModule H).obj M) ((factorModule H').obj N) :=
  mapOfChainRule
    (fun V => (restrictDSection N (preimage_le_preimage hq le_rfl)).comp (ψ.app (q.left ⁻¹ᵁ V)))
    (fun {V V'} h (m : DSections M (q.left ⁻¹ᵁ V)) => by
      refine Eq.trans ?_ (restrictDSection_factorModule H' N (f.left.preimage_mono h) _).symm
      refine (congrArg (fun t => restrictDSection N _ (ψ.app (q.left ⁻¹ᵁ V') t))
        (restrictDSection_factorModule H M h m)).trans ?_
      refine (congrArg (restrictDSection N _) (ψ.app_restrict (q.left.preimage_mono h) m)).trans ?_
      exact (restrictDSection_restrictDSection _ _ _).trans
        (restrictDSection_restrictDSection _ _ _).symm)
    (fun V a (m : DSections M (q.left ⁻¹ᵁ V)) =>
      (congrArg (fun t => restrictDSection N (preimage_le_preimage hq le_rfl) (ψ.app _ t))
        (functionSMul_factorModule H M a m)).trans
        ((restrict_app_functionSMul_pullback hq ψ V a m).trans
          (functionSMul_factorModule H' N (pullbackSections f le_rfl a) _).symm))
    fun {B} hB n e T h w hw (m : DSections M (q.left ⁻¹ᵁ B)) => by
      let D (j : Fin n) := (differentialFrameOn Y hB e).op j
      have hD (j) : IsVectorField (D j) := isVectorField_restrictOperators_op hB e (le_refl B) j
      have hres (t : DSections M (q.left ⁻¹ᵁ B)) :
          restrictDSection ((factorModule H').obj N) h
            (restrictDSection N (preimage_le_preimage hq le_rfl) (ψ.app _ t)) =
          restrictDSection N (preimage_le_preimage hq h) (ψ.app _ t) :=
        (restrictDSection_factorModule H' N h _).trans (restrictDSection_restrictDSection _ _ _)
      refine (congrArg (operatorSMul ((factorModule H').obj N) w) (hres m)).trans ?_
      refine (operatorSMul_factorModule H' N w _).trans ?_
      refine (IsFactorOperator.operatorSMul_app H hp hq ψ hB e
        (fun j => isFactorOperator_factorOperatorsOn H (D j))
        (fun j => isVectorField_factorOperatorsOn H (hD j)) h
        (isFactorOperator_factorOperatorsOn H' w) (isVectorField_factorOperatorsOn H' hw)
        m).trans ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      refine (functionSMul_factorModule H' N _ _).symm.trans ?_
      exact congrArg (functionSMul ((factorModule H').obj N) _) (hres _).symm

include H H' hp hq in
omit [CharZero k] [Smooth Y.hom] [Smooth X.hom] [Smooth Y'.hom] in
/-- The square of `1 × f` and `f` is cartesian. -/
theorem isPullback_of_products : IsPullback F.left q'.left q.left f.left := by
  subst hp
  refine IsPullback.of_right (h₁₂ := p.left) (h₂₂ := Y.hom) (v₁₃ := X.hom) ?_
    (congrArg CommaMorphism.left hq) H
  rw [Over.w f]
  exact H'

/-- Over affine opens a universal map over `1 × f` is a base change for the functions of `Y`. -/
theorem isBaseChangeMap_factorMap [IsAffine X.left] [Smooth Z.hom] [Smooth Z'.hom]
    (hM : isQuasicoherentDModule Z M) {ψ : DModuleMap F M N} (hψ : ψ.IsUniversal)
    {V : Y.left.Opens} (hV : IsAffineOpen V) {V' : Y'.left.Opens} (hV' : IsAffineOpen V')
    (h : V' ≤ f.left ⁻¹ᵁ V) :
    (f.left.appLE V V' h).hom.IsBaseChangeMap
      (M := Γ((forgetAction Y).obj ((factorModule H).obj M), V))
      (N := Γ((forgetAction Y').obj ((factorModule H').obj N), V'))
      ((restrictDSection ((factorModule H').obj N) h).comp ((factorMap H H' hp hq ψ).app V)) := by
  have : ((forgetAction Z).obj M).IsQuasicoherent := hM
  have K := isPullback_of_products H H' hp hq
  have : IsAffineHom q.left := MorphismProperty.of_isPullback H inferInstance
  have : IsAffineHom q'.left := MorphismProperty.of_isPullback H' inferInstance
  have hU : IsAffineOpen (q.left ⁻¹ᵁ V) := hV.preimage q.left
  have hU' : IsAffineOpen (q'.left ⁻¹ᵁ V') := hV'.preimage q'.left
  have hle := preimage_le_preimage hq h
  have hUY : q'.left ⁻¹ᵁ V' = F.left ⁻¹ᵁ (q.left ⁻¹ᵁ V) ⊓ q'.left ⁻¹ᵁ V' :=
    (inf_eq_right.2 hle).symm
  have hpo := ((isIso_pushoutSection_iff K h le_rfl hUY).1
    (isIso_pushoutSection_of_isAffineOpen K h le_rfl hUY hV hV' hU)).flip
  have hc := CommRingCat.isBaseChangeMap_comp_of_isPushout hpo (hψ.isBaseChangeMap hU hU' hle)
  let : Module Γ(Y.left, V) Γ((forgetAction Z).obj M, q.left ⁻¹ᵁ V) :=
    Module.compHom _ (q.left.appLE V (q.left ⁻¹ᵁ V) le_rfl).hom
  let : Module Γ(Y'.left, V') Γ((forgetAction Z').obj N, q'.left ⁻¹ᵁ V') :=
    Module.compHom _ (q'.left.appLE V' (q'.left ⁻¹ᵁ V') le_rfl).hom
  refine hc.of_addEquiv (RingEquiv.refl _) (RingEquiv.refl _) (fun _ => rfl) (AddEquiv.refl _)
    (AddEquiv.refl _) (fun r x => ?_) (fun r x => ?_) fun x => ?_
  · exact (functionSMul_factorModule H M r x).symm
  · exact (functionSMul_factorModule H' N r x).symm
  · exact (restrictDSection_factorModule H' N h _).trans (restrictDSection_restrictDSection _ _ _)

/-- **Inverse images along `1 × f` are inverse images along `f`** for the modules on the factor. -/
theorem isUniversal_factorMap [IsAffine X.left] [Smooth Z.hom] [Smooth Z'.hom]
    (hM : isQuasicoherentDModule Z M) {ψ : DModuleMap F M N} (hψ : ψ.IsUniversal) :
    (factorMap H H' hp hq ψ).IsUniversal := by
  have hW : isQuasicoherentDModule Y ((factorModule H).obj M) :=
    isQuasicoherentDModule_factorModule H hM
  have : ((forgetAction Y).obj ((factorModule H).obj M)).IsQuasicoherent := hW
  have hu := isUniversal_transferUnit f hW
  obtain ⟨g, hg, -⟩ := hu _ (factorMap H H' hp hq ψ)
  have hiso : IsIso ((SheafOfModules.toSheaf _).map g) := by
    let B : {V' : Y'.left.Opens // IsAffineOpen V' ∧ ∃ V : Y.left.Opens, IsAffineOpen V ∧
      V' ≤ f.left ⁻¹ᵁ V} → Y'.left.Opens := Subtype.val
    have hB : Opens.IsBasis (Set.range B) := Opens.isBasis_iff_nbhd.2 fun {U y} hy => by
      obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset
        (show f.left y ∈ (⊤ : Y.left.Opens) from trivial)
      obtain ⟨V', hV', hyV', hle⟩ := exists_isAffineOpen_mem_and_subset
        (show y ∈ U ⊓ f.left ⁻¹ᵁ V from ⟨hy, hyV⟩)
      exact ⟨V', ⟨⟨V', hV', V, hV, fun _ h => (hle h).2⟩, rfl⟩, hyV', fun _ h => (hle h).1⟩
    refine TopCat.Sheaf.isIso_iff_isIso_basis hB fun ⟨V', hV', V, hV, h⟩ =>
      (ConcreteCategory.isIso_iff_bijective _).2 ?_
    refine (hu.isBaseChangeMap hV hV' h).bijective_of_comp
      (isBaseChangeMap_factorMap H H' hp hq hM hψ hV hV' h)
      { ((((forgetAction Y').map g).app V').hom : _ →+ _) with
        map_smul' := Scheme.Modules.Hom.app_smul ((forgetAction Y').map g) } fun m => ?_
    refine (PresheafOfModules.naturality_apply g.val (homOfLE h).op _).trans ?_
    exact congrArg (restrictDSection _ h) (hg V m)
  have : IsIso g := isIso_of_reflects_iso g (SheafOfModules.toSheaf _)
  have e : factorMap H H' hp hq ψ = DModuleMap.postHom (transferUnit f _) (asIso g).hom :=
    DModuleMap.ext (funext fun V => AddMonoidHom.ext fun m => (hg V m).symm)
  exact e ▸ hu.postHom_iso (asIso g)

end SatakeTheory

end
