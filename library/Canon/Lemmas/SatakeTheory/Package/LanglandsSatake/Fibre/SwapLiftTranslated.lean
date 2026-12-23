import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.RootSplitFamily
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapLift
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapTranslationSlices

/-!
# The lift into the translated family of the opposite pair

Let `L` and `L'` be modules on the lattices times the line without submodule or quotient at the
origin, which restrict, where the parameter is invertible, to the direct images by the sums of
lattices at `0` and `t` of modules on pairs of levels `N`, `a`, resp. `a`, `N`. The translation
carries the restriction of `L'` to a direct image by the sums of the first kind, so every map
between the cuts of `L` and of the inverse image of `L'` at a point `c ≠ 0` is that of a map.

## Main results

* `LanglandsSatake.nonempty_restrictDModules_translation_iso`: the restriction of the translated
  family.
* `LanglandsSatake.surjective_map_of_eq_of_iso`: fullness along an isomorphism of the target.
* `LanglandsSatake.exists_map_cutTarget_eq_translation`: the lift.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  LanglandsStatement

open scoped Polynomial

open Polynomial (X C)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] smooth_smoothVariety MatrixRealisation.smooth_latticeAmbient smooth_prod

section Congruence

variable {k : Type u} [Field k]

/-- Injectivity of the restrictions to the parts in an open set, for equal data. -/
theorem injective_res_of_heq {X X' : Over (Spec (CommRingCat.of k))}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {M' : SheafOfModules.{u} (differentialOperatorSheaf X')} {W : X.left.Opens} {W' : X'.left.Opens}
    (h : ∀ U : X.left.Opens, Function.Injective
      (M.val.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op)) (hX : X = X') (hM : HEq M M')
    (hW : HEq W W') (U : X'.left.Opens) :
    Function.Injective (M'.val.map (homOfLE (inf_le_left : U ⊓ W' ≤ U)).op) := by
  subst hX
  obtain rfl := eq_of_heq hM
  obtain rfl := eq_of_heq hW
  exact h U

/-- Fullness of the cut functor on the maps of two modules, for equal data. -/
theorem surjective_cutTarget_map_of_eq {Y Y' : Over (Spec (CommRingCat.of k))} (hY : Y = Y')
    {r : k[X]} {L M : SheafOfModules.{u} (differentialOperatorSheaf (Y ⨯ baseOver k k[X]))}
    {L' M' : SheafOfModules.{u} (differentialOperatorSheaf (Y' ⨯ baseOver k k[X]))}
    (hL : HEq L L') (hM : HEq M M')
    (h : ∀ ψ : (cutTarget (parameterFunction Y r)).obj L ⟶ (cutTarget (parameterFunction Y r)).obj
        M,
      ∃ f : L ⟶ M, (cutTarget (parameterFunction Y r)).map f = ψ) :
    Function.Surjective ((cutTarget (parameterFunction Y' r)).map : (L' ⟶ M') → _) := by
  subst hY
  obtain rfl := eq_of_heq hL
  obtain rfl := eq_of_heq hM
  exact h

/-- A restriction that is a direct image of an inverse image, for equal data. -/
theorem nonempty_restrict_iso_of_heq [CharZero k]
    {S S' T T' A A' B B' : Over (Spec (CommRingCat.of k))}
    [Smooth S.hom] [Smooth S'.hom] [Smooth T.hom] [Smooth T'.hom]
    (hS : S = S') (hT : T = T') (hA : A = A') (hB : B = B') {j : S ⟶ B} {j' : S' ⟶ B'}
    (hj : HEq j j') [IsOpenImmersion j.left] [IsOpenImmersion j'.left] {f : T ⟶ S} {f' : T' ⟶ S'}
    (hf : HEq f f') {p : T ⟶ A} {p' : T' ⟶ A'} (hp : HEq p p')
    {L : SheafOfModules.{u} (differentialOperatorSheaf B)}
    {L' : SheafOfModules.{u} (differentialOperatorSheaf B')} (hL : HEq L L')
    {N : SheafOfModules.{u} (differentialOperatorSheaf A)}
    {N' : SheafOfModules.{u} (differentialOperatorSheaf A')} (hN : HEq N N')
    (e : (restrictDModules j).obj L ≅ (pushforwardDModule f).obj ((modulePullback p).obj N)) :
    Nonempty ((restrictDModules j').obj L' ≅
      (pushforwardDModule f').obj ((modulePullback p').obj N')) := by
  subst hS hT hA hB
  obtain rfl := eq_of_heq hj
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hL
  obtain rfl := eq_of_heq hN
  exact ⟨e⟩

end Congruence

/-- A functor full on the maps into `M'` is full on those into an isomorphic object. -/
theorem surjective_map_of_eq_of_iso {A B : Type*} [Category A] [Category B] (F : A ⥤ B)
    {L M M' : A} (e : M ≅ M') {G : A ⥤ B}
    (h : ∀ ψ : G.obj L ⟶ G.obj M', ∃ f : L ⟶ M', G.map f = ψ) (hG : G = F) :
    Function.Surjective (F.map : (L ⟶ M) → _) := fun ψ => by
  subst hG
  obtain ⟨f, hf⟩ := h (ψ ≫ G.map e.hom)
  exact ⟨f ≫ e.inv, by rw [Functor.map_comp, hf, Category.assoc, ← Functor.map_comp, e.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id]⟩

/-- A functor full on the maps into `M'` is full on those into an isomorphic object. -/
theorem surjective_map_of_targetIso {A B : Type*} [Category A] [Category B] (F : A ⥤ B)
    {L M M' : A} (e : M ≅ M') (h : Function.Surjective (F.map : (L ⟶ M') → _)) :
    Function.Surjective (F.map : (L ⟶ M) → _) :=
  surjective_map_of_eq_of_iso F e h rfl

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {N a b : ℕ} [IsAlgClosed k] [CharZero k] [Algebra.Smooth k k[X]]
  {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra.Smooth k R'] [Algebra k[X] R']
  [IsScalarTower k k[X] R'] [IsLocalization.Away (X : k[X]) R']
  [Smooth (ρ.latticeAmbient b k ⨯ baseOver k k[X]).hom]
  [Smooth (ρ.latticeAmbient b k ⨯ baseOver k R').hom]
  [Smooth ((ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R').hom]
  [Smooth ((ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k) ⨯ baseOver k R').hom]
  [IsOpenImmersion (parameterChange (IsScalarTower.toAlgHom k k[X] R')
    (ρ.latticeAmbient b k)).left]
  (hb : N + a = b) (hs : IsUnit (IsScalarTower.toAlgHom k k[X] R' X)) {r q r' q' : R'[X]}
  (hq : IsRootMultiplier N a (IsScalarTower.toAlgHom k k[X] R' X) r q)
  (hq' : IsRootMultiplier a N (IsScalarTower.toAlgHom k k[X] R' X) r' q')
  {L' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k ⨯ baseOver k k[X]))}
  {N₂ : SheafOfModules.{u} (differentialOperatorSheaf
    (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k))}
  (e' : (restrictDModules (parameterChange (IsScalarTower.toAlgHom k k[X] R')
      (ρ.latticeAmbient b k))).obj L' ≅
    (pushforwardDModule (familySumAmbient ρ
        (slotRootSplit ρ a N b (IsScalarTower.toAlgHom k k[X] R' X) r' q')
        fun j => (exists_inverse_slotRootSplit ρ hs hq' (by omega) j).imp fun _ e => e.1)).obj
      ((modulePullback (prod.fst : (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k) ⨯
        baseOver k R' ⟶ _)).obj N₂))

omit [IsAlgClosed k] [Algebra.Smooth k k[X]] [Algebra.Smooth k R'] in
include e' in
/-- **The restriction of the translated family** is a direct image by the sums of the opposite
pair. -/
theorem nonempty_restrictDModules_translation_iso :
    haveI : IsIso (lineProductTranslation ρ b).left :=
      inferInstanceAs (IsIso ((Over.forget _).map
        (productTranslation ρ b lineInvolution_comp_self lineInvolution_X).hom))
    Nonempty ((restrictDModules (parameterChange (IsScalarTower.toAlgHom k k[X] R')
        (ρ.latticeAmbient b k))).obj ((restrictDModules (lineProductTranslation ρ b)).obj L') ≅
      (pushforwardDModule (familySumAmbient ρ
          (slotRootSplit ρ N a b (IsScalarTower.toAlgHom k k[X] R' X) r q)
          fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1)).obj
        ((modulePullback (prod.fst : (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⨯
          baseOver k R' ⟶ _)).obj
          ((modulePullback (prod.lift prod.snd prod.fst : ρ.latticeAmbient N k ⨯
            ρ.latticeAmbient a k ⟶ ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k)).obj N₂))) := by
  obtain ⟨σ', hσ', hs'', hι⟩ := exists_involution_away (R' := R')
    lineInvolution_comp_self (X : k[X]) lineInvolution_X
  -- with the root written as in the sums
  have hs' : σ' (IsScalarTower.toAlgHom k k[X] R' X) = -IsScalarTower.toAlgHom k k[X] R' X := hs''
  let j := parameterChange (IsScalarTower.toAlgHom k k[X] R') (ρ.latticeAmbient b k)
  let τ' := (productTranslation ρ b hσ' hs').hom
  let θ : (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R' ⟶
      (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k) ⨯ baseOver k R' :=
    prod.map (prod.lift prod.snd prod.fst) (baseMap k σ')
  have : IsIso (lineProductTranslation ρ b).left :=
    inferInstanceAs (IsIso ((Over.forget _).map
      (productTranslation ρ b lineInvolution_comp_self lineInvolution_X).hom))
  have : IsIso τ'.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (productTranslation ρ b hσ' hs').hom))
  have : IsIso θ.left := isIso_swap_baseMap hσ' _ _
  obtain ⟨c⟩ := nonempty_restrictDModules_comp_iso j (lineProductTranslation ρ b) τ' j
    (parameterChange_productTranslation ρ b lineInvolution_comp_self lineInvolution_X hσ' hs' _ hι
      rfl)
  obtain ⟨d⟩ := nonempty_translation_sum_iso ρ hσ' hs' hs hb hq hq'
  let sums := familySumAmbient ρ (slotRootSplit ρ N a b (IsScalarTower.toAlgHom k k[X] R' X) r q)
    fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1
  exact ⟨c.app L' ≪≫ (restrictDModules τ').mapIso e' ≪≫ d.app _ ≪≫
    (pushforwardDModule sums).mapIso ((sheafTensorTransferIso θ).symm.app _ ≪≫
      (transferPullbackCompIso θ prod.fst ≪≫ transferPullbackCongr (prod.map_fst _ _) ≪≫
        (transferPullbackCompIso prod.fst (prod.lift prod.snd prod.fst)).symm).app N₂)⟩

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {c : k} (hc : c ≠ 0)
  [SmoothOfRelativeDimension 1 (toSchemeHom (prodVarietyFst
    (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)) (parameterVariety k R')))]
  {N₁ : SheafOfModules.{u} (differentialOperatorSheaf
    (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k))} (hN₁ : IsHolonomicDModule N₁)
  (hN₂ : IsHolonomicDModule N₂)
  {L : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k ⨯ baseOver k k[X]))}
  (hL : IsHolonomicDModule L) (hL' : IsHolonomicDModule L')
  (hLe : ∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf _)) (p : L ⟶ Q), Epi p →
    isQuasicoherentDModule _ Q →
      IsZero (Q.over (puncture (ambientVariety ρ b) (X : k[X]))) → IsZero Q)
  (hL'i : ∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf _)) (f : Q ⟶ L'), Mono f →
    isQuasicoherentDModule _ Q →
      IsZero (Q.over (puncture (ambientVariety ρ b) (X : k[X]))) → IsZero Q)
  (e : (restrictDModules (parameterChange (IsScalarTower.toAlgHom k k[X] R')
      (ρ.latticeAmbient b k))).obj L ≅
    (pushforwardDModule (familySumAmbient ρ
        (slotRootSplit ρ N a b (IsScalarTower.toAlgHom k k[X] R' X) r q)
        fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1)).obj
      ((modulePullback (prod.fst : (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⨯
        baseOver k R' ⟶ _)).obj N₁))

include I hc hN₁ hN₂ hL hL' hLe hL'i e e' in
/-- **Every map between the cuts of `L` and of the translate of `L'` at a non-zero point is that of
a map of the families.** -/
theorem exists_map_cutTarget_eq_translation :
    Function.Surjective
      ((cutTarget (parameterFunction (ρ.latticeAmbient b k) (X - C c : k[X]))).map :
        (L ⟶ (modulePullback (lineProductTranslation ρ b)).obj L') → _) := by
  let τ := lineProductTranslation ρ b
  let j := parameterChange (IsScalarTower.toAlgHom k k[X] R') (ρ.latticeAmbient b k)
  let σ : prodVariety (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))
      (parameterVariety k R') ⟶ prodVariety (ambientVariety ρ b) (parameterVariety k R') :=
    ObjectProperty.homMk (familySumAmbient ρ
      (slotRootSplit ρ N a b (IsScalarTower.toAlgHom k k[X] R' X) r q)
      fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1)
  have : IsClosedImmersion (toSchemeHom σ) := isClosedImmersion_familySumAmbient ρ
    (slotRootSplit ρ N a b (IsScalarTower.toAlgHom k k[X] R' X) r q)
    fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1
  have : IsIso τ.left :=
    inferInstanceAs (IsIso ((Over.forget _).map
      (productTranslation ρ b lineInvolution_comp_self lineInvolution_X).hom))
  have : IsIso (prod.lift prod.snd prod.fst : ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k ⟶
      ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k).left :=
    inferInstanceAs (IsIso ((Over.forget _).map
      (prod.braiding (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).hom))
  have hW : j.left.opensRange = puncture (ambientVariety ρ b) (X : k[X]) :=
    opensRange_parameterChange_away (R' := R') (X : k[X]) _
  have hWτ : τ.left ⁻¹ᵁ puncture (ambientVariety ρ b) (X : k[X]) =
      puncture (ambientVariety ρ b) (X : k[X]) :=
    preimage_productTranslation ρ b lineInvolution_comp_self (X : k[X]) lineInvolution_X
  have hcpt : ∀ O : (ρ.latticeAmbient b k ⨯ baseOver k k[X]).left.Opens, IsAffineOpen O →
      IsCompact ((O ⊓ puncture (ambientVariety ρ b) (X : k[X]) :
        (ρ.latticeAmbient b k ⨯ baseOver k k[X]).left.Opens) :
          Set (ρ.latticeAmbient b k ⨯ baseOver k k[X]).left) := by
    rw [← hW]
    exact isCompact_inf_opensRange_away _
  have hMi := injective_res_restrictDModules τ
    (injective_res_of_forall_mono hcpt hL'.isQuasicoherent hL'i)
  let ε := (sheafTensorTransferIso τ).app L'
  have hM : IsHolonomicDModule ((restrictDModules τ).obj L') :=
    IsHolonomicDModule.prop_of_iso ε (isHolonomicDModule_transferPullback τ hL')
  obtain ⟨e''⟩ := nonempty_restrictDModules_translation_iso ρ hb hs hq hq' e'
  let V := prodVariety (ambientVariety ρ N) (ambientVariety ρ a)
  let W := ambientVariety ρ b
  obtain ⟨e₁⟩ := nonempty_restrict_iso_of_heq (S' := W.obj ⨯ baseOver k R')
    (T' := (prodVariety V (parameterVariety k R')).obj) (A' := V.obj)
    (B' := W.obj ⨯ baseOver k k[X]) rfl rfl rfl rfl
    (j' := parameterChange (IsScalarTower.toAlgHom k k[X] R') W.obj) HEq.rfl
    (f' := σ.hom) HEq.rfl (p' := (prodVarietyFst V (parameterVariety k R')).hom) HEq.rfl
    (L' := L) HEq.rfl (N' := N₁) HEq.rfl e
  obtain ⟨e₂⟩ := nonempty_restrict_iso_of_heq (S' := W.obj ⨯ baseOver k R')
    (T' := (prodVariety V (parameterVariety k R')).obj) (A' := V.obj)
    (B' := W.obj ⨯ baseOver k k[X]) rfl rfl rfl rfl
    (j' := parameterChange (IsScalarTower.toAlgHom k k[X] R') W.obj) HEq.rfl
    (f' := σ.hom) HEq.rfl (p' := (prodVarietyFst V (parameterVariety k R')).hom) HEq.rfl
    (L' := (restrictDModules τ).obj L') HEq.rfl
    (N' := (modulePullback (prod.lift prod.snd prod.fst : ρ.latticeAmbient N k ⨯
            ρ.latticeAmbient a k ⟶ ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k)).obj N₂) HEq.rfl e''
  exact surjective_map_of_targetIso _ ε (surjective_cutTarget_map_of_eq (Y := W.obj)
    (Y' := ρ.latticeAmbient b k) rfl (L := L) (M := (restrictDModules τ).obj L')
    HEq.rfl HEq.rfl
    (exists_map_cutTarget_eq_of_puncture I hc V W σ
    (familySumAmbient_snd ρ (slotRootSplit ρ N a b (IsScalarTower.toAlgHom k k[X] R' X) r q)
      fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1) hN₁
    (isHolonomicDModule_transferPullback
      (prod.lift prod.snd prod.fst : ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k ⟶ _) hN₂)
    hL hM hLe (injective_res_of_heq hMi (X' := W.obj ⨯ baseOver k k[X]) rfl HEq.rfl
      (W' := puncture W (X : k[X])) (heq_of_eq hWτ)) e₁ e₂))

end SatakePackage.LanglandsSatake

end
