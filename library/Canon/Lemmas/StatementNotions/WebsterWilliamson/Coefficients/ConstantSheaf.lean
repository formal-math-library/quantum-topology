import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.AdicQuotients
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.ScalarExtension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TwistMaps

/-!
# Constant sheaves after an extension of scalars

The twisted extension of scalars takes the constant sheaves on closed substacks to constant sheaves
with extended coefficients.

## Main results

* `WebsterWilliamson.nonempty_twistedExtension_constantSheaf_iso`
-/

open CategoryTheory ModuleCat StatementNotions.WebsterWilliamson

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable {A O : Type} [CommRing A] [CommRing O] [Algebra A O] [Module.Finite A O]

/-- A linear map to locally constant functions is a locally constant function with values in linear
maps. -/
def coextendLocallyConstant (X : Type) [TopologicalSpace X] (N : ModuleCat.{0} A) :
    (coextendScalars.{0, 0, 0} (algebraMap A O)).obj (.of A (LocallyConstant X N)) ≃ₗ[O]
      LocallyConstant X ((coextendScalars.{0, 0, 0} (algebraMap A O)).obj N) where
  toFun g := ⟨fun x ↦ (CoextendScalars.equiv _ N).symm
      (LocallyConstant.evalₗ A x ∘ₗ CoextendScalars.equiv _ _ g), by
    have : Module.Finite A (scalarModule A O) := .equiv (scalarModuleEquiv A O).symm
    obtain ⟨s, hs⟩ := this.fg_top
    exact (IsLocallyConstant.iff_exists_open _).2 fun x ↦ ⟨_,
      isOpen_biInter_finset fun o (_ : o ∈ s) ↦
        (CoextendScalars.equiv _ _ g o).isLocallyConstant.isOpen_fiber _,
      Set.mem_iInter₂.2 fun _ _ ↦ rfl,
      fun y hy ↦ LinearMap.ext_on hs fun o ho ↦ Set.mem_iInter₂.1 hy o ho⟩⟩
  invFun h := (CoextendScalars.equiv _ _).symm
    { toFun o := h.map fun g ↦ CoextendScalars.equiv _ _ g o
      map_add' _ _ := LocallyConstant.ext fun x ↦ map_add (CoextendScalars.equiv _ _ (h x)) _ _
      map_smul' _ _ := LocallyConstant.ext fun x ↦ map_smul (CoextendScalars.equiv _ _ (h x)) _ _ }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

section

variable {A O : Type} [CommRing A] [CommRing O] [Algebra A O] [Module.Finite A O]
  {M : ℕᵒᵖ ⥤ ModuleCat.{0} A} {M' : ℕᵒᵖ ⥤ ModuleCat.{0} O}
  (β : M ⋙ coextendScalars.{0, 0, 0} (algebraMap A O) ≅ M') (Z : Set (SemiInvariant S)) (u : Oˣ)
  (v : Aˣ)

/-- The twisted extension of scalars of a sheaf of locally constant functions. -/
def twistedExtensionLocallyConstantIso :
    (twistedExtension S F A u).obj (locallyConstantSheaf F M (scalarAut M v) Z) ≅
      locallyConstantSheaf F M' (scalarAut M' (u * Units.map (algebraMap A O).toMonoidHom v)) Z :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (NatIso.ofComponents
    (fun p ↦ ((coextendLocallyConstant (p.unop.locus Z) (M.obj (.op p.unop.level))).trans
      (LocallyConstant.congrRightₗ O (β.app (.op p.unop.level)).toLinearEquiv)).toModuleIso)
    fun {p q} f ↦ by
      refine ModuleCat.hom_ext (LinearMap.ext fun g ↦ LocallyConstant.ext fun P ↦ ?_)
      let E := coextendScalars.{0, 0, 0} (algebraMap A O)
      let g' : E.obj (.of A (LocallyConstant (p.unop.locus Z) (M.obj (.op p.unop.level)))) := g
      let h : E.obj (M.obj (.op p.unop.level)) := (CoextendScalars.equiv _ _).symm
        (LocallyConstant.evalₗ A (Chart.locusMap Z f.unop P) ∘ₗ CoextendScalars.equiv _ _ g')
      let m := M.map (homOfLE f.unop.level_le).op
      let n := f.unop.power
      have h₁ : E.map (valueMap M (scalarAut M v) f.unop) h =
          algebraMap A O (v ^ n : Aˣ).1 • E.map m h :=
        CoextendScalars.ext <| LinearMap.ext fun (o : O) ↦ (valueMap_scalarAut v f.unop _).trans <|
          ((CoextendScalars.equiv _ _ (E.map m h)).map_smul (v ^ n : Aˣ).1 o).symm.trans
            (congrArg (CoextendScalars.equiv _ _ (E.map m h)) (mul_comm (G := O) _ o))
      have h₂ : β.hom.app (.op q.unop.level) (E.map m h) =
          M'.map (homOfLE f.unop.level_le).op (β.hom.app (.op p.unop.level) h) :=
        ConcreteCategory.congr_hom (β.hom.naturality (homOfLE f.unop.level_le).op) h
      change β.hom.app (.op q.unop.level)
          ((u ^ n : Oˣ).1 • E.map (valueMap M (scalarAut M v) f.unop) h) =
        valueMap M' (scalarAut M' (u * Units.map (algebraMap A O).toMonoidHom v)) f.unop
          (β.hom.app (.op p.unop.level) h)
      rw [valueMap_scalarAut, ← h₂, h₁, smul_smul]
      refine (map_smul (β.hom.app (.op q.unop.level)).hom _ _).trans (congrArg (· • _) ?_)
      rw [mul_zpow, ← map_zpow]
      rfl)

end

variable (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O]
  [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O]

section

variable (u : Oˣ) (Z : Set (SemiInvariant S)) (b : ℤ)

/-- The twisted extension of scalars of a constant sheaf on a closed substack. -/
theorem nonempty_twistedExtension_constantSheaf_iso :
    Nonempty ((twistedExtension S F ℤ_[ℓ] u).obj (constantSheaf F ℓ Z b) ≅
      locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ (u * Units.map
        (algebraMap ℤ_[ℓ] O).toMonoidHom ((isUnit_natCard k ℓ).unit ^ (-b)))) Z) := by
  obtain ⟨β⟩ := nonempty_adicQuotients_iso ℓ ℤ_[ℓ] O
  exact ⟨twistedExtensionLocallyConstantIso F β Z u _⟩

/-- The same for the complexes in degree zero. -/
theorem nonempty_mapDerivedPlus_constantSheaf_iso {v : Oˣ} (h : u * Units.map
    (algebraMap ℤ_[ℓ] O).toMonoidHom ((isUnit_natCard k ℓ).unit ^ (-b)) = v) :
    Nonempty ((twistedExtension S F ℤ_[ℓ] u).mapDerivedPlus.obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (constantSheaf F ℓ Z b)) ≅
        (DerivedCategory.Plus.singleFunctor _ 0).obj
          (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ v) Z)) := by
  obtain ⟨e⟩ := nonempty_twistedExtension_constantSheaf_iso F ℓ u Z b
  rw [h] at e
  exact ⟨(singlePlusIso _).app _ ≪≫ (DerivedCategory.Plus.singleFunctor _ 0).mapIso e⟩

end

end WebsterWilliamson
