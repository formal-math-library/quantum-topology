/-
Vertices and maps of induced modules.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.VertexValues
import Canon.Lemmas.StatementNotions.DerivedInduction.InducedModule

/-!
# Elements of degree zero and maps of induced modules

Let `ι : A ⟶ A'` be a map of differential graded algebras and `M` a module over `A`.  On the module
induced by `M` an element `x` of degree zero of `A` acts up to homotopy as on `M`, and maps of
modules induce maps.

## Main results

* `StatementNotions.DerivedInduction.homotopy_restrictLeft_toInduced`: the action of `x`.
* `StatementNotions.DerivedInduction.inducedAct_inducedMap`: maps of modules.
-/

open CategoryTheory MonoidalCategory StatementNotions.ChainPairing FieldTheoryResults.BlobAction
open BlobAction (restrictLeft)
open scoped MonObj

universe u

noncomputable section

namespace StatementNotions.DerivedInduction

attribute [local instance] monoidalPreadditive

variable {R : Type u} [CommRing R] {A A' : Mon (ChainComplex (ModuleCat.{u} R) ℕ)} (ι : A ⟶ A')
  {M : ChainComplex (ModuleCat.{u} R) ℕ} {act : A.X ⊗ M ⟶ M}
  (hact : μ[A.X] ▷ M ≫ act = (α_ A.X A.X M).hom ≫ A.X ◁ act ≫ act)

/-- The element `1 ⊗ m` of the induced module, multiplied by an element of degree zero. -/
theorem toInduced_restrictLeft (x : A.X.X 0) :
    toInduced ι hact ≫ restrictLeft (inducedAct ι hact) (ι.hom.f 0 x) =
      (restrictLeft (𝟙 (A.X ⊗ M)) x ≫ ι.hom ▷ M) ≫ column (inducedBar ι hact) := by
  ext n y
  have h₁ : pairing (inducedAct ι hact) (zero_add n) (ι.hom.f 0 x)
      (part (inducedBar ι hact) 0 n n ((unitFactor A'.X M).f n y)) = _ :=
    pairing_totAct _ _ (zero_add n) (zero_add n) _ _
  refine h₁.trans ?_
  rw [mul_zero, pow_zero, one_smul]
  refine congrArg (part (inducedBar ι hact) 0 n n) ?_
  refine (pairing_whiskerLeft (unitFactor A'.X M) (firstProduct μ[A'.X] M) (zero_add n) _
    y).symm.trans ?_
  rw [whiskerLeft_unitFactor_firstProduct]
  refine (pairing_tensorHom ι.hom (𝟙 M) (𝟙 (A'.X ⊗ M)) (zero_add n) x y).symm.trans ?_
  rw [Category.comp_id, tensorHom_id, ← Category.id_comp (ι.hom ▷ M), pairing_comp]
  rfl

/-- **Elements of degree zero** act on the induced module as on `M`, up to homotopy. -/
theorem homotopy_restrictLeft_toInduced (x : A.X.X 0) :
    Nonempty (Homotopy (restrictLeft act x ≫ toInduced ι hact)
      (toInduced ι hact ≫ restrictLeft (inducedAct ι hact) (ι.hom.f 0 x))) := by
  let t : M ⟶ A.X ⊗ M := restrictLeft (𝟙 _) x
  have ht : t ≫ act = restrictLeft act x := by
    ext n y
    exact (pairing_comp (𝟙 _) act (zero_add n) x y).symm.trans
      congr(pairing $(Category.id_comp act) _ x y)
  obtain ⟨H⟩ := homotopy_row (inducedBar ι hact) (t ≫ unitFactor A'.X (A.X ⊗ M))
  refine ⟨(Homotopy.equivSubZero.symm ((Homotopy.ofEq ?_).trans H)).symm⟩
  rw [toInduced_restrictLeft, ← ht]
  refine .trans ?_ ((congrArg (· ≫ column (inducedBar ι hact))
    ((congrArg (_ ≫ ·) (bar_d _ _ 0)).trans (unitFactor_barD_right rfl act t))).symm.trans
      (Category.assoc _ _ _))
  exact .trans (congrArg (_ - ·) (Category.assoc _ _ _).symm) (Preadditive.sub_comp _ _ _).symm

section Maps

variable {ι} {A₁ A₁' : Mon (ChainComplex (ModuleCat.{u} R) ℕ)} {ι₁ : A₁ ⟶ A₁'} {α : A ⟶ A₁}
  {α' : A' ⟶ A₁'} (hα : ι ≫ α' = α ≫ ι₁) {M₁ : ChainComplex (ModuleCat.{u} R) ℕ}
  {act₁ : A₁.X ⊗ M₁ ⟶ M₁} (hact₁ : μ[A₁.X] ▷ M₁ ≫ act₁ = (α_ _ _ _).hom ≫ _ ◁ act₁ ≫ act₁)
  {f : M ⟶ M₁} (hf : act ≫ f = (α.hom ⊗ₘ f) ≫ act₁)

include hα in
theorem rightMul_naturality : rightMul ι ≫ α'.hom = (α'.hom ⊗ₘ α.hom) ≫ rightMul ι₁ := by
  have h := congr(Mon.Hom.hom $hα)
  rw [Mon.comp_hom', Mon.comp_hom'] at h
  rw [rightMul, rightMul, Category.assoc, IsMonHom.mul_hom, ← id_tensorHom, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, h, Category.id_comp,
    Category.comp_id]

/-- The map of induced modules. -/
def inducedMap : inducedModule ι hact ⟶ inducedModule ι₁ hact₁ :=
  mapTot (barMap (rightMul_assoc ι) hact (IsMonHom.mul_hom α.hom) hf (rightMul_assoc ι₁) hact₁
    (rightMul_naturality hα))

/-- Maps of induced modules commute with the actions. -/
theorem inducedAct_inducedMap : inducedAct ι hact ≫ inducedMap hact hα hact₁ hf =
    (α'.hom ⊗ₘ inducedMap hact hα hact₁ hf) ≫ inducedAct ι₁ hact₁ :=
  totAct_naturality _ _ _ _ _ (barAct_barMap _ _ _ _ _ _ _ (IsMonHom.mul_hom α'.hom))

theorem toInduced_inducedMap :
    toInduced ι hact ≫ inducedMap hact hα hact₁ hf = f ≫ toInduced ι₁ hact₁ :=
  (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (column_mapTot _ _)).trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ column (inducedBar ι₁ hact₁))
      (unitFactor_tensorHom (IsMonHom.one_hom α'.hom) f)).trans (Category.assoc _ _ _)

end Maps

end StatementNotions.DerivedInduction
