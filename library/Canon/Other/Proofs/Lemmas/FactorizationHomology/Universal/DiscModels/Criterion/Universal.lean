import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.ContinuousFunctors
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Bridges
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Criterion.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Lifting.Left

/-!
# A criterion for universality

A cocone in a presentable linear category is universal when the cocones of maps out of its values
are an equivalence and the right adjoint of its value at one disc is monadic: the adjoint lifting
theorem then gives the functor which a second cocone needs.

## Main results

* `Canon.DiscCocone.isUniversal_of_homModel`
-/

open CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace Canon

universe w v u uD uM uE

attribute [local instance] ModuleActions.linearOpposite

namespace DiscCocone

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A] {M : Type uM}
  [TopologicalSpace M] {o : SurfaceOrientation M}

/-- The value at one disc, as a functor of the object in it. -/
def oneDisc {E : Type uE} [Category.{v} E] [Preadditive E] [Linear k E] (σ : DiscCocone k A E o)
    (e₁ : DiscEmbeddings o 1) : A ⥤ E :=
  DiscTuple.update (fun _ => 𝟙_ A) 0 ⋙ (σ.value 1).obj ⟨e₁⟩

section

variable {D : Type uD} [Category.{v} D] [Preadditive D] [Linear k D] {σ : DiscCocone k A D o}
  {E : Type uE} [Category.{v} E] [Preadditive E] [Linear k E] {τ : DiscCocone k A E o}
  {R : E ⥤ D} (ε : R ⋙ homModel k σ ≅ homModel k τ)

/-- Maps into the representing object are maps out of the other cocone. -/
def valueEquiv (y : E) {r : ℕ} (e : DiscEmbeddings o r) (X : Fin r → A) :
    (σ.value.obj e X ⟶ R.obj y) ≃ₗ[k] (τ.value.obj e X ⟶ y) :=
  LinearEquiv.ofLinearMap (modelApp (ε.hom.app y) e X) (modelApp (ε.inv.app y) e X)
    (LinearMap.ext fun q => congrArg (fun t => modelApp t e X q) (ε.inv_hom_id_app y))
    (LinearMap.ext fun q => congrArg (fun t => modelApp t e X q) (ε.hom_inv_id_app y))

theorem valueEquiv_comp {y y' : E} (g : y ⟶ y') {r : ℕ} (e : DiscEmbeddings o r) (X : Fin r → A)
    (q : σ.value.obj e X ⟶ R.obj y) :
    valueEquiv ε y' e X (q ≫ R.map g) = valueEquiv ε y e X q ≫ g :=
  congrArg (fun t => modelApp t e X q) (ε.hom.naturality g)

theorem valueEquiv_symm_comp {y y' : E} (g : y ⟶ y') {r : ℕ} (e : DiscEmbeddings o r)
    (X : Fin r → A) (q : τ.value.obj e X ⟶ y) :
    (valueEquiv ε y' e X).symm (q ≫ g) = (valueEquiv ε y e X).symm q ≫ R.map g :=
  (valueEquiv ε y' e X).injective
    (by rw [LinearEquiv.apply_symm_apply, valueEquiv_comp, LinearEquiv.apply_symm_apply])

theorem valueEquiv_transport (y : E) {r : ℕ} {e e' : FundamentalGroupoid (DiscEmbeddings o r)}
    (p : e ⟶ e') (X : Fin r → A) (q : ((σ.value r).obj e').obj X ⟶ R.obj y) :
    valueEquiv ε y e.as X (((σ.value r).map p).app X ≫ q) =
      ((τ.value r).map p).app X ≫ valueEquiv ε y e'.as X q := by
  have h := NatTrans.congr_app (((ε.hom.app y).unop.app r).naturality p) X
  exact (congrArg (fun s : (_ : (ModuleCat.{v} k)ᵒᵖ) ⟶ _ => s.unop.hom q) h).symm

theorem valueEquiv_mapObj (y : E) {r : ℕ} (e : FundamentalGroupoid (DiscEmbeddings o r))
    {X X' : Fin r → A} (f : X ⟶ X') (q : ((σ.value r).obj e).obj X' ⟶ R.obj y) :
    valueEquiv ε y e.as X (((σ.value r).obj e).map f ≫ q) =
      ((τ.value r).obj e).map f ≫ valueEquiv ε y e.as X' q := by
  have h := (((ε.hom.app y).unop.app r).app e).naturality f
  exact (congrArg (fun s : (_ : (ModuleCat.{v} k)ᵒᵖ) ⟶ _ => s.unop.hom q) h).symm

variable {L : D ⥤ E} (adjL : L ⊣ R)

/-- The comparison of the second cocone with the composite of the first. -/
def comparisonApp {r : ℕ} (e : DiscEmbeddings o r) (X : Fin r → A) :
    τ.value.obj e X ≅ L.obj (σ.value.obj e X) where
  hom := valueEquiv ε _ e X (adjL.unit.app _)
  inv := (adjL.homEquiv _ _).symm ((valueEquiv ε _ e X).symm (𝟙 _))
  hom_inv_id := by
    rw [← valueEquiv_comp, ← adjL.homEquiv_unit, Equiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  inv_hom_id := by
    refine (adjL.homEquiv _ _).injective ?_
    rw [adjL.homEquiv_naturality_right, Equiv.apply_symm_apply]
    refine (valueEquiv ε _ e X).injective ?_
    rw [valueEquiv_comp, LinearEquiv.apply_symm_apply, Category.id_comp]
    exact congrArg _ (adjL.homEquiv_id _).symm

theorem comparisonApp_square {r r' : ℕ} {e : DiscEmbeddings o r} {X : Fin r → A}
    {e' : DiscEmbeddings o r'} {X' : Fin r' → A} {q : σ.value.obj e X ⟶ σ.value.obj e' X'}
    {qτ : τ.value.obj e X ⟶ τ.value.obj e' X'}
    (h : valueEquiv ε _ e X (q ≫ adjL.unit.app _) =
      qτ ≫ valueEquiv ε _ e' X' (adjL.unit.app _)) :
    qτ ≫ (comparisonApp ε adjL e' X').hom = (comparisonApp ε adjL e X).hom ≫ L.map q := by
  change qτ ≫ valueEquiv ε _ e' X' (adjL.unit.app _) = valueEquiv ε _ e X (adjL.unit.app _) ≫ _
  rw [← h, ← valueEquiv_comp, adjL.unit_naturality]

variable [L.Additive] [L.Linear k] [PreservesColimitsOfSize.{v, v} L]

/-- The second cocone is the composite of the first with the left adjoint. -/
def comparisonHom : τ.Hom (σ.postcomp L) where
  iso r := NatIso.ofComponents
    (fun e => NatIso.ofComponents (fun X => comparisonApp ε adjL e.as X)
      fun f => comparisonApp_square ε adjL (valueEquiv_mapObj ε _ e f _))
    fun p => by
      ext X
      exact comparisonApp_square ε adjL (valueEquiv_transport ε _ p X _)
  relabel_comm τ' := by
    ext e X
    exact comparisonApp_square ε adjL (congrArg
      (fun s => ((NatTrans.app s e).app X).unop.hom (adjL.unit.app _))
      ((ε.hom.app (L.obj (((σ.value _).obj e).obj X))).unop.relabel_comm τ')).symm
  fuse_comm r := by
    ext e X
    exact comparisonApp_square ε adjL (congrArg
      (fun s => ((NatTrans.app s e).app X).unop.hom (adjL.unit.app _))
      ((ε.hom.app
        (L.obj (((σ.value (r + 1)).obj e).obj ((DiscTuple.merge A r).obj X)))).unop.fuse_comm
          r)).symm
  unit_comm r := by
    ext e X
    exact comparisonApp_square ε adjL (congrArg
      (fun s => ((NatTrans.app s e).app X).unop.hom (adjL.unit.app _))
      ((ε.hom.app
        (L.obj (((σ.value (r + 1)).obj e).obj ((DiscTuple.addUnit A r).obj X)))).unop.unit_comm
          r)).symm

include ε in
theorem additive_of_homModel [(homModel k σ).Faithful] : R.Additive where
  map_add {y y' f g} := hom_ext_values (σ := σ) fun e X q => (valueEquiv ε y' e X).injective (by
    rw [Preadditive.comp_add, map_add, valueEquiv_comp, valueEquiv_comp, valueEquiv_comp,
      Preadditive.comp_add])

include ε in
theorem linear_of_homModel [(homModel k σ).Faithful] [R.Additive] : R.Linear k where
  map_smul {y y'} f c := hom_ext_values (σ := σ) fun e X q => (valueEquiv ε y' e X).injective (by
    rw [Linear.comp_smul, map_smul, valueEquiv_comp, valueEquiv_comp, Linear.comp_smul])

/-- The right adjoint of the second value at one disc. -/
def oneDiscAdjunction {G : D ⥤ A} (e₁ : DiscEmbeddings o 1) (adj : σ.oneDisc e₁ ⊣ G) :
    τ.oneDisc e₁ ⊣ R ⋙ G :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun a y =>
        (valueEquiv ε y e₁ _).toEquiv.symm.trans (adj.homEquiv a (R.obj y))
      homEquiv_naturality_left_symm := fun {a a' y} f g => by
        change valueEquiv ε y e₁ _ ((adj.homEquiv a _).symm (f ≫ g)) =
          _ ≫ valueEquiv ε y e₁ _ ((adj.homEquiv a' _).symm g)
        rw [adj.homEquiv_naturality_left_symm]
        exact valueEquiv_mapObj ε y ⟨e₁⟩ _ _
      homEquiv_naturality_right := fun {a _ y'} f g =>
        (congrArg (adj.homEquiv a (R.obj y')) (valueEquiv_symm_comp ε g e₁ _ f)).trans
          (adj.homEquiv_naturality_right _ _) }

end

section

variable [IsLocallyPresentable.{v} A] {D : PresentableLinearCategory.{w, v, uD} k}
  {σ : DiscCocone k A D o}

/-- A cocone is universal when the cocones of maps out of its values are an equivalence and the
right adjoint of its value at one disc is monadic. -/
theorem isUniversal_of_homModel [(homModel k σ).IsEquivalence] {G : D.carrier ⥤ A}
    [MonadicRightAdjoint G] (e₁ : DiscEmbeddings o 1) (adj : σ.oneDisc e₁ ⊣ G) :
    σ.IsUniversal := by
  intro E
  have := D.isLocallyPresentable
  have := E.isLocallyPresentable
  have := hasColimitsOfSize_of_isLocallyPresentable A
  have := hasColimitsOfSize_of_isLocallyPresentable E.carrier
  obtain ⟨κ, _, _, ℬ, _, j, _, _, _, -⟩ := exists_dense_generator D.carrier
  obtain ⟨κ', _, _, ℬ', _, j', _, _, _, -⟩ := exists_dense_generator A
  have hleft {X} (hX : ∃ _ : Functor.Additive (X : D.carrier ⥤ E.carrier), X.Linear k ∧
      PreservesColimitsOfSize.{v, v} X) : X.IsLeftAdjoint :=
    have := hX.2.2
    isLeftAdjoint_of_isDense j X
  have hfaithful : (σ.postcompTransformations E).Faithful := ⟨fun {Φ Ψ η η'} h => by
    have := Φ.2.1; have := Φ.2.2.1; have := Φ.2.2.2
    have := Ψ.2.1; have := Ψ.2.2.1; have := Ψ.2.2.2
    have := hleft Φ.2
    exact InducedCategory.hom_ext
      (postcompNatTrans_injective (Adjunction.ofIsLeftAdjoint Φ.1) (σ := σ) h)⟩
  have hfull : (σ.postcompTransformations E).Full := ⟨fun {Φ Ψ} t => by
    have := Φ.2.1; have := Φ.2.2.1; have := Φ.2.2.2
    have := Ψ.2.1; have := Ψ.2.2.1; have := Ψ.2.2.2
    have := hleft Φ.2
    obtain ⟨η, hη⟩ := exists_postcompNatTrans (Adjunction.ofIsLeftAdjoint Φ.1) (σ := σ) t
    exact ⟨ObjectProperty.homMk η, hη⟩⟩
  have hsurj : (σ.postcompTransformations E).EssSurj := ⟨fun ⟨τ⟩ => by
    let R : E.carrier ⥤ D.carrier := homModel k τ ⋙ (homModel k σ).inv
    let ε : R ⋙ homModel k σ ≅ homModel k τ := Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (homModel k σ).asEquivalence.counitIso ≪≫ Functor.rightUnitor _
    have : PreservesColimitsOfSize.{v, v} (τ.oneDisc e₁) := τ.preservesColimits e₁ _ 0
    have := isLeftAdjoint_of_isDense j' (τ.oneDisc e₁)
    have : (R ⋙ G).IsRightAdjoint := (oneDiscAdjunction ε e₁ adj).isRightAdjoint
    have := isRightAdjoint_triangle_lift_monadic G (R := R)
    let adjL := Adjunction.ofIsRightAdjoint R
    have : PreservesColimitsOfSize.{v, v} R.leftAdjoint := adjL.leftAdjoint_preservesColimits
    have := additive_of_homModel ε
    have := linear_of_homModel ε
    have := adjL.left_adjoint_additive
    have := linear_leftAdjoint (k := k) adjL
    exact ⟨⟨R.leftAdjoint, ‹_›, ‹_›, ‹_›⟩, ⟨(comparisonHom ε adjL).toIso.symm⟩⟩⟩
  exact {}

end

end DiscCocone

end Canon

end
