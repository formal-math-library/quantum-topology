import Canon.Lemmas.LanglandsSatake.Semisimple.FiniteLength
import Canon.Lemmas.LanglandsSatake.Semisimple.Transfer
import Canon.Lemmas.SatakeTheory.TrivialGroupSatake.VectorSpaces
import Canon.Lemmas.SatakeCategory.UnitExtension
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# A monoidal structure on the Satake category of the trivial group

For the trivial group every dominant weight is zero, so every simple object of the Satake category
is the intersection cohomology of weight zero and self-extensions of it split. Hence every object
is a sum of copies of one whose cohomology is a line, cohomology is fully faithful with the
finite-dimensional spaces as its values, and the tensor product pulls back along it.

## Main results

* `SatakeTheory.exists_monoidal_of_fullyFaithful`: tensor products pull back along a fully faithful
  functor whose values contain the unit and are closed under tensor products.
* `SatakeTheory.isSemisimpleCategory_of_simple_extensions_split`: a criterion of semisimplicity.
* `SatakeTheory.TrivialGroupSatake.full_cohomology`: cohomology is full.
* `SatakeTheory.TrivialGroupSatake.exists_monoidal_cohomology`: a monoidal structure for which
  cohomology is monoidal.
-/

noncomputable section

universe u v v' w w'

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement

namespace SatakeTheory

section Pullback

variable {C : Type w} [Category.{v} C] {D : Type w'} [Category.{v'} D] [MonoidalCategory D]

/-- Along a fully faithful functor whose essential image has the unit and is closed under tensor
products the source becomes monoidal, and the functor monoidal. -/
theorem exists_monoidal_of_fullyFaithful (ω : C ⥤ D) [ω.Full] [ω.Faithful]
    (hunit : ω.essImage (𝟙_ D)) (htensor : ∀ X Y, ω.essImage (ω.obj X ⊗ ω.obj Y)) :
    ∃ _ : MonoidalCategory C, Nonempty ω.Monoidal := by
  obtain ⟨U, ⟨η⟩⟩ := hunit
  choose T hT using htensor
  have e : ∀ X Y, ω.obj X ⊗ ω.obj Y ≅ ω.obj (T X Y) := fun X Y => (hT X Y).some.symm
  let : MonoidalCategoryStruct C :=
    { tensorObj := T
      whiskerLeft X _ _ f := ω.preimage ((e _ _).inv ≫ (ω.obj X ◁ ω.map f) ≫ (e _ _).hom)
      whiskerRight f Y := ω.preimage ((e _ _).inv ≫ (ω.map f ▷ ω.obj Y) ≫ (e _ _).hom)
      tensorHom f g := ω.preimage ((e _ _).inv ≫ (ω.map f ⊗ₘ ω.map g) ≫ (e _ _).hom)
      tensorUnit := U
      associator X Y Z := ω.preimageIso
        (((e _ _).symm ≪≫ ((e _ _).symm ⊗ᵢ .refl _)) ≪≫ α_ (ω.obj X) (ω.obj Y) (ω.obj Z) ≪≫
          ((.refl _ ⊗ᵢ e _ _) ≪≫ e _ _))
      leftUnitor X := ω.preimageIso
        (((e _ _).symm ≪≫ (η ⊗ᵢ .refl _)) ≪≫ λ_ (ω.obj X))
      rightUnitor X := ω.preimageIso
        (((e _ _).symm ≪≫ (.refl _ ⊗ᵢ η)) ≪≫ ρ_ (ω.obj X)) }
  let d : Monoidal.InducingFunctorData ω :=
    { μIso := e
      εIso := η.symm
      whiskerLeft_eq := fun _ {_ _} _ => ω.map_preimage _
      whiskerRight_eq := fun _ _ => ω.map_preimage _
      tensorHom_eq := fun _ _ => ω.map_preimage _
      associator_eq := fun _ _ _ => ω.map_preimage _
      leftUnitor_eq := fun _ => ω.map_preimage _
      rightUnitor_eq := fun _ => ω.map_preimage _ }
  exact ⟨Monoidal.induced ω d, ⟨Monoidal.fromInducedMonoidal ω d⟩⟩

end Pullback

section Semisimple

variable {C : Type w} [Category.{v} C] [Abelian C]

/-- An abelian category of objects of finite length is semisimple when the extensions between its
simple objects split. -/
theorem isSemisimpleCategory_of_simple_extensions_split
    (hfl : ∀ X : C, TensorCat.HasFiniteLength X)
    (h : ∀ (S Q E : C), Simple S → Simple Q → ∀ (f : S ⟶ E) (g : E ⟶ Q) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact → ∃ r : E ⟶ S, f ≫ r = 𝟙 S) :
    IsSemisimpleCategory C := by
  refine SatakeCategory.isSemisimpleCategory_of_projective hfl fun A => ?_
  induction hfl A with
  | zero A hA => exact hA.projective
  | @step X Y Q i p w hi hp _ hQ ih =>
    have hsimple : Projective Q := by
      refine SatakeCategory.projective_of_simple_extensions_split hfl fun S E f g w hS hfg => ?_
      obtain ⟨r, hr⟩ := h S Q E hS hQ f g w hfg
      let σ := ShortComplex.Splitting.ofExactOfRetraction _ hfg.exact r hr hfg.epi_g
      exact ⟨σ.s, σ.s_g⟩
    obtain ⟨hp⟩ := hp
    have : Epi p := epi_of_isColimit_cofork hp
    have hex : (ShortComplex.mk i p w).ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ hp
        mono_f := hi
        epi_g := inferInstanceAs (Epi p) }
    have : Projective (ShortComplex.mk i p w).X₃ := hsimple
    have : Projective (ShortComplex.mk i p w).X₁ := ih
    have : Projective ((ShortComplex.mk i p w).X₁ ⊞ (ShortComplex.mk i p w).X₃) := inferInstance
    exact Projective.of_iso hex.splittingOfProjective.isoBinaryBiproduct.symm this

end Semisimple

section Line

variable {k : Type u} [Field k] {C : Type w} [Category.{v} C] [Preadditive C] [Linear k C]
  (ω : C ⥤ ModuleCat.{u} k) [ω.Additive] [ω.Linear k]

/-- A functor with a line is full when the identity of every object factors through sums of
copies of that line's object. -/
theorem full_of_line {A : C} (φ : ω.obj A ≅ ModuleCat.of k k)
    (hA : ∀ X : C, ∃ (n : ℕ) (p : Fin n → (X ⟶ A)) (i : Fin n → (A ⟶ X)),
      ∑ j, p j ≫ i j = 𝟙 X) : ω.Full where
  map_surjective {X Y} g := by
    obtain ⟨n, p, i, hX⟩ := hA X
    obtain ⟨m, q, l, hY⟩ := hA Y
    have hs : ∀ f : ω.obj A ⟶ ω.obj A, ∃ c : k, ω.map (c • 𝟙 A) = f := fun f => by
      refine ⟨φ.hom.hom (f.hom (φ.inv.hom (1 : k))), ModuleCat.hom_ext (LinearMap.ext fun z => ?_)⟩
      have hz : ∀ x : ω.obj A, (φ.hom.hom x : k) • φ.inv.hom (1 : k) = x := fun x => by
        rw [← map_smul, smul_eq_mul, mul_one]
        exact φ.hom_inv_id_apply x
      rw [ω.map_smul, ω.map_id, ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply,
        LinearMap.id_apply]
      conv_rhs => rw [← hz z, map_smul, ← hz (f.hom _)]
      conv_lhs => rw [← hz z]
      exact smul_comm _ _ _
    choose c hc using fun a b => hs (ω.map (i a) ≫ g ≫ ω.map (q b))
    refine ⟨∑ a, ∑ b, p a ≫ (c a b • 𝟙 A) ≫ l b, ?_⟩
    calc ω.map (∑ a, ∑ b, p a ≫ (c a b • 𝟙 A) ≫ l b)
        = ω.map (∑ a, p a ≫ i a) ≫ g ≫ ω.map (∑ b, q b ≫ l b) := by
          simp only [Functor.map_sum, ω.map_comp, hc, Preadditive.sum_comp, Preadditive.comp_sum,
            Category.assoc]
          exact Finset.sum_comm
      _ = g := by rw [hX, hY, ω.map_id, ω.map_id, Category.id_comp, Category.comp_id]

end Line

namespace TrivialGroupSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

open LanglandsStatement.TrivialGroup

attribute [local instance] isIso_pointAmbient_hom preservesFiniteLimits_pointPushforward
  preservesFiniteColimits_pointPushforward zariskiTopologyPoints

variable (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]

/-- **Cohomology of the trivial group is full.** -/
theorem full_cohomology :
    ((pointRealisation k).cohomology (borelTorus k) (levelClass k)).Full := by
  have hG := LanglandsSatake.isReductive_field k
  have hγ := isFundamentalClass_levelClass k
  obtain ⟨hnm, hne, hfp, _, _⟩ :=
    LanglandsSatake.abelian_axioms_satakeCategory (pointRealisation k) (borelTorus k)
  let _ : Abelian ((pointRealisation k).SatakeCategory (borelTorus k)) :=
    { toIsNormalMonoCategory := hnm
      toIsNormalEpiCategory := hne
      has_finite_products := hfp }
  have := LanglandsSatake.additive_cohomology (pointRealisation k) (borelTorus k) (levelClass k)
  have := LanglandsSatake.linear_cohomology (pointRealisation k) (borelTorus k) (levelClass k)
  have := LanglandsSatake.faithful_cohomology hG (borelTorus k) (pointRealisation k) (levelClass k)
    hγ
  have := LanglandsSatake.finite_cohomology hG (borelTorus k) (pointRealisation k) (levelClass k) hγ
  obtain ⟨_, _⟩ :=
    LanglandsSatake.exact_cohomology hG (borelTorus k) (pointRealisation k) (levelClass k) hγ
  have hzero : ∀ l m : _ →+ ℤ, (borelTorus k).IsDominant l → (borelTorus k).IsDominant m →
      l = m := fun l m _ _ => AddMonoidHom.ext fun x => by
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  have := isSemisimpleCategory_of_simple_extensions_split
    (LanglandsSatake.hasFiniteLength_of_faithful
      ((pointRealisation k).cohomology (borelTorus k) (levelClass k)))
    fun S Q E hS hQ f g w hfg => by
      have := hS
      have := hQ
      obtain ⟨l, hl, hSl⟩ := MatrixRealisation.exists_isIntersectionCohomologySystem_of_simple hG
        (borelTorus k) (pointRealisation k) S
      obtain ⟨m, hm, hQm⟩ := MatrixRealisation.exists_isIntersectionCohomologySystem_of_simple hG
        (borelTorus k) (pointRealisation k) Q
      obtain rfl := hzero l m hl hm
      exact LanglandsSatake.exists_retraction_systems_selfExtension hG hfg hl hSl hQm
  obtain ⟨A, ⟨φ⟩⟩ := exists_line k
  obtain ⟨T, -, hT⟩ := LanglandsSatake.exists_simpleObject hG (borelTorus k) (pointRealisation k)
  have hsimple : Simple A := LanglandsSatake.simple_of_finrank_eq_one
    ((pointRealisation k).cohomology (borelTorus k) (levelClass k))
    (φ.toLinearEquiv.finrank_eq.trans (Module.finrank_self k))
  refine full_of_line _ φ fun X => ?_
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
  have hiso : ∀ j, Nonempty (S j ≅ A) := fun j => by
    obtain ⟨l, hld, ⟨hl⟩⟩ := hT (S j) (hS j)
    obtain ⟨m, hmd, ⟨hm⟩⟩ := hT A hsimple
    obtain rfl := hzero l m hld hmd
    exact ⟨hl ≪≫ hm.symm⟩
  let s := fun j => (hiso j).some
  refine ⟨n, fun j => e.inv ≫ b.π j ≫ (s j).hom, fun j => (s j).inv ≫ b.ι j ≫ e.hom, ?_⟩
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Preadditive.comp_sum]
  simp only [← Category.assoc (b.π _), ← Preadditive.sum_comp,
    show ∑ j, b.π j ≫ b.ι j = 𝟙 _ from CategoryTheory.Limits.IsBilimit.total hb]
  simp

/-- Every finite-dimensional space is the cohomology of some object. -/
theorem mem_essImage_cohomology (V : ModuleCat.{u} k) [Module.Finite k V] :
    ((pointRealisation k).cohomology (borelTorus k) (levelClass k)).essImage V := by
  have hG := LanglandsSatake.isReductive_field k
  have := (pointRealisation k).hasFiniteBiproducts_satakeCategory (borelTorus k)
  have := LanglandsSatake.additive_cohomology (pointRealisation k) (borelTorus k) (levelClass k)
  have := LanglandsSatake.linear_cohomology (pointRealisation k) (borelTorus k) (levelClass k)
  have := LanglandsSatake.faithful_cohomology hG (borelTorus k) (pointRealisation k) (levelClass k)
    (isFundamentalClass_levelClass k)
  obtain ⟨A, ⟨φ⟩⟩ := exists_line k
  have : ∀ W : FGModuleCat k, Module.Finite k
      ((forget₂ (FGModuleCat k) (ModuleCat k)).obj W) := fun W => W.2
  obtain ⟨S, ⟨i⟩⟩ := exists_functor_of_line _ (forget₂ (FGModuleCat k) (ModuleCat k)) φ
  exact ⟨S.obj (FGModuleCat.of k V), ⟨i.app (FGModuleCat.of k V)⟩⟩

/-- **For the trivial group the Satake category has a monoidal structure for which cohomology is
monoidal.** -/
theorem exists_monoidal_cohomology :
    ∃ _ : MonoidalCategory ((pointRealisation k).SatakeCategory (borelTorus k)),
      Nonempty ((pointRealisation k).cohomology (borelTorus k) (levelClass k)).Monoidal := by
  have hG := LanglandsSatake.isReductive_field k
  have := full_cohomology k
  have := LanglandsSatake.faithful_cohomology hG (borelTorus k) (pointRealisation k) (levelClass k)
    (isFundamentalClass_levelClass k)
  have := LanglandsSatake.finite_cohomology hG (borelTorus k) (pointRealisation k) (levelClass k)
    (isFundamentalClass_levelClass k)
  exact exists_monoidal_of_fullyFaithful _
    (@mem_essImage_cohomology k _ _ _ (𝟙_ (ModuleCat.{u} k)) (Module.Finite.self k))
    fun X Y => @mem_essImage_cohomology k _ _ _ _ (Module.Finite.tensorProduct k _ _)

end TrivialGroupSatake

end SatakeTheory

end
