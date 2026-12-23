/-
The functor from the Deligne square of a braided category to its Drinfeld centre.
-/
import Canon.Lemmas.SharedLemmas.Switch.Factorizable.CentreLimits
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.TensorCat.Dual.ProductAssociativeEquivalence
import Canon.Lemmas.TensorCat.Finite.DeligneExistence
import Canon.Lemmas.TensorCat.RigidBilinear
import Canon.Lemmas.TensorCat.Shimizu.ExactFunctor
import Canon.Lemmas.TensorCat.Shimizu.Multiplication
import Canon.Lemmas.TensorCat.Shimizu.TransparentPairing
import Canon.TensorCat.DrinfeldCenter.Rigid
import Canon.TensorCat.Factorizable

/-!
# The functor from the Deligne square of a braided category to its centre

Let `C` be a braided finite linear rigid category, `T : C × C → P` a Deligne tensor product and
`G : P ⥤ Z(C)` the functor induced by `(X, Y) ↦ (X ⊗ Y, σ)`. The lemmas are those of
`Canon.Lemmas.TensorCat.Shimizu.FactorizationExists` and
`Canon.Lemmas.TensorCat.Shimizu.FactorizationExact`, for the finite limits and colimits that the
forgetful functor of the centre creates.

* `SharedLemmas.Factorizable.exists_isFactorizationFunctor`: the functor `G` exists.
* `SharedLemmas.Factorizable.hasTrivialMugerCenter_of_full`: if `G` is full, the Müger centre is
  trivial.
* `SharedLemmas.Factorizable.exact_and_faithful`: `G` is exact and faithful.
* `SharedLemmas.Factorizable.full_of_pairs`: `G` is full if every morphism of the centre between the
  values at pairs is a sum of tensor products of morphisms of `C`.
* `SharedLemmas.Factorizable.mem_essImage_unit`, `isImageSubquotient_tensor`,
  `isImageSubquotient_rightDual`: the values are closed under the unit, tensor products and
  duals up to subquotients.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

namespace SharedLemmas.Factorizable

section Bilinear

variable {k : Type w} [Field k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- A functor into the centre is right exact linear when its composite with the forgetful
functor is. -/
theorem isRightExactLinear_of_comp_forget {D : Type max u v} [Category.{v} D] [Preadditive D]
    [Linear k D] (K : D ⥤ DrinfeldCenter C) [(K ⋙ DrinfeldCenter.forget C).Additive]
    [(K ⋙ DrinfeldCenter.forget C).Linear k]
    [PreservesFiniteColimits (K ⋙ DrinfeldCenter.forget C)] : IsRightExactLinear k K := by
  obtain ⟨⟨a, ha⟩, -, hcol⟩ := exists_abelian_and_exact_forget C
  have : HasFiniteColimits (DrinfeldCenter C) := Abelian.hasFiniteColimits
  refine ⟨⟨fun {X Y f g} => (DrinfeldCenter.forget C).map_injective ?_⟩,
    ⟨fun {X Y} f r => (DrinfeldCenter.forget C).map_injective ?_⟩, ⟨fun J _ _ => ?_⟩⟩
  · exact (K ⋙ DrinfeldCenter.forget C).map_add
  · exact (K ⋙ DrinfeldCenter.forget C).map_smul r f
  · have : ReflectsColimitsOfShape J (DrinfeldCenter.forget C) :=
      reflectsColimitsOfShape_of_reflectsIsomorphisms
    exact preservesColimitsOfShape_of_reflects_of_preserves K (DrinfeldCenter.forget C)

end Bilinear

/-- The functor of two variables `(X, Y) ↦ (X ⊗ Y, σ)` is right exact linear in each variable. -/
theorem isRightExactBilinear_factorizationBifunctor {k : Type w} [Field k] {C : Type (v + 1)}
    [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C] :
    IsRightExactBilinear k (factorizationBifunctor C) := by
  have h := isRightExactBilinear_curriedTensor_of_rigid k C ⟨inferInstance⟩
  refine ⟨fun X => ?_, fun Y => ?_⟩
  · let e : (factorizationBifunctor C).obj X ⋙ DrinfeldCenter.forget C ≅ (curriedTensor C).obj X :=
      NatIso.ofComponents (fun Y => Iso.refl _) fun f =>
        (Category.comp_id _).trans (Category.id_comp _).symm
    obtain ⟨_, _, _⟩ := (h.1 X).of_iso e.symm
    exact isRightExactLinear_of_comp_forget _
  · let e : (factorizationBifunctor C).flip.obj Y ⋙ DrinfeldCenter.forget C ≅
        (curriedTensor C).flip.obj Y :=
      NatIso.ofComponents (fun X => Iso.refl _) fun f =>
        (Category.comp_id _).trans (Category.id_comp _).symm
    obtain ⟨_, _, _⟩ := (h.2 Y).of_iso e.symm
    exact isRightExactLinear_of_comp_forget _

section Finite

variable {k : Type w} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [IsFiniteAbelian k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C]

/-- For a braided finite linear rigid category the functor `G : C ⊠ C^rev ⥤ Z(C)` exists. -/
theorem exists_isFactorizationFunctor [RigidCategory C] :
    ∃ (P : Type (v + 1)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear k P)
      (T : C ⥤ C ⥤ P) (G : P ⥤ DrinfeldCenter C), IsFactorizationFunctor k T G := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  obtain ⟨P, _, _, _, T, -, hT⟩ := IsFiniteAbelian.exists_isDeligneTensorProduct k C C
  obtain ⟨G, ⟨h₁, h₂, h₃⟩, hiso⟩ := hT.exists_comp_iso (exists_abelian_and_exact_forget C).1
    (isRightExactBilinear_factorizationBifunctor (k := k) (C := C))
  exact ⟨P, inferInstance, inferInstance, inferInstance, T, G, ⟨hT, h₁, h₂, h₃, hiso⟩⟩

variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]
variable {T : C ⥤ C ⥤ P} {G : P ⥤ DrinfeldCenter C}

/-- If the functor `C ⊠ C^rev ⥤ Z(C)` is full, every transparent object is a finite direct sum
of copies of the unit object. -/
theorem hasTrivialMugerCenter_of_full (h : IsFactorizationFunctor k T G) [G.Full]
    (hend : ∀ e : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, e = c • 𝟙 _) : HasTrivialMugerCenter C := by
  intro X hX
  have : Module.Finite k (𝟙_ C ⟶ X) := IsLocallyFinite.finite_hom _ _
  have hadd := h.additive
  obtain ⟨ν⟩ := h.nonempty_iso
  suffices hsum : ∃ (r : ℕ) (b : Fin r → (X ⟶ 𝟙_ C)) (a : Fin r → (𝟙_ C ⟶ X)),
      ∑ t, b t ≫ a t = 𝟙 X by
    obtain ⟨r, b, a, hba⟩ := hsum
    exact exists_bicone_unit_of_sum_comp_eq_id k hend b a hba
  -- the identity of `X` as a morphism of the centre from `X ⊗ 𝟙` to `𝟙 ⊗ X`
  let φ : (DrinfeldCenter.ofBraided C).obj X ⟶ (DrinfeldCenter.ofReverseBraided C).obj X :=
    DrinfeldCenter.homMk (𝟙 X) fun U => by
      change 𝟙 X ▷ U ≫ (β_ U X).inv = (β_ X U).hom ≫ U ◁ 𝟙 X
      rw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
        Category.comp_id, ← Category.id_comp (β_ U X).inv, Iso.comp_inv_eq]
      exact Eq.symm (hX U trivial)
  let ψ : ((factorizationBifunctor C).obj X).obj (𝟙_ C) ⟶
      ((factorizationBifunctor C).obj (𝟙_ C)).obj X :=
    (DrinfeldCenter.ofBraided C).obj X ◁
        (Functor.Monoidal.εIso (DrinfeldCenter.ofReverseBraided C)).inv ≫
      (ρ_ _).hom ≫ φ ≫ (λ_ _).inv ≫
        (Functor.Monoidal.εIso (DrinfeldCenter.ofBraided C)).hom ▷ _
  let Φ : ((T.obj X).obj (𝟙_ C) ⟶ (T.obj (𝟙_ C)).obj X) → (X ⟶ X) := fun u =>
    (ρ_ X).inv ≫ (DrinfeldCenter.forget C).map
      ((ν.app X).inv.app (𝟙_ C) ≫ G.map u ≫ (ν.app (𝟙_ C)).hom.app X) ≫ (λ_ X).hom
  have hplus : ∀ u u', Φ (u + u') = Φ u + Φ u' := fun u u' => by
    simp only [Φ, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
    exact (congrArg (fun t => (ρ_ X).inv ≫ t) (Preadditive.add_comp _ _ _ _ _ _)).trans
      (Preadditive.comp_add _ _ _ _ _ _)
  have hzero : Φ 0 = 0 := by simpa using hplus 0 0
  have hpure : ∀ (f : X ⟶ 𝟙_ C) (g : 𝟙_ C ⟶ X),
      Φ ((T.map f).app (𝟙_ C) ≫ (T.obj (𝟙_ C)).map g) = f ≫ g := fun f g => by
    have h₁ : G.map ((T.map f).app (𝟙_ C)) ≫ (ν.app (𝟙_ C)).hom.app (𝟙_ C) =
        (ν.app X).hom.app (𝟙_ C) ≫ ((factorizationBifunctor C).map f).app (𝟙_ C) :=
      congrArg (fun t => t.app (𝟙_ C)) (ν.hom.naturality f)
    have h₂ : G.map ((T.obj (𝟙_ C)).map g) ≫ (ν.app (𝟙_ C)).hom.app X =
        (ν.app (𝟙_ C)).hom.app (𝟙_ C) ≫ ((factorizationBifunctor C).obj (𝟙_ C)).map g :=
      (ν.app (𝟙_ C)).hom.naturality g
    have h₃ : (ν.app X).inv.app (𝟙_ C) ≫
        G.map ((T.map f).app (𝟙_ C) ≫ (T.obj (𝟙_ C)).map g) ≫ (ν.app (𝟙_ C)).hom.app X =
          ((factorizationBifunctor C).map f).app (𝟙_ C) ≫
            ((factorizationBifunctor C).obj (𝟙_ C)).map g := by
      rw [G.map_comp, Category.assoc, h₂, ← Category.assoc (G.map _), h₁, Category.assoc,
        Iso.inv_hom_id_app_assoc]
    dsimp only [Φ]
    rw [h₃]
    change (ρ_ X).inv ≫ (f ▷ 𝟙_ C ≫ 𝟙_ C ◁ g) ≫ (λ_ X).hom = f ≫ g
    rw [Category.assoc, ← rightUnitor_inv_naturality_assoc, leftUnitor_naturality,
      unitors_equal, Iso.inv_hom_id_assoc]
  have hid : Φ (G.preimage ((ν.app X).hom.app (𝟙_ C) ≫ ψ ≫ (ν.app (𝟙_ C)).inv.app X)) = 𝟙 X := by
    have h₁ : (ν.app X).inv.app (𝟙_ C) ≫ ((ν.app X).hom.app (𝟙_ C) ≫ ψ ≫
        (ν.app (𝟙_ C)).inv.app X) ≫ (ν.app (𝟙_ C)).hom.app X = ψ := by
      simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
        Iso.inv_hom_id_app_assoc]
    dsimp only [Φ]
    rw [G.map_preimage, h₁]
    have hl : (DrinfeldCenter.forget C).map
        (λ_ ((DrinfeldCenter.ofReverseBraided C).obj X)).inv = (λ_ X).inv :=
      congrArg Iso.inv (Iso.ext rfl : (DrinfeldCenter.forget C).mapIso
        (λ_ ((DrinfeldCenter.ofReverseBraided C).obj X)) = λ_ X)
    change (ρ_ X).inv ≫ (X ◁ 𝟙 (𝟙_ C) ≫ (ρ_ X).hom ≫ 𝟙 X ≫ (DrinfeldCenter.forget C).map
      (λ_ ((DrinfeldCenter.ofReverseBraided C).obj X)).inv ≫ 𝟙 (𝟙_ C) ▷ X) ≫ (λ_ X).hom = 𝟙 X
    erw [hl]
    simp only [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight,
      Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc]
    exact (congrArg (fun t => t ≫ (λ_ X).hom) (Category.comp_id (λ_ X).inv)).trans (λ_ X).inv_hom_id
  rw [← hid]
  generalize G.preimage ((ν.app X).hom.app (𝟙_ C) ≫ ψ ≫ (ν.app (𝟙_ C)).inv.app X) = u
  induction u using h.isDeligneTensorProduct.hom_induction with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by rw [hzero]; simp⟩
  | pure f g => exact ⟨1, fun _ => f, fun _ => g, by rw [hpure]; simp⟩
  | add u u' hu hu' =>
    obtain ⟨r, b, a, hba⟩ := hu
    obtain ⟨r', b', a', hba'⟩ := hu'
    exact ⟨r + r', Fin.append b b', Fin.append a a', by
      rw [hplus, Fin.sum_univ_add, ← hba, ← hba']; simp⟩

end Finite

section Exact

variable {k : Type v} [Field k] [IsAlgClosed k]
variable {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [IsFiniteAbelian k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C]
variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]
variable {T : C ⥤ C ⥤ P} {G : P ⥤ DrinfeldCenter C}

omit [IsAlgClosed k] in
/-- Forgetting the half-braiding turns the functor `G` into the multiplication functor. -/
theorem exists_multiplication_iso (hG : IsFactorizationFunctor k T G) {M : P ⥤ C}
    (hM : IsRightExactLinear k M)
    (ψ : T ⋙ (Functor.whiskeringRight C P C).obj M ≅ curriedTensor C) :
    Nonempty (G ⋙ DrinfeldCenter.forget C ≅ M) := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  obtain ⟨φ⟩ := hG.nonempty_iso
  obtain ⟨-, -, hfc⟩ := exists_abelian_and_exact_forget C
  have hT := hG.isDeligneTensorProduct
  have := hG.additive
  have := hG.linear
  have := hG.preservesFiniteColimits
  have : (DrinfeldCenter.forget C).Additive := ⟨fun {X Y} {f g} => rfl⟩
  have : (DrinfeldCenter.forget C).Linear k := ⟨fun {X Y} f r => rfl⟩
  have := comp_preservesFiniteColimits G (DrinfeldCenter.forget C)
  have hF : IsRightExactLinear k (G ⋙ DrinfeldCenter.forget C) :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  let ζ : ∀ X Y : C, (DrinfeldCenter.forget C).obj (G.obj ((T.obj X).obj Y)) ≅ X ⊗ Y := fun X Y =>
    (DrinfeldCenter.forget C).mapIso ((φ.app X).app Y)
  let χ : ∀ X Y : C, M.obj ((T.obj X).obj Y) ≅ X ⊗ Y := fun X Y => (ψ.app X).app Y
  let e : ∀ x : C × C, (G ⋙ DrinfeldCenter.forget C).obj ((Functor.uncurry.obj T).obj x) ≅
      M.obj ((Functor.uncurry.obj T).obj x) := fun x => ζ x.1 x.2 ≪≫ (χ x.1 x.2).symm
  have hζ : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      (DrinfeldCenter.forget C).map (G.map ((T.map f).app Y ≫ (T.obj X').map g)) ≫
        (ζ X' Y').hom = (ζ X Y).hom ≫ f ▷ Y ≫ X' ◁ g := by
    intro X X' Y Y' f g
    have h1 : G.map ((T.map f).app Y) ≫ (φ.hom.app X').app Y =
        (φ.hom.app X).app Y ≫ ((factorizationBifunctor C).map f).app Y :=
      congrArg (fun t => t.app Y) (φ.hom.naturality f)
    have h2 : G.map ((T.obj X').map g) ≫ (φ.hom.app X').app Y' =
        (φ.hom.app X').app Y ≫ ((factorizationBifunctor C).obj X').map g :=
      (φ.hom.app X').naturality g
    have h : G.map ((T.map f).app Y ≫ (T.obj X').map g) ≫ (φ.hom.app X').app Y' =
        (φ.hom.app X).app Y ≫ ((factorizationBifunctor C).map f).app Y ≫
          ((factorizationBifunctor C).obj X').map g := by
      rw [G.map_comp, Category.assoc, h2, reassoc_of% h1]
    have h' := congrArg (DrinfeldCenter.forget C).map h
    simp only [Functor.map_comp] at h' ⊢
    exact h'
  have hχ : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      M.map ((T.map f).app Y ≫ (T.obj X').map g) ≫ (χ X' Y').hom =
        (χ X Y).hom ≫ f ▷ Y ≫ X' ◁ g := by
    intro X X' Y Y' f g
    have h1 : M.map ((T.map f).app Y) ≫ (χ X' Y).hom = (χ X Y).hom ≫ f ▷ Y :=
      congrArg (fun t => t.app Y) (ψ.hom.naturality f)
    have h2 : M.map ((T.obj X').map g) ≫ (χ X' Y').hom = (χ X' Y).hom ≫ X' ◁ g :=
      (ψ.hom.app X').naturality g
    rw [M.map_comp, Category.assoc, h2, reassoc_of% h1]
  have he : ∀ {x y : C × C} (f : x ⟶ y),
      (G ⋙ DrinfeldCenter.forget C).map ((Functor.uncurry.obj T).map f) ≫ (e y).hom =
        (e x).hom ≫ M.map ((Functor.uncurry.obj T).map f) := by
    intro x y f
    change (DrinfeldCenter.forget C).map (G.map ((T.map f.1).app x.2 ≫ (T.obj y.1).map f.2)) ≫
        (ζ y.1 y.2).hom ≫ (χ y.1 y.2).inv =
      ((ζ x.1 x.2).hom ≫ (χ x.1 x.2).inv) ≫
        M.map ((T.map f.1).app x.2 ≫ (T.obj y.1).map f.2)
    rw [← cancel_mono (χ y.1 y.2).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hζ, hχ, Iso.inv_hom_id_assoc]
  obtain ⟨γ, hγ⟩ := hT.isRexDense.exists_natTrans ⟨inferInstance, rfl⟩ hF hM
    (fun x => (e x).hom) he
  obtain ⟨δ, hδ⟩ := hT.isRexDense.exists_natTrans ⟨inferInstance, rfl⟩ hM hF
    (fun x => (e x).inv) (fun f => by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]; exact (he f).symm)
  have := hF.preservesEpimorphisms
  have := hM.preservesEpimorphisms
  exact ⟨⟨γ, δ,
    hT.isRexDense.natTrans_ext fun x => by
      rw [NatTrans.comp_app, hγ, hδ, Iso.hom_inv_id]; rfl,
    hT.isRexDense.natTrans_ext fun x => by
      rw [NatTrans.comp_app, hγ, hδ, Iso.inv_hom_id]; rfl⟩⟩

/-- The functor from the Deligne square to the centre is exact and faithful. -/
theorem exact_and_faithful [Simple (𝟙_ C)] (hG : IsFactorizationFunctor k T G) :
    PreservesFiniteLimits G ∧ G.Faithful := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  obtain ⟨M, hM, hMlim, hMzero, ⟨ψ⟩⟩ :=
    hG.isDeligneTensorProduct.exists_multiplication ⟨inferInstance⟩
  obtain ⟨e⟩ := (exists_multiplication_iso hG) hM ψ
  obtain ⟨b, hb⟩ := hG.isDeligneTensorProduct.abelian
  subst hb
  obtain ⟨hMadd, -, hMcol⟩ := hM
  have : M.Faithful := ⟨fun {X Y} {f g} h => by
    rw [← sub_eq_zero]
    have h0 : M.map (f - g) = 0 := by rw [M.map_sub, h, sub_self]
    have hzero : IsZero (M.obj (Abelian.image (f - g))) := by
      have hmono : Mono (M.map (Abelian.image.ι (f - g))) := inferInstance
      have hepi : Epi (M.map (Abelian.factorThruImage (f - g))) := inferInstance
      refine (IsZero.iff_id_eq_zero _).2 ?_
      rw [← cancel_mono (M.map (Abelian.image.ι (f - g))),
        ← cancel_epi (M.map (Abelian.factorThruImage (f - g))), Category.id_comp,
        ← M.map_comp, Abelian.image.fac, h0, zero_comp, comp_zero]
    rw [← Abelian.image.fac (f - g), (hMzero _ hzero).eq_of_src (Abelian.image.ι (f - g)) 0,
      comp_zero]⟩
  obtain ⟨⟨az, -⟩, hfl, -⟩ := exists_abelian_and_exact_forget C
  have : HasFiniteLimits (DrinfeldCenter C) := @Abelian.hasFiniteLimits _ _ az
  have : PreservesFiniteLimits (G ⋙ DrinfeldCenter.forget C) :=
    ⟨fun J _ _ => preservesLimitsOfShape_of_natIso e.symm⟩
  have : (G ⋙ DrinfeldCenter.forget C).Faithful := Functor.Faithful.of_iso e.symm
  exact ⟨preservesFiniteLimits_of_comp_reflectsIsomorphisms G (DrinfeldCenter.forget C),
    Functor.Faithful.of_comp G (DrinfeldCenter.forget C)⟩

/-- If every morphism of the centre between the values at two pairs has a sum of tensor products
as underlying morphism, then `G` is full. -/
theorem full_of_pairs [Simple (𝟙_ C)] (hG : IsFactorizationFunctor k T G)
    (hpair : ∀ (X Y X' Y' : C)
      (f : ((factorizationBifunctor C).obj X).obj Y ⟶ ((factorizationBifunctor C).obj X').obj Y'),
      (DrinfeldCenter.forget C).map f ∈ Submodule.span k
        {t : X ⊗ Y ⟶ X' ⊗ Y' | ∃ (a : X ⟶ X') (b : Y ⟶ Y'), t = a ⊗ₘ b}) :
    G.Full := by
  obtain ⟨hlim, hfaith⟩ := (exact_and_faithful hG)
  have := hG.additive
  have := hG.linear
  have := hG.preservesFiniteColimits
  obtain ⟨b, hb⟩ := hG.isDeligneTensorProduct.abelian
  subst hb
  obtain ⟨φ⟩ := hG.nonempty_iso
  refine full_of_generators G (fun X => ∃ x y : C, X = (T.obj x).obj y) (fun A => ?_)
    (fun A => ?_) ?_
  · obtain ⟨m, n, π, hπ⟩ := hG.isDeligneTensorProduct.exists_epi A
    exact ⟨_, π, ⟨m, n, rfl⟩, hπ⟩
  · obtain ⟨m, n, ι, hι⟩ := hG.isDeligneTensorProduct.exists_mono ⟨inferInstance⟩ A
    exact ⟨_, ι, ⟨m, n, rfl⟩, hι⟩
  rintro _ _ ⟨x, y, rfl⟩ ⟨x', y', rfl⟩ f
  let c : ((T.obj x).obj y ⟶ (T.obj x').obj y') →ₗ[k] (x ⊗ y ⟶ x' ⊗ y') :=
    { toFun := fun g => (DrinfeldCenter.forget C).map ((φ.inv.app x).app y ≫ G.map g ≫
        (φ.hom.app x').app y')
      map_add' := fun g g' => by
        rw [G.map_add, Preadditive.add_comp, Preadditive.comp_add]; rfl
      map_smul' := fun r g => by
        rw [Functor.Linear.map_smul, Linear.smul_comp, Linear.comp_smul]; rfl }
  have hle : Submodule.span k {t : x ⊗ y ⟶ x' ⊗ y' | ∃ (a : x ⟶ x') (b : y ⟶ y'), t = a ⊗ₘ b} ≤
      LinearMap.range c := Submodule.span_le.2 fun t ⟨a, b, ht⟩ =>
    ⟨(T.map a).app y ≫ (T.obj x').map b, by
      have h1 : G.map ((T.map a).app y) ≫ (φ.hom.app x').app y =
          (φ.hom.app x).app y ≫ ((factorizationBifunctor C).map a).app y :=
        congrArg (fun t => t.app y) (φ.hom.naturality a)
      have h2 : G.map ((T.obj x').map b) ≫ (φ.hom.app x').app y' =
          (φ.hom.app x').app y ≫ ((factorizationBifunctor C).obj x').map b :=
        (φ.hom.app x').naturality b
      have h : (φ.inv.app x).app y ≫ G.map ((T.map a).app y ≫ (T.obj x').map b) ≫
          (φ.hom.app x').app y' = ((factorizationBifunctor C).map a).app y ≫
            ((factorizationBifunctor C).obj x').map b := by
        rw [G.map_comp, Category.assoc, h2, reassoc_of% h1]
        exact Iso.inv_hom_id_assoc ((φ.app x).app y) _
      refine (congrArg (DrinfeldCenter.forget C).map h).trans ?_
      rw [Functor.map_comp, ht, MonoidalCategory.tensorHom_def]
      rfl⟩
  obtain ⟨g, hg⟩ := hle (hpair x y x' y' ((φ.inv.app x).app y ≫ f ≫ (φ.hom.app x').app y'))
  refine ⟨g, ?_⟩
  have h : (φ.inv.app x).app y ≫ G.map g ≫ (φ.hom.app x').app y' =
      (φ.inv.app x).app y ≫ f ≫ (φ.hom.app x').app y' :=
    (DrinfeldCenter.forget C).map_injective hg
  rw [← cancel_epi ((φ.app x).app y).inv, ← cancel_mono ((φ.app x').app y').hom]
  simpa only [Iso.app_inv, Iso.app_hom, Category.assoc] using h

omit [IsAlgClosed k] [IsFiniteAbelian k C] [RigidCategory C] in
/-- The unit of the centre is a value of `G` up to isomorphism. -/
theorem mem_essImage_unit (hG : IsFactorizationFunctor k T G) :
    G.essImage (𝟙_ (DrinfeldCenter C)) := by
  obtain ⟨φ⟩ := hG.nonempty_iso
  exact ⟨(T.obj (𝟙_ C)).obj (𝟙_ C), ⟨(φ.app _).app _ ≪≫
    ((Functor.Monoidal.εIso (DrinfeldCenter.ofBraided C)).symm ⊗ᵢ
      (Functor.Monoidal.εIso (DrinfeldCenter.ofReverseBraided C)).symm) ≪≫
    λ_ (𝟙_ (DrinfeldCenter C))⟩⟩

omit [IsAlgClosed k] in
/-- The tensor product of two values of `G` is a subquotient of a value. -/
theorem isImageSubquotient_tensor (hG : IsFactorizationFunctor k T G) (N N' : P) :
    IsImageSubquotient G (G.obj N ⊗ G.obj N') := by
  have := hG.preservesFiniteColimits
  obtain ⟨φ⟩ := hG.nonempty_iso
  obtain ⟨x, y, π, hπ⟩ := hG.isDeligneTensorProduct.exists_epi N
  obtain ⟨x', y', π', hπ'⟩ := hG.isDeligneTensorProduct.exists_epi N'
  have : Epi (G.map π) := inferInstance
  have : Epi (G.map π') := inferInstance
  have := epi_whiskerRight_of_rightRigid (G.map π) (G.obj ((T.obj x').obj y'))
  have := epi_whiskerLeft_of_rightRigid (G.obj N) (G.map π')
  have hpair : IsImageSubquotient G (G.obj ((T.obj x).obj y) ⊗ G.obj ((T.obj x').obj y')) :=
    (IsImageSubquotient.obj ((T.obj (x ⊗ x')).obj (y ⊗ y'))).of_iso
      ((φ.app _).app _ ≪≫
        ((Functor.Monoidal.μIso (DrinfeldCenter.ofBraided C) x x').symm ⊗ᵢ
          (Functor.Monoidal.μIso (DrinfeldCenter.ofReverseBraided C) y y').symm) ≪≫
        (⟨tensorμ _ _ _ _, tensorδ _ _ _ _, tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩ :
          (((DrinfeldCenter.ofBraided C).obj x ⊗ (DrinfeldCenter.ofBraided C).obj x') ⊗
            (DrinfeldCenter.ofReverseBraided C).obj y ⊗
              (DrinfeldCenter.ofReverseBraided C).obj y') ≅ _) ≪≫
        (((φ.app x).app y).symm ⊗ᵢ ((φ.app x').app y').symm))
  exact hpair.of_epi (G.map π ▷ _ ≫ G.obj N ◁ G.map π')

omit [IsAlgClosed k] in
/-- The dual of a value of `G` is a subquotient of a value. -/
theorem isImageSubquotient_rightDual (hG : IsFactorizationFunctor k T G)
    [Abelian (DrinfeldCenter C)] (N : P) : IsImageSubquotient G ((G.obj N)ᘁ) := by
  have := hG.preservesFiniteColimits
  obtain ⟨φ⟩ := hG.nonempty_iso
  obtain ⟨x, y, π, hπ⟩ := hG.isDeligneTensorProduct.exists_epi N
  have : Epi (G.map π) := inferInstance
  let : ExactPairing ((DrinfeldCenter.ofBraided C).obj x) ((DrinfeldCenter.ofBraided C).obj xᘁ) :=
    Functor.Monoidal.mapExactPairing _ x xᘁ
  let : ExactPairing ((DrinfeldCenter.ofReverseBraided C).obj y)
      ((DrinfeldCenter.ofReverseBraided C).obj yᘁ) :=
    Functor.Monoidal.mapExactPairing _ y yᘁ
  let p : ExactPairing
      ((DrinfeldCenter.ofBraided C).obj x ⊗ (DrinfeldCenter.ofReverseBraided C).obj y)
      ((DrinfeldCenter.ofReverseBraided C).obj yᘁ ⊗ (DrinfeldCenter.ofBraided C).obj xᘁ) :=
    ExactPairing.tensor
  let e : (((DrinfeldCenter.ofBraided C).obj x ⊗
      (DrinfeldCenter.ofReverseBraided C).obj y)ᘁ : DrinfeldCenter C) ≅
      G.obj ((T.obj xᘁ).obj yᘁ) :=
    rightDualIso HasRightDual.exact p ≪≫ β_ _ _ ≪≫ ((φ.app _).app _).symm
  let e' : (((DrinfeldCenter.ofBraided C).obj x ⊗
      (DrinfeldCenter.ofReverseBraided C).obj y)ᘁ : DrinfeldCenter C) ≅
      (G.obj ((T.obj x).obj y))ᘁ :=
    ⟨(((φ.app x).app y).hom)ᘁ, (((φ.app x).app y).inv)ᘁ,
      comp_rightAdjointMate.symm.trans
        ((congrArg (fun t => rightAdjointMate t) ((φ.app x).app y).inv_hom_id).trans
          rightAdjointMate_id),
      comp_rightAdjointMate.symm.trans
        ((congrArg (fun t => rightAdjointMate t) ((φ.app x).app y).hom_inv_id).trans
          rightAdjointMate_id)⟩
  have hpair : IsImageSubquotient G ((G.obj ((T.obj x).obj y))ᘁ) :=
    (IsImageSubquotient.obj _).of_iso
      (e.symm ≪≫ e')
  have := mono_rightAdjointMate_of_epi (G.map π)
  exact hpair.of_mono ((G.map π)ᘁ)

end Exact

end SharedLemmas.Factorizable
