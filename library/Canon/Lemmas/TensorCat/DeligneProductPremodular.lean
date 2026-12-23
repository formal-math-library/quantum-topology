import Canon.Lemmas.TensorCat.DeligneGaussSum
import Canon.Lemmas.TensorCat.Equivalence.Ribbon
import Canon.Lemmas.TensorCat.RibbonOfSpherical
import Canon.Lemmas.SemisimpleAbelian.Fusion

/-!
# The Deligne product of two pre-modular categories is pre-modular

Let `C` and `D` be pre-modular categories over an algebraically closed field `k`, with twists
`θ` and `θ'`, and let a monoidal functor `T : C × D ⥤ E` exhibit a braided `k`-linear category
with duals `E` as their Deligne product (`TensorCat.IsDeligneProduct`), compatibly with the
braidings (`TensorCat.IsProdBraided`) and with an automorphism `θE` of the identity functor of
`E`.  Then `E` is pre-modular with twist `θE`
(`TensorCat.isPremodular_of_isDeligneProduct`).

## Main results

* `TensorCat.monoidalPreadditive_of_rigid`: in a rigid monoidal preadditive category with
  binary biproducts the tensor product is additive in each variable.
* `TensorCat.IsDeligneProduct.monoidalLinear`: the tensor product of a Deligne product is
  linear in each variable.
* `TensorCat.IsDeligneProduct.bijective_algebraMap_end_unit`: the endomorphisms of its unit
  object are the scalars.
* `TensorCat.isFusion_of_isDeligneProduct`: a Deligne product of fusion categories is a fusion
  category, with simple objects the images `T (X, Y)` of pairs of simple objects.
* `TensorCat.isTwist_of_isDeligneProduct`, `TensorCat.isRibbon_of_isDeligneProduct`: the
  automorphism `θE` is a twist, respectively a ribbon structure, when `θ` and `θ'` are.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory

universe w v u₁ u₂ u₃

namespace TensorCat

section Additive

variable {E : Type u₃} [Category.{v} E] [Preadditive E] [MonoidalCategory E]

omit [MonoidalCategory E] in
/-- A left adjoint between preadditive categories, the source having binary biproducts, is
additive. -/
theorem additive_of_isLeftAdjoint {E' : Type*} [Category E'] [Preadditive E']
    [HasBinaryBiproducts E] (F : E ⥤ E') [F.IsLeftAdjoint] : F.Additive := by
  have : PreservesColimitsOfSize.{0, 0} F :=
    (Adjunction.ofIsLeftAdjoint F).leftAdjoint_preservesColimits
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  exact Functor.additive_of_preservesBinaryBiproducts F

/-- In a rigid monoidal preadditive category with binary biproducts the tensor product is
additive in each variable: tensoring with an object on either side is a left adjoint. -/
theorem monoidalPreadditive_of_rigid [RigidCategory E] [HasBinaryBiproducts E] :
    MonoidalPreadditive E := by
  have hL : ∀ X : E, (tensorLeft X).Additive := fun X => by
    have : (tensorLeft X).IsLeftAdjoint := ⟨_, ⟨tensorLeftAdjunction (ᘁX) X⟩⟩
    exact additive_of_isLeftAdjoint _
  have hR : ∀ X : E, (tensorRight X).Additive := fun X => by
    have : (tensorRight X).IsLeftAdjoint := ⟨_, ⟨tensorRightAdjunction X Xᘁ⟩⟩
    exact additive_of_isLeftAdjoint _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y Z
    exact (tensorLeft X).map_zero Y Z
  · intro X Y Z
    exact (tensorRight X).map_zero Y Z
  · intro X Y Z f g
    exact (tensorLeft X).map_add
  · intro X Y Z f g
    exact (tensorRight X).map_add

end Additive

section Cover

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {T : C × D ⥤ E}

/-- Every object `Z` of a Deligne product is a finite direct sum of objects `T (X, Y)`, in
the form of a partition of the identity: there are finitely many morphisms
`π i : Z ⟶ T (X i, Y i)` and `ι i : T (X i, Y i) ⟶ Z` with `∑ i, π i ≫ ι i = 𝟙 Z`. -/
theorem IsDeligneProduct.exists_sum_comp_eq_id (h : IsDeligneProduct k T) (Z : E) :
    ∃ (n : ℕ) (X : Fin n → C) (Y : Fin n → D) (π : ∀ i, Z ⟶ T.obj (X i, Y i))
      (ι : ∀ i, T.obj (X i, Y i) ⟶ Z), ∑ i, π i ≫ ι i = 𝟙 Z := by
  obtain ⟨n, X, Y, b, ⟨hb⟩, ⟨e⟩⟩ := h.exists_biproduct Z
  refine ⟨n, X, Y, fun i => e.inv ≫ b.π i, fun i => b.ι i ≫ e.hom, ?_⟩
  have h1 : ∀ i, (e.inv ≫ b.π i) ≫ b.ι i ≫ e.hom = e.inv ≫ (b.π i ≫ b.ι i) ≫ e.hom := fun i => by
    simp only [Category.assoc]
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    IsBilimit.total hb, Category.id_comp, Iso.inv_hom_id]

end Cover

section Linear

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  {T : C × D ⥤ E}

namespace IsDeligneProduct

omit [Linear k E] in
/-- Two morphisms out of a tensor product agree if they agree on the tensor products of the
members of covers of the two factors. -/
theorem tensor_hom_ext_of_cover [MonoidalPreadditive E] {Z Z' W : E} {n m : ℕ} {S : Fin n → E}
    {S' : Fin m → E} (ι : ∀ a, S a ⟶ Z) (π : ∀ a, Z ⟶ S a) (h : ∑ a, π a ≫ ι a = 𝟙 Z)
    (ι' : ∀ b, S' b ⟶ Z') (π' : ∀ b, Z' ⟶ S' b) (h' : ∑ b, π' b ≫ ι' b = 𝟙 Z')
    {f g : Z ⊗ Z' ⟶ W} (hfg : ∀ a b, (ι a ⊗ₘ ι' b) ≫ f = (ι a ⊗ₘ ι' b) ≫ g) : f = g := by
  have key : 𝟙 (Z ⊗ Z') = ∑ a, ∑ b, (π a ⊗ₘ π' b) ≫ (ι a ⊗ₘ ι' b) := by
    calc 𝟙 (Z ⊗ Z') = (𝟙 Z ⊗ₘ 𝟙 Z') := by simp
      _ = ((∑ a, π a ≫ ι a) ⊗ₘ (∑ b, π' b ≫ ι' b)) := by rw [h, h']
      _ = _ := by
        rw [sum_tensor]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [tensor_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp
  rw [← Category.id_comp f, ← Category.id_comp g, key]
  simp only [Preadditive.sum_comp, Category.assoc, hfg]

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- On the objects `T (A, B)`, whiskering on the left is linear. -/
theorem whiskerLeft_smul_id_map [T.Monoidal] (hT : IsDeligneProduct k T) (A A' : C) (B B' : D)
    (r : k) :
    T.obj (A, B) ◁ (r • 𝟙 (T.obj (A', B'))) = r • 𝟙 (T.obj (A, B) ⊗ T.obj (A', B')) := by
  have h1 : r • 𝟙 (T.obj (A', B')) = T.map (Prod.mkHom (r • 𝟙 A') (𝟙 B')) := by
    have := hT.map_smul_id_smul_id r 1 A' B'
    rw [one_smul, mul_one] at this
    exact this.symm
  have h2 : T.obj (A, B) ◁ T.map (Prod.mkHom (r • 𝟙 A') (𝟙 B')) =
      μ T (A, B) (A', B') ≫ T.map ((A, B) ◁ Prod.mkHom (r • 𝟙 A') (𝟙 B')) ≫
        δ T (A, B) (A', B') := by
    rw [← μ_natural_right_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  have h3 : (A, B) ◁ Prod.mkHom (r • 𝟙 A') (𝟙 B') =
      Prod.mkHom (r • 𝟙 (A ⊗ A')) (𝟙 (B ⊗ B')) := by
    change Prod.mkHom (A ◁ (r • 𝟙 A')) (B ◁ 𝟙 B') = _
    rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, whiskerLeft_id]
  have h4 : T.map (Prod.mkHom (r • 𝟙 (A ⊗ A')) (𝟙 (B ⊗ B'))) =
      r • 𝟙 (T.obj ((A, B) ⊗ (A', B'))) := by
    have := hT.map_smul_id_smul_id r 1 (A ⊗ A') (B ⊗ B')
    rw [one_smul, mul_one] at this
    exact this
  rw [h1, h2, h3, h4, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Functor.Monoidal.μ_δ]

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- On the objects `T (A, B)`, whiskering on the right is linear. -/
theorem smul_id_map_whiskerRight [T.Monoidal] (hT : IsDeligneProduct k T) (A A' : C) (B B' : D)
    (r : k) :
    (r • 𝟙 (T.obj (A, B))) ▷ T.obj (A', B') = r • 𝟙 (T.obj (A, B) ⊗ T.obj (A', B')) := by
  have h1 : r • 𝟙 (T.obj (A, B)) = T.map (Prod.mkHom (r • 𝟙 A) (𝟙 B)) := by
    have := hT.map_smul_id_smul_id r 1 A B
    rw [one_smul, mul_one] at this
    exact this.symm
  have h2 : T.map (Prod.mkHom (r • 𝟙 A) (𝟙 B)) ▷ T.obj (A', B') =
      μ T (A, B) (A', B') ≫ T.map (Prod.mkHom (r • 𝟙 A) (𝟙 B) ▷ (A', B')) ≫
        δ T (A, B) (A', B') := by
    rw [← μ_natural_left_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  have h3 : Prod.mkHom (r • 𝟙 A) (𝟙 B) ▷ (A', B') =
      Prod.mkHom (r • 𝟙 (A ⊗ A')) (𝟙 (B ⊗ B')) := by
    change Prod.mkHom ((r • 𝟙 A) ▷ A') (𝟙 B ▷ B') = _
    rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, id_whiskerRight]
  have h4 : T.map (Prod.mkHom (r • 𝟙 (A ⊗ A')) (𝟙 (B ⊗ B'))) =
      r • 𝟙 (T.obj ((A, B) ⊗ (A', B'))) := by
    have := hT.map_smul_id_smul_id r 1 (A ⊗ A') (B ⊗ B')
    rw [one_smul, mul_one] at this
    exact this
  rw [h1, h2, h3, h4, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Functor.Monoidal.μ_δ]

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- The tensor product of a Deligne product of two monoidal linear categories, along a
monoidal functor, is linear in each variable. -/
theorem monoidalLinear [T.Monoidal] [MonoidalPreadditive E] (hT : IsDeligneProduct k T) :
    MonoidalLinear k E := by
  have hL : ∀ (X Y : E) (r : k), X ◁ (r • 𝟙 Y) = r • 𝟙 (X ⊗ Y) := by
    intro X Y r
    obtain ⟨n, A, B, π, ι, h⟩ := hT.exists_sum_comp_eq_id X
    obtain ⟨m, A', B', π', ι', h'⟩ := hT.exists_sum_comp_eq_id Y
    refine tensor_hom_ext_of_cover ι π h ι' π' h' fun a b => ?_
    calc (ι a ⊗ₘ ι' b) ≫ X ◁ (r • 𝟙 Y)
        = ι a ▷ _ ≫ X ◁ ((r • 𝟙 _) ≫ ι' b) := by
          rw [tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
            Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
      _ = T.obj (A a, B a) ◁ (r • 𝟙 (T.obj (A' b, B' b))) ≫ (ι a ⊗ₘ ι' b) := by
          rw [MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc, tensorHom_def]
      _ = (ι a ⊗ₘ ι' b) ≫ (r • 𝟙 (X ⊗ Y)) := by
          rw [hT.whiskerLeft_smul_id_map, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
            Category.comp_id]
  have hR : ∀ (X Y : E) (r : k), (r • 𝟙 X) ▷ Y = r • 𝟙 (X ⊗ Y) := by
    intro X Y r
    obtain ⟨n, A, B, π, ι, h⟩ := hT.exists_sum_comp_eq_id X
    obtain ⟨m, A', B', π', ι', h'⟩ := hT.exists_sum_comp_eq_id Y
    refine tensor_hom_ext_of_cover ι π h ι' π' h' fun a b => ?_
    calc (ι a ⊗ₘ ι' b) ≫ (r • 𝟙 X) ▷ Y
        = _ ◁ ι' b ≫ ((r • 𝟙 _) ≫ ι a) ▷ Y := by
          rw [tensorHom_def', Category.assoc, ← MonoidalCategory.comp_whiskerRight,
            Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
      _ = (r • 𝟙 (T.obj (A a, B a))) ▷ T.obj (A' b, B' b) ≫ (ι a ⊗ₘ ι' b) := by
          rw [MonoidalCategory.comp_whiskerRight, whisker_exchange_assoc, tensorHom_def']
      _ = (ι a ⊗ₘ ι' b) ≫ (r • 𝟙 (X ⊗ Y)) := by
          rw [hT.smul_id_map_whiskerRight, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
            Category.comp_id]
  refine ⟨fun X Y Z r f => ?_, fun r Y Z f X => ?_⟩
  · rw [← Category.id_comp f, ← Linear.smul_comp, MonoidalCategory.whiskerLeft_comp, hL,
      Linear.smul_comp, Category.id_comp, Category.id_comp]
  · rw [← Category.id_comp f, ← Linear.smul_comp, MonoidalCategory.comp_whiskerRight, hR,
      Linear.smul_comp, Category.id_comp, Category.id_comp]

end IsDeligneProduct

end Linear

section Unit

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  {T : C × D ⥤ E}

/-- The endomorphisms of the unit object of a Deligne product, along a monoidal functor, are
the scalars when those of the unit objects of the two factors are. -/
theorem IsDeligneProduct.bijective_algebraMap_end_unit [T.Monoidal] (hT : IsDeligneProduct k T)
    (hC : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hD : Function.Bijective (algebraMap k (End (𝟙_ D)))) :
    Function.Bijective (algebraMap k (End (𝟙_ E))) := by
  have hC' : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, f = c • 𝟙 (𝟙_ C) := fun f => by
    obtain ⟨c, hc⟩ := hC.2 f
    exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]; rfl⟩
  have hD' : ∀ g : 𝟙_ D ⟶ 𝟙_ D, ∃ c : k, g = c • 𝟙 (𝟙_ D) := fun g => by
    obtain ⟨c, hc⟩ := hD.2 g
    exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]; rfl⟩
  have hne : 𝟙 (T.obj (𝟙_ C, 𝟙_ D)) ≠ 0 :=
    hT.id_ne_zero (id_ne_zero_of_bijective_algebraMap hC) (id_ne_zero_of_bijective_algebraMap hD)
  have hne' : 𝟙 (𝟙_ E) ≠ 0 := fun h0 => hne <| by
    have h1 : 𝟙 (T.obj (𝟙_ C, 𝟙_ D)) = η T ≫ 𝟙 (𝟙_ E) ≫ ε T := by
      rw [Category.id_comp]
      exact (Functor.Monoidal.η_ε T).symm
    rw [h1, h0, zero_comp, comp_zero]
  refine ⟨fun a b hab => ?_, fun f => ?_⟩
  · by_contra hne2
    have h1 : (a - b) • 𝟙 (𝟙_ E) = 0 := by
      rw [sub_smul]
      have h2 : a • 𝟙 (𝟙_ E) = b • 𝟙 (𝟙_ E) := by
        simpa [Algebra.algebraMap_eq_smul_one] using hab
      rw [h2, sub_self]
    exact hne' ((smul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne2))
  · obtain ⟨c, hc⟩ := hT.exists_eq_smul_id hC' hD' (η T ≫ f ≫ ε T)
    refine ⟨c, ?_⟩
    have h1 : f = ε T ≫ (η T ≫ f ≫ ε T) ≫ η T := by
      simp only [Category.assoc, Functor.Monoidal.ε_η, Functor.Monoidal.ε_η_assoc,
        Category.comp_id]
    have h2 : ε T ≫ 𝟙 (T.obj (𝟙_ C, 𝟙_ D)) ≫ η T = 𝟙 (𝟙_ E) :=
      (congrArg (ε T ≫ ·) (Category.id_comp (η T))).trans (Functor.Monoidal.ε_η T)
    rw [Algebra.algebraMap_eq_smul_one, h1, hc, Linear.smul_comp, Linear.comp_smul, h2]
    rfl

end Unit

section Ribbon

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] [RightRigidCategory E]
  {T : C × D ⥤ E} {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E}

omit [Preadditive C] [Linear k C] [RightRigidCategory C] [Preadditive D] [Linear k D]
  [RightRigidCategory D] [Preadditive E] [Linear k E] [RightRigidCategory E] in
/-- The twist axiom for `θE` at a pair of objects in the image of `T`. -/
theorem app_tensor_map_prod [T.Monoidal] (hC : IsTwist θ) (hD : IsTwist θ')
    (hb : IsProdBraided T)
    (hθ : ∀ (X : C) (Y : D),
      θE.hom.app (T.obj (X, Y)) = T.map (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y)))
    (X X' : C) (Y Y' : D) :
    θE.hom.app (T.obj (X, Y) ⊗ T.obj (X', Y')) =
      (β_ (T.obj (X, Y)) (T.obj (X', Y'))).hom ≫ (β_ (T.obj (X', Y')) (T.obj (X, Y))).hom ≫
        (θE.hom.app (T.obj (X, Y)) ⊗ₘ θE.hom.app (T.obj (X', Y'))) := by
  have hn := θE.hom.naturality (μ T (X, Y) (X', Y'))
  dsimp only [Functor.id_obj, Functor.id_map] at hn
  rw [← cancel_mono (μ T (X, Y) (X', Y')), ← hn]
  have h1 : θE.hom.app (T.obj ((X, Y) ⊗ (X', Y'))) =
      T.map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom) ≫
        T.map (Prod.mkHom (β_ X' X).hom (β_ Y' Y).hom) ≫
          T.map (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y) ⊗ₘ
            Prod.mkHom (θ.hom.app X') (θ'.hom.app Y')) := by
    rw [← T.map_comp, ← T.map_comp]
    exact (hθ (X ⊗ X') (Y ⊗ Y')).trans (congrArg T.map (Prod.ext (hC X X') (hD Y Y')))
  rw [h1, reassoc_of% (hb X X' Y Y'), reassoc_of% (hb X' X Y' Y), hθ X Y, hθ X' Y']
  simp only [Category.assoc]
  exact congrArg (fun t => (β_ _ _).hom ≫ (β_ _ _).hom ≫ t)
    (μ_natural (F := T) (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y))
      (Prod.mkHom (θ.hom.app X') (θ'.hom.app Y'))).symm

omit [RightRigidCategory C] [RightRigidCategory D] [RightRigidCategory E] in
/-- If `θE` restricts along `T` to a pair of twists, it is a twist on the Deligne product. -/
theorem isTwist_of_isDeligneProduct [MonoidalPreadditive E] [T.Monoidal] (hC : IsTwist θ)
    (hD : IsTwist θ') (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (hθ : ∀ (X : C) (Y : D),
      θE.hom.app (T.obj (X, Y)) = T.map (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y))) :
    IsTwist θE := by
  intro Z W
  obtain ⟨n, X, Y, π, ι, hZ⟩ := hT.exists_sum_comp_eq_id Z
  obtain ⟨m, X', Y', π', ι', hW⟩ := hT.exists_sum_comp_eq_id W
  have hid : 𝟙 (Z ⊗ W) = ∑ i, ∑ j, (π i ⊗ₘ π' j) ≫ (ι i ⊗ₘ ι' j) := by
    rw [← id_tensorHom_id, ← hZ, ← hW, sum_tensor]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tensor_sum]
    exact Finset.sum_congr rfl fun j _ => (tensorHom_comp_tensorHom _ _ _ _).symm
  have key : ∀ i j, (π i ⊗ₘ π' j) ≫ (ι i ⊗ₘ ι' j) ≫ θE.hom.app (Z ⊗ W) =
      (π i ⊗ₘ π' j) ≫ (ι i ⊗ₘ ι' j) ≫
        (β_ Z W).hom ≫ (β_ W Z).hom ≫ (θE.hom.app Z ⊗ₘ θE.hom.app W) := by
    intro i j
    have h1 := θE.hom.naturality (ι i ⊗ₘ ι' j)
    have h2 := θE.hom.naturality (ι i)
    have h3 := θE.hom.naturality (ι' j)
    dsimp only [Functor.id_obj, Functor.id_map] at h1 h2 h3
    rw [h1, app_tensor_map_prod hC hD hb hθ]
    simp only [Category.assoc, braiding_naturality_assoc, tensorHom_comp_tensorHom, h2, h3]
  calc θE.hom.app (Z ⊗ W) = 𝟙 (Z ⊗ W) ≫ θE.hom.app (Z ⊗ W) := (Category.id_comp _).symm
    _ = 𝟙 (Z ⊗ W) ≫ (β_ Z W).hom ≫ (β_ W Z).hom ≫ (θE.hom.app Z ⊗ₘ θE.hom.app W) := by
        rw [hid]
        simp only [Preadditive.sum_comp, Category.assoc]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j
    _ = _ := Category.id_comp _

omit [Preadditive C] [Linear k C] [Preadditive D] [Linear k D] [Preadditive E] [Linear k E]
  [BraidedCategory E] in
/-- The ribbon axiom for `θE` at an object in the image of `T`. -/
theorem rightAdjointMate_app_map_prod [T.Monoidal] (hC : IsRibbon θ) (hD : IsRibbon θ')
    (hθ : ∀ (X : C) (Y : D),
      θE.hom.app (T.obj (X, Y)) = T.map (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y)))
    (X : C) (Y : D) :
    rightAdjointMate (θE.hom.app (T.obj (X, Y))) = θE.hom.app ((T.obj (X, Y))ᘁ : E) := by
  let _ : ExactPairing (C := C × D) (X, Y) ((Xᘁ : C), (Yᘁ : D)) :=
    prodExactPairing X (Xᘁ : C) Y (Yᘁ : D)
  let _ : ExactPairing (T.obj (X, Y)) (T.obj ((Xᘁ : C), (Yᘁ : D))) :=
    Functor.Monoidal.mapExactPairing T (X, Y) ((Xᘁ : C), (Yᘁ : D))
  apply rightAdjointMate_app_of_exactPairing θE (T.obj (X, Y)) (T.obj ((Xᘁ : C), (Yᘁ : D)))
  change θE.hom.app (T.obj ((Xᘁ : C), (Yᘁ : D))) ▷ T.obj (X, Y) ≫
      (μ T ((Xᘁ : C), (Yᘁ : D)) (X, Y) ≫
        T.map (Prod.mkHom (ε_ X (Xᘁ : C)) (ε_ Y (Yᘁ : D))) ≫ η T) =
    T.obj ((Xᘁ : C), (Yᘁ : D)) ◁ θE.hom.app (T.obj (X, Y)) ≫
      (μ T ((Xᘁ : C), (Yᘁ : D)) (X, Y) ≫
        T.map (Prod.mkHom (ε_ X (Xᘁ : C)) (ε_ Y (Yᘁ : D))) ≫ η T)
  have hl : T.map (Prod.mkHom (θ.hom.app (Xᘁ : C)) (θ'.hom.app (Yᘁ : D))) ▷ T.obj (X, Y) ≫
      μ T ((Xᘁ : C), (Yᘁ : D)) (X, Y) = μ T ((Xᘁ : C), (Yᘁ : D)) (X, Y) ≫
        T.map (Prod.mkHom (θ.hom.app (Xᘁ : C) ▷ X) (θ'.hom.app (Yᘁ : D) ▷ Y)) :=
    μ_natural_left (F := T) (Prod.mkHom (θ.hom.app (Xᘁ : C)) (θ'.hom.app (Yᘁ : D))) (X, Y)
  have hr : T.obj ((Xᘁ : C), (Yᘁ : D)) ◁ T.map (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y)) ≫
      μ T ((Xᘁ : C), (Yᘁ : D)) (X, Y) = μ T ((Xᘁ : C), (Yᘁ : D)) (X, Y) ≫
        T.map (Prod.mkHom ((Xᘁ : C) ◁ θ.hom.app X) ((Yᘁ : D) ◁ θ'.hom.app Y)) :=
    μ_natural_right (F := T) ((Xᘁ : C), (Yᘁ : D)) (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y))
  have he : Prod.mkHom (θ.hom.app (Xᘁ : C) ▷ X) (θ'.hom.app (Yᘁ : D) ▷ Y) ≫
        Prod.mkHom (ε_ X (Xᘁ : C)) (ε_ Y (Yᘁ : D)) =
      Prod.mkHom ((Xᘁ : C) ◁ θ.hom.app X) ((Yᘁ : D) ◁ θ'.hom.app Y) ≫
        Prod.mkHom (ε_ X (Xᘁ : C)) (ε_ Y (Yᘁ : D)) :=
    Prod.ext (hC.whiskerRight_app_comp_evaluation X (Xᘁ : C))
      (hD.whiskerRight_app_comp_evaluation Y (Yᘁ : D))
  rw [hθ X Y, hθ (Xᘁ : C) (Yᘁ : D), reassoc_of% hl, reassoc_of% hr, ← T.map_comp_assoc,
    ← T.map_comp_assoc, he]

/-- **Ribbon structure of a Deligne product.**  Let `θ` and `θ'` be ribbon structures on
braided categories `C` and `D` with duals, and let a monoidal functor `T : C × D ⥤ E` exhibit
`E` as their Deligne product, compatibly with the braidings.  If the tensor product of `E` is
additive in each variable, an automorphism `θE` of the identity functor of `E` that is
`T (θ_X, θ'_Y)` at each object `T (X, Y)` is a ribbon structure. -/
theorem isRibbon_of_isDeligneProduct [MonoidalPreadditive E] [T.Monoidal] (hC : IsRibbon θ)
    (hD : IsRibbon θ') (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (hθ : ∀ (X : C) (Y : D),
      θE.hom.app (T.obj (X, Y)) = T.map (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y))) :
    IsRibbon θE := by
  refine ⟨isTwist_of_isDeligneProduct hC.1 hD.1 hT hb hθ, fun Z => ?_⟩
  obtain ⟨n, X, Y, π, ι, hZ⟩ := hT.exists_sum_comp_eq_id Z
  have hid : 𝟙 (Zᘁ : E) = ∑ i, rightAdjointMate (ι i) ≫ rightAdjointMate (π i) := by
    rw [← rightAdjointMate_id, ← hZ, rightAdjointMate_sum]
    exact Finset.sum_congr rfl fun i _ => comp_rightAdjointMate
  have key : ∀ i, rightAdjointMate (π i) ≫ rightAdjointMate (θE.hom.app Z) =
      rightAdjointMate (π i) ≫ θE.hom.app (Zᘁ : E) := by
    intro i
    have h1 := θE.hom.naturality (π i)
    have h2 := θE.hom.naturality (rightAdjointMate (π i))
    dsimp only [Functor.id_obj, Functor.id_map] at h1 h2
    rw [← comp_rightAdjointMate, ← h1, comp_rightAdjointMate,
      rightAdjointMate_app_map_prod hC hD hθ, h2]
  change rightAdjointMate (θE.hom.app Z) = θE.hom.app (Zᘁ : E)
  calc rightAdjointMate (θE.hom.app Z) = 𝟙 (Zᘁ : E) ≫ rightAdjointMate (θE.hom.app Z) :=
        (Category.id_comp _).symm
    _ = 𝟙 (Zᘁ : E) ≫ θE.hom.app (Zᘁ : E) := by
        rw [hid]
        simp only [Preadditive.sum_comp, Category.assoc]
        exact Finset.sum_congr rfl fun i _ => congrArg _ (key i)
    _ = _ := Category.id_comp _

end Ribbon

section Premodular

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] [RightRigidCategory E]
  {T : C × D ⥤ E} [T.Monoidal] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E}

omit [BraidedCategory C] [RightRigidCategory C] [BraidedCategory D] [RightRigidCategory D] in
/-- The Deligne product of two fusion categories over an algebraically closed field, along a
monoidal functor to a braided category with duals, is a fusion category. -/
theorem isFusion_of_isDeligneProduct [IsFusion k C] [IsFusion k D]
    (hT : IsDeligneProduct k T) : IsFusion k E := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite (SimpleClass D) := SimpleClass.finite_of_isFiniteAbelian k D
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasKernels k D
  have oC : HomOrthogonal (fun a : SimpleClass C => a.out) := SimpleClass.homOrthogonal_out
  have oD : HomOrthogonal (fun a : SimpleClass D => a.out) := SimpleClass.homOrthogonal_out
  have sC : ∀ (a : SimpleClass C) (f : a.out ⟶ a.out), ∃ c : k, f = c • 𝟙 a.out := fun a f =>
    IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f
  have sD : ∀ (a : SimpleClass D) (f : a.out ⟶ a.out), ∃ c : k, f = c • 𝟙 a.out := fun a f =>
    IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f
  let S : SimpleClass C × SimpleClass D → E := fun p => T.obj (p.1.out, p.2.out)
  have o : HomOrthogonal S := hT.homOrthogonal oC oD
  have hs : ∀ p (f : S p ⟶ S p), ∃ c : k, f = c • 𝟙 (S p) := fun p =>
    hT.exists_eq_smul_id (sC p.1) (sD p.2)
  have hdec : ∀ Z : E, Nonempty (Semisimple.Decomposition S Z) :=
    hT.nonempty_decomposition oC oD sC sD (nonempty_decomposition_out k)
      (nonempty_decomposition_out k)
  have := hT.hasFiniteBiproducts
  have : HasBinaryBiproducts E := hasBinaryBiproducts_of_finite_biproducts E
  let _ : RigidCategory E := BraidedCategory.rigidCategoryOfRightRigidCategory
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have hadd : MonoidalPreadditive E := monoidalPreadditive_of_rigid
  have hlin : MonoidalLinear k E := hT.monoidalLinear
  refine SemisimpleAbelian.isFusion_of_split_family k S hs (fun i j hij f => o.eq_zero hij f)
    (fun Z => ?_) ⟨inferInstance⟩ hadd hlin
    (hT.bijective_algebraMap_end_unit IsTensor.unit_end IsTensor.unit_end)
  obtain ⟨DZ⟩ := hdec Z
  obtain ⟨b, hb, hbil⟩ := DZ.exists_bicone
  exact ⟨DZ.n, DZ.idx, b, hbil, ⟨eqToIso hb.symm⟩⟩

/-- **The Deligne product of two pre-modular categories is pre-modular.**  Let `C` and `D` be
pre-modular categories over an algebraically closed field, with twists `θ` and `θ'`, and let
a monoidal functor `T : C × D ⥤ E` exhibit the braided category with duals `E` as their
Deligne product, compatibly with the braidings and with an automorphism `θE` of the identity
functor of `E`.  Then `E` is pre-modular with twist `θE`. -/
theorem isPremodular_of_isDeligneProduct (hC : IsPremodular k θ) (hD : IsPremodular k θ')
    (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (hθ : ∀ (X : C) (Y : D),
      θE.hom.app (T.obj (X, Y)) = T.map (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y))) :
    IsPremodular k θE := by
  have := hC.1
  have := hD.1
  have hE : IsFusion k E := isFusion_of_isDeligneProduct hT
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E)
  exact ⟨hE, isRibbon_of_isDeligneProduct hC.2 hD.2 hT hb hθ⟩

end Premodular

end TensorCat
