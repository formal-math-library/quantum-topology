/-
The canonical functor to the equivariantization of a de-equivariantization is an equivalence.
-/
import Canon.Lemmas.Published5.ModuleInvariants
import Canon.Published5.FreeEquivariant

/-!
# Every equivariant module over the functions on a group is free

Let `D` be a linear monoidal category over the representations of a finite group `G` whose order is
invertible, and `A` the algebra of functions on `G` in `D`. An equivariant object of the category of
`A`-modules is a module `M` with an action of `G` on the object `M` of `D`, and it is the free
module on its invariants.

* `Published5.freeLift`: the morphism from a free module given by a morphism to the invariants.
* `Published5.essSurj_freeEquivariant`, `Published5.full_freeEquivariant`,
  `Published5.faithful_freeEquivariant`: the functor `X ↦ A ⊗ X` is an equivalence from `D` to the
  equivariant `A`-modules.
-/

noncomputable section

universe v₁ u₁ u

namespace Published5

open CategoryTheory MonoidalCategory TensorCat

section Equivalence

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

attribute [local instance] CentralFunctor.tensorCategory

variable {k : Type u} [Field k] {G : Type u} [Group G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]

/-- The algebra of functions in `D` has the morphisms `δ_g ↦ δ_g ⊗ δ_g` and `f ↦ ∑ g, f g`. -/
theorem exists_regularSep [Fintype G] [DecidableEq G] [Preadditive D]
    (Φ : CentralFunctor (Rep.FinDim k G) D) [(Φ.toFunctor ⋙ Center.forget D).Additive] :
    ∃ (s : Φ.regularAlgebra.X ⟶ Φ.regularAlgebra.X ⊗ Φ.regularAlgebra.X)
      (t : Φ.regularAlgebra.X ⟶ 𝟙_ D),
      (∀ g, s ≫ Φ.regularAlgebra.X ◁ (regularTranslationAut Φ g).hom ≫ MonObj.mul =
        if g = 1 then 𝟙 _ else 0) ∧
      ∑ g, (regularTranslationAut Φ g).hom = t ≫ MonObj.one ∧
      MonObj.mul ≫ s = s ▷ _ ≫ (α_ _ _ _).hom ≫ Φ.regularAlgebra.X ◁ MonObj.mul ∧
      MonObj.one ≫ t = Fintype.card G • 𝟙 _ := by
  let U := Φ.toFunctor ⋙ Center.forget D
  refine ⟨U.map (regularSep k G) ≫ δ U _ _, U.map (regularSum k G) ≫ η U, fun g => ?_, ?_,
    (Separable.isSeparability_map U (isSeparability_regularSep k G)).2.2, ?_⟩
  · have h := congrArg U.map (regularSep_translation k G g)
    change (U.map (regularSep k G) ≫ δ U _ _) ≫ U.obj _ ◁ U.map _ ≫ μ U _ _ ≫ U.map _ = _
    rw [Category.assoc, δ_natural_right_assoc, δ_μ_assoc, ← U.map_comp, ← U.map_comp]
    refine h.trans ?_
    split_ifs
    · exact U.map_id _
    · exact U.map_zero _ _
  · refine ((U.map_sum _ _).symm.trans
      (congrArg U.map (sum_regularAlgebraTranslation k G))).trans ?_
    change _ = (U.map _ ≫ η U) ≫ ε U ≫ U.map _
    rw [Category.assoc, η_ε_assoc, U.map_comp]
  · change (ε U ≫ U.map _) ≫ U.map _ ≫ η U = _
    rw [Category.assoc, ← U.map_comp_assoc, one_regularSum, U.map_nsmul]
    simp

/-- The morphism `a ⊗ x ↦ a (i x)` from a free module is linear. -/
theorem smul_whiskerLeft_smul {A X M : D} [MonObj A] [ModObj A M] (i : X ⟶ M) :
    ((α_ A A X).inv ≫ MonObj.mul ▷ X) ≫ A ◁ i ≫ ModObj.smul (M := A) (X := M) =
      A ◁ (A ◁ i ≫ ModObj.smul (M := A) (X := M)) ≫ ModObj.smul (M := A) (X := M) := by
  rw [MonoidalCategory.whiskerLeft_comp_assoc, ModObj.mul_smul_self_flip M,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, Category.assoc]

variable [Finite G] {Φ : CentralFunctor (Rep.FinDim k G) D} [IsIdempotentComplete D]

/-- The isomorphism `u_g` of an equivariant module, as an endomorphism of the underlying object. -/
def moduleShift (M : Equivariant Φ.deEquivAction) (g : G) : M.obj.X ⟶ M.obj.X :=
  (M.u g).hom.hom

/-- The isomorphism `u_g` takes `a m` to the product of the translate of `a` and `u_g m`. -/
theorem smul_moduleShift (M : Equivariant Φ.deEquivAction) (g : G) :
    ModObj.smul (M := Φ.regularAlgebra.X) (X := M.obj.X) ≫ moduleShift M g =
      ((regularTranslationAut Φ g).hom ⊗ₘ moduleShift M g) ≫
        ModObj.smul (M := Φ.regularAlgebra.X) := by
  have h : ((regularTranslationAut Φ g).inv ▷ M.obj.X ≫ ModObj.smul (M := Φ.regularAlgebra.X)) ≫
      moduleShift M g = Φ.regularAlgebra.X ◁ moduleShift M g ≫
        ModObj.smul (M := Φ.regularAlgebra.X) :=
    (M.u g).hom.isModHom.smul_hom
  rw [MonoidalCategory.tensorHom_def, Category.assoc, ← h, Category.assoc,
    hom_inv_whiskerRight_assoc]

/-- The isomorphisms `u_g` are an action of `G` on the underlying object. -/
theorem moduleShift_comp (M : Equivariant Φ.deEquivAction) (g h : G) :
    moduleShift M h ≫ moduleShift M g = moduleShift M (g * h) :=
  (congrArg Mod.Hom.hom (M.comm g h)).trans (Category.id_comp _)

/-- The isomorphism `u_1` is the identity. -/
theorem moduleShift_one (M : Equivariant Φ.deEquivAction) : moduleShift M 1 = 𝟙 _ := by
  have h := moduleShift_comp M 1 1
  rw [one_mul] at h
  have : IsIso (moduleShift M 1) := ((Mod.forget _).mapIso (M.u 1)).isIso_hom
  exact (cancel_epi (moduleShift M 1)).1 (h.trans (Category.comp_id _).symm)

/-- The morphism `a ⊗ x ↦ a (i x)` of equivariant modules, for a morphism `i` to the invariants. -/
def freeLift (M : Equivariant Φ.deEquivAction) {X : D} (i : X ⟶ M.obj.X)
    (hi : ∀ g, i ≫ moduleShift M g = i) : (freeEquivariant Φ).obj X ⟶ M :=
  ⟨Mod.Hom.mk' (M := (freeOver Φ).obj X) (N := M.obj)
    (Φ.regularAlgebra.X ◁ i ≫ ModObj.smul (M := Φ.regularAlgebra.X))
    (smul_whiskerLeft_smul (A := Φ.regularAlgebra.X) (M := M.obj.X) i), fun g => Mod.hom_ext _ _ (by
      change (_ ◁ i ≫ ModObj.smul (M := Φ.regularAlgebra.X) (X := M.obj.X)) ≫ moduleShift M g =
        (regularTranslationAut Φ g).hom ▷ X ≫ _ ◁ i ≫ ModObj.smul (M := Φ.regularAlgebra.X)
      rw [Category.assoc, smul_moduleShift, whiskerLeft_comp_tensorHom_assoc, hi,
        MonoidalCategory.tensorHom_def, Category.assoc])⟩

variable [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [(Φ.toFunctor ⋙ Center.forget D).Additive] [NeZero (Nat.card G : k)]

variable (Φ) in
/-- Every equivariant module over the functions on `G` is free. -/
theorem essSurj_freeEquivariant : (freeEquivariant Φ).toFunctor.EssSurj where
  mem_essImage M := by
    classical
    have := Fintype.ofFinite G
    have hk : (Fintype.card G : k) ≠ 0 := Nat.card_eq_fintype_card (α := G) ▸ NeZero.ne _
    obtain ⟨s, t, h₁, h₂, h₃, -⟩ := exists_regularSep Φ
    obtain ⟨X, i, q, hi, hq, hiv⟩ := exists_invariants (moduleShift_comp M) (inv_mul_cancel₀ hk)
    have h := isIso_act h₁ h₂ h₃ (ModObj.mul_smul_self_flip M.obj.X)
      (ModObj.one_smul_self _ M.obj.X) (smul_moduleShift M) hi hiv hq (moduleShift_one M)
      (inv_ne_zero hk)
    exact ⟨X, ⟨Equivariant.isoMk (modIsoMk (M := (freeOver Φ).obj X) (N := M.obj)
      (@asIso _ _ _ _ _ h) (freeLift M i hiv).1.isModHom.smul_hom) (freeLift M i hiv).2⟩⟩

omit [MonoidalLinear k D] in
variable (Φ) in
/-- The morphisms of free modules that commute with the translations come from `D`. -/
theorem full_freeEquivariant : (freeEquivariant Φ).toFunctor.Full where
  map_surjective {X Y} φ := by
    classical
    have := Fintype.ofFinite G
    have hk : (Fintype.card G : k) ≠ 0 := Nat.card_eq_fintype_card (α := G) ▸ NeZero.ne _
    obtain ⟨s, t, -, h₂, -, -⟩ := exists_regularSep Φ
    obtain ⟨f, hf⟩ := exists_whiskerLeft_eq h₂ hk φ.1.isModHom.smul_hom
      (fun g => congrArg Mod.Hom.hom (φ.2 g))
      fun g => IsMonHom.one_hom (regularTranslationAut Φ g).hom
    exact ⟨f, Equivariant.hom_ext (Mod.hom_ext _ _ hf)⟩

omit [MonoidalLinear k D] in
variable (Φ) in
/-- A morphism is determined by the morphism of free modules. -/
theorem faithful_freeEquivariant : (freeEquivariant Φ).toFunctor.Faithful where
  map_injective {X Y f f'} hf := by
    classical
    have := Fintype.ofFinite G
    have hk : (Fintype.card G : k) ≠ 0 := Nat.card_eq_fintype_card (α := G) ▸ NeZero.ne _
    obtain ⟨s, t, -, -, -, h⟩ := exists_regularSep Φ
    have h1 : Φ.regularAlgebra.X ◁ f = Φ.regularAlgebra.X ◁ f' := congrArg (fun φ => φ.1.hom) hf
    have h2 := one_whiskerLeft_trace h f
    rw [h1, one_whiskerLeft_trace h f', ← Nat.cast_smul_eq_nsmul k,
      ← Nat.cast_smul_eq_nsmul k] at h2
    exact (smul_right_injective _ hk h2).symm

end Equivalence

end Published5

end
