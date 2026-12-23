/-
Conjugation coends exist in finite tensor categories.
-/
import Canon.Lemmas.Center.ConjCoend
import Canon.Lemmas.TensorCat.FiniteCoend.Generator

/-!
# Conjugation coends in finite tensor categories

In a finite linear abelian category with duals every object `V` has a conjugation coend. For a
projective generator `G` it is the cokernel of the differences of the two actions of the
endomorphisms of `G` on `Gᘁ ⊗ V ⊗ G`. Semisimplicity is not needed.

* `TensorCat.nonempty_conjCoend`: the statement.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory FurtherNotions

universe w v u

namespace TensorCat

namespace FiniteConjCoend

section Transpose

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {G : C} [HasRightDual G]

/-- An endomorphism of `G` after a morphism to `G ⊗ W` is its dual before the transpose. -/
theorem tensorLeftHomEquiv_symm_comp_whiskerRight {X W : C} (x : X ⟶ G ⊗ W) (r : G ⟶ G) :
    (tensorLeftHomEquiv X G Gᘁ W).symm (x ≫ r ▷ W) =
      rᘁ ▷ X ≫ (tensorLeftHomEquiv X G Gᘁ W).symm x := by
  calc
    _ = Gᘁ ◁ x ⊗≫ (Gᘁ ◁ r ≫ ε_ G Gᘁ) ▷ W ⊗≫ 𝟙 _ := by
      dsimp [tensorLeftHomEquiv]; monoidal
    _ = (Gᘁ ◁ x ≫ rᘁ ▷ (G ⊗ W)) ⊗≫ ε_ G Gᘁ ▷ W ⊗≫ 𝟙 _ := by
      rw [← rightAdjointMate_comp_evaluation]; monoidal
    _ = _ := by
      rw [whisker_exchange]; dsimp [tensorLeftHomEquiv]; monoidal

/-- Transposes and tensor products on the right. -/
theorem tensorLeftHomEquiv_whiskerRight_comp {X T A W : C} (p : Gᘁ ⊗ X ⟶ T) (g : T ⊗ A ⟶ W) :
    tensorLeftHomEquiv X G Gᘁ T p ▷ A ≫ (α_ G T A).hom ≫ G ◁ g =
      tensorLeftHomEquiv (X ⊗ A) G Gᘁ W ((α_ Gᘁ X A).inv ≫ p ▷ A ≫ g) := by
  dsimp [tensorLeftHomEquiv]
  monoidal

end Transpose

section Abelian

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] {G V T : C}

omit [Abelian C] [MonoidalPreadditive C] in
/-- Tensoring with a fixed object on the right is right exact. -/
theorem preservesFiniteColimits_tensorRight (A : C) : PreservesFiniteColimits (tensorRight A) :=
  have := (tensorRightAdjunction A Aᘁ).leftAdjoint_preservesColimits
  inferInstance

omit [Abelian C] [MonoidalPreadditive C] in
/-- The functor `Z ↦ (V ⊗ Z) ⊗ A` is right exact. -/
theorem preservesFiniteColimits_tensorLeft_comp_tensorRight (V A : C) :
    PreservesFiniteColimits (tensorLeft V ⋙ tensorRight A) :=
  have := (tensorLeftAdjunction (ᘁV : C) V).leftAdjoint_preservesColimits
  have := preservesFiniteColimits_tensorRight A
  comp_preservesFiniteColimits _ _

/-- The differences of the two actions of the endomorphisms `b j` of `G` on `Gᘁ ⊗ V ⊗ G`. -/
noncomputable def conjDiff (V : C) {n : ℕ} (b : Fin n → (G ⟶ G)) :
    (⨁ fun _ : Fin n => Gᘁ ⊗ V ⊗ G) ⟶ Gᘁ ⊗ V ⊗ G :=
  biproduct.desc fun j => (b j)ᘁ ▷ (V ⊗ G) - Gᘁ ◁ V ◁ b j

/-- A morphism out of `Gᘁ ⊗ V ⊗ G` that does not tell the two actions apart is a member of a
natural family `V ⊗ Z ⟶ Z ⊗ T`. -/
theorem exists_natTrans_of_conjDiff (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]
    [Projective G] (hG : Covers G) {n : ℕ} {b : Fin n → (G ⟶ G)}
    (hb : ⊤ ≤ Submodule.span k (Set.range b)) (p : Gᘁ ⊗ V ⊗ G ⟶ T) (hp : conjDiff V b ≫ p = 0) :
    ∃ α : tensorLeft V ⟶ tensorRight T, α.app G = tensorLeftHomEquiv (V ⊗ G) G Gᘁ T p := by
  have := (tensorLeftAdjunction (ᘁV : C) V).leftAdjoint_preservesColimits
  refine hG.exists_natTrans _ _ _ fun r => ?_
  change V ◁ r ≫ tensorLeftHomEquiv _ G Gᘁ T p = tensorLeftHomEquiv _ G Gᘁ T p ≫ r ▷ T
  induction hb (Submodule.mem_top (x := r)) using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨j, rfl⟩ := hr
    have h := congrArg (biproduct.ι (fun _ => Gᘁ ⊗ V ⊗ G) j ≫ ·) hp
    simp only [conjDiff, biproduct.ι_desc_assoc, Preadditive.sub_comp, comp_zero, sub_eq_zero] at h
    rw [← (tensorLeftHomEquiv _ G Gᘁ T).symm.injective.eq_iff, tensorLeftHomEquiv_symm_naturality,
      tensorLeftHomEquiv_symm_comp_whiskerRight, Equiv.symm_apply_apply, h]
  | zero => simp
  | add r s _ _ hr hs => simp [Preadditive.add_comp, Preadditive.comp_add, hr, hs]
  | smul c r _ hr => simp [hr]

/-- With the abelian structure given, every object has a conjugation coend. -/
theorem nonempty_of_abelian (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]
    [IsFiniteAbelian k C] (V : C) : Nonempty (ConjCoend V) := by
  obtain ⟨G, _, hG⟩ := exists_projective_covers (C := C) k
  have := IsLocallyFinite.finite_hom (k := k) G G
  let b := Module.finBasis k (G ⟶ G)
  let p := cokernel.π (conjDiff V b)
  obtain ⟨u, hu⟩ := exists_natTrans_of_conjDiff k hG b.span_eq.ge p (cokernel.condition _)
  -- the universal family at the generator, after a morphism out of the cokernel
  have hmem : ∀ {A W : C} (g : cokernel (conjDiff V b) ⊗ A ⟶ W),
      u.app G ▷ A ≫ (α_ G _ A).hom ≫ G ◁ g =
        tensorLeftHomEquiv _ G Gᘁ W ((α_ Gᘁ (V ⊗ G) A).inv ≫ p ▷ A ≫ g) := fun g => by
    rw [hu]
    exact tensorLeftHomEquiv_whiskerRight_comp p g
  have hn : ∀ {Z Z' : C} (f : Z ⟶ Z'), V ◁ f ≫ u.app Z' = u.app Z ≫ f ▷ _ := fun f =>
    u.naturality f
  refine ⟨⟨cokernel (conjDiff V b), u.app, hn, fun {A W} g g' h => ?_, fun {A W} ν hν => ?_⟩⟩
  · have := preservesFiniteColimits_tensorRight A
    have h' := h G
    rw [hmem, hmem, Equiv.apply_eq_iff_eq, cancel_epi] at h'
    have : Epi (p ▷ A) := (tensorRight A).map_epi p
    exact (cancel_epi _).1 h'
  · have := preservesFiniteColimits_tensorRight A
    have := preservesFiniteColimits_tensorLeft_comp_tensorRight V A
    let h : Gᘁ ⊗ (V ⊗ G) ⊗ A ⟶ W := (tensorLeftHomEquiv _ G Gᘁ W).symm (ν G)
    have hz : conjDiff V b ▷ A ≫ (α_ Gᘁ (V ⊗ G) A).hom ≫ h = 0 := by
      rw [conjDiff, biproduct.desc_eq, sum_whiskerRight, Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : Gᘁ ◁ (V ◁ b j) ▷ A ≫ h = (b j)ᘁ ▷ ((V ⊗ G) ⊗ A) ≫ h := by
        rw [← tensorLeftHomEquiv_symm_naturality, hν, tensorLeftHomEquiv_symm_comp_whiskerRight]
      have hs : ((b j)ᘁ ▷ (V ⊗ G) - Gᘁ ◁ V ◁ b j) ▷ A =
          (b j)ᘁ ▷ (V ⊗ G) ▷ A - (Gᘁ ◁ V ◁ b j) ▷ A := (tensorRight A).map_sub
      rw [comp_whiskerRight, Category.assoc, hs, Preadditive.sub_comp,
        associator_naturality_left_assoc, associator_naturality_middle_assoc, hj, sub_self,
        comp_zero]
    obtain ⟨g, hg⟩ : ∃ g : cokernel (conjDiff V b) ⊗ A ⟶ W,
        p ▷ A ≫ g = (α_ Gᘁ (V ⊗ G) A).hom ≫ h :=
      ⟨_, (CokernelCofork.IsColimit.desc' (CokernelCofork.mapIsColimit _
        (cokernelIsCokernel (conjDiff V b)) (tensorRight A)) _ hz).2⟩
    refine ⟨g, fun Z => hG.map_ext (tensorLeft V ⋙ tensorRight A) fun s => ?_⟩
    change (V ◁ s) ▷ A ≫ u.app Z ▷ A ≫ (α_ Z _ A).hom ≫ Z ◁ g = (V ◁ s) ▷ A ≫ ν Z
    rw [← comp_whiskerRight_assoc, hn, comp_whiskerRight_assoc, associator_naturality_left_assoc,
      ← whisker_exchange, hν, ← Category.assoc (α_ _ _ _).hom, ← Category.assoc, hmem, hg,
      Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]

end Abelian

end FiniteConjCoend

/-- **Conjugation coends exist** in a finite linear abelian category with duals. -/
theorem nonempty_conjCoend (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [IsFiniteAbelian k C] (V : C) : Nonempty (ConjCoend V) := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  exact FiniteConjCoend.nonempty_of_abelian k V

end TensorCat
