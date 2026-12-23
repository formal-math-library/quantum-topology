/-
The modular functor which Turaev's construction makes of a modular category.
-/
import Canon.DefectTQFT.Proofs.RT.AnyUniverse.Theory
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Laws

/-!
# The modular functor of a modular category

The simple objects of a modular category are the labels of a modular functor.  Its spaces are
those of the field theory of Reshetikhin and Turaev on the decorated surfaces of labelled marked
surfaces, its glueing isomorphisms come from the handles with an arc on which sits an isomorphism
of the colour of a label with the dual of the colour of the dual label.

## Main definition

* `FarTopology.ConformalBlocks.turaevFunctor`: the functor of a theory, framing vectors and
  isomorphisms of the colours.

## Main results

* `FarTopology.ConformalBlocks.isTuraevModularFunctor_turaevFunctor`: it has the property
  `FarTopology.ConformalBlocks.IsTuraevModularFunctor`.
* `FarTopology.ConformalBlocks.exists_isTuraevModularFunctor_of_isModular`: every modular category
  has such a functor.
-/

open BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory
open TensorCat (tensorWord)
open scoped Manifold

noncomputable section

namespace FarTopology.ConformalBlocks

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : ℂ} {Λ : Type}
  [ModularFunctor.LabelSet Λ] {col : Λ → C} {σ : Λ ≃ TensorCat.SimpleClass C}

section Words

variable (hθ : TensorCat.IsModular ℂ θ) (hσ : ∀ a, Nonempty (col a ≅ (σ a).out))

include hθ hσ

omit [ModularFunctor.LabelSet Λ] in
open Classical in
/-- The morphisms between the colours of two labels are a line or zero. -/
theorem finrank_hom_colour (a b : Λ) :
    Module.finrank ℂ (col a ⟶ col b) = if a = b then 1 else 0 := by
  have := hθ.1.1
  rw [(Linear.homCongr ℂ (hσ a).some (hσ b).some).finrank_eq,
    TensorCat.SimpleClass.finrank_hom_out ℂ (fun X _ f =>
      let ⟨c, hc⟩ := TensorCat.exists_smul_id_eq
        (TensorCat.IsLocallyFinite.bijective_algebraMap_end ℂ X) f
      ⟨c, hc.symm⟩)]
  exact if_congr σ.injective.eq_iff rfl rfl

open Classical in
/-- The invariants of a word of one colour. -/
theorem finrank_unit_colour (hone : Nonempty (col ModularFunctor.LabelSet.one ≅ 𝟙_ C)) (a : Λ) :
    Module.finrank ℂ (𝟙_ C ⟶ tensorWord [col a]) =
      if a = ModularFunctor.LabelSet.one then 1 else 0 := by
  obtain ⟨u⟩ := hone
  exact (Linear.homCongr ℂ u.symm (ρ_ (col a))).finrank_eq.trans
    ((finrank_hom_colour hθ hσ _ a).trans (if_congr eq_comm rfl rfl))

open Classical in
/-- The invariants of a word of two colours. -/
theorem finrank_unit_colour_pair (φ : ∀ a, col a ≅ (col (ModularFunctor.LabelSet.dual a))ᘁ)
    (a b : Λ) :
    Module.finrank ℂ (𝟙_ C ⟶ tensorWord [col a, col b]) =
      if a = ModularFunctor.LabelSet.dual b then 1 else 0 := by
  have := hθ.1.1
  have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := TensorCat.IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  let d := φ (ModularFunctor.LabelSet.dual a)
  rw [ModularFunctor.LabelSet.dual_dual] at d
  let E : ((col a)ᘁ ⊗ 𝟙_ C ⟶ col b) ≃ₗ[ℂ] (𝟙_ C ⟶ col a ⊗ col b) :=
    { tensorLeftHomEquiv (𝟙_ C) (col a) ((col a)ᘁ) (col b) with
      map_add' := fun f g => by
        simp [tensorLeftHomEquiv, MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add]
      map_smul' := fun c f => by
        simp [tensorLeftHomEquiv, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul] }
  refine (Linear.homCongr ℂ (Iso.refl _) (whiskerLeftIso (col a) (ρ_ (col b)))).finrank_eq.trans ?_
  rw [← E.finrank_eq, (Linear.homCongr ℂ (ρ_ _ ≪≫ d.symm) (Iso.refl (col b))).finrank_eq,
    finrank_hom_colour hθ hσ]
  exact if_congr ⟨fun h => by rw [← h, ModularFunctor.LabelSet.dual_dual],
    fun h => by rw [h, ModularFunctor.LabelSet.dual_dual]⟩ rfl rfl

end Words

omit [ModularFunctor.LabelSet Λ] in
/-- The spaces of the standard spheres in the theory of a modular category. -/
theorem nonempty_equiv_tensorWord (hθ : TensorCat.IsModular ℂ θ)
    (hD : D ^ 2 = TensorCat.premodularDim ℂ θ) (Z : DefectTQFT.RTTheory ℂ θ D)
    (δ : ∀ S, SurfaceDecoration S) {n : ℕ} (l : Fin n → Λ) :
    Nonempty (Z.obj (decorationOf δ col (standardLabeled l)) ≃ₗ[ℂ]
      (𝟙_ C ⟶ tensorWord (List.ofFn fun k : Fin n => col (l k.rev)))) := by
  obtain ⟨rigid⟩ := hθ.1.1.rigid
  obtain ⟨a, rfl⟩ := hθ.1.1.abelian
  have := hθ.1.1.monoidalPreadditiveB
  have : MonoidalLinear ℂ C := hθ.1.1.monoidalLinear
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  obtain ⟨_, -⟩ := hθ.2
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  exact Skein.nonempty_readout hθ hD Z.isGraphTQFT δ col l

variable [Finite Λ] (hθ : TensorCat.IsModular ℂ θ) (hD : D ^ 2 = TensorCat.premodularDim ℂ θ)
  (hσ : ∀ a, Nonempty (col a ≅ (σ a).out))
  (hone : Nonempty (col ModularFunctor.LabelSet.one ≅ 𝟙_ C))

/-- **The modular functor of Turaev's construction** for the theory `Z` of a modular category,
framing vectors `δ` of the marked points and isomorphisms `φ` of the colours of the labels with the
duals of the colours of the dual labels. -/
def turaevFunctor (Z : DefectTQFT.RTTheory ℂ θ D) (δ : ∀ S, SurfaceDecoration S)
    (φ : ∀ a, col a ≅ (col (ModularFunctor.LabelSet.dual a))ᘁ) : BordismB.ModularFunctor Λ :=
  (Skein.handleLaws (δ := δ) hθ hD Z.isGraphTQFT σ (fun a => (hσ a).some) φ fun _ =>
    DefectTQFT.RT.finite_obj_of_isModular hθ hD Z _).modularFunctor
      (Skein.finrank_sphere_one _ (nonempty_equiv_tensorWord hθ hD Z δ)
        (finrank_unit_colour hθ hσ hone))
      (Skein.finrank_sphere_two _ (nonempty_equiv_tensorWord hθ hD Z δ)
        (finrank_unit_colour_pair hθ hσ φ))

/-- **The functor of Turaev's construction has the property**
`FarTopology.ConformalBlocks.IsTuraevModularFunctor`. -/
theorem isTuraevModularFunctor_turaevFunctor (Z : DefectTQFT.RTTheory ℂ θ D)
    (δ : ∀ S, SurfaceDecoration S) (φ : ∀ a, col a ≅ (col (ModularFunctor.LabelSet.dual a))ᘁ) :
    IsTuraevModularFunctor θ D col (turaevFunctor hθ hD hσ hone Z δ φ) :=
  HandleLaws.isTuraevModularFunctor _ _ Z.isGraphTQFT _

include hθ hD hσ hone in
/-- **A modular category has a modular functor of Turaev's construction**, whose labels are its
simple objects, the unit being that of the label `0` and duals those of dual labels. -/
theorem exists_isTuraevModularFunctor_of_isModular
    (hdual : ∀ a, Nonempty (col a ≅ (col (ModularFunctor.LabelSet.dual a))ᘁ)) :
    ∃ V : BordismB.ModularFunctor Λ, IsTuraevModularFunctor θ D col V := by
  obtain ⟨Z, -⟩ := DefectTQFT.RT.exists_rtTheory_of_isModular hθ hD
  have hray : ∀ (S : MarkedSurface) (p : S.points),
      Nonempty {v : TangentSpace (𝓡 2) (p : S.surface.carrier) //
        ∃ h : v ≠ 0, rayOfNeZero ℝ v h = S.ray p} := fun S p => by
    induction S.ray p using Module.Ray.ind with
    | h v hv => exact ⟨⟨v, hv, rfl⟩⟩
  exact ⟨_, isTuraevModularFunctor_turaevFunctor hθ hD hσ hone Z (fun S p => (hray S p).some)
    fun a => (hdual a).some⟩

end FarTopology.ConformalBlocks

end
