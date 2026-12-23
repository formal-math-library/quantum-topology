import Canon.TensorCat.LocalModule.Braided

/-!
# The universal property of the braided category of local modules

Let `A` be a commutative algebra in a braided monoidal category `C` with coequalizers preserved by
the tensor product, and let `D` be a braided monoidal category with a functor `G` to the local
modules over `A`.  If the functor `D ⥤ C` of underlying objects is lax braided, the comparison map
of the unit objects being the unit of `A` and those of the tensor products being coequalizers of
the two actions of `A`, then `G` is a braided monoidal functor to `LocalMod.braidedMonoidal A`, in
exactly one way.  With `D` the local modules themselves, in any such braided structure, this says
that `LocalMod.braidedMonoidal A` is the only one.
-/

namespace TensorCat

namespace LocalMod

open CategoryTheory MonoidalCategory MonObj BraidedCategory Limits

universe w₂ w₁ v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A]

section Comparison

open Functor.LaxMonoidal

variable {D : Type w₁} [Category.{w₂} D] [MonoidalCategory D]

/-- Let `A` act on the values of a lax monoidal functor `U`.  If the comparison maps do not see on
which factor `A` acts, and that of the unit objects extends to a module map `e` from `A`, then the
right unitor induces the action of `A`. -/
theorem whiskerLeft_comp_μ_rightUnitor (U : D ⥤ C) [U.LaxMonoidal]
    (a : ∀ X, U.obj X ⊗ A ⟶ U.obj X) (e : A ⟶ U.obj (𝟙_ D)) (he : η[A] ≫ e = ε U)
    (hact : μ[A] ≫ e = e ▷ A ≫ a (𝟙_ D)) (X : D)
    (hc : a X ▷ U.obj (𝟙_ D) ≫ Functor.LaxMonoidal.μ U X (𝟙_ D) =
      (α_ (U.obj X) A (U.obj (𝟙_ D))).hom ≫
        U.obj X ◁ ((β_ A (U.obj (𝟙_ D))).hom ≫ a (𝟙_ D)) ≫ Functor.LaxMonoidal.μ U X (𝟙_ D)) :
    U.obj X ◁ e ≫ Functor.LaxMonoidal.μ U X (𝟙_ D) ≫ U.map (ρ_ X).hom = a X := by
  have h2 : A ◁ ε U ≫ (β_ A (U.obj (𝟙_ D))).hom ≫ a (𝟙_ D) = (ρ_ A).hom ≫ e := by
    rw [← he, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      braiding_naturality_right_assoc, ← hact,
      braiding_naturality_right_assoc, MonObj.one_mul_assoc, braiding_leftUnitor_assoc]
  have h3 := congrArg (fun t => (U.obj X ⊗ A) ◁ ε U ≫ t ≫ U.map (ρ_ X).hom) hc
  simp only [Category.assoc] at h3
  rw [whisker_exchange_assoc, ← Functor.LaxMonoidal.right_unitality, rightUnitor_naturality,
    tensor_whiskerLeft_assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, h2,
    whiskerLeft_comp, Category.assoc, ← rightUnitor_tensor_hom_assoc] at h3
  exact ((cancel_epi _).1 h3).symm

/-- Let `A` act on the values of a lax braided functor `U`.  If the comparison maps do not see on
which factor `A` acts, and that of the unit objects extends to a module map `e` from `A`, then the
left unitor induces the braiding followed by the action of `A`. -/
theorem whiskerRight_comp_μ_leftUnitor [BraidedCategory D] (U : D ⥤ C) [U.LaxBraided]
    (a : ∀ X, U.obj X ⊗ A ⟶ U.obj X) (e : A ⟶ U.obj (𝟙_ D)) (he : η[A] ≫ e = ε U)
    (hact : μ[A] ≫ e = e ▷ A ≫ a (𝟙_ D)) (X : D)
    (hc : a X ▷ U.obj (𝟙_ D) ≫ Functor.LaxMonoidal.μ U X (𝟙_ D) =
      (α_ (U.obj X) A (U.obj (𝟙_ D))).hom ≫
        U.obj X ◁ ((β_ A (U.obj (𝟙_ D))).hom ≫ a (𝟙_ D)) ≫ Functor.LaxMonoidal.μ U X (𝟙_ D)) :
    e ▷ U.obj X ≫ Functor.LaxMonoidal.μ U (𝟙_ D) X ≫ U.map (λ_ X).hom =
      (β_ A (U.obj X)).hom ≫ a X := by
  rw [← whiskerLeft_comp_μ_rightUnitor U a e he hact X hc, ← braiding_naturality_left_assoc,
    ← braiding_rightUnitor, U.map_comp, Functor.LaxBraided.braided_assoc]

/-- Let `A` act on the values of a lax monoidal functor `U`.  If the comparison maps do not see on
which factor `A` acts, and that of the unit objects extends to a module map `e` from `A`, then `A`
acts on the value at a tensor product through the second factor. -/
theorem μ_whiskerRight_comp_act (U : D ⥤ C) [U.LaxMonoidal]
    (a : ∀ X, U.obj X ⊗ A ⟶ U.obj X) (e : A ⟶ U.obj (𝟙_ D)) (he : η[A] ≫ e = ε U)
    (hact : μ[A] ≫ e = e ▷ A ≫ a (𝟙_ D))
    (hc : ∀ X Y, a X ▷ U.obj Y ≫ Functor.LaxMonoidal.μ U X Y =
      (α_ (U.obj X) A (U.obj Y)).hom ≫ U.obj X ◁ ((β_ A (U.obj Y)).hom ≫ a Y) ≫
        Functor.LaxMonoidal.μ U X Y)
    (X Y : D) :
    Functor.LaxMonoidal.μ U X Y ▷ A ≫ a (X ⊗ Y) =
      (α_ (U.obj X) (U.obj Y) A).hom ≫ U.obj X ◁ a Y ≫ Functor.LaxMonoidal.μ U X Y := by
  rw [← whiskerLeft_comp_μ_rightUnitor U a e he hact (X ⊗ Y) (hc _ _),
    ← whiskerLeft_comp_μ_rightUnitor U a e he hact Y (hc _ _), ← whisker_exchange_assoc,
    rightUnitor_tensor_hom, U.map_comp, associativity_assoc, tensor_whiskerLeft_assoc,
    Iso.inv_hom_id_assoc, ← μ_natural_right]
  simp only [whiskerLeft_comp, Category.assoc]

end Comparison

variable [IsCommMonObj A]

/-- A morphism of local modules out of `A` is determined by its value at the unit of `A`. -/
theorem hom_ext_unit {N : LocalMod A} {f g : unit A ⟶ N} (h : η[A] ≫ f.1 = η[A] ≫ g.1) :
    f = g := by
  have key : ∀ k : A ⟶ N.X, μ[A] ≫ k = k ▷ A ≫ N.act →
      k = (λ_ A).inv ≫ (η[A] ≫ k) ▷ A ≫ N.act := fun k hk => by
    rw [comp_whiskerRight, Category.assoc, ← hk, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]
  exact hom_ext ((key f.1 f.2).trans ((congrArg (fun t => (λ_ A).inv ≫ t ▷ A ≫ N.act) h).trans
    (key g.1 g.2).symm))

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- A local module `K` is the tensor product `M ⊗_A N` as soon as a morphism `M ⊗ N ⟶ K` is a
coequalizer of the two actions and `A` acts on `K` through `N`. -/
theorem exists_iso_tensor {M N K : LocalMod A} (m : M.X ⊗ N.X ⟶ K.X)
    (hc : M.act ▷ N.X ≫ m = ((α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act)) ≫ m)
    (hu : Nonempty (IsColimit (Cofork.ofπ m hc)))
    (hm : m ▷ A ≫ K.act = (α_ M.X N.X A).hom ≫ M.X ◁ N.act ≫ m) :
    ∃ f : M ⊗ N ≅ K, tensorπ M N ≫ f.hom.1 = m := by
  obtain ⟨hu⟩ := hu
  have hc' := hc.trans (Category.assoc _ _ _)
  obtain ⟨g, hg⟩ : ∃ g : K.X ⟶ (M ⊗ N).X, m ≫ g = tensorπ M N :=
    ⟨_, (Cofork.IsColimit.desc' hu (tensorπ M N)
      ((tensorπ_condition _ _).trans (Category.assoc _ _ _).symm)).2⟩
  have hf := tensorπ_desc m hc'
  refine ⟨isoMk ⟨tensorDesc m hc', g, ?_, Cofork.IsColimit.hom_ext hu ?_⟩ ?_, hf⟩
  · rw [← cancel_epi (tensorπ M N), reassoc_of% hf, hg, Category.comp_id]
  · change m ≫ g ≫ tensorDesc m hc' = m ≫ 𝟙 _
    rw [reassoc_of% hg, hf, Category.comp_id]
  · change (M ⊗ N).act ≫ tensorDesc m hc' = tensorDesc m hc' ▷ A ≫ K.act
    rw [← cancel_epi (tensorπ M N ▷ A), tensorπ_act_assoc, hf, ← comp_whiskerRight_assoc, hf, hm]

variable {D : Type w₁} [Category.{w₂} D] [MonoidalCategory D] [BraidedCategory D]

/-- `TensorCat.LocalMod.braidedMonoidal` is the braided monoidal category of local modules over
`A` whose tensor product is the coequalizer of the two actions of `A` and whose braiding is induced
by that of the ambient category, and it is determined by this: let `G` be a functor from a braided
monoidal category `D` to local modules such that the functor of underlying objects is lax braided,
with the unit of `A` as comparison map of the unit objects and with coequalizers of the two actions
as comparison maps `G X ⊗ G Y ⟶ G (X ⊗ Y)`; then `G` is a braided monoidal functor in exactly one
way that gives back these comparison maps. -/
theorem existsUnique_braided_comp_forget (G : D ⥤ LocalMod A) (h : (G ⋙ forget A).LaxBraided)
    (e : unit A ≅ G.obj (𝟙_ D)) (he : η[A] ≫ e.hom.1 = Functor.LaxMonoidal.ε (G ⋙ forget A))
    (hc : ∀ X Y, (G.obj X).act ▷ (G.obj Y).X ≫ Functor.LaxMonoidal.μ (G ⋙ forget A) X Y =
      ((α_ (G.obj X).X A (G.obj Y).X).hom ≫
        (G.obj X).X ◁ ((β_ A (G.obj Y).X).hom ≫ (G.obj Y).act)) ≫
          Functor.LaxMonoidal.μ (G ⋙ forget A) X Y)
    (hu : ∀ X Y, Nonempty (IsColimit (Cofork.ofπ _ (hc X Y)))) :
    ∃! b : @Functor.Braided D _ _ _ (LocalMod A) _ (braidedMonoidal A).1 (braidedMonoidal A).2 G,
      @Functor.LaxMonoidal.comp D _ _ (LocalMod A) _ (braidedMonoidal A).1 C _ _ G (forget A)
        b.toLaxMonoidal inferInstance = h.toLaxMonoidal := by
  have hc' := fun X Y => (hc X Y).trans (Category.assoc _ _ _)
  have hf : ∀ X Y, ∃ f : G.obj X ⊗ G.obj Y ≅ G.obj (X ⊗ Y),
      tensorπ (G.obj X) (G.obj Y) ≫ f.hom.1 = Functor.LaxMonoidal.μ (G ⋙ forget A) X Y :=
    fun X Y => exists_iso_tensor (M := G.obj X) (N := G.obj Y) (K := G.obj (X ⊗ Y)) _
      (hc X Y) (hu X Y) (μ_whiskerRight_comp_act (G ⋙ forget A) (fun X => (G.obj X).act)
        e.hom.1 he e.hom.2 hc' X Y)
  choose f hf using hf
  let c : G.CoreMonoidal :=
    { εIso := e
      μIso := f
      μIso_hom_natural_left := fun {X Y} g Z => hom_ext (by
        rw [← cancel_epi (tensorπ (G.obj X) (G.obj Z)), comp_val, comp_val,
          tensorπ_whiskerRight_assoc, hf, reassoc_of% hf]
        exact Functor.LaxMonoidal.μ_natural_left (G ⋙ forget A) g Z)
      μIso_hom_natural_right := fun {X Y} Z g => hom_ext (by
        rw [← cancel_epi (tensorπ (G.obj Z) (G.obj X)), comp_val, comp_val,
          tensorπ_whiskerLeft_assoc, hf, reassoc_of% hf]
        exact Functor.LaxMonoidal.μ_natural_right (G ⋙ forget A) Z g)
      associativity := fun X Y Z => hom_ext (by
        rw [← cancel_epi (tensorπ (G.obj X ⊗ G.obj Y) (G.obj Z)),
          ← cancel_epi (tensorπ (G.obj X) (G.obj Y) ▷ (G.obj Z).X)]
        simp only [comp_val]
        rw [tensorπ_associator_assoc, tensorπ_whiskerRight_assoc, ← comp_whiskerRight_assoc, hf,
          reassoc_of% hf, tensorπ_whiskerLeft_assoc, ← whiskerLeft_comp_assoc, hf, hf]
        exact Functor.LaxMonoidal.associativity (G ⋙ forget A) X Y Z)
      left_unitality := fun X => hom_ext (by
        rw [← cancel_epi (tensorπ (𝟙_ (LocalMod A)) (G.obj X)), tensorπ_leftUnitor]
        simp only [comp_val]
        rw [tensorπ_whiskerRight_assoc, reassoc_of% hf]
        exact (whiskerRight_comp_μ_leftUnitor (G ⋙ forget A) (fun X => (G.obj X).act) e.hom.1 he
          e.hom.2 X (hc' X (𝟙_ D))).symm)
      right_unitality := fun X => hom_ext (by
        rw [← cancel_epi (tensorπ (G.obj X) (𝟙_ (LocalMod A))), tensorπ_rightUnitor]
        simp only [comp_val]
        rw [tensorπ_whiskerLeft_assoc, reassoc_of% hf]
        exact (whiskerLeft_comp_μ_rightUnitor (G ⋙ forget A) (fun X => (G.obj X).act) e.hom.1 he
          e.hom.2 X (hc' X (𝟙_ D))).symm) }
  let b : G.Braided := { c.toMonoidal with
    braided := fun X Y => hom_ext (by
      rw [← cancel_epi (tensorπ (G.obj X) (G.obj Y)), comp_val, comp_val]
      refine ((reassoc_of% (hf X Y)) _).trans ((h.braided X Y).trans ?_)
      refine Eq.trans ?_ ((reassoc_of% (tensorπ_braiding (G.obj X) (G.obj Y))) _).symm
      exact congrArg _ (hf Y X).symm) }
  refine ⟨b, Functor.LaxMonoidal.ext he (funext₂ hf), fun b' hb' => ?_⟩
  refine Functor.Braided.toMonoidal_injective G (Functor.Monoidal.toLaxMonoidal_injective G
    (Functor.LaxMonoidal.ext (hom_ext_unit ?_) (funext₂ fun X Y => hom_ext ?_)))
  · exact (congrArg (fun i => i.ε) hb').trans he.symm
  · rw [← cancel_epi (tensorπ (G.obj X) (G.obj Y))]
    exact (congrArg (fun i => i.μ X Y) hb').trans (hf X Y).symm

end LocalMod

end TensorCat
