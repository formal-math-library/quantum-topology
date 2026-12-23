/-
The grading of a de-equivariantization.
-/
import Canon.CategoryTheory.Monoidal.ModLinear
import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.ModEquivalence
import Canon.Lemmas.TensorCat.Gauging.GradeProj
import Canon.Lemmas.TensorCat.Gauging.ModuleAction
import Canon.TensorCat.Graded
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The grading of the modules over a Galois algebra

Let `T` be a central functor from the representations of a finite group `G` given by the braiding
of `D`, with a splitting of `A ⊗ A` for the translations of its algebra `A`.  A module has degree
`g` when it is twisted by the translation by `g⁻¹`.  The idempotents of the splitting cut every
module into homogeneous ones, and with a relative tensor product the degrees multiply: this is
the grading of the de-equivariantization.

## Main definitions

* `TensorCat.Gauging.translationEnd T g`: the endomorphism of `A` that twists degree `g`.
* `TensorCat.Gauging.moduleProj`: the idempotent of degree `g` on a module.
* `TensorCat.Gauging.exists_moduleGrading`: the grading.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj Limits

universe v₁ u₁ u

namespace TensorCat.Gauging

variable {k : Type u} [Field k] {G : Type u} [Group G]

/-- The endomorphism of the algebra by which the modules of degree `g` are twisted: right
translation by `g⁻¹`. -/
noncomputable def translationEnd [Finite G] {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
    (T : CentralFunctor (Rep.FinDim k G) D) (g : G) :
    T.regularAlgebra.X ⟶ T.regularAlgebra.X :=
  (T.regularTranslation g⁻¹).hom

section

variable [Finite G] {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  (T : CentralFunctor (Rep.FinDim k G) D)

/-- The translation by `g` and then that by `h` is that by `g * h`. -/
theorem translationEnd_comp (g h : G) :
    translationEnd T g ≫ translationEnd T h = translationEnd T (g * h) := by
  have e : T.regularTranslation g⁻¹ ≫ T.regularTranslation h⁻¹ =
      T.regularTranslation (g * h)⁻¹ := by
    rw [mul_inv_rev]
    exact ((T.toFunctor ⋙ Center.forget D).mapMon.map_comp _ _).symm.trans
      (congrArg _ (Rep.FinDim.regularAlgebraTranslation_comp k G g⁻¹ h⁻¹))
  exact congrArg Mon.Hom.hom e

/-- The translation by the unit element is the identity. -/
theorem translationEnd_one : translationEnd T 1 = 𝟙 T.regularAlgebra.X := by
  have e : T.regularTranslation (1 : G)⁻¹ = 𝟙 T.regularAlgebra := by
    rw [inv_one]
    refine (congrArg ((T.toFunctor ⋙ Center.forget D).mapMon.map ·)
      (Rep.FinDim.regularAlgebraTranslation_one k G)).trans ?_
    exact CategoryTheory.Functor.map_id _ _
  exact congrArg Mon.Hom.hom e

end

variable [Fintype G] [DecidableEq G] {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  [BraidedCategory D] [Preadditive D]
  {T : CentralFunctor (Rep.FinDim k G) D}
  (hβ : ∀ X : D, T.regularBraiding X = β_ T.regularAlgebra.X X)
  [IsCommMonObj T.regularAlgebra.X]
  (hA : Pivotal.monodromy T.regularAlgebra.X T.regularAlgebra.X =
    𝟙 (T.regularAlgebra.X ⊗ T.regularAlgebra.X))
  (S : GaloisSplitting (translationEnd T))

/-- The idempotent of degree `g` on a module. -/
noncomputable def moduleProj (M : Mod D T.regularAlgebra.X) (g : G) : M ⟶ M :=
  Mod.Hom.mk' (S.gradeProj (T.regularRightAction M) g)
    (smul_comp_of_regularRightAction hβ _
      (S.act_gradeProj hA (isRightAction_regularRightAction hβ M) g))

/-- The idempotents commute with morphisms of modules. -/
theorem moduleProj_naturality {M N : Mod D T.regularAlgebra.X} (f : M ⟶ N) (g : G) :
    moduleProj hβ hA S M g ≫ f = f ≫ moduleProj hβ hA S N g :=
  Mod.hom_ext _ _ (S.gradeProj_naturality (regularRightAction_naturality hβ f) g)

variable [MonoidalPreadditive D]

/-- The idempotents of two degrees are orthogonal. -/
theorem moduleProj_comp (M : Mod D T.regularAlgebra.X) (g h : G) :
    moduleProj hβ hA S M g ≫ moduleProj hβ hA S M h =
      if g = h then moduleProj hβ hA S M g else 0 := by
  refine Mod.hom_ext _ _ ?_
  change S.gradeProj _ g ≫ S.gradeProj _ h = _
  rw [S.gradeProj_comp hA (isRightAction_regularRightAction hβ M)]
  split_ifs <;> rfl

/-- The idempotents sum to the identity. -/
theorem sum_moduleProj (M : Mod D T.regularAlgebra.X) :
    ∑ g : G, moduleProj hβ hA S M g = 𝟙 M := by
  refine (Mod.forget (D := D) T.regularAlgebra.X).map_injective ?_
  rw [Functor.map_sum]
  exact S.sum_gradeProj hA (isRightAction_regularRightAction hβ M)

include hβ hA S in
/-- A module is twisted by the translation of `g` exactly when its idempotent of degree `g` is
the identity. -/
theorem isTwisted_iff_moduleProj (M : Mod D T.regularAlgebra.X) (g : G) :
    IsTwisted (translationEnd T g) (T.regularRightAction M) ↔
      moduleProj hβ hA S M g = 𝟙 M := by
  rw [S.isTwisted_iff hA (isRightAction_regularRightAction hβ M)]
  exact ⟨fun h => Mod.hom_ext _ _ h, fun h => congrArg Mod.Hom.hom h⟩

include hβ hA S in
/-- The summands of a splitting of a module along its idempotents are homogeneous, and they
make a direct sum. -/
theorem exists_homogeneous_decomposition [IsIdempotentComplete D]
    (M : Mod D T.regularAlgebra.X) :
    ∃ (n : ℕ) (g : Fin n → G) (Y : Fin n → Mod D T.regularAlgebra.X) (b : Bicone Y),
      (∀ i, IsTwisted (translationEnd T (g i)) (T.regularRightAction (Y i))) ∧
        Nonempty b.IsBilimit ∧ Nonempty (M ≅ b.pt) := by
  have := Mod.isIdempotentComplete_of (D := D) T.regularAlgebra.X
  let e : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  have hidem : ∀ g : G, moduleProj hβ hA S M g ≫ moduleProj hβ hA S M g =
      moduleProj hβ hA S M g := fun g => by rw [moduleProj_comp, if_pos rfl]
  choose Y i p hip hpi using fun j : Fin (Fintype.card G) =>
    IsIdempotentComplete.idempotents_split M (moduleProj hβ hA S M (e j)) (hidem (e j))
  have hne : ∀ {j j'}, j ≠ j' → i j ≫ p j' = 0 := fun {j j'} hj => by
    have h : (p j ≫ i j) ≫ (p j' ≫ i j') = 0 := by
      rw [hpi, hpi, moduleProj_comp, if_neg (e.injective.ne hj)]
    calc
      i j ≫ p j' = i j ≫ ((p j ≫ i j) ≫ (p j' ≫ i j')) ≫ p j' := by
        simp only [Category.assoc, hip, Category.comp_id, reassoc_of% (hip j)]
      _ = 0 := by rw [h, zero_comp, comp_zero]
  let b : Bicone Y :=
    { pt := M
      π := p
      ι := i
      ι_π := fun j j' => by
        split_ifs with hj
        · subst hj; simpa using hip j
        · exact hne hj }
  refine ⟨_, e, Y, b, fun j => ?_, ⟨?_⟩, ⟨Iso.refl M⟩⟩
  · have : IsSplitMono (i j) := ⟨⟨p j, hip j⟩⟩
    rw [isTwisted_iff_moduleProj hβ hA S, ← cancel_mono (i j), moduleProj_naturality,
      Category.id_comp, ← hpi, reassoc_of% (hip j)]
  · refine isBilimitOfTotal b ?_
    change ∑ j, p j ≫ i j = 𝟙 M
    simp only [hpi]
    rw [e.sum_comp (fun g => moduleProj hβ hA S M g), sum_moduleProj]

variable [MonoidalCategory (Mod D T.regularAlgebra.X)]
  [(Mod.forget (D := D) T.regularAlgebra.X).LaxMonoidal]

omit [MonoidalPreadditive D] [Preadditive D] [DecidableEq G] [IsCommMonObj T.regularAlgebra.X] in
include hβ in
/-- The degree of a relative tensor product is the product of the degrees. -/
theorem isTwisted_tensor (h : T.IsRelativeTensor inferInstance inferInstance) {g g' : G}
    {M N : Mod D T.regularAlgebra.X}
    (hM : IsTwisted (translationEnd T g) (T.regularRightAction M))
    (hN : IsTwisted (translationEnd T g') (T.regularRightAction N))
    [Epi (proj T M N ▷ T.regularAlgebra.X)] :
    IsTwisted (translationEnd T (g * g')) (T.regularRightAction (M ⊗ N)) := by
  have hπ := proj_regularRightAction hβ h M N
  rw [IsTwisted, ← cancel_epi (proj T M N ▷ T.regularAlgebra.X), monodromyAct,
    ← Category.assoc, Pivotal.monodromy_naturality_left, Category.assoc, hπ,
    monodromyAct_tensor hM hN (isBalanced_proj hβ h M N), translationEnd_comp,
    ← whisker_exchange_assoc, hπ]

omit [MonoidalPreadditive D] [Preadditive D] [DecidableEq G]
  [IsCommMonObj T.regularAlgebra.X] in
include hβ hA in
/-- The regular module has degree one. -/
theorem isTwisted_unit (h : T.IsRelativeTensor inferInstance inferInstance) :
    IsTwisted (translationEnd T 1) (T.regularRightAction (𝟙_ (Mod D T.regularAlgebra.X))) := by
  obtain ⟨u, -⟩ := h.1
  have : IsIso u.hom.hom := inferInstanceAs (IsIso ((Mod.forget (D := D) _).map u.hom))
  have hu := regularRightAction_naturality hβ u.hom
  have hr : monodromyAct (T.regularRightAction (Mod.regular T.regularAlgebra.X)) =
      T.regularRightAction (Mod.regular T.regularAlgebra.X) := by
    rw [monodromyAct]
    exact (congrArg (· ≫ _) hA).trans (Category.id_comp _)
  rw [IsTwisted, translationEnd_one, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    ← cancel_epi (u.hom.hom ▷ T.regularAlgebra.X), ← monodromyAct_naturality hu, hr, hu]

omit [DecidableEq G] [BraidedCategory D] [IsCommMonObj T.regularAlgebra.X] in
/-- The tensor product of a relative tensor product on modules is additive in each variable. -/
theorem monoidalPreadditive_of_isRelativeTensor
    (h : T.IsRelativeTensor inferInstance inferInstance) :
    MonoidalPreadditive (Mod D T.regularAlgebra.X) := by
  have hl : ∀ {M M' : Mod D T.regularAlgebra.X} (f : M ⟶ M') (N : Mod D T.regularAlgebra.X),
      proj T M N ≫ (f ▷ N).hom = f.hom ▷ N.X ≫ proj T M' N := fun f N =>
    (Functor.LaxMonoidal.μ_natural_left (Mod.forget (D := D) T.regularAlgebra.X) f N).symm
  have hr : ∀ (M : Mod D T.regularAlgebra.X) {N N' : Mod D T.regularAlgebra.X} (f : N ⟶ N'),
      proj T M N ≫ (M ◁ f).hom = M.X ◁ f.hom ≫ proj T M N' := fun M _ _ f =>
    (Functor.LaxMonoidal.μ_natural_right (Mod.forget (D := D) T.regularAlgebra.X) M f).symm
  exact
    { whiskerLeft_zero := fun {X Y Z} => Mod.hom_ext _ _ <| proj_hom_ext h _ _ <| by
        rw [hr]; exact (congrArg (· ≫ _) MonoidalPreadditive.whiskerLeft_zero).trans
          (zero_comp.trans comp_zero.symm)
      zero_whiskerRight := fun {X Y Z} => Mod.hom_ext _ _ <| proj_hom_ext h _ _ <| by
        rw [hl]; exact (congrArg (· ≫ _) MonoidalPreadditive.zero_whiskerRight).trans
          (zero_comp.trans comp_zero.symm)
      whiskerLeft_add := fun {X Y Z} f f' => Mod.hom_ext _ _ <| proj_hom_ext h _ _ <| by
        change _ = proj T X Y ≫ ((X ◁ f).hom + (X ◁ f').hom)
        rw [Preadditive.comp_add, hr, hr, hr, ← Preadditive.add_comp, ← MonoidalPreadditive.whiskerLeft_add]
        rfl
      add_whiskerRight := fun {X Y Z} f f' => Mod.hom_ext _ _ <| proj_hom_ext h _ _ <| by
        change _ = proj T Y X ≫ ((f ▷ X).hom + (f' ▷ X).hom)
        rw [Preadditive.comp_add, hl, hl, hl, ← Preadditive.add_comp, ← MonoidalPreadditive.add_whiskerRight]
        rfl }

include hβ hA S in
/-- The modules graded by their degrees. -/
theorem exists_moduleGrading [IsIdempotentComplete D]
    (h : T.IsRelativeTensor inferInstance inferInstance)
    (hepi : ∀ M N : Mod D T.regularAlgebra.X, Epi (proj T M N ▷ T.regularAlgebra.X)) :
    ∃ Γ : Grading G (Mod D T.regularAlgebra.X), ∀ g M,
      Γ.component g M ↔ IsTwisted (translationEnd T g) (T.regularRightAction M) := by
  have hiff := isTwisted_iff_moduleProj hβ hA S
  refine ⟨
    { component := fun g M => IsTwisted (translationEnd T g) (T.regularRightAction M)
      tensor_mem := fun {_ _ M N} hM hN =>
        haveI := hepi M N
        isTwisted_tensor hβ h hM hN
      eq_zero_of_ne := fun {g g'} hg {X Y} hX hY f => ?_
      unit_mem := isTwisted_unit hβ hA h
      exists_decomposition := exists_homogeneous_decomposition hβ hA S
      biproduct_mem := fun g {n Y} b hb hY => ?_
      isClosedUnderIsomorphisms := fun g => ⟨fun {X Y} e hX => ?_⟩
      isClosedUnderKernels := fun g => ⟨?_⟩
      isClosedUnderCokernels := fun g => ⟨?_⟩
      monoidalPreadditive := monoidalPreadditive_of_isRelativeTensor h }, fun g M => Iff.rfl⟩
  · have h1 := (hiff X g).1 hX
    have h2 := (hiff Y g').1 hY
    calc
      f = moduleProj hβ hA S X g ≫ f ≫ moduleProj hβ hA S Y g' := by
        rw [h1, h2]; simp
      _ = 0 := by
        rw [← Category.assoc, moduleProj_naturality, Category.assoc, moduleProj_comp,
          if_neg hg, comp_zero]
  · refine (hiff _ g).2 (hb.isColimit.hom_ext fun ⟨j⟩ => ?_)
    change b.ι j ≫ moduleProj hβ hA S b.pt g = b.ι j ≫ 𝟙 _
    rw [← moduleProj_naturality, (hiff _ g).1 (hY j), Category.comp_id, Category.id_comp]
  · refine (hiff _ g).2 ?_
    rw [← cancel_epi e.hom, ← moduleProj_naturality, (hiff _ g).1 hX, Category.comp_id,
      Category.id_comp]
  · rintro _ ⟨f, c, hc, hf⟩
    have := Fork.IsLimit.mono hc
    refine (hiff _ g).2 ?_
    rw [← cancel_mono c.ι, moduleProj_naturality]
    exact (congrArg (c.ι ≫ ·) ((hiff _ g).1 hf.1)).trans (by simp)
  · rintro _ ⟨f, c, hc, hf⟩
    have := Cofork.IsColimit.epi hc
    refine (hiff _ g).2 ?_
    rw [← cancel_epi c.π, ← moduleProj_naturality]
    exact (congrArg (· ≫ c.π) ((hiff _ g).1 hf.2)).trans (by simp)

end TensorCat.Gauging
