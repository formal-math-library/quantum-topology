/-
The dualities of an object of a module category in the Morita context.
-/
import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjointChain
import Canon.Lemmas.TensorCat.ModuleEndEquivalence
import Canon.Lemmas.TensorCat.MoritaContext.Pairing

/-!
# The spherical dualities of an object of the Morita context

Let `m` be an object of a C*-module category `M` over `C`. The spherical dualities of the object `m`
of the Morita context `B` are the standard solutions of the conjugate equations of `m`.

* `TensorCat.MoritaContext.isStandardSolution`: the solution of a spherical duality.
* `TensorCat.MoritaContext.exists_exactPairing`: the spherical duality of a solution.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

noncomputable section

namespace TensorCat.MoritaContext

open DaggerCategory Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

attribute [local instance] DirectSum.preadditive DirectSum.linear DirectSum.daggerCategory
  TensorCat.oppositeUnitaryModuleEndDagger MonoidalCategory.selfLeftAction

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [hC : IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {M : Type u} [Category.{v} M]
  [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M]
  [hM : IsCStarModuleCategory C M]

attribute [local instance] isCStarModuleCategory_prod_self

omit [Preadditive M] [Linear ℂ M] [DaggerCategory M] hM [IsCStarFusion C] [DaggerCategory C] in
/-- The first component of a module functor to the direct sum is a module functor. -/
@[instance_reducible]
def fstLeftLinear (G : M ⥤ C × M) [G.LeftLinear C] :
    (G ⋙ CategoryTheory.Prod.fst C M).LeftLinear C where
  μₗ c n := (μₗ G c n).1
  δₗ c n := (δₗ G c n).1
  μₗ_naturality_left f n := congrArg Prod.fst (μₗ_naturality_left G f n)
  μₗ_naturality_right c _ _ f := congrArg Prod.fst (μₗ_naturality_right G c f)
  μₗ_associativity c c' n := congrArg Prod.fst (μₗ_associativity G c c' n)
  μₗ_unitality n := congrArg Prod.fst (μₗ_unitality (C := C) G n)
  δₗ_naturality_left f n := congrArg Prod.fst (δₗ_naturality_left G f n)
  δₗ_naturality_right c _ _ f := congrArg Prod.fst (δₗ_naturality_right G c f)
  δₗ_associativity c c' n := congrArg Prod.fst (δₗ_associativity G c c' n)
  δₗ_unitality_inv n := congrArg Prod.fst (δₗ_unitality_inv (C := C) G n)
  μₗ_comp_δₗ c n := congrArg Prod.fst (μₗ_comp_δₗ G c n)
  δₗ_comp_μₗ c n := congrArg Prod.fst (δₗ_comp_μₗ G c n)

variable (M) in
/-- The inclusion of `M` into the direct sum. -/
def inr (w : C) : M ⥤ C × M where
  obj n := (w, n)
  map f := (𝟙 w, f)
  map_comp _ _ := Prod.ext (Category.comp_id _).symm rfl

/-- The inclusion of `M` into the direct sum is a module functor. -/
@[instance_reducible]
def inrLeftLinear {w : C} (hw : IsZero w) : (inr M w).LeftLinear C where
  μₗ c n := ((isZero_tensor_right hw c).to_ w, 𝟙 (c ⊙ₗ n))
  δₗ c n := (hw.to_ (c ⊗ w), 𝟙 (c ⊙ₗ n))
  μₗ_naturality_left f n := Prod.ext (hw.eq_of_tgt _ _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  μₗ_naturality_right c _ _ f := Prod.ext (hw.eq_of_tgt _ _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  μₗ_associativity c c' n := Prod.ext (hw.eq_of_tgt _ _) (by
    change 𝟙 _ ≫ (αₗ c c' n).hom = (αₗ c c' n).hom ≫ c ⊴ₗ 𝟙 _ ≫ 𝟙 _
    simp)
  μₗ_unitality n := Prod.ext (hw.eq_of_tgt _ _) (Category.id_comp _).symm
  δₗ_naturality_left f n := Prod.ext (hw.eq_of_src _ _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  δₗ_naturality_right c _ _ f := Prod.ext (hw.eq_of_src _ _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  δₗ_associativity c c' n := Prod.ext (hw.eq_of_src _ _) (by
    change 𝟙 _ ≫ (αₗ c c' n).hom = (αₗ c c' n).hom ≫ 𝟙 _ ≫ c ⊴ₗ 𝟙 _
    simp)
  δₗ_unitality_inv n := Prod.ext (hw.eq_of_src _ _) (Category.comp_id _).symm
  μₗ_comp_δₗ c n := Prod.ext ((isZero_tensor_right hw c).eq_of_src _ _) (Category.comp_id _)
  δₗ_comp_μₗ c n := Prod.ext (hw.eq_of_src _ _) (Category.comp_id _)

variable {m : M} {w : C} (hw : IsZero w) {z : M} (hz : IsZero z)
  (Y : (oppositeUnitaryModuleEnd C (C × M)).FullSubcategory)

/-- The module functor `n ↦ n ⊗ m̄` that an object of `B` contains. -/
abbrev conjOf (w : C) : M ⥤ C := (inr M w ⋙ functor Y) ⋙ CategoryTheory.Prod.fst C M

/-- The module structure of `n ↦ n ⊗ m̄`. -/
@[instance_reducible]
def conjLeftLinear : (conjOf Y w).LeftLinear C :=
  have := inrLeftLinear (M := M) hw
  have := compModuleStructure (C := C) (inr M w) (functor Y)
  fstLeftLinear _

omit hC [IsCStarFusion C] hM in
include hw in
/-- The functor `n ↦ n ⊗ m̄` commutes with the daggers. -/
theorem isDaggerFunctor_conjOf : IsDaggerFunctor (conjOf Y w) := fun n n' f =>
  (congrArg (fun t => ((functor Y).map ((t, dagger f) : (w, n') ⟶ (w, n))).1)
    (hw.eq_of_src _ _)).trans (congrArg Prod.fst (Y.property.1 ((𝟙 w, f) : (w, n) ⟶ (w, n'))))

variable [ExactPairing (label hw m) Y]

/-- The coevaluation `x ⟶ (x ⊙ m) ⊗ m̄`. -/
def coevFst (z : M) (x : C) : x ⟶ (conjOf Y w).obj (x ⊙ₗ m) := (coev (label hw m) Y (x, z)).1

/-- The evaluation `(n ⊗ m̄) ⊙ m ⟶ n`. -/
def evSnd (n : M) : (conjOf Y w).obj n ⊙ₗ m ⟶ n := (ev (label hw m) Y (w, n)).2

theorem coevFst_naturality (z : M) {x x' : C} (f : x ⟶ x') :
    f ≫ coevFst hw Y z x' = coevFst hw Y z x ≫ (conjOf Y w).map (f ⊵ₗ m) :=
  congrArg Prod.fst (app_naturality (η_ (label hw m) Y) ((f, 𝟙 z) : (x, z) ⟶ (x', z)))

theorem evSnd_naturality {n n' : M} (f : n ⟶ n') :
    (conjOf Y w).map f ⊵ₗ m ≫ evSnd hw Y n' = evSnd hw Y n ≫ f :=
  congrArg Prod.snd (app_naturality (ε_ (label hw m) Y) ((𝟙 w, f) : (w, n) ⟶ (w, n')))

/-- The solution `R̄` of a duality of `m` in `B`. -/
def solutionBar (z : M) : 𝟭 C ⟶ actionRight C m ⋙ conjOf Y w where
  app := coevFst hw Y z
  naturality _ _ f := coevFst_naturality hw Y z f

/-- The solution `R` of a duality of `m` in `B`. -/
def solution : 𝟭 M ⟶ conjOf Y w ⋙ actionRight C m where
  app n := dagger (evSnd hw Y n)
  naturality n n' f := by
    have h := congrArg (fun t => dagger t) (evSnd_naturality hw Y (m := m) (dagger f))
    rw [isDaggerFunctor_conjOf hw Y] at h
    simp only [dagger_comp, dagger_dagger, IsUnitaryModuleCategory.dagger_actionHomLeft] at h
    exact h.symm

/-- The coevaluation does not depend on the second component. -/
theorem fst_coev (z : M) (p : C × M) (f : p.2 ⟶ z) :
    (coev (label hw m) Y p).1 = coevFst hw Y z p.1 := by
  have h : 𝟙 p.1 ≫ coevFst hw Y z p.1 = (coev (label hw m) Y p).1 ≫
      ((functor Y).map ((𝟙 w, 𝟙 p.1 ⊵ₗ m) : (w, p.1 ⊙ₗ m) ⟶ (w, p.1 ⊙ₗ m))).1 :=
    congrArg Prod.fst (app_naturality (η_ (label hw m) Y) ((𝟙 p.1, f) : p ⟶ (p.1, z)))
  rw [id_actionHomLeft] at h
  exact ((Category.id_comp _).symm.trans (h.trans (congrArg _
    (congrArg Prod.fst ((functor Y).map_id (w, p.1 ⊙ₗ m)))))).trans (Category.comp_id _) |>.symm

/-- The evaluation depends on the first component by the functor only. -/
theorem snd_ev (p : C × M) (f : p.1 ⟶ w) : (ev (label hw m) Y p).2 =
    ((functor Y).map ((f, 𝟙 p.2) : p ⟶ (w, p.2))).1 ⊵ₗ m ≫ evSnd hw Y p.2 := by
  have h : ((functor Y).map ((f, 𝟙 p.2) : p ⟶ (w, p.2))).1 ⊵ₗ m ≫ evSnd hw Y p.2 =
      (ev (label hw m) Y p).2 ≫ 𝟙 p.2 :=
    congrArg Prod.snd (app_naturality (ε_ (label hw m) Y) ((f, 𝟙 p.2) : p ⟶ (w, p.2)))
  exact (h.trans (Category.comp_id _)).symm

omit hC [IsCStarFusion C] hM [ExactPairing (label hw m) Y] in
/-- The functor `n ↦ n ⊗ m̄` on a morphism that also changes the first component. -/
theorem fst_map (p : C × M) {n : M} (f : p.1 ⟶ w) (g : p.2 ⟶ n) :
    ((functor Y).map ((f, g) : p ⟶ (w, n))).1 =
      ((functor Y).map ((f, 𝟙 p.2) : p ⟶ (w, p.2))).1 ≫ (conjOf Y w).map g := by
  refine Eq.trans ?_ (congrArg Prod.fst ((functor Y).map_comp ((f, 𝟙 p.2) : p ⟶ (w, p.2))
    ((𝟙 w, g) : (w, p.2) ⟶ (w, n))))
  exact congrArg (fun t : p ⟶ (w, n) => ((functor Y).map t).1)
    (Prod.ext (Category.comp_id f).symm (Category.id_comp g).symm)

theorem coevFst_tensor {z : M} (hz : IsZero z) (c c' : C) :
    letI := conjLeftLinear hw Y
    coevFst hw Y z (c ⊗ c') =
      c ◁ coevFst hw Y z c' ≫ μₗ (conjOf Y w) c (c' ⊙ₗ m) ≫ (conjOf Y w).map (αₗ c c' m).inv := by
  have h := congrArg Prod.fst (coev_action (X := label hw m) (Y := Y) c (c', z))
  refine ((fst_coev hw Y z (c ⊙ₗ ((c', z) : C × M)) ((isZero_actionObj hz c).to_ z)).symm.trans
    h.symm).trans (congrArg (c ◁ coevFst hw Y z c' ≫ ·) ?_)
  exact (congrArg ((μₗ (functor Y) c ((w, c' ⊙ₗ m) : C × M)).1 ≫ ·)
    (fst_map Y (c ⊙ₗ ((w, c' ⊙ₗ m) : C × M)) _ (αₗ c c' m).inv)).trans (Category.assoc _ _ _).symm

theorem actionHomRight_evSnd (c : C) (n : M) :
    letI := conjLeftLinear hw Y
    c ⊴ₗ evSnd hw Y (m := m) n =
      (αₗ c ((conjOf Y w).obj n) m).inv ≫ μₗ (conjOf Y w) c n ⊵ₗ m ≫ evSnd hw Y (c ⊙ₗ n) := by
  have h := congrArg Prod.snd (ev_action (X := label hw m) (Y := Y) c (w, n))
  refine h.symm.trans (congrArg ((αₗ c ((conjOf Y w).obj n) m).inv ≫ ·) ?_)
  have h2 := snd_ev hw Y (m := m) (c ⊙ₗ ((w, n) : C × M)) ((isZero_tensor_right hw c).to_ w)
  refine (congrArg ((μₗ (functor Y) c ((w, n) : C × M)).1 ⊵ₗ m ≫ ·) h2).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ evSnd hw Y (c ⊙ₗ n)) ?_)
  exact (comp_actionHomLeft _ _ m).symm

omit [IsCStarFusion C] hM in
/-- The module structure of `n ↦ n ⊗ m̄` is unitary. -/
theorem dagger_μₗ_conjOf (c : C) (n : M) :
    letI := conjLeftLinear hw Y
    dagger (μₗ (conjOf Y w) c n) = δₗ (conjOf Y w) c n := by
  have h1 := congrArg Prod.fst (Y.property.1
    (((isZero_tensor_right hw c).to_ w, 𝟙 (c ⊙ₗ n)) : c ⊙ₗ ((w, n) : C × M) ⟶ (w, c ⊙ₗ n)))
  have h2 := congrArg Prod.fst (Y.property.2 c (w, n))
  refine (dagger_comp (C := C) _ _).trans (congrArg₂ (· ≫ ·) (h1.symm.trans ?_) h2)
  exact congrArg (fun t : ((w, c ⊙ₗ n) : C × M) ⟶ c ⊙ₗ ((w, n) : C × M) => ((functor Y).map t).1)
    (Prod.ext (hw.eq_of_src _ _) (dagger_id _))

theorem coevFst_comp_evSnd (z : M) (c : C) :
    coevFst hw Y z c ⊵ₗ m ≫ evSnd hw Y (c ⊙ₗ m) = 𝟙 (c ⊙ₗ m) :=
  congrArg Prod.snd (map_coev_ev (X := label hw m) (Y := Y) (c, z))

theorem coevFst_comp_map_evSnd {z : M} (hz : IsZero z) (n : M) :
    coevFst hw Y z ((conjOf Y w).obj n) ≫ (conjOf Y w).map (evSnd hw Y (m := m) n) = 𝟙 _ := by
  have h := congrArg Prod.fst (coev_map_ev (X := label hw m) (Y := Y) (w, n))
  refine (congrArg₂ (· ≫ ·) (fst_coev hw Y z ((functor Y).obj (w, n)) (hz.from_ _)).symm ?_).trans h
  exact congrArg (fun t => ((functor Y).map ((t, evSnd hw Y n) :
    (w, (conjOf Y w).obj n ⊙ₗ m) ⟶ (w, n))).1) (hw.eq_of_src _ _)

/-- An endomorphism of `m` as an endomorphism in `B`. -/
def labelMap (g : m ⟶ m) : label hw m ⟶ label hw m :=
  ObjectProperty.homMk (Quiver.Hom.mop
    ⟨{  app := fun p => (𝟙 w, p.1 ⊴ₗ g)
        naturality := fun _ _ f => Prod.ext (hw.eq_of_src _ _) (action_exchange f.1 g).symm },
      fun c p => Prod.ext (hw.eq_of_src _ _) (by
        change (αₗ c p.1 m).hom ≫ c ⊴ₗ p.1 ⊴ₗ g = (c ⊗ p.1) ⊴ₗ g ≫ (αₗ c p.1 m).hom
        simp)⟩)

omit [Preadditive C] [Linear ℂ C] hC [DaggerCategory C] [IsCStarFusion C] [Preadditive M]
  [Linear ℂ M] [DaggerCategory M] hM in
/-- A morphism that commutes with the action is determined by its value at the unit object. -/
theorem eq_actionHomRight {x : C} {a : x ⊙ₗ m ⟶ x ⊙ₗ m}
    {b : (x ⊗ 𝟙_ C) ⊙ₗ m ⟶ (x ⊗ 𝟙_ C) ⊙ₗ m} {e : 𝟙_ C ⊙ₗ m ⟶ 𝟙_ C ⊙ₗ m}
    (h1 : (ρ_ x).hom ⊵ₗ m ≫ a = b ≫ (ρ_ x).hom ⊵ₗ m)
    (h2 : x ⊴ₗ e ≫ (αₗ x (𝟙_ C) m).inv = (αₗ x (𝟙_ C) m).inv ≫ b) :
    a = x ⊴ₗ ((λₗ m).inv ≫ e ≫ (λₗ m).hom) := by
  rw [rightUnitor_actionHom, Category.assoc, ← Iso.eq_inv_comp, ← reassoc_of% h2,
    Iso.inv_hom_id_assoc] at h1
  rw [actionHomRight_comp, actionHomRight_comp, ← h1, ← actionHomRight_comp_assoc,
    Iso.inv_hom_id, actionHomRight_id, Category.id_comp]

omit [ExactPairing (label hw m) Y] in
/-- Every endomorphism of `m` in `B` is one of `m` in `M`. -/
theorem exists_eq_labelMap {z : M} (hz : IsZero z) (f : label hw m ⟶ label hw m) :
    ∃ g : m ⟶ m, f = labelMap hw g :=
  ⟨(λₗ m).inv ≫ (app f (𝟙_ C, z)).2 ≫ (λₗ m).hom, ObjectProperty.hom_ext _
    (Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun p => Prod.ext (hw.eq_of_src _ _)
      (eq_actionHomRight (congrArg Prod.snd (app_naturality f
        (((ρ_ p.1).hom, (isZero_actionObj hz p.1).to_ p.2) : p.1 ⊙ₗ ((𝟙_ C, z) : C × M) ⟶ p)))
        (congrArg Prod.snd (app_action f p.1 (𝟙_ C, z))))))⟩

/-- A spherical duality of `m` in `B` is a standard solution of the conjugate equations. -/
theorem isStandardSolution {z : M} (hz : IsZero z) {d : ℝ}
    (hd : ∀ p : C × M,
      app (η_ (label hw m) Y ≫ dagger (η_ (label hw m) Y)) p = ((d : ℂ) • 𝟙 p.1, 0))
    (hs : ∀ f : label hw m ⟶ label hw m, ∃ t : ℂ, ∀ p : C × M,
      app (η_ (label hw m) Y ≫ f ▷ Y ≫ dagger (η_ (label hw m) Y)) p = (t • 𝟙 p.1, 0) ∧
      app (dagger (ε_ (label hw m) Y) ≫ Y ◁ f ≫ ε_ (label hw m) Y) p = (0, t • 𝟙 p.2)) :
    letI := conjLeftLinear hw Y
    IsStandardSolution C m (conjOf Y w) (solutionBar hw Y z) (solution hw Y) d := by
  let := conjLeftLinear hw Y
  refine ⟨fun _ _ f => isDaggerFunctor_conjOf hw Y f, dagger_μₗ_conjOf hw Y,
    coevFst_tensor hw Y hz, fun c n => ?_, fun c => ?_, fun n => ?_, fun c => ?_, fun g => ?_⟩
  · have h := actionHomRight_evSnd hw Y (m := m) c n
    have h2 : evSnd hw Y (m := m) (c ⊙ₗ n) = δₗ (conjOf Y w) c n ⊵ₗ m ≫
        (αₗ c ((conjOf Y w).obj n) m).hom ≫ c ⊴ₗ evSnd hw Y n := by
      rw [h, Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc, δₗ_comp_μₗ, id_actionHomLeft,
        Category.id_comp]
    change dagger (evSnd hw Y (c ⊙ₗ n)) = c ⊴ₗ dagger (evSnd hw Y n) ≫ _
    rw [h2, dagger_comp, dagger_comp, IsUnitaryModuleCategory.dagger_actionHomLeft,
      IsUnitaryModuleCategory.dagger_actionHomRight, ← dagger_μₗ_conjOf hw Y, dagger_dagger,
      hM.dagger_actionAssocIso, Category.assoc]
    rfl
  · have h := congrArg (fun t => dagger t) (coevFst_comp_evSnd hw Y (m := m) z c)
    rwa [dagger_comp, IsUnitaryModuleCategory.dagger_actionHomLeft, dagger_id] at h
  · change coevFst hw Y z ((conjOf Y w).obj n) ≫
      (conjOf Y w).map (dagger (dagger (evSnd hw Y n))) = 𝟙 _
    rw [dagger_dagger]
    exact coevFst_comp_map_evSnd hw Y hz n
  · exact congrArg Prod.fst (hd (c, z))
  · obtain ⟨t, ht⟩ := hs (labelMap hw g)
    refine ⟨t, fun c => congrArg Prod.fst (ht (c, z)).1, fun n => ?_⟩
    change dagger (evSnd hw Y n) ≫ (conjOf Y w).obj n ⊴ₗ g ≫ dagger (dagger (evSnd hw Y n)) = _
    rw [dagger_dagger]
    exact congrArg Prod.snd (ht (w, n)).2

/-- A standard solution of the conjugate equations of `m` is a spherical duality in `B`. -/
theorem exists_exactPairing {conj : M ⥤ C} [conj.LeftLinear C] {m : M}
    {rbar : 𝟭 C ⟶ actionRight C m ⋙ conj} {r : 𝟭 M ⟶ conj ⋙ actionRight C m} {d : ℝ}
    (h : IsStandardSolution C m conj rbar r d) {w : C} (hw : IsZero w) {z : M} (hz : IsZero z) :
    ∃ (Y : (oppositeUnitaryModuleEnd C (C × M)).FullSubcategory) (_ : ExactPairing (label hw m) Y),
      (∀ p : C × M,
        app (η_ (label hw m) Y ≫ dagger (η_ (label hw m) Y)) p = ((d : ℂ) • 𝟙 p.1, 0)) ∧
      ∀ f : label hw m ⟶ label hw m, ∃ t : ℂ, ∀ p : C × M,
        app (η_ (label hw m) Y ≫ f ▷ Y ≫ dagger (η_ (label hw m) Y)) p = (t • 𝟙 p.1, 0) ∧
        app (dagger (ε_ (label hw m) Y) ≫ Y ◁ f ≫ ε_ (label hw m) Y) p = (0, t • 𝟙 p.2) := by
  have : (actionRight C m).Additive := ⟨ActionLinear.add_actionHomLeft (k := ℂ) _ _ m⟩
  have : (actionRight C m).Linear ℂ := ⟨fun f r => ActionLinear.smul_actionHomLeft r f m⟩
  have : conj.Additive := (adjunction h).right_adjoint_additive
  have : conj.Linear ℂ := linear_rightAdjoint (adjunction h)
  refine ⟨dual conj hz h.1 h.2.1, pairing h hw hz, fun p => Prod.ext (h.2.2.2.2.2.2.1 p.1) ?_,
    fun f => ?_⟩
  · change hz.from_ p.2 ≫ dagger (hz.from_ p.2) = 0
    rw [hz.eq_zero_of_tgt (hz.from_ p.2), zero_comp]
  · obtain ⟨g, rfl⟩ := exists_eq_labelMap hw hz f
    obtain ⟨t, ht, ht'⟩ := h.2.2.2.2.2.2.2 g
    refine ⟨t, fun p => ⟨Prod.ext (ht p.1) ?_, Prod.ext ?_ ?_⟩⟩
    · change hz.from_ p.2 ≫ 𝟙 z ≫ dagger (hz.from_ p.2) = 0
      rw [hz.eq_zero_of_tgt (hz.from_ p.2), zero_comp]
    · change dagger (hw.to_ p.1) ≫ 𝟙 w ≫ hw.to_ p.1 = 0
      rw [hw.eq_zero_of_src (hw.to_ p.1), comp_zero, comp_zero]
    · exact (congrArg (· ≫ conj.obj p.2 ⊴ₗ g ≫ dagger (r.app p.2))
        (dagger_dagger (r.app p.2))).trans (ht' p.2)

end TensorCat.MoritaContext
