/-
The dual category is pointed when a subcategory of the centre containing its centralizer acts
trivially.
-/
import Canon.Lemmas.TensorCat.GroupTheoretical.TrivializedAction
import Canon.Lemmas.TensorCat.VecGModule.Transitive
import Canon.Lemmas.TensorCat.SimpleDual
import Canon.Lemmas.TensorCat.SimpleEndScalar

/-!
# Pointedness of the dual category

Let a fusion category `C` act on a semisimple category `M` in which every object maps onto
every simple object after acting, and let `P` be a class of objects of the centre which contains
its centralizer and all of whose objects act trivially on `M`. If the dual category is a fusion
category, it is pointed.

* `TensorCat.GroupTheoretical.nonempty_unit_iso_of_isNeutral`.
* `TensorCat.GroupTheoretical.isPointed_moduleEnd_of_trivialized`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open CategoryTheory.Semisimple

universe w v₁ u₁ v₂ u₂ v u

namespace TensorCat.GroupTheoretical

section Splitting

variable (k : Type w) [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [IsLocallyFinite k D] [IsSemisimple D]

include k in
/-- In a semisimple category a non-zero morphism to a simple object has a section. -/
theorem exists_section_of_ne_zero {U Z : D} [Simple Z] {g : U ⟶ Z} (hg : g ≠ 0) :
    ∃ s : Z ⟶ U, s ≫ g = 𝟙 Z := by
  have := IsLocallyFinite.hasKernels k D
  obtain ⟨E⟩ := nonempty_decomposition_out k U
  have hj : ∃ j, E.ι j ≫ g ≠ 0 := by
    by_contra hcon
    apply hg
    rw [← E.total_comp g]
    exact Finset.sum_eq_zero fun j _ => by
      rw [not_not.mp fun hj => hcon ⟨j, hj⟩, comp_zero]
  obtain ⟨j, hj⟩ := hj
  have := isIso_of_hom_simple hj
  exact ⟨inv (E.ι j ≫ g) ≫ E.ι j, by simp⟩

include k in
/-- In a semisimple category a non-zero morphism out of a simple object has a retraction. -/
theorem exists_retraction_of_ne_zero {Z U : D} [Simple Z] {g : Z ⟶ U} (hg : g ≠ 0) :
    ∃ r : U ⟶ Z, g ≫ r = 𝟙 Z := by
  have := IsLocallyFinite.hasKernels k D
  obtain ⟨E⟩ := nonempty_decomposition_out k U
  have hj : ∃ j, g ≫ E.π j ≠ 0 := by
    by_contra hcon
    apply hg
    rw [← E.comp_total g]
    exact Finset.sum_eq_zero fun j _ => by
      rw [not_not.mp fun hj => hcon ⟨j, hj⟩, zero_comp]
  obtain ⟨j, hj⟩ := hj
  have := isIso_of_hom_simple hj
  exact ⟨E.π j ≫ inv (g ≫ E.π j), by rw [← Category.assoc, IsIso.hom_inv_id]⟩

end Splitting

section Coevaluation

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D]
  [MonoidalPreadditive D]

/-- The coevaluation of a non-zero object is not zero. -/
theorem coevaluation_ne_zero {Y Y' : D} [ExactPairing Y Y'] (hY : 𝟙 Y ≠ 0) : η_ Y Y' ≠ 0 := by
  intro h0
  apply hY
  calc 𝟙 Y = 𝟙 _ ⊗≫ (η_ Y Y' ▷ Y ⊗≫ Y ◁ ε_ Y Y') ⊗≫ 𝟙 _ := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal
    _ = 0 := by rw [h0]; simp [monoidalComp]

/-- When the endomorphisms of an object are scalars, so are the morphisms from the unit to its
tensor product with a dual, as multiples of the coevaluation. -/
theorem exists_eq_smul_coevaluation (k : Type w) [Semiring k] [Linear k D] [MonoidalLinear k D]
    {Y Y' : D} [ExactPairing Y Y'] (hY : ∀ f : Y ⟶ Y, ∃ c : k, f = c • 𝟙 Y)
    (u : 𝟙_ D ⟶ Y ⊗ Y') : ∃ c : k, u = c • η_ Y Y' := by
  obtain ⟨c, hc⟩ := hY ((λ_ Y).inv ≫ u ▷ Y ≫ (α_ Y Y' Y).hom ≫ Y ◁ ε_ Y Y' ≫ (ρ_ Y).hom)
  refine ⟨c, ?_⟩
  calc u = 𝟙 _ ⊗≫ u ⊗≫ Y ◁ (Y' ◁ η_ Y Y' ⊗≫ ε_ Y Y' ▷ Y') ⊗≫ 𝟙 _ := by
        rw [ExactPairing.coevaluation_evaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ (u ▷ 𝟙_ D ≫ (Y ⊗ Y') ◁ η_ Y Y') ⊗≫ Y ◁ ε_ Y Y' ▷ Y' ⊗≫ 𝟙 _ := by monoidal
    _ = η_ Y Y' ≫
        ((λ_ Y).inv ≫ u ▷ Y ≫ (α_ Y Y' Y).hom ≫ Y ◁ ε_ Y Y' ≫ (ρ_ Y).hom) ▷ Y' := by
        rw [← whisker_exchange]; monoidal
    _ = c • η_ Y Y' := by
        rw [hc, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.comp_smul,
          Category.comp_id]

end Coevaluation

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]
  [∀ c : C, PreservesFiniteColimits (actionLeft M c)]

omit [MonoidalLinear k C] in
/-- A non-zero morphism out of the module endofunctor of a decomposed central object stays
non-zero on one of the summands. -/
theorem exists_centerMap_comp_ne_zero {n : ℕ} {W : DrinfeldCenter C}
    {S : Fin n → DrinfeldCenter C} (π : ∀ j, W ⟶ S j) (ι : ∀ j, S j ⟶ W)
    (h : ∑ j, π j ≫ ι j = 𝟙 W) {F : ModuleEnd k C M} {f : centerObj k M W ⟶ F} (hf : f ≠ 0) :
    ∃ j, centerMap k M (ι j) ≫ f ≠ 0 := by
  by_contra hcon
  apply hf
  refine ModuleEnd.hom_ext fun m => ?_
  have : (actionRight C m).Additive :=
    ⟨fun {_ _ a b} => ActionLinear.add_actionHomLeft (k := k) a b m⟩
  have hid : ∑ j, (π j ≫ ι j).f ⊵ₗ m = 𝟙 (W.1 ⊙ₗ m) := by
    refine ((actionRight C m).map_sum (fun j => (π j ≫ ι j).f) Finset.univ).symm.trans ?_
    refine ((congrArg (actionRight C m).map (center_sum_f Finset.univ
      (fun j => π j ≫ ι j))).symm.trans ?_)
    exact (congrArg (fun q : W ⟶ W => (actionRight C m).map (Center.Hom.f q)) h).trans
      ((actionRight C m).map_id W.1)
  let fm : W.1 ⊙ₗ m ⟶ F.toFunctor.obj m := (ModuleEnd.natTrans f).app m
  change fm = 0
  rw [← Category.id_comp fm, ← hid, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h0 : (ι j).f ⊵ₗ m ≫ fm = 0 :=
    congrArg (fun g => (ModuleEnd.natTrans g).app m) (not_not.mp fun hj => hcon ⟨j, hj⟩)
  change ((π j).f ≫ (ι j).f) ⊵ₗ m ≫ fm = 0
  rw [comp_actionHomLeft, Category.assoc, h0, comp_zero]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [ActionLinear k C M]
  [∀ c : C, PreservesFiniteColimits (actionLeft M c)] in
/-- If `d : P ⟶ s ⊗ x` vanishes against a natural family `fm`, so does the morphism obtained from
it by contracting `x` with another object. -/
theorem comp_eq_zero_of_forall {P s x y : C} {F : ModuleEnd k C M}
    (fm : ∀ n : M, s ⊙ₗ n ⟶ F.toFunctor.obj n)
    (hfm : ∀ {n n' : M} (u : n ⟶ n'), s ⊴ₗ u ≫ fm n' = fm n ≫ F.toFunctor.map u)
    (d : P ⟶ s ⊗ x)
    (hd : ∀ m : M, d ⊵ₗ m ≫ (αₗ s x m).hom ≫ fm (x ⊙ₗ m) = 0)
    (u : x ⊗ y ⟶ 𝟙_ C) (m : M) :
    (d ▷ y ≫ (α_ s x y).hom ≫ s ◁ u ≫ (ρ_ s).hom) ⊵ₗ m ≫ fm m = 0 := by
  have ha : (α_ s x y).hom ⊵ₗ m ≫ (αₗ s (x ⊗ y) m).hom =
      (αₗ (s ⊗ x) y m).hom ≫ (αₗ s x (y ⊙ₗ m)).hom ≫ s ⊴ₗ (αₗ x y m).inv := by
    rw [← cancel_mono (s ⊴ₗ (αₗ x y m).hom)]
    simp
  simp only [comp_actionHomLeft, whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft,
    rightUnitor_actionHom, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% ha]
  rw [← actionHomRight_comp_assoc, ← actionHomRight_comp_assoc, hfm, reassoc_of% hd (y ⊙ₗ m)]
  simp

variable [RigidCategory C] [IsFusion k (DrinfeldCenter C)]

namespace Trivialized

variable {X : DrinfeldCenter C} (T : Trivialized k M X)

omit [RigidCategory C] in
/-- A simple object of the centre with a non-zero morphism to a neutral module endofunctor
centralizes `X`. -/
theorem centralize_of_isNeutral {F : ModuleEnd k C M} (hF : T.IsNeutral F)
    (S : DrinfeldCenter C) [Simple S] (f : centerObj k M S ⟶ F) (hf : f ≠ 0) :
    Centralize S X := by
  obtain ⟨R⟩ := IsMultitensor.rigid (k := k) (C := DrinfeldCenter C)
  set d : X ⊗ S ⟶ S ⊗ X := (β_ X S).hom - (β_ S X).inv with hd
  have hb : (β_ S X).inv.f = (S.2.β X.1).inv := by
    refine (cancel_epi (S.2.β X.1).hom).1 ?_
    exact (congrArg Center.Hom.f (β_ S X).hom_inv_id).trans (S.2.β X.1).hom_inv_id.symm
  suffices h0 : d = 0 by
    rw [hd, sub_eq_zero] at h0
    change (β_ S X).hom ≫ (β_ X S).hom = 𝟙 _
    rw [h0, Iso.hom_inv_id]
  let fm : ∀ n, S.1 ⊙ₗ n ⟶ F.toFunctor.obj n := fun n => (ModuleEnd.natTrans f).app n
  have hdm : ∀ m : M, d.f ⊵ₗ m ≫ (αₗ S.1 X.1 m).hom ≫ fm (X.1 ⊙ₗ m) = 0 := by
    intro m
    have : (actionRight C m).Additive :=
      ⟨fun {_ _ a b} => ActionLinear.add_actionHomLeft (k := k) a b m⟩
    have e : d.f ⊵ₗ m = (X.2.β S.1).hom ⊵ₗ m - (S.2.β X.1).inv ⊵ₗ m := by
      refine Eq.trans (congrArg (actionRight C m).map ?_) ((actionRight C m).map_sub)
      refine eq_sub_iff_add_eq.2 ?_
      rw [← hb]
      exact (center_add_f d (β_ S X).inv).symm.trans (congrArg Center.Hom.f
        (show d + (β_ S X).inv = (β_ X S).hom from sub_add_cancel _ _))
    rw [e]
    exact (Preadditive.sub_comp _ _ _).trans
      (sub_eq_zero.mpr (T.β_comp_eq_of_isNeutral hF S f m).symm)
  let g : (X ⊗ S) ⊗ (ᘁX) ⟶ S :=
    d ▷ (ᘁX) ≫ (α_ S X (ᘁX)).hom ≫ S ◁ ε_ (ᘁX) X ≫ (ρ_ S).hom
  by_cases hg : g = 0
  · calc d = 𝟙 _ ⊗≫ ((X ⊗ S) ◁ η_ (ᘁX) X ≫ d ▷ ((ᘁX) ⊗ X)) ⊗≫
          S ◁ ε_ (ᘁX) X ▷ X ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
          calc d = d ⊗≫ S ◁ (X ◁ η_ (ᘁX) X ⊗≫ ε_ (ᘁX) X ▷ X) ⊗≫ 𝟙 _ := by
                rw [ExactPairing.coevaluation_evaluation'']; monoidal
            _ = _ := by monoidal
      _ = 𝟙 _ ⊗≫ (X ⊗ S) ◁ η_ (ᘁX) X ⊗≫ g ▷ X := by
          simp only [g]; monoidal
      _ = 0 := by
          rw [hg]; simp [monoidalComp]
  · obtain ⟨s, hs⟩ := exists_section_of_ne_zero k hg
    exfalso
    apply hf
    refine ModuleEnd.hom_ext fun m => ?_
    have h2 : g.f ⊵ₗ m ≫ fm m = 0 :=
      comp_eq_zero_of_forall fm (fun u => (ModuleEnd.natTrans f).naturality u)
        (d.f : X.1 ⊗ S.1 ⟶ S.1 ⊗ X.1) hdm ((ε_ (ᘁX) X).f : X.1 ⊗ (ᘁX).1 ⟶ 𝟙_ C) m
    change fm m = 0
    have e : s.f ≫ g.f = 𝟙 S.1 := congrArg Center.Hom.f hs
    rw [← Category.id_comp (fm m), ← id_actionHomLeft, ← e, comp_actionHomLeft, Category.assoc,
      h2, comp_zero]

end Trivialized

variable [IsAlgClosed k] [IsFusion k C] [IsLocallyFinite k M] [IsSemisimple M]
  [IsFusion k (ModuleEnd k C M)]

/-- A neutral simple object of the dual category is the unit object. -/
theorem nonempty_unit_iso_of_isNeutral (P : ObjectProperty (DrinfeldCenter C))
    (hP : ∀ S, centralizer P S → P S) (T : ∀ X, P X → Trivialized k M X)
    (hgen : ∀ a b : M, Simple a → ¬ IsZero b → ∃ (V : C) (g : V ⊙ₗ a ⟶ b), g ≠ 0)
    (F : ModuleEnd k C M) [Simple F] (hF : ∀ X hX, (T X hX).IsNeutral F) :
    Nonempty (𝟙_ (ModuleEnd k C M) ≅ F) := by
  classical
  have hne : ∃ a : SimpleClass M, 𝟙 (F.toFunctor.obj a.out) ≠ 0 := by
    by_contra hcon
    apply id_nonzero F
    refine ModuleEnd.natTrans_injective _ _
      (VecGModule.natTrans_ext_of_simpleClass k fun a => ?_)
    rw [ModuleEnd.natTrans_id, ModuleEnd.natTrans_zero, NatTrans.id_app, zero_app]
    exact not_not.mp fun ha => hcon ⟨a, ha⟩
  obtain ⟨a, ha⟩ := hne
  obtain ⟨V, g, hg⟩ := hgen a.out (F.toFunctor.obj a.out) inferInstance
    fun hz => ha (hz.eq_of_src _ _)
  have : (actionLeft M V).Additive :=
    ⟨fun {_ _} {f g} => ActionLinear.actionHomRight_add (k := k) V f g⟩
  have : (actionLeft M V).Linear k :=
    ⟨fun {_ _} f r => ActionLinear.actionHomRight_smul r V f⟩
  obtain ⟨τ, hτ⟩ := VecGModule.exists_natTrans_of_simpleClass k (actionLeft M V) F.toFunctor
    (Function.update (fun _ => 0) a g)
  let ν : ∀ n : M, V ⊙ₗ n ⟶ F.toFunctor.obj n := fun n => τ.app n
  have hν : ∀ {n n' : M} (u : n ⟶ n'), V ⊴ₗ u ≫ ν n' = ν n ≫ F.toFunctor.map u :=
    fun u => τ.naturality u
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have h := isSplitSemisimple_out k (inferInstance : IsFusion k C)
  let W : DrinfeldCenter C :=
    CenterInduction.induction (fun i : SimpleClass C => ((i.out)ᘁ : C)) V h
  let f : centerObj k M W ⟶ F :=
    inductionToEnd ν hν (fun i : SimpleClass C => ((i.out)ᘁ : C)) h
  have hf : f ≠ 0 := by
    intro h0
    refine inductionToEnd_ne_zero ν hν (fun i : SimpleClass C => ((i.out)ᘁ : C)) h a.out ?_ ?_
    · have e : τ.app a.out = g := (hτ a).trans (Function.update_self (β := fun b : SimpleClass M =>
        (actionLeft M V).obj b.out ⟶ F.toFunctor.obj b.out) a g _)
      change τ.app a.out ≠ 0
      rw [e]
      exact hg
    · exact congrArg (fun q => (ModuleEnd.natTrans q).app a.out) h0
  obtain ⟨E⟩ := nonempty_decomposition_out k W
  obtain ⟨j, hj⟩ := exists_centerMap_comp_ne_zero E.π E.ι E.total hf
  have hPS : P (E.idx j).out := hP _ fun X hX =>
    (T X hX).centralize_of_isNeutral (hF X hX) _ _ hj
  have hs : ∃ l, (T _ hPS).s l ≫ centerMap k M (E.ι j) ≫ f ≠ 0 := by
    by_contra hcon
    apply hj
    rw [← Category.id_comp (centerMap k M (E.ι j) ≫ f), ← (T _ hPS).total,
      Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun l _ => by
      rw [Category.assoc, not_not.mp fun hl => hcon ⟨l, hl⟩, comp_zero]
  obtain ⟨l, hl⟩ := hs
  have := IsFusion.simple_unit k (ModuleEnd k C M)
  have := IsLocallyFinite.hasKernels k (ModuleEnd k C M)
  have := isIso_of_hom_simple hl
  exact ⟨asIso ((T _ hPS).s l ≫ centerMap k M (E.ι j) ≫ f)⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusion k (DrinfeldCenter C)] [IsFusion k C] [IsLocallyFinite k M] [IsSemisimple M] in
/-- A pairing of two simple objects of the dual category has an invertible coevaluation, up to
isomorphism, when every neutral simple object is the unit object. -/
theorem nonempty_tensor_iso_unit (P : ObjectProperty (DrinfeldCenter C))
    (T : ∀ X, P X → Trivialized k M X)
    (hunit : ∀ F : ModuleEnd k C M, Simple F → (∀ X hX, (T X hX).IsNeutral F) →
      Nonempty (𝟙_ (ModuleEnd k C M) ≅ F))
    (Y Y' : ModuleEnd k C M) [ExactPairing Y Y'] [Simple Y] [Simple Y'] :
    Nonempty (Y ⊗ Y' ≅ 𝟙_ (ModuleEnd k C M)) := by
  have := IsFusion.simple_unit k (ModuleEnd k C M)
  have hend := simple_end_scalar_of_isAlgClosed k (C := ModuleEnd k C M)
  have hη : η_ Y Y' ≠ 0 := coevaluation_ne_zero (id_nonzero Y)
  obtain ⟨r, hr⟩ := exists_retraction_of_ne_zero k hη
  have hneutral : ∀ X hX, (T X hX).IsNeutral (Y ⊗ Y') := fun X hX =>
    Trivialized.HasScalarMatrix.isNeutral_of_unit (T X hX)
      (Trivialized.HasScalarMatrix.tensor (T X hX)
        ((T X hX).hasScalarMatrix_of_forall_smul (hend Y inferInstance))
        ((T X hX).hasScalarMatrix_of_forall_smul (hend Y' inferInstance))) (η_ Y Y') r hr
  obtain ⟨E⟩ := nonempty_decomposition_out k (Y ⊗ Y')
  have hiso : ∀ j, Nonempty (𝟙_ (ModuleEnd k C M) ≅ (E.idx j).out) := by
    intro j
    refine hunit _ inferInstance fun X hX i m => ?_
    let p : (E.idx j).out.toFunctor.obj m ⟶ (Y ⊗ Y').toFunctor.obj m :=
      (ModuleEnd.natTrans (E.ι j)).app m
    let q : (Y ⊗ Y').toFunctor.obj m ⟶ (E.idx j).out.toFunctor.obj m :=
      (ModuleEnd.natTrans (E.π j)).app m
    have hpq : p ≫ q = 𝟙 _ := congrArg (fun g => (ModuleEnd.natTrans g).app m) (E.ι_π j)
    have hp : X.1 ⊴ₗ p ≫ (T X hX).slide i (Y ⊗ Y') m = (T X hX).slide i (E.idx j).out m ≫ p := by
      have h1 := ModuleEnd.natTrans_μₗ (E.ι j) X.1 m
      have h2 := (ModuleEnd.natTrans (E.ι j)).naturality ((T X hX).proj i m)
      simp only [Trivialized.slide, Category.assoc]
      rw [← Category.assoc, h1, Category.assoc]
      exact congrArg (_ ≫ ·) h2.symm
    rw [hneutral X hX i m, (T X hX).proj_naturality] at hp
    rw [← Category.comp_id ((T X hX).slide i _ m), ← hpq, ← Category.assoc, ← hp,
      Category.assoc, hpq, Category.comp_id]
  have hdim : ∀ u : 𝟙_ (ModuleEnd k C M) ⟶ Y ⊗ Y', ∃ c : k, u = c • η_ Y Y' :=
    exists_eq_smul_coevaluation k (hend Y inferInstance)
  let u : ∀ j, 𝟙_ (ModuleEnd k C M) ⟶ Y ⊗ Y' := fun j => (hiso j).some.hom ≫ E.ι j
  have hne : ∀ j, u j ≫ E.π j ≠ 0 := by
    intro j h0
    apply id_nonzero (E.idx j).out
    rw [Category.assoc, E.ι_π, Category.comp_id] at h0
    rw [← (hiso j).some.inv_hom_id, h0, comp_zero]
  have hsub : Subsingleton (Fin E.n) := by
    refine ⟨fun j j' => ?_⟩
    by_contra hjj'
    obtain ⟨c, hc⟩ := hdim (u j)
    obtain ⟨c', hc'⟩ := hdim (u j')
    have h0 : η_ Y Y' ≫ E.π j' = 0 := by
      have : u j ≫ E.π j' = 0 := by rw [Category.assoc, E.ι_π_ne j j' hjj', comp_zero]
      rw [hc, Linear.smul_comp] at this
      rcases smul_eq_zero.mp this with hc0 | h
      · exact absurd (by rw [hc, hc0, zero_smul, zero_comp]) (hne j)
      · exact h
    exact hne j' (by rw [hc', Linear.smul_comp, h0, smul_zero])
  have hn : Nonempty (Fin E.n) := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    apply hη
    rw [← E.comp_total (η_ Y Y'), Finset.sum_of_isEmpty]
  obtain ⟨j⟩ := hn
  refine ⟨⟨E.π j, E.ι j, ?_, E.ι_π j⟩ ≪≫ (hiso j).some.symm⟩
  have := E.total
  rwa [Fintype.sum_subsingleton _ j] at this

/-- **Pointedness.** If `P` contains its centralizer and acts trivially on `M`, the dual
category is pointed. -/
theorem isPointed_moduleEnd_of_trivialized (P : ObjectProperty (DrinfeldCenter C))
    (hP : ∀ S, centralizer P S → P S) (T : ∀ X, P X → Trivialized k M X)
    (hgen : ∀ a b : M, Simple a → ¬ IsZero b → ∃ (V : C) (g : V ⊙ₗ a ⟶ b), g ≠ 0) :
    IsPointed (ModuleEnd k C M) := by
  intro Y hY
  obtain ⟨R⟩ := IsMultitensor.rigid (k := k) (C := ModuleEnd k C M)
  have : Simple (Yᘁ) := IsMultitensor.simple_of_exactPairing k Y (Yᘁ)
  have : Simple (ᘁY) := IsMultitensor.simple_of_exactPairing_right k (ᘁY) Y
  have hunit := fun (F : ModuleEnd k C M) (_ : Simple F) (h : ∀ X hX, (T X hX).IsNeutral F) =>
    nonempty_unit_iso_of_isNeutral P hP T hgen F h
  obtain ⟨e₁⟩ := nonempty_tensor_iso_unit P T hunit Y (Yᘁ)
  obtain ⟨e₂⟩ := nonempty_tensor_iso_unit P T hunit (ᘁY) Y
  let i : (ᘁY) ≅ Yᘁ := (ρ_ _).symm ≪≫ whiskerLeftIso _ e₁.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso e₂ _ ≪≫ λ_ _
  exact IsInvertible.of_tensorIso e₁ (whiskerRightIso i.symm Y ≪≫ e₂)

end TensorCat.GroupTheoretical
