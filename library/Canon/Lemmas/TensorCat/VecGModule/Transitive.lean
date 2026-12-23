/-
Exact module categories over graded vector spaces are semisimple, and the group permutes the
simple objects transitively when the unit of the dual category has scalar endomorphisms.
-/
import Canon.Lemmas.Semisimple.Projective
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.VecGModule.Basic
import Canon.Lemmas.TensorCat.VecGModule.RegularTwist
import Canon.Lemmas.TensorCat.Equivalence.Simples
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Lemmas.TensorCat.ModuleCategoryNonExact
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.Semisimple.BiadditiveExtension
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Exact module categories over `Vec_G`: semisimplicity and transitivity

Let `M` be an exact module category over `VecG k 1`, for a finite group `G` and an
algebraically closed field `k`.

* `isSemisimple_of_isExactModuleCategory`: `M` is semisimple. The unit object of `VecG k 1`
  is projective, so every object of `M` is projective; `M` is abelian with objects of finite
  length, so every object is a finite direct sum of simple objects.
* `exists_natTrans_of_simpleClass`: natural transformations between `k`-linear functors on `M`
  are freely given by their components at the chosen simple objects.
* `exists_iso_action_single_out`: if the endomorphisms of the unit of the dual category are
  the scalars, then `G` permutes the isomorphism classes of simple objects of `M`
  transitively: the projector onto the simple summands in the orbit of one class is a
  morphism of module functors, hence a scalar.
* `exists_natTrans_single_ne_zero`: then every non-zero module endofunctor `F` receives a
  non-zero natural transformation from some functor `δ_y ⊙ₗ -`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe u v₂ u₂

namespace TensorCat

namespace VecGModule

open groupCohomology VecG

variable {k : Type u} [Field k] {G : Type} [Group G] [Finite G]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction (VecG k (1 : mulCocycles₃ G kˣ)) M]
  [IsExactModuleCategory k (VecG k (1 : mulCocycles₃ G kˣ)) M]

/-- In an abelian category in which every object is projective, an object of finite length is
a finite direct sum of simple objects: at each step of a Jordan–Hölder series the simple
quotient is projective, so it splits off. -/
private theorem isSemisimpleObject_of_hasFiniteLength {A : Type u₂} [Category.{v₂} A]
    [Abelian A] (hP : ∀ X : A, Projective X) {X : A} (hX : HasFiniteLength X) :
    IsSemisimpleObject X := by
  induction hX with
  | zero X h => exact IsSemisimpleObject.of_isZero h
  | @step X Y Z i p w hi hp _ hZ ih =>
    obtain ⟨hp⟩ := hp
    have hepi : Epi p := Cofork.IsColimit.epi hp
    have hZP : Projective Z := hP Z
    have hsplit : IsSplitEpi p :=
      IsSplitEpi.mk' ⟨Projective.factorThru (𝟙 Z) p, Projective.factorThru_comp _ _⟩
    have hker : IsLimit (KernelFork.ofι i w) :=
      Abelian.monoIsKernelOfCokernel (CokernelCofork.ofπ p w) hp
    exact IsSemisimpleObject.of_binaryBicone (binaryBiconeOfIsSplitEpiOfKernel hker)
      (isBilimitBinaryBiconeOfIsSplitEpiOfKernel hker) ih (IsSemisimpleObject.of_simple Z)

omit [Finite G] in
/-- In an abelian category in which every object is projective and has finite length, every
object is a finite direct sum of simple objects. -/
theorem isSemisimple_of_forall_projective {A : Type u₂} [Category.{v₂} A] [Abelian A]
    (hP : ∀ X : A, Projective X) (hL : ∀ X : A, HasFiniteLength X) : IsSemisimple A :=
  ⟨fun X => isSemisimpleObject_of_hasFiniteLength hP (hL X)⟩

/-- In a semisimple category whose preadditive structure is that of an abelian category, every
object is projective. -/
private theorem projective_of_isSemisimple_of_abelian {C : Type u₂} [Category.{v₂} C]
    [P : Preadditive C] (h : ∃ a : Abelian C, a.toPreadditive = P) [hC : IsSemisimple C]
    (X : C) : Projective X := by
  obtain ⟨a, rfl⟩ := h
  exact CategoryTheory.Semisimple.projective_of_isSemisimple
    (fun X => hC.isSemisimpleObject X) X

variable (k G) in
include k G in
/-- An exact module category over `VecG k 1` is semisimple. -/
theorem isSemisimple_of_isExactModuleCategory : IsSemisimple M := by
  have hu : Projective (𝟙_ (VecG k (1 : mulCocycles₃ G kˣ))) :=
    projective_of_isSemisimple_of_abelian (IsLocallyFinite.abelian k) _
  have hP : ∀ m : M, Projective m := fun m =>
    IsExactModuleCategory.projective_of_projective_unit k _ hu m
  have hLF : IsLocallyFinite k M := inferInstance
  have hL : ∀ m : M, HasFiniteLength m := hLF.hasFiniteLength
  obtain ⟨a, rfl⟩ := hLF.abelian
  exact isSemisimple_of_forall_projective hP hL

variable [IsAlgClosed k]

/-- A natural transformation out of an additive functor is determined by its components at
the members of a family of which every object is a finite direct sum. -/
private theorem natTrans_ext_of_family {A : Type u₂} [Category.{v₂} A] [Preadditive A]
    {I : Type*} {X : I → A} (hX : ∀ Z : A, Nonempty (Semisimple.Decomposition X Z))
    {P Q : A ⥤ A} [P.Additive] {τ τ' : P ⟶ Q} (h : ∀ i, τ.app (X i) = τ'.app (X i)) :
    τ = τ' := by
  ext Z
  obtain ⟨D⟩ := hX Z
  have key : ∀ χ : P.obj Z ⟶ Q.obj Z, χ = ∑ j, P.map (D.π j) ≫ P.map (D.ι j) ≫ χ := by
    intro χ
    conv_lhs => rw [← Category.id_comp χ, ← P.map_id, ← D.total, P.map_sum]
    simp only [Preadditive.sum_comp, Functor.map_comp, Category.assoc]
  rw [key (τ.app Z), key (τ'.app Z)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [τ.naturality, τ'.naturality, h]

/-- A family of morphisms between the values of two additive functors at the members of a
family of which every object is a finite direct sum, natural with respect to the morphisms
between members of the family, consists of the components of a natural transformation. -/
private theorem exists_natTrans_of_family {A : Type u₂} [Category.{v₂} A] [Preadditive A]
    {I : Type*} {X : I → A} (hX : ∀ Z : A, Nonempty (Semisimple.Decomposition X Z))
    (P Q : A ⥤ A) [P.Additive] [Q.Additive] (t : ∀ i, P.obj (X i) ⟶ Q.obj (X i))
    (ht : ∀ {i i' : I} (u : X i ⟶ X i'), P.map u ≫ t i' = t i ≫ Q.map u) :
    ∃ τ : P ⟶ Q, ∀ i, τ.app (X i) = t i := by
  let D : ∀ Z : A, Semisimple.Decomposition X Z := fun Z => (hX Z).some
  let app : ∀ Z : A, P.obj Z ⟶ Q.obj Z := fun Z =>
    ∑ j, P.map ((D Z).π j) ≫ t _ ≫ Q.map ((D Z).ι j)
  have key : ∀ (Z : A) {i : I} (u : X i ⟶ Z), P.map u ≫ app Z = t i ≫ Q.map u := by
    intro Z i u
    calc P.map u ≫ app Z
        = ∑ j, t i ≫ Q.map ((u ≫ (D Z).π j) ≫ (D Z).ι j) := by
          simp only [app, Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Category.assoc, ← P.map_comp, ← Category.assoc, ht, Category.assoc,
            ← Q.map_comp]
      _ = t i ≫ Q.map u := by
          rw [← Preadditive.comp_sum, ← Q.map_sum, (D Z).comp_total]
  refine ⟨{ app := app, naturality := ?_ }, fun i => ?_⟩
  · intro Z Z' f
    have hP : ∀ χ : P.obj Z ⟶ Q.obj Z',
        χ = ∑ j, P.map ((D Z).π j) ≫ P.map ((D Z).ι j) ≫ χ := by
      intro χ
      conv_lhs => rw [← Category.id_comp χ, ← P.map_id, ← (D Z).total, P.map_sum]
      simp only [Preadditive.sum_comp, Functor.map_comp, Category.assoc]
    rw [hP (P.map f ≫ app Z'), hP (app Z ≫ Q.map f)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Category.assoc (P.map _) (P.map f), ← P.map_comp, key, ← Category.assoc (P.map _) (app Z),
      key, Category.assoc, ← Q.map_comp]
  · have h := key (X i) (𝟙 (X i))
    rwa [P.map_id, Q.map_id, Category.id_comp, Category.comp_id] at h

variable (k) in
/-- Natural transformations between `k`-linear functors on a semisimple category whose simple
objects have scalar endomorphisms are freely given by their components at the chosen simple
objects. -/
theorem exists_natTrans_of_simpleClass {A : Type u₂} [Category.{v₂} A] [Preadditive A]
    [Linear k A] [IsLocallyFinite k A] [IsSemisimple A] (P Q : A ⥤ A) [P.Additive]
    [P.Linear k] [Q.Additive] [Q.Linear k] (t : ∀ a : SimpleClass A, P.obj a.out ⟶ Q.obj a.out) :
    ∃ τ : P ⟶ Q, ∀ a : SimpleClass A, τ.app a.out = t a := by
  have hfin : ∀ X Y : A, Module.Finite k (X ⟶ Y) :=
    IsLocallyFinite.finite_hom (k := k) (C := A)
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := A)
  refine exists_natTrans_of_family (fun Z => nonempty_decomposition_out k Z) P Q t ?_
  intro a a' u
  by_cases haa : a = a'
  · subst haa
    obtain ⟨c, rfl⟩ := endomorphism_simple_eq_smul_id k u
    rw [P.map_smul, Q.map_smul, P.map_id, Q.map_id, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id]
  · rw [SimpleClass.homOrthogonal_out.eq_zero haa u, P.map_zero, Q.map_zero, zero_comp,
      comp_zero]

variable (k) in
omit [IsAlgClosed k] in
/-- A natural transformation out of an additive functor on a locally finite semisimple category
is determined by its components at the chosen simple objects. -/
theorem natTrans_ext_of_simpleClass {A : Type u₂} [Category.{v₂} A] [Preadditive A]
    [Linear k A] [IsLocallyFinite k A] [IsSemisimple A] {P Q : A ⥤ A} [P.Additive]
    {τ τ' : P ⟶ Q} (h : ∀ a : SimpleClass A, τ.app a.out = τ'.app a.out) : τ = τ' :=
  natTrans_ext_of_family (fun Z => nonempty_decomposition_out k Z) h

omit [Finite G] [IsAlgClosed k] [Preadditive M] [Linear k M]
  [IsExactModuleCategory k (VecG k (1 : mulCocycles₃ G kˣ)) M] in
/-- Acting by `δ_x` on `δ_y ⊙ₗ m` gives `δ_{xy} ⊙ₗ m`, up to isomorphism. -/
theorem nonempty_single_action_single_iso (x y : G) (m : M) :
    Nonempty (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ single k (1 : mulCocycles₃ G kˣ) y ⊙ₗ m ≅
      single k (1 : mulCocycles₃ G kˣ) (x * y) ⊙ₗ m) := by
  obtain ⟨e⟩ := nonempty_single_tensor_single_iso (k := k) (ω := (1 : mulCocycles₃ G kˣ)) x y
  exact ⟨(αₗ (single k (1 : mulCocycles₃ G kˣ) x) (single k (1 : mulCocycles₃ G kˣ) y) m).symm ≪≫
    (actionRight (VecG k (1 : mulCocycles₃ G kˣ)) m).mapIso e⟩

omit [Finite G] [IsAlgClosed k] [Preadditive M] [Linear k M]
  [IsExactModuleCategory k (VecG k (1 : mulCocycles₃ G kˣ)) M] in
/-- Acting by `δ_1` changes nothing, up to isomorphism. -/
theorem nonempty_single_one_action_iso (m : M) :
    Nonempty (single k (1 : mulCocycles₃ G kˣ) 1 ⊙ₗ m ≅ m) :=
  ⟨λₗ[VecG k (1 : mulCocycles₃ G kˣ)] m⟩

omit [Finite G] [IsAlgClosed k] [Linear k M]
  [IsExactModuleCategory k (VecG k (1 : mulCocycles₃ G kˣ)) M] in
/-- The orbit of a class of simple objects under the objects `δ_y` is stable under the action
of every `δ_x`: the class of `δ_x ⊙ₗ c` lies in it exactly when the class `c` does. -/
theorem exists_iso_action_single_map_iff (a c : SimpleClass M) (x : G) :
    (∃ y : G, Nonempty (single k (1 : mulCocycles₃ G kˣ) y ⊙ₗ a.out ≅
        (SimpleClass.map (actionLeft M (single k (1 : mulCocycles₃ G kˣ) x)) c).out)) ↔
      ∃ y : G, Nonempty (single k (1 : mulCocycles₃ G kˣ) y ⊙ₗ a.out ≅ c.out) := by
  obtain ⟨ψ⟩ := SimpleClass.nonempty_out_map_iso
    (actionLeft M (single k (1 : mulCocycles₃ G kˣ) x)) c
  constructor
  · rintro ⟨y, ⟨φ⟩⟩
    obtain ⟨e1⟩ := nonempty_single_action_single_iso (k := k) x⁻¹ y a.out
    obtain ⟨e2⟩ := nonempty_single_action_single_iso (k := k) x⁻¹ x c.out
    obtain ⟨e3⟩ := nonempty_single_one_action_iso (k := k) (G := G) c.out
    exact ⟨x⁻¹ * y, ⟨e1.symm ≪≫
      (actionLeft M (single k (1 : mulCocycles₃ G kˣ) x⁻¹)).mapIso (φ ≪≫ ψ) ≪≫ e2 ≪≫
      eqToIso (by rw [inv_mul_cancel]) ≪≫ e3⟩⟩
  · rintro ⟨y, ⟨φ⟩⟩
    obtain ⟨e1⟩ := nonempty_single_action_single_iso (k := k) x y a.out
    exact ⟨x * y, ⟨e1.symm ≪≫
      (actionLeft M (single k (1 : mulCocycles₃ G kˣ) x)).mapIso φ ≪≫ ψ.symm⟩⟩

/-- **Transitivity.** If the endomorphisms of the unit of the dual category are the scalars,
the group permutes the isomorphism classes of simple objects of the module category
transitively. -/
theorem exists_iso_action_single_out
    (hE : ∀ f : 𝟙_ (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M) ⟶ 𝟙_ _, ∃ c : k, f = c • 𝟙 _)
    (a b : SimpleClass M) :
    ∃ y : G, Nonempty (single k (1 : mulCocycles₃ G kˣ) y ⊙ₗ a.out ≅ b.out) := by
  classical
  have : IsSemisimple M := isSemisimple_of_isExactModuleCategory k G
  -- the projector onto the simple objects in the orbit of `a`
  obtain ⟨e, he⟩ := exists_natTrans_of_simpleClass k (𝟭 M) (𝟭 M)
    (fun c => if ∃ y : G, Nonempty (single k (1 : mulCocycles₃ G kˣ) y ⊙ₗ a.out ≅ c.out)
      then 𝟙 c.out else 0)
  -- it commutes with the action of the objects `δ_x`
  have hx : ∀ (x : G) (m : M), e.app (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m) =
      single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ e.app m := by
    intro x
    have : (actionLeft M (single k (1 : mulCocycles₃ G kˣ) x)).Additive :=
      ⟨fun {_ _} {f g} => ActionLinear.actionHomRight_add (k := k) _ f g⟩
    have key : (⟨fun m => e.app ((actionLeft M (single k (1 : mulCocycles₃ G kˣ) x)).obj m),
          fun m m' f => e.naturality _⟩ :
          actionLeft M (single k (1 : mulCocycles₃ G kˣ) x) ⟶ actionLeft M (single k 1 x)) =
        ⟨fun m => (actionLeft M (single k (1 : mulCocycles₃ G kˣ) x)).map (e.app m),
          fun m m' f => by
            rw [← Functor.map_comp, ← Functor.map_comp]
            exact congrArg _ (e.naturality f)⟩ := by
      refine natTrans_ext_of_simpleClass k fun c => ?_
      obtain ⟨ψ⟩ := SimpleClass.nonempty_out_map_iso
        (actionLeft M (single k (1 : mulCocycles₃ G kˣ) x)) c
      have hnat : e.app ((actionLeft M (single k (1 : mulCocycles₃ G kˣ) x)).obj c.out) =
          ψ.inv ≫ e.app (SimpleClass.map (actionLeft M (single k (1 : mulCocycles₃ G kˣ) x)) c).out
            ≫ ψ.hom := by
        have h := e.naturality ψ.hom
        simp only [Functor.id_obj, Functor.id_map] at h
        rw [← h, Iso.inv_hom_id_assoc]
      show e.app ((actionLeft M (single k (1 : mulCocycles₃ G kˣ) x)).obj c.out) =
        (actionLeft M (single k (1 : mulCocycles₃ G kˣ) x)).map (e.app c.out)
      rw [hnat, he, he]
      by_cases hc : ∃ y : G, Nonempty (single k (1 : mulCocycles₃ G kˣ) y ⊙ₗ a.out ≅ c.out)
      · rw [if_pos hc, if_pos ((exists_iso_action_single_map_iff a c x).2 hc), Category.id_comp,
          Iso.inv_hom_id]
        exact (CategoryTheory.Functor.map_id _ _).symm
      · rw [if_neg hc, if_neg fun h => hc ((exists_iso_action_single_map_iff a c x).1 h),
          zero_comp, comp_zero]
        exact (CategoryTheory.Functor.map_zero _ _ _).symm
    exact fun m => congrArg (fun τ => τ.app m) key
  -- so it is a scalar, which is `1` because it is the identity on `a`
  obtain ⟨c₀, hc₀⟩ := exists_eq_smul_id_of_app_single hE e hx
  have hval : ∀ c : SimpleClass M, e.app c.out = c₀ • 𝟙 c.out := fun c => by
    rw [hc₀]
    rfl
  have ha : ∃ y : G, Nonempty (single k (1 : mulCocycles₃ G kˣ) y ⊙ₗ a.out ≅ a.out) :=
    ⟨1, nonempty_single_one_action_iso (k := k) (G := G) a.out⟩
  by_contra hb
  have h0 : c₀ • 𝟙 b.out = 0 := by rw [← hval, he, if_neg hb]
  have hc0 : c₀ = 0 := (smul_eq_zero.1 h0).resolve_right b.id_out_ne_zero
  have h1 : 𝟙 a.out = 0 := by
    have h2 := hval a
    rw [he, if_pos ha, hc0, zero_smul] at h2
    exact h2
  exact a.id_out_ne_zero h1

/-- If the endomorphisms of the unit of the dual category are the scalars, every module
endofunctor that is not a zero object receives a non-zero natural transformation from some
functor `δ_y ⊙ₗ -`. -/
theorem exists_natTrans_single_ne_zero
    (hE : ∀ f : 𝟙_ (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M) ⟶ 𝟙_ _, ∃ c : k, f = c • 𝟙 _)
    (F : ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M) (hF : ¬ IsZero F) :
    ∃ (y : G) (ν : actionLeft M (single k (1 : mulCocycles₃ G kˣ) y) ⟶ F.toFunctor),
      ν ≠ 0 := by
  classical
  have : IsSemisimple M := isSemisimple_of_isExactModuleCategory k G
  -- some simple object is not sent to a zero object
  obtain ⟨a, ha⟩ : ∃ a : SimpleClass M, 𝟙 (F.toFunctor.obj a.out) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hF ((IsZero.iff_id_eq_zero F).2 (ModuleEnd.natTrans_injective F F ?_))
    rw [ModuleEnd.natTrans_zero, ModuleEnd.natTrans_id]
    exact natTrans_ext_of_simpleClass k fun c => hcon c
  -- its image has a simple summand `b`
  obtain ⟨D⟩ := nonempty_decomposition_out k (F.toFunctor.obj a.out)
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (D.total.symm ▸ ha)
  have hι : D.ι j ≠ 0 := fun h => hj (by rw [h, comp_zero])
  -- which is the image of `a` under some `δ_y`
  obtain ⟨y, ⟨φ⟩⟩ := exists_iso_action_single_out hE a (D.idx j)
  have : (actionLeft M (single k (1 : mulCocycles₃ G kˣ) y)).Additive :=
    ⟨fun {_ _} {f g} => ActionLinear.actionHomRight_add (k := k) _ f g⟩
  have : Functor.Linear k (actionLeft M (single k (1 : mulCocycles₃ G kˣ) y)) :=
    ⟨fun {_ _} f r => ActionLinear.actionHomRight_smul r _ f⟩
  let g : (actionLeft M (single k (1 : mulCocycles₃ G kˣ) y)).obj a.out ⟶ F.toFunctor.obj a.out :=
    φ.hom ≫ D.ι j
  obtain ⟨ν, hν⟩ := exists_natTrans_of_simpleClass k
    (actionLeft M (single k (1 : mulCocycles₃ G kˣ) y)) F.toFunctor
    (fun c => if h : c = a then eqToHom (by rw [h]) ≫ g ≫ eqToHom (by rw [h]) else 0)
  refine ⟨y, ν, fun h0 => hι ?_⟩
  have h1 := hν a
  rw [h0, dif_pos rfl, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h1
  exact (cancel_epi φ.hom).1 (by rw [comp_zero]; exact h1.symm)

end VecGModule

end TensorCat
