import Canon.Other.Proofs.HopfAlgebra.ModuleCategory
import Canon.Other.Proofs.Lemmas.HopfAlgebra.Involutory.Average
import Canon.Other.Proofs.Lemmas.StateSum.SimpleFamily
import Canon.Other.Proofs.QuantumInvariant.StateSum.FusionCategory
import Mathlib.CategoryTheory.Simple

/-!
# Modules over an involutory Hopf algebra

With the pivotal element `1` the modules of finite dimension over an involutory Hopf algebra of
invertible dimension have the linear-algebra trace as their categorical trace. When the simple
modules have scalar endomorphisms they form a finite semisimple spherical category whose dimension
is that of the algebra.
-/

open CategoryTheory MonoidalCategory

namespace Canon.InvolutoryHopf

noncomputable section

universe u v

variable {k : Type u} [Field k] {A : Type v} [Ring A] [HopfAlgebra k A]

/-- In an involutory Hopf algebra the unit is a pivotal element. -/
theorem isPivotalElement_one [IsInvolutoryHopf k A] : IsPivotalElement k (1 : A) :=
  ⟨IsGroupLikeElem.one, fun x => by rw [IsInvolutoryHopf.antipode_antipode, one_mul, mul_one]⟩

/-- A linear map over the algebra as a morphism of modules. -/
def moduleHom {X Y : FinDimModule k A} (L : X →ₗ[A] Y) : X ⟶ Y :=
  (FinDimModule.homEquiv X Y).symm L

/-- A submodule as an object of the category. -/
def submoduleObj {X : FinDimModule k A} (S : Submodule A X) : FinDimModule k A :=
  haveI : FiniteDimensional k S := inferInstanceAs (FiniteDimensional k (S.restrictScalars k))
  FinDimModule.of k A S

/-- The identity, as a linear map from a submodule to its object. -/
def toSubmoduleObj {X : FinDimModule k A} (S : Submodule A X) : S ≃ₗ[A] submoduleObj S where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A linear bijection over the algebra is an isomorphism of modules. -/
def moduleIso {X Y : FinDimModule k A} (e : X ≃ₗ[A] Y) : X ≅ Y :=
  FinDimModule.isoMk (e.restrictScalars k).toFGModuleCatIso fun a =>
    LinearMap.ext fun x => e.map_smul a x

/-- A simple object is a simple module. -/
theorem isSimpleModule_of_simple (X : FinDimModule k A) [Simple X] : IsSimpleModule A X := by
  have : Nontrivial X := by
    by_contra hX
    rw [not_nontrivial_iff_subsingleton] at hX
    exact id_nonzero X (FinDimModule.hom_ext (FGModuleCat.hom_ext (LinearMap.ext fun x =>
      Subsingleton.elim _ _)))
  refine isSimpleModule_iff _ _ |>.2 ⟨fun S => or_iff_not_imp_left.2 fun hS => ?_⟩
  let L : submoduleObj S →ₗ[A] X := S.subtype ∘ₗ (toSubmoduleObj S).symm.toLinearMap
  let i := moduleHom L
  have : Mono i := ⟨fun {Z} u v huv => FinDimModule.hom_ext <| FGModuleCat.hom_ext <|
    LinearMap.ext fun z => Subtype.ext (congrArg (fun m => m.hom.hom.hom z) huv)⟩
  have hne : i ≠ 0 := fun h0 => hS ((Submodule.eq_bot_iff S).2 fun x hx =>
    congrArg (fun m => m.hom.hom.hom (toSubmoduleObj S ⟨x, hx⟩)) h0)
  have := isIso_of_mono_of_nonzero hne
  refine Submodule.eq_top_iff'.2 fun x => ?_
  let z : S := id ((inv i).hom.hom.hom x)
  have hx : (z : X) = x := congrArg (fun m => m.hom.hom.hom x) (IsIso.inv_hom_id i)
  exact hx ▸ z.2

/-- A simple module is a simple object. -/
theorem simple_of_isSimpleModule (X : FinDimModule k A) [IsSimpleModule A X] : Simple X := by
  refine ⟨fun {Y} f _ => ⟨fun hi hf0 => ?_, fun hf0 => ?_⟩⟩
  · subst hf0
    have h1 : 𝟙 X = 0 := by rw [← IsIso.inv_hom_id (0 : Y ⟶ X), Limits.comp_zero]
    have := IsSimpleModule.nontrivial A X
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    exact hx (congrArg (fun m => m.hom.hom.hom x) h1)
  · let L : Y →ₗ[A] X := FinDimModule.homEquiv Y X f
    have hsurj : Function.Surjective L := (LinearMap.surjective_or_eq_zero L).resolve_right
      fun hs => hf0 ((FinDimModule.homEquiv Y X).injective hs)
    have hinj : Function.Injective L := by
      refine LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun y hy => ?_)
      let S := LinearMap.ker L
      let ι := moduleHom (S.subtype ∘ₗ (toSubmoduleObj S).symm.toLinearMap)
      have h0 : ι ≫ f = 0 ≫ f := FinDimModule.hom_ext <| FGModuleCat.hom_ext <|
        LinearMap.ext fun z => ((toSubmoduleObj S).symm z).2.trans (map_zero L).symm
      exact congrArg (fun m => m.hom.hom.hom (toSubmoduleObj S ⟨y, hy⟩)) ((cancel_mono f).1 h0)
    have he : f = (moduleIso (LinearEquiv.ofBijective L ⟨hinj, hsurj⟩)).hom :=
      FinDimModule.hom_ext (FGModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
    rw [he]
    infer_instance

section Regular

variable [FiniteDimensional k A]

variable (k A) in
/-- The regular module, on coordinates in a basis so as to live in the universe of the field. -/
def regular : FinDimModule k A :=
  ⟨FGModuleCat.of k (Fin (Module.finrank k A) → k),
    ((Module.finBasis k A).equivFun.conjAlgEquiv k).toAlgHom.comp (Algebra.lmul k A)⟩

variable (k A) in
/-- The algebra as the space of the regular module. -/
def toRegular : A ≃ₗ[k] regular k A :=
  (Module.finBasis k A).equivFun

theorem regular_action (a b : A) :
    (regular k A).action a (toRegular k A b) = toRegular k A (a * b) := by
  show (Module.finBasis k A).equivFun
    (a * (Module.finBasis k A).equivFun.symm ((Module.finBasis k A).equivFun b)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- Morphisms from the regular module are the elements of the module. -/
def regularHomEquiv (X : FinDimModule k A) : (regular k A ⟶ X) ≃ₗ[k] X where
  toFun f := f.hom.hom.hom (toRegular k A 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨FGModuleCat.ofHom
      (X.action.toLinearMap.flip x ∘ₗ (toRegular k A).symm.toLinearMap), fun a => by
    refine LinearMap.ext fun w => ?_
    obtain ⟨b, rfl⟩ := (toRegular k A).surjective w
    show X.action ((toRegular k A).symm ((regular k A).action a (toRegular k A b))) x =
      X.action a (X.action ((toRegular k A).symm (toRegular k A b)) x)
    rw [regular_action, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, map_mul]
    rfl⟩
  left_inv f := FinDimModule.hom_ext <| FGModuleCat.hom_ext <| LinearMap.ext fun w => by
    obtain ⟨b, rfl⟩ := (toRegular k A).surjective w
    show X.action ((toRegular k A).symm (toRegular k A b)) (f.hom.hom.hom (toRegular k A 1)) = _
    rw [LinearEquiv.symm_apply_apply]
    refine (FinDimModule.comm_apply f b (toRegular k A 1)).symm.trans
      (congrArg f.hom.hom.hom ?_)
    rw [regular_action, mul_one]
  right_inv x := by
    show X.action ((toRegular k A).symm (toRegular k A 1)) x = x
    rw [LinearEquiv.symm_apply_apply, map_one]
    rfl

end Regular

variable [IsInvolutoryHopf k A]

/-- With the pivotal element `1` the trace is the trace of linear algebra. -/
theorem catTrace_apply_one (X : FinDimModule k A) (f : X ⟶ X) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
    ((catTrace f).hom.hom.hom (1 : k) : k) = LinearMap.trace k X f.hom.hom.hom := by
  let := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
  refine (FGModuleCatPivotal.catTrace_eq_trace k X.toFGModuleCat
    (f.hom ≫ FGModuleCat.ofHom (X.action 1))).trans ?_
  rw [map_one]
  rfl

/-- With the pivotal element `1` the category is spherical. -/
theorem isSpherical :
    letI := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
    IsSpherical (FinDimModule k A) := by
  let := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
  refine ⟨fun {X} f => FinDimModule.hom_ext (FGModuleCat.hom_ext (LinearMap.ext_ring ?_))⟩
  refine (catTrace_apply_one X f).trans ?_
  let e : X.toFGModuleCat ≅ X.toFGModuleCat :=
    (LinearEquiv.ofBijective (X.action 1)
      ((Module.End.isUnit_iff _).1 (isUnit_one.map X.action))).toFGModuleCatIso
  have he : e.inv = 𝟙 _ := e.inv_ext (FGModuleCat.hom_ext (LinearMap.ext fun x => by
    show X.action 1 x = x
    rw [map_one]
    rfl))
  symm
  refine Eq.trans ?_ ((FGModuleCatPivotal.rightCatTrace_eq_trace k X.toFGModuleCat
    (e.inv ≫ f.hom)).trans ?_)
  · rfl
  · rw [he, Category.id_comp]

omit [IsInvolutoryHopf k A] in
/-- The scalars are the endomorphisms of the trivial module. -/
theorem unit_bijective :
    Function.Bijective fun c : k => c • 𝟙 (𝟙_ (FinDimModule k A)) := by
  refine ⟨fun c d h => ?_, fun f => ⟨f.hom.hom.hom (1 : k), ?_⟩⟩
  · have h1 : c * 1 = d * 1 := congrArg (fun m => (m.hom.hom.hom (1 : k) : k)) h
    simpa using h1
  · refine FinDimModule.hom_ext (FGModuleCat.hom_ext (LinearMap.ext_ring ?_))
    exact mul_one _

omit [IsInvolutoryHopf k A] in
/-- The trivial module is simple. -/
theorem simple_tensorUnit : Simple (𝟙_ (FinDimModule k A)) := by
  have : IsSimpleModule A (𝟙_ (FinDimModule k A)) := by
    have : Nontrivial (𝟙_ (FinDimModule k A) : FinDimModule k A) :=
      inferInstanceAs (Nontrivial k)
    refine isSimpleModule_iff _ _ |>.2 ⟨fun S => ?_⟩
    exact (eq_bot_or_eq_top (show Submodule k k from S.restrictScalars k)).imp
      (Submodule.restrictScalars_eq_bot_iff k A _).1 (Submodule.restrictScalars_eq_top_iff k A _).1
  exact simple_of_isSimpleModule _

variable [FiniteDimensional k A] [NeZero (Module.finrank k A : k)]

/-- No non-zero morphism has all its traces zero. -/
theorem isNondegenerateSpherical :
    letI := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
    IsNondegenerateSpherical (FinDimModule k A) := by
  let := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
  intro X Y f hf
  by_contra hne
  obtain ⟨g, hg, htr⟩ := exists_trace_comp_eq_one Y.action X.action f.hom.hom.hom
    (fun a => f.comm a) fun h => hne (FinDimModule.hom_ext (FGModuleCat.hom_ext h))
  let g' : Y ⟶ X := ⟨FGModuleCat.ofHom g, fun a => (hg a).symm⟩
  refine zero_ne_one (α := k) (Eq.trans ?_ ((catTrace_apply_one Y (g' ≫ f)).trans htr))
  rw [hf g']
  rfl

omit [IsInvolutoryHopf k A] [FiniteDimensional k A] [NeZero (Module.finrank k A : k)] in
/-- A non-zero linear map of simple modules is an isomorphism of them. -/
theorem nonempty_iso {X Y : FinDimModule k A} [IsSimpleModule A X] [IsSimpleModule A Y]
    {L : X →ₗ[A] Y} (hL : L ≠ 0) : Nonempty (X ≅ Y) :=
  ⟨moduleIso (LinearEquiv.ofBijective L (LinearMap.bijective_of_ne_zero hL))⟩

/-- Finitely many simple modules split every module when their endomorphisms are scalars. -/
theorem exists_isSplittingFamily
    (hEnd : ∀ X : FinDimModule k A, Simple X → HasScalarEnd_o k X) :
    ∃ (n : ℕ) (J : Fin n → FinDimModule k A), IsSplittingFamily k J := by
  classical
  have hss : ∀ X : FinDimModule k A, IsSemisimpleModule A X := fun X =>
    isSemisimpleModule (k := k)
  have hfin : ∀ X : FinDimModule k A, Module.Finite A X := fun X =>
    Module.Finite.of_restrictScalars_finite k A X
  obtain ⟨n, S, e, hS⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp A (regular k A)
  let T : Fin n → FinDimModule k A := fun i => submoduleObj (S i)
  have hT : ∀ i, IsSimpleModule A (T i) := fun i => IsSimpleModule.congr (toSubmoduleObj (S i)).symm
  let r : Setoid (Fin n) :=
    ⟨fun i j => Nonempty (T i ≅ T j), fun i => ⟨Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩,
      fun ⟨e⟩ ⟨e'⟩ => ⟨e ≪≫ e'⟩⟩
  let q : Fin (Fintype.card (Quotient r)) ≃ Quotient r := (Fintype.equivFin _).symm
  let J := fun a => T (q a).out
  have hJ : ∀ a, IsSimpleModule A (J a) := fun a => hT _
  have hsimple : ∀ a, Simple (J a) := fun a => simple_of_isSimpleModule _
  have hcover : ∀ X : FinDimModule k A, IsSimpleModule A X → ∃ a, Nonempty (X ≅ J a) := by
    intro X hX
    have := IsSimpleModule.nontrivial A X
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    let L : regular k A →ₗ[A] X := FinDimModule.homEquiv _ _ ((regularHomEquiv X).symm x)
    have hL : L ≠ 0 := fun h => hx (((regularHomEquiv X).apply_symm_apply x).symm.trans
      (LinearMap.congr_fun h (toRegular k A 1)))
    obtain ⟨i, hi⟩ : ∃ i, L ∘ₗ e.symm.toLinearMap ∘ₗ DFinsupp.lsingle i ≠ 0 := by
      by_contra! hall
      refine hL (LinearMap.ext fun w => ?_)
      have : L ∘ₗ e.symm.toLinearMap = 0 := DFinsupp.lhom_ext fun i y =>
        LinearMap.congr_fun (hall i) y
      simpa using LinearMap.congr_fun this (e w)
    have := hT i
    obtain ⟨iso⟩ := nonempty_iso (L := (L ∘ₗ e.symm.toLinearMap ∘ₗ DFinsupp.lsingle i) ∘ₗ
      (toSubmoduleObj (S i)).symm.toLinearMap) fun h => hi (LinearMap.ext fun y =>
        LinearMap.congr_fun h (toSubmoduleObj (S i) y))
    obtain ⟨iso'⟩ := Quotient.mk_out (s := r) i
    exact ⟨q.symm ⟦i⟧, ⟨iso.symm ≪≫ iso'.symm ≪≫
      eqToIso (congrArg (fun c => T (Quotient.out c)) (q.apply_symm_apply ⟦i⟧).symm)⟩⟩
  refine ⟨_, J, ?_⟩
  constructor
  · intro a b hab f
    by_contra hf
    have := hJ a
    have := hJ b
    obtain ⟨iso⟩ := nonempty_iso (L := FinDimModule.homEquiv _ _ f) fun h =>
      hf ((FinDimModule.homEquiv _ _).injective h)
    refine hab (q.injective ?_)
    rw [← Quotient.out_eq (q a), ← Quotient.out_eq (q b)]
    exact Quotient.sound ⟨iso⟩
  · exact fun a f => ⟨_, ((hEnd (J a) (hsimple a)).bijective_smul_id.2 f).choose_spec.symm⟩
  · exact fun a => have := hsimple a; id_nonzero (J a)
  · intro X
    obtain ⟨m, U, d, hU⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp A X
    let π : ∀ j, X ⟶ submoduleObj (U j) := fun j =>
      moduleHom ((toSubmoduleObj (U j)).toLinearMap ∘ₗ DFinsupp.lapply j ∘ₗ d.toLinearMap)
    let ι : ∀ j, submoduleObj (U j) ⟶ X := fun j =>
      moduleHom (d.symm.toLinearMap ∘ₗ DFinsupp.lsingle j ∘ₗ
        (toSubmoduleObj (U j)).symm.toLinearMap)
    have hsum : ∑ j, π j ≫ ι j = 𝟙 X := by
      refine (FinDimModule.homEquiv X X).injective (LinearMap.ext fun x => ?_)
      have hadd : ∀ (s : Finset (Fin m)),
          FinDimModule.homEquiv X X (∑ j ∈ s, π j ≫ ι j) x =
            ∑ j ∈ s, d.symm (DFinsupp.single j (d x j)) := fun s => by
        induction s using Finset.induction_on with
        | empty => rfl
        | insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]
          rfl
      rw [hadd, ← map_sum]
      refine (congrArg d.symm ?_).trans (d.symm_apply_apply x)
      exact DFinsupp.ext fun j => by simp [DFinsupp.finsetSum_apply]
    rw [← hsum]
    refine Submodule.sum_mem _ fun j _ => Submodule.subset_span ?_
    obtain ⟨a, ⟨iso⟩⟩ := hcover (submoduleObj (U j))
      (IsSimpleModule.congr (toSubmoduleObj (U j)).symm)
    exact ⟨a, π j ≫ iso.hom, iso.inv ≫ ι j, by simp⟩

/-- The modules form a finite semisimple spherical category. -/
theorem isFiniteSemisimpleSpherical
    (hEnd : ∀ X : FinDimModule k A, Simple X → HasScalarEnd_o k X) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
    IsFiniteSemisimpleSpherical k (FinDimModule k A) := by
  let := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
  exact
    { toIsSpherical := isSpherical
      finiteDimensional := fun X Y => Module.Finite.of_injective
        ({ toFun := fun f => f.hom.hom.hom, map_add' := fun _ _ => rfl,
           map_smul' := fun _ _ => rfl } : (X ⟶ Y) →ₗ[k] (X →ₗ[k] Y))
        fun _ _ h => FinDimModule.hom_ext (FGModuleCat.hom_ext h)
      unit_bijective := unit_bijective
      nondegenerate := isNondegenerateSpherical
      exists_completeSimpleFamily := by
        obtain ⟨n, J, hJ⟩ := exists_isSplittingFamily hEnd
        exact ⟨n, J, hJ.isCompleteSimpleFamily k⟩ }

/-- The dimension of the category is the dimension of the algebra. -/
theorem categoryDimension_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hEnd : ∀ X : FinDimModule k A, Simple X → HasScalarEnd_o k X) {J : ι → FinDimModule k A}
    (hJ : IsCompleteSimpleFamily k J) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
    haveI := isFiniteSemisimpleSpherical hEnd
    StateSum.categoryDimension k J hJ = (Module.finrank k A : k) := by
  let := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
  have := isFiniteSemisimpleSpherical hEnd
  have hq : ∀ a, qdim k (J a) = (Module.finrank k (J a) : k) := fun a => by
    refine endScalar_eq_iff.2 (FinDimModule.hom_ext (FGModuleCat.hom_ext (LinearMap.ext_ring ?_)))
    refine Eq.trans ?_ (mul_one _).symm
    rw [← catTrace_id, catTrace_apply_one]
    exact LinearMap.trace_id k (J a)
  have hnat : Module.finrank k A = ∑ a, Module.finrank k (J a) * Module.finrank k (J a) := by
    calc Module.finrank k A = Module.finrank k (regular k A ⟶ regular k A) := by
          rw [(regularHomEquiv (regular k A)).finrank_eq, ← (toRegular k A).finrank_eq]
      _ = _ := hJ.finrank_hom _ _
      _ = _ := Finset.sum_congr rfl fun a _ => by
          rw [StateSum.finrank_hom_comm (k := k) (J a) (regular k A),
            (regularHomEquiv (J a)).finrank_eq]
  rw [StateSum.categoryDimension, StateSum.familyDimension, hnat, Nat.cast_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [hq a, Nat.cast_mul, pow_two]

end

end Canon.InvolutoryHopf
