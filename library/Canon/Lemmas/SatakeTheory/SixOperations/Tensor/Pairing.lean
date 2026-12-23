/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.SixOperations.KashiwaraUnitIso
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.StalkExact
import Canon.Lemmas.SatakeTheory.SixOperations.Tensor.Comparison

/-!
# Tensoring with a section of a bimodule

Let `T` be an `(S, R)`-bimodule on a space and `m` a section of `T` over an open set `U`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite ClassicalLanglands
open ClassicalLanglands.DerivedTensor (ringStalk ringGerm stalkObj moduleGerm moduleStalk)

namespace SatakeTheory.SixOperations

variable {X : TopCat.{u}} {S R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (T : RelativeBimodule (𝟙 X) S.obj R.obj) {U V : Opens X} {x : X}
  (m : T.carrier.obj (op U)) (P P' : PresheafOfModules.{u} R.obj)

/-- `p ↦ m ⊗ p` on sections. -/
def tensorSection : P.obj (op U) →+ (T.sheafTensor.obj P).val.obj (op U) :=
  (((PresheafOfModules.sheafificationAdjunction (R := S) (𝟙 S.obj)).unit.app
    (T.tensor.obj P)).app (op U)).hom.toAddMonoidHom.comp
      (AddMonoidHom.mk' (fun p => T.tmul (M := P) (U := U) ⟨U, le_rfl⟩ m p)
        fun p q => T.tmul_add (M := P) (U := U) ⟨U, le_rfl⟩ m p q)

/-- `q ↦ m ⊗ q` on stalks. -/
def tensorStalk (hx : x ∈ U) : stalkObj P x →+ stalkObj (T.sheafTensor.obj P).val x :=
  (T.sheafTensorStalkEquiv x P).symm.toAddMonoidHom.comp
    (T.stalkTmul (N := stalkObj P ((𝟙 X : X ⟶ X) x)) (T.rightGerm U x hx m))

variable {P}

/-- The two maps agree on germs. -/
theorem tensorStalk_germ (hx : x ∈ U) (p : P.obj (op U)) :
    tensorStalk T m P hx (moduleGerm P U x hx p) =
      moduleGerm (T.sheafTensor.obj P).val U x hx (tensorSection T m P p) :=
  (T.sheafTensorStalkEquiv x P).symm_apply_eq.2
    (((T.sheafTensorStalkEquiv_germ P hx (T.tmul (U := U) ⟨U, le_rfl⟩ m p)).trans
      (T.sectionToStalk_tmul P U hx ⟨U, le_rfl⟩ m p)).symm)

/-- The map on stalks depends on the germ alone. -/
theorem tensorStalk_res (h : V ≤ U) (hx : x ∈ V) (q : stalkObj P x) :
    tensorStalk T (T.res (homOfLE h) m) P hx q = tensorStalk T m P (h hx) q :=
  congrArg (fun t => (T.sheafTensorStalkEquiv x P).symm
    (T.stalkTmul (N := stalkObj P ((𝟙 X : X ⟶ X) x)) t q)) (T.rightGerm_res (homOfLE h) hx m)

variable {m}

/-- An element acting on `m` from the right as another one from the left. -/
theorem tensorSection_smul {r : R.obj.obj (op U)} {s : S.obj.obj (op U)}
    (h : T.act (le_refl U) (MulOpposite.op r) m = s • m) (p : P.obj (op U)) :
    tensorSection T m P (r • p) = s • tensorSection T m P p :=
  (congrArg _ ((T.act_tmul (⟨U, le_rfl⟩ : RelativeBimodule.Nhds (𝟙 X) U) r m p).symm.trans
    ((congrArg (T.tmul (⟨U, le_rfl⟩ : RelativeBimodule.Nhds (𝟙 X) U) · p) h).trans
      (T.smul_tmul (⟨U, le_rfl⟩ : RelativeBimodule.Nhds (𝟙 X) U) s m p).symm))).trans
    ((((PresheafOfModules.sheafificationAdjunction (R := S) (𝟙 S.obj)).unit.app
      (T.tensor.obj P)).app (op U)).hom.map_smul s _)

/-- The map on sections is natural. -/
theorem tensorSection_naturality (φ : P ⟶ P') (p : P.obj (op U)) :
    tensorSection T m P' (φ.app (op U) p) =
      (T.sheafTensor.map φ).val.app (op U) (tensorSection T m P p) :=
  (congrArg ((((PresheafOfModules.sheafificationAdjunction (R := S) (𝟙 S.obj)).unit.app
    (T.tensor.obj P')).app (op U))) (T.tensorMapApp_tmul φ
      (⟨U, le_rfl⟩ : RelativeBimodule.Nhds (𝟙 X) U) m p).symm).trans
    (congrArg (fun g => g.app (op U) (T.tmul (⟨U, le_rfl⟩ : RelativeBimodule.Nhds (𝟙 X) U) m p))
      ((PresheafOfModules.sheafificationAdjunction (R := S) (𝟙 S.obj)).unit.naturality
        (T.tensor.map φ)))

/-- Every germ comes from a section over an open set inside `U`. -/
theorem exists_moduleGerm_le (hx : x ∈ U) (q : stalkObj P x) :
    ∃ (V : Opens X) (_ : V ≤ U) (hxV : x ∈ V) (p : P.obj (op V)), moduleGerm P V x hxV p = q := by
  obtain ⟨V, hxV, p, rfl⟩ := DerivedTensor.exists_moduleGerm_eq q
  exact ⟨V ⊓ U, inf_le_right, ⟨hxV, hx⟩, _, DerivedTensor.moduleGerm_res inf_le_left ⟨hxV, hx⟩ p⟩

/-- The map on stalks is natural. -/
theorem tensorStalk_naturality (hx : x ∈ U) (φ : P ⟶ P') (q : stalkObj P x) :
    tensorStalk T m P' hx ((moduleStalk R.obj x).map φ q) =
      (moduleStalk S.obj x).map (T.sheafTensor.map φ).val (tensorStalk T m P hx q) := by
  obtain ⟨V, h, hxV, p, rfl⟩ := exists_moduleGerm_le hx q
  rw [DerivedTensor.moduleStalk_map_germ, ← tensorStalk_res T m h hxV,
    ← tensorStalk_res T m h hxV, tensorStalk_germ, tensorStalk_germ,
    DerivedTensor.moduleStalk_map_germ, tensorSection_naturality]

/-- An element acting on `m` from the right as another one from the left, on stalks. -/
theorem tensorStalk_smul {r : R.obj.obj (op U)} {s : S.obj.obj (op U)}
    (h : T.act (le_refl U) (MulOpposite.op r) m = s • m) (hx : x ∈ U) (q : stalkObj P x) :
    tensorStalk T m P hx (ringGerm R.obj x U hx r • q) =
      ringGerm S.obj x U hx s • tensorStalk T m P hx q := by
  obtain ⟨V, hV, hxV, p, rfl⟩ := exists_moduleGerm_le hx q
  have h' : T.act (le_refl V) (MulOpposite.op (R.obj.map (homOfLE hV).op r))
      (T.res (homOfLE hV) m) = S.obj.map (homOfLE hV).op s • T.res (homOfLE hV) m :=
    (T.act_map_right (U := V) (homOfLE hV) le_rfl r _).trans
      ((T.res_act (V := U) (homOfLE hV) le_rfl r m).symm.trans
        ((congrArg (T.res (homOfLE hV)) h).trans (T.res_smul _ s m)))
  rw [← tensorStalk_res T m hV hxV, ← tensorStalk_res T m hV hxV,
    ← DerivedTensor.ringGerm_res hV hxV r, ← DerivedTensor.ringGerm_res hV hxV s,
    ← DerivedTensor.moduleGerm_smul, tensorStalk_germ, tensorStalk_germ,
    ← DerivedTensor.moduleGerm_smul, tensorSection_smul T h']

section Generated

variable {A M N : Type u} [Ring A] [AddCommGroup M] [Module Aᵐᵒᵖ M] [AddCommGroup N] [Module A N]
  {e : M} (he : ∀ t : M, ∃ r : A, t = MulOpposite.op r • e)

include he in
/-- If `e` generates, then `e ⊗ q` is zero only if `q` lies in every subgroup that contains the
multiples by the annihilator of `e`. -/
theorem mem_of_tmul_eq_zero (D : AddSubgroup N)
    (hD : ∀ r : A, MulOpposite.op r • e = 0 → ∀ q : N, r • q ∈ D) {q : N}
    (h : BalancedTensorProduct.tmul A e q = 0) : q ∈ D := by
  let π : A →+ M := AddMonoidHom.mk' (fun r => MulOpposite.op r • e) fun r r' => by
    rw [MulOpposite.op_add, add_smul]
  have hπ : Function.Surjective π := fun t => (he t).imp fun _ h => h.symm
  let g : A →+ N →+ N ⧸ D :=
    AddMonoidHom.mk' (fun r => (QuotientAddGroup.mk' D).comp (DistribSMul.toAddMonoidHom N r))
      fun r r' => AddMonoidHom.ext fun q =>
        (congrArg (QuotientAddGroup.mk' D) (add_smul r r' q)).trans (map_add _ _ _)
  have hg : π.ker ≤ g.ker := fun r hr => AddMonoidHom.ext fun q =>
    (QuotientAddGroup.eq_zero_iff _).2 (hD r hr q)
  let φ : M →+ N →+ N ⧸ D := π.liftOfSurjective hπ (Subtype.mk g hg)
  have hφ : ∀ r, φ (π r) = g r := fun r => π.liftOfRightInverse_comp_apply _ _ (Subtype.mk g hg) r
  have hb : ∀ (t : M) (r : A) (q : N), φ (MulOpposite.op r • t) q = φ t (r • q) := fun t r q => by
    obtain ⟨a, rfl⟩ := hπ t
    have : MulOpposite.op r • π a = π (a * r) := (mul_smul (MulOpposite.op r) _ e).symm
    rw [this, hφ, hφ]
    exact congrArg (QuotientAddGroup.mk' D) (mul_smul a r q)
  have h₁ : φ e q = 0 := (congrArg (BalancedTensorProduct.lift φ hb) h).trans (map_zero _)
  have h₂ : π 1 = e := one_smul Aᵐᵒᵖ e
  rw [← h₂, hφ] at h₁
  exact (QuotientAddGroup.eq_zero_iff q).1 ((congrArg (QuotientAddGroup.mk' D)
    (one_smul A q)).symm.trans h₁)

include he in
/-- If `e` generates, then every tensor is one with `e`. -/
theorem exists_tmul_eq (z : BalancedTensorProduct A M N) :
    ∃ q : N, BalancedTensorProduct.tmul A e q = z := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
  have hadd : ∀ q q' : N, BalancedTensorProduct.tmul A e (q + q') =
      BalancedTensorProduct.tmul A e q + BalancedTensorProduct.tmul A e q' := fun q q' => by
    simp only [BalancedTensorProduct.tmul, TensorProduct.tmul_add, Submodule.Quotient.mk_add]
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [BalancedTensorProduct.tmul, TensorProduct.tmul_zero]; rfl⟩
  | tmul t q =>
    obtain ⟨r, rfl⟩ := he t
    exact ⟨r • q, Eq.symm ((Submodule.Quotient.eq
      (BalancedTensorProduct.balancingSubmodule A M N)).2 (Submodule.subset_span ⟨(e, r, q), rfl⟩))⟩
  | add a b ha hb =>
    obtain ⟨q, hq⟩ := ha
    obtain ⟨q', hq'⟩ := hb
    exact ⟨q + q', (hadd q q').trans ((congrArg₂ (· + ·) hq hq').trans (map_add _ _ _).symm)⟩

end Generated

/-- An element regular modulo others on the ring is so on projective modules. -/
theorem IsRegularModulo.of_projective {A M ι : Type*} [Ring A] [AddCommGroup M] [Module A M]
    [Module.Projective A M] [Fintype ι] {a : ι → A} {b : A} (h : IsRegularModulo a b) :
    IsSMulRegularModulo M a b := fun m ⟨y, hy⟩ => by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 (inferInstance : Module.Projective A M)
  have hz : ∀ i, ∃ z : ι → A, s m i = ∑ l, a l • z l := fun i => h _ ⟨fun l => s (y l) i, by
    have := congrArg (fun t => s t i) hy
    simpa only [map_smul, map_sum, Finsupp.smul_apply, Finsupp.finsetSum_apply] using this⟩
  choose z hz using hz
  refine ⟨fun l => ∑ i ∈ (s m).support, z i l • i, ?_⟩
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← smul_eq_mul, ← hz]
  exact (LinearMap.congr_fun hs m).symm

section Functors

variable {R₀ : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {Z : Type u} [Ring Z] (σ : Z →+* R₀.obj (op U))

/-- Sections over `U`, as modules over a ring mapping to the sections of the ring. -/
abbrev sectionsOver : PresheafOfModules.{u} R₀ ⥤ ModuleCat.{u} Z :=
  PresheafOfModules.evaluation R₀ (op U) ⋙ ModuleCat.restrictScalars σ

/-- Stalks at a point of `U`, as modules over that ring. -/
abbrev stalkOver (hx : x ∈ U) : PresheafOfModules.{u} R₀ ⥤ ModuleCat.{u} Z :=
  moduleStalk R₀ x ⋙ ModuleCat.restrictScalars ((ringGerm R₀ x U hx).comp σ)

/-- Germs, from sections to stalks. -/
def germOver (hx : x ∈ U) : sectionsOver σ ⟶ stalkOver σ hx where
  app P := ModuleCat.ofHom (X := (sectionsOver σ).obj P) (Y := (stalkOver σ hx).obj P)
    { toFun := fun p : P.obj (op U) => moduleGerm P U x hx p
      map_add' := map_add (moduleGerm P U x hx)
      map_smul' := fun _ (p : P.obj (op U)) => DerivedTensor.moduleGerm_smul hx _ p }
  naturality _ _ φ := ModuleCat.hom_ext (LinearMap.ext fun p =>
    (DerivedTensor.moduleStalk_map_germ φ hx p).symm)

instance : (sectionsOver σ).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun S hS =>
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
      ((DerivedTensor.exact_iff_forall_function_exact S).1 hS (op U))

instance (hx : x ∈ U) : (stalkOver σ hx).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun S hS => by
    have := DerivedTensor.preservesHomology_moduleStalk (R := R₀) (y := x)
    exact (ShortComplex.exact_iff_exact_map_forget₂ _).2
      ((ShortComplex.exact_iff_exact_map_forget₂ (S.map (moduleStalk R₀ x))).1 (hS.map _))

instance (τ : Z →+* S.obj.obj (op U)) :
    PreservesFiniteLimits (SheafOfModules.forget.{u} S ⋙ sectionsOver τ) := by
  have : PreservesFiniteLimits (ModuleCat.restrictScalars.{u} τ) :=
    ⟨fun J _ _ => ⟨fun {F} => ModuleCat.preservesLimit_restrictScalars _ F⟩⟩
  infer_instance

instance (τ : Z →+* S.obj.obj (op U)) (hx : x ∈ U) :
    (SheafOfModules.forget.{u} S ⋙ stalkOver τ hx).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun _ hK =>
    (ShortComplex.exact_iff_exact_map_forget₂ _).2 (hK.map (SheafOfModules.stalkAb S x))

variable {σ} {z : Z} (hz : σ z = 0) (P : PresheafOfModules.{u} R₀)

include hz in
/-- An element mapping to zero kills the sections. -/
theorem smul_sectionsOver_eq_zero (p : (sectionsOver σ).obj P) : z • p = 0 :=
  (congrArg (· • (show P.obj (op U) from p)) hz).trans (zero_smul _ _)

include hz in
/-- An element mapping to zero kills the stalks. -/
theorem smul_stalkOver_eq_zero (hx : x ∈ U) (q : (stalkOver σ hx).obj P) : z • q = 0 :=
  (congrArg (fun r => ringGerm R₀ x U hx r • (show stalkObj P x from q)) hz).trans
    ((congrArg (· • (show stalkObj P x from q)) (map_zero _)).trans (zero_smul _ _))

end Functors

section Koszul

variable {Z : Type u} [Ring Z] {n : ℕ} (a : Fin n → Subring.center Z) (σ : Z →+* R.obj.obj (op U))
  (τ : Z →+* S.obj.obj (op U)) (m)

/-- At `x` the section `m` generates `T`, the central elements `aₗ` form a regular sequence, and up
to the scalar `η` they generate the annihilator of `m`. -/
structure IsKoszulAt (η : Z) (hx : x ∈ U) : Prop where
  generates (t : T.RightStalk x) :
    ∃ r : ringStalk R.obj ((𝟙 X : X ⟶ X) x), t = MulOpposite.op r • T.rightGerm U x hx m
  fixes (r : ringStalk R.obj ((𝟙 X : X ⟶ X) x)) (hr : MulOpposite.op r • T.rightGerm U x hx m = 0) :
    ∃ z : Fin n → ringStalk R.obj x, ringGerm R.obj x U hx (σ η) * (show ringStalk R.obj x from r) -
      (show ringStalk R.obj x from r) = ∑ l, ringGerm R.obj x U hx (σ (a l)) * z l
  regular (j : Fin n) : IsRegularModulo
    (fun l : {l // l < j} => ringGerm R.obj x U hx (σ (a l.1))) (ringGerm R.obj x U hx (σ (a j)))

/-- An equation between multiples, on a module. -/
theorem smul_smul_sub_eq_sum {A M ι : Type*} [Ring A] [AddCommGroup M] [Module A M] [Fintype ι]
    {e r : A} {a z : ι → A} (h : e * r - r = ∑ l, a l * z l) (q : M) :
    e • r • q - r • q = ∑ l, a l • z l • q := by
  simp only [smul_smul, ← Finset.sum_smul, ← h, sub_smul]

variable {T a σ m} in
/-- Up to `η` the kernel of `q ↦ m ⊗ q` on stalks is generated by the `aₗ`. -/
theorem IsKoszulAt.exists_eq_sum {η : Z} {hx : x ∈ U} (h : IsKoszulAt T m a σ η hx)
    {q : stalkObj P x} (hq : tensorStalk T m P hx q = 0) :
    ∃ y : Fin n → stalkObj P x, ringGerm R.obj x U hx (σ η) • q - q =
      ∑ l, ringGerm R.obj x U hx (σ (a l)) • y l := by
  let g : ringStalk R.obj x := ringGerm R.obj x U hx (σ η)
  let N := stalkObj P x
  let D : AddSubgroup N :=
    { carrier := {q | ∃ y : Fin n → N, g • q - q = ∑ l, ringGerm R.obj x U hx (σ (a l)) • y l}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro q q' ⟨y, hy⟩ ⟨y', hy'⟩
        refine ⟨y + y', ?_⟩
        simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, ← hy, ← hy']
        abel
      neg_mem' := by
        rintro q ⟨y, hy⟩
        refine ⟨-y, ?_⟩
        simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, ← hy]
        abel }
  refine mem_of_tmul_eq_zero (M := T.RightStalk x) (A := ringStalk R.obj ((𝟙 X : X ⟶ X) x))
    (N := stalkObj P ((𝟙 X : X ⟶ X) x)) h.generates D (fun r hr q => ?_)
    ((T.sheafTensorStalkEquiv x P).symm.map_eq_zero_iff.1 hq)
  obtain ⟨z, hz⟩ := h.fixes r hr
  exact ⟨fun l => z l • (show N from q), smul_smul_sub_eq_sum hz (show N from q)⟩

variable {T a σ m} in
/-- Every germ of the tensor product is one with `m`. -/
theorem IsKoszulAt.surjective_tensorStalk {η : Z} {hx : x ∈ U} (h : IsKoszulAt T m a σ η hx) :
    Function.Surjective (tensorStalk T m P hx) := fun y =>
  (exists_tmul_eq (N := stalkObj P ((𝟙 X : X ⟶ X) x)) h.generates
    (T.sheafTensorStalkEquiv x P y)).imp fun _ hq => (AddEquiv.symm_apply_eq _).2 hq

variable {σ τ m} in
/-- `p ↦ m ⊗ p` on sections, as a map of functors. -/
def tensorSectionTrans (hm : ∀ z, T.act (le_refl U) (MulOpposite.op (σ z)) m = τ z • m) :
    sectionsOver σ ⟶ T.sheafTensor ⋙ SheafOfModules.forget S ⋙ sectionsOver τ where
  app P := ModuleCat.ofHom (X := (sectionsOver σ).obj P)
    (Y := (sectionsOver τ).obj (T.sheafTensor.obj P).val)
    { toFun := fun p : P.obj (op U) => tensorSection T m P p
      map_add' := map_add (tensorSection T m P)
      map_smul' := fun z (p : P.obj (op U)) => tensorSection_smul T (hm z) p }
  naturality _ P' φ := ModuleCat.hom_ext (LinearMap.ext fun p =>
    tensorSection_naturality (m := m) T P' φ p)

variable {σ τ m} in
/-- `q ↦ m ⊗ q` on stalks, as a map of functors. -/
def tensorStalkTrans (hm : ∀ z, T.act (le_refl U) (MulOpposite.op (σ z)) m = τ z • m)
    (hx : x ∈ U) :
    stalkOver σ hx ⟶ T.sheafTensor ⋙ SheafOfModules.forget S ⋙ stalkOver τ hx where
  app P := ModuleCat.ofHom (X := (stalkOver σ hx).obj P)
    (Y := (stalkOver τ hx).obj (T.sheafTensor.obj P).val)
    { toFun := fun q : stalkObj P x => tensorStalk T m P hx q
      map_add' := map_add (tensorStalk T m P hx)
      map_smul' := fun z (q : stalkObj P x) => tensorStalk_smul T (hm z) hx q }
  naturality _ P' φ := ModuleCat.hom_ext (LinearMap.ext fun q =>
    tensorStalk_naturality (m := m) T P' hx φ q)

variable {σ τ m} in
/-- **The cohomology of a tensor product with a bimodule by a Koszul complex.**  For a resolution
`Q` of `E` with projective stalks, the Koszul complex of a module `L` over the sections of `E` maps
to the sections of the cohomology of `T ⊗ Q`.  At every point where `m` is a Koszul section and `L`
gives the stalk of `E` up to a set of scalars, it gives the stalk of that cohomology. -/
theorem exists_koszulComparison
    (hm : ∀ z, T.act (le_refl U) (MulOpposite.op (σ z)) m = τ z • m) (ha : ∀ l, τ (a l) = 0)
    {Q : CochainComplex (PresheafOfModules.{u} R.obj) ℤ} {E : PresheafOfModules.{u} R.obj}
    (ε : Q ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj E) [QuasiIso ε]
    (hQ : ∀ p x, Projective ((moduleStalk R.obj x).obj (Q.X p)))
    {L : ModuleCat.{u} Z} (ν : L ⟶ (sectionsOver σ).obj E) (i : ℤ) :
    ∃ ψ : (CochainComplex.scalarCone a
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj L)).homology i ⟶
        (sectionsOver τ).obj
          (((T.sheafTensor.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q).homology i).val,
      ∀ {x : X} (hx : x ∈ U) {D : Submonoid Z} {η : Z}, (∀ s ∈ D, ∀ t ∈ D, Commute s t) →
        τ η = 0 → IsKoszulAt T m a σ η hx →
        CochainComplex.BijectiveUpTo D (ν ≫ (germOver σ hx).app E) →
        (∀ y, ∃ s ∈ D, ∃ v, (germOver τ hx).app _ (ψ v) = s • y) ∧
          ∀ v, (germOver τ hx).app _ (ψ v) = 0 → ∃ s ∈ D, s • η • v = s • v := by
  refine ⟨koszulComparison a (F := sectionsOver σ) (T := T.sheafTensor)
    (G := SheafOfModules.forget S ⋙ sectionsOver τ) (tensorSectionTrans T hm)
    (fun l P z => (((tensorSectionTrans T hm).app P).hom.map_smul (a l : Z) z).trans
      (smul_sectionsOver_eq_zero (ha l) _ _)) ε ν i, fun {x} hx {D η} hD hη h hν => ?_⟩
  have hproj : ∀ p, Module.Projective (ringStalk R.obj x) (stalkObj (Q.X p) x) := fun p =>
    (IsProjective.iff_projective ((moduleStalk R.obj x).obj (Q.X p))).2 (hQ p x)
  exact koszulComparison_localisation a (F := sectionsOver σ) (T := T.sheafTensor)
    (G := SheafOfModules.forget S ⋙ sectionsOver τ) (tensorSectionTrans T hm) _ ε ν
    (F' := stalkOver σ hx) (G' := SheafOfModules.forget S ⋙ stalkOver τ hx) (germOver σ hx)
    (Functor.whiskerLeft (SheafOfModules.forget S) (germOver τ hx)) (tensorStalkTrans T hm hx)
    (fun l P q => (((tensorStalkTrans T hm hx).app P).hom.map_smul (a l : Z) q).trans
      (smul_stalkOver_eq_zero (ha l) _ hx _))
    (fun P => ModuleCat.hom_ext (LinearMap.ext fun p => (tensorStalk_germ T m hx p).symm)) hD hν
    (fun p j => (h.regular j).of_projective (M := stalkObj (Q.X p) x))
    (fun p => h.surjective_tensorStalk (P := Q.X p))
    (fun p q hq => h.exists_eq_sum (P := Q.X p) hq)
    (fun N y => smul_stalkOver_eq_zero hη _ hx y) i

end Koszul

end SatakeTheory.SixOperations
