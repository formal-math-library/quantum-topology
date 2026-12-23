import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.RingTheory.Ideal.Maps

/-!
# Reduction of modules modulo a central regular element

Let `π : A → B` be a surjective homomorphism of rings whose kernel is `f A` for a central
element `f` which is not a zero divisor.  For an `A`-module `K` on which `f` is injective and a
`B`-module `W`, restriction along `π` gives `Ext^n_B(K/fK, W) ≅ Ext^n_A(K, W)`.

## Main results

* `IsCentralQuotient`: the hypotheses on `π` and `f`.
* `IsCentralQuotient.reduce`: the functor `K ↦ K/fK`.
* `IsCentralQuotient.reduceExt_bijective`: the comparison of `Ext` groups.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits

namespace ModuleCat

variable {A B : Type u} [Ring A] [Ring B] (π : A →+* B)

instance preservesFiniteLimits_restrictScalars :
    PreservesFiniteLimits (ModuleCat.restrictScalars.{u} π) :=
  ⟨fun _ _ _ => ⟨inferInstance⟩⟩

instance preservesFiniteColimits_restrictScalars :
    PreservesFiniteColimits (ModuleCat.restrictScalars.{u} π) :=
  ⟨fun _ _ _ => ⟨inferInstance⟩⟩

/-- A ring homomorphism as a map of modules over its source. -/
def ringMap : ModuleCat.of A A ⟶ (ModuleCat.restrictScalars π).obj (ModuleCat.of B B) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars π).obj (ModuleCat.of B B))
    { toFun := fun a => π a
      map_add' := π.map_add
      map_smul' := fun a b => π.map_mul a b }

@[simp]
theorem ringMap_apply (a : A) : ringMap π a = π a :=
  rfl

end ModuleCat

variable {A B : Type u} [Ring A] [Ring B] {π : A →+* B} {f : A}

/-- `π` presents its target as the quotient of its source by the central regular element `f`. -/
structure IsCentralQuotient (π : A →+* B) (f : A) : Prop where
  /-- The map is onto. -/
  surjective : Function.Surjective π
  /-- The element is central. -/
  commute : ∀ a, f * a = a * f
  /-- The element is not a zero divisor. -/
  regular : ∀ a, f * a = 0 → a = 0
  /-- The kernel consists of the multiples of the element. -/
  ker_iff : ∀ a, π a = 0 ↔ ∃ b, a = f * b

namespace IsCentralQuotient

variable (h : IsCentralQuotient π f)
include h

/-- The element goes to zero. -/
theorem map_eq_zero : π f = 0 :=
  (h.ker_iff f).2 ⟨1, (mul_one f).symm⟩

/-- Scaling a module by the central element. -/
def smulHom (K : ModuleCat.{u} A) : K →ₗ[A] K where
  toFun x := f • x
  map_add' := smul_add f
  map_smul' a x := by simp only [RingHom.id_apply, smul_smul, h.commute a]

/-- The submodule `f K`. -/
def multiples (K : ModuleCat.{u} A) : Submodule A K :=
  LinearMap.range (h.smulHom K)

/-- The kernel of `π` acts trivially on `K/fK`. -/
theorem ker_le_ker_action (K : ModuleCat.{u} A) :
    RingHom.ker π ≤ RingHom.ker (Module.toAddMonoidEnd A (K ⧸ h.multiples K)) := fun a ha => by
  obtain ⟨b, rfl⟩ := (h.ker_iff a).1 ha
  refine RingHom.mem_ker.2 (AddMonoidHom.ext fun y => ?_)
  induction y using Submodule.Quotient.induction_on with
  | H x => exact (Submodule.Quotient.mk_eq_zero _).2 ⟨b • x, (mul_smul f b x).symm⟩

/-- The action of `B` on `K/fK`. -/
def quotientAction (K : ModuleCat.{u} A) : B →+* AddMonoid.End (K ⧸ h.multiples K) :=
  π.liftOfSurjective h.surjective
    ⟨Module.toAddMonoidEnd A (K ⧸ h.multiples K), h.ker_le_ker_action K⟩

/-- The carrier of `K/fK`. -/
def Carrier (K : ModuleCat.{u} A) : Type u :=
  K ⧸ h.multiples K

instance (K : ModuleCat.{u} A) : AddCommGroup (h.Carrier K) :=
  inferInstanceAs (AddCommGroup (K ⧸ h.multiples K))

instance (K : ModuleCat.{u} A) : Module B (h.Carrier K) :=
  Module.compHom (K ⧸ h.multiples K) (h.quotientAction K)

/-- The class of an element of `K` in `K/fK`. -/
def mkClass (K : ModuleCat.{u} A) (x : K) : h.Carrier K :=
  (h.multiples K).mkQ x

theorem mkClass_surjective (K : ModuleCat.{u} A) : Function.Surjective (h.mkClass K) :=
  (h.multiples K).mkQ_surjective

theorem mkClass_eq_zero_iff {K : ModuleCat.{u} A} {x : K} :
    h.mkClass K x = 0 ↔ ∃ y, f • y = x :=
  Submodule.Quotient.mk_eq_zero _

theorem smul_mkClass {K : ModuleCat.{u} A} (a : A) (x : K) :
    π a • h.mkClass K x = h.mkClass K (a • x) :=
  DFunLike.congr_fun (RingHom.liftOfRightInverse_comp_apply π _ (Function.rightInverse_surjInv
    h.surjective) ⟨Module.toAddMonoidEnd A (K ⧸ h.multiples K), h.ker_le_ker_action K⟩ a) ((h.multiples K).mkQ x)

/-- `K/fK` as a `B`-module. -/
def reduceObj (K : ModuleCat.{u} A) : ModuleCat.{u} B :=
  ModuleCat.of B (h.Carrier K)

/-- The projection `K → K/fK`, before reduction is made a functor. -/
def classHom (K : ModuleCat.{u} A) :
    K ⟶ (ModuleCat.restrictScalars π).obj (h.reduceObj K) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars π).obj (h.reduceObj K))
    { toFun := h.mkClass K
      map_add' := map_add (h.multiples K).mkQ
      map_smul' := fun a x => (h.smul_mkClass a x).symm }

/-- Maps out of `K/fK` are determined on classes. -/
theorem reduce_hom_ext {K : ModuleCat.{u} A} {W : ModuleCat.{u} B} {g g' : h.reduceObj K ⟶ W}
    (e : ∀ x, g (h.mkClass K x) = g' (h.mkClass K x)) : g = g' := by
  refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  obtain ⟨x, rfl⟩ := h.mkClass_surjective K y
  exact e x

/-- A map to a `B`-module kills `f K`. -/
theorem map_smul_eq_zero {K : ModuleCat.{u} A} {W : ModuleCat.{u} B}
    (g : K ⟶ (ModuleCat.restrictScalars π).obj W) (x : K) : g (f • x) = 0 := by
  rw [map_smul]
  show π f • (show W from g x) = 0
  rw [h.map_eq_zero, zero_smul]

/-- The map out of `K/fK` given by a map of `A`-modules to a `B`-module. -/
def reduceDesc {K : ModuleCat.{u} A} {W : ModuleCat.{u} B}
    (g : K ⟶ (ModuleCat.restrictScalars π).obj W) : h.reduceObj K ⟶ W :=
  ModuleCat.ofHom (X := h.Carrier K)
    { toFun := (h.multiples K).liftQ g.hom (by
        rintro _ ⟨x, rfl⟩
        exact LinearMap.mem_ker.2 (h.map_smul_eq_zero g x))
      map_add' := fun _ _ => map_add ((h.multiples K).liftQ g.hom _) _ _
      map_smul' := fun b y => by
        obtain ⟨a, rfl⟩ := h.surjective b
        obtain ⟨x, rfl⟩ := h.mkClass_surjective K y
        rw [h.smul_mkClass]
        exact g.hom.map_smul a x }

@[simp]
theorem reduceDesc_mkClass {K : ModuleCat.{u} A} {W : ModuleCat.{u} B}
    (g : K ⟶ (ModuleCat.restrictScalars π).obj W) (x : K) :
    h.reduceDesc g (h.mkClass K x) = g x :=
  rfl

/-- The functor `K ↦ K/fK`. -/
def reduce : ModuleCat.{u} A ⥤ ModuleCat.{u} B where
  obj := h.reduceObj
  map g := h.reduceDesc (g ≫ h.classHom _)
  map_id _ := h.reduce_hom_ext fun _ => rfl
  map_comp _ _ := h.reduce_hom_ext fun _ => rfl

instance : h.reduce.Additive where
  map_add := h.reduce_hom_ext fun _ => map_add (h.multiples _).mkQ _ _

/-- The projection `K → K/fK`. -/
def reduceMk (K : ModuleCat.{u} A) : K ⟶ (ModuleCat.restrictScalars π).obj (h.reduce.obj K) :=
  h.classHom K

theorem reduceMk_naturality {K K' : ModuleCat.{u} A} (g : K ⟶ K') :
    g ≫ h.reduceMk K' = h.reduceMk K ≫ (ModuleCat.restrictScalars π).map (h.reduce.map g) :=
  rfl

/-- The reduction of a projective module is projective. -/
theorem projective_reduce (P : ModuleCat.{u} A) [Projective P] :
    Projective (h.reduce.obj P) where
  factors {W W'} g e he := by
    have : Epi ((ModuleCat.restrictScalars π).map e) :=
      (ModuleCat.epi_iff_surjective _).2 ((ModuleCat.epi_iff_surjective e).1 he)
    obtain ⟨l, hl⟩ := Projective.factors (h.reduceMk P ≫ (ModuleCat.restrictScalars π).map g)
      ((ModuleCat.restrictScalars π).map e)
    exact ⟨h.reduceDesc l, h.reduce_hom_ext fun x => ConcreteCategory.congr_hom hl x⟩

/-- Reduction keeps a short exact sequence exact when `f` is injective on the last module. -/
theorem shortExact_map_reduce {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (h₃ : ∀ x : S.X₃, f • x = 0 → x = 0) : (S.map h.reduce).ShortExact := by
  have hex : Function.Exact S.f S.g :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact
  have hinj : Function.Injective S.f := (ModuleCat.mono_iff_injective S.f).1 hS.mono_f
  have hsurj : Function.Surjective S.g := (ModuleCat.epi_iff_surjective S.g).1 hS.epi_g
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · refine (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 fun y => ?_
    obtain ⟨x, rfl⟩ := h.mkClass_surjective _ y
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨z, hz⟩ := h.mkClass_eq_zero_iff.1
        (show h.mkClass S.X₃ (S.g x) = 0 from hx)
      obtain ⟨t, rfl⟩ := hsurj z
      obtain ⟨w, hw⟩ := (hex (x - f • t)).1 (by rw [map_sub, map_smul, hz, sub_self])
      refine ⟨h.mkClass _ w, ?_⟩
      show h.mkClass S.X₂ (S.f w) = h.mkClass S.X₂ x
      rw [hw]
      exact (Submodule.Quotient.eq _).2 ⟨-t, by
        show f • -t = x - f • t - x
        rw [smul_neg]; abel⟩
    · rintro ⟨w, hw⟩
      obtain ⟨v, rfl⟩ := h.mkClass_surjective _ w
      rw [← hw]
      show h.mkClass S.X₃ (S.g (S.f v)) = 0
      rw [hex.apply_apply_eq_zero]
      exact map_zero (h.multiples _).mkQ
  · refine (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun y hy => ?_)
    obtain ⟨x, rfl⟩ := h.mkClass_surjective _ y
    obtain ⟨t, ht⟩ := h.mkClass_eq_zero_iff.1 (show h.mkClass S.X₂ (S.f x) = 0 from hy)
    obtain ⟨w, rfl⟩ := (hex t).1 (h₃ _ (by
      rw [← map_smul, ht, hex.apply_apply_eq_zero]))
    exact h.mkClass_eq_zero_iff.2 ⟨w, hinj (by rw [map_smul, ht])⟩
  · refine (ModuleCat.epi_iff_surjective _).2 fun y => ?_
    obtain ⟨x, rfl⟩ := h.mkClass_surjective _ y
    obtain ⟨t, rfl⟩ := hsurj x
    exact ⟨h.mkClass _ t, rfl⟩

variable (W : ModuleCat.{u} B)

/-- The comparison `Ext^n_B(K/fK, W) → Ext^n_A(K, W)`: restrict, then compose with the
projection. -/
def reduceExt (K : ModuleCat.{u} A) (n : ℕ) :
    Ext.{u} (h.reduce.obj K) W n →+ Ext.{u} K ((ModuleCat.restrictScalars π).obj W) n :=
  ((Ext.mk₀ (h.reduceMk K)).precomp _ (zero_add n)).comp
    ((ModuleCat.restrictScalars π).mapExtAddHom (h.reduce.obj K) W n)

theorem reduceExt_apply {K : ModuleCat.{u} A} {n : ℕ} (y : Ext.{u} (h.reduce.obj K) W n) :
    h.reduceExt W K n y =
      (Ext.mk₀ (h.reduceMk K)).comp (y.mapExactFunctor (ModuleCat.restrictScalars π))
        (zero_add n) :=
  rfl

theorem reduceExt_mk₀ {K : ModuleCat.{u} A} (g : h.reduce.obj K ⟶ W) :
    h.reduceExt W K 0 (Ext.mk₀ g) =
      Ext.mk₀ (h.reduceMk K ≫ (ModuleCat.restrictScalars π).map g) := by
  rw [reduceExt_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]

/-- The comparison is natural in the module. -/
theorem reduceExt_naturality {K K' : ModuleCat.{u} A} (g : K ⟶ K') {n : ℕ}
    (y : Ext.{u} (h.reduce.obj K') W n) :
    h.reduceExt W K n ((Ext.mk₀ (h.reduce.map g)).comp y (zero_add n)) =
      (Ext.mk₀ g).comp (h.reduceExt W K' n y) (zero_add n) := by
  rw [reduceExt_apply, reduceExt_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc, h.reduceMk_naturality]

/-- The comparison commutes with the connecting maps. -/
theorem reduceExt_extClass_comp {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (hS' : (S.map h.reduce).ShortExact) {n m : ℕ} (hm : 1 + n = m)
    (y : Ext.{u} (S.map h.reduce).X₁ W n) :
    h.reduceExt W S.X₃ m (hS'.extClass.comp y hm) =
      hS.extClass.comp (h.reduceExt W S.X₁ n y) hm := by
  let φ : S ⟶ (S.map h.reduce).map (ModuleCat.restrictScalars π) :=
    { τ₁ := h.reduceMk _
      τ₂ := h.reduceMk _
      τ₃ := h.reduceMk _
      comm₁₂ := (h.reduceMk_naturality S.f).symm
      comm₂₃ := (h.reduceMk_naturality S.g).symm }
  have e := ShortComplex.ShortExact.extClass_naturality hS
    (hS'.map_of_exact (ModuleCat.restrictScalars π)) φ
  show (Ext.mk₀ φ.τ₃).comp ((hS'.extClass.comp y hm).mapExactFunctor
      (ModuleCat.restrictScalars π)) (zero_add m) =
    hS.extClass.comp ((Ext.mk₀ φ.τ₁).comp (y.mapExactFunctor (ModuleCat.restrictScalars π))
      (zero_add n)) hm
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
  exact (Ext.comp_assoc _ _ _ (zero_add 1) hm (by omega)).symm.trans
    ((congrArg (fun t => Ext.comp t (y.mapExactFunctor (ModuleCat.restrictScalars π)) hm)
      e.symm).trans (Ext.comp_assoc _ _ _ (add_zero 1) (zero_add n) (by omega)))

/-- **Change of rings:** for `f` injective on `K`, `Ext^n_B(K/fK, W) ≅ Ext^n_A(K, W)`. -/
theorem reduceExt_bijective (K : ModuleCat.{u} A) (hK : ∀ x : K, f • x = 0 → x = 0) (n : ℕ) :
    Function.Bijective (h.reduceExt W K n) := by
  induction n generalizing K with
  | zero =>
    refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun z => ?_⟩
    · obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
      rw [reduceExt_mk₀] at hy
      have hg := (Ext.mk₀_bijective _ _).1 (hy.trans (Ext.mk₀_zero _ _).symm)
      rw [show g = 0 from h.reduce_hom_ext fun x => ConcreteCategory.congr_hom hg x, Ext.mk₀_zero]
    · obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
      exact ⟨_, (h.reduceExt_mk₀ W (h.reduceDesc g)).trans rfl⟩
  | succ n ih =>
    let S := K.projectiveShortComplex
    have hS : S.ShortExact := K.shortExact_projectiveShortComplex
    have hS' : (S.map h.reduce).ShortExact := h.shortExact_map_reduce hS hK
    have hP₂ : Projective S.X₂ := inferInstance
    have h₂ : ∀ x : S.X₂, f • x = 0 → x = 0 := fun x hx => Finsupp.ext fun i => by
      have hi := congrArg (Shrink.linearEquiv.{u} A A) (DFunLike.congr_fun hx i)
      change (Shrink.linearEquiv.{u} A A) (f • x i) = (Shrink.linearEquiv.{u} A A) 0 at hi
      rw [map_smul, map_zero, smul_eq_mul] at hi
      exact (Shrink.linearEquiv.{u} A A).injective ((h.regular _ hi).trans (map_zero _).symm)
    have h₁ : ∀ x : S.X₁, f • x = 0 → x = 0 := fun x hx =>
      (ModuleCat.mono_iff_injective S.f).1 hS.mono_f
        ((h₂ _ (by rw [← map_smul, hx, map_zero])).trans (map_zero _).symm)
    have : Projective (S.map h.reduce).X₂ := h.projective_reduce S.X₂
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact
      ((Ext.mk₀ (S.map h.reduce).f).precomp W (zero_add n))
      (hS'.extClass.precomp W (add_comm 1 n))
      ((Ext.mk₀ S.f).precomp _ (zero_add n))
      (hS.extClass.precomp _ (add_comm 1 n))
      (h.reduceExt W S.X₂ n) (h.reduceExt W S.X₁ n) (h.reduceExt W K (n + 1))
      (AddMonoidHom.ext fun y => (h.reduceExt_naturality W S.f y).symm)
      (AddMonoidHom.ext fun y => (h.reduceExt_extClass_comp W hS hS' (add_comm 1 n) y).symm)
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.contravariant_sequence_exact₁' hS' W n (n + 1) (add_comm 1 n)))
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.contravariant_sequence_exact₁' hS _ n (n + 1) (add_comm 1 n)))
      (ih S.X₂ h₂).2 (ih S.X₁ h₁)
      (fun x => Ext.contravariant_sequence_exact₃ hS' W x (Ext.eq_zero_of_projective _)
        (add_comm 1 n))
      (fun x => Ext.contravariant_sequence_exact₃ hS _ x (Ext.eq_zero_of_projective _)
        (add_comm 1 n))

end IsCentralQuotient
