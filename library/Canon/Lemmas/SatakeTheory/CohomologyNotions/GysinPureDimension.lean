import Canon.LanglandsStatement.GysinMap
import Canon.Lemmas.ClassicalLanglands.DModule.ConjugateDirectImage
import Canon.Lemmas.ClassicalLanglands.DModule.ConnectionEnd
import Canon.Lemmas.ClassicalLanglands.DModule.StructureSimple
import Canon.Lemmas.SatakeTheory.CohomologyNotions.CupPureDimension
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Gysin maps in pure dimension

Let `X` be smooth of pure dimension `d` and `Y` of pure dimension `d + c`. Then the Gysin map of a
class `γ` in `Ext^c(O_Y, i_* O_X)` takes `x` in `Ext^m(O_X, M)` to `γ · i_* x`, and the class of the
identity to `γ`. If `γ` is fundamental, every class of its degree is `γ · i_* a` for a unique
endomorphism `a` of `O_X`, and it is fundamental exactly when `a` is invertible: over an irreducible
`X` exactly when the class is not zero.

## Main results

* `SatakeTheory.pointPushforwardEquiv_gysinMap`: the Gysin map.
* `SatakeTheory.isFundamentalClass_iff`: fundamental classes.
* `SatakeTheory.existsUnique_comp_eq`, `SatakeTheory.isFundamentalClass_comp_iff`: the other classes of
  the same degree.
* `SatakeTheory.isFundamentalClass_iff_ne_zero`: irreducible schemes.
* `SatakeTheory.bijective_smul_gysinMap_unitClass`: the image of the unit class is a generator.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace SatakeTheory

/-- A class between two maps, the second with a left inverse that precedes the next class. -/
theorem comp_comp_of_comp_eq_id {C : Type*} [Category* C] [Abelian C] [HasExt C] {P O A B M : C}
    (ι : P ⟶ O) {r : A ⟶ B} {s : B ⟶ A} (hr : r ≫ s = 𝟙 A) {a m n : ℕ} (c : Ext O A a)
    (z : Ext A M m) (h : a + m = n) :
    ((Ext.mk₀ ι).comp (c.comp (Ext.mk₀ r) (add_zero a)) (zero_add a)).comp
        ((Ext.mk₀ s).comp z (zero_add m)) h = (Ext.mk₀ ι).comp (c.comp z h) (zero_add n) := by
  rw [Ext.comp_assoc _ _ _ (zero_add a) h (by omega), Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀_assoc, hr, Ext.mk₀_id_comp]

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] {i : X ⟶ Y} [PreservesFiniteLimits (pushforwardDModule i)]
  [PreservesFiniteColimits (pushforwardDModule i)] {c : ℕ}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- The Gysin map in integer degrees is composition with the class. -/
theorem gysinInDegree_apply {O : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {O' : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (g : Ext O' ((pushforwardDModule i).obj O) c) {a b : ℤ} (h : a + c = b) (x : IntExt O M a)
    {m n : ℕ} (hm : (m : ℤ) = a) (hn : (n : ℤ) = b) (hmn : c + m = n) :
    gysinInDegree g a b h M x ⟨n, hn⟩ =
      g.comp ((x ⟨m, hm⟩).mapExactFunctor (pushforwardDModule i)) hmn := by
  have key : ∀ (q : ℕ) (hq : (q : ℤ) = a) (hqn : c + q = n),
      g.comp ((x ⟨q, hq⟩).mapExactFunctor (pushforwardDModule i)) hqn =
        g.comp ((x ⟨m, hm⟩).mapExactFunctor (pushforwardDModule i)) hmn := fun q hq hqn => by
    obtain rfl : q = m := by omega
    rfl
  have hc : c ≤ n := by omega
  refine Eq.trans ?_ (key (n - c) (by omega) (by omega))
  unfold gysinInDegree
  rw [LinearMap.pi_apply, dif_pos hc]
  rfl

variable (γ : Ext (structureModule Y) ((pushforwardDModule i).obj (structureModule X)) c)

/-- The Gysin map on the part of dimension `d + c` is composition with a component of the class. -/
theorem gysinMap_apply_component {e : ℤ} (x : (pointPushforward X e).obj M) (d : ℕ) {m n : ℕ}
    (hm : (m : ℤ) = d + e) (hn : (n : ℤ) = (d + c : ℕ) + e) (hmn : c + m = n) :
    ((gysinMap γ e).app M).hom x (d + c) ⟨n, hn⟩ = (gysinClassPart γ (d + c) d).comp
      ((x d ⟨m, hm⟩).mapExactFunctor (pushforwardDModule i)) hmn := by
  let x' : ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e) := x
  have key : ∀ d', d' = d → ∀ (h : (d' : ℤ) + e + c = (d + c : ℕ) + e),
      gysinInDegree (gysinClassPart γ (d + c) d') ((d' : ℤ) + e) ((d + c : ℕ) + e) h M (x' d')
        ⟨n, hn⟩ = (gysinClassPart γ (d + c) d).comp
          ((x d ⟨m, hm⟩).mapExactFunctor (pushforwardDModule i)) hmn := by
    rintro d' rfl h
    exact gysinInDegree_apply _ h (x' d') hm hn hmn
  refine Eq.trans ?_ (key _ (Nat.add_sub_cancel d c) (by omega))
  change gysinPart γ e (d + c) M x' ⟨n, hn⟩ = _
  rw [gysinPart, dif_pos (Nat.le_add_left c d)]
  rfl

/-- **In pure dimension the Gysin map of a class is composition with it** after the direct image. -/
theorem pointPushforwardEquiv_gysinMap (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [SmoothOfRelativeDimension (d + c) Y.hom] {e : ℤ} {m n : ℕ} (hm : (m : ℤ) = d + e)
    (hn : (n : ℤ) = (d + c : ℕ) + e) (hmn : c + m = n) (x : Ext (structureModule X) M m) :
    pointPushforwardEquiv Y (d + c) ((pushforwardDModule i).obj M) hn
        (((gysinMap γ e).app M).hom ((pointPushforwardEquiv X d M hm).symm x)) =
      γ.comp (x.mapExactFunctor (pushforwardDModule i)) hmn := by
  obtain ⟨y, rfl⟩ := (pointPushforwardEquiv X d M hm).surjective x
  rw [LinearEquiv.symm_apply_apply]
  have := isIso_sectionsSupportedInι (structureModule Y) (dimensionLocus_eq_top Y (d + c))
  let ι := sectionsSupportedInι (structureModule Y) (dimensionLocus Y (d + c))
  have hinj : ∀ z z' : Ext (structureModule Y) ((pushforwardDModule i).obj M) n,
      (Ext.mk₀ ι).comp z (zero_add n) = (Ext.mk₀ ι).comp z' (zero_add n) → z = z' := fun z z' h => by
    have := congrArg (fun w => (Ext.mk₀ (inv ι)).comp w (zero_add n)) h
    simpa using this
  refine hinj _ _ ((ι_comp_pointPushforwardEquiv Y (d + c) _ _ _).trans ?_)
  refine (gysinMap_apply_component γ y d hm hn hmn).trans ?_
  rw [← ι_comp_pointPushforwardEquiv X d M hm y, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  have hr : structureModuleRetraction X d ≫
      sectionsSupportedInι (structureModule X) (dimensionLocus X d) = 𝟙 _ := by
    have := isIso_sectionsSupportedInι (structureModule X) (dimensionLocus_eq_top X d)
    refine (cancel_epi (sectionsSupportedInι (structureModule X) (dimensionLocus X d))).1 ?_
    rw [← Category.assoc, ι_comp_retraction, Category.id_comp, Category.comp_id]
  exact comp_comp_of_comp_eq_id _ (by rw [← Functor.map_comp, hr, CategoryTheory.Functor.map_id]) γ _ hmn

/-- In pure dimension a class is fundamental when composition with it is bijective and nothing
extends below its degree. -/
theorem isFundamentalClass_iff (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [SmoothOfRelativeDimension (d + c) Y.hom] :
    IsFundamentalClass γ ↔ ∀ M : SheafOfModules.{u} (differentialOperatorSheaf X),
      (∀ (m n : ℕ) (h : c + m = n), Function.Bijective fun x : Ext (structureModule X) M m =>
        γ.comp (x.mapExactFunctor (pushforwardDModule i)) h) ∧
      ∀ n, n < c → Subsingleton (Ext (structureModule Y) ((pushforwardDModule i).obj M) n) := by
  let F := pushforwardDModule i
  have key : ∀ (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {m n : ℕ} (h : c + m = n),
      (Function.Bijective fun x : Ext (structureModule X) M m => γ.comp (x.mapExactFunctor F) h) ↔
        Function.Bijective ((gysinMap γ ((m : ℤ) - d)).app M).hom := fun M m n h => by
    let e₁ := pointPushforwardEquiv X d M (e := (m : ℤ) - d) (m := m) (by omega)
    let e₂ := pointPushforwardEquiv Y (d + c) (F.obj M) (e := (m : ℤ) - d) (m := n)
      (by push_cast; omega)
    have hfun : (fun x : Ext (structureModule X) M m => γ.comp (x.mapExactFunctor F) h) =
        e₂ ∘ ((gysinMap γ ((m : ℤ) - d)).app M).hom ∘ e₁.symm := funext fun x =>
      (pointPushforwardEquiv_gysinMap γ d _ _ h x).symm
    rw [hfun, Function.Bijective.of_comp_iff' e₂.bijective,
      Function.Bijective.of_comp_iff _ e₁.symm.bijective]
  refine ⟨fun hγ M => ⟨fun m n h => (key M h).2 (hγ _ M), fun n hn => ?_⟩, fun h e M => ?_⟩
  · have h₁ := subsingleton_pointPushforward_of_lt_neg X d M (e := (n : ℤ) - (d + c : ℕ))
      (by push_cast; omega)
    exact ((pointPushforwardEquiv Y (d + c) (F.obj M) (e := (n : ℤ) - (d + c : ℕ)) (m := n)
      (by omega)).symm.toEquiv.trans (Equiv.ofBijective _ (hγ _ M)).symm).subsingleton
  · by_cases he : e < -d
    · have h₁ := subsingleton_pointPushforward_of_lt_neg X d M he
      have h₂ : Subsingleton ((F ⋙ pointPushforward Y e).obj M) := by
        by_cases he' : e < -(d + c : ℕ)
        · exact subsingleton_pointPushforward_of_lt_neg Y (d + c) (F.obj M) he'
        · obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = (d + c : ℕ) + e := ⟨((d + c : ℕ) + e).toNat, by omega⟩
          have := (h M).2 n (by push_cast at hn; omega)
          exact (pointPushforwardEquiv Y (d + c) (F.obj M) hn).toEquiv.subsingleton
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = d + e := ⟨(d + e).toNat, by omega⟩
      obtain rfl : e = (m : ℤ) - d := by omega
      exact (key M rfl).1 ((h M).1 m _ rfl)

section Multiples

variable {γ} (hγ : IsFundamentalClass γ) (d : ℕ) [SmoothOfRelativeDimension d X.hom]
  [SmoothOfRelativeDimension (d + c) Y.hom]

include hγ d

/-- **Every class of the degree of a fundamental class is its composite with a unique endomorphism
of the functions.** -/
theorem existsUnique_comp_eq
    (γ' : Ext (structureModule Y) ((pushforwardDModule i).obj (structureModule X)) c) :
    ∃! a : structureModule X ⟶ structureModule X,
      γ.comp (Ext.mk₀ ((pushforwardDModule i).map a)) (add_zero c) = γ' := by
  have h := (((isFundamentalClass_iff γ d).1 hγ (structureModule X)).1 0 c (add_zero c)).comp
    (Ext.mk₀_bijective (structureModule X) (structureModule X))
  simpa only [Function.comp_def, Ext.mapExactFunctor_mk₀] using h.existsUnique γ'

/-- The composite is fundamental exactly when the endomorphism is invertible. -/
theorem isFundamentalClass_comp_iff (a : structureModule X ⟶ structureModule X) :
    IsFundamentalClass (γ.comp (Ext.mk₀ ((pushforwardDModule i).map a)) (add_zero c)) ↔
      IsIso a := by
  let F := pushforwardDModule i
  have huniq : ∀ {b b' : structureModule X ⟶ structureModule X},
      γ.comp (Ext.mk₀ (F.map b)) (add_zero c) = γ.comp (Ext.mk₀ (F.map b')) (add_zero c) → b = b' :=
    fun h => (existsUnique_comp_eq hγ d _).unique h rfl
  have hcomp : ∀ b b' : structureModule X ⟶ structureModule X,
      (γ.comp (Ext.mk₀ (F.map b)) (add_zero c)).comp (Ext.mk₀ (F.map b')) (add_zero c) =
        γ.comp (Ext.mk₀ (F.map (b ≫ b'))) (add_zero c) := fun b b' => by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, F.map_comp]
  constructor
  · intro h
    obtain ⟨b, hb, -⟩ := existsUnique_comp_eq h d γ
    rw [hcomp] at hb
    have h₁ : a ≫ b = 𝟙 _ := huniq (hb.trans (by rw [F.map_id, Ext.comp_mk₀_id]))
    refine ⟨b, h₁, (existsUnique_comp_eq h d (γ.comp (Ext.mk₀ (F.map a)) (add_zero c))).unique
      (y₁ := b ≫ a) (y₂ := 𝟙 _) ?_ ?_⟩
    · rw [hcomp, ← Category.assoc, h₁, Category.id_comp]
    · rw [hcomp, Category.comp_id]
  · intro _
    refine (isFundamentalClass_iff _ d).2 fun M => ⟨fun m n h => ?_,
      ((isFundamentalClass_iff γ d).1 hγ M).2⟩
    have hb : Function.Bijective fun x : Ext (structureModule X) M m =>
        (Ext.mk₀ a).comp x (zero_add m) :=
      Function.bijective_iff_has_inverse.2 ⟨fun x => (Ext.mk₀ (inv a)).comp x (zero_add m),
        fun x => by simp, fun x => by simp⟩
    convert (((isFundamentalClass_iff γ d).1 hγ M).1 m n h).comp hb using 2 with x
    dsimp only [Function.comp_apply]
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_second_deg_zero]

/-- **Over an irreducible scheme the fundamental classes are the classes that are not zero.** -/
theorem isFundamentalClass_iff_ne_zero [IrreducibleSpace X.left]
    (γ' : Ext (structureModule Y) ((pushforwardDModule i).obj (structureModule X)) c) :
    IsFundamentalClass γ' ↔ γ' ≠ 0 := by
  obtain ⟨a, rfl, -⟩ := existsUnique_comp_eq hγ d γ'
  rw [isFundamentalClass_comp_iff hγ d]
  obtain ⟨h, hs⟩ := isSimpleDModule_structureModule X
  let O : DModule X := ⟨structureModule X, h⟩
  let a' : O ⟶ O := ⟨a⟩
  have hinj : γ.comp (Ext.mk₀ ((pushforwardDModule i).map a)) (add_zero c) = 0 ↔ a = 0 :=
    ⟨fun h0 => (existsUnique_comp_eq hγ d _).unique h0 (by simp), fun h0 => by simp [h0]⟩
  rw [Ne, hinj]
  constructor
  · rintro h' rfl
    exact id_nonzero O (ObjectProperty.hom_ext _ (isIsoZeroSelfEquiv (structureModule X) h'))
  · intro ha
    have : IsIso a' := isIso_of_hom_simple fun h0 => ha (congrArg (·.hom) h0)
    exact inferInstanceAs (IsIso ((isQuasicoherentDModule X).ι.map a'))

/-- A non-invertible endomorphism that is not zero gives a class that is not zero and not
fundamental. -/
theorem comp_ne_zero_and_not_isFundamentalClass {a : structureModule X ⟶ structureModule X}
    (ha : a ≠ 0) (ha' : ¬ IsIso a) :
    γ.comp (Ext.mk₀ ((pushforwardDModule i).map a)) (add_zero c) ≠ 0 ∧
      ¬ IsFundamentalClass (γ.comp (Ext.mk₀ ((pushforwardDModule i).map a)) (add_zero c)) :=
  ⟨fun h0 => ha ((existsUnique_comp_eq hγ d _).unique h0 (by simp)),
    fun h => ha' ((isFundamentalClass_comp_iff hγ d a).1 h)⟩

end Multiples

variable (X) in
/-- The class of the identity of the functions, in degree minus the dimension. -/
def unitClass (d : ℕ) [SmoothOfRelativeDimension d X.hom] :
    (pointPushforward X (-d)).obj (structureModule X) :=
  (pointPushforwardEquiv X d (structureModule X) (m := 0) (by simp)).symm (Ext.mk₀ (𝟙 _))

/-- **The Gysin map takes the unit class to the given class.** -/
theorem gysinMap_unitClass (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [SmoothOfRelativeDimension (d + c) Y.hom] :
    pointPushforwardEquiv Y (d + c) ((pushforwardDModule i).obj (structureModule X)) (m := c)
      (by push_cast; omega)
      (((gysinMap γ (-d)).app (structureModule X)).hom (unitClass X d)) = γ := by
  refine (pointPushforwardEquiv_gysinMap γ d (by simp) _ (add_zero c) _).trans ?_
  rw [Ext.mapExactFunctor_mk₀, CategoryTheory.Functor.map_id, Ext.comp_mk₀_id]

/-- **The image of the unit class spans the cohomology of the image of the functions** in that
degree, over an irreducible scheme. -/
theorem bijective_smul_gysinMap_unitClass [IsAlgClosed k] (hγ : IsFundamentalClass γ) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] [IrreducibleSpace X.left] :
    Function.Bijective fun a : k =>
      a • ((gysinMap γ (-d)).app (structureModule X)).hom (unitClass X d) := by
  let e := pointPushforwardEquiv X d (structureModule X) (e := -d) (m := 0) (by simp)
  have h₁ : Function.Bijective fun a : k => a • 𝟙 (structureModule X) :=
    bijective_smul_id_of_isSimpleDModule (isSimpleDModule_structureModule X)
      (isIntegrableConnection_functions X)
  have h := (hγ (-d) (structureModule X)).comp (e.symm.bijective.comp
    ((Ext.linearEquiv₀ (R := k)).symm.bijective.comp h₁))
  refine (congrArg Function.Bijective (funext fun a => ?_)).mpr h
  let l := (Ext.linearEquiv₀ (R := k) (X := structureModule X) (Y := structureModule X)).symm
  change a • ((gysinMap γ (-d)).app (structureModule X)).hom (e.symm (l (𝟙 _))) =
    ((gysinMap γ (-d)).app (structureModule X)).hom (e.symm (l (a • 𝟙 _)))
  rw [map_smul, map_smul, map_smul]

end SatakeTheory

end
