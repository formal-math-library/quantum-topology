import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# Extensions and generators

Extensions out of a coproduct are families of extensions out of its summands. So a natural map from
the extensions by finitely many objects to those by another, given by an exact functor that keeps
coproducts and by classes, is bijective if it is so on generators.

## Main definitions

* `EtaleCohomology.extSum`: the map given by classes.

## Main results

* `EtaleCohomology.bijective_ext_of_isColimit`: extensions out of a coproduct.
* `EtaleCohomology.bijective_extSum`: generators are enough.
-/

universe w w' t v v' u u'

open CategoryTheory Limits Abelian

noncomputable section

namespace StatementNotions.EtaleCohomology

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Every object is covered by a small family of generators. -/
theorem exists_epi_of_isSeparating [IsGrothendieckAbelian.{t} A] {P : ObjectProperty A}
    (hP : P.IsSeparating) (X : A) :
    ∃ (κ : Type t) (Y : κ → A) (p : ∐ Y ⟶ X), (∀ s, P (Y s)) ∧ Epi p := by
  let κ := {I : Subobject X // ∃ (Y : A) (f : Y ⟶ X), P Y ∧ imageSubobject f = I}
  choose Y f hY hf using fun I : Shrink.{t} κ => ((equivShrink κ).symm I).2
  refine ⟨_, Y, Sigma.desc f, hY, Preadditive.epi_of_cancel_zero _ fun g hg =>
    hP _ _ fun Z hZ e => ?_⟩
  let s := equivShrink κ ⟨_, Z, e, hZ, rfl⟩
  have hs : (imageSubobject (f s)).arrow ≫ g = 0 :=
    imageSubobject_arrow_comp_eq_zero (by simpa using Sigma.ι Y s ≫= hg)
  rw [hf, Equiv.symm_apply_apply] at hs
  rw [← imageSubobject_arrow_comp e, Category.assoc, hs, comp_zero, comp_zero]

variable [HasExt.{w} A]

/-- **Extensions out of a coproduct** are families of extensions out of its summands. -/
theorem bijective_ext_of_isColimit [EnoughInjectives A] {κ : Type t} {P : κ → A} {c : Cofan P}
    (hc : IsColimit c) (M : A) (n : ℕ) :
    Function.Bijective fun (x : Ext c.pt M n) s => (Ext.mk₀ (c.inj s)).comp x (zero_add n) := by
  induction n generalizing M with
  | zero =>
    refine ⟨fun x y h => ?_, fun x => ?_⟩
    · obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
      obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
      refine congrArg _ (Cofan.IsColimit.hom_ext hc _ _ fun s => (Ext.mk₀_bijective _ _).1 ?_)
      simpa using congrFun h s
    · choose f hf using fun s => (Ext.mk₀_bijective _ _).2 (x s)
      exact ⟨Ext.mk₀ (Cofan.IsColimit.desc hc f), funext fun s => by simp [hf]⟩
  | succ n ih =>
    let S := ShortComplex.mk (Injective.ι M) (cokernel.π _) (cokernel.condition _)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under M))
    refine ⟨(injective_iff_map_eq_zero (AddMonoidHom.pi fun s =>
      (Ext.mk₀ (c.inj s)).precomp M (zero_add (n + 1)))).2 fun x hx => ?_, fun x => ?_⟩
    · obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x (Ext.eq_zero_of_injective _) rfl
      choose z hz using fun s => Ext.covariant_sequence_exact₃ _ hS
        ((Ext.mk₀ (c.inj s)).comp y (zero_add n)) rfl (by
          rw [Ext.comp_assoc (a₁₂ := n) _ _ _ (zero_add n) rfl (by lia)]
          exact congrFun hx s)
      obtain ⟨w, hw⟩ := (ih S.X₂).2 z
      have h : y = w.comp (Ext.mk₀ S.g) (add_zero n) := (ih S.X₃).1 (funext fun s => by
        dsimp only
        rw [← hz s, ← hw, Ext.comp_assoc_of_third_deg_zero])
      rw [h, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
    · choose y hy using fun s =>
        Ext.covariant_sequence_exact₁ _ hS (x s) (Ext.eq_zero_of_injective _) rfl
      obtain ⟨z, hz⟩ := (ih S.X₃).2 y
      refine ⟨z.comp hS.extClass rfl, funext fun s => ?_⟩
      rw [← hy s, ← hz, Ext.comp_assoc (a₁₂ := n) _ _ _ (zero_add n) rfl (by lia)]

variable {B : Type u'} [Category.{v'} B] [Abelian B] [HasExt.{w'} B] (U : A ⥤ B) [U.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U] {ι : Type*} [Fintype ι] {M : ι → A}
  {N : B} {d : ι → ℕ} (x : ∀ i, Ext (U.obj (M i)) N (d i))

/-- The map from the extensions by the objects `M i` to those by `N` given by the classes `x i`. -/
def extSum (X : A) (n : ℕ) :
    (∀ i : {i // d i ≤ n}, Ext X (M i) (n - d i)) →+ Ext (U.obj X) N n where
  toFun y := ∑ i, ((y i).mapExactFunctor U).comp (x i) (Nat.sub_add_cancel i.2)
  map_zero' := by simp
  map_add' y z := by simp [Finset.sum_add_distrib]

theorem extSum_apply (X : A) (n : ℕ) (y : ∀ i : {i // d i ≤ n}, Ext X (M i) (n - d i)) :
    extSum U x X n y =
      ∑ i, ((y i).mapExactFunctor U).comp (x i) (Nat.sub_add_cancel i.2) := rfl

/-- The map is natural in the first object. -/
theorem extSum_precomp {X X' : A} (f : X' ⟶ X) (n : ℕ)
    (y : ∀ i : {i // d i ≤ n}, Ext X (M i) (n - d i)) :
    extSum U x X' n (fun i => (Ext.mk₀ f).comp (y i) (zero_add _)) =
      (Ext.mk₀ (U.map f)).comp (extSum U x X n y) (zero_add n) := by
  rw [extSum_apply, extSum_apply, Ext.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc]
  lia

/-- The map and the classes of short exact sequences. -/
theorem extSum_extClass {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ)
    (y : ∀ i : {i // d i ≤ n}, Ext S.X₁ (M i) (n - d i)) :
    extSum U x S.X₃ (n + 1) (fun i => if h : d i ≤ n then
      hS.extClass.comp (y ⟨i, h⟩) (by lia) else 0) =
        (hS.map_of_exact U).extClass.comp (extSum U x S.X₁ n y) (add_comm 1 n) := by
  refine Eq.trans ?_ (Ext.comp_sum (hS.map_of_exact U).extClass _ _).symm
  refine (Fintype.sum_of_injective (fun i : {i // d i ≤ n} =>
    (⟨i, i.2.trans (Nat.le_succ n)⟩ : {i // d i ≤ n + 1})) (fun i j h => Subtype.ext
      (by simpa using h)) _ _ (fun i hi => ?_) fun i => ?_).symm
  · dsimp only
    rw [dif_neg fun h => hi ⟨⟨i, h⟩, rfl⟩, Ext.mapExactFunctor_zero, Ext.zero_comp]
  · dsimp only
    rw [dif_pos i.2, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass U hS]
    exact (Ext.comp_assoc _ _ _ _ _ (by lia)).symm

/-- The map is bijective on a coproduct if it is so on the summands. -/
theorem bijective_extSum_of_isColimit [EnoughInjectives A] [EnoughInjectives B] {κ : Type t}
    {P : κ → A} {c : Cofan P} (hc : IsColimit c)
    (hc' : IsColimit (Cofan.mk (U.obj c.pt) fun s => U.map (c.inj s))) {n : ℕ}
    (h : ∀ s, Function.Bijective (extSum U x (P s) n)) :
    Function.Bijective (extSum U x c.pt n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun z => ?_⟩
  · refine funext fun i => (bijective_ext_of_isColimit hc _ _).1 (funext fun s => ?_)
    have h1 := (injective_iff_map_eq_zero _).1 (h s).1 _
      ((extSum_precomp U x (c.inj s) n y).trans (by rw [hy, Ext.comp_zero]))
    simpa using congrFun h1 i
  · choose y hy using fun s => (h s).2 ((Ext.mk₀ (U.map (c.inj s))).comp z (zero_add n))
    choose w hw using fun i : {i // d i ≤ n} =>
      (bijective_ext_of_isColimit hc (M i) (n - d i)).2 fun s => y s i
    refine ⟨w, (bijective_ext_of_isColimit hc' N n).1 (funext fun s => ?_)⟩
    refine (extSum_precomp U x (c.inj s) n w).symm.trans (Eq.trans ?_ (hy s))
    exact congrArg _ (funext fun i => congrFun (hw i) s)

/-- A class of degree zero that vanishes on a cover is zero. -/
theorem eq_zero_of_precomp_eq_zero {X X' Y : A} (f : X' ⟶ X) [Epi f] {e : ℕ} (he : e = 0)
    (y : Ext X Y e) (h : (Ext.mk₀ f).comp y (zero_add e) = 0) : y = 0 := by
  subst he
  exact (injective_iff_map_eq_zero _).1 (Ext.precomp_mk₀_injective_of_epi Y f) y h

/-- Injectivity on the last object of a short exact sequence. -/
theorem injective_extSum_of_shortExact {S : ShortComplex A} (hS : S.ShortExact) {n : ℕ}
    (h₂ : Function.Injective (extSum U x S.X₂ n))
    (h : ∀ m, m + 1 = n → Function.Surjective (extSum U x S.X₂ m) ∧
      Function.Injective (extSum U x S.X₁ m)) : Function.Injective (extSum U x S.X₃ n) := by
  have := hS.epi_g
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  have h0 : ∀ i, (Ext.mk₀ S.g).comp (y i) (zero_add _) = 0 := congrFun
    ((injective_iff_map_eq_zero _).1 h₂ _ ((extSum_precomp U x S.g n y).trans
      (by rw [hy, Ext.comp_zero])))
  cases n with
  | zero => exact funext fun i => eq_zero_of_precomp_eq_zero S.g (by lia) _ (h0 i)
  | succ n =>
    obtain ⟨hsurj, hinj⟩ := h n rfl
    choose z hz using fun i : {i // d i ≤ n} => Ext.contravariant_sequence_exact₃ hS _
      (y ⟨i, i.2.trans (Nat.le_succ n)⟩) (h0 _) (n₀ := n - d i) (by have := i.2; lia)
    have hyz : y = fun i : {i // d i ≤ n + 1} => if h : d i ≤ n then
        hS.extClass.comp (z ⟨i, h⟩) (by lia) else 0 := funext fun i => by
      split_ifs with hi
      · exact (hz ⟨i, hi⟩).symm
      · exact eq_zero_of_precomp_eq_zero S.g (by have := i.2; lia) _ (h0 i)
    rw [hyz, extSum_extClass] at hy
    obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₁ (hS.map_of_exact U) N _ _ hy
    obtain ⟨v, rfl⟩ := hsurj w
    have h1 := hinj ((extSum_precomp U x S.f n v).trans hw)
    refine funext fun i => (congrFun hyz i).trans ?_
    split_ifs with hi
    · rw [← h1, hS.extClass_comp_assoc]
      rfl
    · rfl

/-- Surjectivity on the last object of a short exact sequence. -/
theorem surjective_extSum_of_shortExact {S : ShortComplex A} (hS : S.ShortExact) {n : ℕ}
    (h₂ : Function.Surjective (extSum U x S.X₂ n)) (h₁ : Function.Injective (extSum U x S.X₁ n))
    (h : ∀ m, m + 1 = n → Function.Surjective (extSum U x S.X₁ m)) :
    Function.Surjective (extSum U x S.X₃ n) := by
  intro z
  have hS' := hS.map_of_exact U
  have : Epi (U.map S.g) := hS'.epi_g
  obtain ⟨v, hv⟩ := h₂ ((Ext.mk₀ (U.map S.g)).comp z (zero_add n))
  have h0 : (fun i => (Ext.mk₀ S.f).comp (v i) (zero_add _)) = 0 := by
    refine (injective_iff_map_eq_zero _).1 h₁ _ ((extSum_precomp U x S.f n v).trans ?_)
    rw [hv, Ext.mk₀_comp_mk₀_assoc, ← U.map_comp, S.zero, U.map_zero, Ext.mk₀_zero, Ext.zero_comp]
  choose y hy using fun i => Ext.contravariant_sequence_exact₂ hS _ (v i) (congrFun h0 i)
  have h1 : (Ext.mk₀ (U.map S.g)).comp (extSum U x S.X₃ n y - z) (zero_add n) = 0 := by
    rw [sub_eq_add_neg, Ext.comp_add, Ext.comp_neg, ← hv, ← extSum_precomp, funext hy,
      add_neg_cancel]
  cases n with
  | zero => exact ⟨y, sub_eq_zero.1 (eq_zero_of_precomp_eq_zero _ rfl _ h1)⟩
  | succ n =>
    obtain ⟨t, ht⟩ := Ext.contravariant_sequence_exact₃ hS' N _ h1 (add_comm 1 n)
    obtain ⟨w, rfl⟩ := h n rfl t
    rw [← extSum_extClass U x hS] at ht
    exact ⟨y - _, by rw [map_sub, ht, sub_sub_cancel]⟩

/-- **Generators are enough**: the map is bijective on every object if it is so on generators. -/
theorem bijective_extSum [IsGrothendieckAbelian.{t} A] [EnoughInjectives B]
    [PreservesColimitsOfSize.{t, t} U] {P : ObjectProperty A} (hP : P.IsSeparating)
    (h : ∀ Y, P Y → ∀ n, Function.Bijective (extSum U x Y n)) (X : A) (n : ℕ) :
    Function.Bijective (extSum U x X n) := by
  have key (X : A) : ∃ S : ShortComplex A, S.ShortExact ∧ S.X₃ = X ∧
      ∀ n, Function.Bijective (extSum U x S.X₂ n) := by
    obtain ⟨κ, Y, p, hY, _⟩ := exists_epi_of_isSeparating hP X
    refine ⟨ShortComplex.mk (kernel.ι p) p (kernel.condition p),
      { exact := ShortComplex.exact_kernel p }, rfl, fun n => ?_⟩
    exact bijective_extSum_of_isColimit U x (coproductIsCoproduct _)
      (isColimitCofanMkObjOfIsColimit U _ _ (coproductIsCoproduct _)) fun s => h _ (hY s) n
  induction n generalizing X with
  | zero =>
    have hinj (X : A) : Function.Injective (extSum U x X 0) := by
      obtain ⟨S, hS, rfl, h₂⟩ := key X
      exact injective_extSum_of_shortExact U x hS (h₂ 0).1 fun m hm => by lia
    obtain ⟨S, hS, rfl, h₂⟩ := key X
    exact ⟨hinj _, surjective_extSum_of_shortExact U x hS (h₂ 0).2 (hinj _) fun m hm => by lia⟩
  | succ n ih =>
    have hinj (X : A) : Function.Injective (extSum U x X (n + 1)) := by
      obtain ⟨S, hS, rfl, h₂⟩ := key X
      exact injective_extSum_of_shortExact U x hS (h₂ _).1 fun m hm => by
        obtain rfl : m = n := by lia
        exact ⟨(h₂ m).2, (ih _).1⟩
    obtain ⟨S, hS, rfl, h₂⟩ := key X
    exact ⟨hinj _, surjective_extSum_of_shortExact U x hS (h₂ _).2 (hinj _) fun m hm => by
      obtain rfl : m = n := by lia
      exact (ih _).2⟩

end StatementNotions.EtaleCohomology
