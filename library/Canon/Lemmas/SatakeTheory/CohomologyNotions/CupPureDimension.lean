import Canon.Lemmas.SatakeTheory.CohomologyNotions.PureDimension
import Canon.Lemmas.SatakeTheory.PushforwardCup

/-!
# The cup product in pure dimension

For `X` smooth of pure dimension `d`, where `H^e(X, M) = Ext^{d+e}(O_X, M)`, the cup product with a
class `c` of `O_X` is the Yoneda product: `x` goes to `c` followed by `x`.

* `SatakeTheory.pointPushforwardCup_lof`: the result.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement
open scoped DirectSum

namespace SatakeTheory

/-- A class restricted along a map with a left inverse, composed with a restricted class. -/
theorem comp_comp_of_retraction {C : Type*} [Category* C] [Abelian C] [HasExt C] {O P M : C}
    {ι : P ⟶ O} {r : O ⟶ P} (hr : r ≫ ι = 𝟙 O) {a m n : ℕ} (c : Ext O O a) (z : Ext O M m)
    (h : a + m = n) :
    ((Ext.mk₀ ι).comp (c.comp (Ext.mk₀ r) (add_zero a)) (zero_add a)).comp
        ((Ext.mk₀ ι).comp z (zero_add m)) h = (Ext.mk₀ ι).comp (c.comp z h) (zero_add n) := by
  rw [Ext.comp_assoc _ _ _ (zero_add a) h (by omega), Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀_assoc, hr, Ext.mk₀_id_comp]

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (d : ℕ)
  [SmoothOfRelativeDimension d X.hom] [Smooth X.hom]
  (M : SheafOfModules.{u} (differentialOperatorSheaf X))

omit [CharZero k] [SmoothOfRelativeDimension d X.hom] [Smooth X.hom] in
/-- Composition with a class in integer degrees is composition with it. -/
theorem cupInDegree_apply {O : SheafOfModules.{u} (differentialOperatorSheaf X)} {a : ℕ}
    (c : Ext O O a) {i j : ℤ} (h : i + a = j) (x : IntExt O M i) {m n : ℕ} (hm : (m : ℤ) = i)
    (hn : (n : ℤ) = j) (hmn : a + m = n) :
    cupInDegree X c i j h M x ⟨n, hn⟩ = c.comp (x ⟨m, hm⟩) hmn := by
  have key : ∀ (q : ℕ) (hq : (q : ℤ) = i) (hqn : a + q = n),
      c.comp (x ⟨q, hq⟩) hqn = c.comp (x ⟨m, hm⟩) hmn := fun q hq hqn => by
    obtain rfl : q = m := by omega
    rfl
  have ha : a ≤ n := by omega
  refine Eq.trans ?_ (key (n - a) (by omega) (by omega))
  unfold cupInDegree
  rw [LinearMap.pi_apply, dif_pos ha]
  rfl

/-- The comparison restricts a class to the part of the given dimension, which is everything. -/
theorem ι_comp_pointPushforwardEquiv {e : ℤ} {m : ℕ} (hm : (m : ℤ) = d + e)
    (y : (pointPushforward X e).obj M) :
    (Ext.mk₀ (sectionsSupportedInι (structureModule X) (dimensionLocus X d))).comp
      (pointPushforwardEquiv X d M hm y) (zero_add m) = y d ⟨m, hm⟩ := by
  have := isIso_sectionsSupportedInι (structureModule X) (dimensionLocus_eq_top X d)
  exact (congrArg (fun z => Ext.comp _ z (zero_add m)) (show pointPushforwardEquiv X d M hm y =
    (Ext.mk₀ (inv (sectionsSupportedInι (structureModule X) (dimensionLocus X d)))).comp
      (y d ⟨m, hm⟩) (zero_add m) from rfl)).trans (by simp)

/-- **In pure dimension the cup product with a class is the Yoneda product with it.** -/
theorem pointPushforwardCup_lof {a : ℕ} (c : Ext (structureModule X) (structureModule X) a) {e : ℤ}
    {m n : ℕ} (hm : (m : ℤ) = d + e) (hn : a + m = n) (x : Ext (structureModule X) M m) :
    ((pointPushforwardCup X c).app M).hom
        (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e
          ((pointPushforwardEquiv X d M hm).symm x)) =
      DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) (e + a)
        ((pointPushforwardEquiv X d M (show (n : ℤ) = d + (e + a) by omega)).symm
          (c.comp x hn)) := by
  rw [pointPushforwardCup_lof_apply]
  congr 1
  refine (LinearEquiv.eq_symm_apply _).2 ?_
  obtain ⟨y, rfl⟩ := (pointPushforwardEquiv X d M hm).surjective x
  rw [LinearEquiv.symm_apply_apply]
  have := isIso_sectionsSupportedInι (structureModule X) (dimensionLocus_eq_top X d)
  let ι := sectionsSupportedInι (structureModule X) (dimensionLocus X d)
  have hinj : ∀ z z' : Ext (structureModule X) M n, (Ext.mk₀ ι).comp z (zero_add n) =
      (Ext.mk₀ ι).comp z' (zero_add n) → z = z' := fun z z' h => by
    have := congrArg (fun w => (Ext.mk₀ (inv ι)).comp w (zero_add n)) h
    simpa using this
  have hr : structureModuleRetraction X d ≫ ι = 𝟙 _ :=
    (cancel_epi ι).1 (by
      rw [← Category.assoc, ι_comp_retraction, Category.id_comp, Category.comp_id])
  refine hinj _ _ ((ι_comp_pointPushforwardEquiv X d M _ _).trans ?_)
  refine (cupInDegree_apply X M (classOfDim X c d) _ (y d) hm _ hn).trans ?_
  rw [← ι_comp_pointPushforwardEquiv X d M hm y]
  exact comp_comp_of_retraction hr c _ hn

end SatakeTheory

end
