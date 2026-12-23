import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.MayerVietoris
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.ChernClass.FrameSplitting

/-!
# The first Chern class on the union of two opens with frames

Let `L` have frames `e` on `U` and `e' = g e` on `V`. On `U ⊔ V` the Chern class of `L` is, up to
sign, the connecting class of the cover composed with the class of `dlog g` in `Ext¹` of
`O_{U ⊓ V}` by `O`. So the class does not kill `v` in `Ext^p(O, M)` if that class times `v` is not
a difference of classes on `U` and on `V`.

## Main definitions

* `ClassicalLanglands.frameClass`: the class of `dlog g`.

## Main results

* `ClassicalLanglands.ι_comp_chernClass`: the formula.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace SatakePackage.ExtExternal

variable {C : Type*} [Category* C] [Abelian C] [HasExt C]

/-- Two classes of degree one composed, pulled back along a map over which one of them is the
image of a class that anticommutes with a connecting class. -/
theorem comp_comp_eq_neg {O O' O'' N N' N'' Z : C} (a : Ext O N 1) (b : Ext N Z 1)
    (a' : Ext O' N' 1) (a'' : Ext O'' N'' 1) (m : Ext O' O'' 1) (m' : Ext N' N'' 1) {i : O' ⟶ O}
    {j : N' ⟶ N} {φ : N'' ⟶ Z}
    (e₁ : a'.comp (Ext.mk₀ j) (add_zero 1) = (Ext.mk₀ i).comp a (zero_add 1))
    (e₂ : m'.comp (Ext.mk₀ φ) (add_zero 1) = (Ext.mk₀ j).comp b (zero_add 1))
    (e₃ : m.comp a'' (rfl : 1 + 1 = 2) + a'.comp m' rfl = 0) :
    (Ext.mk₀ i).comp (a.comp b rfl) (zero_add 2) =
      -(m.comp (a''.comp (Ext.mk₀ φ) (add_zero 1)) rfl) := by
  rw [← Ext.comp_assoc _ _ _ (zero_add 1) rfl (by lia), ← e₁,
    Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 1) (by lia), ← e₂,
    ← Ext.comp_assoc _ _ _ rfl (add_zero 1) (by lia), eq_neg_of_add_eq_zero_right e₃, Ext.neg_comp,
    Ext.comp_assoc _ _ _ rfl (add_zero 1) (by lia)]

/-- A class on a biproduct composed with the difference map is the difference of its parts. -/
theorem mk₀_lift_neg_comp {A P Q M : C} (a : A ⟶ P) (b : A ⟶ Q) {n : ℕ} (x : Ext (P ⊞ Q) M n) :
    (Ext.mk₀ (biprod.lift a (-b))).comp x (zero_add n) =
      (Ext.mk₀ a).comp ((Ext.mk₀ biprod.inl).comp x (zero_add n)) (zero_add n) -
        (Ext.mk₀ b).comp ((Ext.mk₀ biprod.inr).comp x (zero_add n)) (zero_add n) := by
  rw [Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc, biprod.lift_eq, Preadditive.neg_comp,
    Ext.mk₀_add, Ext.add_comp, Ext.mk₀_neg, Ext.neg_comp, sub_eq_add_neg]

/-- If a class restricts to minus a connecting class times `a` and kills `v`, then `a` times `v`
comes from the middle term. -/
theorem exists_eq_of_neg_comp_comp_eq_zero {S : ShortComplex C} (hS : S.ShortExact) {O N : C}
    {c : Ext O N 2} {i : S.X₃ ⟶ O} {a : Ext S.X₁ N 1} {M : C} {p : ℕ} (v : Ext N M p)
    (e : (Ext.mk₀ i).comp c (zero_add 2) = -(hS.extClass.comp a rfl))
    (h0 : c.comp v (rfl : 2 + p = 2 + p) = 0) :
    ∃ x : Ext S.X₂ M (1 + p), (Ext.mk₀ S.f).comp x (zero_add (1 + p)) = a.comp v rfl := by
  refine Ext.contravariant_sequence_exact₁ hS M (a.comp v rfl)
    (by lia : 1 + (1 + p) = 2 + p) ?_
  rw [← Ext.comp_assoc _ _ _ (rfl : 1 + 1 = 2) rfl (by lia), ← neg_eq_zero, ← Ext.neg_comp, ← e,
    Ext.comp_assoc _ _ _ (zero_add 2) rfl (by lia), h0, Ext.comp_zero]

end SatakePackage.ExtExternal

end

noncomputable section

namespace SatakePackage.LanglandsStatement

open _root_.LanglandsStatement

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite TopologicalSpace

attribute [local instance] SheafOfModules.hasExt

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} (U V : Opens X)
  {N D O O' E : SheafOfModules.{u} R} {a : N ⟶ D} {b : D ⟶ O} {w : a ≫ b = 0} {c : O' ⟶ E}
  {d : E ⟶ N} {w' : c ≫ d = 0}

/-- The product of an extension with one that splits over two opens is on the union minus the
connecting class of the cover times the difference of the splittings. -/
theorem ι_comp_extClass_comp (hA : (ShortComplex.mk a b w).ShortExact)
    (hB : (ShortComplex.mk c d w').ShortExact) {s : sectionsSupportedIn N U ⟶ E}
    (hs : s ≫ d = sectionsSupportedInι N U) {s' : sectionsSupportedIn N V ⟶ E}
    (hs' : s' ≫ d = sectionsSupportedInι N V) {t : sectionsSupportedIn N (U ⊓ V) ⟶ O'}
    (ht : t ≫ c = sectionsSupportedInOfLE _ inf_le_left ≫ s -
      sectionsSupportedInOfLE _ inf_le_right ≫ s') :
    (Ext.mk₀ (sectionsSupportedInι O (U ⊔ V))).comp (hA.extClass.comp hB.extClass rfl)
        (zero_add 2) =
      -((shortExact_mayerVietoris U V O).extClass.comp
        ((hA.map_of_exact (sectionsSupportedInFunctor (U ⊓ V))).extClass.comp (Ext.mk₀ t)
          (add_zero 1)) rfl) := by
  let A := ShortComplex.mk a b w
  let f₁ : A.map (sectionsSupportedInFunctor (U ⊔ V)) ⟶ A :=
    ShortComplex.homMk (sectionsSupportedInι A.X₁ (U ⊔ V)) (sectionsSupportedInι A.X₂ (U ⊔ V))
      (sectionsSupportedInι A.X₃ (U ⊔ V)) (sectionsSupportedInMap_ι A.f (U ⊔ V)).symm
      (sectionsSupportedInMap_ι A.g (U ⊔ V)).symm
  have e₁ := ShortComplex.ShortExact.extClass_naturality
    (hA.map_of_exact (sectionsSupportedInFunctor (U ⊔ V))) hA f₁
  let f₂ : ShortComplex.mk ((mayerVietorisLeft U V).app N) ((mayerVietorisRight U V).app N)
      (mayerVietorisLift_desc U V N) ⟶ ShortComplex.mk c d w' :=
    ShortComplex.homMk t (biprod.desc s s') (sectionsSupportedInι N (U ⊔ V))
      (by
        refine ht.trans (Eq.trans ?_ biprod.lift_desc.symm)
        rw [Preadditive.neg_comp, ← sub_eq_add_neg])
      (by
        apply biprod.hom_ext'
        · refine (biprod.inl_desc_assoc _ _ _).trans (hs.trans ?_)
          exact ((biprod.inl_desc_assoc _ _ _).trans (sectionsSupportedInOfLE_ι _ _)).symm
        · refine (biprod.inr_desc_assoc _ _ _).trans (hs'.trans ?_)
          exact ((biprod.inr_desc_assoc _ _ _).trans (sectionsSupportedInOfLE_ι _ _)).symm)
  have e₂ := ShortComplex.ShortExact.extClass_naturality (shortExact_mayerVietoris U V N) hB f₂
  exact ExtExternal.comp_comp_eq_neg hA.extClass hB.extClass
    (hA.map_of_exact (sectionsSupportedInFunctor (U ⊔ V))).extClass
    (hA.map_of_exact (sectionsSupportedInFunctor (U ⊓ V))).extClass
    (shortExact_mayerVietoris U V O).extClass (shortExact_mayerVietoris U V N).extClass
    e₁ e₂ (extClass_mayerVietoris_anticomm U V hA)

end SatakePackage.LanglandsStatement

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
  TopologicalSpace DerivedGeometry LanglandsStatement _root_.LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] SheafOfModules.hasExt

set_option synthInstance.maxHeartbeats 400000

variable {L : X.left.Modules} (hL : HasFrames L) {U V : X.left.Opens} {e : Γ(L, U)}
  {e' : Γ(L, V)} (he : IsFrame L e) (he' : IsFrame L e')

/-- The class of the logarithmic derivative of the change of frame on the intersection: the
augmentation extension there, pushed out by the transition. -/
def frameClass :
    Ext (sectionsSupportedIn (structureModule X) (U ⊓ V)) (structureModule X) 1 :=
  (((augmentationSequence_shortExact X).map_of_exact
    (sectionsSupportedInFunctor (U ⊓ V))).extClass).comp
      (Ext.mk₀ (frameTransition he hL he')) (add_zero 1)

/-- On the union the Chern class is minus the connecting class of the cover times the class of
the change of frame. -/
theorem ι_comp_chernClass :
    (Ext.mk₀ (sectionsSupportedInι (structureModule X) (U ⊔ V))).comp (chernClass X L hL)
        (zero_add 2) =
      -((shortExact_mayerVietoris U V (structureModule X)).extClass.comp (frameClass hL he he')
        rfl) := by
  exact LanglandsStatement.ι_comp_extClass_comp U V (augmentationSequence_shortExact X)
    (logSequence_shortExact X L hL) (frameSplitting_comp he) (frameSplitting_comp he')
    (frameTransition_comp he hL he')

end SatakePackage.ClassicalLanglands

end
