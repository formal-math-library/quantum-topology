/-
Deligne–Kelly products are invariant under linear equivalences of the two factors.
-/
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.PrTensor.Tensor
import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-!
# Deligne–Kelly products and equivalences of the factors

* `PrTensor.IsCocontinuousBilinear.precomp`: a cocontinuous bilinear functor composed with
  cocontinuous linear functors in its two variables is cocontinuous bilinear.
* `PrTensor.IsDeligneKellyProduct.precomp_equivalence`: if `T : M × N → P` exhibits `P` as a
  Deligne–Kelly product and `a : M' ≌ M`, `b : N' ≌ N` are linear equivalences, then
  `(m', n') ↦ T (a m', b n')` exhibits `P` as a Deligne–Kelly product of `M'` and `N'`.
-/

namespace PrTensor

open CategoryTheory CategoryTheory.Limits

universe u

variable {k : Type u} [Field k]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
variable {M' : Type (u + 1)} [Category.{u} M'] [Preadditive M'] [Linear k M']
variable {N' : Type (u + 1)} [Category.{u} N'] [Preadditive N'] [Linear k N']
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

/-- A cocontinuous bilinear functor composed with cocontinuous linear functors in its two
variables is cocontinuous bilinear. -/
theorem IsCocontinuousBilinear.precomp {F : M ⥤ N ⥤ L} (hF : IsCocontinuousBilinear k F)
    {a : M' ⥤ M} {b : N' ⥤ N} (ha : IsCocontinuousLinear k a)
    (hb : IsCocontinuousLinear k b) :
    IsCocontinuousBilinear k (a ⋙ F ⋙ (Functor.whiskeringLeft N' N L).obj b) :=
  ⟨fun m' => hb.comp k (hF.1 (a.obj m')), fun n' => ha.comp k (hF.2 (b.obj n'))⟩

/-- The functor of a linear equivalence is cocontinuous linear. -/
theorem isCocontinuousLinear_equivalence_functor (a : M' ≌ M) [a.functor.Additive]
    [a.functor.Linear k] : IsCocontinuousLinear k a.functor :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The inverse of a linear equivalence is cocontinuous linear. -/
theorem isCocontinuousLinear_equivalence_inverse (a : M' ≌ M) [a.functor.Additive]
    [a.functor.Linear k] : IsCocontinuousLinear k a.inverse :=
  ⟨inferInstance, inferInstance, inferInstance⟩

instance : (cocontinuousBilinear k M N L).IsClosedUnderIsomorphisms where
  of_iso e h := IsCocontinuousBilinear.of_iso e h

/-- Restriction of functors of two variables along two equivalences, as an equivalence of
functor categories: `F ↦ ((m', n') ↦ F (a m', b n'))`. -/
def precompEquivalence (a : M' ≌ M) (b : N' ≌ N) (L : Type (u + 1)) [Category.{u} L] :
    (M ⥤ N ⥤ L) ≌ (M' ⥤ N' ⥤ L) :=
  (a.symm.congrLeft).trans ((b.symm.congrLeft).congrRight)

/-- A functor of two variables is cocontinuous bilinear exactly when its restriction along two
linear equivalences is. -/
theorem cocontinuousBilinear_inverseImage_precompEquivalence (a : M' ≌ M) (b : N' ≌ N)
    [a.functor.Additive] [a.functor.Linear k] [b.functor.Additive] [b.functor.Linear k] :
    (cocontinuousBilinear k M' N' L).inverseImage (precompEquivalence a b L).functor =
      cocontinuousBilinear k M N L := by
  ext F
  constructor
  · intro h
    have h' : IsCocontinuousBilinear k
        (a.functor ⋙ F ⋙ (Functor.whiskeringLeft N' N L).obj b.functor) := h
    have h'' : IsCocontinuousBilinear k
        ((precompEquivalence a b L).inverse.obj ((precompEquivalence a b L).functor.obj F)) :=
      h'.precomp (isCocontinuousLinear_equivalence_inverse a)
        (isCocontinuousLinear_equivalence_inverse b)
    exact h''.of_iso (((precompEquivalence a b L).unitIso.app F).symm)
  · intro h
    exact IsCocontinuousBilinear.precomp (F := F) h (isCocontinuousLinear_equivalence_functor a)
      (isCocontinuousLinear_equivalence_functor b)

/-- Deligne–Kelly products are invariant under linear equivalences of the two factors: if `T`
exhibits `P` as a Deligne–Kelly product of `M` and `N` and `a : M' ≌ M`, `b : N' ≌ N` are
linear equivalences, then `(m', n') ↦ T (a m', b n')` exhibits `P` as a Deligne–Kelly product
of `M'` and `N'`. -/
theorem IsDeligneKellyProduct.precomp_equivalence {T : M ⥤ N ⥤ P}
    (h : IsDeligneKellyProduct k T) (a : M' ≌ M) (b : N' ≌ N) [a.functor.Additive]
    [a.functor.Linear k] [b.functor.Additive] [b.functor.Linear k] :
    IsDeligneKellyProduct k (a.functor ⋙ T ⋙ (Functor.whiskeringLeft N' N P).obj b.functor) where
  isLocallyPresentable := h.isLocallyPresentable
  isCocontinuousBilinear := h.isCocontinuousBilinear.precomp
    (isCocontinuousLinear_equivalence_functor a) (isCocontinuousLinear_equivalence_functor b)
  isEquivalence L _ _ _ _ := by
    have := h.isEquivalence L
    let R : (cocontinuousBilinear k M N L).FullSubcategory ≌
        (cocontinuousBilinear k M' N' L).FullSubcategory :=
      (precompEquivalence a b L).congrFullSubcategory
        (cocontinuousBilinear_inverseImage_precompEquivalence a b)
    have e : postcompBilinear k L T h.isCocontinuousBilinear ⋙ R.functor ≅
        postcompBilinear k L (a.functor ⋙ T ⋙ (Functor.whiskeringLeft N' N P).obj b.functor)
          (h.isCocontinuousBilinear.precomp (isCocontinuousLinear_equivalence_functor a)
            (isCocontinuousLinear_equivalence_functor b)) :=
      NatIso.ofComponents (fun G => ObjectProperty.isoMk _ (Iso.refl _)) (fun {G G'} θ => by
        apply ObjectProperty.hom_ext
        ext m n
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
    exact Functor.isEquivalence_of_iso e

end PrTensor
