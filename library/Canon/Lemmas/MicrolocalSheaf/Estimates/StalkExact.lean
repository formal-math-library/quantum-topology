/-
Points where the cohomology sheaves of a complex of sheaves vanish.
-/
import Canon.Lemmas.MicrolocalSheaf.Derived.SheafFunctors
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Canon.Lemmas.MicrolocalSheaf.Restriction
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Exact stalks

At a point where the stalks of the cohomology sheaves of a complex vanish, every cocycle of
sections is a coboundary near the point.

## Main results

* `TopCat.SheafComplex.relAcyclicAt_bot_of_isZero_stalk`.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal

noncomputable section

namespace TopCat.SheafComplex

variable {R : Type u} [Ring R] {X : TopCat.{u}}
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  {I : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ}

/-- If the stalks at `x` of the cohomology sheaves vanish, then near `x` every cocycle is a
coboundary. -/
theorem relAcyclicAt_bot_of_isZero_stalk {x : X}
    (h : ∀ n, IsZero ((moduleStalk R x).obj
      ((DerivedCategory.homologyFunctor _ n).obj (DerivedCategory.Q.obj I)))) :
    RelAcyclicAt I ⊥ ⊤ x := by
  intro k V hxV c hc
  have hx : x ∈ V ⊓ ⊤ := ⟨hxV, True.intro⟩
  have h0 : IsZero ((moduleStalk R x).obj (I.sc' (k - 1) k (k + 1)).homology) :=
    (h k).of_iso ((moduleStalk R x).mapIso
      (((I.homologyIsoSc' (k - 1) k (k + 1) (by simp) (by simp)).symm ≪≫
        ((DerivedCategory.homologyFunctorFactors _ k).app I).symm)))
  have hex : ((I.sc' (k - 1) k (k + 1)).map (moduleStalk R x)).Exact :=
    (ShortComplex.exact_iff_isZero_homology _).2
      (h0.of_iso ((I.sc' (k - 1) k (k + 1)).mapHomologyIso (moduleStalk R x)))
  have hker : (moduleStalk R x).map (I.d k (k + 1))
      ((I.X k).presheaf.germ (V ⊓ ⊤) x hx c) = 0 := by
    refine (TopCat.Presheaf.stalkFunctor_map_germ_apply' (V ⊓ ⊤) x hx (I.d k (k + 1)).hom c).trans ?_
    refine (congrArg _ (hc.1 (k + 1))).trans ?_
    exact map_zero _
  obtain ⟨e, he⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex _ hker
  obtain ⟨U, hxU, s, rfl⟩ := (I.X (k - 1)).presheaf.exists_germ_eq e
  have hgerm : (I.X k).presheaf.germ U x hxU (diff I (k - 1) k U s) =
      (I.X k).presheaf.germ (V ⊓ ⊤) x hx c :=
    (TopCat.Presheaf.stalkFunctor_map_germ_apply' U x hxU (I.d (k - 1) k).hom s).symm.trans he
  obtain ⟨W, hxW, iU, iV, hW⟩ := TopCat.Presheaf.germ_eq (I.X k).presheaf x hxU hx _ _ hgerm
  refine ⟨W, iV.le.trans inf_le_left, hxW,
    SheafComplex.res I (inf_le_left.trans iU.le : W ⊓ ⊤ ≤ U) s, isRel_bot _, ?_⟩
  rw [← res_diff, ← res_res (inf_le_left : W ⊓ ⊤ ≤ W) iU.le]
  show res I _ ((I.X k).presheaf.map (homOfLE iU.le).op (diff I (k - 1) k U s)) = _
  rw [show (homOfLE iU.le) = iU from rfl, hW]
  exact res_res (inf_le_left : W ⊓ ⊤ ≤ W) iV.le c

end TopCat.SheafComplex
