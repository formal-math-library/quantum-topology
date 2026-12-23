/-
Simple D-modules with the same restriction to an open subset are isomorphic.
-/
import Canon.Lemmas.SatakeCategory.SelfExtension
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Simple D-modules are determined by their restriction

Let `W` be an open subset meeting every affine open in a quasi-compact set. Two simple
quasi-coherent D-modules with isomorphic non-zero restrictions to `W` are isomorphic: the graph
of the isomorphism extends to a submodule of the sum that projects isomorphically to both. So an
intermediate extension is determined by the connection on the orbit, without direct image
functors.

## Main results

* `ClassicalLanglands.nonempty_iso_of_over_iso`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedGeometry Opposite TopologicalSpace

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {W : X.left.Opens}
  (hW : ∀ U : X.left.Opens, IsAffineOpen U → IsCompact ((U ⊓ W : X.left.Opens) : Set X.left))

include hW

/-- Simple D-modules with isomorphic non-zero restrictions to `W` are isomorphic. -/
theorem nonempty_iso_of_over_iso {A B : DModule X} [Simple A] [Simple B]
    (hA : ¬ IsZero (A.obj.over W)) (e : A.obj.over W ≅ B.obj.over W) : Nonempty (A ≅ B) := by
  let F := SheafOfModules.overFunctor (differentialOperatorSheaf X) W
  let σ : A.obj.over W ⟶ (A ⊞ B).obj.over W :=
    F.map (biprod.inl : A ⟶ A ⊞ B).hom + e.hom ≫ F.map (biprod.inr : B ⟶ A ⊞ B).hom
  have hfst : σ ≫ F.map (biprod.fst : A ⊞ B ⟶ A).hom = 𝟙 (A.obj.over W) := by
    refine (Preadditive.add_comp _ _ _ _ _ _).trans ?_
    rw [Category.assoc, ← F.map_comp, ← F.map_comp,
      show (biprod.inl : A ⟶ A ⊞ B).hom ≫ (biprod.fst : A ⊞ B ⟶ A).hom = 𝟙 A.obj from
        congr(($(biprod.inl_fst (X := A) (Y := B))).hom),
      show (biprod.inr : B ⟶ A ⊞ B).hom ≫ (biprod.fst : A ⊞ B ⟶ A).hom = 0 from
        congr(($(biprod.inr_fst (X := A) (Y := B))).hom),
      F.map_id, F.map_zero, comp_zero, add_zero]
  have hsnd : σ ≫ F.map (biprod.snd : A ⊞ B ⟶ B).hom = e.hom := by
    refine (Preadditive.add_comp _ _ _ _ _ _).trans ?_
    rw [Category.assoc, ← F.map_comp, ← F.map_comp,
      show (biprod.inr : B ⟶ A ⊞ B).hom ≫ (biprod.snd : A ⊞ B ⟶ B).hom = 𝟙 B.obj from
        congr(($(biprod.inr_snd (X := A) (Y := B))).hom),
      show (biprod.inl : A ⟶ A ⊞ B).hom ≫ (biprod.snd : A ⊞ B ⟶ B).hom = 0 from
        congr(($(biprod.inl_snd (X := A) (Y := B))).hom),
      F.map_id, F.map_zero, zero_add]
    exact Category.comp_id _
  have : Mono σ := mono_of_mono_fac hfst
  let N : DModule X := ⟨_, isQuasicoherentDModule_extendRange hW σ A.property (A ⊞ B).property⟩
  let ι : N ⟶ A ⊞ B := ObjectProperty.homMk (SheafOfModules.extendRangeι σ)
  have hfst' : ∀ {U : X.left.Opens} (hU : U ≤ W) (x : A.obj.val.obj (op U)),
      (biprod.fst : A ⊞ B ⟶ A).hom.val.app (op U) (SheafOfModules.overApp σ hU x) = x :=
    fun hU x => congr(($hfst).val.app (op (Over.mk (homOfLE hU))) x)
  have hmem : ∀ {U : X.left.Opens} (hU : U ≤ W) (x : A.obj.val.obj (op U)),
      SheafOfModules.overApp σ hU x ∈ (SheafOfModules.extendRangeSubmodule σ).obj (op U) :=
    fun hU x => ⟨A.obj.val.map (homOfLE inf_le_left).op x,
      (SheafOfModules.overApp_map σ hU inf_le_right inf_le_left x).symm⟩
  have ht0 : ι ≫ biprod.fst ≠ 0 := fun h =>
    hA ((SheafOfModules.isZero_over_iff _).2 fun U hU => subsingleton_of_forall_eq 0 fun x =>
      (hfst' hU x).symm.trans congr(($h).hom.val.app (op U) (⟨_, hmem hU x⟩ :
        (SheafOfModules.extendRangeSubmodule σ).obj (op U))))
  have hu0 : ι ≫ biprod.snd ≠ 0 := fun h => hA <| (IsZero.iff_id_eq_zero _).2 <| by
    rw [← e.hom_inv_id, show e.hom = 0 from ?_, zero_comp]
    ext ⟨T⟩ x
    exact congr(($hsnd).val.app (op T) x).symm.trans congr(($h).hom.val.app (op T.left)
      (⟨_, hmem (leOfHom T.hom) x⟩ : (SheafOfModules.extendRangeSubmodule σ).obj (op T.left)))
  have : Mono (ι ≫ biprod.fst) := by
    refine Preadditive.mono_of_cancel_zero _ fun {P} g hg => ?_
    suffices h : (g ≫ ι ≫ biprod.snd).hom = 0 by
      have hι : Mono ι :=
        (ObjectProperty.ι _).mono_of_mono_map (inferInstanceAs (Mono (SheafOfModules.extendRangeι σ)))
      rw [← cancel_mono ι, zero_comp]
      exact biprod.hom_ext _ _ (by simpa using hg)
        (by simpa using ObjectProperty.hom_ext _ (g := 0) h)
    refine SheafOfModules.eq_zero_of_over_eq_zero
      (injective_res_of_isSimple hW (fun h => hA (h.of_iso e))) _ ?_
    ext ⟨T⟩ z
    have hT : T.left ≤ W := leOfHom T.hom
    obtain ⟨x, hx⟩ := (g.hom.val.app (op T.left) z).2
    set n := ι.hom.val.app (op T.left) (g.hom.val.app (op T.left) z)
    have hn : n = SheafOfModules.overApp σ hT
        (A.obj.val.map (homOfLE (le_inf le_rfl hT)).op x) := by
      rw [← SheafOfModules.overApp_map σ inf_le_right hT (le_inf le_rfl hT) x, hx]
      simp [n, ι, ← PresheafOfModules.map_comp_apply, ← op_comp]
      rfl
    have hx0 : A.obj.val.map (homOfLE (le_inf le_rfl hT)).op x = 0 :=
      (hfst' hT _).symm.trans ((congrArg _ hn.symm).trans congr(($hg).hom.val.app (op T.left) z))
    change (biprod.snd : A ⊞ B ⟶ B).hom.val.app (op T.left) n = 0
    rw [hn.trans ((congrArg _ hx0).trans (SheafOfModules.overApp_zero σ hT))]
    exact map_zero _
  have : IsIso (ι ≫ biprod.fst) := isIso_of_mono_of_nonzero ht0
  have : Simple N := Simple.of_iso (asIso (ι ≫ (biprod.fst : A ⊞ B ⟶ A)))
  have : IsIso (ι ≫ biprod.snd) := isIso_of_hom_simple hu0
  exact ⟨(asIso (ι ≫ biprod.fst)).symm ≪≫ asIso (ι ≫ biprod.snd)⟩

end ClassicalLanglands
