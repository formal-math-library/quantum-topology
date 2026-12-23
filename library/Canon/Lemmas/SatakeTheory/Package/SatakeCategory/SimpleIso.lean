import Canon.Lemmas.SatakeTheory.Package.SatakeCategory.SelfExtension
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

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedGeometry Opposite
  TopologicalSpace

namespace SatakePackage.SheafOfModules

open _root_.SheafOfModules

open SatakePackage

/-- `σ` lifts `e` along `q` over `W`. -/
structure IsLiftOver {D : Type u} [Category.{u} D] {K : GrothendieckTopology D}
    {R : Sheaf K RingCat.{u}} {W : D} {A B E : SheafOfModules.{u} R}
    (σ : A.over W ⟶ E.over W) (q : E ⟶ B) (e : A.over W ⟶ B.over W) : Prop where
  comp_map : σ ≫ (overFunctor R W).map q = e

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {W : Opens X} {A B E : SheafOfModules.{u} R} {σ : A.over W ⟶ E.over W} {p : E ⟶ A} {q : E ⟶ B}

/-- A map of the sheaf that does not vanish on the given sections over `W` does not vanish on their
extended range. -/
theorem extendRangeι_comp_ne_zero_of_mono [Mono σ] {e : A.over W ⟶ B.over W} [Mono e]
    (hq : IsLiftOver σ q e) (hA : ¬ IsZero (A.over W)) :
    extendRangeι σ ≫ q ≠ 0 := by
  intro h
  refine hA ((IsZero.iff_id_eq_zero _).2 ((cancel_mono e).1 ?_))
  rw [zero_comp, Category.id_comp]
  ext ⟨T⟩ x
  have hT : T.left ≤ W := leOfHom T.hom
  have hx : overApp σ hT x ∈ (extendRangeSubmodule σ).obj (op T.left) :=
    ⟨A.val.map (homOfLE inf_le_left).op x, (overApp_map σ hT inf_le_right inf_le_left x).symm⟩
  exact congr(($hq.comp_map).val.app (op T) x).symm.trans
    congr(($h).val.app (op T.left) (⟨_, hx⟩ : (extendRangeSubmodule σ).obj (op T.left)))

/-- What dies in `A` dies in every sheaf whose sections are determined on `W`. -/
theorem comp_extendRangeι_comp_eq_zero [Mono σ] (hσ : IsSectionOver σ p)
    (hB : ∀ V : Opens X, Function.Injective
      (B.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op)) {P : SheafOfModules.{u} R}
    {g : P ⟶ extendRange σ} (hg : g ≫ extendRangeι σ ≫ p = 0) : g ≫ extendRangeι σ ≫ q = 0 := by
  refine eq_zero_of_over_eq_zero hB _ ?_
  ext ⟨T⟩ z
  have hT : T.left ≤ W := leOfHom T.hom
  obtain ⟨x, hx⟩ := (g.val.app (op T.left) z).2
  set n := (extendRangeι σ).val.app (op T.left) (g.val.app (op T.left) z)
  have hn : n = overApp σ hT (A.val.map (homOfLE (le_inf le_rfl hT)).op x) := by
    rw [← overApp_map σ inf_le_right hT (le_inf le_rfl hT) x, hx]
    simp [n, ← PresheafOfModules.map_comp_apply, ← op_comp]
    rfl
  have hx0 : A.val.map (homOfLE (le_inf le_rfl hT)).op x = 0 :=
    (hσ.app_overApp hT _).symm.trans ((congrArg _ hn.symm).trans congr(($hg).val.app (op T.left) z))
  change q.val.app (op T.left) n = 0
  rw [hn.trans ((congrArg _ hx0).trans (overApp_zero σ hT))]
  exact map_zero _

end SatakePackage.SheafOfModules

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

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
  have hσ : SheafOfModules.IsSectionOver σ (biprod.fst : A ⊞ B ⟶ A).hom := ⟨hfst⟩
  have hq : SheafOfModules.IsLiftOver σ (biprod.snd : A ⊞ B ⟶ B).hom e.hom := ⟨hsnd⟩
  have ht0 : ι ≫ biprod.fst ≠ 0 := fun h =>
    SheafOfModules.extendRangeι_comp_ne_zero hσ hA congr(($h).hom)
  have hu0 : ι ≫ biprod.snd ≠ 0 := fun h =>
    SheafOfModules.extendRangeι_comp_ne_zero_of_mono hq hA congr(($h).hom)
  have : Mono (ι ≫ biprod.fst) := by
    refine Preadditive.mono_of_cancel_zero _ fun {P} g hg => ?_
    have h : (g ≫ ι ≫ biprod.snd).hom = 0 :=
      SheafOfModules.comp_extendRangeι_comp_eq_zero (g := g.hom) hσ
        (injective_res_of_isSimple hW (fun h => hA (h.of_iso e))) congr(($hg).hom)
    have hι : Mono ι :=
      (ObjectProperty.ι _).mono_of_mono_map (inferInstanceAs (Mono (SheafOfModules.extendRangeι σ)))
    rw [← cancel_mono ι, zero_comp]
    exact biprod.hom_ext _ _ (by simpa using hg)
        (by simpa using ObjectProperty.hom_ext _ (g := 0) h)
  have : IsIso (ι ≫ biprod.fst) := isIso_of_mono_of_nonzero ht0
  have : Simple N := Simple.of_iso (asIso (ι ≫ (biprod.fst : A ⊞ B ⟶ A)))
  have : IsIso (ι ≫ biprod.snd) := isIso_of_hom_simple hu0
  exact ⟨(asIso (ι ≫ biprod.fst)).symm ≪≫ asIso (ι ≫ biprod.snd)⟩

end SatakePackage.ClassicalLanglands
