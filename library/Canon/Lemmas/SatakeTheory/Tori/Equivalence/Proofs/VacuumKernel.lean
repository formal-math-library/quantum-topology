import Canon.Lemmas.DerivedGeometry.BaseChange.Proofs.LocallyProduct
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductBaseChange
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.ClassTensor
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.TwistedAdjoint

/-!
# The vacuum does not see the kernel

Let `W` be a perfect stack and let `c` be the class of an invertible sheaf on `W × D`.  Pullback
from `W`, tensor product with `c` and pushforward to `D` give the transform of `c`.  If it is an
equivalence and `c` is trivial at a point of `D`, global sections on `W` are the values at that
point of the transforms.  So the transform of the structure sheaf represents the value at the
point, and tensoring its pullback to `W × D` with `c` does not change it.

## Main definitions and results

* `SatakeTheory.Tori.classTransform`: the transform on homotopy categories.
* `SatakeTheory.Tori.nonempty_classTransform_comp_iso`: its restriction along a map.
* `SatakeTheory.Tori.nonempty_tensorClass_transform_iso`: transforms of constant sheaves do not see
  the kernel.
-/

universe u

open CategoryTheory Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {W D S : Prestack k}

/-- The transform of a class of sheaves on `W × D`, with `R` in the role of pushforward to `D`. -/
abbrev classTransform (c : SheafClasses (prod W D))
    (R : qcohHo.obj (op (prod W D)) ⥤ qcohHo.obj (op D)) :
    qcohHo.obj (op W) ⥤ qcohHo.obj (op D) :=
  sheafPullback (prod.fst W D) ⋙ tensorClass c ⋙ R

/-- **Base change of pushforward** along the projection from a product with a perfect stack, on
homotopy categories. -/
theorem nonempty_pushforward_comp_iso (hW : IsPerfectArtinStack W) (a : S ⟶ D)
    {R : qcohHo.obj (op (prod W D)) ⥤ qcohHo.obj (op D)} (A : sheafPullback (prod.snd W D) ⊣ R)
    {R' : qcohHo.obj (op (prod W S)) ⥤ qcohHo.obj (op S)}
    (A' : sheafPullback (prod.snd W S) ⊣ R') :
    Nonempty (R ⋙ sheafPullback a ≅ sheafPullback (prod.map (𝟙 W) a) ⋙ R') := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := fun V : Prestack k => (isStableCategory_qcoh V).quasicategory
  obtain ⟨G, adj, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW D
  obtain ⟨G', adj', -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW S
  obtain ⟨i⟩ := (areNaturallyEquivalent_pullback_prodSnd hq hW a adj adj').nonempty_iso_hoFunctor
  let b : sheafPullback (prod.snd W D) ⊣ (hoFunctor.map G.hom).toFunctor :=
    adj.homotopyCategoryAdjunction
  let b' : sheafPullback (prod.snd W S) ⊣ (hoFunctor.map G'.hom).toFunctor :=
    adj'.homotopyCategoryAdjunction
  exact ⟨Functor.isoWhiskerRight (A.rightAdjointUniq b) _ ≪≫
    eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp G.hom (underlyingPullback a))).symm ≪≫
    i ≪≫ eqToIso (congrArg Cat.Hom.toFunctor
      (hoFunctor.map_comp (underlyingPullback (prod.map (𝟙 W) a)) G'.hom)) ≪≫
    Functor.isoWhiskerLeft _ (b'.rightAdjointUniq A')⟩

/-- Pullback along the first projection factors through any map into the second factor. -/
theorem sheafPullback_prodFst_eq (a : S ⟶ D) : sheafPullback (prod.fst W S) =
    sheafPullback (prod.fst W D) ⋙ sheafPullback (prod.map (𝟙 W) a) := by
  rw [← sheafPullback_comp, prod.map_fst, Category.comp_id]

/-- Sheaves on a product with a perfect stack, pulled back from the stack, have constant
pushforward. -/
theorem nonempty_sections_comp_iso (hW : IsPerfectArtinStack W)
    {R' : qcohHo.obj (op (prod W S)) ⥤ qcohHo.obj (op S)}
    (A' : sheafPullback (prod.snd W S) ⊣ R') {Γ : qcohHo.obj (op W) ⥤ qcohHo.obj (op (point k))}
    (AΓ : sheafPullback (toPoint W) ⊣ Γ) :
    Nonempty (Γ ⋙ sheafPullback (toPoint S) ≅ sheafPullback (prod.fst W S) ⋙ R') := by
  let φ := prod.fst W (point k)
  have : IsIso φ := ⟨prod.lift (𝟙 W) (toPoint W),
    prod.hom_ext (by rw [Category.assoc, prod.lift_fst, Category.comp_id, Category.id_comp])
      (toPoint_ext _ _), prod.lift_fst _ _⟩
  have : (sheafPullback φ).IsEquivalence :=
    (Cat.equivOfIso (asIso (qcohHo.map φ.op))).isEquivalence_functor
  let A : sheafPullback (prod.snd W (point k)) ⊣ (sheafPullback φ).inv ⋙ Γ :=
    (AΓ.comp (sheafPullback φ).asEquivalence.toAdjunction).ofNatIsoLeft
      (eqToIso ((sheafPullback_comp _ _).symm.trans (congrArg sheafPullback (toPoint_ext _ _))))
  obtain ⟨i⟩ := nonempty_pushforward_comp_iso hW (toPoint S) A A'
  exact ⟨Functor.isoWhiskerRight ((Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight (sheafPullback φ).asEquivalence.unitIso Γ ≪≫
        Functor.associator _ _ _) _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (sheafPullback φ) i ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (eqToIso (sheafPullback_prodFst_eq _).symm) R'⟩

/-- **Restriction of a transform** along a map is the transform of the class pulled back. -/
theorem nonempty_classTransform_comp_iso (hW : IsPerfectArtinStack W)
    (c : SheafClasses (prod W D)) (a : S ⟶ D)
    {R : qcohHo.obj (op (prod W D)) ⥤ qcohHo.obj (op D)} (A : sheafPullback (prod.snd W D) ⊣ R)
    {R' : qcohHo.obj (op (prod W S)) ⥤ qcohHo.obj (op S)}
    (A' : sheafPullback (prod.snd W S) ⊣ R') :
    Nonempty (classTransform c R ⋙ sheafPullback a ≅
      classTransform (pullbackClass (prod.map (𝟙 W) a) c) R') := by
  obtain ⟨b⟩ := nonempty_pushforward_comp_iso hW a A A'
  obtain ⟨κ⟩ := nonempty_tensorClass_comp_sheafPullback_iso (prod.map (𝟙 W) a) c
  exact ⟨Functor.isoWhiskerLeft (sheafPullback (prod.fst W D)) (Functor.isoWhiskerLeft _ b ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight κ R' ≪≫
        Functor.associator _ _ _) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (eqToIso (sheafPullback_prodFst_eq a).symm) _⟩

/-- **The vacuum does not see the kernel.** Let a class `c` on `W × D` be trivial at a point of `D`
and let its transform be an equivalence.  Then tensoring with `c` fixes the pullbacks to `W × D` of
the transforms of constant sheaves. -/
theorem nonempty_tensorClass_transform_iso (hW : IsPerfectArtinStack W)
    (c : (SheafClasses (prod W D))ˣ) {e : point k ⟶ D}
    (he : pullbackClass (prod.map (𝟙 W) e) (c : SheafClasses (prod W D)) = 1)
    {R : qcohHo.obj (op (prod W D)) ⥤ qcohHo.obj (op D)} (A : sheafPullback (prod.snd W D) ⊣ R)
    [(classTransform (c : SheafClasses (prod W D)) R).IsEquivalence]
    {Γ : qcohHo.obj (op W) ⥤ qcohHo.obj (op (point k))} (AΓ : sheafPullback (toPoint W) ⊣ Γ) :
    Nonempty (((sheafPullback (toPoint W) ⋙ classTransform (c : SheafClasses (prod W D)) R) ⋙
        sheafPullback (prod.snd W D)) ⋙ tensorClass (c : SheafClasses (prod W D)) ≅
      (sheafPullback (toPoint W) ⋙ classTransform (c : SheafClasses (prod W D)) R) ⋙
        sheafPullback (prod.snd W D)) := by
  have := quasicategory_dgAlgebra k
  let τ := tensorClass (c : SheafClasses (prod W D))
  let d := classTransform (c : SheafClasses (prod W D)) R
  have : d.IsEquivalence := ‹_›
  obtain ⟨G, adj, -⟩ := exists_cocontinuous_pushforward_prodSnd
    (isCoCartesianFamily_moduleFamilyProj k) hW (point k)
  let A₁ : sheafPullback (prod.snd W (point k)) ⊣ (hoFunctor.map G.hom).toFunctor :=
    adj.homotopyCategoryAdjunction
  obtain ⟨b⟩ := nonempty_pushforward_comp_iso hW e A A₁
  obtain ⟨κ⟩ := nonempty_tensorClass_comp_sheafPullback_iso (prod.map (𝟙 W) e)
    (c : SheafClasses (prod W D))
  obtain ⟨o⟩ := nonempty_tensorClass_one_iso (Y := prod W (point k))
  rw [he] at κ
  -- the value at the point does not see the kernel
  let i : τ ⋙ R ⋙ sheafPullback e ≅ R ⋙ sheafPullback e :=
    Functor.isoWhiskerLeft τ b ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (κ ≪≫ Functor.isoWhiskerLeft _ o ≪≫ Functor.rightUnitor _) _ ≪≫
        b.symm
  -- so it is given by global sections
  obtain ⟨g⟩ := nonempty_sections_comp_iso hW A₁ AΓ
  let m : Γ ≅ d ⋙ sheafPullback e := (Functor.rightUnitor Γ).symm ≪≫
    Functor.isoWhiskerLeft Γ (eqToIso ((congrArg sheafPullback
      (toPoint_ext (toPoint (point k)) (𝟙 _))).trans (sheafPullback_id _))).symm ≪≫
    g ≪≫ Functor.isoWhiskerRight (eqToIso (sheafPullback_prodFst_eq e)) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (sheafPullback (prod.fst W D)) (b.symm ≪≫ i.symm)
  exact nonempty_comp_iso_of_rightAdjoint ((AΓ.comp d.asEquivalence.toAdjunction).ofNatIsoRight
    (Functor.isoWhiskerLeft d.inv m ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight d.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _)) A τ i

end SatakeTheory.Tori
