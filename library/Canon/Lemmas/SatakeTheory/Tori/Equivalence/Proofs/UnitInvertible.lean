import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.VacuumKernel

/-!
# Morphisms from constant sheaves inverted by global sections

Let `W` be a perfect stack and let the transform of an invertible class on `W × D`, trivial at a
point of `D`, be an equivalence.  A morphism from a constant sheaf on `W` that global sections
invert is inverted by the restriction of the transform along every map into `D` for which its ends
have isomorphic values.  So it is invertible if such values detect isomorphisms.

## Main results

* `SatakeTheory.Tori.isIso_map_classTransform_of_isIso_sections`
* `SatakeTheory.Tori.isIso_of_isIso_sections`
-/

universe u

open CategoryTheory Opposite InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {W D : Prestack k} (hW : IsPerfectArtinStack W)
  (c : (SheafClasses (prod W D))ˣ) {e : point k ⟶ D}
  (he : pullbackClass (prod.map (𝟙 W) e) (c : SheafClasses (prod W D)) = 1)
  {R : qcohHo.obj (op (prod W D)) ⥤ qcohHo.obj (op D)} (A : sheafPullback (prod.snd W D) ⊣ R)
  [(classTransform (c : SheafClasses (prod W D)) R).IsEquivalence]
  {Γ : qcohHo.obj (op W) ⥤ qcohHo.obj (op (point k))} (AΓ : sheafPullback (toPoint W) ⊣ Γ)
  {K : qcohHo.obj (op (point k))} {N : qcohHo.obj (op W)}
  (f : (sheafPullback (toPoint W)).obj K ⟶ N) [IsIso (Γ.map f)]

include hW he A AΓ

/-- **A morphism from a constant sheaf that global sections invert** is inverted by the transform
along a map into `D`, if its ends have isomorphic values. -/
theorem isIso_map_classTransform_of_isIso_sections {S : Prestack k} (a : S ⟶ D)
    {R' : qcohHo.obj (op (prod W S)) ⥤ qcohHo.obj (op S)} (A' : sheafPullback (prod.snd W S) ⊣ R')
    (i : Nonempty ((classTransform (pullbackClass (prod.map (𝟙 W) a)
        (c : SheafClasses (prod W D))) R').obj N ≅
      (classTransform (pullbackClass (prod.map (𝟙 W) a) (c : SheafClasses (prod W D))) R').obj
        ((sheafPullback (toPoint W)).obj K))) :
    IsIso ((classTransform (pullbackClass (prod.map (𝟙 W) a)
      (c : SheafClasses (prod W D))) R').map f) := by
  let c' := Units.map (pullbackClass (prod.map (𝟙 W) a)) c
  let τ := tensorClass (c' : SheafClasses (prod W S))
  have : τ.IsEquivalence := isEquivalence_tensorClass c'
  obtain ⟨g⟩ := nonempty_classTransform_comp_iso hW (c : SheafClasses (prod W D)) a A A'
  obtain ⟨m⟩ := nonempty_tensorClass_transform_iso hW c he A AΓ
  obtain ⟨κ⟩ := nonempty_tensorClass_comp_sheafPullback_iso (prod.map (𝟙 W) a)
    (c : SheafClasses (prod W D))
  obtain ⟨s⟩ := nonempty_sections_comp_iso hW A' AΓ
  have : IsIso (R'.map ((sheafPullback (prod.fst W S)).map f)) := (NatIso.isIso_map_iff s f).1
    (inferInstanceAs (IsIso ((sheafPullback (toPoint S)).map (Γ.map f))))
  obtain ⟨i⟩ := i
  -- the pullback of the transform of the constant sheaf
  let v : sheafPullback a ⋙ sheafPullback (prod.snd W S) ≅
      sheafPullback (prod.snd W D) ⋙ sheafPullback (prod.map (𝟙 W) a) :=
    eqToIso (sheafPullback_square (prod.map_snd _ _).symm)
  let j := (sheafPullback (prod.snd W S)).mapIso
    (g.app ((sheafPullback (toPoint W)).obj K)).symm ≪≫ v.app _
  exact isIso_map_twist_of_isIso A' τ ((sheafPullback (prod.fst W S)).map f) i
    (τ.mapIso j ≪≫ (κ.app _).symm ≪≫
      (sheafPullback (prod.map (𝟙 W) a)).mapIso (m.app K) ≪≫ j.symm)

/-- **A morphism from a constant sheaf that global sections invert is invertible** if its ends have
isomorphic values under transforms, along maps into `D`, that detect isomorphisms. -/
theorem isIso_of_isIso_sections {ι : Type*} {S : ι → Prestack k} (a : ∀ t, S t ⟶ D)
    {G : ∀ t, qcohHo.obj (op W) ⥤ qcohHo.obj (op (S t))}
    (hG : ∀ {M N : qcohHo.obj (op W)} (f : M ⟶ N), (∀ t, IsIso ((G t).map f)) → IsIso f)
    {R' : ∀ t, qcohHo.obj (op (prod W (S t))) ⥤ qcohHo.obj (op (S t))}
    (A' : ∀ t, sheafPullback (prod.snd W (S t)) ⊣ R' t)
    (g : ∀ t, Nonempty (G t ≅
      classTransform (pullbackClass (prod.map (𝟙 W) (a t)) (c : SheafClasses (prod W D))) (R' t)))
    (i : ∀ t, Nonempty ((G t).obj N ≅ (G t).obj ((sheafPullback (toPoint W)).obj K))) :
    IsIso f := by
  refine hG f fun t => ?_
  obtain ⟨g⟩ := g t
  obtain ⟨i⟩ := i t
  exact (NatIso.isIso_map_iff g f).2 (isIso_map_classTransform_of_isIso_sections hW c he A AΓ f
    (a t) (A' t) ⟨(g.app _).symm ≪≫ i ≪≫ g.app _⟩)

end SatakeTheory.Tori
