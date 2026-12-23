import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.InducedExists
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.ChartFrames

/-!
# Equivariant maps of torsors glued from an open and a disc

Let a torsor have sections on an open and on a disc that cover the base.  A map to a torsor of
another group that is equivariant along a homomorphism is given by sections of the latter that
differ by the image of the transition.

## Main results

* `SatakeTheory.CoarseFunctor.DiscCover.hom_eq_of_section`: such maps agree if they do on a section.
* `SatakeTheory.CoarseFunctor.DiscCover.exists_hom_of_sections`: they exist.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

/-- Equivariant maps commute with translations. -/
theorem AlgebraicGeometry.SchemeTorsor.act_lift_comp {B : Scheme.{u}} {G G' Y Y' : Over B}
    [GrpObj G] [GrpObj G'] {φ : G ⟶ G'} {F : SchemeTorsor G Y} {E : SchemeTorsor G' Y'}
    {m : F.tot ⟶ E.tot} (hm : F.act ≫ m = lift (fst _ _ ≫ m) (snd _ _ ≫ φ) ≫ E.act) {T : Over B}
    (p : T ⟶ F.tot) (g : T ⟶ G) :
    (lift p g ≫ F.act) ≫ m = lift (p ≫ m) (g ≫ φ) ≫ E.act := by
  rw [Category.assoc, hm, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc]

namespace SatakeTheory.CoarseFunctor.DiscCover

variable {k : Type u} [Field k] {Y : Over (Spec (CommRingCat.of k))} (C : DiscCover Y) {H : Type u}
  [CommRing H] [HopfAlgebra k H] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {φ : G ⟶ (Spec (.of H)).asOver (Spec (.of k))} {F : SchemeTorsor G Y}
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y} {f₀ : C.off ⟶ F.tot}
  (hf₀ : f₀ ≫ F.proj = C.offι)

include hf₀

/-- Equivariant maps are determined by the image of a section on the open. -/
theorem hom_eq_of_section {m m' : F.tot ⟶ E.tot} (hm : m ≫ E.proj = F.proj)
    (ha : F.act ≫ m = lift (fst _ _ ≫ m) (snd _ _ ≫ φ) ≫ E.act) (hm' : m' ≫ E.proj = F.proj)
    (ha' : F.act ≫ m' = lift (fst _ _ ≫ m') (snd _ _ ≫ φ) ≫ E.act) (h : f₀ ≫ m = f₀ ≫ m') :
    m = m' := by
  have := F.flat
  refine C.hasGlueCharts.torsor_hom_ext E F.proj hm hm' fun s r hr => ?_
  obtain ⟨g, rfl, -⟩ := F.existsUnique_translation (r ≫ f₀) s (by rw [Category.assoc, hf₀, hr])
  rw [F.act_lift_comp ha, F.act_lift_comp ha', Category.assoc, h, Category.assoc]

/-- **Equivariant maps from sections** on the open and on the disc. -/
theorem exists_hom_of_sections [IsMonHom φ] [Algebra.FinitePresentation k H]
    {f₁ : C.disc ⟶ F.tot} (hf₁ : f₁ ≫ F.proj = C.discι) {τ : C.punctured ⟶ G}
    (hf : C.toDisc ≫ f₁ = lift (C.toOff ≫ f₀) τ ≫ F.act) {x₀ : C.off ⟶ E.tot}
    {x₁ : C.disc ⟶ E.tot} (hx₀ : x₀ ≫ E.proj = C.offι) (hx₁ : x₁ ≫ E.proj = C.discι)
    (hx : C.toDisc ≫ x₁ = lift (C.toOff ≫ x₀) (τ ≫ φ) ≫ E.act) :
    ∃ m : F.tot ⟶ E.tot, f₀ ≫ m = x₀ ∧ m ≫ E.proj = F.proj ∧
      F.act ≫ m = lift (fst _ _ ≫ m) (snd _ _ ≫ φ) ≫ E.act := by
  have := flat_hopfGroup (k := k) (H := H)
  have := locallyOfFinitePresentation_hopfGroup (k := k) (H := H)
  have : IsAffineHom ((Spec (.of H)).asOver (Spec (.of k))).hom :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  obtain ⟨I, i, hi, hi'⟩ := F.exists_induced_of_monHom φ
  obtain ⟨e, he, -⟩ := DiscCover.exists_mapOver (f := 𝟙 Y) (C := C) (C' := C) (E' := I)
    (s₀' := f₀ ≫ i) (s₁' := f₁ ≫ i) ⟨𝟙 _, 𝟙 _, 𝟙 _, by simp, by simp, by simp, by simp⟩ hx₀ hx₁ hx
    (by rw [Category.assoc, hi, hf₀]) (by rw [Category.assoc, hi, hf₁]) (by
      rw [reassoc_of% hf, ← Category.assoc, F.act_lift_comp hi', Category.assoc, Category.id_comp])
  refine ⟨i ≫ e.hom, ?_, ?_, ?_⟩
  · simpa using he
  · rw [Category.assoc, e.isPullback.w, Category.comp_id, hi]
  · rw [reassoc_of% hi', e.act_hom, comp_lift_assoc]
    simp

end SatakeTheory.CoarseFunctor.DiscCover

end
