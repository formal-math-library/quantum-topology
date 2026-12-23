import Canon.Lemmas.MainEquivalence.Uniformisation.Glueing
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.HeckeProduct

/-!
# Glued bundles along a homomorphism

Bundles on a curve are glued from a torsor off a disc and a section on the disc.  A map of such data
along a homomorphism of groups extends to the glued bundles.

## Main result

* `SatakeTheory.MainEquivalence.exists_glueing_along`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands LanglandsStatement LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor

namespace SatakeTheory.MainEquivalence

/-- **A map along a homomorphism off the disc** that respects the points near the disc extends to
the glued bundles. -/
theorem exists_glueing_along {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {H H' : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [CommRing H'] [HopfAlgebra k H'] {γ : hopfGroup k H' ⟶ hopfGroup k H} [IsMonHom γ]
    {C : DiscCover X} {Q : OffPoint (hopfGroup k H') C} (Y : Glueing Q)
    {T : SchemeTorsor (hopfGroup k H) (C.off.obj (op Q.algebra))}
    {u : Q.torsor.tot ⟶ T.tot} (hu : u ≫ T.proj = Q.torsor.proj)
    (hu' : Q.torsor.act ≫ u = lift (fst _ _ ≫ u) (snd _ _ ≫ γ) ≫ T.act)
    {p : C.meet.obj (op Q.algebra) ⟶ T.tot} (hp : p ≫ T.proj = C.toOff.app (op Q.algebra))
    (h : Q.point ≫ u = p) (Y' : Glueing (C := C) ⟨Q.algebra, T, p, hp⟩) :
    ∃ v : Y.torsor.tot ⟶ Y'.torsor.tot, v ≫ Y'.torsor.proj = Y.torsor.proj ∧
      Y.torsor.act ≫ v = lift (fst _ _ ≫ v) (snd _ _ ≫ γ) ≫ Y'.torsor.act := by
  let j := toInducedAlong γ Y.torsor
  obtain ⟨θ, ⟨h₁, h₂, h₃⟩, -⟩ := existsUnique_induced_desc γ u hu hu'
    (q := C.offMap.app (op Q.algebra)) (F := inducedAlong γ Y.torsor) (Y.off.hom ≫ j)
    (by rw [Category.assoc, toInducedAlong_proj, Y.off.isPullback.w])
    (by
      rw [reassoc_of% Y.off.act_hom, act_toInducedAlong, comp_lift_assoc]
      simp [j])
  let Z : Glueing (C := C) ⟨Q.algebra, T, p, hp⟩ :=
    { torsor := inducedAlong γ Y.torsor
      off := ⟨θ, isPullback_of_equivariant θ h₂ h₃, h₃⟩
      frame := Y.frame ≫ j
      frame_proj := by rw [Category.assoc, toInducedAlong_proj, Y.frame_proj]
      comm := by
        subst h
        rw [Category.assoc, h₁, reassoc_of% Y.comm] }
  let m := (Y'.hom Z (𝟙 _)).torsor
  have hm : m.hom ≫ Y'.torsor.proj = Z.torsor.proj := m.isPullback.w.trans (by
    simp [Glueing.hom])
  refine ⟨j ≫ m.hom, ?_, ?_⟩
  · rw [Category.assoc, hm, toInducedAlong_proj]
  · rw [reassoc_of% act_toInducedAlong, m.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd,
      Category.assoc]

end SatakeTheory.MainEquivalence

end
