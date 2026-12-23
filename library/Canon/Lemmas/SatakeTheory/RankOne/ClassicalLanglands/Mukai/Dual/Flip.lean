import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.Dual.Nondegenerate
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.Dual.Universal

/-!
# The Poincaré bundle as a family over the abelian variety

For a dual `(B, P)` of an abelian variety `A` in characteristic zero, `P` rigidified along the
origin of `B` is a family of line bundles on `B` parametrised by `A`. Its fibres are in `Pic⁰`,
the addition of `A` is the tensor product, and it is trivial along a morphism to `A` only if that
is constant at the origin.

## Main results

* `AlgebraicGeometry.IsDualAbelianVariety.exists_flip`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj GrpObj

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.IsDualAbelianVariety

open SatakeTheory.RankOne _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme Modules Scheme.LineClass

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A B : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [GrpObj B]
  [IsAbelianVariety B] {P : RigidifiedLineBundle η[A] B}

/-- **The flipped family.** Exchanging the factors turns the Poincaré bundle into a family over
the abelian variety with fibres in `Pic⁰`, with the tensor law, and trivial only at the origin. -/
theorem exists_flip (hP : IsDualAbelianVariety A B P) (hT : P.IsTensorLaw) :
    ∃ Q : RigidifiedLineBundle η[B] A,
      Nonempty ((Scheme.Modules.pullback (β_ A B).hom.left).obj Q.bundle.1 ≅ P.bundle.1) ∧
      HasPicZeroFibres Q.bundle.1 ∧ Q.IsTensorLaw ∧
      (∀ (T : Over (Spec (CommRingCat.of k))) (f : T ⟶ A),
        Nonempty ((Q.pullback f).bundle.1 ≅ SheafOfModules.unit (B ⊗ T).left.ringCatSheaf) →
          f = 1) ∧
      Nonempty ((Q.pullback (1 : 𝟙_ _ ⟶ A)).bundle.1 ≅
        SheafOfModules.unit (B ⊗ 𝟙_ _).left.ringCatSheaf) := by
  have : IsProper A.hom := IsAbelianVariety.toIsProper
  have : IsProper B.hom := IsAbelianVariety.toIsProper
  obtain ⟨M, hM, hMc⟩ := mk_surjective (classAt P (snd B A) (fst B A))
  obtain ⟨σ⟩ : Nonempty ((Scheme.Modules.pullback (sectionAlong η[B] A).left).obj M ≅
      SheafOfModules.unit A.left.ringCatSheaf) := by
    have h : along (sectionAlong η[B] A) (LineClass.mk M hM) = 1 := by
      rw [hMc, along_classAt, sectionAlong, lift_fst, lift_snd, ← Hom.one_def]
      exact hT.classAt_one_right _
    exact mk_eq_one_iff.1 h
  let Q : RigidifiedLineBundle η[B] A := ⟨⟨M, hM⟩, σ⟩
  have hQ : ∀ {T : Over (Spec (CommRingCat.of k))} (f : T ⟶ A),
      along (B ◁ f) Q.lineClass = classAt P (snd B T ≫ f) (fst B T) := fun f => by
    change along (B ◁ f) (LineClass.mk M hM) = _
    rw [hMc, along_classAt, whiskerLeft_fst, whiskerLeft_snd]
  have hone : along (B ◁ (1 : 𝟙_ _ ⟶ A)) Q.lineClass = 1 := by
    rw [hQ, MonObj.comp_one, classAt_one_left]
  have hfib : LineClass.mk _ (hM.pullback (B ◁ η[A]).left) = 1 := by
    have h := hone
    rw [show (1 : 𝟙_ _ ⟶ A) = η[A] by rw [Hom.one_def, toUnit_unit, Category.id_comp]] at h
    exact h
  have hpic : HasPicZeroFibres M :=
    ClassicalLanglands.hasPicZeroFibres_of_trivial_fibre
      (IsAbelianVariety.bijective_appTop A) hM η[A] (mk_eq_one_iff.1 hfib)
  have hTQ : Q.IsTensorLaw := fun T f g => by
    refine mk_eq_mk_iff.1 (?_ : LineClass.mk _ (Q.pullback (f * g)).bundle.2 =
      LineClass.mk _ (Q.pullback f).bundle.2 * LineClass.mk _ (Q.pullback g).bundle.2)
    change along (B ◁ (f * g)) Q.lineClass =
      along (B ◁ f) Q.lineClass * along (B ◁ g) Q.lineClass
    rw [hQ, hQ, hQ, comp_mul, hP.classAt_mul_left hT]
  have hzero : ∀ y : 𝟙_ _ ⟶ A, along (B ◁ y) Q.lineClass = 1 → y = 1 := fun y hy => by
    refine hP.eq_one_of_classAt_eq_one hT ?_
    have h := congrArg (along (ρ_ B).inv) hy
    rwa [hQ, along_classAt, along_one, rightUnitor_inv_fst, rightUnitor_inv_snd_assoc] at h
  refine ⟨Q, ?_, hpic, hTQ, fun T f hf => ?_, mk_eq_one_iff.1 hone⟩
  · refine mk_eq_mk_iff.1 (?_ : along (β_ A B).hom Q.lineClass =
      LineClass.mk P.bundle.1 P.bundle.2)
    change along (β_ A B).hom (LineClass.mk M hM) = _
    rw [hMc, along_classAt, braiding_hom_snd, braiding_hom_fst, classAt, lift_fst_snd]
    exact LineClass.pullback_id _
  · exact hTQ.eq_one_of_along_eq_one hzero f
      (mk_eq_one_iff.2 hf)

end SatakeTheory.RankOne.AlgebraicGeometry.IsDualAbelianVariety
