import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.TorsorAssociative
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.Biextension
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Rigidified.TorsorOfLine

/-!
# The torsor of the Poincaré bundle over a base of the dual

Let `(B, Q)` be the dual of an abelian variety `A` and `π : V ⟶ B`. The torsor of the multiplicative
group on `A × V` whose line is the inverse image of `Q` has a section over `0 × V` and an addition
with this zero section.

## Main results

* `AlgebraicGeometry.IsDualAbelianVariety.exists_torsor_addition`: the torsor, its zero, its
  addition.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace SatakeTheory.RankOne.AlgebraicGeometry

open SatakeTheory.RankOne _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme Scheme.LineClass

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SchemeTorsor

open _root_.AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {Y T : Over (Spec (CommRingCat.of k))}

/-- A torsor has a point over a point of the base along which the class of its line is trivial. -/
theorem exists_point_of_pullback_eq_one (E : SchemeTorsor (multiplicativeGroup k) Y) (b : T ⟶ Y)
    (h : LineClass.pullback b.left (LineClass.mk _ E.isInvertible_characterLine) = 1) :
    ∃ p : T ⟶ E.tot, p ≫ E.proj = b := by
  rw [← E.mk_characterLine_pullback] at h
  obtain ⟨e⟩ := LineClass.mk_eq_one_iff.1 h
  obtain ⟨σ, hσ, -⟩ := existsUnique_point_top (P := E.pullback b)
    ((E.pullback b).isUnit_lineFun (Scheme.Modules.isGenerator_of_iso_unit e)) (𝟙 T) 1
  exact ⟨σ ≫ E.pullbackFst b, by
    rw [Category.assoc, (E.isPullback_pullbackFst b).w, reassoc_of% hσ.1]⟩

end SchemeTorsor

namespace IsDualAbelianVariety

variable {k : Type u} [Field k] {A B : Over (Spec (CommRingCat.of k))} [GrpObj A]
  [IsAbelianVariety A] [GrpObj B] [IsAbelianVariety B] {Q : RigidifiedLineBundle η[A] B}

/-- **The torsor of the Poincaré bundle over a base of the dual has an addition.** -/
theorem exists_torsor_addition (hQ : IsDualAbelianVariety A B Q) (hT : Q.IsTensorLaw)
    {V : Over (Spec (CommRingCat.of k))} (π : V ⟶ B) :
    ∃ (E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)) (e₀ : V ⟶ E.tot),
      Nonempty (E.characterLine ≅ (Q.pullback π).bundle.1) ∧ e₀ ≫ E.proj = lift 1 (𝟙 V) ∧
        Nonempty (E.Addition e₀) := by
  obtain ⟨E, ⟨φ⟩⟩ := SchemeTorsor.exists_characterLine_iso (Q.pullback π).bundle.2
  have hclass : ∀ (S : Over (Spec (CommRingCat.of k))) (a : S ⟶ A) (v : S ⟶ V),
      LineClass.pullback (lift a v).left (LineClass.mk _ E.isInvertible_characterLine) =
        classAt Q a (v ≫ π) := fun S a v => by
    rw [show LineClass.mk _ E.isInvertible_characterLine =
        LineClass.mk _ (Q.pullback π).bundle.2 from mk_eq_mk_iff.2 ⟨φ⟩, mk_pullback_bundle]
    change along (lift a v) (classAt Q (fst A V) (snd A V ≫ π)) = _
    rw [along_classAt, lift_fst, lift_snd_assoc]
  obtain ⟨e₀, he₀⟩ := E.exists_point_of_pullback_eq_one (lift 1 (𝟙 V)) (by
    rw [hclass, classAt_one_left])
  exact ⟨E, e₀, ⟨φ⟩, he₀, SchemeTorsor.exists_addition (fun S a b v => by
    rw [hclass, hclass, hclass, hQ.classAt_mul_left hT]) he₀⟩

end IsDualAbelianVariety

end SatakeTheory.RankOne.AlgebraicGeometry

end
