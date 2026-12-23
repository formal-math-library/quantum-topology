/-
The generators of quantum differential operators on quivers.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Hom

/-!
# The generators of `D_q(Mat(Q, d))` are universal

* `QuantumGroup.QuantumQuiverAlgebra.existsUnique_map_gen_iff`: the families of matrices that
  satisfy the relations are the images of that of the generators under homomorphisms.
-/

namespace QuantumGroup.QuantumQuiverAlgebra

open QuiverFrobenius

variable {k : Type*} [CommRing k] {q : kˣ} {Q : SourceTargetQuiver} [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {B : Type*} [Ring B] [Algebra k B]

/-- **The generators of `D_q(Mat(Q, d))` are universal**: a family `G` of matrices over an algebra
is the image of the family of generators under exactly one homomorphism if it satisfies the
relations of `D_q(Mat(Q, d))`, and under none otherwise. -/
theorem existsUnique_map_gen_iff {G : Q.MatrixFamily d B} :
    (∃! f : QuantumQuiverAlgebra q Q d →ₐ[k] B, ∀ x, (gen q Q d x).map f = G x) ↔
      ∀ a b, QuiverRelation q G a b → a = b := by
  refine ⟨fun ⟨f, h, _⟩ => (quiverRelation_forall q G).2 (funext h ▸ isQuiverFamily_gen.map f),
    fun h => ?_⟩
  have hG := (quiverRelation_forall q G).1 h
  have hf x : (gen q Q d x).map (quiverLift G hG) = G x := Matrix.ext (quiverLift_gen G hG x)
  exact ⟨quiverLift G hG, hf, fun g hg => RingQuot.ringQuot_ext' k _ _ (FreeAlgebra.hom_ext
    (funext fun ⟨x, i, j⟩ => congrFun (congrFun ((hg x).trans (hf x).symm) i) j))⟩

end QuantumGroup.QuantumQuiverAlgebra
