/-
The homology isomorphism opposite to an isomorphism in an excisive square.
-/
import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.Lemmas.SingularHomology.MayerVietoris
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Excisive squares

Let the interiors of two subspaces `A`, `B` cover a space `Y`.  If the inclusion of `A ∩ B` in
`B` induces isomorphisms in homology then so does the inclusion of `A` in `Y`.

## Main results

* `SingularHomology.isIso_homologyMap_of_excisive_square`.
-/

open CategoryTheory Limits AlgebraicTopology

universe w v u

namespace SingularHomology

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
variable {P A B Y : TopCat.{w}} (a : P ⟶ A) (b : P ⟶ B) (ja : A ⟶ Y) (jb : B ⟶ Y)

/-- In an excisive square, if the map of the intersection to one piece induces isomorphisms in
homology then so does the inclusion of the other piece. -/
theorem isIso_homologyMap_of_excisive_square (w : a ≫ ja = b ≫ jb)
    (hb : Topology.IsEmbedding b.hom) (hja : Topology.IsEmbedding ja.hom)
    (hjb : Topology.IsEmbedding jb.hom)
    (hP : ∀ x y, ja.hom x = jb.hom y → ∃ p, a.hom p = x ∧ b.hom p = y)
    (hcov : interior (Set.range ja.hom) ∪ interior (Set.range jb.hom) = Set.univ)
    (hiso : ∀ n, IsIso (((singularHomologyFunctor C n).obj R).map b)) (n : ℕ) :
    IsIso (((singularHomologyFunctor C n).obj R).map ja) := by
  let F := (singularChainComplexFunctor C).obj R
  have hmb : Mono (F.map b) :=
    mono_chainComplexMap R _ fun m => injective_toSSet_map_app b hb.injective _
  have hma : Mono (F.map ja) :=
    mono_chainComplexMap R _ fun m => injective_toSSet_map_app ja hja.injective _
  let S₁ : ShortComplex (ChainComplex C ℕ) :=
    ShortComplex.mk (F.map b) (cokernel.π (F.map b)) (cokernel.condition _)
  let S₂ : ShortComplex (ChainComplex C ℕ) :=
    ShortComplex.mk (F.map ja) (cokernel.π (F.map ja)) (cokernel.condition _)
  have hS₁ : S₁.ShortExact := ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel _)
  have hS₂ : S₂.ShortExact := ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel _)
  have hq : QuasiIso (F.map b) := by
    rw [quasiIso_iff]
    intro m
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact hiso m
  have hexc := quasiIso_cokernel_map_singularChainComplexFunctor R b a jb ja w.symm hb hjb hja
    (fun x y h => (hP y x h.symm).imp fun p hp => ⟨hp.2, hp.1⟩) (by rw [Set.union_comm, hcov])
  have hac : ∀ m, IsZero (S₂.X₃.homology m) := fun m =>
    have := hexc.quasiIsoAt m
    ((hS₁.acyclic_X₃ hq m).isZero_homology).of_iso
      (isoOfQuasiIsoAt (cokernel.map (F.map b) (F.map ja) (F.map a) (F.map jb)
        _) m).symm
  have hepi : Epi (HomologicalComplex.homologyMap (F.map ja) n) :=
    (hS₂.homology_exact₂ n).epi_f ((hac n).eq_of_tgt _ _)
  have hmono : Mono (HomologicalComplex.homologyMap (F.map ja) n) :=
    (hS₂.homology_exact₁ (n + 1) n rfl).mono_g ((hac (n + 1)).eq_of_src _ _)
  exact isIso_of_mono_of_epi (HomologicalComplex.homologyMap (F.map ja) n)

end SingularHomology
