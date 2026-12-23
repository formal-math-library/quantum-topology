import Canon.Lemmas.SmallIndexSubfactors.Foundations.PrincipalGraphOfTable
import Canon.Lemmas.SmallIndexSubfactors.GHJ.EvenBimodules
import Canon.Lemmas.SmallIndexSubfactors.GHJ.GraphRigid

/-!
# The graph 3311 as a principal graph

Let `N` be a subalgebra of `M` with the algebraic data of a subfactor of finite index. Six
bimodules over `N` with the multiplication table of the six even vertices of `A₁₁` in the
subfactor of index `3 + √3` make 3311 the principal graph.

## Main statements

* `SmallIndexSubfactors.GHJ.IsEvenObjects.isEvenBimodule`: the six bimodules are even.
* `SmallIndexSubfactors.GHJ.isPrincipalGraph_ghj3311`: the principal graph.
-/

open CategoryTheory MonoidalCategory Limits TensorProduct MulOpposite Module Subfactor

universe u

namespace SmallIndexSubfactors

namespace GHJ

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
  {K' : ObjectProperty (BimodCatB ℂ ↥N)}
  {T : Fin 6 → BimodCatB ℂ ↥N}

/-- The vertices of 3311 at the six bimodules. -/
def graphVertex : Fin 6 → EvenVertex :=
  ![⟨0, by decide⟩, ⟨7, by decide⟩, ⟨4, by decide⟩, ⟨2, by decide⟩, ⟨8, by decide⟩,
    ⟨6, by decide⟩]

omit [Fintype ι] in
/-- The six bimodules are even. -/
theorem IsEvenObjects.isEvenBimodule (hT : IsEvenObjects K' (inclusionBimodule N) T) (a : Fin 6) :
    IsEvenBimodule N (T a) := by
  obtain ⟨r⟩ := hT.cube a
  have hG := isEvenBimodule_inclusionBimodule N
  exact ((hG.tensor hG).tensor hG).of_retract r

include hEN hEl hEr hb hbs

/-- **The principal graph 3311 from the six even bimodules.** -/
theorem isPrincipalGraph_ghj3311
    (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
    (hNT : TensorPowerSucc.IsSchurSemisimple N N ⊤)
    (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hT : IsEvenObjects K' (inclusionBimodule N) T) :
    IsPrincipalGraph N PointedGraph.ghj3311 := by
  let v : Fin 6 ≃ EvenVertex := Equiv.ofBijective graphVertex (by decide)
  have htable : ∀ a a', evenTable a a' = ∑ x, PointedGraph.ghj3311.adj (v a).1 x *
      PointedGraph.ghj3311.adj (v a').1 x := by
    change ∀ a a', evenTable a a' = ∑ x, PointedGraph.ghj3311.adj (graphVertex a).1 x *
      PointedGraph.ghj3311.adj (graphVertex a').1 x
    decide +kernel
  refine isPrincipalGraph_of_table hEN hEl hEr b bs hb hbs hNN hNT hK'
    PointedGraph.ghj3311 (fun w => w ∈ ({0, 2, 4, 6, 7, 8} : Finset (Fin 9)))
    (by decide) v hT.isEvenBimodule hT.orth ?_ (fun a => ?_) ghj3311_bipartite
    ghj3311_rigid
  · have h0 : v.symm ⟨PointedGraph.ghj3311.base, by decide⟩ = 0 :=
      (Equiv.symm_apply_eq v).2 (Subtype.ext rfl)
    rw [h0]
    exact hT.unit
  · simp only [← htable a]
    exact hT.right a

end GHJ

end SmallIndexSubfactors
