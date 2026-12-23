import Canon.Lemmas.SmallIndexSubfactors.Foundations.PrincipalGraphOfTable
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.Bimodules
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.GraphRigid

/-!
# The graph 2221 as a principal graph

Let `N` be a subalgebra of `M` with the algebraic data of a subfactor of finite index. Four
bimodules over `N` with the multiplication table of the even vertices of 2221 are even and make
this graph the principal graph.

## Main statements

* `SmallIndexSubfactors.Izumi2221.IsEvenObjects.isEvenBimodule`
* `SmallIndexSubfactors.Izumi2221.isPrincipalGraph_izumi2221`
-/

open CategoryTheory MonoidalCategory Limits TensorProduct MulOpposite Module Subfactor

universe u

namespace SmallIndexSubfactors

namespace Izumi2221

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
  {K' : ObjectProperty (BimodCatB ℂ ↥N)} {T : Fin 4 → BimodCatB ℂ ↥N}

/-- The vertices of 2221 at the four bimodules. -/
def graphVertex : Fin 4 → EvenVertex :=
  ![⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩]

omit [Fintype ι] in
/-- The four bimodules are even. -/
theorem IsEvenObjects.isEvenBimodule (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hT : IsEvenObjects K' (inclusionBimodule N) T) (a : Fin 4) : IsEvenBimodule N (T a) := by
  have step : ∀ a b, evenPathTable a b ≠ 0 → IsEvenBimodule N (T a) → IsEvenBimodule N (T b) := by
    intro a b hab ha
    obtain ⟨Z, -, ⟨e⟩⟩ := hK'.exists_iso_biprod (hT.prop b) (hT.right a).1
      (by rw [hT.orth, if_pos rfl])
      (by rw [(hT.right a).finrank_hom_left hK'.toIsSchurClass hT.prop hT.orth b]; exact hab)
    exact (ha.tensor (isEvenBimodule_inclusionBimodule N)).of_retract
      ⟨biprod.inl ≫ e.inv, e.hom ≫ biprod.fst, by simp⟩
  have h0 : IsEvenBimodule N (T 0) := by
    obtain ⟨i⟩ := hT.unit
    exact (isEvenBimodule_unit N).of_retract (Retract.ofIso i)
  have h1 := step 0 1 (by decide +kernel) h0
  exact match a with
    | 0 => h0
    | 1 => h1
    | 2 => step 1 2 (by decide +kernel) h1
    | 3 => step 1 3 (by decide +kernel) h1

include hEN hEl hEr hb hbs

/-- **2221 as the principal graph of four even bimodules.** -/
theorem isPrincipalGraph_izumi2221
    (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
    (hNT : TensorPowerSucc.IsSchurSemisimple N N ⊤)
    (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hT : IsEvenObjects K' (inclusionBimodule N) T) :
    IsPrincipalGraph N PointedGraph.izumi2221 := by
  let v : Fin 4 ≃ EvenVertex := Equiv.ofBijective graphVertex (by decide)
  have hv : ∀ a, (v a).1 = evenVertex a := by
    intro a
    fin_cases a <;> rfl
  refine isPrincipalGraph_of_table hEN hEl hEr b bs hb hbs hNN hNT hK' PointedGraph.izumi2221
    (fun w => w ∈ ({0, 2, 4, 6} : Finset (Fin 8))) (by decide) v (hT.isEvenBimodule hK') hT.orth
    ?_ (fun a => ?_) izumi2221_bipartite izumi2221_rigid
  · have h0 : v.symm ⟨PointedGraph.izumi2221.base, by decide⟩ = 0 :=
      (Equiv.symm_apply_eq v).2 (Subtype.ext rfl)
    rw [h0]
    exact hT.unit
  · simp only [hv]
    exact hT.right a

end Izumi2221

end SmallIndexSubfactors
