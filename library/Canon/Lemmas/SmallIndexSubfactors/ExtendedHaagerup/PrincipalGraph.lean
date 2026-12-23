import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Bimodules
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.GraphRigid
import Canon.Lemmas.SmallIndexSubfactors.Foundations.PrincipalGraphOfTable

/-!
# The first extended Haagerup graph as a principal graph

Let `N` be a subalgebra of `M` with the algebraic data of a subfactor of finite index. Eight
bimodules over `N` with the multiplication table of the even vertices of the first extended
Haagerup graph are even and make this graph the principal graph.

## Main statements

* `SmallIndexSubfactors.ExtendedHaagerup.IsEvenObjects.isEvenBimodule`
* `SmallIndexSubfactors.ExtendedHaagerup.isPrincipalGraph_extendedHaagerup`
-/

open CategoryTheory MonoidalCategory Limits TensorProduct MulOpposite Module Subfactor

universe u

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
  {K' : ObjectProperty (BimodCatB ℂ ↥N)} {T : Fin 8 → BimodCatB ℂ ↥N}

/-- The vertices of the first graph at the eight bimodules. -/
def graphVertex : Fin 8 → EvenVertex :=
  ![⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩,
    ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩]

/-- Each object after the first is joined to an earlier one. -/
def predecessor : Fin 8 → Fin 8 :=
  ![0, 0, 1, 2, 3, 4, 3, 6]

omit [Fintype ι] in
/-- The eight bimodules are even. -/
theorem IsEvenObjects.isEvenBimodule (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hT : IsEvenObjects K' (inclusionBimodule N) T) (a : Fin 8) : IsEvenBimodule N (T a) := by
  have step : ∀ a b, evenTable a b ≠ 0 → IsEvenBimodule N (T a) → IsEvenBimodule N (T b) := by
    intro a b hab ha
    obtain ⟨Z, -, ⟨e⟩⟩ := hK'.exists_iso_biprod (hT.prop b) (hT.right a).1
      (by rw [hT.orth, if_pos rfl])
      (by rw [(hT.right a).finrank_hom_left hK'.toIsSchurClass hT.prop hT.orth b]; exact hab)
    exact (ha.tensor (isEvenBimodule_inclusionBimodule N)).of_retract
      ⟨biprod.inl ≫ e.inv, e.hom ≫ biprod.fst, by simp⟩
  have hpre : ∀ a, evenTable (predecessor a) a ≠ 0 := by decide +kernel
  have h0 : IsEvenBimodule N (T 0) := by
    obtain ⟨i⟩ := hT.unit
    exact (isEvenBimodule_unit N).of_retract (Retract.ofIso i)
  have h1 := step _ 1 (hpre 1) h0
  have h2 := step _ 2 (hpre 2) h1
  have h3 := step _ 3 (hpre 3) h2
  have h4 := step _ 4 (hpre 4) h3
  have h6 := step _ 6 (hpre 6) h3
  exact match a with
    | 0 => h0
    | 1 => h1
    | 2 => h2
    | 3 => h3
    | 4 => h4
    | 5 => step _ 5 (hpre 5) h4
    | 6 => h6
    | 7 => step _ 7 (hpre 7) h6

include hEN hEl hEr hb hbs

/-- **The first extended Haagerup graph as the principal graph of eight even bimodules.** -/
theorem isPrincipalGraph_extendedHaagerup
    (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
    (hNT : TensorPowerSucc.IsSchurSemisimple N N ⊤)
    (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hT : IsEvenObjects K' (inclusionBimodule N) T) :
    IsPrincipalGraph N PointedGraph.extendedHaagerup := by
  let v : Fin 8 ≃ EvenVertex := Equiv.ofBijective graphVertex (by decide)
  have htable : ∀ a a', evenTable a a' = ∑ x, PointedGraph.extendedHaagerup.adj (v a).1 x *
      PointedGraph.extendedHaagerup.adj (v a').1 x := by
    change ∀ a a', evenTable a a' = ∑ x, PointedGraph.extendedHaagerup.adj (graphVertex a).1 x *
      PointedGraph.extendedHaagerup.adj (graphVertex a').1 x
    decide +kernel
  refine isPrincipalGraph_of_table hEN hEl hEr b bs hb hbs hNN hNT hK'
    PointedGraph.extendedHaagerup (fun w => w ∈ ({0, 2, 4, 6, 8, 10, 11, 13} : Finset (Fin 14)))
    (by decide) v (hT.isEvenBimodule hK') hT.orth ?_ (fun a => ?_) extendedHaagerup_bipartite
    extendedHaagerup_rigid
  · have h0 : v.symm ⟨PointedGraph.extendedHaagerup.base, by decide⟩ = 0 :=
      (Equiv.symm_apply_eq v).2 (Subtype.ext rfl)
    rw [h0]
    exact hT.unit
  · simp only [← htable a]
    exact hT.right a

end ExtendedHaagerup

end SmallIndexSubfactors
