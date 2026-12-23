import Canon.Lemmas.Semisimple.AsaedaHaagerupCount
import Canon.Lemmas.Subfactor.AsaedaHaagerupGramRigid
import Canon.Lemmas.Subfactor.HaagerupPrincipal
import Canon.Lemmas.Subfactor.FiniteIndexModule

/-!
# The principal graph from the nine bimodules of the Asaeda–Haagerup subfactor

Let `N` be a subalgebra of a complex algebra `M` with a map `E : M → N` of bimodules over `N`
and a finite dual basis of `M` over `N`, with semisimple tensor powers. This file specialises
the recognition of a graph of bimodules (`Subfactor.exists_isLabelling_of_even`) to the first
graph of the Asaeda–Haagerup pair, which is determined by its numbers of paths of length two
(`Subfactor.AsaedaHaagerupGram.asaedaHaagerup_rigid`).

## Main statements

* `Subfactor.isPrincipalGraph_asaedaHaagerup_of_even`: nine simple bimodules over `N` and `N`,
  indexed by the vertices `0, 2, 4, 6, 8, 10, 11, 13, 14` of the first graph, the one at `0`
  being `N`, closed under tensoring with `M` and with the right dimensions of the spaces
  `Hom (A v ⊗_N M, A v')`, make the first graph the principal graph.
* `Subfactor.isPrincipalGraph_asaedaHaagerup_of_table`: the same statement with the bimodules
  indexed by `Fin 9` and the dimensions given by the matrix
  `Subfactor.AsaedaHaagerupGram.rightTable`.
* `Subfactor.isPrincipalGraph_asaedaHaagerup_of_nine`: nine even bimodules
  `𝟙, Y, Z, S Z, S Y, S, R, S Y S, Y S` with one-dimensional endomorphisms, no non-zero maps
  between two of them, and products with `M` that are direct sums of them with the
  multiplicities `rightTable`, make the first graph the principal graph.
-/

open CategoryTheory MonoidalCategory Limits TensorProduct MulOpposite Module ModuleCat.Algebra

universe u

namespace Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

open TensorPowerSucc CategoryTheory.AsaedaHaagerupCount
open Subfactor.AsaedaHaagerupGram (rightTable)

variable {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)

include hEN hEl hEr hb hbs

/-- **The first graph of the Asaeda–Haagerup pair as a principal graph.** Let `A v` be simple
sub-bimodules over `N` of the tensor powers of `M`, one for each of the vertices
`0, 2, 4, 6, 8, 10, 11, 13, 14` of the first graph of the Asaeda–Haagerup pair, no two of them
isomorphic, with `A 0` isomorphic to `N`. Suppose that every simple sub-bimodule of `M` itself,
and every simple sub-bimodule that receives a non-zero map from some `A v ⊗_N M`, is isomorphic
to some `A v'`, and that the dimension of the space of maps of bimodules from `A v ⊗_N M` to
`A v'` is the number of paths of length two from `v` to `v'` in the graph. Then the graph is the
principal graph of `N` in `M`. -/
theorem isPrincipalGraph_asaedaHaagerup_of_even
    (hNN : IsSchurSemisimple N N N) (hNM : IsSchurSemisimple N N ⊤)
    (A : {v : Fin 15 // v ∈ ({0, 2, 4, 6, 8, 10, 11, 13, 14} : Finset (Fin 15))} →
      SubBimodule N N N)
    (hA : ∀ v, IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (A v).2)
    (hAinj : ∀ v v', Nonempty (↥(A v).2 ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A v').2) → v = v')
    (hunit : Nonempty (↥(A ⟨0, by decide⟩).2 ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(unitSubBimodule N N N).2))
    (hbase : ∀ T : SubBimodule N N N, T.1 = 1 → IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2 →
      ∃ v, Nonempty (↥T.2 ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A v).2))
    (hstep : ∀ v (T : SubBimodule N N N), IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2 →
      (∃ f : bimodTensor (A v).obj (inclusionBimodule N).toModuleCat ⟶ T.obj, f ≠ 0) →
      ∃ v', Nonempty (↥T.2 ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A v').2))
    (hgram : ∀ v v',
      Module.finrank ℂ (bimodTensor (A v).obj (inclusionBimodule N).toModuleCat ⟶ (A v').obj) =
        ∑ w, PointedGraph.asaedaHaagerup.adj v w * PointedGraph.asaedaHaagerup.adj v' w) :
    IsPrincipalGraph N PointedGraph.asaedaHaagerup := by
  obtain ⟨X, hX, hXe⟩ := exists_isLabelling_of_even hEN hEl hEr b bs hb hbs hNN hNM
    PointedGraph.asaedaHaagerup
    (fun v => v ∈ ({0, 2, 4, 6, 8, 10, 11, 13, 14} : Finset (Fin 15))) A hA hAinj hbase
    hstep hgram AsaedaHaagerupGram.asaedaHaagerup_bipartite
    AsaedaHaagerupGram.asaedaHaagerup_rigid
  refine ⟨finite_and_projective_of_dualBasis hEN hEl b bs hbs, X, hX, ?_⟩
  have h0 : X PointedGraph.asaedaHaagerup.base = Sum.inl (A ⟨0, by decide⟩) :=
    hXe ⟨0, by decide⟩
  rw [h0]
  exact hunit

/-- **The first graph of the Asaeda–Haagerup pair from the table of the bimodules over `N`.**
Let `A a` be simple sub-bimodules over `N` of the tensor powers of `M`, for `a` in `Fin 9`, no
two of them isomorphic, with `A 0` isomorphic to `N`. Suppose that every simple sub-bimodule that
receives a non-zero map from some `A a ⊗_N M` is isomorphic to some `A a'`, and that the
dimension of the space of maps of bimodules from `A a ⊗_N M` to `A a'` is the entry of
`AsaedaHaagerupGram.rightTable`. Then the first graph of the Asaeda–Haagerup pair is the
principal graph of `N` in `M`. -/
theorem isPrincipalGraph_asaedaHaagerup_of_table
    (hNN : IsSchurSemisimple N N N) (hNM : IsSchurSemisimple N N ⊤)
    (A : Fin 9 → SubBimodule N N N)
    (hA : ∀ a, IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (A a).2)
    (hAinj : ∀ a a', Nonempty (↥(A a).2 ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A a').2) → a = a')
    (hunit : Nonempty (↥(A 0).2 ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(unitSubBimodule N N N).2))
    (hstep : ∀ a (T : SubBimodule N N N), IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2 →
      (∃ f : bimodTensor (A a).obj (inclusionBimodule N).toModuleCat ⟶ T.obj, f ≠ 0) →
      ∃ a', Nonempty (↥T.2 ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A a').2))
    (hgram : ∀ a a',
      Module.finrank ℂ (bimodTensor (A a).obj (inclusionBimodule N).toModuleCat ⟶ (A a').obj) =
        rightTable a a') :
    IsPrincipalGraph N PointedGraph.asaedaHaagerup := by
  let e : Fin 9 ≃
      {v : Fin 15 // v ∈ ({0, 2, 4, 6, 8, 10, 11, 13, 14} : Finset (Fin 15))} :=
    Equiv.ofBijective AsaedaHaagerupGram.evenVertex AsaedaHaagerupGram.evenVertex_bijective
  have he0 : e.symm ⟨0, by decide⟩ = 0 := (Equiv.symm_apply_eq e).2 rfl
  have := (hNN 0).1
  refine isPrincipalGraph_asaedaHaagerup_of_even hEN hEl hEr b bs hb hbs hNN hNM
    (fun v => A (e.symm v)) (fun v => hA _) (fun v v' h => e.symm.injective (hAinj _ _ h))
    ?_ ?_ ?_ ?_
  · rw [he0]
    exact hunit
  · rintro ⟨k, S⟩ (hk : k = 1) hT
    subst hk
    obtain ⟨a', ha'⟩ := hstep 0 ⟨1, S⟩ hT
      (SubBimodule.exists_hom_ne_zero_of_unit (A 0) hunit S hT)
    exact ⟨e a', by rw [Equiv.symm_apply_apply]; exact ha'⟩
  · intro v T hT hf
    obtain ⟨a', ha'⟩ := hstep (e.symm v) T hT hf
    exact ⟨e a', by rw [Equiv.symm_apply_apply]; exact ha'⟩
  · intro v v'
    obtain ⟨a, rfl⟩ := e.surjective v
    obtain ⟨a', rfl⟩ := e.surjective v'
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hgram a a']
    exact (AsaedaHaagerupGram.asaedaHaagerup_gram a a').symm

/-- **Row L-P.** Nine even bimodules with one-dimensional endomorphisms, no non-zero maps
between two of them, the first one the unit bimodule, whose products with `M` are direct sums of
them with the multiplicities `rightTable`, make the first graph of the Asaeda–Haagerup pair the
principal graph. -/
theorem isPrincipalGraph_asaedaHaagerup_of_nine [Nontrivial M]
    (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
    (hNT : TensorPowerSucc.IsSchurSemisimple N N ⊤)
    (hc : ∀ z : ↥N, (∀ a : ↥N, a * z = z * a) → ∃ c : ℂ, z = c • (1 : ↥N))
    {S Y Z R : BimodCatB ℂ ↥N} (hT : ∀ a, IsEvenBimodule N (nine S Y Z R a))
    (horth : ∀ a b, finrank ℂ (nine S Y Z R a ⟶ nine S Y Z R b) = if a = b then 1 else 0)
    (hright : ∀ a, (IsEvenBimodule N).HasMultiplicity ℂ (nine S Y Z R)
      (fun b => rightTable b a) (nine S Y Z R a ⊗ inclusionBimodule N)) :
    IsPrincipalGraph N PointedGraph.asaedaHaagerup := by
  have hK := isFrobeniusClass_isEvenBimodule hEN hEl hEr b bs hb hbs hNN hc
  have hKS := hK.toIsSchurClass
  -- the nine bimodules as simple sub-bimodules of tensor powers
  have hreal : ∀ a, ∃ A : SubBimodule N N N, IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) A.2 ∧
      Nonempty (nine S Y Z R a ≅ SubBimodule.obj A) := fun a => by
    obtain ⟨A, hA, ⟨i⟩⟩ := exists_subBimodule_iso_of_finrank_end_eq_one hNN (hT a)
      (by rw [horth, if_pos rfl])
    exact ⟨A, hA, ⟨i.symm⟩⟩
  choose A hA hAiso using hreal
  have e : ∀ a, nine S Y Z R a ≅ SubBimodule.obj (A a) := fun a => (hAiso a).some
  -- the products with the generator
  have hmul : ∀ a, (IsEvenBimodule N).HasMultiplicity ℂ (nine S Y Z R)
      (fun a' => rightTable a' a)
      (tensorObj (C := BimodCatB ℂ ↥N) (SubBimodule.obj (A a)) (inclusionBimodule N)) :=
    fun a => (hright a).of_iso hKS (whiskerRightIso (e a) (inclusionBimodule N))
  refine isPrincipalGraph_asaedaHaagerup_of_table hEN hEl hEr b bs hb hbs hNN hNT A hA
    ?_ ?_ ?_ ?_
  · rintro a a' ⟨g⟩
    by_contra hne
    have h1 : finrank ℂ (nine S Y Z R a ⟶ nine S Y Z R a') =
        finrank ℂ (nine S Y Z R a ⟶ nine S Y Z R a) :=
      ObjectProperty.IsSchurClass.finrank_hom_congr (k := ℂ) (Iso.refl _)
        (e a' ≪≫ g.symm.toModuleIso ≪≫ (e a).symm)
    rw [horth, horth, if_neg hne, if_pos rfl] at h1
    exact zero_ne_one h1
  · obtain ⟨e'⟩ := nonempty_unitSubBimodule_iso_unit (N := N)
    exact ⟨Iso.toLinearEquiv (X := SubBimodule.obj (A 0))
      (Y := SubBimodule.obj (unitSubBimodule N N N)) ((e 0).symm ≪≫ e'.symm)⟩
  · rintro a T hT' ⟨f, hf⟩
    have hTK : IsEvenBimodule N (SubBimodule.obj T : BimodCatB ℂ ↥N) :=
      isEvenBimodule_subBimoduleObj (fun j => (hNN j).1) T
    obtain ⟨a', -, ⟨i⟩⟩ := (hmul a).exists_iso_of_ne_zero hKS hT horth hTK
      (finrank_end_subBimodule_obj hNN T hT') f hf
    exact ⟨a', ⟨Iso.toLinearEquiv (X := SubBimodule.obj T) (Y := SubBimodule.obj (A a'))
      (i ≪≫ e a')⟩⟩
  · intro a a'
    have h1 := (hmul a).finrank_hom hKS hT horth
      ((ObjectProperty.HasMultiplicity.single (k := ℂ) hT a').of_iso hKS (e a'))
    refine h1.trans ?_
    rw [Finset.sum_eq_single a' (fun a'' _ ha => by rw [Pi.single_eq_of_ne ha, mul_zero])
      (fun ha => absurd (Finset.mem_univ a') ha), Pi.single_eq_same, mul_one]
    exact AsaedaHaagerupGram.rightTable_comm a' a

end Subfactor
