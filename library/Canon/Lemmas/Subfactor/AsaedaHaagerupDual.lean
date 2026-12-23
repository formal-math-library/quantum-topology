import Canon.Lemmas.Semisimple.AsaedaHaagerupInduced
import Canon.Lemmas.Subfactor.AsaedaHaagerupGramRigid
import Canon.Lemmas.Subfactor.HaagerupDual
import Canon.Lemmas.Subfactor.FiniteIndexModule

/-!
# The dual principal graph from the six bimodules of the Asaeda–Haagerup subfactor

Let `N` be a subalgebra of a complex algebra `M` with a map `E : M → N` of bimodules over `N`
and a finite dual basis of `M` over `N`, with semisimple tensor powers. This file specialises
the recognition of a graph of bimodules (`Subfactor.exists_isLabelling_of_even`) to the second
graph of the Asaeda–Haagerup pair, which is determined by its numbers of paths of length two
(`Subfactor.AsaedaHaagerupGram.asaedaHaagerupDual_rigid`).

## Main statements

* `Subfactor.isDualPrincipalGraph_asaedaHaagerupDual_of_left`: six simple bimodules over `M`
  and `N`, indexed by the vertices `1, 3, 5, 7, 9, 11` of the second graph, the one at `1` being
  `M`, closed under tensoring with `M` and with the right dimensions of the spaces
  `Hom (A v ⊗_N M, A v')`, make the second graph the dual principal graph, if `M` is a simple
  bimodule over itself.
* `Subfactor.isDualPrincipalGraph_asaedaHaagerupDual_of_table`: the same statement with the
  bimodules indexed by `Fin 6` and the dimensions given by the matrix
  `Subfactor.AsaedaHaagerupGram.dualTable`; the centre of `M` is `ℂ`.
* `Subfactor.isDualPrincipalGraph_asaedaHaagerupDual_of_induction`: the statement for an
  induction (`CategoryTheory.HaagerupCount.IsInduction`) from the even bimodules over `N` to a
  class of bimodules over `M` and `N` whose members with one-dimensional endomorphisms are the
  simple sub-bimodules of the tensor powers, and six orthonormal members of that class with
  the table `dualTable`.
* `Subfactor.isDualPrincipalGraph_asaedaHaagerupDual_of_nine`: nine even bimodules
  `𝟙, Y, Z, S Z, S Y, S, R, S Y S, Y S` with one-dimensional endomorphisms, no non-zero maps
  between two of them, and products with `M` on both sides that are direct sums of them with
  the multiplicities `rightTable` and `leftTable`, make the second graph the dual principal
  graph, when the centre of `M` is `ℂ`.

The six bimodules over `M` and `N` are `M`, `M ⊗_N S Y`, `M ⊗_N S` and three complements
(`CategoryTheory.AsaedaHaagerupCount.exists_six`), for the induction `X ↦ M ⊗_N X`
(`Subfactor.isInduction_inductionTop`).
-/

open CategoryTheory MonoidalCategory Limits TensorProduct MulOpposite Module ModuleCat.Algebra

universe u

namespace Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

open TensorPowerSucc CategoryTheory.AsaedaHaagerupCount
open Subfactor.AsaedaHaagerupGram (rightTable leftTable dualTable)

variable {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)

include hEN hEl hEr hb hbs

/-- **The second graph of the Asaeda–Haagerup pair as a dual principal graph.** Let `M` be a
simple bimodule over itself, and let `A v` be simple sub-bimodules over `M` and `N` of the tensor
powers of `M`, one for each of the vertices `1, 3, 5, 7, 9, 11` of the second graph of the
Asaeda–Haagerup pair, no two of them isomorphic, with `A 1` isomorphic to `M`. Suppose that
every simple sub-bimodule of `M` itself, and every simple sub-bimodule that receives a non-zero
map from some `A v ⊗_N M`, is isomorphic to some `A v'`, and that the dimension of the space of
maps of bimodules from `A v ⊗_N M` to `A v'` is the number of paths of length two from `v` to
`v'` in the graph. Then the graph is the dual principal graph of `N` in `M`. -/
theorem isDualPrincipalGraph_asaedaHaagerupDual_of_left
    (hMN : IsSchurSemisimple N ⊤ N) (hMM : IsSchurSemisimple N ⊤ ⊤)
    (hU : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (unitSubBimodule N ⊤ ⊤).2)
    (A : {v : Fin 12 // v ∈ ({1, 3, 5, 7, 9, 11} : Finset (Fin 12))} → SubBimodule N ⊤ N)
    (hA : ∀ v, IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (A v).2)
    (hAinj : ∀ v v',
      Nonempty (↥(A v).2 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A v').2) → v = v')
    (hunit : Nonempty (TensorPower N 1 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ]
      ↥(A ⟨1, by decide⟩).2))
    (hbase : ∀ T : SubBimodule N ⊤ N, T.1 = 1 →
      IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2 →
      ∃ v, Nonempty (↥T.2 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A v).2))
    (hstep : ∀ v (T : SubBimodule N ⊤ N),
      IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2 →
      (∃ f : bimodTensor (A v).obj (inclusionBimodule N).toModuleCat ⟶ T.obj, f ≠ 0) →
      ∃ v', Nonempty (↥T.2 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A v').2))
    (hgram : ∀ v v',
      Module.finrank ℂ (bimodTensor (A v).obj (inclusionBimodule N).toModuleCat ⟶ (A v').obj) =
        ∑ w, PointedGraph.asaedaHaagerupDual.adj v w * PointedGraph.asaedaHaagerupDual.adj v' w) :
    IsDualPrincipalGraph N PointedGraph.asaedaHaagerupDual := by
  obtain ⟨X, hX, hXe⟩ := exists_isLabelling_of_even hEN hEl hEr b bs hb hbs hMN hMM
    PointedGraph.asaedaHaagerupDual (fun v => v ∈ ({1, 3, 5, 7, 9, 11} : Finset (Fin 12))) A hA
    hAinj hbase hstep hgram AsaedaHaagerupGram.asaedaHaagerupDual_bipartite
    AsaedaHaagerupGram.asaedaHaagerupDual_rigid
  refine ⟨finite_and_projective_of_dualBasis hEN hEl b bs hbs, X, hX, ?_⟩
  -- the vertex of the bimodule `M` over `M` and `M`
  obtain ⟨w, hw⟩ := hX.2.2.1 (Sum.inr (unitSubBimodule N ⊤ ⊤)) hU
  have hwodd : w ∉ ({1, 3, 5, 7, 9, 11} : Finset (Fin 12)) := fun hmem => by
    rw [hXe ⟨w, hmem⟩] at hw
    exact hw
  -- it is joined to no vertex of the first colour other than `1`
  have m1 : (1 : Fin 12) ∈ ({1, 3, 5, 7, 9, 11} : Finset (Fin 12)) := by decide
  have hwv : ∀ v (mv : v ∈ ({1, 3, 5, 7, 9, 11} : Finset (Fin 12))), v ≠ 1 →
      PointedGraph.asaedaHaagerupDual.adj w v = 0 := by
    intro v mv hv1
    have hv : X v = Sum.inl (A ⟨v, mv⟩) := hXe ⟨v, mv⟩
    rw [hX.2.2.2 w v, ← Label.edges_congr hw, hv, edges_unitSubBimodule_top_inl]
    obtain ⟨g⟩ : Nonempty (TensorPower N 1 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ]
      ↥(A ⟨1, m1⟩).2) := hunit
    have hs1 : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N 1) :=
      haveI := hA ⟨1, m1⟩
      IsSimpleModule.congr (R := ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (M := TensorPower N 1)
        (N := ↥(A ⟨1, m1⟩).2) g
    have hsv := hA ⟨v, mv⟩
    have hne : ¬ Nonempty (TensorPower N 1 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ]
        ↥(A ⟨v, mv⟩).2) := fun ⟨g'⟩ => by
      have h1v : (1 : Fin 12) = v :=
        congrArg Subtype.val (hAinj ⟨1, m1⟩ ⟨v, mv⟩ ⟨g.symm.trans g'⟩)
      exact hv1 h1v.symm
    have hsub : Subsingleton (TensorPower N 1 →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ]
        ↥(A ⟨v, mv⟩).2) :=
      ⟨fun f f' => (Canon.linearMap_eq_zero_of_not_nonempty_linearEquiv
          (R := ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (S := TensorPower N 1)
          (T := ↥(A ⟨v, mv⟩).2) hne f).trans
        (Canon.linearMap_eq_zero_of_not_nonempty_linearEquiv
          (R := ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (S := TensorPower N 1)
          (T := ↥(A ⟨v, mv⟩).2) hne f').symm⟩
    exact Module.finrank_zero_of_subsingleton
  have key : ∀ w : Fin 12, w ∉ ({1, 3, 5, 7, 9, 11} : Finset (Fin 12)) →
      PointedGraph.asaedaHaagerupDual.adj w 3 = 0 →
      PointedGraph.asaedaHaagerupDual.adj w 5 = 0 →
      PointedGraph.asaedaHaagerupDual.adj w 7 = 0 → w = 0 := by decide
  have hw0 : w = 0 := key w hwodd (hwv 3 (by decide) (by decide))
    (hwv 5 (by decide) (by decide)) (hwv 7 (by decide) (by decide))
  subst hw0
  exact Label.iso_symm hw

/-- **The second graph of the Asaeda–Haagerup pair from the table of the bimodules over `M` and
`N`.** Let the centre of `M` be `ℂ`, and let `A i` be simple sub-bimodules over `M` and `N` of
the tensor powers of `M`, for `i` in `Fin 6`, no two of them isomorphic, with `A 0` isomorphic to
`M`. Suppose that every simple sub-bimodule that receives a non-zero map from some `A i ⊗_N M`
is isomorphic to some `A j`, and that the dimension of the space of maps of bimodules from
`A i ⊗_N M` to `A j` is the entry of `AsaedaHaagerupGram.dualTable`. Then the second graph of the
Asaeda–Haagerup pair is the dual principal graph of `N` in `M`. -/
theorem isDualPrincipalGraph_asaedaHaagerupDual_of_table
    (hMN : IsSchurSemisimple N ⊤ N) (hMM : IsSchurSemisimple N ⊤ ⊤)
    (hZ : ∀ z : M, (∀ x, x * z = z * x) → ∃ c : ℂ, z = c • 1)
    (A : Fin 6 → SubBimodule N ⊤ N)
    (hA : ∀ i, IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (A i).2)
    (hAinj : ∀ i j,
      Nonempty (↥(A i).2 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A j).2) → i = j)
    (hunit : Nonempty (↥(A 0).2 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ] TensorPower N 1))
    (hstep : ∀ i (T : SubBimodule N ⊤ N),
      IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2 →
      (∃ f : bimodTensor (A i).obj (inclusionBimodule N).toModuleCat ⟶ T.obj, f ≠ 0) →
      ∃ j, Nonempty (↥T.2 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A j).2))
    (hgram : ∀ i j,
      Module.finrank ℂ (bimodTensor (A i).obj (inclusionBimodule N).toModuleCat ⟶ (A j).obj) =
        dualTable i j) :
    IsDualPrincipalGraph N PointedGraph.asaedaHaagerupDual := by
  let e : Fin 6 ≃ {v : Fin 12 // v ∈ ({1, 3, 5, 7, 9, 11} : Finset (Fin 12))} :=
    Equiv.ofBijective AsaedaHaagerupGram.dualVertex AsaedaHaagerupGram.dualVertex_bijective
  have he0 : e.symm ⟨1, by decide⟩ = 0 := (Equiv.symm_apply_eq e).2 rfl
  obtain ⟨g⟩ := hunit
  -- `M` is not zero, and it is a simple bimodule over `M` and `N`
  have hs1 : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N 1) :=
    haveI := hA 0
    IsSimpleModule.congr (R := ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (M := TensorPower N 1)
      (N := ↥(A 0).2) g.symm
  have hnt : Nontrivial M := by
    have : Nontrivial (TensorPowerSucc N 0) :=
      IsSimpleModule.nontrivial (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N 1)
    exact (TensorPowerSucc.zeroEquiv N).symm.toEquiv.nontrivial
  have := (hMM 0).1
  refine isDualPrincipalGraph_asaedaHaagerupDual_of_left hEN hEl hEr b bs hb hbs hMN hMM
    (isSimpleModule_unitSubBimodule_top_top hZ) (fun v => A (e.symm v)) (fun v => hA _)
    (fun v v' h => e.symm.injective (hAinj _ _ h)) ?_ ?_ ?_ ?_
  · rw [he0]
    exact ⟨g.symm⟩
  · rintro ⟨k, S⟩ (hk : k = 1) hT
    subst hk
    refine ⟨e 0, ?_⟩
    rw [Equiv.symm_apply_apply]
    have hS : S = ⊤ := by
      rcases hs1.toIsSimpleOrder.eq_bot_or_eq_top S with h | h
      · exfalso
        subst h
        have := IsSimpleModule.nontrivial (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)
          ↥(⊥ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N 1))
        exact not_subsingleton
          ↥(⊥ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N 1)) inferInstance
      · exact h
    exact ⟨((LinearEquiv.ofEq _ _ hS).trans Submodule.topEquiv).trans g.symm⟩
  · intro v T hT hf
    obtain ⟨j, hj⟩ := hstep (e.symm v) T hT hf
    exact ⟨e j, by rw [Equiv.symm_apply_apply]; exact hj⟩
  · intro v v'
    obtain ⟨i, rfl⟩ := e.surjective v
    obtain ⟨j, rfl⟩ := e.surjective v'
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hgram i j]
    exact (AsaedaHaagerupGram.asaedaHaagerupDual_gram i j).symm

/-- **The dual principal graph from an induction.** Let `I` and `J` be functors that form an
induction from the even bimodules over `N` to a class `L` of bimodules over `M` and `N`, where
`J` is tensoring with `M` over `N`, `I` maps the unit bimodule to `M`, and the members of `L`
with one-dimensional endomorphisms are, up to isomorphism, the simple sub-bimodules of the
tensor powers. Let `c`, `e`, `c'` be members of `L` such that the six bimodules
`I 𝟙, c, e, I (S ⊗ Y), I S, c'` have one-dimensional endomorphisms and no non-zero maps between
two of them, the dimensions of the spaces of maps from `J (A i)` to `A j` are the entries of
`dualTable`, and every member of `L` with one-dimensional endomorphisms that receives a non-zero
map from some `J (A i)` is isomorphic to one of the six. If the centre of `M` is `ℂ`, the second
graph of the Asaeda–Haagerup pair is the dual principal graph of `N` in `M`. -/
theorem isDualPrincipalGraph_asaedaHaagerupDual_of_induction
    (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (hTT : TensorPowerSucc.IsSchurSemisimple N ⊤ ⊤)
    (hZ : ∀ z : M, (∀ x, x * z = z * x) → ∃ c : ℂ, z = c • 1)
    {S Y : BimodCatB ℂ ↥N} (hS : IsEvenBimodule N S) (hSY : IsEvenBimodule N (S ⊗ Y))
    {L : ObjectProperty (ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ))}
    {I : BimodCatB ℂ ↥N ⥤ ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)}
    {J : ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) ⥤
      ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)}
    (hI : HaagerupCount.IsInduction ℂ (IsEvenBimodule N) (inclusionBimodule N) L I J)
    (hJ : ∀ W, Nonempty (J.obj W ≅ bimodTensor W (inclusionBimodule N).toModuleCat))
    (hunit : Nonempty (I.obj (𝟙_ (BimodCatB ℂ ↥N)) ≅ TensorPowerSucc.bimod N ⊤ N 0))
    (hreal : ∀ W, L W → finrank ℂ (W ⟶ W) = 1 → ∃ A : SubBimodule N ⊤ N,
      IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) A.2 ∧ Nonempty (A.obj ≅ W))
    (hsimple : ∀ A : SubBimodule N ⊤ N,
      IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) A.2 →
        L A.obj ∧ finrank ℂ (A.obj ⟶ A.obj) = 1)
    (hsix : ∃ c e c' : ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ), L c ∧ L e ∧ L c' ∧
      (∀ i j, finrank ℂ (six I S Y c e c' i ⟶ six I S Y c e c' j) = if i = j then 1 else 0) ∧
      (∀ i j, finrank ℂ (J.obj (six I S Y c e c' i) ⟶ six I S Y c e c' j) = dualTable i j) ∧
      ∀ (i : Fin 6) (W : ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)), L W →
        finrank ℂ (W ⟶ W) = 1 → finrank ℂ (J.obj (six I S Y c e c' i) ⟶ W) ≠ 0 →
          ∃ j, Nonempty (W ≅ six I S Y c e c' j)) :
    IsDualPrincipalGraph N PointedGraph.asaedaHaagerupDual := by
  obtain ⟨c, e, c', hLc, hLe, hLc', horth, hgram, hclos⟩ := hsix
  have hLF : ∀ i, L (six I S Y c e c' i) := by
    intro i
    fin_cases i
    · exact hI.prop_ind (isEvenBimodule_unit N)
    · exact hLc
    · exact hLe
    · exact hI.prop_ind hSY
    · exact hI.prop_ind hS
    · exact hLc'
  have h1 : ∀ i, finrank ℂ (six I S Y c e c' i ⟶ six I S Y c e c' i) = 1 :=
    fun i => by rw [horth, if_pos rfl]
  choose A hA hAiso using fun i => hreal _ (hLF i) (h1 i)
  have ι' : ∀ i, (A i).obj ≅ six I S Y c e c' i := fun i => (hAiso i).some
  refine isDualPrincipalGraph_asaedaHaagerupDual_of_table hEN hEl hEr b bs hb hbs hTN hTT hZ A hA
    ?_ ?_ ?_ ?_
  · rintro i j ⟨g⟩
    by_contra hij
    have h0 : finrank ℂ (six I S Y c e c' i ⟶ six I S Y c e c' j) = 0 := by
      rw [horth, if_neg hij]
    have h2 : finrank ℂ (six I S Y c e c' i ⟶ six I S Y c e c' j) =
        finrank ℂ (six I S Y c e c' i ⟶ six I S Y c e c' i) :=
      (Linear.homCongr ℂ (Iso.refl _) ((ι' j).symm ≪≫ g.symm.toModuleIso ≪≫ ι' i)).finrank_eq
    rw [h0, h1] at h2
    exact absurd h2 (by decide)
  · obtain ⟨u⟩ := hunit
    exact ⟨(ι' 0 ≪≫ u).toLinearEquiv⟩
  · rintro i R hR ⟨f, hf⟩
    obtain ⟨hLR, hR1⟩ := hsimple R hR
    obtain ⟨t⟩ := hJ (six I S Y c e c' i)
    have hfin : Module.Finite ℂ (J.obj (six I S Y c e c' i) ⟶ R.obj) :=
      hI.schur.finite (hI.prop_step (hLF i)) hLR
    have hne : finrank ℂ (J.obj (six I S Y c e c' i) ⟶ R.obj) ≠ 0 := by
      intro h0
      have hsub : Subsingleton (J.obj (six I S Y c e c' i) ⟶ R.obj) :=
        Module.finrank_zero_iff.1 h0
      apply hf
      have h3 : (t.hom ≫ (bimodTensor.mapIso (ι' i) (Iso.refl _)).inv) ≫ f = 0 :=
        Subsingleton.elim _ _
      rw [← cancel_epi (t.hom ≫ (bimodTensor.mapIso (ι' i) (Iso.refl _)).inv), h3, comp_zero]
    obtain ⟨j, ⟨g⟩⟩ := hclos i R.obj hLR hR1 hne
    exact ⟨j, ⟨(g ≪≫ (ι' j).symm).toLinearEquiv⟩⟩
  · intro i j
    obtain ⟨t⟩ := hJ (six I S Y c e c' i)
    rw [← hgram i j]
    exact (Linear.homCongr ℂ (bimodTensor.mapIso (ι' i) (Iso.refl _) ≪≫ t.symm) (ι' j)).finrank_eq

/-- **The dual principal graph from the nine bimodules.** Nine even bimodules with
one-dimensional endomorphisms, no non-zero maps between two of them, whose products with `M` on
the right and on the left are direct sums of them with the multiplicities `rightTable` and
`leftTable`, make the second graph of the Asaeda–Haagerup pair the dual principal graph, when
the centre of `M` is `ℂ`: the six bimodules over `M` and `N` are those of
`CategoryTheory.AsaedaHaagerupCount.exists_six` for the induction `X ↦ M ⊗_N X`. -/
theorem isDualPrincipalGraph_asaedaHaagerupDual_of_nine [Nontrivial M]
    (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
    (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (hTT : TensorPowerSucc.IsSchurSemisimple N ⊤ ⊤)
    (hc : ∀ z : ↥N, (∀ a : ↥N, a * z = z * a) → ∃ c : ℂ, z = c • (1 : ↥N))
    (hZ : ∀ z : M, (∀ x, x * z = z * x) → ∃ c : ℂ, z = c • 1)
    {S Y Z R : BimodCatB ℂ ↥N} (hT : ∀ a, IsEvenBimodule N (nine S Y Z R a))
    (horth : ∀ a b, finrank ℂ (nine S Y Z R a ⟶ nine S Y Z R b) = if a = b then 1 else 0)
    (hright : ∀ a, (IsEvenBimodule N).HasMultiplicity ℂ (nine S Y Z R)
      (fun b => rightTable b a) (nine S Y Z R a ⊗ inclusionBimodule N))
    (hleft : ∀ a, (IsEvenBimodule N).HasMultiplicity ℂ (nine S Y Z R)
      (fun b => leftTable b a) (inclusionBimodule N ⊗ nine S Y Z R a)) :
    IsDualPrincipalGraph N PointedGraph.asaedaHaagerupDual :=
  isDualPrincipalGraph_asaedaHaagerupDual_of_induction hEN hEl hEr b bs hb hbs hTN hTT hZ
    (hT 5) (hT 4) (isInduction_inductionTop hTN) (fun _ => ⟨Iso.refl _⟩)
    ⟨inductionTopUnitIso N⟩
    (fun W hW h1 => by
      obtain ⟨A, hA, ⟨e⟩⟩ := hW.exists_subBimodule_iso hTN h1
      exact ⟨A, hA, ⟨e.symm⟩⟩)
    (fun A hA => ⟨A.isInducedBimodule hTN,
      A.finrank_end_obj_eq_one hA ((hTN A.1.natPred).2.2 A.2 hA)⟩)
    (exists_six (isFrobeniusClass_isEvenBimodule hEN hEl hEr b bs hb hbs hNN hc) hT horth hright
      hleft (isInduction_inductionTop hTN))

end Subfactor
