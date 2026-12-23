import Canon.Lemmas.Subfactor.LabelRecognition
import Canon.Lemmas.Subfactor.HaagerupGramRigid
import Canon.Lemmas.Subfactor.DualGraphBase
import Canon.Lemmas.Subfactor.HaagerupLabels
import Canon.Lemmas.Algebra.SimpleOfEnd
import Canon.Lemmas.Subfactor.FiniteIndexModule

/-!
# Recognising the Haagerup pair of graphs

Let `N` be a subalgebra of a complex algebra `M` with a map `E : M → N` of bimodules over `N`
and a finite dual basis of `M` over `N`, with semisimple tensor powers. This file specialises
the recognition of a graph of bimodules (`Subfactor.exists_isLabelling_of_even`) to the two
graphs of the Haagerup pair, which are determined by their numbers of paths of length two.

* `Subfactor.isPrincipalGraph_haagerup_of_even`: six simple bimodules over `N` and `N`, indexed
  by the vertices `0, 2, 4, 6, 7, 9` of the first graph, the one at `0` being `N`, closed under
  tensoring with `M` and with the right dimensions of the spaces `Hom (A v ⊗_N M, A v')`, make
  the first graph the principal graph.
* `Subfactor.isDualPrincipalGraph_haagerupDual_of_left`: four simple bimodules over `M` and
  `N`, indexed by the vertices `1, 3, 6, 7` of the second graph, the one at `1` being `M`, with
  the same properties, make the second graph the dual principal graph, if `M` is a simple
  bimodule over itself.
* `Subfactor.isPrincipalGraph_haagerup_of_table`,
  `Subfactor.isDualPrincipalGraph_haagerupDual_of_table`: the same statements with the bimodules
  indexed by `Fin 3 ⊕ Fin 3` and by `Fin 4`, and the dimensions given by the matrices
  `HaagerupGram.evenMatrix (Fin 3)` and `HaagerupGram.dualMatrix`; the centre of `M` is `ℂ`.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra

universe u

namespace Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

open TensorPowerSucc

variable {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)

include hEN hEl hEr hb hbs in
/-- **The first graph of the Haagerup pair as a principal graph.** Let `A v` be simple
sub-bimodules over `N` of the tensor powers of `M`, one for each of the vertices
`0, 2, 4, 6, 7, 9` of the first graph of the Haagerup pair, no two of them isomorphic, with `A 0`
isomorphic to `N`. Suppose that every simple sub-bimodule of `M` itself, and every simple
sub-bimodule that receives a non-zero map from some `A v ⊗_N M`, is isomorphic to some `A v'`,
and that the dimension of the space of maps of bimodules from `A v ⊗_N M` to `A v'` is the number
of paths of length two from `v` to `v'` in the graph. Then the graph is the principal graph of
`N` in `M`. -/
theorem isPrincipalGraph_haagerup_of_even
    (hNN : IsSchurSemisimple N N N) (hNM : IsSchurSemisimple N N ⊤)
    (A : {v : Fin 10 // v ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10))} → SubBimodule N N N)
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
        ∑ w, PointedGraph.haagerup.adj v w * PointedGraph.haagerup.adj v' w) :
    IsPrincipalGraph N PointedGraph.haagerup := by
  obtain ⟨X, hX, hXe⟩ := exists_isLabelling_of_even hEN hEl hEr b bs hb hbs hNN hNM
    PointedGraph.haagerup (fun v => v ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10))) A hA hAinj hbase
    hstep hgram HaagerupGram.haagerup_bipartite HaagerupGram.haagerup_rigid
  refine ⟨finite_and_projective_of_dualBasis hEN hEl b bs hbs, X, hX, ?_⟩
  have h0 : X PointedGraph.haagerup.base = Sum.inl (A ⟨0, by decide⟩) := hXe ⟨0, by decide⟩
  rw [h0]
  exact hunit

include hEN hEl hEr hb hbs in
/-- **The second graph of the Haagerup pair as a dual principal graph.** Let `M` be a simple
bimodule over itself, and let `A v` be simple sub-bimodules over `M` and `N` of the tensor powers
of `M`, one for each of the vertices `1, 3, 6, 7` of the second graph of the Haagerup pair, no
two of them isomorphic, with `A 1` isomorphic to `M`. Suppose that every simple sub-bimodule of
`M` itself, and every simple sub-bimodule that receives a non-zero map from some `A v ⊗_N M`, is
isomorphic to some `A v'`, and that the dimension of the space of maps of bimodules from
`A v ⊗_N M` to `A v'` is the number of paths of length two from `v` to `v'` in the graph. Then
the graph is the dual principal graph of `N` in `M`. -/
theorem isDualPrincipalGraph_haagerupDual_of_left
    (hMN : IsSchurSemisimple N ⊤ N) (hMM : IsSchurSemisimple N ⊤ ⊤)
    (hU : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (unitSubBimodule N ⊤ ⊤).2)
    (A : {v : Fin 8 // v ∈ ({1, 3, 6, 7} : Finset (Fin 8))} → SubBimodule N ⊤ N)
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
        ∑ w, PointedGraph.haagerupDual.adj v w * PointedGraph.haagerupDual.adj v' w) :
    IsDualPrincipalGraph N PointedGraph.haagerupDual := by
  obtain ⟨X, hX, hXe⟩ := exists_isLabelling_of_even hEN hEl hEr b bs hb hbs hMN hMM
    PointedGraph.haagerupDual (fun v => v ∈ ({1, 3, 6, 7} : Finset (Fin 8))) A hA hAinj hbase
    hstep hgram HaagerupGram.haagerupDual_bipartite HaagerupGram.haagerupDual_rigid
  refine ⟨finite_and_projective_of_dualBasis hEN hEl b bs hbs, X, hX, ?_⟩
  -- the vertex of the bimodule `M` over `M` and `M`
  obtain ⟨w, hw⟩ := hX.2.2.1 (Sum.inr (unitSubBimodule N ⊤ ⊤)) hU
  have hwodd : w ∉ ({1, 3, 6, 7} : Finset (Fin 8)) := fun hmem => by
    rw [hXe ⟨w, hmem⟩] at hw
    exact hw
  -- it is not joined to the vertex `3`
  have m1 : (1 : Fin 8) ∈ ({1, 3, 6, 7} : Finset (Fin 8)) := by decide
  have m3 : (3 : Fin 8) ∈ ({1, 3, 6, 7} : Finset (Fin 8)) := by decide
  have hw3 : PointedGraph.haagerupDual.adj w 3 = 0 := by
    have h3 : X 3 = Sum.inl (A ⟨3, m3⟩) := hXe ⟨3, m3⟩
    rw [hX.2.2.2 w 3, ← Label.edges_congr hw, h3, edges_unitSubBimodule_top_inl]
    obtain ⟨g⟩ : Nonempty (TensorPower N 1 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ]
      ↥(A ⟨1, m1⟩).2) := hunit
    have hs1 : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N 1) :=
      haveI := hA ⟨1, m1⟩
      IsSimpleModule.congr (R := ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (M := TensorPower N 1)
        (N := ↥(A ⟨1, m1⟩).2) g
    have hs3 := hA ⟨3, m3⟩
    have hne : ¬ Nonempty (TensorPower N 1 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ]
        ↥(A ⟨3, m3⟩).2) := fun ⟨g'⟩ => by
      have h13 : (1 : Fin 8) = 3 :=
        congrArg Subtype.val (hAinj ⟨1, m1⟩ ⟨3, m3⟩ ⟨g.symm.trans g'⟩)
      exact absurd h13 (by decide)
    have hsub : Subsingleton (TensorPower N 1 →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ]
        ↥(A ⟨3, m3⟩).2) :=
      ⟨fun f f' => (Canon.linearMap_eq_zero_of_not_nonempty_linearEquiv
          (R := ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (S := TensorPower N 1)
          (T := ↥(A ⟨3, m3⟩).2) hne f).trans
        (Canon.linearMap_eq_zero_of_not_nonempty_linearEquiv
          (R := ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (S := TensorPower N 1)
          (T := ↥(A ⟨3, m3⟩).2) hne f').symm⟩
    exact Module.finrank_zero_of_subsingleton
  have key : ∀ w : Fin 8, w ∉ ({1, 3, 6, 7} : Finset (Fin 8)) →
      PointedGraph.haagerupDual.adj w 3 = 0 → w = 0 := by decide
  have hw0 : w = 0 := key w hwodd hw3
  subst hw0
  exact Label.iso_symm hw

/-! ### The tables of the key lemma -/

omit [Fintype ι] in
/-- If a sub-bimodule `A₀` over `N` is isomorphic to the unit bimodule `N`, every simple
sub-bimodule of `M` itself receives a non-zero map of bimodules from `A₀ ⊗_N M`, when `M` is a
semisimple bimodule over `N`. -/
theorem SubBimodule.exists_hom_ne_zero_of_unit
    [IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 0)] (A₀ : SubBimodule N N N)
    (hunit : Nonempty (↥A₀.2 ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(unitSubBimodule N N N).2))
    (S : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 0))
    (hS : IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) S) :
    ∃ f : bimodTensor A₀.obj (inclusionBimodule N).toModuleCat ⟶
      SubBimodule.obj (⟨1, S⟩ : SubBimodule N N N), f ≠ 0 := by
  obtain ⟨e⟩ := nonempty_iso_unit_of_iso_unitSubBimodule (S := A₀) hunit
  -- `A₀ ⊗_N M ≅ N ⊗_N M ≅ M`, the tensor power with one factor
  let i : bimodTensor A₀.obj (inclusionBimodule N).toModuleCat ≅
      (powerBimod N 0).toModuleCat :=
    bimodTensor.mapIso e (Iso.refl (inclusionBimodule N).toModuleCat) ≪≫
      bimodTensor.leftUnitorIso (inclusionBimodule N).toModuleCat ≪≫
      (powerBimod.zeroLinearEquiv N).toModuleIso
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property (R := ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ)
    (M := TensorPowerSucc N 0) (N := ↥S) (P := ↥S) S.subtype S.injective_subtype LinearMap.id
  let π : (powerBimod N 0).toModuleCat ⟶ SubBimodule.obj (⟨1, S⟩ : SubBimodule N N N) :=
    ModuleCat.ofHom r
  refine ⟨i.hom ≫ π, fun h0 => ?_⟩
  have h1 : π = 0 := by rw [← cancel_epi i.hom, h0, Limits.comp_zero]
  have := IsSimpleModule.nontrivial (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) ↥S
  obtain ⟨x, hx⟩ := exists_ne (0 : ↥S)
  apply hx
  have h2 := LinearMap.congr_fun hr x
  have h3 : r (S.subtype x) = 0 := congrArg (fun f => f.hom (S.subtype x)) h1
  rw [LinearMap.comp_apply, h3] at h2
  exact h2.symm

include hEN hEl hEr hb hbs in
/-- **The first graph of the Haagerup pair from the table of the bimodules over `N`.** Let
`A u` be simple sub-bimodules over `N` of the tensor powers of `M`, for `u` in `Fin 3 ⊕ Fin 3`
(the bimodules `S^g` at `Sum.inl g` and `S^g Y` at `Sum.inr g`), no two of them isomorphic, with
`A (Sum.inl 0)` isomorphic to `N`. Suppose that every simple sub-bimodule that receives a
non-zero map from some `A u ⊗_N M` is isomorphic to some `A u'`, and that the dimension of the
space of maps of bimodules from `A u ⊗_N M` to `A u'` is the entry of
`HaagerupGram.evenMatrix (Fin 3)`. Then the first graph of the Haagerup pair is the principal
graph of `N` in `M`. -/
theorem isPrincipalGraph_haagerup_of_table
    (hNN : IsSchurSemisimple N N N) (hNM : IsSchurSemisimple N N ⊤)
    (A : Fin 3 ⊕ Fin 3 → SubBimodule N N N)
    (hA : ∀ u, IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (A u).2)
    (hAinj : ∀ u u', Nonempty (↥(A u).2 ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A u').2) → u = u')
    (hunit : Nonempty (↥(A (Sum.inl 0)).2 ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(unitSubBimodule N N N).2))
    (hstep : ∀ u (T : SubBimodule N N N), IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2 →
      (∃ f : bimodTensor (A u).obj (inclusionBimodule N).toModuleCat ⟶ T.obj, f ≠ 0) →
      ∃ u', Nonempty (↥T.2 ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A u').2))
    (hgram : ∀ u u',
      Module.finrank ℂ (bimodTensor (A u).obj (inclusionBimodule N).toModuleCat ⟶ (A u').obj) =
        HaagerupGram.evenMatrix (Fin 3) u u') :
    IsPrincipalGraph N PointedGraph.haagerup := by
  let e : Fin 3 ⊕ Fin 3 ≃ {v : Fin 10 // v ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10))} :=
    Equiv.ofBijective (Sum.elim HaagerupGram.armEnd HaagerupGram.armStart)
      HaagerupGram.sum_elim_armEnd_armStart_bijective
  have he0 : e.symm ⟨0, by decide⟩ = Sum.inl 0 := (Equiv.symm_apply_eq e).2 rfl
  have := (hNN 0).1
  refine isPrincipalGraph_haagerup_of_even hEN hEl hEr b bs hb hbs hNN hNM (fun v => A (e.symm v))
    (fun v => hA _) (fun v v' h => e.symm.injective (hAinj _ _ h)) ?_ ?_ ?_ ?_
  · rw [he0]
    exact hunit
  · rintro ⟨k, S⟩ (hk : k = 1) hT
    subst hk
    obtain ⟨u', hu'⟩ := hstep (Sum.inl 0) ⟨1, S⟩ hT
      (SubBimodule.exists_hom_ne_zero_of_unit (A (Sum.inl 0)) hunit S hT)
    exact ⟨e u', by rw [Equiv.symm_apply_apply]; exact hu'⟩
  · intro v T hT hf
    obtain ⟨u', hu'⟩ := hstep (e.symm v) T hT hf
    exact ⟨e u', by rw [Equiv.symm_apply_apply]; exact hu'⟩
  · intro v v'
    obtain ⟨u, rfl⟩ := e.surjective v
    obtain ⟨u', rfl⟩ := e.surjective v'
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hgram u u']
    exact (HaagerupGram.haagerup_gram u u').symm

omit [Fintype ι] in
/-- If the centre of `M` is `ℂ` and `M` is a semisimple bimodule over itself, not zero, then `M`
is a simple bimodule over itself: the sub-bimodule generated by `1` is simple. -/
theorem isSimpleModule_unitSubBimodule_top_top [Nontrivial M]
    [IsSemisimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPowerSucc N 0)]
    (hZ : ∀ z : M, (∀ x, x * z = z * x) → ∃ c : ℂ, z = c • 1) :
    IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (unitSubBimodule N ⊤ ⊤).2 := by
  have hact : ∀ (a b : M) (t : TensorPowerSucc N 0),
      ((⟨a, Algebra.mem_top⟩ : (⊤ : Subalgebra ℂ M)) ⊗ₜ[ℂ]
        op (⟨b, Algebra.mem_top⟩ : (⊤ : Subalgebra ℂ M)) :
        ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) • t = (a ⊗ₜ[ℂ] op b) • t :=
    fun _ _ _ => rfl
  -- every endomorphism is a scalar
  have hsc : ∀ f : TensorPowerSucc N 0
      →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] TensorPowerSucc N 0,
      ∃ c : ℂ, c • LinearMap.id = f := by
    intro f
    have hf : ∀ (a b : M) (t : TensorPowerSucc N 0),
        TensorPowerSucc.zeroEquiv N (f ((a ⊗ₜ[ℂ] op b) • t)) =
          a * TensorPowerSucc.zeroEquiv N (f t) * b := fun a b t => by
      rw [← hact, map_smul, hact, TensorPowerSucc.zeroEquiv_tmul_smul]
    have hgen : ∀ t : TensorPowerSucc N 0,
        t = (TensorPowerSucc.zeroEquiv N t ⊗ₜ[ℂ] op (1 : M)) • TensorPowerSucc.mk N 0 1 :=
      fun t => (TensorPowerSucc.zeroEquiv N).injective (by
        rw [TensorPowerSucc.zeroEquiv_tmul_smul, TensorPowerSucc.zeroEquiv_mk_one, mul_one,
          mul_one])
    have hgen' : ∀ x : M, ((1 : M) ⊗ₜ[ℂ] op x) • TensorPowerSucc.mk N 0 1 =
        (x ⊗ₜ[ℂ] op (1 : M)) • TensorPowerSucc.mk N 0 1 :=
      fun x => (TensorPowerSucc.zeroEquiv N).injective (by
        rw [TensorPowerSucc.zeroEquiv_tmul_smul, TensorPowerSucc.zeroEquiv_tmul_smul,
          TensorPowerSucc.zeroEquiv_mk_one]
        simp only [mul_one, one_mul])
    obtain ⟨c, hc⟩ := hZ (TensorPowerSucc.zeroEquiv N (f (TensorPowerSucc.mk N 0 1)))
      (fun x => by
        have h1 := hf x 1 (TensorPowerSucc.mk N 0 1)
        have h2 := hf 1 x (TensorPowerSucc.mk N 0 1)
        rw [hgen' x, h1, mul_one, one_mul] at h2
        exact h2)
    refine ⟨c, LinearMap.ext fun t => (TensorPowerSucc.zeroEquiv N).injective ?_⟩
    rw [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
    conv_rhs => rw [hgen t, hf, hc, mul_one, mul_smul_comm, mul_one]
  have hid : (LinearMap.id : TensorPowerSucc N 0
      →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] TensorPowerSucc N 0) ≠ 0 :=
    fun h0 => by
      have h1 := LinearMap.congr_fun h0 (TensorPowerSucc.mk N 0 1)
      have h2 := congrArg (TensorPowerSucc.zeroEquiv N) h1
      rw [LinearMap.id_apply, TensorPowerSucc.zeroEquiv_mk_one, LinearMap.zero_apply,
        map_zero] at h2
      exact one_ne_zero h2
  have hs : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPowerSucc N 0) :=
    Canon.isSimpleModule_of_finrank_end_eq_one (K := ℂ)
      ((finrank_eq_one_iff_of_nonzero' _ hid).2 hsc)
  have htop : (unitSubBimodule N ⊤ ⊤).2 = ⊤ := unitSubBimodule_top_top_snd
  exact (LinearEquiv.isSimpleModule_iff
    ((LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv)).2 hs

include hEN hEl hEr hb hbs in
/-- **The second graph of the Haagerup pair from the table of the bimodules over `M` and `N`.**
Let the centre of `M` be `ℂ`, and let `A i` be simple sub-bimodules over `M` and `N` of the
tensor powers of `M`, for `i` in `Fin 4` (the bimodules `M`, `M ⊗ S`, `M ⊗ S²` and the fourth
one), no two of them isomorphic, with `A 0` isomorphic to `M`. Suppose that every simple
sub-bimodule that receives a non-zero map from some `A i ⊗_N M` is isomorphic to some `A j`, and
that the dimension of the space of maps of bimodules from `A i ⊗_N M` to `A j` is the entry of
`HaagerupGram.dualMatrix`. Then the second graph of the Haagerup pair is the dual principal graph
of `N` in `M`. -/
theorem isDualPrincipalGraph_haagerupDual_of_table
    (hMN : IsSchurSemisimple N ⊤ N) (hMM : IsSchurSemisimple N ⊤ ⊤)
    (hZ : ∀ z : M, (∀ x, x * z = z * x) → ∃ c : ℂ, z = c • 1)
    (A : Fin 4 → SubBimodule N ⊤ N)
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
        HaagerupGram.dualMatrix i j) :
    IsDualPrincipalGraph N PointedGraph.haagerupDual := by
  let e : Fin 4 ≃ {v : Fin 8 // v ∈ ({1, 3, 6, 7} : Finset (Fin 8))} :=
    Equiv.ofBijective HaagerupGram.dualFirst HaagerupGram.dualFirst_bijective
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
  refine isDualPrincipalGraph_haagerupDual_of_left hEN hEl hEr b bs hb hbs hMN hMM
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
    exact (HaagerupGram.haagerupDual_gram i j).symm

end Subfactor
