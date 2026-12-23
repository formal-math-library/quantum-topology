import Canon.Lemmas.Subfactor.LabelExhaustion
import Canon.Lemmas.Subfactor.PrincipalGraphUnique

/-!
# Recognising a principal graph from its bimodules over `P` and `N`

Let `N` be a subalgebra of a complex algebra `M` with a map `E : M → N` of bimodules over `N`
and a finite dual basis of `M` over `N`, as for a subfactor of finite index, and let `P` be a
subalgebra of `M` (`P = N` for the principal graph, `P = M` for the dual principal graph), with
semisimple tensor powers. Suppose that finitely many simple sub-bimodules `A v` over `P` and `N`
are given, no two of them isomorphic, among them every simple sub-bimodule of `M` itself, such
that a simple sub-bimodule receiving a non-zero map from some `A v ⊗_N M` is isomorphic to some
`A v'`. Then

* every simple sub-bimodule over `P` and `N` of a tensor power is isomorphic to some `A v`
  (`Subfactor.SubBimodule.exists_linearEquiv_of_closed`);
* the simple sub-bimodules over `P` and `M` have finitely many isomorphism classes
  (`Subfactor.SubBimodule.exists_fin_representatives`), and the dimensions of the spaces
  `Hom (A v ⊗_N M, A v')` are the entries of the Gram matrix of their multiplicities
  (`Subfactor.finrank_hom_tensor_inclusionBimodule_eq_sum_edges`);
* if a pointed graph `Γ`, whose vertices of one colour index the `A v`, has these dimensions as
  numbers of paths of length two, and `Γ` is determined by these numbers, then `Γ` is labelled by
  the simple sub-bimodules (`Subfactor.exists_isLabelling_of_even`).
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra

universe u

namespace Canon

/-- Representatives of the classes of an equivalence relation on a finite type, numbered. -/
theorem exists_fin_representatives {L : Type*} [Finite L] (r : Setoid L) :
    ∃ (m : ℕ) (c : Fin m → L), (∀ j j', r (c j) (c j') → j = j') ∧ ∀ l, ∃ j, r l (c j) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient r)
  refine ⟨m, fun j => (e.symm j).out, fun j j' h => ?_, fun l => ⟨e ⟦l⟧, ?_⟩⟩
  · have h1 : e.symm j = e.symm j' := Quotient.out_equiv_out.1 h
    exact e.symm.injective h1
  · show r l (e.symm (e ⟦l⟧)).out
    rw [Equiv.symm_apply_apply]
    exact r.symm (Quotient.mk_out l)

end Canon

namespace Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

open TensorPowerSucc

variable {P : Subalgebra ℂ M}

/-- **The given simple sub-bimodules are all of them.** Let the tensor powers of `M` over `N` be
semisimple bimodules over `P` and `N`, and let `A i` be sub-bimodules over `P` and `N` such that
every simple sub-bimodule of `M` itself is isomorphic to some `A i`, and every simple
sub-bimodule that receives a non-zero map from some `A i ⊗_N M` is isomorphic to some `A i'`.
Then every simple sub-bimodule of every tensor power is isomorphic to some `A i`. -/
theorem SubBimodule.exists_linearEquiv_of_closed
    (hss : ∀ k : ℕ, IsSemisimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k))
    {I : Type*} (A : I → SubBimodule N P N)
    (hbase : ∀ T : SubBimodule N P N, T.1 = 1 → IsSimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2 →
      ∃ i, Nonempty (↥T.2 ≃ₗ[↥P ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A i).2))
    (hstep : ∀ (i : I) (T : SubBimodule N P N), IsSimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2 →
      (∃ f : bimodTensor (A i).obj (inclusionBimodule N).toModuleCat ⟶ T.obj, f ≠ 0) →
      ∃ i', Nonempty (↥T.2 ≃ₗ[↥P ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A i').2))
    (T : SubBimodule N P N) (hT : IsSimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2) :
    ∃ i, Nonempty (↥T.2 ≃ₗ[↥P ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A i).2) := by
  refine SubBimodule.forall_of_closed hss
    (fun T => ∃ i, Nonempty (↥T.2 ≃ₗ[↥P ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A i).2)) hbase ?_ T hT
  rintro T T' - ⟨i, ⟨g⟩⟩ hT' ⟨f, hf⟩
  let φ : (A i).obj ⟶ T.obj := ModuleCat.ofHom g.symm.toLinearMap
  let ψ : T.obj ⟶ (A i).obj := ModuleCat.ofHom g.toLinearMap
  have hψφ : ψ ≫ φ = 𝟙 T.obj := by
    ext x
    exact g.symm_apply_apply x
  refine hstep i T' hT' ⟨bimodTensor.map φ (𝟙 (inclusionBimodule N).toModuleCat) ≫ f,
    fun h0 => hf ?_⟩
  have h1 : bimodTensor.map ψ (𝟙 (inclusionBimodule N).toModuleCat) ≫
      bimodTensor.map φ (𝟙 (inclusionBimodule N).toModuleCat) = 𝟙 _ := by
    rw [bimodTensor.map_comp, Category.comp_id, hψφ, bimodTensor.map_id]
  rw [← Category.id_comp f, ← h1, Category.assoc, h0, Limits.comp_zero]

section Count

variable {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
  (hPN : IsSchurSemisimple N P N) (hPM : IsSchurSemisimple N P ⊤)

include hEN hEl hEr hb hbs hPM in
/-- A simple sub-bimodule `R` over `P` and `M` that is joined to the sub-bimodule `T` over `P`
and `N` is isomorphic to one of the simple summands of `T ⊗_N M`. -/
theorem SubBimodule.exists_linearEquiv_of_edges_ne_zero (T : SubBimodule N P N) {m : ℕ}
    (S : Fin m → SubBimodule N P ⊤)
    (e : (bimodTensor T.obj (topRightBimod N) : Type u)
      ≃ₗ[↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] Π₀ i, ((S i).obj : Type u))
    (hS : ∀ i, IsSimpleModule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (S i).2)
    (R : SubBimodule N P ⊤)
    (hR : IsSimpleModule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) R.2)
    (h : Label.edges (Sum.inr R) (Sum.inl T) ≠ 0) :
    ∃ i, Nonempty (↥R.2 ≃ₗ[↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] ↥(S i).2) := by
  rw [← finrank_hom_induce hEN hEl hEr b bs hb hbs,
    (ModuleCat.homLinearEquiv (S := ℂ)).finrank_eq] at h
  have hcount := Canon.finrank_linearMap_of_simple_decomposition' (K := ℂ)
    (R := ↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
    (W := (bimodTensor T.obj (topRightBimod N) : Type u)) (S := fun i => ((S i).obj : Type u))
    (T := ↥R.2) e hS ((hPM R.1.natPred).2.2 R.2 hR)
  have h2 : Nat.card {i // Nonempty (((S i).obj : Type u)
      ≃ₗ[↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] ↥R.2)} ≠ 0 := by
    rw [← hcount]
    exact h
  obtain ⟨⟨i, ⟨g⟩⟩⟩ := (Nat.card_pos_iff.1 (Nat.pos_of_ne_zero h2)).1
  exact ⟨i, ⟨g.symm⟩⟩

include hEN hEl hEr hb hbs hPN hPM in
/-- **The simple sub-bimodules over `P` and `M` have finitely many classes.** If finitely many
sub-bimodules `A i` over `P` and `N` contain every simple sub-bimodule over `P` and `N` up to
isomorphism, there are finitely many simple sub-bimodules `R j` over `P` and `M`, no two of them
isomorphic, such that every simple sub-bimodule over `P` and `M` is isomorphic to one of
them: the simple summands of the bimodules `A i ⊗_N M`. -/
theorem SubBimodule.exists_fin_representatives {I : Type*} [Finite I]
    (A : I → SubBimodule N P N)
    (hcov : ∀ T : SubBimodule N P N, IsSimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2 →
      ∃ i, Nonempty (↥T.2 ≃ₗ[↥P ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A i).2)) :
    ∃ (m : ℕ) (R : Fin m → SubBimodule N P ⊤),
      (∀ j, IsSimpleModule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (R j).2) ∧
      (∀ j j', Nonempty (↥(R j).2 ≃ₗ[↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] ↥(R j').2) →
        j = j') ∧
      ∀ R' : SubBimodule N P ⊤, IsSimpleModule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) R'.2 →
        ∃ j, Nonempty (↥R'.2 ≃ₗ[↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] ↥(R j).2) := by
  have hdec : ∀ i, ∃ (m : ℕ) (S : Fin m → SubBimodule N P ⊤)
      (_ : (bimodTensor (A i).obj (topRightBimod N) : Type u)
        ≃ₗ[↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] Π₀ l, ((S l).obj : Type u)),
      ∀ l, IsSimpleModule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (S l).2 := fun i => by
    have := (hPN (A i).1.natPred).1
    have := (hPM ((A i).1.natPred + 1)).1
    have := (hPM ((A i).1.natPred + 1)).2.1
    exact (A i).exists_simple_decomposition_induce
  choose m S e hS using hdec
  let r : Setoid (Σ i, Fin (m i)) :=
    { r := fun l l' => Nonempty (↥(S l.1 l.2).2
        ≃ₗ[↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] ↥(S l'.1 l'.2).2)
      iseqv := ⟨fun _ => ⟨LinearEquiv.refl _ _⟩, fun ⟨g⟩ => ⟨g.symm⟩,
        fun ⟨g⟩ ⟨g'⟩ => ⟨g.trans g'⟩⟩ }
  obtain ⟨n, c, hc1, hc2⟩ := Canon.exists_fin_representatives r
  refine ⟨n, fun j => S (c j).1 (c j).2, fun j => hS _ _, hc1, fun R' hR' => ?_⟩
  obtain ⟨T, hT, hne⟩ := SubBimodule.exists_edges_ne_zero hPN R' hR'
  obtain ⟨i, hi⟩ := hcov T hT
  have hne' : Label.edges (Sum.inr R') (Sum.inl (A i)) ≠ 0 := by
    rw [Label.edges_comm, ← Label.edges_congr (L := Sum.inl T) (L' := Sum.inl (A i)) hi,
      Label.edges_comm]
    exact hne
  obtain ⟨l, ⟨g⟩⟩ := SubBimodule.exists_linearEquiv_of_edges_ne_zero hEN hEl hEr b bs hb hbs hPM
    (A i) (S i) (e i) (hS i) R' hR' hne'
  obtain ⟨j, ⟨g'⟩⟩ := hc2 ⟨i, l⟩
  exact ⟨j, ⟨g.trans g'⟩⟩

include hEN hEl hEr hb hbs hPN hPM in
/-- **The Gram matrix of the multiplicities.** Let `A i` be finitely many simple sub-bimodules
over `P` and `N`, no two of them isomorphic, containing every simple sub-bimodule over `P` and
`N` up to isomorphism, and let `R j` be such a family over `P` and `M`. Then the dimension of
the space of maps of bimodules from `A i ⊗_N M` to `A i'` is the sum over `j` of the products of
the numbers of edges from `R j` to `A i` and to `A i'`. -/
theorem finrank_hom_tensor_inclusionBimodule_eq_sum_edges {I J : Type*} [Fintype I] [Fintype J]
    (A : I → SubBimodule N P N)
    (hA : ∀ i, IsSimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) (A i).2)
    (hAinj : ∀ i i', Nonempty (↥(A i).2 ≃ₗ[↥P ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A i').2) → i = i')
    (hAcov : ∀ T : SubBimodule N P N, IsSimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2 →
      ∃ i, Nonempty (↥T.2 ≃ₗ[↥P ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A i).2))
    (R : J → SubBimodule N P ⊤)
    (hR : ∀ j, IsSimpleModule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (R j).2)
    (hRinj : ∀ j j', Nonempty (↥(R j).2 ≃ₗ[↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] ↥(R j').2) →
      j = j')
    (hRcov : ∀ R' : SubBimodule N P ⊤,
      IsSimpleModule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) R'.2 →
      ∃ j, Nonempty (↥R'.2 ≃ₗ[↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] ↥(R j).2))
    (i i' : I) :
    Module.finrank ℂ (bimodTensor (A i).obj (inclusionBimodule N).toModuleCat ⟶ (A i').obj) =
      ∑ j, Label.edges (Sum.inr (R j)) (Sum.inl (A i)) *
        Label.edges (Sum.inr (R j)) (Sum.inl (A i')) := by
  -- the graph of all simple sub-bimodules, labelled by the two families
  let X : I ⊕ J → Label N P := Sum.elim (fun i => Sum.inl (A i)) (fun j => Sum.inr (R j))
  let Γ : PointedGraph (I ⊕ J) :=
    { adj := fun x y => (X x).edges (X y)
      adj_comm := fun x y => Label.edges_comm _ _
      base := Sum.inl i }
  have hX : IsLabelling N P Γ X := by
    refine ⟨?_, ?_, ?_, fun _ _ => rfl⟩
    · rintro (i | j)
      · exact hA i
      · exact hR j
    · rintro (i | j) (i' | j') h
      · exact congrArg Sum.inl (hAinj i i' h)
      · exact h.elim
      · exact h.elim
      · exact congrArg Sum.inr (hRinj j j' h)
    · rintro (T | R') hL
      · obtain ⟨i, hi⟩ := hAcov T hL
        exact ⟨Sum.inl i, hi⟩
      · obtain ⟨j, hj⟩ := hRcov R' hL
        exact ⟨Sum.inr j, hj⟩
  rw [finrank_hom_tensor_inclusionBimodule hEN hEl hEr b bs hb hbs hPN hPM hX
    (v := Sum.inl i) (v' := Sum.inl i') rfl rfl, Fintype.sum_sum_type]
  have h0 : ∀ x : I, Γ.adj (Sum.inl i) (Sum.inl x) * Γ.adj (Sum.inl i') (Sum.inl x) = 0 :=
    fun x => Nat.zero_mul _
  rw [Finset.sum_congr rfl fun x _ => h0 x, Finset.sum_const_zero, zero_add]
  rfl

include hEN hEl hEr hb hbs hPN hPM in
/-- **Recognising a graph of bimodules.** Let `Γ` be a pointed graph on a finite vertex type
whose vertices have two colours, each edge joining vertices of different colours, and let `A v`
be simple sub-bimodules over `P` and `N`, one for each vertex `v` of the first colour, such that

* no two of them are isomorphic;
* every simple sub-bimodule of `M` itself is isomorphic to some `A v`, and so is every simple
  sub-bimodule that receives a non-zero map of bimodules from some `A v ⊗_N M`;
* the dimension of the space of maps of bimodules from `A v ⊗_N M` to `A v'` is the number of
  paths of length two from `v` to `v'` in `Γ`;
* these numbers determine `Γ`: a matrix `e` of natural numbers without zero rows, with columns
  indexed by the vertices of the first colour and with `∑ j, e j v * e j v'` equal to the number
  of paths of length two from `v` to `v'`, is the matrix of the numbers of edges of `Γ` from the
  vertices of the second colour, for a numbering of these by the rows.

Then the simple sub-bimodules over `P` and `N` and over `P` and `M` of the tensor powers label
the graph `Γ`, the vertices `v` of the first colour being labelled by the bimodules `A v`. -/
theorem exists_isLabelling_of_even {V : Type*} [Fintype V] (Γ : PointedGraph V) (ev : V → Prop)
    (A : {v // ev v} → SubBimodule N P N)
    (hA : ∀ v, IsSimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) (A v).2)
    (hAinj : ∀ v v', Nonempty (↥(A v).2 ≃ₗ[↥P ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A v').2) → v = v')
    (hbase : ∀ T : SubBimodule N P N, T.1 = 1 → IsSimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2 →
      ∃ v, Nonempty (↥T.2 ≃ₗ[↥P ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A v).2))
    (hstep : ∀ (v : {v // ev v}) (T : SubBimodule N P N),
      IsSimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2 →
      (∃ f : bimodTensor (A v).obj (inclusionBimodule N).toModuleCat ⟶ T.obj, f ≠ 0) →
      ∃ v', Nonempty (↥T.2 ≃ₗ[↥P ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A v').2))
    (hgram : ∀ v v' : {v // ev v},
      Module.finrank ℂ (bimodTensor (A v).obj (inclusionBimodule N).toModuleCat ⟶ (A v').obj) =
        ∑ w, Γ.adj v w * Γ.adj v' w)
    (hbip : ∀ v w, Γ.adj v w ≠ 0 → (ev v ↔ ¬ ev w))
    (hrigid : ∀ (m : ℕ) (e : Fin m → {v // ev v} → ℕ), (∀ j, ∃ v, e j v ≠ 0) →
      (∀ v v', ∑ j, e j v * e j v' = ∑ w, Γ.adj v w * Γ.adj v' w) →
      ∃ σ : Fin m ≃ {w // ¬ ev w}, ∀ j v, e j v = Γ.adj (σ j) v) :
    ∃ X : V → Label N P, IsLabelling N P Γ X ∧ ∀ v : {v // ev v}, X v = Sum.inl (A v) := by
  classical
  have hss : ∀ k, IsSemisimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k) :=
    fun k => (hPN k).1
  have hcov := SubBimodule.exists_linearEquiv_of_closed hss A hbase hstep
  obtain ⟨m, R, hR, hRinj, hRcov⟩ :=
    SubBimodule.exists_fin_representatives hEN hEl hEr b bs hb hbs hPN hPM A hcov
  -- the numbers of edges between the two families
  let e : Fin m → {v // ev v} → ℕ := fun j v =>
    Label.edges (Sum.inr (R j)) (Sum.inl (A v))
  have hrow : ∀ j, ∃ v, e j v ≠ 0 := fun j => by
    obtain ⟨T, hT, hne⟩ := SubBimodule.exists_edges_ne_zero hPN (R j) (hR j)
    obtain ⟨v, hv⟩ := hcov T hT
    refine ⟨v, ?_⟩
    show Label.edges (Sum.inr (R j)) (Sum.inl (A v)) ≠ 0
    rw [Label.edges_comm, ← Label.edges_congr (L := Sum.inl T) (L' := Sum.inl (A v)) hv,
      Label.edges_comm]
    exact hne
  have hgram' : ∀ v v', ∑ j, e j v * e j v' = ∑ w, Γ.adj v w * Γ.adj v' w := fun v v' => by
    rw [← hgram v v', finrank_hom_tensor_inclusionBimodule_eq_sum_edges hEN hEl hEr b bs hb hbs
      hPN hPM A hA hAinj hcov R hR hRinj hRcov v v']
  obtain ⟨σ, hσ⟩ := hrigid m e hrow hgram'
  let X : V → Label N P := fun v =>
    if h : ev v then Sum.inl (A ⟨v, h⟩) else Sum.inr (R (σ.symm ⟨v, h⟩))
  have hXe : ∀ v : {v // ev v}, X v = Sum.inl (A v) := fun v => dif_pos v.2
  have hXo : ∀ w : {w // ¬ ev w}, X w = Sum.inr (R (σ.symm w)) := fun w => dif_neg w.2
  refine ⟨X, ⟨?_, ?_, ?_, ?_⟩, hXe⟩
  · intro v
    by_cases h : ev v
    · rw [hXe ⟨v, h⟩]
      exact hA _
    · rw [hXo ⟨v, h⟩]
      exact hR _
  · intro v w hvw
    by_cases h : ev v <;> by_cases h' : ev w
    · rw [hXe ⟨v, h⟩, hXe ⟨w, h'⟩] at hvw
      exact congrArg Subtype.val (hAinj _ _ hvw)
    · rw [hXe ⟨v, h⟩, hXo ⟨w, h'⟩] at hvw
      exact hvw.elim
    · rw [hXo ⟨v, h⟩, hXe ⟨w, h'⟩] at hvw
      exact hvw.elim
    · rw [hXo ⟨v, h⟩, hXo ⟨w, h'⟩] at hvw
      exact congrArg Subtype.val (σ.symm.injective (hRinj _ _ hvw))
  · rintro (T | R') hL
    · obtain ⟨v, hv⟩ := hcov T hL
      refine ⟨v, ?_⟩
      rw [hXe v]
      exact hv
    · obtain ⟨j, hj⟩ := hRcov R' hL
      refine ⟨σ j, ?_⟩
      rw [hXo (σ j), Equiv.symm_apply_apply]
      exact hj
  · intro v w
    by_cases h : ev v <;> by_cases h' : ev w
    · rw [hXe ⟨v, h⟩, hXe ⟨w, h'⟩]
      by_contra hne
      exact (hbip v w hne).1 h h'
    · rw [hXe ⟨v, h⟩, hXo ⟨w, h'⟩, Γ.adj_comm v w]
      have h1 := hσ (σ.symm ⟨w, h'⟩) ⟨v, h⟩
      rw [Equiv.apply_symm_apply] at h1
      exact h1.symm
    · rw [hXo ⟨v, h⟩, hXe ⟨w, h'⟩]
      have h1 := hσ (σ.symm ⟨v, h⟩) ⟨w, h'⟩
      rw [Equiv.apply_symm_apply] at h1
      exact h1.symm
    · rw [hXo ⟨v, h⟩, hXo ⟨w, h'⟩]
      by_contra hne
      exact h ((hbip v w hne).2 h')

end Count

end Subfactor
