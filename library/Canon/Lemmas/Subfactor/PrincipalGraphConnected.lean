import Canon.Lemmas.Subfactor.LabelExhaustion
import Canon.Lemmas.Subfactor.PrincipalGraphUnique
import Canon.Lemmas.Subfactor.UnitBimodule
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The principal graph is connected

Let `N` be a subalgebra of a complex algebra `M` with a map `E : M → N` of bimodules and a finite
dual basis, and let the tensor powers of `M` over `N` be semisimple with scalar endomorphisms.
In the graph of a labelling by the irreducible `N`-`N` and `N`-`M` sub-bimodules of the tensor
powers every vertex is joined to the base vertex by a chain of edges.

The irreducible `N`-`N` sub-bimodules are exhausted level by level
(`Subfactor.SubBimodule.forall_of_closed`); at the first level the expectation gives the edge to
the base, and a step of the exhaustion gives two edges at a common `N`-`M` bimodule by Frobenius
reciprocity.

* `Subfactor.IsPrincipalGraph.connected`: connectedness.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra

universe u v

namespace Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

open TensorPowerSucc

section Edges

variable {P : Subalgebra ℂ M} (hPN : IsSchurSemisimple N P N)

include hPN in
/-- A non-zero map of bimodules from the restriction of `R` to a simple `T` makes the two labels
adjacent: the dimension of the maps counts the summands of `R` isomorphic to `T`. -/
theorem edges_ne_zero_of_hom (R : SubBimodule N P ⊤) (T : SubBimodule N P N)
    (hT : IsSimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2)
    (f : ↥(restrictRight N P R.2) →ₗ[↥P ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥T.2) (hf : f ≠ 0) :
    Label.edges (Sum.inr R) (Sum.inl T) ≠ 0 := by
  classical
  have := (hPN R.1.natPred).1
  have := (hPN R.1.natPred).2.1
  obtain ⟨m, S, e, hS⟩ := exists_simple_decomposition_submodule (restrictRight N P R.2)
  obtain ⟨i, hi⟩ : ∃ i, (f.comp e.symm.toLinearMap).comp (DFinsupp.lsingle i) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hf (LinearMap.ext fun x => ?_)
    have h0 : f.comp e.symm.toLinearMap = 0 := DFinsupp.lhom_ext' fun i => by
      rw [hcon i, LinearMap.zero_comp]
    have h1 := LinearMap.congr_fun h0 (e x)
    simpa using h1
  have := hS i
  obtain ⟨φ, hφ⟩ : ∃ φ : ↥(S i) →ₗ[↥P ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥T.2, φ ≠ 0 := ⟨_, hi⟩
  have hbij : Function.Bijective φ := by
    constructor
    · have hker := LinearMap.ker_eq_bot'.1
        (((hS i).eq_bot_or_eq_top (LinearMap.ker φ)).resolve_right
          fun h => hφ (LinearMap.ker_eq_top.1 h))
      intro x y hxy
      have h1 : φ (x - y) + φ y = φ x :=
        (φ.map_add (x - y) y).symm.trans (congrArg φ (Subtype.ext (sub_add_cancel x.1 y.1)))
      rw [hxy] at h1
      exact sub_eq_zero.1 (hker _ (Subtype.ext (add_eq_right.1 (congrArg Subtype.val h1))))
    · exact LinearMap.range_eq_top.1 ((hT.eq_bot_or_eq_top (LinearMap.range φ)).resolve_left
        fun h => hφ (LinearMap.range_eq_bot.1 h))
  have hiso : Nonempty (↥(S i) ≃ₗ[↥P ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥T.2) := ⟨LinearEquiv.ofBijective φ hbij⟩
  show Module.finrank ℂ (↥(restrictRight N P R.2) →ₗ[↥P ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥T.2) ≠ 0
  rw [Canon.finrank_linearMap_of_simple_decomposition (K := ℂ) (R := ↥P ⊗[ℂ] (↥N)ᵐᵒᵖ)
    (W := ↥(restrictRight N P R.2)) (S := fun i => ↥(S i)) (T := ↥T.2) e hS
    ((hPN T.1.natPred).2.2 T.2 hT)]
  exact (Nat.card_pos_iff.2 ⟨⟨⟨i, hiso⟩⟩, inferInstance⟩).ne'

variable {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)

include hPN hEN hEl hEr hb hbs in
/-- A non-zero map of bimodules over `P` and `M` from `R` to `T ⊗_N M` makes the labels `R` and
`T` adjacent. -/
theorem edges_ne_zero_of_hom_induce (R : SubBimodule N P ⊤) (T : SubBimodule N P N)
    (hT : IsSimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2)
    (g : R.obj ⟶ bimodTensor T.obj (topRightBimod N)) (hg : g ≠ 0) :
    Label.edges (Sum.inr R) (Sum.inl T) ≠ 0 := by
  obtain ⟨e⟩ := nonempty_coinduceEquiv (P := P) hEN hEl hEr b bs hb hbs R.obj T.obj
  refine edges_ne_zero_of_hom hPN R T hT
    (((restrictRightHomEquiv R T).trans e).symm g) fun h0 => hg ?_
  rw [← LinearEquiv.apply_symm_apply ((restrictRightHomEquiv R T).trans e) g, h0, map_zero]

include hPN hEN hEl hEr hb hbs in
/-- A simple sub-bimodule `S` of `T ⊗_N M` on which a map to `T' ⊗_N M` is not zero gives, in
the tensor power, a bimodule over `P` and `M` adjacent to `T'`. -/
theorem edges_ne_zero_map_induceHom (T T' : SubBimodule N P N)
    [IsSemisimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N T.1.natPred)]
    (hT' : IsSimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) T'.2)
    (S : Submodule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (bimodTensor T.obj (topRightBimod N) : Type u))
    (g : (bimodTensor T.obj (topRightBimod N) : Type u) →ₗ[↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ]
      (bimodTensor T'.obj (topRightBimod N) : Type u))
    (hg : g.comp S.subtype ≠ 0) :
    Label.edges (Sum.inr ⟨(T.1.natPred + 1).succPNat, S.map T.induceHom.hom⟩) (Sum.inl T') ≠ 0 := by
  refine edges_ne_zero_of_hom_induce hPN hEN hEl hEr b bs hb hbs
    ⟨(T.1.natPred + 1).succPNat, S.map T.induceHom.hom⟩ T' hT'
    (ModuleCat.ofHom ((g.comp S.subtype).comp
      (Submodule.equivMapOfInjective _ T.induceHom_injective S).symm.toLinearMap))
    fun h0 => hg (LinearMap.ext fun x => ?_)
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h0)
    (Submodule.equivMapOfInjective _ T.induceHom_injective S x)
  exact (congrArg (fun y : ↥S => g y.1)
    ((Submodule.equivMapOfInjective _ T.induceHom_injective S).symm_apply_apply x)).symm.trans h1

variable (hPM : IsSchurSemisimple N P ⊤)

include hPN hPM hEN hEl hEr hb hbs in
/-- If a simple `T'` receives a non-zero map from `T ⊗_N M` then `T` and `T'` have a common
neighbour: a simple bimodule `R` over `P` and `M` adjacent to both. -/
theorem exists_common_edge (T T' : SubBimodule N P N)
    (hT : IsSimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2) (hT' : IsSimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) T'.2)
    (f : bimodTensor T.obj (inclusionBimodule N).toModuleCat ⟶ T'.obj) (hf : f ≠ 0) :
    ∃ R : SubBimodule N P ⊤, IsSimpleModule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) R.2 ∧
      Label.edges (Sum.inr R) (Sum.inl T) ≠ 0 ∧ Label.edges (Sum.inr R) (Sum.inl T') ≠ 0 := by
  have := (hPN T.1.natPred).1
  have := (hPM (T.1.natPred + 1)).1
  have := (hPM (T.1.natPred + 1)).2.1
  have hmod : IsSemisimpleModule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      ↑(bimod N P ⊤ (T.1.natPred + 1)) := (hPM (T.1.natPred + 1)).1
  have : IsSemisimpleModule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      ↑(bimodTensor T.obj (topRightBimod N)) :=
    IsSemisimpleModule.of_injective _ T.induceHom_injective
  obtain ⟨frob⟩ := nonempty_frobeniusEquiv (P := P) hEN hEl hEr b bs hb hbs
    (bimodTensor T.obj (topRightBimod N)) T'.obj
  let i : bimodTensor T.obj (inclusionBimodule N).toModuleCat ≅
      bimodTensor (bimodTensor T.obj (topRightBimod N)) (topLeftBimod N) :=
    bimodTensor.mapIso (Iso.refl T.obj) (topRightTensorTopLeftIso N).symm ≪≫
      (bimodTensor.assocIso T.obj (topRightBimod N) (topLeftBimod N)).symm
  let g := frob (i.inv ≫ f)
  have hg : g ≠ 0 := by
    intro h0
    apply hf
    have h1 : i.inv ≫ f = 0 := frob.injective (h0.trans (map_zero frob).symm)
    rw [← cancel_epi i.inv, h1, Limits.comp_zero]
  obtain ⟨S, hS, hgS⟩ : ∃ S : Submodule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (bimodTensor T.obj (topRightBimod N) : Type u),
      IsSimpleModule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) S ∧ g.hom.comp S.subtype ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hg (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    have hle : (⊤ : Submodule _ _) ≤ LinearMap.ker g.hom := by
      rw [← IsSemisimpleModule.sSup_simples_eq_top (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
        (bimodTensor T.obj (topRightBimod N) : Type u)]
      exact sSup_le fun S hS y hy => LinearMap.congr_fun (hcon S hS) ⟨y, hy⟩
    exact hle (Submodule.mem_top (x := x))
  refine ⟨⟨(T.1.natPred + 1).succPNat, S.map T.induceHom.hom⟩,
    IsSimpleModule.congr (Submodule.equivMapOfInjective _ T.induceHom_injective S).symm,
    edges_ne_zero_map_induceHom hPN hEN hEl hEr b bs hb hbs T T hT S LinearMap.id ?_,
    edges_ne_zero_map_induceHom hPN hEN hEl hEr b bs hb hbs T T' hT' S g.hom hgS⟩
  intro h0
  have := IsSimpleModule.nontrivial (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) ↥S
  obtain ⟨x, hx⟩ := exists_ne (0 : ↥S)
  exact hx (Subtype.ext (LinearMap.congr_fun h0 x))

omit hPN hPM in
/-- A simple sub-bimodule over `P` and `N` of a tensor power that is semisimple over `P` and `M`
receives a non-zero map from a simple sub-bimodule over `P` and `M` of the same power. -/
theorem exists_hom_from_top_simple (hPN : IsSchurSemisimple N P N)
    (hPM : IsSchurSemisimple N P ⊤) (T : SubBimodule N P N)
    (hT : IsSimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2) :
    ∃ S : Submodule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPower N T.1),
      IsSimpleModule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) S ∧
        Label.edges (Sum.inr ⟨T.1, S⟩) (Sum.inl T) ≠ 0 := by
  obtain ⟨k, U⟩ := T
  have : IsSemisimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N k) := (hPN k.natPred).1
  have : IsSemisimpleModule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPower N k) :=
    (hPM k.natPred).1
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property (R := ↥P ⊗[ℂ] (↥N)ᵐᵒᵖ)
    (M := TensorPower N k) (N := ↥U) (P := ↥U) U.subtype U.injective_subtype LinearMap.id
  obtain ⟨S, hS, hrS⟩ : ∃ S : Submodule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPower N k),
      IsSimpleModule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) S ∧
        r.comp (restrictRight N P S).subtype ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ x : TensorPower N k, r x = 0 := by
      intro x
      have hx : x ∈ sSup {S : Submodule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPower N k) |
          IsSimpleModule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) S} := by
        rw [IsSemisimpleModule.sSup_simples_eq_top]
        exact Submodule.mem_top
      rw [sSup_eq_iSup'] at hx
      induction hx using Submodule.iSup_induction' with
      | mem S y hy => exact LinearMap.congr_fun (hcon S.1 S.2) ⟨y, hy⟩
      | zero => exact map_zero r
      | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    have := IsSimpleModule.nontrivial (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) ↥U
    obtain ⟨x, hx⟩ := exists_ne (0 : ↥U)
    exact hx ((LinearMap.congr_fun hr x).symm.trans (hall x))
  exact ⟨S, hS, edges_ne_zero_of_hom hPN ⟨k, S⟩ ⟨k, U⟩ hT _ hrS⟩

end Edges

section Connected

variable {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
  (hNN : IsSchurSemisimple N N N) (hNT : IsSchurSemisimple N N ⊤)

omit hEN hEl hEr hb hbs in
/-- The expectation, as a map of `N`-`N` bimodules on `M` seen as a tensor power. -/
theorem exists_expectation_map {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
    (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n) :
    ∃ f : TensorPowerSucc N 0 →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(unitSubBimodule N N N).2,
      ∀ x, zeroEquiv N (f x).1 = E (zeroEquiv N x) := by
  refine ⟨linearMapOfTmul (A := ↥N) (B := (↥N)ᵐᵒᵖ)
    (AddMonoidHom.mk' (fun x => (⟨(zeroEquiv N).symm (E (zeroEquiv N x)),
      (mem_span_mk_one_iff N N _).2 (by rw [LinearEquiv.apply_symm_apply]; exact hEN _)⟩ :
        ↥(unitSubBimodule N N N).2))
      (fun x y => Subtype.ext (by
        show (zeroEquiv N).symm (E (zeroEquiv N (x + y))) =
          (zeroEquiv N).symm (E (zeroEquiv N x)) + (zeroEquiv N).symm (E (zeroEquiv N y))
        rw [map_add, map_add, map_add])))
    (fun a q x => Subtype.ext ((zeroEquiv N).injective ?_)),
    fun x => (zeroEquiv N).apply_symm_apply _⟩
  show zeroEquiv N ((zeroEquiv N).symm
      (E (zeroEquiv N (((a : M) ⊗ₜ[ℂ] op ((unop q : N) : M)) • x)))) =
    zeroEquiv N (((a : M) ⊗ₜ[ℂ] op ((unop q : N) : M)) • (zeroEquiv N).symm (E (zeroEquiv N x)))
  rw [LinearEquiv.apply_symm_apply, zeroEquiv_tmul_smul, zeroEquiv_tmul_smul,
    LinearEquiv.apply_symm_apply, hEr _ (unop q).2, hEl _ a.2]

include hEN hEl hEr hbs hNN in
/-- Every irreducible `N`-`M` sub-bimodule of `M` is joined to the unit bimodule `N`, by the
expectation. -/
theorem edges_unitSubBimodule_ne_zero
    (hunit : IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (unitSubBimodule N N N).2)
    (S : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N 0))
    (hS : IsSimpleModule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) S) :
    Label.edges (Sum.inr ⟨1, S⟩) (Sum.inl (unitSubBimodule N N N) : Label N N) ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_expectation_map hEN hEl hEr
  refine edges_ne_zero_of_hom hNN ⟨1, S⟩ (unitSubBimodule N N N) hunit
    (f.comp (restrictRight N N (k := 1) S).subtype) fun h0 => ?_
  have := IsSimpleModule.nontrivial (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) ↥S
  obtain ⟨x, hx⟩ := exists_ne (0 : ↥S)
  refine hx (Subtype.ext ((zeroEquiv N).injective ?_))
  rw [Submodule.coe_zero, map_zero, ← hbs (zeroEquiv N x.1)]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hy : ((1 : M) ⊗ₜ[ℂ] op (b j)) • x.1 ∈ S :=
    S.smul_mem ((1 : N) ⊗ₜ[ℂ] op (⟨b j, Algebra.mem_top⟩ : (⊤ : Subalgebra ℂ M))) x.2
  have h1 := hf (((1 : M) ⊗ₜ[ℂ] op (b j)) • x.1)
  have h2 : f (((1 : M) ⊗ₜ[ℂ] op (b j)) • x.1) = 0 := LinearMap.congr_fun h0 ⟨_, hy⟩
  rw [h2, Submodule.coe_zero] at h1
  have h3 := h1.symm.trans (map_zero (zeroEquiv N))
  rw [zeroEquiv_tmul_smul, one_mul] at h3
  rw [h3, zero_mul]

variable {V : Type v} {Γ : PointedGraph V}

include hEN hEl hEr hb hbs hNN hNT in
/-- **The principal graph is connected.** -/
theorem IsPrincipalGraph.connected (hΓ : IsPrincipalGraph N Γ) :
    (SimpleGraph.fromRel fun v w => Γ.adj v w ≠ 0).Connected := by
  obtain ⟨-, X, hX, hbase⟩ := hΓ
  obtain ⟨hirr, hinj, hsurj, hadj⟩ := hX
  set G := SimpleGraph.fromRel fun v w => Γ.adj v w ≠ 0
  have hedge : ∀ {L L' : Label N N} {v w : V}, L.Iso (X v) → L'.Iso (X w) → L.edges L' ≠ 0 →
      G.Reachable v w := by
    intro L L' v w hv hw h
    by_cases hvw : v = w
    · rw [hvw]
    refine SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hvw, .inl ?_⟩)
    rw [hadj v w]
    exact fun h0 => h ((((Label.edges_congr hv L').trans (Label.edges_comm _ _)).trans
      ((Label.edges_congr hw (X v)).trans (Label.edges_comm _ _))).trans h0)
  have hunit : IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (unitSubBimodule N N N).2 := by
    have h := hirr Γ.base
    rcases hb0 : X Γ.base with T | R <;> rw [hb0] at hbase h
    · obtain ⟨g⟩ := hbase
      have : IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2 := h
      exact g.symm.isSimpleModule_iff.2 this
    · exact hbase.elim
  have key : ∀ T : SubBimodule N N N, IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2 →
      ∀ v, Label.Iso (Sum.inl T : Label N N) (X v) → G.Reachable Γ.base v := by
    refine SubBimodule.forall_of_closed (fun k => (hNN k).1)
      (fun T => ∀ v, Label.Iso (Sum.inl T : Label N N) (X v) → G.Reachable Γ.base v)
      (fun T h1 hT v hv => ?_) (fun T T' hT ih hT' ⟨f, hf⟩ v hv => ?_)
    · obtain ⟨k, U⟩ := T
      subst h1
      obtain ⟨S, hS, h⟩ := exists_hom_from_top_simple hNN hNT ⟨1, U⟩ hT
      obtain ⟨w, hw⟩ := hsurj (Sum.inr ⟨1, S⟩) hS
      exact ((hedge hw (Label.iso_symm hbase)
        (edges_unitSubBimodule_ne_zero hEN hEl hEr b bs hbs hNN hunit S hS)).symm).trans
        (hedge hw hv h)
    · obtain ⟨R, hR, h, h'⟩ :=
        exists_common_edge hNN hEN hEl hEr b bs hb hbs hNT T T' hT hT' f hf
      obtain ⟨w, hw⟩ := hsurj (Sum.inr R) hR
      obtain ⟨u, hu⟩ := hsurj (Sum.inl T) hT
      exact ((ih u hu).trans (hedge hw hu h).symm).trans (hedge hw hv h')
  have hall : ∀ v, G.Reachable Γ.base v := by
    intro v
    rcases hv : X v with T | R
    · have h := hirr v
      rw [hv] at h
      exact key T h v (hv ▸ Label.iso_refl _)
    · have h := hirr v
      rw [hv] at h
      obtain ⟨T, hT, hne⟩ := SubBimodule.exists_edges_ne_zero hNN R h
      obtain ⟨u, hu⟩ := hsurj (Sum.inl T) hT
      exact (key T hT u hu).trans (hedge (hv ▸ Label.iso_refl _) hu hne).symm
  exact SimpleGraph.connected_iff_exists_forall_reachable G |>.2 ⟨Γ.base, hall⟩

end Connected

end Subfactor
