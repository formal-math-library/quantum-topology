import Canon.Lemmas.Subfactor.GapGrowth
import Canon.Lemmas.Subfactor.BimodulePowers
import Canon.Lemmas.Algebra.SimpleFamilyCount
import Canon.Lemmas.Subfactor.PrincipalGraphUnique
import Canon.Lemmas.PrincipalGraph.Walks

/-!
# The tensor powers and the walks in the principal graph

Let `X` label the vertices of a pointed graph `Γ` by the irreducible `N`-`N` and `N`-`M`
sub-bimodules of the tensor powers of `M` over `N`. Then the edges join labels of different
kinds, every vertex has finitely many neighbours, and the multiplicity of a label in a tensor
power is a number of walks from the base: the dimension of the space of central vectors of the
tensor power with `k + 1` factors is the number of closed walks of length `2 k + 2` at the base.

## Main results

* `Subfactor.TensorPowerSucc.adj_eq_zero_of_isLeft_eq`,
  `Subfactor.TensorPowerSucc.finite_neighbours`: bipartite and locally finite.
* `Subfactor.TensorPowerSucc.finrank_tensorPowerSucc_eq_walkCount`: the multiplicities.
* `Subfactor.TensorPowerSucc.finrank_central_eq_walkCount`: the central vectors.
-/

namespace Subfactor

open scoped TensorProduct
open MulOpposite

universe u v

variable {M : Type u} [Ring M] [Algebra ℂ M]

namespace TensorPowerSucc

variable {N : Subalgebra ℂ M} {V : Type v} {Γ : PointedGraph V} {X : V → Label N N}

/-- The edges of a labelled graph join labels of different kinds. -/
theorem adj_eq_zero_of_isLeft_eq (hL : IsLabelling N N Γ X) {v w : V}
    (h : (X v).isLeft = (X w).isLeft) : Γ.adj v w = 0 := by
  rw [hL.2.2.2 v w]
  rcases hv : X v with T | S <;> rcases hw : X w with T' | S'
  · rfl
  · rw [hv, hw] at h; simp at h
  · rw [hv, hw] at h; simp at h
  · rfl

variable (N) in
/-- The bimodule `N` inside `M`, as a sub-bimodule of the tensor power with one factor. -/
noncomputable abbrev unitSub : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 0) :=
  Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {TensorPowerSucc.mk N 0 1}

/-- The label of the base is an `N`-`N` bimodule isomorphic to `N`. -/
theorem exists_base_label (hbase : (X Γ.base).Iso (Sum.inl (unitSubBimodule N N N))) :
    ∃ T : SubBimodule N N N, X Γ.base = Sum.inl T ∧
      Nonempty (↥T.2 ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(unitSub N)) := by
  rcases hX : X Γ.base with T | S
  · rw [hX] at hbase
    exact ⟨T, rfl, hbase⟩
  · rw [hX] at hbase
    exact hbase.elim

set_option maxSynthPendingDepth 2

/-- Counting maps between two semisimple `N`-`Q` bimodules by a family of pairwise different
simple bimodules with scalar endomorphisms that contains all constituents of the first: the
products of the multiplicities add up to the dimension of the space of maps. -/
private theorem finrank_eq_finsum_mul {R : Type*} [Ring R] [Algebra ℂ R]
    {W W' : Type u} [AddCommGroup W] [Module R W] [Module ℂ W] [IsScalarTower ℂ R W]
    [AddCommGroup W'] [Module R W'] [Module ℂ W'] [IsScalarTower ℂ R W']
    {n : ℕ} {S : Fin n → Type u}
    [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] [∀ i, Module ℂ (S i)]
    [∀ i, IsScalarTower ℂ R (S i)] (e : W ≃ₗ[R] Π₀ i, S i) (hS : ∀ i, IsSimpleModule R (S i))
    {n' : ℕ} {S' : Fin n' → Type u} [∀ i, AddCommGroup (S' i)] [∀ i, Module R (S' i)]
    [∀ i, Module ℂ (S' i)] [∀ i, IsScalarTower ℂ R (S' i)] (e' : W' ≃ₗ[R] Π₀ i, S' i)
    (hS' : ∀ i, IsSimpleModule R (S' i))
    {J : Type*} (L : J → Type u) [∀ j, AddCommGroup (L j)] [∀ j, Module R (L j)]
    [∀ j, Module ℂ (L j)] [∀ j, IsScalarTower ℂ R (L j)] (hL : ∀ j, IsSimpleModule R (L j))
    (hschur : ∀ j, ∀ f : L j →ₗ[R] L j, ∃ c : ℂ, f = c • LinearMap.id)
    (hinj : ∀ j j', Nonempty (L j ≃ₗ[R] L j') → j = j')
    (hcover : ∀ i, ∃ j, Nonempty (S i ≃ₗ[R] L j)) :
    (Function.support fun j => Module.finrank ℂ (L j →ₗ[R] W)).Finite ∧
      Module.finrank ℂ (W →ₗ[R] W') =
        ∑ᶠ j, Module.finrank ℂ (L j →ₗ[R] W) * Module.finrank ℂ (L j →ₗ[R] W') := by
  classical
  choose c hc using hcover
  have hsupp : ∀ j, Module.finrank ℂ (L j →ₗ[R] W) ≠ 0 → j ∈ Finset.univ.image c := by
    intro j hj
    have := hL j
    rw [Canon.finrank_linearMap_of_simple_decomposition' e hS (hschur j)] at hj
    obtain ⟨⟨i, ⟨g⟩⟩⟩ := (Nat.card_ne_zero.1 hj).1
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hinj _ _ ⟨(hc i).some.symm.trans g⟩⟩
  refine ⟨(Finset.univ.image c).finite_toSet.subset hsupp, ?_⟩
  rw [Canon.finrank_linearMap_eq_sum_of_simple_decomposition (K := ℂ) e hS e' hS'
    (fun j : {j // j ∈ Finset.univ.image c} => L j.1) (fun j => hL _) (fun j => hschur _)
    (fun j j' h => Subtype.ext (hinj _ _ h))
    (fun i => ⟨⟨c i, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩, hc i⟩),
    Finset.sum_coe_sort (Finset.univ.image c)
      (fun j => Module.finrank ℂ (L j →ₗ[R] W) * Module.finrank ℂ (L j →ₗ[R] W'))]
  exact (finsum_eq_sum_of_support_subset _ fun j hj => hsupp j (left_ne_zero_of_mul hj)).symm

/-- The map of bimodules `N → M ⊗_N ⋯ ⊗_N M` given by a central vector `t`: `n ↦ n t`. -/
noncomputable def centralHom (k : ℕ) (t : central N k) :
    ↥(unitSub N) →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ]
      ↥(⊤ : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k)) :=
  linearMapOfTmul (AddMonoidHom.mk'
    (fun z : ↥(unitSub N) =>
      (⟨lmul N k (zeroEquiv N (z : TensorPowerSucc N 0)) t, trivial⟩ :
        ↥(⊤ : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k))))
    fun z z' => Subtype.ext (by
      show lmul N k (zeroEquiv N ((z : TensorPowerSucc N 0) + (z' : TensorPowerSucc N 0))) t.1 = _
      rw [map_add, map_add, LinearMap.add_apply]
      rfl))
    (fun a c z => Subtype.ext (by
      obtain ⟨c, rfl⟩ := MulOpposite.op_surjective c
      show lmul N k (zeroEquiv N ((a ⊗ₜ[ℂ] op c : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • (z : TensorPowerSucc N 0)))
          t.1 = (a ⊗ₜ[ℂ] op c : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • lmul N k (zeroEquiv N z.1) t.1
      have hz : zeroEquiv N (z : TensorPowerSucc N 0) ∈ N := (mem_span_mk_one_iff N N z.1).1 z.2
      have hc : lmul N k (c : M) t.1 = rmul N k (c : M) t.1 := by
        rw [lmul_apply, rmul_apply]
        exact t.2 c
      have hmul : ∀ (x y : M) (u : TensorPowerSucc N k),
          lmul N k (x * y) u = lmul N k x (lmul N k y u) := fun x y u => by
        simp only [lmul_apply]
        rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul]
        simp
      rw [sub_tmul_smul, sub_tmul_smul, rmul_apply N 0, lmul_apply N 0, zeroEquiv_tmul_smul,
        zeroEquiv_tmul_smul]
      simp only [one_mul, mul_one]
      rw [hmul, hmul, hc, lmul_rmul_comm]))

/-- The central vectors are the maps of bimodules out of `N`. -/
noncomputable def centralHomEquiv (N : Subalgebra ℂ M) (k : ℕ) :
    (↥(unitSub N) →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ]
      ↥(⊤ : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k))) ≃ₗ[ℂ] central N k where
  toFun f := ⟨(f ⟨TensorPowerSucc.mk N 0 1, Submodule.mem_span_singleton_self _⟩).1, fun n => by
    set o : ↥(unitSub N) :=
      ⟨TensorPowerSucc.mk N 0 1, Submodule.mem_span_singleton_self _⟩ with ho
    have h : ((n ⊗ₜ[ℂ] op (1 : ↥N) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • o) =
        ((1 : ↥N) ⊗ₜ[ℂ] op n : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • o := Subtype.ext (by
      rw [Submodule.coe_smul, Submodule.coe_smul, ho]
      apply (zeroEquiv N).injective
      show zeroEquiv N (((n : M) ⊗ₜ[ℂ] op ((1 : ↥N) : M)) • TensorPowerSucc.mk N 0 1) =
        zeroEquiv N ((((1 : ↥N) : M) ⊗ₜ[ℂ] op (n : M)) • TensorPowerSucc.mk N 0 1)
      rw [zeroEquiv_tmul_smul, zeroEquiv_tmul_smul, zeroEquiv_mk_one]
      simp)
    have h2 := congrArg (fun z => (f z).1) h
    simp only [map_smul, Submodule.coe_smul] at h2
    exact h2⟩
  map_add' f g := rfl
  map_smul' c f := rfl
  invFun := centralHom k
  left_inv f := by
    refine LinearMap.ext fun z => Subtype.ext ?_
    have hz : zeroEquiv N (z : TensorPowerSucc N 0) ∈ N := (mem_span_mk_one_iff N N z.1).1 z.2
    have h : z = ((⟨_, hz⟩ : ↥N) ⊗ₜ[ℂ] op (1 : ↥N) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) •
        (⟨TensorPowerSucc.mk N 0 1, Submodule.mem_span_singleton_self _⟩ :
          ↥(unitSub N)) := Subtype.ext (by
      rw [Submodule.coe_smul]
      apply (zeroEquiv N).injective
      show zeroEquiv N z.1 = zeroEquiv N
        ((zeroEquiv N z.1 ⊗ₜ[ℂ] op ((1 : ↥N) : M)) • TensorPowerSucc.mk N 0 1)
      rw [zeroEquiv_tmul_smul, zeroEquiv_mk_one]
      simp)
    conv_rhs => rw [h, map_smul, Submodule.coe_smul]
    rfl
  right_inv t := Subtype.ext (by
    show lmul N k (zeroEquiv N (TensorPowerSucc.mk N 0 1)) t.1 = t.1
    rw [zeroEquiv_mk_one, lmul_one])

section Count

variable {E : M →ₗ[ℂ] M} (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x)
  (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n) (hEN : ∀ x, E x ∈ N)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
  (hPN : IsSchurSemisimple N N N) (hPM : IsSchurSemisimple N N ⊤)
  (hL : IsLabelling N N Γ X)

omit [Fintype ι] in
include hPN hL in
/-- The multiplicity of a label in an `N`-`N` sub-bimodule may be read from either side. -/
theorem finrank_linearMap_comm_inl {k : ℕ}
    (W : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k)) {v : V} {T : SubBimodule N N N}
    (hv : X v = Sum.inl T) :
    Module.finrank ℂ (↥W →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥T.2) =
      Module.finrank ℂ (↥T.2 →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥W) := by
  have := (hPN k).1
  have := (hPN k).2.1
  obtain ⟨m, S, e, hS⟩ := exists_simple_decomposition_submodule W
  have hT : IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) ↥T.2 := by
    have h1 := hL.1 v
    rw [hv] at h1
    exact h1
  have hsch := (hPN T.1.natPred).2.2 T.2 hT
  rw [Canon.finrank_linearMap_of_simple_decomposition (K := ℂ) (R := ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ)
      (W := ↥W) (S := fun i => ↥(S i)) (T := ↥T.2) e hS hsch,
    Canon.finrank_linearMap_of_simple_decomposition' (K := ℂ) (R := ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ)
      (W := ↥W) (S := fun i => ↥(S i)) (T := ↥T.2) e hS hsch]

omit [Fintype ι] in
include hPN hL in
/-- Maps between two `N`-`N` sub-bimodules of the tensor powers are counted by the labels. -/
theorem finrank_linearMap_eq_finsum_inl {k l : ℕ}
    (W : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k))
    (W' : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N l))
    (f g : V → ℕ)
    (hf : ∀ v T, X v = Sum.inl T → Module.finrank ℂ (↥T.2 →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥W) = f v)
    (hf0 : ∀ v S, X v = Sum.inr S → f v = 0)
    (hg : ∀ v T, X v = Sum.inl T → Module.finrank ℂ (↥T.2 →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥W') = g v) :
    (Function.support f).Finite ∧
      Module.finrank ℂ (↥W →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥W') = ∑ᶠ v, f v * g v := by
  have := (hPN k).1
  have := (hPN k).2.1
  have := (hPN l).1
  have := (hPN l).2.1
  obtain ⟨m, S, e, hS⟩ := exists_simple_decomposition_submodule W
  obtain ⟨m', S', e', hS'⟩ := exists_simple_decomposition_submodule W'
  let J := {v : V // ∃ T, X v = Sum.inl T}
  choose T hT using fun j : J => j.2
  have hsimple : ∀ j : J, IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) ↥(T j).2 := fun j => by
    have h := hL.1 j.1
    rw [hT j] at h
    exact h
  obtain ⟨hfin, heq⟩ := finrank_eq_finsum_mul (R := ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (W := ↥W) (W' := ↥W')
    (S := fun i => ↥(S i)) e hS (S' := fun i => ↥(S' i)) e' hS' (fun j : J => ↥(T j).2) hsimple
    (fun j => (hPN (T j).1.natPred).2.2 (T j).2 (hsimple j))
    (fun j j' h => Subtype.ext (hL.2.1 j.1 j'.1 (by rw [hT j, hT j']; exact h)))
    (fun i => by
      obtain ⟨v, hv⟩ := hL.2.2.1 (Sum.inl ⟨k.succPNat, S i⟩) (hS i)
      rcases hXv : X v with T₀ | S₀
      · rw [hXv] at hv
        have h : T ⟨v, T₀, hXv⟩ = T₀ := Sum.inl_injective ((hT ⟨v, T₀, hXv⟩).symm.trans hXv)
        refine ⟨⟨v, T₀, hXv⟩, ?_⟩
        rw [h]
        exact hv
      · rw [hXv] at hv
        exact hv.elim)
  have hsub : Function.support f ⊆ Subtype.val '' (Function.support fun j : J =>
      Module.finrank ℂ (↥(T j).2 →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥W)) := by
    intro v hv
    rcases hXv : X v with T₀ | S₀
    · refine ⟨⟨v, T₀, hXv⟩, ?_, rfl⟩
      rw [Function.mem_support, hf v _ (hT ⟨v, T₀, hXv⟩)]
      exact hv
    · exact absurd (hf0 v S₀ hXv) hv
  refine ⟨(hfin.image _).subset hsub, ?_⟩
  rw [heq, finsum_congr fun j : J => by rw [hf j.1 _ (hT j), hg j.1 _ (hT j)]]
  refine (finsum_subtype_eq_finsum_cond (f := fun v => f v * g v) fun v => ∃ T, X v = Sum.inl T).trans
    (finsum_congr fun v => ?_)
  classical
  rw [finsum_eq_if, ite_eq_left_iff]
  intro h
  rcases hXv : X v with T₀ | S₀
  · exact absurd ⟨T₀, hXv⟩ h
  · rw [hf0 v S₀ hXv, zero_mul]

omit [Fintype ι] in
include hPM hL in
/-- Maps between two `N`-`M` sub-bimodules of the tensor powers are counted by the labels. -/
theorem finrank_linearMap_eq_finsum_inr {k l : ℕ}
    (W : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N k))
    (W' : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N l))
    (f g : V → ℕ)
    (hf : ∀ v S, X v = Sum.inr S →
      Module.finrank ℂ (↥S.2 →ₗ[↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] ↥W) = f v)
    (hf0 : ∀ v T, X v = Sum.inl T → f v = 0)
    (hg : ∀ v S, X v = Sum.inr S →
      Module.finrank ℂ (↥S.2 →ₗ[↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] ↥W') = g v) :
    (Function.support f).Finite ∧
      Module.finrank ℂ (↥W →ₗ[↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] ↥W') =
        ∑ᶠ v, f v * g v := by
  have := (hPM k).1
  have := (hPM k).2.1
  have := (hPM l).1
  have := (hPM l).2.1
  obtain ⟨m, S, e, hS⟩ := exists_simple_decomposition_submodule W
  obtain ⟨m', S', e', hS'⟩ := exists_simple_decomposition_submodule W'
  let J := {v : V // ∃ R, X v = Sum.inr R}
  choose R hR using fun j : J => j.2
  have hsimple : ∀ j : J, IsSimpleModule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) ↥(R j).2 :=
    fun j => by
      have h := hL.1 j.1
      rw [hR j] at h
      exact h
  obtain ⟨hfin, heq⟩ := finrank_eq_finsum_mul (R := ↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
    (W := ↥W) (W' := ↥W') (S := fun i => ↥(S i)) e hS (S' := fun i => ↥(S' i)) e' hS'
    (fun j : J => ↥(R j).2) hsimple
    (fun j => (hPM (R j).1.natPred).2.2 (R j).2 (hsimple j))
    (fun j j' h => Subtype.ext (hL.2.1 j.1 j'.1 (by rw [hR j, hR j']; exact h)))
    (fun i => by
      obtain ⟨v, hv⟩ := hL.2.2.1 (Sum.inr ⟨k.succPNat, S i⟩) (hS i)
      rcases hXv : X v with T₀ | R₀
      · rw [hXv] at hv
        exact hv.elim
      · rw [hXv] at hv
        have h : R ⟨v, R₀, hXv⟩ = R₀ := Sum.inr_injective ((hR ⟨v, R₀, hXv⟩).symm.trans hXv)
        refine ⟨⟨v, R₀, hXv⟩, ?_⟩
        rw [h]
        exact hv)
  have hsub : Function.support f ⊆ Subtype.val '' (Function.support fun j : J =>
      Module.finrank ℂ (↥(R j).2 →ₗ[↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] ↥W)) := by
    intro v hv
    rcases hXv : X v with T₀ | R₀
    · exact absurd (hf0 v T₀ hXv) hv
    · refine ⟨⟨v, R₀, hXv⟩, ?_, rfl⟩
      rw [Function.mem_support, hf v _ (hR ⟨v, R₀, hXv⟩)]
      exact hv
  refine ⟨(hfin.image _).subset hsub, ?_⟩
  rw [heq, finsum_congr fun j : J => by rw [hf j.1 _ (hR j), hg j.1 _ (hR j)]]
  refine (finsum_subtype_eq_finsum_cond (f := fun v => f v * g v) fun v => ∃ R, X v = Sum.inr R).trans
    (finsum_congr fun v => ?_)
  classical
  rw [finsum_eq_if, ite_eq_left_iff]
  intro h
  rcases hXv : X v with T₀ | R₀
  · rw [hf0 v T₀ hXv, zero_mul]
  · exact absurd ⟨R₀, hXv⟩ h

omit [Fintype ι] in
include hL in
/-- The edges at an `N`-`N` label are its multiplicities in restricted `N`-`M` labels. -/
theorem adj_eq_finrank_restrict {v w : V} {T : SubBimodule N N N} {S : SubBimodule N N ⊤}
    (hv : X v = Sum.inl T) (hw : X w = Sum.inr S) :
    Γ.adj v w = Module.finrank ℂ (↥(restrictRight N N S.2) →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥T.2) := by
  rw [hL.2.2.2 v w, hv, hw]
  rfl

include hEl hEr hEN hb hbs hL in
/-- The edges at an `N`-`N` label are its induced multiplicities. -/
theorem adj_eq_finrank_induce {v w : V} {T : SubBimodule N N N} {S : SubBimodule N N ⊤}
    (hv : X v = Sum.inl T) (hw : X w = Sum.inr S) :
    Γ.adj v w = Module.finrank ℂ
      (↥S.2 →ₗ[↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] ↥(induce N T.2)) := by
  obtain ⟨k, T⟩ := T
  rw [adj_eq_finrank_restrict hL hv hw]
  exact finrank_restrictRight_eq_finrank_induce hEl hEr hEN b bs hb hbs (k := k.natPred) (T := T)

include hEl hEr hEN hb hbs hPN hPM hL in
/-- Every vertex of a labelled graph has finitely many neighbours. -/
theorem finite_neighbours (v : V) : {w | Γ.adj v w ≠ 0}.Finite := by
  rcases hv : X v with T | S
  · refine (finrank_linearMap_eq_finsum_inr hPM hL (induce N T.2) (induce N T.2) (fun w => Γ.adj v w)
      (fun w => Γ.adj v w) (fun w S hw =>
        (adj_eq_finrank_induce hEl hEr hEN b bs hb hbs hL hv hw).symm)
      (fun w T' hw => adj_eq_zero_of_isLeft_eq hL (by rw [hv, hw]; rfl)) (fun w S hw =>
        (adj_eq_finrank_induce hEl hEr hEN b bs hb hbs hL hv hw).symm)).1
  · obtain ⟨l, S⟩ := S
    refine (finrank_linearMap_eq_finsum_inl hPN hL (k := l.natPred) (restrictRight N N S)
      (restrictRight N N S) (fun w => Γ.adj v w) (fun w => Γ.adj v w) (fun w T hw => ?_)
      (fun w S' hw => adj_eq_zero_of_isLeft_eq hL (by rw [hv, hw]; rfl)) (fun w T hw => ?_)).1
    · rw [← finrank_linearMap_comm_inl hPN hL (k := l.natPred) (restrictRight N N S) hw,
        Γ.adj_comm, adj_eq_finrank_restrict hL hw hv]
    · rw [← finrank_linearMap_comm_inl hPN hL (k := l.natPred) (restrictRight N N S) hw,
        Γ.adj_comm, adj_eq_finrank_restrict hL hw hv]

variable (hbase : (X Γ.base).Iso (Sum.inl (unitSubBimodule N N N)))

include hEl hEr hEN hb hbs hL hbase in
/-- The multiplicity of an `N`-`M` label in `M` is the number of edges to the base. -/
theorem finrank_tensorPowerSucc_zero {w : V} {S : SubBimodule N N ⊤} (hw : X w = Sum.inr S) :
    Module.finrank ℂ (↥S.2 →ₗ[↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ]
        ↥(⊤ : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N 0))) =
      Γ.adj Γ.base w := by
  obtain ⟨T, hT, ⟨g⟩⟩ := exists_base_label hbase
  set U : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 0) :=
    Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {TensorPowerSucc.mk N 0 1} with hU
  have hadj : Γ.adj Γ.base w =
      Module.finrank ℂ (↥(restrictRight N N S.2) →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥U) := by
    rw [adj_eq_finrank_restrict hL hT hw]
    exact LinearEquiv.finrank_linearMap_congr (LinearEquiv.refl _ _) g
      (fun c y => g.toLinearMap.map_smul_of_tower c y)
  rw [hadj, finrank_restrictRight_eq_finrank_induce hEl hEr hEN b bs hb hbs]
  -- `M` is the bimodule induced from `N`
  have hone : TensorPowerSucc.mk N 0 1 ∈ U := Submodule.mem_span_singleton_self _
  have h1 : zeroEquiv N (TensorPowerSucc.mk N 0 1) = 1 := zeroEquiv_mk_one N
  let φ : ↥(⊤ : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N 0)) →ₗ[ℂ]
      TensorPowerSucc N (0 + 1) :=
    (snoc N 0 (TensorPowerSucc.mk N 0 1)).comp
      ((zeroEquiv N).toLinearMap.comp ((⊤ : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
        (TensorPowerSucc N 0)).subtype.restrictScalars ℂ))
  have hφ : ∀ y, φ y = snoc N 0 (TensorPowerSucc.mk N 0 1) (zeroEquiv N (y : TensorPowerSucc N 0)) :=
    fun y => rfl
  have hmem : ∀ y, φ y ∈ induce N U := fun y => snoc_mem_induce hone _
  have hlm : ∀ {n : M}, n ∈ N → lmul N 0 n (TensorPowerSucc.mk N 0 1) =
      rmul N 0 n (TensorPowerSucc.mk N 0 1) := fun {n} hn => by
    apply (zeroEquiv N).injective
    rw [lmul_apply, rmul_apply, zeroEquiv_tmul_smul, zeroEquiv_tmul_smul, h1]
    simp
  have hlin : ∀ (a : ↥N) (c : ↥(⊤ : Subalgebra ℂ M))
      (y : ↥(⊤ : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N 0))),
      φ ((a ⊗ₜ[ℂ] op c : ↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) • y) =
        (a ⊗ₜ[ℂ] op c : ↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) • φ y := fun a c y => by
    rw [hφ, hφ, Submodule.coe_smul, sub_tmul_smul, sub_tmul_smul, ← snoc_mul_right,
      ← snoc_lmul, hlm a.2, snoc_rmul N 0 a.2, lmul_apply, rmul_apply, zeroEquiv_tmul_smul,
      zeroEquiv_tmul_smul]
    simp
  let ψ : ↥(⊤ : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N 0))
      →ₗ[↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] ↥(induce N U) :=
    linearMapOfTmul (AddMonoidHom.mk' (fun y => (⟨φ y, hmem y⟩ : ↥(induce N U)))
      fun y y' => Subtype.ext (map_add φ y y'))
      (fun a c y => Subtype.ext (by
        obtain ⟨c, rfl⟩ := MulOpposite.op_surjective c
        exact hlin a c y))
  have hψ : ∀ y, (ψ y : TensorPowerSucc N (0 + 1)) = φ y := fun y => rfl
  have hinj : Function.Injective ψ := by
    intro y y' hy
    have h2 : φ y = φ y' := by rw [← hψ, ← hψ, hy]
    have h3 : ∀ x : M, expect N E hEl 0 (rmul N (0 + 1) x (φ y)) =
        rmul N 0 (E (zeroEquiv N (y : TensorPowerSucc N 0) * x)) (TensorPowerSucc.mk N 0 1) :=
      fun x => by rw [hφ, ← snoc_mul_right, expect_snoc]
    have h4 : ∀ x : M, E (zeroEquiv N (y : TensorPowerSucc N 0) * x) =
        E (zeroEquiv N (y' : TensorPowerSucc N 0) * x) := fun x => by
      have h5 := h3 x
      rw [h2, hφ, ← snoc_mul_right, expect_snoc] at h5
      have h6 := congrArg (zeroEquiv N) h5
      rw [rmul_apply, rmul_apply, zeroEquiv_tmul_smul, zeroEquiv_tmul_smul, h1] at h6
      simpa using h6.symm
    refine Subtype.ext ((zeroEquiv N).injective ?_)
    rw [← hbs (zeroEquiv N (y : TensorPowerSucc N 0)),
      ← hbs (zeroEquiv N (y' : TensorPowerSucc N 0))]
    exact Finset.sum_congr rfl fun j _ => by rw [h4]
  have hsurj : Function.Surjective ψ := by
    rintro ⟨t, ht⟩
    suffices ∃ y, φ y = t by
      obtain ⟨y, hy⟩ := this
      exact ⟨y, Subtype.ext ((hψ y).trans hy)⟩
    refine induce_induction (C := fun t => ∃ y, φ y = t) ht (fun z hz x => ?_) ⟨0, map_zero φ⟩
      (fun s t ⟨y, hy⟩ ⟨y', hy'⟩ => ⟨y + y', by rw [map_add, hy, hy']⟩)
      (fun t ⟨y, hy⟩ => ⟨-y, by rw [map_neg, hy]⟩)
    have hzN : zeroEquiv N z ∈ N := (mem_span_mk_one_iff N N z).1 hz
    have hz' : z = rmul N 0 (zeroEquiv N z) (TensorPowerSucc.mk N 0 1) := by
      apply (zeroEquiv N).injective
      rw [rmul_apply, zeroEquiv_tmul_smul, h1]
      simp
    refine ⟨⟨(zeroEquiv N).symm (zeroEquiv N z * x), Submodule.mem_top⟩, ?_⟩
    rw [hφ]
    conv_rhs => rw [hz', snoc_rmul N 0 hzN]
    simp
  exact LinearEquiv.finrank_linearMap_congr (LinearEquiv.refl _ _)
    (LinearEquiv.ofBijective ψ ⟨hinj, hsurj⟩) fun c y =>
      (LinearEquiv.ofBijective ψ ⟨hinj, hsurj⟩).toLinearMap.map_smul_of_tower c y

include hbase in
/-- The colour of the base: it is labelled by an `N`-`N` bimodule. -/
theorem isLeft_base : (X Γ.base).isLeft = true := by
  obtain ⟨T, hT, -⟩ := exists_base_label hbase
  rw [hT]
  rfl

include hEl hEr hEN hb hbs hPN hPM hL hbase in
/-- **The multiplicities in the tensor powers are numbers of walks.** In the tensor power with
`k + 1` factors an `N`-`M` label occurs as often as there are walks of length `2 k + 1` from the
base to it, and an `N`-`N` label as often as there are walks of length `2 k + 2`. -/
theorem finrank_tensorPowerSucc_eq_walkCount : ∀ k : ℕ,
    (∀ w S, X w = Sum.inr S → Module.finrank ℂ (↥S.2 →ₗ[↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ]
        ↥(⊤ : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N k))) =
      Γ.walkCount (2 * k + 1) w) ∧
    ∀ v T, X v = Sum.inl T → Module.finrank ℂ
        (↥(⊤ : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k))
          →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥T.2) = Γ.walkCount (2 * k + 2) v := by
  have hzeroOdd : ∀ (j : ℕ) (w : V) (T : SubBimodule N N N), X w = Sum.inl T →
      Γ.walkCount (2 * j + 1) w = 0 := fun j w T hw =>
    Γ.walkCount_eq_zero_of_colour (fun v => (X v).isLeft) (fun v w h => adj_eq_zero_of_isLeft_eq hL h)
      (isLeft_base hbase) _ _ (by simp [hw])
  have hzeroEven : ∀ (j : ℕ) (w : V) (S : SubBimodule N N ⊤), X w = Sum.inr S →
      Γ.walkCount (2 * j) w = 0 := fun j w S hw =>
    Γ.walkCount_eq_zero_of_colour (fun v => (X v).isLeft) (fun v w h => adj_eq_zero_of_isLeft_eq hL h)
      (isLeft_base hbase) _ _ (by simp [hw])
  -- from `N`-`M` to `N`-`N` bimodules
  have hdown : ∀ k, (∀ w S, X w = Sum.inr S →
      Module.finrank ℂ (↥S.2 →ₗ[↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ]
        ↥(⊤ : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N k))) =
      Γ.walkCount (2 * k + 1) w) → ∀ v T, X v = Sum.inl T → Module.finrank ℂ
        (↥(⊤ : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k))
          →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥T.2) = Γ.walkCount (2 * k + 2) v := by
    intro k hk v T hv
    let e : ↥(⊤ : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k)) ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ]
        ↥(restrictRight N N (⊤ : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
          (TensorPower N k.succPNat))) :=
      LinearEquiv.ofEq _ _ (Submodule.ext fun _ => ⟨fun _ => trivial, fun _ => trivial⟩)
    rw [LinearEquiv.finrank_linearMap_congr e (LinearEquiv.refl _ _) (fun _ _ => rfl)]
    obtain ⟨l, T⟩ := T
    rw [finrank_restrictRight_eq_finrank_induce hEl hEr hEN b bs hb hbs (k := l.natPred) (T := T)]
    exact (finrank_linearMap_eq_finsum_inr hPM hL (k := k) ⊤ (induce N T)
      (fun w => Γ.walkCount (2 * k + 1) w) (fun w => Γ.adj v w) hk (hzeroOdd k)
      (fun w S hw => (adj_eq_finrank_induce hEl hEr hEN b bs hb hbs hL hv hw).symm)).2
  intro k
  induction k with
  | zero =>
    have h0 : ∀ w S, X w = Sum.inr S →
        Module.finrank ℂ (↥S.2 →ₗ[↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ]
          ↥(⊤ : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N 0))) =
        Γ.walkCount (2 * 0 + 1) w := fun w S hw => by
      rw [finrank_tensorPowerSucc_zero hEl hEr hEN b bs hb hbs hL hbase hw, Γ.walkCount_one,
        Γ.adj_comm]
    exact ⟨h0, hdown 0 h0⟩
  | succ k ih =>
    have h1 : ∀ w S, X w = Sum.inr S →
        Module.finrank ℂ (↥S.2 →ₗ[↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ]
          ↥(⊤ : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N (k + 1)))) =
        Γ.walkCount (2 * (k + 1) + 1) w := by
      intro w S hw
      let e : ↥(induce N (⊤ : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k)))
          ≃ₗ[↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ]
          ↥(⊤ : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N (k + 1))) :=
        LinearEquiv.ofEq _ _ (induce_top k)
      rw [← LinearEquiv.finrank_linearMap_congr (K := ℂ) (LinearEquiv.refl _ ↥S.2) e
        (fun c y => e.toLinearMap.map_smul_of_tower c y)]
      obtain ⟨l, S⟩ := S
      rw [← finrank_restrictRight_eq_finrank_induce hEl hEr hEN b bs hb hbs (k := k)
        (T := (⊤ : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k)))]
      have h2 := (finrank_linearMap_eq_finsum_inl hPN hL (k := l.natPred) (l := k)
        (restrictRight N N S) ⊤ (fun u => Γ.adj w u) (fun u => Γ.walkCount (2 * k + 2) u)
        (fun u T hu => by
          rw [← finrank_linearMap_comm_inl hPN hL (k := l.natPred) (restrictRight N N S) hu,
            Γ.adj_comm, adj_eq_finrank_restrict hL hu hw])
        (fun u S' hu => adj_eq_zero_of_isLeft_eq hL (by rw [hw, hu]; rfl))
        (fun u T hu => by
          rw [← finrank_linearMap_comm_inl hPN hL (k := k) ⊤ hu, ih.2 u T hu])).2
      refine h2.trans ?_
      rw [show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by omega, PointedGraph.walkCount_succ]
      exact finsum_congr fun u => Nat.mul_comm _ _
    exact ⟨h1, hdown (k + 1) h1⟩

include hEl hEr hEN hb hbs hPN hPM hL hbase in
/-- **The central vectors are counted by closed walks.** The central vectors of the tensor power
with `k + 1` factors form a space whose dimension is the number of closed walks of length
`2 k + 2` at the base. -/
theorem finrank_central_eq_walkCount (k : ℕ) :
    Module.finrank ℂ (central N k) = Γ.walkCount (2 * k + 2) Γ.base := by
  obtain ⟨T, hT, ⟨g⟩⟩ := exists_base_label hbase
  rw [← (finrank_tensorPowerSucc_eq_walkCount hEl hEr hEN b bs hb hbs hPN hPM hL hbase k).2 _ T hT,
    finrank_linearMap_comm_inl hPN hL ⊤ hT,
    LinearEquiv.finrank_linearMap_congr g (LinearEquiv.refl _ _) (fun _ _ => rfl)]
  exact (centralHomEquiv N k).symm.finrank_eq

end Count

end TensorPowerSucc

end Subfactor
