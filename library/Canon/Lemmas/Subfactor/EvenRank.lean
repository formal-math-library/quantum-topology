import Canon.Lemmas.Subfactor.EvenFrobeniusClass
import Canon.Lemmas.Subfactor.Haagerup.FusionSquare

/-!
# The rank of the even bimodules of a subalgebra

Let `N` be a subalgebra of a complex algebra `M` with a trace `τ`. A bimodule over `N` with a
finite right dual basis over `N` has a rank, the trace of the basis
(`Subfactor.HasRightRank`). This file computes with it in the category of bimodules: the rank
is additive on finite direct sums, the unit bimodule has rank `τ 1`, and the tensor product over
`N` with the bimodule `M` multiplies the rank by the index `r = ∑ j, b j * bs j` when `M` has a
map `E : M → N`, right linear over `N`, with `x = ∑ j, b j * E (bs j * x)` and the trace of `M`
is preserved by `E`. If the tensor powers of `M` over `N` are semisimple with positive ranks,
every even bimodule has a rank, which is a non-negative real number and zero only for the zero
bimodule.

## Main definitions

* `Subfactor.rightRank τ X`: the rank of the bimodule `X` as a real number.

## Main results

* `Subfactor.HasRightRank.of_split`: the rank of a finite direct sum.
* `Subfactor.hasRightRank_unit`: the rank of the unit bimodule.
* `Subfactor.HasRightRank.tensor_inclusionBimodule`: the rank of `X ⊗_N M`.
* `Subfactor.IsEvenBimodule.exists_hasRightRank`: the even bimodules have ranks.
* `Subfactor.exists_rank_isEvenBimodule`: the rank function on the even bimodules.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct MulOpposite Module

universe u

namespace Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

/-! ### The rank of a finite direct sum -/

/-- The linear map of a finite sum of morphisms of bimodules, at an element. -/
theorem BimodCatB.sum_hom_apply {A : Type u} [Ring A] [Algebra ℂ A] {X Y : BimodCatB ℂ A}
    {J : Type*} (s : Finset J) (f : J → (X ⟶ Y)) (x : X.toModuleCat) :
    (@ModuleCat.Hom.hom _ _ X.toModuleCat Y.toModuleCat (∑ j ∈ s, f j : X ⟶ Y)) x =
      ∑ j ∈ s, (@ModuleCat.Hom.hom _ _ X.toModuleCat Y.toModuleCat (f j)) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

/-- The right rank over `N` of a bimodule that is split into finitely many bimodules by
morphisms `i j`, `p j` with `i j ≫ p j = 𝟙` and `∑ j, p j ≫ i j = 𝟙` is the sum of their
ranks. -/
theorem HasRightRank.of_split {τ : ↥N →+ ℂ} {J : Type*} [Fintype J] {S : J → BimodCatB ℂ ↥N}
    {X : BimodCatB ℂ ↥N} (i : ∀ j, S j ⟶ X) (p : ∀ j, X ⟶ S j)
    (hip : ∀ j, i j ≫ p j = 𝟙 (S j)) (htot : ∑ j, p j ≫ i j = 𝟙 X) {ρ : J → ℂ}
    (h : ∀ j, HasRightRank (A := ↥N) N le_rfl τ (S j).toModuleCat (ρ j)) :
    HasRightRank (A := ↥N) N le_rfl τ X.toModuleCat (∑ j, ρ j) := by
  choose n y φ hb hρ using h
  let I : ∀ j, (S j).toModuleCat →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] X.toModuleCat := fun j =>
    @ModuleCat.Hom.hom _ _ (S j).toModuleCat X.toModuleCat (i j)
  let P : ∀ j, X.toModuleCat →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] (S j).toModuleCat := fun j =>
    @ModuleCat.Hom.hom _ _ X.toModuleCat (S j).toModuleCat (p j)
  have hIP : ∀ j z, P j (I j z) = z := fun j z =>
    congrArg (fun f : S j ⟶ S j => (@ModuleCat.Hom.hom _ _ (S j).toModuleCat (S j).toModuleCat f) z)
      (hip j)
  have hPI : ∀ x, ∑ j, I j (P j x) = x := fun x => by
    have h2 := congrArg (fun f : X ⟶ X =>
      (@ModuleCat.Hom.hom _ _ X.toModuleCat X.toModuleCat f) x) htot
    exact (BimodCatB.sum_hom_apply Finset.univ (fun j => p j ≫ i j) x).symm.trans h2
  have hB : IsRightDualBasis (A := ↥N) N le_rfl
      (fun q : Σ j, Fin (n j) => I q.1 (y q.1 q.2))
      (fun q : Σ j, Fin (n j) => (φ q.1 q.2).comp (P q.1).toAddMonoidHom) := by
    refine ⟨fun q a x => ?_, fun x => ?_⟩
    · show φ q.1 q.2 (P q.1 (_ • x)) = φ q.1 q.2 (P q.1 x) * a
      rw [map_smul, (hb q.1).1]
    · rw [Fintype.sum_sigma]
      have h1 : ∀ j, ∑ a, ((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion (le_refl N)
          (φ j a (P j x))) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • I j (y j a) = I j (P j x) := fun j => by
        simp_rw [← map_smul]
        rw [← map_sum, (hb j).2]
      exact (Finset.sum_congr rfl fun j _ => h1 j).trans (hPI x)
  have hR := hB.hasRightRank τ
  have e : ∑ q : Σ j, Fin (n j), τ (((φ q.1 q.2).comp (P q.1).toAddMonoidHom)
      (I q.1 (y q.1 q.2))) = ∑ j, ρ j := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hρ j]
    refine Finset.sum_congr rfl fun a _ => ?_
    show τ (φ j a (P j (I j (y j a)))) = τ (φ j a (y j a))
    rw [hIP]
  rwa [e] at hR

/-! ### The rank of the unit bimodule -/

/-- The unit bimodule `N` has the right rank `τ 1` over `N`: the element `1` is a basis. -/
theorem hasRightRank_unit (τ : ↥N →+ ℂ) :
    HasRightRank (A := ↥N) N le_rfl τ (𝟙_ (BimodCatB ℂ ↥N)).toModuleCat (τ 1) := by
  have hB : IsRightDualBasis (A := ↥N) N le_rfl (Y := (𝟙_ (BimodCatB ℂ ↥N)).toModuleCat)
      (fun _ : Unit => regularBimod.equiv ℂ ↥N 1)
      (fun _ : Unit => (regularBimod.equiv ℂ ↥N).symm.toAddMonoidHom) := by
    refine ⟨fun _ a x => ?_, fun x => ?_⟩
    · show (regularBimod.equiv ℂ ↥N).symm (_ • x) = (regularBimod.equiv ℂ ↥N).symm x * a
      rw [regularBimod.equiv_symm_smul, one_mul]
      rfl
    · rw [Fintype.sum_unique]
      show ((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion (le_refl N)
        ((regularBimod.equiv ℂ ↥N).symm x)) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • regularBimod.equiv ℂ ↥N 1 = x
      rw [regularBimod.smul_equiv, one_mul, one_mul, unop_op]
      exact (regularBimod.equiv ℂ ↥N).apply_symm_apply x
  have h := hB.hasRightRank τ
  rw [Fintype.sum_unique] at h
  exact h

/-! ### The rank of an even bimodule -/

section Even

variable {τ : ↥N →+ ℂ}
  (hX : ∀ k : ℕ, IsRankedSemisimple N le_rfl τ (TensorPowerSucc N k))

include hX in
/-- An even bimodule has a right rank over `N` that is a non-negative real number, and zero
only for the zero bimodule: it is a finite direct sum of simple sub-bimodules of the tensor
powers, whose ranks are positive. -/
theorem IsEvenBimodule.exists_hasRightRank {X : BimodCatB ℂ ↥N} (hev : IsEvenBimodule N X) :
    ∃ ρ : ℝ, HasRightRank (A := ↥N) N le_rfl τ X.toModuleCat (ρ : ℂ) ∧ 0 ≤ ρ ∧
      (ρ = 0 → IsZero X) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple_of_isEvenBimodule N
    (fun j => (hX j).1) (fun j => (hX j).2.1) hev
  have hrk : ∀ i, ∃ ρ : ℝ, 0 < ρ ∧
      HasRightRank (A := ↥N) N le_rfl τ (S i).toModuleCat (ρ : ℂ) := fun i => by
    obtain ⟨j, T, hT, ⟨g⟩⟩ := exists_linearEquiv_submodule_of_simple N (hS i).2 (hS i).1
    obtain ⟨-, ρ, hρ, hr⟩ := (hX j).2.2 T hT
    exact ⟨ρ, hρ, hr.congr g⟩
  choose ρ hρ hr using hrk
  have htot : ∑ j, (e.hom ≫ b.π j) ≫ (b.ι j ≫ e.inv) = 𝟙 X := by
    have h1 : ∀ j, (e.hom ≫ b.π j) ≫ (b.ι j ≫ e.inv) = e.hom ≫ (b.π j ≫ b.ι j) ≫ e.inv :=
      fun j => by simp only [Category.assoc]
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      IsBilimit.total hb, Category.id_comp, e.hom_inv_id]
  have h := HasRightRank.of_split (τ := τ) (fun j => b.ι j ≫ e.inv) (fun j => e.hom ≫ b.π j)
    (fun j => by rw [Category.assoc, e.inv_hom_id_assoc, bicone_ι_π_self]) htot hr
  rw [← Complex.ofReal_sum] at h
  refine ⟨∑ j, ρ j, h, Finset.sum_nonneg fun j _ => (hρ j).le, fun h0 => ?_⟩
  have hn : n = 0 := by
    by_contra hn
    have hpos : 0 < ∑ j, ρ j :=
      Finset.sum_pos (fun j _ => hρ j) ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    exact hpos.ne' h0
  subst hn
  rw [IsZero.iff_id_eq_zero, ← htot]
  exact Finset.sum_empty

end Even

/-! ### The rank of a tensor product with the bimodule `M` -/

section Tensor

variable {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)

/-- The coordinate `(x, m) ↦ E (c * φ x * m)` on the pairs of an element of a bimodule `X` and
an element of the bimodule `M`, for an additive map `φ : X → N` and an element `c` of `M`. -/
noncomputable def tensorCoord (X : BimodCatB ℂ ↥N) (c : M) (φ : X.toModuleCat →+ ↥N) :
    X.toModuleCat →+ (inclusionBimodule N).toModuleCat →+ ↥N :=
  AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk'
      (fun m => (⟨E (c * (φ x : M) * (inclusionBimodule.equiv N).symm m), hEN _⟩ : ↥N))
      (fun m m' => Subtype.ext (by
        show E (c * (φ x : M) * (inclusionBimodule.equiv N).symm (m + m')) =
          E (c * (φ x : M) * (inclusionBimodule.equiv N).symm m) +
            E (c * (φ x : M) * (inclusionBimodule.equiv N).symm m')
        rw [map_add, mul_add, map_add])))
    (fun x x' => AddMonoidHom.ext fun m => Subtype.ext (by
      show E (c * (φ (x + x') : M) * (inclusionBimodule.equiv N).symm m) =
        E (c * (φ x : M) * (inclusionBimodule.equiv N).symm m) +
          E (c * (φ x' : M) * (inclusionBimodule.equiv N).symm m)
      rw [map_add, Subalgebra.coe_add, mul_add, add_mul, map_add]))

/-- The element of `M` underlying `tensorCoord hEN X c φ x m` is `E (c * φ x * m)`. -/
theorem coe_tensorCoord (X : BimodCatB ℂ ↥N) (c : M) (φ : X.toModuleCat →+ ↥N)
    (x : X.toModuleCat) (m : (inclusionBimodule N).toModuleCat) :
    ((tensorCoord hEN X c φ x m : ↥N) : M) =
      E (c * (φ x : M) * (inclusionBimodule.equiv N).symm m) :=
  rfl

/-- The coordinate of a right `N`-linear map is balanced over `N`. -/
theorem tensorCoord_balanced (X : BimodCatB ℂ ↥N) (c : M) (φ : X.toModuleCat →+ ↥N)
    (hφ : ∀ (a : ↥N) (x : X.toModuleCat),
      φ (((1 : ↥N) ⊗ₜ[ℂ] op a : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • x) = φ x * a)
    (x : X.toModuleCat) (a : ↥N) (m : (inclusionBimodule N).toModuleCat) :
    tensorCoord hEN X c φ (((1 : ↥N) ⊗ₜ[ℂ] op a : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • x) m =
      tensorCoord hEN X c φ x ((a ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • m) := by
  refine Subtype.ext ?_
  rw [coe_tensorCoord, coe_tensorCoord, hφ, inclusionBimodule.equiv_symm_smul, unop_one,
    OneMemClass.coe_one, mul_one, Subalgebra.coe_mul, mul_assoc, mul_assoc, mul_assoc]

variable (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  {r : ℂ} (hbr : ∑ j, b j * bs j = r • (1 : M))
  (tr : M →ₗ[ℂ] ℂ) (htr : ∀ x y, tr (x * y) = tr (y * x)) (htrE : ∀ x, tr (E x) = tr x)

include hEr hEN hb hbr htr htrE in
/-- **The right rank over `N` of `X ⊗_N M` is the index times the rank of `X`**: a right dual
basis `y i`, `φ i` of `X` gives the right dual basis `y i ⊗ b j`,
`x ⊗ m ↦ E (bs j * φ i x * m)` of `X ⊗_N M`. -/
theorem HasRightRank.tensor_inclusionBimodule (X : BimodCatB ℂ ↥N) {ρ : ℂ}
    (h : HasRightRank (A := ↥N) N le_rfl (TensorPowerSucc.traceRestrict N tr) X.toModuleCat ρ) :
    HasRightRank (A := ↥N) N le_rfl (TensorPowerSucc.traceRestrict N tr)
      (X ⊗ inclusionBimodule N).toModuleCat (r * ρ) := by
  obtain ⟨n, y, φ, ⟨h1, h2⟩, hρ⟩ := h
  have hφ : ∀ (i : Fin n) (a : ↥N) (x : X.toModuleCat),
      φ i (((1 : ↥N) ⊗ₜ[ℂ] op a : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • x) = φ i x * a := fun i a x => h1 i a x
  let T := bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) X.toModuleCat
    (inclusionBimodule N).toModuleCat
  let y' : Fin n × ι → T := fun q =>
    bimodTensor.tmul (y q.1) (inclusionBimodule.equiv N (b q.2))
  let φ' : Fin n × ι → T →+ ↥N := fun q =>
    bimodTensor.liftAddHom (tensorCoord hEN X (bs q.2) (φ q.1))
      (bimodTensor.base_smul_balanced _ (tensorCoord_balanced hEN X (bs q.2) (φ q.1) (hφ q.1)))
      (tensorCoord_balanced hEN X (bs q.2) (φ q.1) (hφ q.1))
  have hφ' : ∀ q x m, ((φ' q (bimodTensor.tmul x m) : ↥N) : M) =
      E (bs q.2 * (φ q.1 x : M) * (inclusionBimodule.equiv N).symm m) := fun q x m => by
    show ((bimodTensor.liftAddHom _ _ _ (bimodTensor.tmul x m) : ↥N) : M) = _
    rw [bimodTensor.liftAddHom_tmul, coe_tensorCoord]
  have key : IsRightDualBasis (A := ↥N) N le_rfl y' φ' := by
    refine ⟨fun q a t => ?_, fun t => ?_⟩
    · induction t using bimodTensor.induction with
      | h x m =>
        refine Subtype.ext ?_
        have h3 : (((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion (le_refl N) a) :
            ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • (bimodTensor.tmul x m : T)) =
            bimodTensor.tmul x (((1 : ↥N) ⊗ₜ[ℂ] op a : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • m) :=
          bimodTensor.right_smul_tmul (op a) x m
        rw [h3, hφ', Subalgebra.coe_mul, hφ', inclusionBimodule.equiv_symm_smul,
          OneMemClass.coe_one, one_mul, unop_op, ← mul_assoc, hEr _ a.2]
      | hadd s t hs ht => rw [smul_add, map_add, hs, ht, map_add, add_mul]
    · induction t using bimodTensor.induction with
      | h x m =>
        have h4 : ∀ q : Fin n × ι, (((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion (le_refl N)
            (φ' q (bimodTensor.tmul x m))) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • y' q) =
            bimodTensor.tmul (y q.1) (inclusionBimodule.equiv N (b q.2 *
              E (bs q.2 * ((φ q.1 x : M) * (inclusionBimodule.equiv N).symm m)))) := fun q => by
          have h5 : (((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion (le_refl N)
              (φ' q (bimodTensor.tmul x m))) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • y' q) =
              bimodTensor.tmul (y q.1) (((1 : ↥N) ⊗ₜ[ℂ] op (φ' q (bimodTensor.tmul x m)) :
                ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • inclusionBimodule.equiv N (b q.2)) :=
            bimodTensor.right_smul_tmul (op (φ' q (bimodTensor.tmul x m))) (y q.1) _
          rw [h5, inclusionBimodule.smul_equiv, OneMemClass.coe_one, one_mul, unop_op, hφ',
            mul_assoc]
        rw [Finset.sum_congr rfl fun q _ => h4 q, Fintype.sum_prod_type]
        have h6 : ∀ i : Fin n, ∑ j, (bimodTensor.tmul (y i) (inclusionBimodule.equiv N (b j *
            E (bs j * ((φ i x : M) * (inclusionBimodule.equiv N).symm m)))) : T) =
            bimodTensor.tmul (((1 : ↥N) ⊗ₜ[ℂ] op (φ i x) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • y i) m := fun i => by
          rw [← bimodTensor.tmul_sum, ← map_sum, hb, bimodTensor.tmul_balanced]
          conv_rhs => rw [← (inclusionBimodule.equiv N).apply_symm_apply m]
          rw [inclusionBimodule.smul_equiv, unop_one, OneMemClass.coe_one, mul_one]
        rw [Finset.sum_congr rfl fun i _ => h6 i, ← bimodTensor.sum_tmul]
        exact congrArg (fun z => bimodTensor.tmul z m) (h2 x)
      | hadd s t hs ht =>
        simp only [map_add, MulOpposite.op_add, TensorProduct.tmul_add, add_smul,
          Finset.sum_add_distrib]
        rw [hs, ht]
  have hrank := key.hasRightRank (TensorPowerSucc.traceRestrict N tr)
  have hsum : ∑ q, TensorPowerSucc.traceRestrict N tr (φ' q (y' q)) = r * ρ := by
    rw [Fintype.sum_prod_type, ← hρ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h8 : ∀ j, TensorPowerSucc.traceRestrict N tr (φ' (i, j) (y' (i, j))) =
        tr ((φ i (y i) : M) * (b j * bs j)) := fun j => by
      rw [TensorPowerSucc.traceRestrict_apply, hφ', AddEquiv.symm_apply_apply, htrE, mul_assoc,
        htr, mul_assoc]
    rw [Finset.sum_congr rfl fun j _ => h8 j, ← map_sum, ← Finset.mul_sum, hbr, mul_smul_comm,
      mul_one, map_smul, smul_eq_mul, TensorPowerSucc.traceRestrict_apply]
  rw [hsum] at hrank
  exact hrank

end Tensor

/-! ### The rank function -/

open Classical in
/-- The right rank over `N` of a bimodule with respect to a trace `τ` of `N`, as a real number:
the real part of the trace of a finite right dual basis, and zero if there is none. -/
noncomputable def rightRank (τ : ↥N →+ ℂ) (X : BimodCatB ℂ ↥N) : ℝ :=
  if h : ∃ c : ℂ, HasRightRank (A := ↥N) N le_rfl τ X.toModuleCat c then h.choose.re else 0

/-- The rank function on a bimodule with a finite right dual basis. -/
theorem rightRank_eq {τ : ↥N →+ ℂ} (hτ : ∀ a b : ↥N, τ (a * b) = τ (b * a))
    {X : BimodCatB ℂ ↥N} {c : ℂ} (h : HasRightRank (A := ↥N) N le_rfl τ X.toModuleCat c) :
    rightRank τ X = c.re := by
  unfold rightRank
  rw [dif_pos ⟨c, h⟩]
  exact congrArg Complex.re (HasRightRank.unique hτ (Exists.choose_spec ⟨c, h⟩) h)

section Main

variable {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)

include hEN hEr hb in
/-- **The rank of the even bimodules.** Let `N` be a subalgebra of `M` with a map `E : M → N`
that is right linear over `N`, a finite family `b`, `bs` with `x = ∑ j, b j * E (bs j * x)` and
`∑ j, b j * bs j = r`, and a trace `tr` of `M` with `tr ∘ E = tr` and `tr 1 = 1`, and let the
tensor powers of `M` over `N` be semisimple with positive ranks. Then the right rank over `N` is
a function on the bimodules over `N` that, on the even bimodules, is invariant under
isomorphisms, additive on direct sums, multiplied by `r` under the tensor product with `M` on
the right, equal to `1` on the unit bimodule and zero only on the zero bimodules. -/
theorem exists_rank_isEvenBimodule {r : ℝ} (hbr : ∑ j, b j * bs j = (r : ℂ) • (1 : M))
    (tr : M →ₗ[ℂ] ℂ) (htr : ∀ x y, tr (x * y) = tr (y * x)) (htrE : ∀ x, tr (E x) = tr x)
    (htr1 : tr 1 = 1)
    (hX : ∀ k : ℕ, IsRankedSemisimple N le_rfl (TensorPowerSucc.traceRestrict N tr)
      (TensorPowerSucc N k)) :
    ∃ ρ : BimodCatB ℂ ↥N → ℝ,
      (∀ {A B : BimodCatB ℂ ↥N}, IsEvenBimodule N A → (A ≅ B) → ρ A = ρ B) ∧
      (∀ {A B : BimodCatB ℂ ↥N}, IsEvenBimodule N A → IsEvenBimodule N B →
        ρ (A ⊞ B) = ρ A + ρ B) ∧
      (∀ {A : BimodCatB ℂ ↥N}, IsEvenBimodule N A → ρ (A ⊗ inclusionBimodule N) = r * ρ A) ∧
      ρ (𝟙_ (BimodCatB ℂ ↥N)) = 1 ∧
      ∀ {A : BimodCatB ℂ ↥N}, IsEvenBimodule N A → ρ A = 0 → IsZero A := by
  have hτ : ∀ a b : ↥N, TensorPowerSucc.traceRestrict N tr (a * b) =
      TensorPowerSucc.traceRestrict N tr (b * a) := fun a b => htr _ _
  refine ⟨rightRank (TensorPowerSucc.traceRestrict N tr), fun {A B} hA e => ?_,
    fun {A B} hA hB => ?_, fun {A} hA => ?_, ?_, fun {A} hA h0 => ?_⟩
  · obtain ⟨c, hc, -, -⟩ := hA.exists_hasRightRank hX
    have h := HasRightRank.of_split (fun _ : Unit => e.hom) (fun _ : Unit => e.inv)
      (fun _ => e.hom_inv_id) (by rw [Fintype.sum_unique, e.inv_hom_id]) (fun _ => hc)
    rw [Fintype.sum_unique] at h
    rw [rightRank_eq hτ hc, rightRank_eq hτ h]
  · obtain ⟨c, hc, -, -⟩ := hA.exists_hasRightRank hX
    obtain ⟨c', hc', -, -⟩ := hB.exists_hasRightRank hX
    have h := HasRightRank.of_split (τ := TensorPowerSucc.traceRestrict N tr)
      (S := fun j : Bool => cond j A B) (X := A ⊞ B)
      (fun j => Bool.rec (motive := fun j => (cond j A B ⟶ A ⊞ B)) biprod.inr biprod.inl j)
      (fun j => Bool.rec (motive := fun j => (A ⊞ B ⟶ cond j A B)) biprod.snd biprod.fst j)
      (fun j => by cases j <;> simp)
      (by rw [Fintype.sum_bool]; exact biprod.total)
      (ρ := fun j => cond j (c : ℂ) (c' : ℂ)) (fun j => by cases j <;> assumption)
    rw [Fintype.sum_bool] at h
    rw [rightRank_eq hτ hc, rightRank_eq hτ hc', rightRank_eq hτ h]
    simp
  · obtain ⟨c, hc, -, -⟩ := hA.exists_hasRightRank hX
    have h := HasRightRank.tensor_inclusionBimodule hEN hEr b bs hb hbr tr htr htrE A hc
    rw [rightRank_eq hτ hc, rightRank_eq hτ h]
    simp
  · rw [rightRank_eq hτ (hasRightRank_unit _)]
    show (tr ((1 : ↥N) : M)).re = 1
    rw [OneMemClass.coe_one, htr1, Complex.one_re]
  · obtain ⟨c, hc, -, hz⟩ := hA.exists_hasRightRank hX
    rw [rightRank_eq hτ hc, Complex.ofReal_re] at h0
    exact hz h0

end Main

end Subfactor
