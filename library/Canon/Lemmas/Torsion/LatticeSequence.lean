/-
Covolumes of lattices in short exact sequences of finitely generated abelian groups.
-/
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Lattices in short exact sequences

For a finitely generated abelian group `B` the quotient `B̄ = B / tors B` is a lattice.  If
`0 → A → B → C → 0` is exact, the bases of `Ā` and `C̄`, the latter lifted to `B`, span a
sublattice of `B̄` of index `|tors A| |tors C| / |tors B|`
(`Module.card_torsion_mul_det_of_exact`).  This is the input for the torsion of a complex of
finitely generated abelian groups in lattice bases.
-/

open Submodule

namespace Module

/-- The torsion of a finitely generated abelian group is finite. -/
theorem finite_torsion_int (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] :
    _root_.Finite (torsion ℤ A) :=
  finite_of_fg_torsion _ (torsion_isTorsion (R := ℤ) (M := A))

/-- The number of torsion elements of a finitely generated abelian group is positive. -/
theorem card_torsion_pos (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] :
    0 < Nat.card (torsion ℤ A) := by
  have := finite_torsion_int A
  exact Nat.card_pos

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module.Finite ℤ A]
  [Module.Finite ℤ B] [Module.Finite ℤ C] {f : A →ₗ[ℤ] B} {g : B →ₗ[ℤ] C}
  {α γ κ : Type*} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] [Fintype κ]
  [DecidableEq κ] (bA : Basis α ℤ (A ⧸ torsion ℤ A)) (bB : Basis γ ℤ (B ⧸ torsion ℤ B))
  (bC : Basis κ ℤ (C ⧸ torsion ℤ C))

omit [Module.Finite ℤ A] [Module.Finite ℤ B] in
/-- A linear map sends torsion elements to torsion elements. -/
theorem map_mem_torsion_int (f : A →ₗ[ℤ] B) {x : A} (hx : x ∈ torsion ℤ A) :
    f x ∈ torsion ℤ B := by
  obtain ⟨r, hr⟩ := (mem_torsion_iff x).1 hx
  exact (mem_torsion_iff _).2 ⟨r, by
    rw [Submonoid.smul_def, ← map_smul]
    exact (congrArg f hr).trans (map_zero f)⟩

omit [Module.Finite ℤ A] in
/-- **Covolumes in a short exact sequence.**  For an exact sequence `0 → A → B → C → 0` the
images of a basis of `A / tors A` and lifts of a basis of `C / tors C` have as many elements as a
basis of `B / tors B`, and the absolute value of their determinant there, multiplied by
`|tors B|`, is `|tors A| |tors C|`.  It is stated with the squared determinant, the determinant
of the Gram matrix of the coordinates, which needs no ordering. -/
theorem card_torsion_mul_det_of_exact (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) {a : α → A} {c : κ → B}
    (ha : ∀ i, mkQ (torsion ℤ A) (a i) = bA i)
    (hc : ∀ j, mkQ (torsion ℤ C) (g (c j)) = bC j) :
    let v := fun x => mkQ (torsion ℤ B) (Sum.elim (fun i => f (a i)) c x)
    Nonempty (α ⊕ κ ≃ γ) ∧
      ((bB.toMatrix v).transpose * bB.toMatrix v).det * (Nat.card (torsion ℤ B) : ℤ) ^ 2 =
        ((Nat.card (torsion ℤ A) : ℤ) * Nat.card (torsion ℤ C)) ^ 2 := by
  intro v
  classical
  have hgf : ∀ x, g (f x) = 0 := fun x =>
    LinearMap.mem_ker.1 (hfg ▸ LinearMap.mem_range_self f x)
  -- the linear map to `tors C` modulo the image of `tors B`
  let s : (C ⧸ torsion ℤ C) →ₗ[ℤ] C := bC.constr ℤ fun j => g (c j)
  have hs : ∀ y, mkQ (torsion ℤ C) (s y) = y := fun y =>
    LinearMap.congr_fun (bC.ext (f₁ := mkQ (torsion ℤ C) ∘ₗ s) (f₂ := LinearMap.id)
      fun j => by
        simp only [LinearMap.comp_apply, s, Basis.constr_basis, hc, LinearMap.id_apply]) y
  let π : C →ₗ[ℤ] torsion ℤ C :=
    (LinearMap.id - s ∘ₗ mkQ (torsion ℤ C)).codRestrict _ fun x => by
      rw [← Quotient.mk_eq_zero, ← mkQ_apply, LinearMap.sub_apply, map_sub, LinearMap.id_apply,
        LinearMap.comp_apply, hs, sub_self]
  have hπ : ∀ x, (π x : C) = x - s (mkQ (torsion ℤ C) x) := fun x => rfl
  have hπtor : ∀ x : torsion ℤ C, π (x : C) = x := fun x => by
    ext
    rw [hπ, mkQ_apply, (Quotient.mk_eq_zero _).2 x.2, map_zero, sub_zero]
  let G : torsion ℤ B →ₗ[ℤ] torsion ℤ C :=
    (g ∘ₗ (torsion ℤ B).subtype).codRestrict _ fun x => map_mem_torsion_int g x.2
  let L : B →ₗ[ℤ] torsion ℤ C ⧸ LinearMap.range G := mkQ _ ∘ₗ π ∘ₗ g
  have hL0 : torsion ℤ B ≤ LinearMap.ker L := fun x hx => by
    rw [LinearMap.mem_ker]
    simp only [L, LinearMap.comp_apply, mkQ_apply, Quotient.mk_eq_zero]
    exact ⟨⟨x, hx⟩, (hπtor ⟨g x, map_mem_torsion_int g hx⟩).symm⟩
  let Λ := (torsion ℤ B).liftQ L hL0
  have hΛ : Function.Surjective Λ := by
    intro y
    obtain ⟨t, rfl⟩ := mkQ_surjective _ y
    obtain ⟨x, hx⟩ := hg t
    exact ⟨mkQ _ x, by simp [Λ, L, hx, hπtor]⟩
  let N := span ℤ (Set.range v)
  have hsC : ∀ j, π (g (c j)) = 0 := fun j => by
    ext
    rw [hπ, hc, Basis.constr_basis, sub_self, ZeroMemClass.coe_zero]
  have hker : LinearMap.ker Λ = N := by
    apply le_antisymm
    · intro y hy
      obtain ⟨x, rfl⟩ := mkQ_surjective _ y
      rw [LinearMap.mem_ker] at hy
      simp only [Λ, L, mkQ_apply, liftQ_apply, LinearMap.comp_apply, Quotient.mk_eq_zero] at hy
      obtain ⟨t, ht⟩ := hy
      have ht' : g (t : B) = g x - s (mkQ (torsion ℤ C) (g x)) := congrArg Subtype.val ht
      set w := ∑ j, bC.repr (mkQ (torsion ℤ C) (g x)) j • c j with hw
      have hgw : g w = s (mkQ (torsion ℤ C) (g x)) := by
        simp [hw, s, Basis.constr_apply_fintype, Basis.equivFun_apply]
      have hmem : x - (t : B) - w ∈ LinearMap.range f := by
        rw [hfg, LinearMap.mem_ker, map_sub, map_sub, ht', hgw]
        abel
      obtain ⟨y, hy⟩ := hmem
      have hy' : mkQ (torsion ℤ B) (f y) ∈ N := by
        have e : y - ∑ i, bA.repr (mkQ _ y) i • a i ∈ torsion ℤ A := by
          rw [← Quotient.mk_eq_zero, ← mkQ_apply, map_sub, map_sum]
          simp only [map_zsmul, ha]
          rw [bA.sum_repr, sub_self]
        have e' := (Quotient.mk_eq_zero _).2 (map_mem_torsion_int f e)
        rw [← mkQ_apply, map_sub, map_sub, sub_eq_zero] at e'
        rw [e', map_sum, map_sum]
        refine sum_mem fun i _ => ?_
        rw [map_zsmul, map_zsmul]
        exact smul_mem _ _ (subset_span ⟨.inl i, rfl⟩)
      have hw' : mkQ (torsion ℤ B) w ∈ N := by
        rw [hw, map_sum]
        refine sum_mem fun j _ => ?_
        rw [map_zsmul]
        exact smul_mem _ _ (subset_span ⟨.inr j, rfl⟩)
      have hx : mkQ (torsion ℤ B) x = mkQ _ (f y) + mkQ _ w := by
        rw [hy, map_sub, map_sub, show mkQ (torsion ℤ B) (t : B) = 0 from
          (Quotient.mk_eq_zero _).2 t.2]
        abel
      rw [hx]
      exact add_mem hy' hw'
    · refine span_le.2 ?_
      rintro _ ⟨i | j, rfl⟩
      · simp [v, Λ, L, hgf]
      · simp [v, Λ, L, hsC]
  have hfC := finite_torsion_int C
  have hfB := finite_torsion_int B
  -- the index
  have hidx : Nat.card ((B ⧸ torsion ℤ B) ⧸ N) * Nat.card (LinearMap.range G) =
      Nat.card (torsion ℤ C) := by
    rw [← hker, Nat.card_congr (LinearMap.quotKerEquivOfSurjective Λ hΛ).toEquiv,
      mul_comm]
    exact (card_eq_card_quotient_mul_card (LinearMap.range G)).symm
  have hG : Nat.card (torsion ℤ B) = Nat.card (torsion ℤ A) * Nat.card (LinearMap.range G) := by
    rw [card_eq_card_quotient_mul_card (LinearMap.ker G),
      Nat.card_congr G.quotKerEquivRange.toEquiv]
    congr 1
    refine (Nat.card_congr (Equiv.ofBijective (fun x : torsion ℤ A =>
      (⟨⟨f x, map_mem_torsion_int f x.2⟩, by
        rw [LinearMap.mem_ker]; ext; exact hgf x⟩ : LinearMap.ker G)) ⟨?_, ?_⟩)).symm
    · intro x y h
      exact Subtype.ext (hf (congrArg (fun z => ((z.1 : torsion ℤ B) : B)) h))
    · rintro ⟨⟨b, hb⟩, hb'⟩
      have : g b = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hb')
      obtain ⟨x, rfl⟩ : b ∈ LinearMap.range f := by rw [hfg]; exact this
      obtain ⟨r, hr⟩ := (mem_torsion_iff _).1 hb
      refine ⟨⟨x, (mem_torsion_iff x).2 ⟨r, hf ?_⟩⟩, rfl⟩
      rw [Submonoid.smul_def, map_zsmul, map_zero]
      exact hr
  -- the family is independent and has full rank
  have hli : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro u hu
    have h0 : ∑ i, u (.inl i) • f (a i) + ∑ j, u (.inr j) • c j ∈ torsion ℤ B := by
      rw [← Quotient.mk_eq_zero, ← mkQ_apply, map_add, map_sum, map_sum]
      simpa [v, Fintype.sum_sum_type] using hu
    have h1 := map_mem_torsion_int g h0
    rw [← Quotient.mk_eq_zero, ← mkQ_apply] at h1
    simp only [map_add, map_sum, map_zsmul, hgf, smul_zero, Finset.sum_const_zero,
      zero_add, hc] at h1
    have hu₂ := Fintype.linearIndependent_iff.1 bC.linearIndependent _ h1
    rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun j => u (.inr j) • c j)
      fun j _ => by rw [hu₂ j, zero_smul], add_zero] at h0
    obtain ⟨r, hr⟩ := (mem_torsion_iff _).1 h0
    have h2 : mkQ (torsion ℤ A) (∑ i, u (.inl i) • a i) = 0 := by
      refine (Quotient.mk_eq_zero _).2 ((mem_torsion_iff _).2 ⟨r, hf ?_⟩)
      rw [Submonoid.smul_def, map_zsmul, map_sum, map_zero]
      simp only [map_zsmul]
      exact hr
    rw [map_sum] at h2
    simp only [map_zsmul, ha] at h2
    have hu₁ := Fintype.linearIndependent_iff.1 bA.linearIndependent _ h2
    rintro (i | j)
    exacts [hu₁ i, hu₂ j]
  have hquot : 0 < Nat.card ((B ⧸ torsion ℤ B) ⧸ N) :=
    Nat.pos_of_ne_zero fun h => by
      rw [h, zero_mul] at hidx
      exact (card_torsion_pos C).ne hidx
  have : Module.Free ℤ (B ⧸ torsion ℤ B) := Module.Free.of_basis bB
  let bN : Basis (α ⊕ κ) ℤ N := Basis.span hli
  obtain ⟨e⟩ : Nonempty (α ⊕ κ ≃ γ) := by
    have hfin : _root_.Finite ((B ⧸ torsion ℤ B) ⧸ N) := (Nat.card_pos_iff.1 hquot).2
    set k : ℤ := (Nat.card ((B ⧸ torsion ℤ B) ⧸ N) : ℤ) with hk
    have hk' : ∀ y, k • y ∈ N := fun y => by
      rw [← Quotient.mk_eq_zero, Quotient.mk_smul, hk, natCast_zsmul]
      exact card_nsmul_eq_zero'
    let m : (B ⧸ torsion ℤ B) →ₗ[ℤ] N := (k • LinearMap.id).codRestrict N fun y => hk' y
    have hm : Function.Injective m := fun x y h => by
      have h' : k • x = k • y := congrArg Subtype.val h
      refine bB.repr.injective (Finsupp.ext fun i => ?_)
      have := congrArg (fun w => bB.repr w i) h'
      simp only [map_zsmul, Finsupp.smul_apply, smul_eq_mul] at this
      exact mul_left_cancel₀ (by rw [hk]; exact_mod_cast hquot.ne') this
    have h₁ := LinearMap.finrank_le_finrank_of_injective hm
    have h₂ := Submodule.finrank_le N
    rw [finrank_eq_card_basis bN, finrank_eq_card_basis bB] at h₁ h₂
    exact ⟨Fintype.equivOfCardEq (le_antisymm h₂ h₁)⟩
  refine ⟨⟨e⟩, ?_⟩
  have hdet := Submodule.natAbs_det_basis_change bB N (bN.reindex e)
  have hmat : (bB.toMatrix v).submatrix id e.symm =
      bB.toMatrix ((↑) ∘ bN.reindex e) := by
    ext i j
    have hspan : ∀ x, ((bN x : N) : B ⧸ torsion ℤ B) = v x := fun x => Basis.coe_span_apply hli x
    simp [Basis.toMatrix_apply, hspan]
  rw [Basis.det_apply, ← hmat] at hdet
  have hgram : ((bB.toMatrix v).transpose * bB.toMatrix v).det =
      (((bB.toMatrix v).submatrix id e.symm).det : ℤ) ^ 2 := by
    rw [pow_two]
    conv_rhs => lhs; rw [← Matrix.det_transpose]
    rw [← Matrix.det_mul, Matrix.transpose_submatrix,
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.det_submatrix_equiv_self]
  rw [hgram, ← Int.natAbs_sq, hdet, ← mul_pow]
  congr 1
  norm_cast
  rw [hG, ← hidx]
  ring

omit [Module.Finite ℤ A] in
/-- **Covolumes in a two-step filtration.**  Let `K` be a subgroup of `B` with `B / K ≅ C` by `g`
and let `π : K → H` be onto with kernel the image of `A`.  Lifts of bases of the lattices of `A`,
`C` and `H` give as many vectors as a basis of `B / tors B`, and the square of their determinant
there times `|tors B| ^ 2` is `(|tors A| |tors C| |tors H|) ^ 2`. -/
theorem card_torsion_mul_det_of_filtration {K : Submodule ℤ B} {H : Type*} [AddCommGroup H]
    [Module.Finite ℤ H] {μ : Type*} [Fintype μ] [DecidableEq μ]
    (bH : Basis μ ℤ (H ⧸ torsion ℤ H)) {i : A →ₗ[ℤ] K} {π : K →ₗ[ℤ] H}
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hiπ : LinearMap.range i = LinearMap.ker π) (hg : Function.Surjective g)
    (hK : LinearMap.ker g = K) {a : α → A} {c : κ → B} {z : μ → K}
    (ha : ∀ x, mkQ (torsion ℤ A) (a x) = bA x)
    (hc : ∀ x, mkQ (torsion ℤ C) (g (c x)) = bC x)
    (hz : ∀ x, mkQ (torsion ℤ H) (π (z x)) = bH x) :
    let v := fun x => mkQ (torsion ℤ B)
      (Sum.elim (Sum.elim (fun y => (i (a y) : B)) c) (fun y => (z y : B)) x)
    Nonempty ((α ⊕ κ) ⊕ μ ≃ γ) ∧
      ((bB.toMatrix v).transpose * bB.toMatrix v).det * (Nat.card (torsion ℤ B) : ℤ) ^ 2 =
        ((Nat.card (torsion ℤ A) : ℤ) * Nat.card (torsion ℤ C) * Nat.card (torsion ℤ H)) ^ 2 := by
  intro v
  classical
  have hfreeK : Module.Free ℤ (K ⧸ torsion ℤ K) := Module.free_of_finite_type_torsion_free'
  let bK := Module.finBasis ℤ (K ⧸ torsion ℤ K)
  choose k hk using fun x => mkQ_surjective (torsion ℤ K) (bK x)
  obtain ⟨⟨e₁⟩, h₁⟩ := card_torsion_mul_det_of_exact (f := i) (g := π) bA bK bH hi hπ hiπ ha hz
  obtain ⟨⟨e₂⟩, h₂⟩ := card_torsion_mul_det_of_exact (f := K.subtype) (g := g) bK bB bC
    K.injective_subtype hg (by rw [range_subtype, hK]) hk hc
  let v₁ : α ⊕ μ → K ⧸ torsion ℤ K :=
    fun x => mkQ _ (Sum.elim (fun y => i (a y)) z x)
  let v₂ : _ ⊕ κ → B ⧸ torsion ℤ B :=
    fun x => mkQ _ (Sum.elim (fun y => (k y : B)) c x)
  let σ : (α ⊕ κ) ⊕ μ ≃ (α ⊕ μ) ⊕ κ :=
    ⟨Sum.elim (Sum.elim (fun y => .inl (.inl y)) .inr) (fun y => .inl (.inr y)),
      Sum.elim (Sum.elim (fun y => .inl (.inl y)) .inr) (fun y => .inl (.inr y)),
      by rintro ((_ | _) | _) <;> rfl, by rintro ((_ | _) | _) <;> rfl⟩
  have hcol : ∀ x : K, mkQ (torsion ℤ B) (x : B) =
      ∑ y, bK.repr (mkQ _ x) y • mkQ (torsion ℤ B) (k y : B) := by
    intro x
    have h : x - ∑ y, bK.repr (mkQ _ x) y • k y ∈ torsion ℤ K := by
      rw [← Quotient.mk_eq_zero, ← mkQ_apply, map_sub, map_sum]
      simp only [map_zsmul, hk]
      rw [bK.sum_repr, sub_self]
    have h' := (Quotient.mk_eq_zero _).2 (map_mem_torsion_int K.subtype h)
    rw [← mkQ_apply, map_sub, map_sub, sub_eq_zero, map_sum, map_sum] at h'
    rw [← Submodule.subtype_apply, h']
    exact Finset.sum_congr rfl fun y _ => by rw [map_zsmul, map_zsmul]; rfl
  have hv : bB.toMatrix v =
      (bB.toMatrix v₂ * Matrix.fromBlocks (bK.toMatrix v₁) 0 0 1).submatrix id σ := by
    have hl : ∀ (x : K) (j : γ), bB.repr (mkQ _ (x : B)) j =
        ∑ y, bB.repr (mkQ _ (k y : B)) j * bK.repr (mkQ _ x) y := fun x j => by
      rw [hcol, map_sum, Finsupp.finsetSum_apply]
      exact Finset.sum_congr rfl fun y _ => by
        rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    ext j ((y | y) | y)
    · rw [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, σ, Equiv.coe_fn_mk,
        Sum.elim_inl, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      exact hl (i (a y)) j
    · rw [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_sum_type]
      simp [σ, v, v₂, Basis.toMatrix_apply, Matrix.one_apply]
    · rw [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, σ, Equiv.coe_fn_mk,
        Sum.elim_inr, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      exact hl (z y) j
  refine ⟨⟨σ.trans ((e₁.sumCongr (Equiv.refl _)).trans e₂)⟩, ?_⟩
  have e := e₁.sumCongr (Equiv.refl κ)
  rw [hv, Matrix.transpose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.det_submatrix_equiv_self]
  set M₁ := Matrix.fromBlocks (bK.toMatrix v₁) 0 0 (1 : Matrix κ κ ℤ)
  set M₂ := bB.toMatrix v₂
  have hmul : ((M₂ * M₁).transpose * (M₂ * M₁)).det =
      (M₂.transpose * M₂).det * ((bK.toMatrix v₁).transpose * bK.toMatrix v₁).det := by
    have h : M₂ * M₁ = M₂.submatrix id e * M₁.submatrix e id := by
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
    have h' : ((M₁.submatrix e id).transpose * M₁.submatrix e id).det =
        ((bK.toMatrix v₁).transpose * bK.toMatrix v₁).det := by
      rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
        Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
      simp
    rw [← h', h, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (M₂.submatrix id e).transpose,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.transpose_submatrix M₂,
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.det_submatrix_equiv_self]
    ring
  have hne : (Nat.card (torsion ℤ K) : ℤ) ^ 2 ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (card_torsion_pos K).ne')
  refine mul_right_cancel₀ hne ?_
  change _ * _ = _ at h₁ h₂
  rw [hmul]
  calc _ = ((M₂.transpose * M₂).det * (Nat.card (torsion ℤ B) : ℤ) ^ 2) *
        (((bK.toMatrix v₁).transpose * bK.toMatrix v₁).det *
          (Nat.card (torsion ℤ K) : ℤ) ^ 2) := by ring
    _ = _ := (congrArg₂ (· * ·) h₂ h₁).trans (by ring)

end Module
