/-
The torsion of a complex of matrices under a change of the index types and for block diagonal
matrices.
-/
import Canon.Lemmas.Torsion.MappingCone
import Canon.Lemmas.Torsion.MatrixComplex
import Canon.Lemmas.Torsion.Multiplicative
import Canon.Lemmas.Torsion.TwoTerm
import Mathlib.Data.Matrix.Block

/-!
# Reindexed and block diagonal complexes of matrices

* `Torsion.acyclicTorsion_matrixComplex_of_eq`: equal sequences of matrices give the same
  acyclicity and the same torsion.
* `Torsion.acyclicTorsion_matrixComplex_submatrix`: renaming the indices of a complex of matrices
  along bijections changes neither acyclicity nor the torsion.
* `Torsion.acyclicTorsion_matrixComplex_fromBlocks`: the complex of the block diagonal matrices
  with blocks `A n` and `B n` is the direct sum of the complexes of the `A n` and of the `B n`; it
  is acyclic exactly when both are, and its torsion is, up to the sign, the product of the two
  torsions.

The second statement is the multiplicativity of the torsion (`Torsion.torsion_eq_mul_of_exact`)
for the split short exact sequence of the inclusion of the first summand and the projection to
the second.
-/

namespace Torsion

universe u

variable {F : Type u} [Field F]

/-- Equal sequences of matrices have the same complex: the same acyclicity and, for the same
order of the standard bases, the same torsion. -/
theorem acyclicTorsion_matrixComplex_of_eq {ι : ℕ → Type} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] {M₁ M₂ : ∀ n, Matrix (ι n) (ι (n + 1)) F} (h : M₁ = M₂)
    (h₁ : ∀ n, M₁ n * M₁ (n + 1) = 0) (h₂ : ∀ n, M₂ n * M₂ (n + 1) = 0) {N : ℕ → ℕ}
    (e : ∀ n, ι n ≃ Fin (N n)) :
    ((matrixComplex M₁ h₁).Acyclic ↔ (matrixComplex M₂ h₂).Acyclic) ∧
      acyclicTorsion (matrixComplex M₁ h₁) (matrixBasis M₁ h₁ e) =
        acyclicTorsion (matrixComplex M₂ h₂) (matrixBasis M₂ h₂ e) := by
  subst h
  exact ⟨Iff.rfl, rfl⟩

/-- **Renaming the indices.**  Let `M n` be a complex of matrices indexed by the types `ι n` and
`g n : κ n ≃ ι n` bijections.  The complex of the matrices `(M n).submatrix (g n) (g (n + 1))`,
indexed by the types `κ n`, is acyclic exactly when the complex of the `M n` is, and its torsion
for the order `e` of the standard basis is the torsion of the complex of the `M n` for the
order that `e` induces on the types `ι n`. -/
theorem acyclicTorsion_matrixComplex_submatrix {ι κ : ℕ → Type} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
    (M : ∀ n, Matrix (ι n) (ι (n + 1)) F) (hM : ∀ n, M n * M (n + 1) = 0)
    (g : ∀ n, κ n ≃ ι n)
    (hM' : ∀ n, (M n).submatrix (g n) (g (n + 1)) *
      (M (n + 1)).submatrix (g (n + 1)) (g (n + 1 + 1)) = 0)
    {N : ℕ → ℕ} (e : ∀ n, κ n ≃ Fin (N n)) (m : ℕ) (hm : ∀ i, m < i → N i = 0) :
    ((matrixComplex (fun n => (M n).submatrix (g n) (g (n + 1))) hM').Acyclic ↔
        (matrixComplex M hM).Acyclic) ∧
      acyclicTorsion (matrixComplex (fun n => (M n).submatrix (g n) (g (n + 1))) hM')
          (matrixBasis _ _ e) =
        acyclicTorsion (matrixComplex M hM)
          (matrixBasis M hM fun n => (g n).symm.trans (e n)) := by
  let f : ∀ i, (ι i → F) ≃ₗ[F] (κ i → F) := fun i => LinearEquiv.funCongrLeft F F (g i)
  have hf : ∀ i (x : ι (i + 1) → F), f i ((M i).mulVec x) =
      ((M i).submatrix (g i) (g (i + 1))).mulVec (f (i + 1) x) := by
    intro i x
    rw [Matrix.submatrix_mulVec_equiv]
    funext k
    change (M i).mulVec x (g i k) = (M i).mulVec _ (g i k)
    congr 1
    funext l
    change x l = x (g (i + 1) ((g (i + 1)).symm l))
    rw [Equiv.apply_symm_apply]
  have h := acyclicTorsion_eq_of_linearEquiv
    (C := matrixComplex (fun n => (M n).submatrix (g n) (g (n + 1))) hM')
    (C' := matrixComplex M hM) (matrixBasis M hM fun n => (g n).symm.trans (e n)) f
    (fun i x => (congrArg (f i) (matrixComplex_d_apply M hM i x)).trans
      ((hf i x).trans (matrixComplex_d_apply
        (fun n => (M n).submatrix (g n) (g (n + 1))) hM' i (f (i + 1) x)).symm)) m hm
  have hb : ((fun i => (matrixBasis M hM (fun n => (g n).symm.trans (e n)) i).map (f i)) :
      ∀ i, Module.Basis (Fin (N i)) F
        ((matrixComplex (fun n => (M n).submatrix (g n) (g (n + 1))) hM').X i)) =
      matrixBasis _ _ e := by
    funext i
    refine Module.Basis.eq_of_apply_eq fun j => ?_
    refine Eq.trans ?_ (matrixBasis_apply (fun n => (M n).submatrix (g n) (g (n + 1))) hM'
      e i j).symm
    refine (Module.Basis.map_apply _ _ _).trans ?_
    refine (congrArg (f i) (matrixBasis_apply M hM (fun n => (g n).symm.trans (e n)) i j)).trans
      ?_
    funext k
    change (Pi.single (((g i).symm.trans (e i)).symm j) (1 : F) : ι i → F) (g i k) =
      (Pi.single ((e i).symm j) (1 : F) : κ i → F) k
    simp [Pi.single_apply]
  have h' := h.trans (congrArg (acyclicTorsion _) hb)
  refine ⟨?_, h'.symm⟩
  have h1 := acyclicTorsion_eq_zero_iff (matrixBasis M hM fun n => (g n).symm.trans (e n)) m hm
  have h2 := acyclicTorsion_eq_zero_iff
    (matrixBasis (fun n => (M n).submatrix (g n) (g (n + 1))) hM' e) m hm
  rw [h'] at h1
  exact not_iff_not.1 (h2.symm.trans h1)

/-- **The torsion of a direct sum.**  Let `A n` and `B n` be two complexes of matrices, indexed
by the types `α n` and `β n`, that vanish above degree `m`.  The complex of the block diagonal
matrices with the blocks `A n` and `B n`, indexed by the disjoint unions `α n ⊕ β n`, is
acyclic exactly when both complexes are, and its torsion in the standard bases, in any order,
is the product of the torsions of the two complexes, in any orders, up to the sign. -/
theorem acyclicTorsion_matrixComplex_fromBlocks {α β : ℕ → Type} [∀ n, Fintype (α n)]
    [∀ n, DecidableEq (α n)] [∀ n, Fintype (β n)] [∀ n, DecidableEq (β n)]
    (A : ∀ n, Matrix (α n) (α (n + 1)) F) (hA : ∀ n, A n * A (n + 1) = 0)
    (B : ∀ n, Matrix (β n) (β (n + 1)) F) (hB : ∀ n, B n * B (n + 1) = 0)
    (hAB : ∀ n, Matrix.fromBlocks (A n) 0 0 (B n) *
      Matrix.fromBlocks (A (n + 1)) 0 0 (B (n + 1)) = 0)
    {N Na Nb : ℕ → ℕ} (e : ∀ n, α n ⊕ β n ≃ Fin (N n)) (ea : ∀ n, α n ≃ Fin (Na n))
    (eb : ∀ n, β n ≃ Fin (Nb n)) (m : ℕ) (hm : ∀ i, m < i → N i = 0) :
    ((matrixComplex (fun n => Matrix.fromBlocks (A n) 0 0 (B n)) hAB).Acyclic ↔
        (matrixComplex A hA).Acyclic ∧ (matrixComplex B hB).Acyclic) ∧
      (acyclicTorsion (matrixComplex (fun n => Matrix.fromBlocks (A n) 0 0 (B n)) hAB)
            (matrixBasis _ _ e) =
          acyclicTorsion (matrixComplex A hA) (matrixBasis A hA ea) *
            acyclicTorsion (matrixComplex B hB) (matrixBasis B hB eb) ∨
        acyclicTorsion (matrixComplex (fun n => Matrix.fromBlocks (A n) 0 0 (B n)) hAB)
            (matrixBasis _ _ e) =
          -(acyclicTorsion (matrixComplex A hA) (matrixBasis A hA ea) *
            acyclicTorsion (matrixComplex B hB) (matrixBasis B hB eb))) := by
  classical
  -- the block diagonal matrices act on the two summands separately
  have key : ∀ (i : ℕ) (x : α (i + 1) → F) (y : β (i + 1) → F),
      (Matrix.fromBlocks (A i) 0 0 (B i)).mulVec (Sum.elim x y) =
        Sum.elim ((A i).mulVec x) ((B i).mulVec y) := by
    intro i x y
    rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hsplit : ∀ {i : ℕ} (y : α i ⊕ β i → F),
      y = Sum.elim (fun a => y (Sum.inl a)) (fun b => y (Sum.inr b)) := by
    intro i y
    funext s
    cases s <;> rfl
  -- acyclicity
  have hiff : (matrixComplex (fun n => Matrix.fromBlocks (A n) 0 0 (B n)) hAB).Acyclic ↔
      (matrixComplex A hA).Acyclic ∧ (matrixComplex B hB).Acyclic := by
    rw [acyclic_matrixComplex_iff_forall_exists, acyclic_matrixComplex_iff_forall_exists,
      acyclic_matrixComplex_iff_forall_exists]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨⟨fun x => ?_, fun i x hx => ?_⟩, ⟨fun x => ?_, fun i x hx => ?_⟩⟩
      · obtain ⟨y, hy⟩ := h0 (Sum.elim x 0)
        rw [hsplit y, key] at hy
        exact ⟨_, congrArg (fun v : α 0 ⊕ β 0 → F => fun a => v (Sum.inl a)) hy⟩
      · have hx' : (Matrix.fromBlocks (A i) 0 0 (B i)).mulVec (Sum.elim x 0) = 0 := by
          rw [key, hx, Matrix.mulVec_zero]
          funext s
          cases s <;> rfl
        obtain ⟨y, hy⟩ := h1 i _ hx'
        rw [hsplit y, key] at hy
        exact ⟨_, congrArg (fun v : α (i + 1) ⊕ β (i + 1) → F => fun a => v (Sum.inl a)) hy⟩
      · obtain ⟨y, hy⟩ := h0 (Sum.elim 0 x)
        rw [hsplit y, key] at hy
        exact ⟨_, congrArg (fun v : α 0 ⊕ β 0 → F => fun b => v (Sum.inr b)) hy⟩
      · have hx' : (Matrix.fromBlocks (A i) 0 0 (B i)).mulVec (Sum.elim 0 x) = 0 := by
          rw [key, hx, Matrix.mulVec_zero]
          funext s
          cases s <;> rfl
        obtain ⟨y, hy⟩ := h1 i _ hx'
        rw [hsplit y, key] at hy
        exact ⟨_, congrArg (fun v : α (i + 1) ⊕ β (i + 1) → F => fun b => v (Sum.inr b)) hy⟩
    · rintro ⟨⟨hA0, hA1⟩, ⟨hB0, hB1⟩⟩
      refine ⟨fun x => ?_, fun i x hx => ?_⟩
      · obtain ⟨y₁, hy₁⟩ := hA0 (fun a => x (Sum.inl a))
        obtain ⟨y₂, hy₂⟩ := hB0 (fun b => x (Sum.inr b))
        exact ⟨Sum.elim y₁ y₂, by rw [key, hy₁, hy₂, ← hsplit x]⟩
      · rw [hsplit x, key] at hx
        have h1 : (A i).mulVec (fun a => x (Sum.inl a)) = 0 :=
          congrArg (fun v : α i ⊕ β i → F => fun a => v (Sum.inl a)) hx
        have h2 : (B i).mulVec (fun b => x (Sum.inr b)) = 0 :=
          congrArg (fun v : α i ⊕ β i → F => fun b => v (Sum.inr b)) hx
        obtain ⟨y₁, hy₁⟩ := hA1 i _ h1
        obtain ⟨y₂, hy₂⟩ := hB1 i _ h2
        exact ⟨Sum.elim y₁ y₂, by rw [key, hy₁, hy₂, ← hsplit x]⟩
  refine ⟨hiff, ?_⟩
  by_cases hC : (matrixComplex (fun n => Matrix.fromBlocks (A n) 0 0 (B n)) hAB).Acyclic
  swap
  · -- both sides vanish
    left
    rw [acyclicTorsion_of_not_acyclic _ hC]
    by_cases hCA : (matrixComplex A hA).Acyclic
    · have hCB : ¬ (matrixComplex B hB).Acyclic := fun h => hC (hiff.2 ⟨hCA, h⟩)
      rw [acyclicTorsion_of_not_acyclic _ hCB, mul_zero]
    · rw [acyclicTorsion_of_not_acyclic _ hCA, zero_mul]
  obtain ⟨hCA, hCB⟩ := hiff.1 hC
  -- the numbers of basis vectors
  have hN : ∀ i, N i = Na i + Nb i := fun i => by
    have h := Fintype.card_congr ((e i).symm.trans ((Equiv.sumCongr (ea i) (eb i)).trans
      finSumFinEquiv))
    rwa [Fintype.card_fin, Fintype.card_fin] at h
  have hm' : ∀ i, m < i → Na i + Nb i = 0 := fun i hi => by rw [← hN i, hm i hi]
  -- the split short exact sequence
  let fl : ∀ n, (α n → F) →ₗ[F] (α n ⊕ β n → F) := fun n =>
    (LinearEquiv.sumArrowLequivProdArrow (α n) (β n) F F).symm.toLinearMap ∘ₗ
      LinearMap.inl F (α n → F) (β n → F)
  let gl : ∀ n, (α n ⊕ β n → F) →ₗ[F] (β n → F) := fun n =>
    LinearMap.snd F (α n → F) (β n → F) ∘ₗ
      (LinearEquiv.sumArrowLequivProdArrow (α n) (β n) F F).toLinearMap
  have hfl : ∀ n (x : α n → F), fl n x = Sum.elim x (0 : β n → F) := fun _ _ => rfl
  have hgl : ∀ n (y : α n ⊕ β n → F), gl n y = fun b => y (Sum.inr b) := fun _ _ => rfl
  let f := matrixComplexHom A hA (fun n => Matrix.fromBlocks (A n) 0 0 (B n)) hAB fl
    (fun n x => by rw [hfl, hfl, key, Matrix.mulVec_zero])
  let g := matrixComplexHom (fun n => Matrix.fromBlocks (A n) 0 0 (B n)) hAB B hB gl
    (fun n x => by
      have hx := congrArg (Matrix.fromBlocks (A n) 0 0 (B n)).mulVec (hsplit x)
      rw [key] at hx
      rw [hgl, hgl, hx]
      rfl)
  have hfx : ∀ i (x : α i → F), (f.f i).hom x = Sum.elim x (0 : β i → F) := fun _ _ => rfl
  have hgx : ∀ i (y : α i ⊕ β i → F), (g.f i).hom y = fun b => y (Sum.inr b) := fun _ _ => rfl
  have hf : ∀ i, Function.Injective (f.f i).hom := by
    intro i x y hxy
    have h := (hfx i x).symm.trans (hxy.trans (hfx i y))
    exact congrArg (fun v : α i ⊕ β i → F => fun a => v (Sum.inl a)) h
  have hg : ∀ i, Function.Surjective (g.f i).hom := fun i y => ⟨Sum.elim 0 y, hgx i _⟩
  have hex : ∀ i, LinearMap.range (f.f i).hom = LinearMap.ker (g.f i).hom := by
    intro i
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      exact (hgx i _).trans (congrArg (fun v : α i ⊕ β i → F => fun b => v (Sum.inr b)) (hfx i x))
    · intro hy
      rw [LinearMap.mem_ker] at hy
      have h1 : (fun b => y (Sum.inr b)) = (0 : β i → F) := (hgx i y).symm.trans hy
      refine ⟨fun a => y (Sum.inl a), (hfx i _).trans ?_⟩
      rw [← h1]
      exact (hsplit y).symm
  -- the bases
  let e₀ : ∀ n, α n ⊕ β n ≃ Fin (Na n + Nb n) := fun n =>
    (Equiv.sumCongr (ea n) (eb n)).trans finSumFinEquiv
  let c := matrixBasis (fun n => Matrix.fromBlocks (A n) 0 0 (B n)) hAB e₀
  let l : ∀ i, Fin (Nb i) → (matrixComplex (fun n => Matrix.fromBlocks (A n) 0 0 (B n)) hAB).X i :=
    fun i j => Pi.single (Sum.inr ((eb i).symm j)) (1 : F)
  have hl : ∀ i j, (g.f i).hom (l i j) = matrixBasis B hB eb i j := by
    intro i j
    rw [matrixBasis_apply]
    refine (hgx i _).trans ?_
    funext b
    simp only [l, Pi.single_apply, Sum.inr.injEq]
  have hc : ∀ i, bracket (c i)
      (Fin.append (fun j => (f.f i).hom (matrixBasis A hA ea i j)) (l i)) = 1 := by
    intro i
    have hfun : Fin.append (fun j => (f.f i).hom (matrixBasis A hA ea i j)) (l i) = ⇑(c i) := by
      funext x
      refine Fin.addCases (fun j => ?_) (fun j => ?_) x
      · rw [Fin.append_left, matrixBasis_apply, matrixBasis_apply]
        refine (hfx i _).trans ?_
        have he : (e₀ i).symm (Fin.castAdd (Nb i) j) = Sum.inl ((ea i).symm j) := by
          rw [Equiv.symm_apply_eq]
          simp [e₀]
        rw [he]
        funext s
        cases s <;> simp [Pi.single_apply]
      · rw [Fin.append_right, matrixBasis_apply]
        have he : (e₀ i).symm (Fin.natAdd (Na i) j) = Sum.inr ((eb i).symm j) := by
          rw [Equiv.symm_apply_eq]
          simp [e₀]
        rw [he]
    rw [hfun]
    unfold bracket
    rw [dif_pos rfl]
    exact (c i).det_self
  have hmul := torsion_eq_mul_of_exact f g hf hg hex (matrixBasis A hA ea) (matrixBasis B hB eb)
    c l hl hc (emptyHomologyBasis _ hCA) (emptyHomologyBasis _ hC) (emptyHomologyBasis _ hCB) m
    hm'
  rw [← acyclicTorsion_eq_torsion, ← acyclicTorsion_eq_torsion, ← acyclicTorsion_eq_torsion]
    at hmul
  have hre := acyclicTorsion_matrixComplex_reorder (fun n => Matrix.fromBlocks (A n) 0 0 (B n))
    hAB e₀ e m hm'
  rcases neg_one_pow_eq_or F (∑ i ∈ Finset.range (m + 1),
      (∑ j ∈ Finset.range (i + 1), Nb j) * ∑ j ∈ Finset.range i, Na j) with hsign | hsign
  · rw [hsign, one_mul] at hmul
    rcases hre with h | h
    · exact Or.inl (h.trans hmul)
    · exact Or.inr (h.trans (congrArg Neg.neg hmul))
  · rw [hsign, neg_one_mul] at hmul
    rcases hre with h | h
    · exact Or.inr (h.trans hmul)
    · exact Or.inl (h.trans ((congrArg Neg.neg hmul).trans (neg_neg _)))

end Torsion
