import Canon.Lemmas.QuantumGroup.FreeOrthogonal.ClebschGordan
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Converse
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.QParameter
import Canon.QuantumGroup.FreeOrthogonal
import Canon.QuantumGroup.Corepresentation

/-!
# Monoidally equivalent free orthogonal quantum groups have the same parameter

Let `u k` be corepresentations of a compact matrix quantum group with the fusion rules of
`SU(2)`. Then `End (u k ⊗ u k)` has dimension `k + 1` and `1 ⟶ u 1 ⊗ u 1` is spanned by one
morphism. A monoidal equivalence between `O⁺(F₁)` and `O⁺(F₂)` therefore matches the fundamental
corepresentations, hence the snake parameters `c / tr (F* F)`.
-/

open CategoryTheory MonoidalCategory Matrix TensorCat

namespace FreeOrth

universe u

variable {n : ℕ} {G : CompactMatrixQuantumGroup.{u} n}

/-- The categorical morphism spaces are the matrix intertwiner spaces. -/
noncomputable def homEquivIntertwiners (V W : UnitaryCorep G) :
    (V ⟶ W) ≃ₗ[ℂ] intertwiners V.mat W.mat where
  toFun f := ⟨UnitaryCorep.Hom.matrix f, f.2⟩
  invFun T := ⟨T.1, T.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Isomorphic corepresentations are unitarily isomorphic. -/
theorem exists_unitary_iso_of_iso {V W : UnitaryCorep G} (e : V ≅ W) :
    ∃ e' : V ≅ W, DaggerCategory.dagger e'.hom = e'.inv := by
  obtain ⟨U, hU, h₁, h₂⟩ := exists_unitary_intertwiner V.mat_mem_unitary W.mat_mem_unitary
    (T := UnitaryCorep.Hom.matrix e.hom) e.hom.2 (S := UnitaryCorep.Hom.matrix e.inv)
    (congrArg UnitaryCorep.Hom.matrix e.hom_inv_id) (congrArg UnitaryCorep.Hom.matrix e.inv_hom_id)
  exact ⟨⟨⟨U, hU⟩, ⟨Uᴴ, conjTranspose_mem_intertwiners V.mat_mem_unitary W.mat_mem_unitary hU⟩,
    UnitaryCorep.hom_ext h₁, UnitaryCorep.hom_ext h₂⟩, rfl⟩

/-- The dagger respects tensor products of intertwiners. -/
theorem dagger_tensorHom {V V' W W' : UnitaryCorep G} (f : V ⟶ V') (g : W ⟶ W') :
    DaggerCategory.dagger (f ⊗ₘ g) = DaggerCategory.dagger f ⊗ₘ DaggerCategory.dagger g :=
  UnitaryCorep.hom_ext (conjTranspose_finKron _ _)

/-- A corepresentation of nonzero dimension has a nonzero identity. -/
theorem id_ne_zero {V : UnitaryCorep G} (hV : V.dim ≠ 0) : 𝟙 V ≠ 0 := by
  intro h
  have := congrFun (congrFun (congrArg UnitaryCorep.Hom.matrix h) ⟨0, by omega⟩) ⟨0, by omega⟩
  simp at this

section Fusion

variable {u : ℕ → UnitaryCorep G} (hirr : ∀ k, (u k).IsIrreducible)
  (hne : ∀ k l, k ≠ l → IsEmpty (u k ≅ u l))
  (hfus : ∀ k l, Nonempty ((u k).tensor (u l) ≅
    UnitaryCorep.directSum fun j : Fin (min k l + 1) => u (k + l - 2 * (j : ℕ))))
include hirr hne

/-- Irreducible, pairwise non-isomorphic corepresentations form an irreducible family. -/
theorem isIrreducibleFamily_mat :
    IsIrreducibleFamily (σ := fun k => Fin (u k).dim) fun k => (u k).mat := by
  have hend : ∀ k, ∀ T ∈ intertwiners (u k).mat (u k).mat, ∃ a : ℂ, T = a • 1 := fun k T hT => by
    obtain ⟨a, ha⟩ := (hirr k).2 ⟨T, hT⟩
    exact ⟨a, congrArg UnitaryCorep.Hom.matrix ha⟩
  refine ⟨fun k => (u k).mat_mem_unitary,
    fun k => ⟨⟨0, Nat.pos_of_ne_zero (hirr k).1⟩⟩, hend, fun i j hij T hT => ?_⟩
  by_contra hT0
  obtain ⟨U, hU, h₁, h₂⟩ := exists_unitary_of_irreducible (u i).mat_mem_unitary
    (u j).mat_mem_unitary (hend i) (hend j) hT hT0
  exact (hne i j hij).false ⟨⟨U, hU⟩,
    ⟨Uᴴ, conjTranspose_mem_intertwiners (u i).mat_mem_unitary (u j).mat_mem_unitary hU⟩,
    UnitaryCorep.hom_ext h₁, UnitaryCorep.hom_ext h₂⟩

omit hirr hne in
/-- The unnumbered block diagonal matrix of a family of corepresentations is unitary. -/
theorem blockDiagonal'_mat_mem_unitary {N : ℕ} (f : Fin N → ℕ) :
    blockDiagonal' (fun j => (u (f j)).mat) ∈
      unitary (Matrix (Σ j, Fin (u (f j)).dim) (Σ j, Fin (u (f j)).dim) G.carrier) := by
  constructor <;> rw [star_eq_conjTranspose, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul,
    ← blockDiagonal'_one] <;> congr 1 <;> funext j
  · exact (u (f j)).mat_mem_unitary.1
  · exact (u (f j)).mat_mem_unitary.2

/-- Morphisms from a member into a sum of distinct members: one dimension if it occurs. -/
theorem finrank_hom_directSum {N : ℕ} {f : Fin N → ℕ} (hf : Function.Injective f) (a : Fin N) :
    Module.finrank ℂ (u (f a) ⟶ UnitaryCorep.directSum fun j => u (f j)) = 1 := by
  rw [(homEquivIntertwiners _ _).finrank_eq]
  change Module.finrank ℂ (intertwiners (u (f a)).mat
    ((blockDiagonal' fun j => (u (f j)).mat).submatrix finSigmaFinEquiv.symm
      finSigmaFinEquiv.symm)) = 1
  rw [finrank_intertwiners_submatrix finSigmaFinEquiv.symm]
  exact (isIrreducibleFamily_mat hirr hne).finrank_member_sum hf
    (blockDiagonal'_mat_mem_unitary f) blockIncl
    (blockIncl_mem_intertwiners fun j => (u (f j)).mat) blockIncl_conjTranspose_mul_self
    (fun _ _ h => blockIncl_conjTranspose_mul_of_ne h) sum_blockIncl a

/-- The endomorphisms of a sum of `N` distinct members form an `N`-dimensional space. -/
theorem finrank_end_directSum {N : ℕ} {f : Fin N → ℕ} (hf : Function.Injective f) :
    Module.finrank ℂ ((UnitaryCorep.directSum fun j => u (f j)) ⟶
      UnitaryCorep.directSum fun j => u (f j)) = N := by
  rw [(homEquivIntertwiners _ _).finrank_eq]
  change Module.finrank ℂ (intertwiners
    ((blockDiagonal' fun j => (u (f j)).mat).submatrix finSigmaFinEquiv.symm finSigmaFinEquiv.symm)
    ((blockDiagonal' fun j => (u (f j)).mat).submatrix finSigmaFinEquiv.symm
      finSigmaFinEquiv.symm)) = N
  have hB := blockDiagonal'_mat_mem_unitary (u := u) f
  have hR : (blockDiagonal' fun j => (u (f j)).mat).submatrix finSigmaFinEquiv.symm
      finSigmaFinEquiv.symm ∈
        unitary (Matrix (Fin (∑ j, (u (f j)).dim)) (Fin (∑ j, (u (f j)).dim)) G.carrier) :=
    UnitaryCorep.reindex_blockDiagonal'_mem_unitary (fun j => (u (f j)).mat)
      fun j => (u (f j)).mat_mem_unitary
  rw [finrank_intertwiners_submatrix finSigmaFinEquiv.symm,
    finrank_intertwiners_comm hR hB, finrank_intertwiners_submatrix finSigmaFinEquiv.symm,
    (isIrreducibleFamily_mat hirr hne).finrank_end_sum hf hB blockIncl
      (blockIncl_mem_intertwiners fun j => (u (f j)).mat) blockIncl_conjTranspose_mul_self
      (fun _ _ h => blockIncl_conjTranspose_mul_of_ne h) sum_blockIncl, Fintype.card_fin]

include hfus

/-- `End (u k ⊗ u k)` has dimension `k + 1`. -/
theorem finrank_end_tensor (k : ℕ) :
    Module.finrank ℂ (u k ⊗ u k ⟶ u k ⊗ u k) = k + 1 := by
  obtain ⟨e⟩ := hfus k k
  refine (Linear.homCongr ℂ e e).finrank_eq.trans ?_
  rw [finrank_end_directSum hirr hne ?_, min_self]
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  simp only [min_self] at hi hj
  exact Fin.ext (by simp only at h; omega)

/-- The morphisms `u 0 ⟶ u 1 ⊗ u 1` form a line. -/
theorem finrank_hom_one_tensor : Module.finrank ℂ (u 0 ⟶ u 1 ⊗ u 1) = 1 := by
  obtain ⟨e⟩ := hfus 1 1
  refine (Linear.homCongr ℂ (Iso.refl (u 0)) e).finrank_eq.trans ?_
  exact finrank_hom_directSum hirr hne (f := fun j : Fin (min 1 1 + 1) => 1 + 1 - 2 * (j : ℕ))
    (fun i j h => Fin.ext (by
      have hi := i.isLt
      have hj := j.isLt
      simp only at h hi hj
      omega)) ⟨1, by simp⟩

end Fusion

section Cup

open CompactMatrixQuantumGroup

/-- The column of a cup datum numbered row-major. -/
noncomputable def finColumn (D : CupData n) : Matrix (Fin (n * n)) (Fin 1) ℂ :=
  Matrix.of fun p _ => D.mat (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- The numbered column has norm one. -/
theorem finColumn_isometry (D : CupData n) : (finColumn D)ᴴ * finColumn D = 1 := by
  ext x y
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm,
    Subsingleton.elim x y, one_apply_eq]
  simpa [finColumn, Matrix.trace, Matrix.mul_apply, -finProdFinEquiv_symm_apply]
    using D.trace_eq_one

/-- The snake of a numbered column is the transpose of the conjugate times the matrix. -/
theorem column_snake (M : Matrix (Fin n) (Fin n) ℂ) :
    letI R : Matrix (Fin (n * n)) (Fin 1) ℂ :=
      Matrix.of fun p _ => M (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
    castMat (one_mul n) * finKron Rᴴ (1 : Matrix (Fin n) (Fin n) ℂ) *
      castMat (mul_assoc n n n).symm * finKron (1 : Matrix (Fin n) (Fin n) ℂ) R *
        castMat (mul_one n).symm = (M.map (starRingEnd ℂ) * M)ᵀ := by
  simp only [Matrix.mul_assoc]
  rw [castMat_mul, mul_castMat, castMat_mul]
  ext j i
  have hrow : Fin.cast (one_mul n).symm j = finProdFinEquiv ((0 : Fin 1), j) := by
    ext; simp [finProdFinEquiv_apply_val]
  have hcol : Fin.cast (mul_one n).symm i = finProdFinEquiv (i, (0 : Fin 1)) := by
    ext; simp [finProdFinEquiv_apply_val]
  have key : ∀ a b e : Fin n,
      Fin.cast (mul_assoc n n n) (finProdFinEquiv (finProdFinEquiv (a, b), e)) =
        finProdFinEquiv (a, finProdFinEquiv (b, e)) := by
    intro a b e
    refine Fin.ext ?_
    simp only [Fin.val_cast, finProdFinEquiv_apply_val]
    ring
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, id_eq, hrow, hcol]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [← Equiv.sum_comp finProdFinEquiv (fun q : Fin (n * n) => _), Fintype.sum_prod_type,
    key, finKron_apply, conjTranspose_apply, Matrix.of_apply, Equiv.symm_apply_apply,
    one_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul]
  simp [Matrix.mul_apply]

/-- The snake of the numbered column is the parameter. -/
theorem finColumn_snake (D : CupData n) :
    castMat (one_mul n) * finKron (finColumn D)ᴴ (1 : Matrix (Fin n) (Fin n) ℂ) *
      castMat (mul_assoc n n n).symm * finKron (1 : Matrix (Fin n) (Fin n) ℂ) (finColumn D) *
        castMat (mul_one n).symm = (D.beta : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) :=
  (column_snake D.mat).trans (by rw [D.conj_mul, transpose_smul, transpose_one])

/-- For a unitary `w` with `w F = F w̄` the vector of `F` is fixed by `w ⊗ w`. -/
theorem finColumn_intertwine {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {w : Matrix (Fin n) (Fin n) A} (hu : w * wᴴ = 1) {F : Matrix (Fin n) (Fin n) ℂ}
    (hrel : w * F.map (algebraMap ℂ A) = F.map (algebraMap ℂ A) * w.map star) (D : CupData n)
    {z : ℂ} (hz : D.mat = z • Fᵀ) :
    scalarMat A (finColumn D) * (1 : Matrix (Fin 1) (Fin 1) A) =
      finKron w w * scalarMat A (finColumn D) := by
  have hu' : ∀ i j, ∑ a, w i a * star (w j a) = (1 : Matrix (Fin n) (Fin n) A) i j := fun i j => by
    simpa [Matrix.mul_apply] using congrFun (congrFun hu i) j
  have hrel' : ∀ j a, ∑ b, w j b * algebraMap ℂ A (F b a) =
      ∑ b, algebraMap ℂ A (F j b) * star (w b a) := fun j a => by
    simpa [Matrix.mul_apply] using congrFun (congrFun hrel j) a
  rw [Matrix.mul_one]
  ext p x
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [finKron_apply, scalarMat_apply, finColumn, Matrix.of_apply, Equiv.symm_apply_apply,
    hz, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, map_mul, mul_assoc]
  calc algebraMap ℂ A z * algebraMap ℂ A (F j i)
      = algebraMap ℂ A z * ∑ a, w i a * ∑ b, algebraMap ℂ A (F j b) * star (w b a) := by
        congr 1
        simp only [Finset.mul_sum, ← mul_assoc, ← Algebra.commutes]
        rw [Finset.sum_comm]
        simp only [mul_assoc, ← Finset.mul_sum, hu', one_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, if_true]
    _ = _ := by
        simp only [← hrel', Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [← mul_assoc, Algebra.commutes z, mul_assoc, ← mul_assoc (algebraMap ℂ A z),
          Algebra.commutes z, mul_assoc]

/-- The cup vector of an admissible matrix intertwines `1` with `u ⊗ u`, is isometric, and has
snake parameter `c / tr (F* F)`. -/
theorem exists_hasSnake_fundamental [NeZero n] (F : GL (Fin n) ℂ) (c : ℝ) (hc : c ≠ 0)
    (hF : IsAdmissibleParameter F c) :
    ∃ s : 𝟙_ (UnitaryCorep (freeOrthogonal F)) ⟶
        UnitaryCorep.fundamental (freeOrthogonal F) ⊗ UnitaryCorep.fundamental (freeOrthogonal F),
      HasSnake (UnitaryCorep.fundamental (freeOrthogonal F)) s
        ((c / ((F : Matrix (Fin n) (Fin n) ℂ)ᴴ * (F : Matrix (Fin n) (Fin n) ℂ)).trace.re : ℝ) :
          ℂ) := by
  set D := CupData.ofAdmissible (F : Matrix (Fin n) (Fin n) ℂ) c hc hF
  obtain ⟨z, -, hz⟩ := CupData.exists_ofAdmissible_mat (F : Matrix (Fin n) (Fin n) ℂ) c hc hF
  obtain ⟨hu, hrel⟩ := FreeOrthogonal.fundMatrix_spec F
  exact ⟨⟨finColumn D, finColumn_intertwine hu.2 hrel D hz⟩,
    UnitaryCorep.hom_ext (finColumn_isometry D),
    UnitaryCorep.hom_ext (finColumn_snake D)⟩

end Cup

section Main

open CompactMatrixQuantumGroup

/-- Monoidally equivalent `O⁺(F₁)` and `O⁺(F₂)` have the same ratio `tr (F* F) / c`. -/
theorem trace_div_eq_of_isMonoidallyEquivalent {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (F₁ : GL (Fin n₁) ℂ) (F₂ : GL (Fin n₂) ℂ) (c₁ c₂ : ℝ) (hF₁ : IsAdmissibleParameter F₁ c₁)
    (hF₂ : IsAdmissibleParameter F₂ c₂)
    {u₁ : ℕ → UnitaryCorep (freeOrthogonal F₁)} (hirr₁ : ∀ k, (u₁ k).IsIrreducible)
    (hne₁ : ∀ k l, k ≠ l → IsEmpty (u₁ k ≅ u₁ l))
    (hone₁ : u₁ 1 = UnitaryCorep.fundamental (freeOrthogonal F₁))
    (hfus₁ : ∀ k l, Nonempty ((u₁ k).tensor (u₁ l) ≅
      UnitaryCorep.directSum fun j : Fin (min k l + 1) => u₁ (k + l - 2 * (j : ℕ))))
    {u₂ : ℕ → UnitaryCorep (freeOrthogonal F₂)} (hirr₂ : ∀ k, (u₂ k).IsIrreducible)
    (hne₂ : ∀ k l, k ≠ l → IsEmpty (u₂ k ≅ u₂ l))
    (hall₂ : ∀ v : UnitaryCorep (freeOrthogonal F₂), v.IsIrreducible → ∃ k, Nonempty (v ≅ u₂ k))
    (hzero₂ : u₂ 0 = UnitaryCorep.trivial (freeOrthogonal F₂))
    (hone₂ : u₂ 1 = UnitaryCorep.fundamental (freeOrthogonal F₂))
    (hfus₂ : ∀ k l, Nonempty ((u₂ k).tensor (u₂ l) ≅
      UnitaryCorep.directSum fun j : Fin (min k l + 1) => u₂ (k + l - 2 * (j : ℕ))))
    (h : IsMonoidallyEquivalent (freeOrthogonal F₁) (freeOrthogonal F₂)) :
    ((F₁ : Matrix (Fin n₁) (Fin n₁) ℂ)ᴴ * (F₁ : Matrix (Fin n₁) (Fin n₁) ℂ)).trace.re / c₁ =
      ((F₂ : Matrix (Fin n₂) (Fin n₂) ℂ)ᴴ * (F₂ : Matrix (Fin n₂) (Fin n₂) ℂ)).trace.re / c₂ := by
  have : NeZero n₁ := ⟨by omega⟩
  have : NeZero n₂ := ⟨by omega⟩
  have hc₁ := ne_zero_of_mul_conj ((Matrix.isUnit_iff_isUnit_det _).mp F₁.isUnit) hF₁
  have hc₂ := ne_zero_of_mul_conj ((Matrix.isUnit_iff_isUnit_det _).mp F₂.isUnit) hF₂
  obtain ⟨E, hmon, hadd, hlin, heq, hunit⟩ := h
  set X := UnitaryCorep.fundamental (freeOrthogonal F₁)
  set Y := UnitaryCorep.fundamental (freeOrthogonal F₂)
  obtain ⟨s, hs⟩ := exists_hasSnake_fundamental F₁ c₁ hc₁ hF₁
  obtain ⟨t, ht⟩ := exists_hasSnake_fundamental F₂ c₂ hc₂ hF₂
  have hX : 𝟙 X ≠ 0 := id_ne_zero (show n₁ ≠ 0 by omega)
  have hEX : (E.obj X).IsIrreducible := by
    refine ⟨fun h0 => hX (E.map_injective (UnitaryCorep.hom_ext ?_)), fun f => ?_⟩
    · ext i
      exact (Fin.cast h0 i).elim0
    · obtain ⟨g, rfl⟩ := E.map_surjective f
      obtain ⟨a, rfl⟩ := (hone₁ ▸ hirr₁ 1 : X.IsIrreducible).2 g
      exact ⟨a, by rw [E.map_smul, E.map_id]⟩
  obtain ⟨k, ⟨e⟩⟩ := hall₂ _ hEX
  have hk : k = 1 := by
    have h₂ := finrank_end_tensor hirr₂ hne₂ hfus₂ k
    have h₁ := finrank_end_tensor hirr₁ hne₁ hfus₁ 1
    rw [hone₁] at h₁
    rw [← finrank_end_tensor_eq E e, h₁] at h₂
    omega
  subst hk
  rw [hone₂] at e
  obtain ⟨e', he'⟩ := exists_unitary_iso_of_iso e
  have hone : 𝟙 (𝟙_ (UnitaryCorep (freeOrthogonal F₂))) ≠ 0 := id_ne_zero Nat.one_ne_zero
  have hspan : ∀ r : 𝟙_ (UnitaryCorep (freeOrthogonal F₂)) ⟶ Y ⊗ Y, ∃ z : ℂ, r = z • t := by
    have hdim := finrank_hom_one_tensor hirr₂ hne₂ hfus₂
    rw [hzero₂, hone₂] at hdim
    have ht0 : t ≠ 0 := by
      intro ht0
      have := ht.isometry
      rw [ht0, Limits.zero_comp] at this
      exact hone this.symm
    intro r
    obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_nonzero' t ht0).mp hdim r
    exact ⟨z, hz.symm⟩
  have hβ := HasSnake.eq_of_functor hunit (fun f g => dagger_tensorHom f g)
    (id_ne_zero (show n₂ ≠ 0 by omega)) hone e' he' hs ht hspan
  rw [Complex.ofReal_inj] at hβ
  rw [← inv_div, hβ, inv_div]

end Main

end FreeOrth
