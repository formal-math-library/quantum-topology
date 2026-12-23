import Canon.Lemmas.Quantum.NLTS.Tanner.SquareComplex
import Canon.Lemmas.Quantum.NLTS.Tanner.LocalSpaces
import Canon.Lemmas.Quantum.NLTS.BinaryExpansion
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Quantum Tanner codes cluster approximate code words

The check matrices of a quantum Tanner code on the square complex of `α, β : ι → G`: the products
of rows of `HA, HB` at the corners `g` and `α a * g * β b`, and of `HA', HB'` at the corners
`α a * g` and `g * β b`. They are orthogonal and sparse, and the small-set expansion gives
clustering of both sides, hence linear distance.

## Main results

* `QuantumTanner.evenChecks_mul_transpose_oddChecks`: the code is a CSS code.
* `QuantumTanner.isClustering_even`, `QuantumTanner.isClustering_odd`: clustering of both sides.
-/

open Finset Matrix

namespace QuantumTanner

variable {F G ι ρ ρ' σ σ' : Type*} [Field F] [DecidableEq F] [DecidableEq G]

/-- The checks of `H ⊗ K` placed at every vertex of one kind, the squares at the vertex `u` being
`(τ p u, p)`. -/
def corner (τ : ι × ι → Equiv.Perm G) (H : Matrix ρ ι F) (K : Matrix ρ' ι F) :
    Matrix (G × ρ × ρ') (G × ι × ι) F :=
  Matrix.of fun x q => if τ q.2 x.1 = q.1 then H x.2.1 q.2.1 * K x.2.2 q.2.2 else 0

variable [Group G]

/-- The checks at the corners `g` and `α a * g * β b`. -/
def evenChecks (α β : ι → G) (H : Matrix ρ ι F) (K : Matrix ρ' ι F) :
    Matrix ((G × ρ × ρ') ⊕ (G × ρ × ρ')) (G × ι × ι) F :=
  fromRows (corner (fun _ => Equiv.refl G) H K)
    (corner (fun p => (Equiv.mulLeft (α p.1)⁻¹).trans (Equiv.mulRight (β p.2)⁻¹)) H K)

/-- The checks at the corners `α a * g` and `g * β b`. -/
def oddChecks (α β : ι → G) (H : Matrix ρ ι F) (K : Matrix ρ' ι F) :
    Matrix ((G × ρ × ρ') ⊕ (G × ρ × ρ')) (G × ι × ι) F :=
  fromRows (corner (fun p => Equiv.mulLeft (α p.1)⁻¹) H K)
    (corner (fun p => Equiv.mulRight (β p.2)⁻¹) H K)

variable [Fintype G] [Fintype ι]

omit [Group G] [DecidableEq F] in
/-- Two corner matrices are orthogonal when either the local rows of the first factors are and the
coincidence of the corners does not depend on the first label, or the same for the second. -/
theorem corner_mul_transpose_corner (τ τ' : ι × ι → Equiv.Perm G) {H : Matrix ρ ι F}
    {K : Matrix ρ' ι F} {H' : Matrix σ ι F} {K' : Matrix σ' ι F}
    (h : (H * H'ᵀ = 0 ∧ ∀ g u a a' b, τ (a, b) g = τ' (a, b) u ↔ τ (a', b) g = τ' (a', b) u) ∨
      (K * K'ᵀ = 0 ∧ ∀ g u a b b', τ (a, b) g = τ' (a, b) u ↔ τ (a, b') g = τ' (a, b') u)) :
    corner τ H K * (corner τ' H' K')ᵀ = 0 := by
  ext ⟨g, i, j⟩ ⟨u, i', j'⟩
  have e : (corner τ H K * (corner τ' H' K')ᵀ) (g, i, j) (u, i', j') =
      ∑ p : ι × ι, if τ p g = τ' p u then (H i p.1 * H' i' p.1) * (K j p.2 * K' j' p.2)
        else 0 := by
    simp only [Matrix.mul_apply, transpose_apply, corner, of_apply]
    rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun p _ => ?_
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, mul_ite, mul_zero]
    exact if_congr Iff.rfl (by ring) rfl
  rw [e, Matrix.zero_apply, Fintype.sum_prod_type]
  rcases h with ⟨h0, hc⟩ | ⟨h0, hc⟩
  · rw [sum_comm]
    refine sum_eq_zero fun b _ => ?_
    have h1 := congrFun (congrFun h0 i) i'
    simp only [Matrix.mul_apply, transpose_apply, Matrix.zero_apply] at h1
    by_cases hb : ∀ a, τ (a, b) g = τ' (a, b) u
    · simp only [hb, if_true, ← sum_mul, h1, zero_mul]
    · obtain ⟨a', ha'⟩ := not_forall.1 hb
      exact sum_eq_zero fun a _ => if_neg fun h => ha' ((hc g u a a' b).1 h)
  · refine sum_eq_zero fun a _ => ?_
    have h1 := congrFun (congrFun h0 j) j'
    simp only [Matrix.mul_apply, transpose_apply, Matrix.zero_apply] at h1
    by_cases hb : ∀ b, τ (a, b) g = τ' (a, b) u
    · simp only [hb, if_true, ← mul_sum, h1, mul_zero]
    · obtain ⟨b', hb'⟩ := not_forall.1 hb
      exact sum_eq_zero fun b _ => if_neg fun h => hb' ((hc g u a b b').1 h)

omit [DecidableEq F] in
/-- Orthogonality of the two kinds of checks: the code is a CSS code. -/
theorem evenChecks_mul_transpose_oddChecks (α β : ι → G) {HA : Matrix ρ ι F}
    {HA' : Matrix σ ι F} {HB : Matrix ρ' ι F} {HB' : Matrix σ' ι F} (hA : HA * HA'ᵀ = 0)
    (hB : HB * HB'ᵀ = 0) : evenChecks α β HA HB * (oddChecks α β HA' HB')ᵀ = 0 := by
  rw [evenChecks, oddChecks, transpose_fromRows, fromRows_mul_fromCols,
    corner_mul_transpose_corner, corner_mul_transpose_corner, corner_mul_transpose_corner,
    corner_mul_transpose_corner, fromBlocks_zero]
  · exact Or.inr ⟨hB, fun g u a b b' => by simp⟩
  · exact Or.inl ⟨hA, fun g u a a' b => by simp [mul_assoc]⟩
  · exact Or.inl ⟨hA, fun g u a a' b => by simp⟩
  · exact Or.inr ⟨hB, fun g u a b b' => by simp⟩

omit [Group G] [DecidableEq F] in
/-- The syndrome at a vertex is the local syndrome of the view. -/
theorem corner_mulVec (τ : ι × ι → Equiv.Perm G) (H : Matrix ρ ι F) (K : Matrix ρ' ι F)
    (x : G × ι × ι → F) (g : G) (i : ρ) (j : ρ') :
    (corner τ H K *ᵥ x) (g, i, j) = (H * toMatrix (fun p => x (τ p g, p)) * Kᵀ) i j := by
  simp only [mulVec, dotProduct, corner, of_apply, Matrix.mul_apply, transpose_apply, toMatrix,
    sum_mul]
  rw [Fintype.sum_prod_type_right]
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  rw [Fintype.sum_prod_type, sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring

omit [Group G] [DecidableEq F] [Fintype ι] in
/-- Adding the checks with coefficients `U` at one vertex changes only the squares there. -/
theorem vecMul_corner_single [Fintype ρ] [Fintype ρ'] (τ : ι × ι → Equiv.Perm G)
    (H : Matrix ρ ι F) (K : Matrix ρ' ι F) (u v : G) (U : Matrix ρ ρ' F) (p : ι × ι) :
    ((fun x : G × ρ × ρ' => if x.1 = u then U x.2.1 x.2.2 else 0) ᵥ* corner τ H K) (τ p v, p) =
      if v = u then (Hᵀ * U * K) p.1 p.2 else 0 := by
  simp only [vecMul, dotProduct, corner, of_apply, EmbeddingLike.apply_eq_iff_eq]
  rw [Fintype.sum_prod_type, sum_eq_single v]
  · by_cases hv : v = u
    · simp only [hv, if_true, Matrix.mul_apply, transpose_apply, sum_mul]
      rw [Fintype.sum_prod_type, sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    · simp [hv]
  · intro w _ hw
    simp [hw]
  · simp

omit [Group G] in
/-- A word of least weight cannot be shortened at a vertex by the checks there. -/
theorem hammingNorm_view_le [CharP F 2] [Fintype ρ] [Fintype ρ'] (τ : ι × ι → Equiv.Perm G)
    (H : Matrix ρ ι F) (K : Matrix ρ' ι F) (y : G × ι × ι → F)
    (hy : ∀ w, hammingNorm y ≤ hammingNorm (y + w ᵥ* corner τ H K)) (u : G) (t : ι × ι → F)
    (U : Matrix ρ ρ' F) (ht : toMatrix t = Hᵀ * U * K) :
    hammingNorm (fun p => y (τ p u, p)) ≤ hammingNorm ((fun p => y (τ p u, p)) + t) := by
  set w : G × ρ × ρ' → F := fun x => if x.1 = u then U x.2.1 x.2.2 else 0
  have h0 := hy w
  have key : ∀ v : G, hammingNorm (fun p => (y + w ᵥ* corner τ H K) (τ p v, p)) =
      if v = u then hammingNorm ((fun p => y (τ p u, p)) + t)
      else hammingNorm fun p => y (τ p v, p) := by
    intro v
    simp only [w, Pi.add_apply, vecMul_corner_single, ← ht]
    split_ifs with h
    · subst h; rfl
    · simp
  have hsum : ∀ z : G × ι × ι → F, ∑ v, hammingNorm (fun p => z (τ p v, p)) = hammingNorm z :=
    fun z => sum_card_view τ fun q => z q ≠ 0
  rw [← hsum y, ← hsum (y + _), ← add_sum_erase _ _ (mem_univ u),
    ← add_sum_erase _ _ (mem_univ u), key u, if_pos rfl,
    sum_congr rfl fun v hv => (key v).trans (if_neg (ne_of_mem_erase hv))] at h0
  omega

omit [Group G] in
/-- The vertices with nonzero local syndrome are at most as many as the violated checks. -/
theorem card_violated_le [Fintype ρ] [Fintype ρ'] (τ : ι × ι → Equiv.Perm G) (H : Matrix ρ ι F)
    (K : Matrix ρ' ι F) (x : G × ι × ι → F) :
    #({g | ∃ ij : ρ × ρ', (corner τ H K *ᵥ x) (g, ij) ≠ 0} : Finset G) ≤
      hammingNorm (corner τ H K *ᵥ x) := by
  refine (card_le_card fun g hg => ?_).trans (card_image_le (f := Prod.fst))
  obtain ⟨ij, hij⟩ := (mem_filter.1 hg).2
  exact mem_image.2 ⟨(g, ij), mem_filter.2 ⟨mem_univ _, hij⟩, rfl⟩

/-- The hypotheses of the small-set expansion: mixing of both families and the inequality between
expansion, mixing and threshold. -/
structure ExpansionParameters (α β : ι → G) (κ η e h : ℝ) : Prop where
  /-- The product expansion constant is positive. -/
  pos : 0 < κ
  /-- The left family mixes small sets. -/
  left : SmallSetMixing (fun a g => α a * g) η e
  /-- The right family mixes small sets. -/
  right : SmallSetMixing (fun b g => g * β b) η e
  /-- The mixing error is nonnegative. -/
  nonneg : 0 ≤ e
  /-- The threshold is at least one. -/
  one_le : 1 ≤ h
  /-- The expansion dominates mixing and threshold. -/
  le : (3 + 2 * Fintype.card ι / (κ * Fintype.card ι)) *
    (e + 2 * h + 4 * Fintype.card ι * e / h) ≤ κ * Fintype.card ι / 4

/-- The constant of clustering. -/
noncomputable def clusteringConst (ι : Type*) [Fintype ι] (κ : ℝ) : ℝ :=
  2 * (3 + 2 * Fintype.card ι / (κ * Fintype.card ι)) * (Fintype.card ι : ℝ) ^ 2

variable [DecidableEq ι] [Nonempty ι] [Fintype F] [CharP F 2] [Fintype ρ] [Fintype ρ'] [Fintype σ]
  [Fintype σ']

/-- Clustering of the code whose checks are at the corners `g` and `α a * g * β b`, modulo the
checks at the other corners. -/
theorem isClustering_even {α β : ι → G} {HA : Matrix ρ ι F} {HA' : Matrix σ ι F}
    {HB : Matrix ρ' ι F} {HB' : Matrix σ' ι F} {κ η e h c₂ : ℝ}
    (hA : Quantum.NLTS.IsDualPair HA HA') (hB : Quantum.NLTS.IsDualPair HB HB')
    (hexp : Quantum.NLTS.IsProductExpanding κ HA HB) (hpar : ExpansionParameters α β κ η e h)
    (hc₂ : 2 * (c₂ * Fintype.card (G × ι × ι)) ≤ κ * Fintype.card ι * η) :
    Quantum.NLTS.IsClustering (evenChecks α β HA HB) (oddChecks α β HA' HB')
      (clusteringConst ι κ) c₂ := by
  intro x hx
  obtain ⟨u₀, hu₀⟩ :=
    Finite.exists_min fun u => hammingNorm (x + u ᵥ* oddChecks α β HA' HB')
  refine ⟨u₀, ?_⟩
  set O := oddChecks α β HA' HB' with hO
  set E := evenChecks α β HA HB with hE
  set y := x + u₀ ᵥ* O with hy
  have hyx : hammingNorm y ≤ hammingNorm x := by simpa using hu₀ 0
  have hmin : ∀ w, hammingNorm y ≤ hammingNorm (y + w ᵥ* O) := fun w => by
    rw [hy, add_assoc, ← add_vecMul]
    exact hu₀ _
  have hsynd : E *ᵥ y = E *ᵥ x := by
    rw [hy, mulVec_add, ← mulVec_transpose, mulVec_mulVec, hE, hO,
      evenChecks_mul_transpose_oddChecks α β hA.mul_transpose hB.mul_transpose, zero_mulVec,
      add_zero]
  set τ₀ : ι × ι → Equiv.Perm G := fun _ => Equiv.refl G
  set τ₁ : ι × ι → Equiv.Perm G := fun p =>
    (Equiv.mulLeft (α p.1)⁻¹).trans (Equiv.mulRight (β p.2)⁻¹)
  set V₀ : Finset G := {g | ∃ ij : ρ × ρ', (corner τ₀ HA HB *ᵥ y) (g, ij) ≠ 0} with hV₀
  set V₁ : Finset G := {g | ∃ ij : ρ × ρ', (corner τ₁ HA HB *ᵥ y) (g, ij) ≠ 0} with hV₁
  have hcard : V₀.card + V₁.card ≤ hammingNorm (E *ᵥ x) := by
    rw [← hsynd, hE, evenChecks, fromRows_mulVec]
    refine le_trans (add_le_add (card_violated_le τ₀ HA HB y) (card_violated_le τ₁ HA HB y))
      (le_of_eq ?_)
    simp only [hammingNorm, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rfl
  have hview : ∀ (τ : ι × ι → Equiv.Perm G) (g : G),
      g ∉ ({g | ∃ ij : ρ × ρ', (corner τ HA HB *ᵥ y) (g, ij) ≠ 0} : Finset G) →
      (fun p => y (τ p g, p)) ∈
        colSpace (LinearMap.ker HA.mulVecLin) ⊔ rowSpace (LinearMap.ker HB.mulVecLin) := by
    intro τ g hg
    refine mem_sup_of_mul_mul_eq_zero hexp ?_
    ext i j
    simp only [mem_filter, mem_univ, true_and, not_exists, not_not] at hg
    rw [← corner_mulVec, hg (i, j)]
    rfl
  have hodd : ∀ (τ : ι × ι → Equiv.Perm G),
      (∀ w, hammingNorm y ≤ hammingNorm (y + w ᵥ* corner τ HA' HB')) →
      ∀ u, ∀ t ∈ colSpace (LinearMap.ker HA.mulVecLin) ⊓ rowSpace (LinearMap.ker HB.mulVecLin),
        hammingNorm (fun p => y (τ p u, p)) ≤ hammingNorm ((fun p => y (τ p u, p)) + t) := by
    intro τ hτ u t ht
    obtain ⟨U, hU⟩ := exists_coeff_of_mem_inf hA hB ht
    exact hammingNorm_view_le τ HA' HB' y hτ u t U hU
  have hD : (Fintype.card ι : ℝ) ≤ Fintype.card ι := le_rfl
  have hmain := hammingNorm_le_card_violated (productExpanding_ker hexp)
    (mul_pos hpar.pos (Nat.cast_pos.2 Fintype.card_pos)) hD hD hpar.left hpar.right hpar.nonneg
    hpar.one_le hpar.le (y := y)
    (le_trans (by
      have : (hammingNorm y : ℝ) ≤ c₂ * Fintype.card (G × ι × ι) :=
        le_trans (by exact_mod_cast hyx) hx
      linarith) hc₂)
    V₀ V₁ (fun g hg => hview τ₀ g hg) (fun g hg => hview τ₁ g hg)
    (fun u t ht => hodd (fun p => Equiv.mulLeft (α p.1)⁻¹) (fun w => by
      have := hmin (Sum.elim w 0)
      rwa [hO, oddChecks, vecMul_fromRows, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_vecMul,
        add_zero] at this) u t ht)
    (fun u t ht => hodd (fun p => Equiv.mulRight (β p.2)⁻¹) (fun w => by
      have := hmin (Sum.elim 0 w)
      rwa [hO, oddChecks, vecMul_fromRows, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_vecMul,
        zero_add] at this) u t ht)
  refine hmain.trans ?_
  have : ((V₀.card : ℝ) + V₁.card) ≤ (hammingNorm (E *ᵥ x) : ℝ) := by exact_mod_cast hcard
  refine mul_le_mul_of_nonneg_left this ?_
  have := hpar.pos
  positivity

omit [DecidableEq F] [Fintype G] [DecidableEq ι] [Nonempty ι] [Fintype F] [CharP F 2]
  [Fintype ρ] [Fintype ρ'] [Fintype σ] [Fintype σ'] in
/-- A family mixes exactly as well as the family of inverses. -/
theorem SmallSetMixing.inv {α : ι → G} {η e : ℝ}
    (h : SmallSetMixing (fun a g => α a * g) η e) :
    SmallSetMixing (fun a g => (α a)⁻¹ * g) η e := by
  intro S T hS hT
  refine le_trans (Nat.cast_le.2 ?_) ((h T S hT hS).trans_eq (by ring))
  refine card_le_card_of_injOn (fun x => ((α x.2)⁻¹ * x.1, x.2)) (fun x hx => ?_)
    fun x _ y _ hxy => ?_
  · simp only [coe_filter, mem_product, mem_univ, and_true, Set.mem_ofPred_eq] at hx ⊢
    exact ⟨hx.2, by simpa using hx.1⟩
  · simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    rw [h2] at h1
    exact Prod.ext (mul_left_cancel h1) h2

/-- Clustering of the code whose checks are at the corners `α a * g` and `g * β b`, modulo the
checks at the other corners. -/
theorem isClustering_odd {α β : ι → G} {HA : Matrix ρ ι F} {HA' : Matrix σ ι F}
    {HB : Matrix ρ' ι F} {HB' : Matrix σ' ι F} {κ η e h c₂ : ℝ}
    (hA : Quantum.NLTS.IsDualPair HA HA') (hB : Quantum.NLTS.IsDualPair HB HB')
    (hexp : Quantum.NLTS.IsProductExpanding κ HA' HB') (hpar : ExpansionParameters α β κ η e h)
    (hc₂ : 2 * (c₂ * Fintype.card (G × ι × ι)) ≤ κ * Fintype.card ι * η) :
    Quantum.NLTS.IsClustering (oddChecks α β HA' HB') (evenChecks α β HA HB)
      (clusteringConst ι κ) c₂ := by
  have hA' : Quantum.NLTS.IsDualPair HA' HA :=
    ⟨Quantum.NLTS.mul_transpose_comm hA.mul_transpose, hA.exists_of_mulVec_eq_zero',
      hA.exists_of_mulVec_eq_zero⟩
  have hB' : Quantum.NLTS.IsDualPair HB' HB :=
    ⟨Quantum.NLTS.mul_transpose_comm hB.mul_transpose, hB.exists_of_mulVec_eq_zero',
      hB.exists_of_mulVec_eq_zero⟩
  let ψ : G × ι × ι ≃ G × ι × ι :=
    ⟨fun q => ((α q.2.1)⁻¹ * q.1, q.2), fun q => (α q.2.1 * q.1, q.2), fun q => by simp,
      fun q => by simp⟩
  have h := (isClustering_even (α := fun a => (α a)⁻¹) (β := β) hA' hB' hexp
    ⟨hpar.pos, hpar.left.inv, hpar.right, hpar.nonneg, hpar.one_le, hpar.le⟩ hc₂).reindex
    (Equiv.refl _) (Equiv.refl _) ψ
  convert h using 1 <;>
    ext (x | x) q <;> simp [ψ, evenChecks, oddChecks, corner, inv_mul_eq_iff_eq_mul, mul_assoc] <;>
      exact if_congr Iff.rfl rfl rfl

end QuantumTanner
