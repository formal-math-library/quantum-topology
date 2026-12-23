import Canon.Lemmas.StatementNotions.ChainPairing.Shuffle
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate

/-!
# Shuffle products of degenerate simplices

A pairing of simplicial sets `K × L → M` induces a pairing of chains by shuffles.  In the pairing of
a degenerate simplex with any other simplex all summands are degenerate, so that the pairing of
chains induces one of normalised chains.

## Main results

* `Supplements.ChainAlgebra.pr_mem_degenerate_left`,
  `Supplements.ChainAlgebra.pr_mem_degenerate_right`: the summands are degenerate.
-/

open CategoryTheory Simplicial Opposite
open ChainFactorization ChainFactorization.EilenbergZilber FieldTheoryResults.BlobAction
open StatementNotions.ChainPairing

universe u

noncomputable section

namespace Supplements.ChainAlgebra

/-- An operator with the same value at two successive vertices is constant on the edge between
them. -/
theorem σ_comp_eq {n m : ℕ} {θ : ⦋n + 1⦌ ⟶ ⦋m⦌} {s : Fin (n + 1)}
    (h : θ.toOrderHom s.castSucc = θ.toOrderHom s.succ) :
    SimplexCategory.σ s ≫ SimplexCategory.δ s.succ ≫ θ = θ := by
  ext k : 3
  change θ.toOrderHom (s.succ.succAbove (s.predAbove k)) = θ.toOrderHom k
  by_cases hk : k = s.succ
  · rw [hk, Fin.predAbove_succ_self, Fin.succAbove_succ_self, h]
  · rw [Fin.succ_succAbove_predAbove hk]

variable {K L M : SSet.{u}} (pr : ∀ n : ℕ, K _⦋n⦌ → L _⦋n⦌ → M _⦋n⦌)
  (hpr : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (a : K _⦋n⦌) (b : L _⦋n⦌),
    M.map θ.op (pr n a b) = pr m (K.map θ.op a) (L.map θ.op b))

include hpr in
/-- The pairing of two simplices along operators that are constant on the same edge is
degenerate. -/
theorem pr_mem_degenerate {n p q : ℕ} {θ : ⦋n + 1⦌ ⟶ ⦋p⦌} {φ : ⦋n + 1⦌ ⟶ ⦋q⦌} {s : Fin (n + 1)}
    (hθ : θ.toOrderHom s.castSucc = θ.toOrderHom s.succ)
    (hφ : φ.toOrderHom s.castSucc = φ.toOrderHom s.succ) (a : K _⦋p⦌) (b : L _⦋q⦌) :
    pr (n + 1) (K.map θ.op a) (L.map φ.op b) ∈ M.degenerate (n + 1) := by
  have hK : K.map θ.op a = K.map (SimplexCategory.σ s).op
      (K.map (SimplexCategory.δ s.succ ≫ θ).op a) := by
    rw [← Functor.map_comp_apply, ← op_comp, σ_comp_eq hθ]
  have hL : L.map φ.op b = L.map (SimplexCategory.σ s).op
      (L.map (SimplexCategory.δ s.succ ≫ φ).op b) := by
    rw [← Functor.map_comp_apply, ← op_comp, σ_comp_eq hφ]
  rw [hK, hL, ← hpr]
  exact M.σ_mem_degenerate s _

/-- Every number below the size of a set is the number of elements before one of its elements. -/
theorem exists_lv_eq {S : Finset ℕ} {i : ℕ} (hi : i < S.card) : ∃ s ∈ S, EZ.lv S s = i :=
  Finset.mem_image.1 (by rw [Shuffle.image_lv]; exact Finset.mem_range.2 hi)

/-- A monotone function with the values `i` and `i + 1` at `s` and `s + 1`, followed by the
operator that is constant on the edge from `i` to `i + 1`, is constant on the edge from `s` to
`s + 1`. -/
theorem gop_comp_σ {n p : ℕ} {f : ℕ → ℕ} (hf : Monotone f) {s : Fin (n + 1)} {i : Fin (p + 1)}
    (h0 : f s = i) (h1 : f (s + 1) = i + 1) :
    (gop (n + 1) (p + 1) f hf ≫ SimplexCategory.σ i).toOrderHom s.castSucc =
      (gop (n + 1) (p + 1) f hf ≫ SimplexCategory.σ i).toOrderHom s.succ := by
  have e0 : (gop (n + 1) (p + 1) f hf).toOrderHom s.castSucc = i.castSucc :=
    Fin.ext ((gop_apply _ _ _ _ _).trans (by
      change min (f s) (p + 1) = i
      omega))
  have e1 : (gop (n + 1) (p + 1) f hf).toOrderHom s.succ = i.succ :=
    Fin.ext ((gop_apply _ _ _ _ _).trans (by
      change min (f (s + 1)) (p + 1) = i + 1
      omega))
  change i.predAbove ((gop (n + 1) (p + 1) f hf).toOrderHom s.castSucc) =
    i.predAbove ((gop (n + 1) (p + 1) f hf).toOrderHom s.succ)
  rw [e0, e1, Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]

/-- A function with the same value at `s` and `s + 1` gives an operator that is constant on the edge
between them. -/
theorem gop_castSucc_eq_succ {n q : ℕ} {f : ℕ → ℕ} (hf : Monotone f) {s : Fin (n + 1)}
    (h : f s = f (s + 1)) :
    (gop (n + 1) q f hf).toOrderHom s.castSucc = (gop (n + 1) q f hf).toOrderHom s.succ :=
  Fin.ext (congrArg (min · q) h)

include hpr in
/-- If the first simplex is degenerate, then so is every summand of the shuffle product. -/
theorem pr_mem_degenerate_left {n p q : ℕ} {a : K _⦋p⦌} (ha : a ∈ K.degenerate p)
    (b : L _⦋q⦌) {S : Finset ℕ} (hS : S ∈ (Finset.range n).powersetCard p) :
    pr n (K.map (gop n p (EZ.lv S) (EZ.lv_mono S)).op a)
      (L.map (gop n q (fun x => x - EZ.lv S x) (EZ.bmono S)).op b) ∈ M.degenerate n := by
  obtain _ | p := p
  · simp at ha
  rw [K.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at ha
  obtain ⟨i, a, rfl⟩ := ha
  obtain ⟨hSn, hSp⟩ := Finset.mem_powersetCard.1 hS
  obtain ⟨s, hs, hsi⟩ := exists_lv_eq (i.2.trans_eq hSp.symm)
  have hsn := Finset.mem_range.1 (hSn hs)
  obtain _ | n := n
  · omega
  have hs' : EZ.lv S (s + 1) = i + 1 := by rw [EZ.lv_succ, if_pos hs, hsi]
  change pr (n + 1) (K.map _ (K.map (SimplexCategory.σ i).op a)) _ ∈ _
  rw [← Functor.map_comp_apply, ← op_comp]
  exact pr_mem_degenerate pr hpr (s := ⟨s, hsn⟩) (gop_comp_σ _ hsi hs')
    (gop_castSucc_eq_succ _ (by dsimp only; omega)) a b

include hpr in
/-- If the second simplex is degenerate, then so is every summand of the shuffle product. -/
theorem pr_mem_degenerate_right {n p q : ℕ} (h : p + q = n) (a : K _⦋p⦌) {b : L _⦋q⦌}
    (hb : b ∈ L.degenerate q) {S : Finset ℕ} (hS : S ∈ (Finset.range n).powersetCard p) :
    pr n (K.map (gop n p (EZ.lv S) (EZ.lv_mono S)).op a)
      (L.map (gop n q (fun x => x - EZ.lv S x) (EZ.bmono S)).op b) ∈ M.degenerate n := by
  obtain _ | q := q
  · simp at hb
  rw [L.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hb
  obtain ⟨i, b, rfl⟩ := hb
  obtain ⟨hSn, hSp⟩ := Finset.mem_powersetCard.1 hS
  have hcard : (Finset.range n \ S).card = q + 1 := by
    rw [Finset.card_sdiff_of_subset hSn, Finset.card_range, hSp]
    omega
  obtain ⟨s, hs, hsi⟩ := exists_lv_eq (i.2.trans_eq hcard.symm)
  obtain ⟨hsn, hsS⟩ := Finset.mem_sdiff.1 hs
  rw [Finset.mem_range] at hsn
  obtain _ | n := n
  · omega
  have h0 := EZ.lv_compl S s hsn.le
  have h1 : EZ.lv S (s + 1) = EZ.lv S s := by rw [EZ.lv_succ, if_neg hsS, add_zero]
  change pr (n + 1) _ (L.map _ (L.map (SimplexCategory.σ i).op b)) ∈ _
  rw [← Functor.map_comp_apply, ← op_comp]
  exact pr_mem_degenerate pr hpr (s := ⟨s, hsn⟩) (gop_castSucc_eq_succ _ h1.symm)
    (gop_comp_σ _ (by dsimp only; omega) (by dsimp only; omega)) a b

end Supplements.ChainAlgebra

end
