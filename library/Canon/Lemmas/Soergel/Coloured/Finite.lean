import Canon.Lemmas.Soergel.BlockBimodule.Basic
import Canon.Lemmas.Soergel.EulerFinite
import Canon.Lemmas.Soergel.RouquierBraid

/-!
# Finiteness for complexes built from braids and block bimodules

Over a field, complexes whose pieces are finite-dimensional and bounded as in
`Soergel.BimoduleComplex.PieceBound` are closed under tensor products, and contain the block
bimodules `R ⊗_S R` and the models of Rouquier complexes.  So the triply graded homology of the
complex of a braid tensored with a block bimodule is finite-dimensional in every tridegree and
its internal degrees are bounded below in each Hochschild and homological degree.

## Main results

* `Soergel.BimoduleComplex.PieceBound.tensor`: tensor products.
* `Soergel.pieceBound_subalgebraTensor`: the bimodules `R ⊗_S R`.
* `Soergel.finite_HHH_of_htpyEquiv`: finiteness of triply graded homology.
* `Soergel.exists_pieceBound_rouquierBraid_tensor_blockBimodule`: braids and block bimodules.
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The bounds of two complexes give bounds of their tensor product. -/
theorem BimoduleComplex.PieceBound.tensor {M N : BimoduleComplex k n} {c d : ℤ}
    (hM : PieceBound M c) (hN : PieceBound N d) : PieceBound (M.tensor N) (c + d) where
  finite a b := by
    let P : ℤ × ℤ → Submodule k (M.tensor N).carrier := fun x =>
      Submodule.map₂ (tmulₗ M N) (M.piece x.1 x.2) (N.piece (a - x.1) (b - x.2))
    let F := Finset.Icc (-c) (a + d) ×ˢ Finset.Icc (-c) c
    have hle : (M.tensor N).piece a b ≤ F.sup P := by
      refine Submodule.span_le.2 ?_
      rintro t ⟨p, q, m, m', hm, hm', rfl⟩
      by_cases hmem : (p, q) ∈ F
      · exact Finset.le_sup (f := P) hmem
          (Submodule.apply_mem_map₂ (tmulₗ M N) hm hm')
      · simp only [F, Finset.mem_product, Finset.mem_Icc, not_and_or, not_le] at hmem
        by_cases hp : p < -c ∨ q < -c ∨ c < q
        · rw [hM.eq_bot p q hp, Submodule.mem_bot] at hm
          rw [hm, TensorProduct.zero_tmul, map_zero]
          exact Submodule.zero_mem _
        · rw [hN.eq_bot (a - p) (b - q) (by omega), Submodule.mem_bot] at hm'
          rw [hm', TensorProduct.tmul_zero, map_zero]
          exact Submodule.zero_mem _
    have hfg : (F.sup P).FG := Submodule.fg_finset_sup F P fun x _ =>
      (Module.Finite.iff_fg.1 (hM.finite _ _)).map₂ _ (Module.Finite.iff_fg.1 (hN.finite _ _))
    have := Module.Finite.iff_fg.2 hfg
    have hbound : Module.Finite k ↥(F.sup P) := this
    -- the tensor piece is a quotient of the direct sum of the pieces
    have hge : F.sup P ≤ (M.tensor N).piece a b := Finset.sup_le fun x _ =>
      Submodule.map₂_le.2 fun m hm m' hm' =>
        (Submodule.subset_span ⟨x.1, x.2, m, m', hm, hm', rfl⟩ :
          tmul M N m m' ∈ tensorPiece M N a b)
    rw [le_antisymm hle hge]
    exact hbound
  eq_bot a b hab := by
    refine le_bot_iff.1 (Submodule.span_le.2 ?_)
    rintro t ⟨p, q, m, m', hm, hm', rfl⟩
    by_cases hp : p < -c ∨ q < -c ∨ c < q
    · rw [hM.eq_bot p q hp, Submodule.mem_bot] at hm
      rw [hm, TensorProduct.zero_tmul, map_zero]
      exact Submodule.zero_mem _
    · rw [hN.eq_bot (a - p) (b - q) (by omega), Submodule.mem_bot] at hm'
      rw [hm', TensorProduct.tmul_zero, map_zero]
      exact Submodule.zero_mem _

/-- The bimodule `R ⊗_S R` has finitely generated pieces, in non-negative internal degrees and in
homological degree zero. -/
theorem pieceBound_subalgebraTensor (S : Subalgebra k (MvPolynomial (Fin n) k))
    (hS : IsGradedSubalgebra S) : PieceBound (subalgebraTensor S hS) 0 where
  finite a b := by
    by_cases hb : b = 0
    · have h : (subalgebraTensor S hS).piece a b = subalgebraTensorPiece S a := if_pos hb
      suffices H : Module.Finite k ↥(subalgebraTensorPiece S a) by rw [h]; exact H
      let P : ℤ → Submodule k (MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k) := fun p =>
        (Submodule.map₂ (TensorProduct.mk k _ _) (polyPiece k n p) (polyPiece k n (a - p))).map
          (subalgebraTensorQuot S)
      have heq : subalgebraTensorPiece S a = (Finset.Icc 0 a).sup P := by
        refine le_antisymm (Submodule.span_le.2 ?_) (Finset.sup_le fun p _ =>
          Submodule.map_le_iff_le_comap.2 (Submodule.map₂_le.2 fun f hf g hg =>
            Submodule.subset_span ⟨p, f, g, hf, hg, rfl⟩))
        rintro t ⟨p, f, g, hf, hg, rfl⟩
        by_cases hp : p ∈ Finset.Icc 0 a
        · exact Finset.le_sup (f := P) hp
            (Submodule.mem_map_of_mem (Submodule.apply_mem_map₂ (TensorProduct.mk k _ _) hf hg))
        · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hp
          rcases hp with hp | hp
          · rw [polyPiece_eq_bot_of_neg k n hp, Submodule.mem_bot] at hf
            simp [hf]
          · rw [polyPiece_eq_bot_of_neg k n (a := a - p) (by omega), Submodule.mem_bot] at hg
            simp [hg]
      rw [heq]
      refine Module.Finite.iff_fg.2 (Submodule.fg_finset_sup _ P fun p _ => ?_)
      exact ((Module.Finite.iff_fg.1 (finite_polyPiece k n p)).map₂ _
        (Module.Finite.iff_fg.1 (finite_polyPiece k n (a - p)))).map _
    · exact PieceBound.finite_of_eq_bot _ (if_neg hb)
  eq_bot a b hab := by
    change (if b = 0 then subalgebraTensorPiece S a else ⊥) = ⊥
    split_ifs with hb
    · refine le_bot_iff.1 (Submodule.span_le.2 ?_)
      rintro t ⟨p, f, g, hf, hg, rfl⟩
      by_cases hp : p < 0
      · rw [polyPiece_eq_bot_of_neg k n hp, Submodule.mem_bot] at hf
        simp [hf]
      · rw [polyPiece_eq_bot_of_neg k n (a := a - p) (by omega), Submodule.mem_bot] at hg
        simp [hg]
    · rfl

section Field

variable {K : Type} [Field K] {m : ℕ}

/-- A complex that is homotopy equivalent to one with bounded finite pieces has finite-dimensional
triply graded homology, with internal degrees bounded below in each Hochschild and homological
degree. -/
theorem finite_HHH_of_htpyEquiv {M X : BimoduleComplex K m} (e : HtpyEquiv M X) {c : ℤ}
    (hX : PieceBound X c) (j b : ℤ) :
    (∀ a, Module.Finite K (HHH M a j b)) ∧
      BddBelow (Function.support fun a : ℤ => Module.finrank K (HHH M a j b)) := by
  obtain ⟨h1, -, c', hc'⟩ := finite_tripleHomology_of_piece X c hX.finite hX.eq_bot
  have e' : ∀ a, Nonempty (HHH M a j b ≃ₗ[K]
      tripleHomology X ((m : ℤ) - j) (a + 2 * j) b) := fun a =>
    ⟨(HHH.equivTripleHomology M a j b).trans
      (tripleHomology_equiv_of_homotopyEquivalent e.homotopyEquivalent _ _ _).some⟩
  refine ⟨fun a => ?_, c' - 2 * j, fun a ha => ?_⟩
  · obtain ⟨f⟩ := e' a
    have := h1 ((m : ℤ) - j) (a + 2 * j) b
    exact Module.Finite.equiv f.symm
  · obtain ⟨f⟩ := e' a
    rw [Function.mem_support, f.finrank_eq] at ha
    have hnt : Nontrivial (tripleHomology X ((m : ℤ) - j) (a + 2 * j) b) := by
      rw [← not_subsingleton_iff_nontrivial]
      exact fun _ => ha Module.finrank_zero_of_subsingleton
    have := hc' ⟨(m : ℤ) - j, b, hnt⟩
    omega

/-- The complex of a braid tensored with a block bimodule is homotopy equivalent to one with
bounded finite pieces. -/
theorem exists_pieceBound_rouquierBraid_tensor_blockBimodule {ι : Type*}
    (g : Braid.BraidGroup m) (c : Fin m → ι) :
    ∃ (X : BimoduleComplex K m) (d : ℤ),
      HtpyEquiv ((rouquierBraid K m g).tensor (blockBimodule K c)) X ∧ PieceBound X d := by
  obtain ⟨w, hw⟩ := exists_mk_mk_eq m g
  exact ⟨_, _, ((htpyEquiv_rouquierBraid_of_mk_eq hw).trans
    (rouquierEH_htpyEquiv_rouquierModel w)).tensor (HtpyEquiv.refl _),
    (pieceBound_rouquierModel w).tensor (pieceBound_subalgebraTensor _ _)⟩

end Field

end Soergel
