/-
The frame sign of a framed link swept out by the pieces of a closed cut.
-/
import Canon.Lemmas.Skein.FrameSign.CutClosingManifold
import Canon.Lemmas.Skein.FrameSign.Necklace
import Canon.Lemmas.Skein.FrameSign.Presentation
import Canon.Lemmas.Skein.PieceGluingManifold

/-!
# The frame sign of a closed cut

A framed link of a parallelized three-manifold which is swept out by a system of pieces
(`Skein.KauffmanSphere.IsPieceSystem`) has the frame sign given by the necklace formula: the
sign of the permutation that sends each piece to the next one, times the product over the
pieces of the opposites of the signs of the curves of frames of the pieces.  For the pieces of
a closed cut of a crossing (the bands away from the crossing, the two strips of the cut and two
closing strips, the `k`-th closing strip leading to the strip `π k` of the cut), the sign of
the permutation is the sign of `π`, and the frame sign is the sign of `π` times the factor of
the bands away from the crossing, times the signs of the curves of frames of the four strips.

## Main results

* `Skein.KauffmanSphere.sign_closingPerm`: the sign of the permutation of the pieces of a
  closed cut.
* `Skein.FrameSign.frameSign_eq_of_isPieceSystem`: the frame sign of a framed link swept out by
  a system of pieces.
* `Skein.FrameSign.frameSign_eq_of_closing`: the frame sign of a framed link swept out by the
  pieces of a closed cut.
-/

open Set Function

open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace KauffmanSphere

/-- The permutation of the pieces of a closed cut has the sign of the permutation `π` of the two
strips of the cut. -/
theorem sign_closingPerm (m : ℕ) (π : Equiv.Perm (Fin 2)) :
    Equiv.Perm.sign (closingPerm m π) = Equiv.Perm.sign π := by
  have h1 : closingPerm m π = Equiv.Perm.sumCongr (1 : Equiv.Perm (Fin m))
      (Equiv.Perm.sumCongr π (1 : Equiv.Perm (Fin 2)) * Equiv.sumComm (Fin 2) (Fin 2)) := rfl
  have h2 : Equiv.Perm.sign (Equiv.sumComm (Fin 2) (Fin 2)) = 1 := by decide
  rw [h1, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one, one_mul, Equiv.Perm.sign_mul,
    Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one, mul_one, h2, mul_one]

end KauffmanSphere

namespace FrameSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {τ : TangentBundle J M → Fin 3 → ℝ}

/-- **The frame sign of a framed link swept out by a system of pieces.**  It is the sign of the
permutation `ν` that sends each piece to the next one, times the product over the pieces of the
opposites of the signs of the curves of frames of the pieces along their cores. -/
theorem frameSign_eq_of_isPieceSystem (hτ : IsParallelization J τ) {P : Type*} [Fintype P]
    [DecidableEq P] {R : P → ℝ × ℝ → M} {ℓ : P → ℝ} {ν : Equiv.Perm P}
    (hsys : KauffmanSphere.IsPieceSystem J R ℓ ν) {L : FramedLink J M}
    (hL : (L : Set M) = ⋃ p, R p '' (Icc 0 (ℓ p) ×ˢ Icc (-1) 1)) :
    L.frameSign J τ =
      Equiv.Perm.sign ν * ∏ p, -seg (fun x => bandFrame J τ (R p) (x, 0)) 0 (ℓ p) := by
  obtain ⟨ρ, hρ, hjoin⟩ := hsys.exists_join
  obtain ⟨n, rep, b, hbf, hb, hrep1, hrep2, hset⟩ :=
    exists_isBandFamily_of_pieces_manifold R ℓ ν hρ hsys.contMDiff hsys.length_pos hjoin
      hsys.injective_mfderiv hsys.isInteriorPoint hsys.inj
  rw [FramedLink.frameSign_eq hτ hbf (hL.trans hset.symm)]
  exact linkSignOf_eq_sign_mul_prod hτ hρ hsys.length_pos hjoin rep hrep1 hrep2 hbf hb

/-- **The frame sign of a closed cut.**  Let a framed link be swept out by the pieces of a
closed cut of a crossing: the bands `bZ` away from the crossing, the two strips `Λ` of the cut
and two closing strips `S`, the `k`-th closing strip leading from the end of the strip `Λ k` to
the beginning of the strip `Λ (π k)`.  Its frame sign is the sign of `π`, times the product of
the opposites of the signs of the closed curves of frames of the bands away from the crossing,
times the signs of the curves of frames of the two strips of the cut and of the two closing
strips. -/
theorem frameSign_eq_of_closing (hτ : IsParallelization J τ) {m : ℕ}
    {bZ : Fin m → ℝ × ℝ → M} {Λ S : Fin 2 → ℝ × ℝ → M} {len Lc : Fin 2 → ℝ}
    {π : Equiv.Perm (Fin 2)}
    (hsys : KauffmanSphere.IsPieceSystem J (KauffmanSphere.closingPiece bZ Λ S)
      (KauffmanSphere.closingLength m len Lc) (KauffmanSphere.closingPerm m π))
    {L : FramedLink J M}
    (hL : (L : Set M) = ⋃ p, KauffmanSphere.closingPiece bZ Λ S p ''
      (Icc 0 (KauffmanSphere.closingLength m len Lc p) ×ˢ Icc (-1) 1)) :
    L.frameSign J τ =
      Equiv.Perm.sign π * (∏ j, -seg (fun x => bandFrame J τ (bZ j) (x, 0)) 0 1) *
        (seg (fun x => bandFrame J τ (Λ 0) (x, 0)) 0 (len 0) *
          seg (fun x => bandFrame J τ (Λ 1) (x, 0)) 0 (len 1)) *
        (seg (fun x => bandFrame J τ (S 0) (x, 0)) 0 (Lc 0) *
          seg (fun x => bandFrame J τ (S 1) (x, 0)) 0 (Lc 1)) := by
  rw [frameSign_eq_of_isPieceSystem hτ hsys hL, KauffmanSphere.sign_closingPerm,
    Fintype.prod_sum_type, Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [KauffmanSphere.closingPiece, KauffmanSphere.closingLength, Sum.elim_inl,
    Sum.elim_inr, neg_mul_neg, mul_assoc]

end FrameSign

end Skein
