import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.BigonInvariance
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.HomogeneousMatrix
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TangleBracket

/-!
# The second Reidemeister move in degree zero

The homotopy equivalence that takes out a bigon is made of cylinders, saddles, caps and cups in
equal numbers, so it is homogeneous of degree zero (Bar-Natan, Lemma 8.7).
-/

noncomputable section

namespace Canon.VirtualTangleDiagram

open BarNatan CategoryTheory UndottedCob UnorientedVirtualTangleDiagram

variable {b : ℕ} {D D' : VirtualTangleDiagram b} {k : Type*} [CommRing k]

/-- Taking out a bigon that starts at an even slot is a homotopy equivalence of degree zero. The
inclusion of the smaller complex is the identification with the straight block and the saddle into
the block with the circle, which is born there. -/
theorem exists_homotopyEquiv_of_isBigon {c d : Fin D.numCrossings} {s t : Fin 4}
    {e : Fin D'.numCrossings → Fin D.numCrossings} (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (hk : D.IsBigon c d s t) (hs : (s : ℕ) % 2 = 0)
    (he : D.IsErasure {c, d} D'.toUnorientedVirtualTangleDiagram e)
    (hsign : ∀ x, D'.isPositive x = D.isPositive (e x)) :
    ∃ (M₁ : LocalMatch D.toUnorientedVirtualTangleDiagram D.toUnorientedVirtualTangleDiagram
        he.embedding he.embedding (insert c ∅) (insert d (insert c ∅)) Unit)
      (E : HomotopyEquiv (D.bracket k hD) (D'.bracket k hD')),
      IsHomogeneousMap 0 E.hom ∧ IsHomogeneousMap 0 E.inv ∧
      ∀ r (i : D'.Layer r) (j : D.Layer r), E.inv.f r i j =
        ((matchedBlockIso k hD hD'
            (hk.straightMatch he (τ := insert d ∅) (by simp) (by simp [hs, hk.1])
              (by simp [show (t : ℕ) % 2 = 0 from hk.2.2.2 ▸ hs]))
            (bijective_joinState_refl _)).inv ≫
          ((stateSplitting (loc := squareState ∅ c d) k hD
              (he.bijective_joinState_square hk.1)).ι (true, false) -
            blockEntry he.embedding k hD (squareState ∅ c d (true, false))
                (squareState ∅ c d (true, true)) ≫
              M₁.cupBlock k hD ((insert c ∅ : Finset (Fin D.numCrossings)).filter
                fun l => l < d).card ≫
                (stateSplitting (loc := squareState ∅ c d) k hD
                  (he.bijective_joinState_square hk.1)).ι (false, true))) i.1 j.1 := by
  have ht : (t : ℕ) % 2 = 0 := hk.2.2.2 ▸ hs
  obtain ⟨⟨M₀, M₁, x, hsq⟩, hdeg⟩ := exists_circleSquare_of_isBigon hD hk hs he hsign
  have hsplit := he.bijective_joinState_square hk.1
  obtain ⟨T, hTf, hTg, hf, hg, hh⟩ := exists_retraction_of_square (k := k) hD' hsq hsplit
    (bijective_joinState_refl _) hdeg
    (hk.straightMatch he (by simp) (by simp [hs, hk.1]) (by simp [ht]))
  have hV := isHomogeneousMatrix_stateSplitting (k := k) (loc := squareState ∅ c d) hD hsplit
  have hI := isHomogeneousMatrix_matchedBlockIso (k := k) hD hD'
    (hk.straightMatch he (τ := insert d ∅) (by simp) (by simp [hs, hk.1]) (by simp [ht]))
    (bijective_joinState_refl _)
  have h₁ := (M₀.isHomogeneousMatrix_capBlock (k := k) hD
    ((∅ : Finset (Fin D.numCrossings)).filter fun l => l < c).card).comp
      (isHomogeneousMatrix_blockEntry (k := k) (o := he.embedding) hD
        (squareState ∅ c d (false, false)) (squareState ∅ c d (true, false)))
  have h₂ := (isHomogeneousMatrix_blockEntry (k := k) (o := he.embedding) hD
    (squareState ∅ c d (true, false)) (squareState ∅ c d (true, true))).comp
      ((M₁.isHomogeneousMatrix_cupBlock (k := k) hD
        ((insert c ∅ : Finset (Fin D.numCrossings)).filter fun l => l < d).card).comp
          (hV (false, true)).2)
  have hTf' : IsHomogeneousMatrix 0 T.f := by
    rw [hTf]
    refine IsHomogeneousMatrix.comp (d := 0) (e := 0) (IsHomogeneousMatrix.sub ?_ ?_) ?_
    · exact (hV (true, false)).1
    · refine IsHomogeneousMatrix.comp (d := 0) (e := 0) ?_ ?_
      · exact (hV (false, true)).1
      · exact h₁
    · exact hI.1
  have hTg' : IsHomogeneousMatrix 0 T.g := by
    rw [hTg]
    refine IsHomogeneousMatrix.comp (d := 0) (e := 0) ?_ (IsHomogeneousMatrix.sub ?_ ?_)
    · exact hI.2
    · exact (hV (true, false)).2
    · exact h₂
  obtain ⟨E, hE, hE'⟩ := Mat_.exists_homotopyEquiv_of_retraction D.stateDegree D'.stateDegree T
    (supportedIn_edgeMatrix hD _) (supportedIn_edgeMatrix hD' _) hf hg hh
    (block_edgeMatrix_comp hD) (block_edgeMatrix_comp hD')
  exact ⟨M₁, E, fun r i j => by rw [hE]; exact hTf' i.1 j.1,
    fun r i j => by rw [hE']; exact hTg' i.1 j.1,
    fun r i j => (congrFun (congrFun (hE' r) i) j).trans (congrFun (congrFun hTg i.1) j.1)⟩

/-- Taking out a bigon is a homotopy equivalence of degree zero. -/
theorem IsReidemeisterTwo.exists_homotopyEquiv (h : D.IsReidemeisterTwo D') (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) :
    ∃ e : HomotopyEquiv (D.bracket k hD) (D'.bracket k hD'),
      IsHomogeneousMap 0 e.hom ∧ IsHomogeneousMap 0 e.inv := by
  obtain ⟨-, c, d, s, t, e, hk, he, hsign⟩ := h
  rcases Nat.mod_two_eq_zero_or_one (s : ℕ) with hs | hs
  · obtain ⟨-, E, h₁, h₂, -⟩ :=
      exists_homotopyEquiv_of_isBigon (k := k) hD hD' hk hs he hsign
    exact ⟨E, h₁, h₂⟩
  · have key : ∀ t : Fin 4, (t : ℕ) % 2 = 1 → ((t + 1 : Fin 4) : ℕ) % 2 = 0 := by decide
    obtain ⟨-, E, h₁, h₂, -⟩ :=
      exists_homotopyEquiv_of_isBigon (k := k) hD hD' hk.symm
      (key t (hk.2.2.2 ▸ hs)) (Finset.pair_comm c d ▸ he) hsign
    exact ⟨E, h₁, h₂⟩

end Canon.VirtualTangleDiagram

end
