import Canon.Other.Proofs.Lemmas.FiniteType.LMO.CableLetter

/-!
# The regroupings at the site of a band

Where a band joins the strand `a` to the copy `X` of the doubled strand `X, D`, a zigzag with the
pieces `a`, `M`, `N` is put on `a` and everything is cut on its middle piece. The regroupings
above the cut are those of a zigzag between ones that see both strands of a turn as one block or
leave them alone; below the cut they are in the same way a crossing of `a` with `N` and a zigzag.

## Main results

* `Canon.FiniteType.StrandBlocks.assoc_mul_assoc_upper_site`: above the cut.
* `Canon.FiniteType.StrandBlocks.assoc_mul_lower_site`: below it.
* `Canon.FiniteType.StrandBlocks.assoc_halfBraid_assoc_kink`: the crossing on the zigzag alone.
-/

noncomputable section

namespace Canon.FiniteType.StrandBlocks

open HorizontalChordAlgebra GradedCompletion

variable {R : Type*} [CommRing R] [Algebra ℚ R] {m : ℕ} {a M N X D : Finset (Fin m)}
  {Φ : FreeSeries R (Fin 2)} (hΦ : IsDrinfeldSeries Φ)

include hΦ

/-- Above the cut: the regrouping at the doubled strand and the one at `a` are, between regroupings
that see a turn as one block, that of the zigzag `a`, `M`, `X`. -/
theorem assoc_mul_assoc_upper_site (haM : Disjoint a M) (haX : Disjoint a X) (haD : Disjoint a D)
    (hMX : Disjoint M X) (hMD : Disjoint M D) (hXD : Disjoint X D) :
    assoc (D ∪ X) M a Φ * assoc M X D Φ =
      assoc (a ∪ M) X D Φ * assoc X M a Φ * assoc D (X ∪ M) a Φ := by
  have h := assoc_pentagon hΦ hXD.symm hMD.symm haD.symm hMX.symm haM.symm
  calc _ = assoc (a ∪ M) X D Φ * (assoc D X (M ∪ a) Φ * assoc (D ∪ X) M a Φ) *
        assoc M X D Φ := by
        simp only [← mul_assoc]
        rw [Finset.union_comm M a, assoc_mul_rev hΦ (by simp [haX, hMX]) (by simp [haD, hMD]) hXD,
          one_mul]
    _ = assoc (a ∪ M) X D Φ * (assoc X M a Φ * assoc D (X ∪ M) a Φ) *
        (assoc D X M Φ * assoc M X D Φ) := by
        rw [← h]; simp only [mul_assoc]
    _ = _ := by
        rw [assoc_mul_rev hΦ hXD.symm hMD.symm hMX.symm, mul_one, mul_assoc]

/-- Below the cut: the regrouping at the doubled strand above those of the zigzag with its
crossing and the ones that bring the blocks together is, between regroupings that see a turn as
one block, the crossing of `a` with `N` and the zigzag `N`, `M`, `X`. -/
theorem assoc_mul_lower_site (haM : Disjoint a M) (haN : Disjoint a N) (haX : Disjoint a X)
    (haD : Disjoint a D) (hMN : Disjoint M N) (hMX : Disjoint M X) (hMD : Disjoint M D)
    (hNX : Disjoint N X) (hND : Disjoint N D) (hXD : Disjoint X D) (c : ℤ) :
    assoc D X M Φ * (assoc a M (X ∪ D) Φ * assoc N (a ∪ M) (X ∪ D) Φ * assoc N a M Φ *
        halfBraid a N c * assoc M N a Φ) =
      assoc N a (M ∪ (X ∪ D)) Φ * halfBraid a N c * assoc (M ∪ (X ∪ D)) N a Φ *
        (assoc N (M ∪ X) D Φ * assoc N M X Φ * assoc D X (N ∪ M) Φ) *
        assoc a (N ∪ M) (X ∪ D) Φ := by
  have hMXD : Disjoint M (X ∪ D) := by simp [hMX, hMD]
  have haXD : Disjoint a (X ∪ D) := by simp [haX, haD]
  have hNXD : Disjoint N (X ∪ D) := by simp [hNX, hND]
  -- the regroupings of the blocks `N`, `a`, `M` and the doubled strand
  have p₁ : assoc a M (X ∪ D) Φ * assoc N (a ∪ M) (X ∪ D) Φ * assoc N a M Φ =
      assoc N a (M ∪ (X ∪ D)) Φ * assoc (N ∪ a) M (X ∪ D) Φ :=
    assoc_pentagon hΦ haN.symm hMN.symm hNXD haM hMXD
  have p₂ : assoc (N ∪ a) M (X ∪ D) Φ * assoc M N a Φ =
      assoc (M ∪ (X ∪ D)) N a Φ * assoc N M (X ∪ D) Φ * assoc a (N ∪ M) (X ∪ D) Φ := by
    have h := assoc_pentagon hΦ haN haM haXD hMN.symm hMXD
    calc _ = assoc (M ∪ (X ∪ D)) N a Φ *
          (assoc a N (M ∪ (X ∪ D)) Φ * assoc (a ∪ N) M (X ∪ D) Φ) * assoc M N a Φ := by
          simp only [← mul_assoc]
          rw [assoc_mul_rev hΦ (by simp [hMN, hNX.symm, hND.symm])
            (by simp [haM.symm, haX.symm, haD.symm]) haN.symm, one_mul, Finset.union_comm a N]
      _ = assoc (M ∪ (X ∪ D)) N a Φ * (assoc N M (X ∪ D) Φ * assoc a (N ∪ M) (X ∪ D) Φ) *
          (assoc a N M Φ * assoc M N a Φ) := by
          rw [← h]; simp only [mul_assoc]
      _ = _ := by rw [assoc_mul_rev hΦ haN haM hMN.symm, mul_one, mul_assoc]
  have p₃ : assoc D X M Φ * assoc N M (X ∪ D) Φ =
      assoc N (M ∪ X) D Φ * assoc N M X Φ * assoc D X (N ∪ M) Φ := by
    have h := assoc_pentagon hΦ hMN.symm hNX hND hMX hXD
    calc _ = assoc D X M Φ * (assoc N M (X ∪ D) Φ * assoc (N ∪ M) X D Φ) *
          assoc D X (N ∪ M) Φ := by
          simp only [mul_assoc]
          rw [assoc_mul_rev hΦ (by simp [hNX, hMX]) (by simp [hND, hMD]) hXD, mul_one]
      _ = assoc D X M Φ * assoc M X D Φ * (assoc N (M ∪ X) D Φ * assoc N M X Φ) *
          assoc D X (N ∪ M) Φ := by
          rw [← h]; simp only [mul_assoc]
      _ = _ := by rw [assoc_mul_rev hΦ hXD.symm hMD.symm hMX.symm, one_mul]
  -- what commutes
  have hA : assoc D X M Φ ∈ seriesInside (R := R) (M ∪ (X ∪ D)) :=
    assoc_mem_seriesInside (by intro z; simp +contextual) (by intro z; simp +contextual)
      (by intro z; simp +contextual)
  have c₁ : Commute (assoc D X M Φ) (assoc N a (M ∪ (X ∪ D)) Φ) :=
    commute_assoc_of_mem hA (.inr (.inr subset_rfl)) haN.symm (by simp [hMN.symm, hNX, hND])
      (by simp [haM, haX, haD])
  have c₂ : Commute (assoc D X M Φ) (assoc (M ∪ (X ∪ D)) N a Φ) :=
    commute_assoc_of_mem hA (.inl subset_rfl) (by simp [hMN, hNX.symm, hND.symm])
      (by simp [haM.symm, haX.symm, haD.symm]) haN.symm
  have hh : halfBraid a N c ∈ seriesInside (R := R) (N ∪ a) :=
    halfBraid_mem_seriesInside Finset.subset_union_right Finset.subset_union_left c
  have c₃ : Commute (halfBraid a N c) (assoc (N ∪ a) M (X ∪ D) Φ) :=
    commute_assoc_of_mem hh (.inl subset_rfl) (by simp [hMN.symm, haM])
      (by simp [hNX, hND, haX, haD]) hMXD
  have c₄ : Commute (assoc D X M Φ) (halfBraid a N c) :=
    (commute_of_disjoint hh hA (by simp [hMN.symm, hNX, hND, haM, haX, haD])).symm
  calc _ = assoc D X M Φ * (assoc N a (M ∪ (X ∪ D)) Φ *
        ((assoc (N ∪ a) M (X ∪ D) Φ * halfBraid a N c) * assoc M N a Φ)) := by
        rw [p₁]; simp only [mul_assoc]
    _ = assoc D X M Φ * (assoc N a (M ∪ (X ∪ D)) Φ * (halfBraid a N c *
        (assoc (N ∪ a) M (X ∪ D) Φ * assoc M N a Φ))) := by
        rw [← c₃.eq]; simp only [mul_assoc]
    _ = assoc D X M Φ * assoc N a (M ∪ (X ∪ D)) Φ * halfBraid a N c *
        assoc (M ∪ (X ∪ D)) N a Φ * (assoc N M (X ∪ D) Φ * assoc a (N ∪ M) (X ∪ D) Φ) := by
        rw [p₂]; simp only [mul_assoc]
    _ = assoc N a (M ∪ (X ∪ D)) Φ * halfBraid a N c * assoc (M ∪ (X ∪ D)) N a Φ *
        (assoc D X M Φ * assoc N M (X ∪ D) Φ * assoc a (N ∪ M) (X ∪ D) Φ) := by
        rw [c₁.eq, mul_assoc (assoc N a _ Φ) (assoc D X M Φ), c₄.eq,
          ← mul_assoc (assoc N a _ Φ), mul_assoc _ (assoc D X M Φ) (assoc (M ∪ (X ∪ D)) N a Φ),
          c₂.eq]
        simp only [mul_assoc]
    _ = _ := by rw [p₃]; simp only [mul_assoc]

/-- The crossing on a zigzag is a regrouping between the opposite crossing at the cap and the
crossing with both strands of the cup. -/
theorem assoc_halfBraid_assoc_kink (haM : Disjoint a M) (haN : Disjoint a N) (hMN : Disjoint M N)
    {c : ℤ} (hc : c = 1 ∨ c = -1) :
    assoc N a M Φ * halfBraid a N c * assoc M N a Φ =
      halfBraid a M (-c) * assoc N M a Φ * halfBraid a (N ∪ M) c := by
  have h := halfBraid_union_mul_assoc hΦ hMN.symm haN.symm haM.symm hc
  simp only [halfBraid_comm M a, halfBraid_comm N a, halfBraid_comm (N ∪ M) a] at h
  symm
  calc _ = halfBraid a M (-c) * assoc N M a Φ * (halfBraid a (N ∪ M) c * assoc a N M Φ) *
        assoc M N a Φ := by
        simp only [mul_assoc]
        rw [assoc_mul_rev hΦ haN haM hMN.symm, mul_one]
    _ = halfBraid a M (-c) * (assoc N M a Φ * assoc a M N Φ) * halfBraid a M c * assoc N a M Φ *
        halfBraid a N c * assoc M N a Φ := by
        rw [h]; simp only [mul_assoc]
    _ = _ := by
        rw [assoc_mul_rev hΦ hMN.symm haN.symm haM.symm, mul_one, halfBraid_neg_mul, one_mul]

end Canon.FiniteType.StrandBlocks

end
