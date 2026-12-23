import Canon.Other.Proofs.Lemmas.Knot.SaddleSplice.Basic
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Pieces

/-!
# Directions at the rim of a saddle

Where two links agree outside an open disc and point the same way, an arc of the one over the disc
does not end where an arc of the other begins.

## Main results

* `Link.IsArc.not_isArc_of_finish`.
-/

noncomputable section

open Set Function

namespace Canon.Link

variable {L K : Link} {centre : ℝ × ℝ} {radius : ℝ}
  {e p q : EuclideanSpace ℝ (Fin 3)} {A A' B : Set (EuclideanSpace ℝ (Fin 3))}

/-- No arc over the disc begins where one of a link with the same outer points and directions
ends. -/
theorem IsArc.not_isArc_of_finish {D : LinkDiagram} (V : D.Drawing L)
    (hsame : L.image \ cylinderOver (openRoundDisc centre radius) =
      K.image \ cylinderOver (openRoundDisc centre radius))
    (hdir : ∀ i u k v, L.shadow i u ∉ openRoundDisc centre radius → K.curve k v = L.curve i u →
      ∃ c : ℝ, 0 < c ∧ deriv (L.curve i) u = c • deriv (K.curve k) v)
    (hinter : L.image ∩ cylinderOver (roundDisc centre radius) ⊆ A ∪ A') (hclosed : IsClosed A')
    (hp : p ∉ A') (hpout : p ∉ cylinderOver (openRoundDisc centre radius)) (hA : L.IsArc e p A)
    (hin : ∀ y ∈ B, y ∈ cylinderOver (openRoundDisc centre radius) ∨ y = p ∨ y = q) :
    ¬ K.IsArc p q B := by
  rintro ⟨k, σ, τ, hστ, hτ, hσ, hτq, hB, -⟩
  obtain ⟨i, s, t, hst, hts, -, ht, hA, hclearA⟩ := hA
  -- a short stretch after the arc is outside and without crossings
  obtain ⟨δ₀, hδ₀, hclear⟩ : ∃ δ₀ > 0, ∀ u ∈ Ioo t (t + δ₀), ¬ L.IsDoublePoint (i, u) := by
    rcases V.exists_piece (hclearA t (right_mem_Icc.2 hst.le)) with
      ⟨z, z', a, b, hE, ha, hb⟩ | ⟨n, rfl⟩
    · exact ⟨b - t, by linarith, fun u hu => hE.clear u ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
    · refine ⟨1, one_pos, fun u _ hd => ?_⟩
      obtain ⟨z, hz⟩ := V.exists_strand_of_isDoublePoint hd
      exact (V.freeCircle n).2 z (L.eq_imp _ _ _ _ hz).1
  obtain ⟨η, hη, hnear⟩ := Metric.isOpen_iff.1
    (hclosed.isOpen_compl.preimage (L.smooth i).continuous) t
    (show L.curve i t ∈ A'ᶜ from ht.symm ▸ hp)
  set δ := min (min δ₀ η) (s + 1 - t) / 2 with hδdef
  have hδ : 0 < δ := by
    have : 0 < min (min δ₀ η) (s + 1 - t) := lt_min (lt_min hδ₀ hη) (by linarith)
    linarith
  have hδ' : δ < δ₀ ∧ δ < η ∧ δ < s + 1 - t := by
    have h₁ := min_le_left (min δ₀ η) (s + 1 - t)
    have h₂ := min_le_right (min δ₀ η) (s + 1 - t)
    have h₃ := min_le_left δ₀ η
    have h₄ := min_le_right δ₀ η
    exact ⟨by linarith, by linarith, by linarith⟩
  have hout : ∀ u ∈ Icc t (t + δ),
      L.curve i u ∉ cylinderOver (openRoundDisc centre radius) := by
    intro u hu hin
    rcases eq_or_lt_of_le hu.1 with rfl | hlt
    · exact hpout (ht ▸ hin)
    rcases hinter ⟨mem_iUnion.2 ⟨i, u, rfl⟩, IsSplice.cylinder_mono hin⟩ with hm | hm
    · rw [← hA] at hm
      obtain ⟨v, hv, he⟩ := hm
      obtain ⟨-, n, hn⟩ := L.eq_imp _ _ _ _ he
      have : (0 : ℝ) < n ∧ (n : ℝ) < 1 := ⟨by linarith [hv.2], by linarith [hv.1, hu.2, hδ'.2.2]⟩
      obtain ⟨h0, h1⟩ := this
      have h0' : (0 : ℤ) < n := by exact_mod_cast h0
      have h1' : n < (1 : ℤ) := by exact_mod_cast h1
      omega
    · exact hnear (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        linarith [hu.2, hδ'.2.1]) hm
  have hrun : K.IsRun p (L.curve i (t + δ)) (L.curve i '' Icc t (t + δ)) :=
    IsRun.transfer (U := openRoundDisc centre radius) hsame hdir
      ⟨i, t, t + δ, by linarith, ht, rfl, rfl,
        fun u hu => hclear u ⟨hu.1, by linarith [hu.2, hδ'.1]⟩⟩
      (by rintro _ ⟨u, hu, rfl⟩; exact hout u hu)
  -- it runs into the arc
  obtain ⟨j, a, b, hab, ha, -, himg, -⟩ := hrun
  obtain ⟨rfl, m, hm⟩ := K.eq_imp _ _ _ _ (ha.trans hσ.symm)
  set u := min b (a + (τ - σ) / 2) with hu
  have hau : a < u := lt_min hab (by linarith)
  have huτ : u + m < τ := by linarith [min_le_right b (a + (τ - σ) / 2)]
  obtain ⟨w, hw, hwu⟩ := himg.subset ⟨u, ⟨hau.le, min_le_left _ _⟩, rfl⟩
  have hshift : K.curve j (u + m) = K.curve j u := K.curve_add_int j u m
  have hmemB : K.curve j (u + m) ∈ B := by
    rw [← hB]
    exact ⟨u + m, ⟨by linarith, huτ.le⟩, rfl⟩
  rcases hin _ hmemB with h | h | h
  · exact hout w hw (by rwa [hwu, ← hshift])
  · obtain ⟨-, n, hn⟩ := K.eq_imp _ _ _ _ (h.trans hσ.symm)
    have h0 : (-1 : ℝ) < n ∧ (n : ℝ) < 0 := ⟨by linarith, by linarith⟩
    have h0' : (-1 : ℤ) < n := by exact_mod_cast h0.1
    have h1' : n < (0 : ℤ) := by exact_mod_cast h0.2
    omega
  · obtain ⟨-, n, hn⟩ := K.eq_imp _ _ _ _ (h.trans hτq.symm)
    have h0 : (0 : ℝ) < n ∧ (n : ℝ) < 1 := ⟨by linarith, by linarith⟩
    have h0' : (0 : ℤ) < n := by exact_mod_cast h0.1
    have h1' : n < (1 : ℤ) := by exact_mod_cast h0.2
    omega

end Canon.Link
