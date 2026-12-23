import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceEntry

/-!
# The end of the move is the placed tuple of the pieces

A family of tangles with the standard intervals in the first directions, whose points are the
centres and the shifted squashed coordinates of representatives of the framed pieces and whose
frames are their entry paths, is the end of the move.

## Main results

* `HigherTangle.Bridge.movedTang_one_eq`.
-/

open ProjectionPath

namespace HigherTangle.Bridge

open HigherBord

variable {M k l q r : ℕ} {K : Fin (M + k) → ℕ} {σ : TangSimplex 0 M k K l}
  {τ : (∀ i : Fin M, Fin (K (Fin.castAdd k i))) →
    StrSimplex (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
      r k k (fun j => K (Fin.natAdd M j)) l}
  (hτ : ∀ c, (τ c).graphInf = (σ.framedPiece c).graphInf)

/-- The point at which a point of a representative of the piece of a cell is placed. -/
noncomputable def placedPoint (q M : ℕ) (c : ℕ → ℝ) (y : Total r k l) : Total 0 (M + k) l :=
  joinTotal (mixFin q 1 c squash r M y.1, y.2)

/-- At the end a point of a piece is placed over its point in the representative. -/
theorem movedPoint_one_eq {c : ∀ i : Fin M, Fin (K (Fin.castAdd k i))} {x : Total 0 (M + k) l}
    (hx : x ∈ σ.piece c) {y : Total r k l} (hy : y.toInf = (squashTotal x).toInf) :
    movedPoint q σ (fun _ => 1) x = placedPoint q M (centreOf c) y := by
  have h1 : extendZero r y.1 = extendZero M (squashTotal x).1 := congrArg Prod.fst hy
  have h2 : y.2 = (squashTotal x).2 := congrArg Prod.snd hy
  rw [movedPoint, placedPoint, h2]
  refine congrArg joinTotal (Prod.ext (funext fun i => ?_) rfl)
  change movedHead q σ (fun _ => 1) (headTotal x) i = mixFin q 1 (centreOf c) squash r M y.1 i
  rw [movedHead_one, centre_eq hx, mixFin, mix_one, h1]
  by_cases hi : (i : ℕ) < q
  · simp [hi]
  · have hj : (i : ℕ) - q < M := by omega
    simp only [if_neg hi, extendZero, dif_pos hj]
    rfl

include hτ in
/-- **The end of the move is the placed tuple.** -/
theorem movedTang_one_eq (h : IsThin σ q) (hkq : k ≤ q) (hqM : q ≤ M) (hM : q + r ≤ M)
    (hK : ∀ i : Fin M, q ≤ (i : ℕ) → K (Fin.castAdd k i) = 1) (T : TangSimplex 0 M k K l)
    (hhead : ∀ i : Fin M, T.I (Fin.castAdd k i) = standardIntervals _ l)
    (htail : ∀ j : Fin k, T.I (Fin.natAdd M j) = σ.I (Fin.natAdd M j))
    (hpts : T.M = ⋃ c, placedPoint q M (centreOf c) '' (τ c).M)
    (hplanes : ∀ c (y : (τ c).M) (z : T.M), z.1 = placedPoint q M (centreOf c) y.1 →
      ∀ s, T.complPath z s = RangeProjection.proj (entryPath (τ c) hkq hqM y s)) :
    movedTang h (fun _ => 1) hkq hqM hK = T := by
  have hI : (movedTang h (fun _ => 1) hkq hqM hK).I = T.I := by
    funext i
    rw [movedTang_I]
    induction i using Fin.addCases with
    | left i => rw [movedIntervals_one, hhead]
    | right j => rw [movedIntervals_natAdd, htail]
  have hM' : (movedTang h (fun _ => 1) hkq hqM hK).M = T.M := by
    rw [movedTang_M, hpts]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨c, hc, -⟩ := σ.existsUnique_piece hx
      obtain ⟨y, hy⟩ := exists_entry_point σ (hτ c) ⟨x, hx⟩ hc
      exact Set.mem_iUnion.2 ⟨c, y.1, y.2, (movedPoint_one_eq hc hy).symm⟩
    · rintro hz
      obtain ⟨c, y, hy, rfl⟩ := Set.mem_iUnion.1 hz
      obtain ⟨x, hx, hxy⟩ := exists_piece_point σ (hτ c) ⟨y, hy⟩
      exact ⟨x.1, x.2, movedPoint_one_eq hx hxy⟩
  refine ext_complPath (PBordSimplex.ext hI hM') fun z hz s => ?_
  obtain ⟨x, hx, hxz⟩ := (movedTang_M h (fun _ => 1) hkq hqM hK).subset z.2
  obtain ⟨c, hc, -⟩ := σ.existsUnique_piece hx
  obtain ⟨y, hy⟩ := exists_entry_point σ (hτ c) ⟨x, hx⟩ hc
  rw [complPath_movedTang h (fun _ => 1) hkq hqM hK ⟨x, hx⟩ z hxz.symm,
    hplanes c y ⟨z.1, hz⟩ (hxz.symm.trans (movedPoint_one_eq hc hy)),
    simplexFrame_one_eq_entryPath σ hkq hqM hM (hτ c) ⟨x, hx⟩ hc y hy]

end HigherTangle.Bridge
