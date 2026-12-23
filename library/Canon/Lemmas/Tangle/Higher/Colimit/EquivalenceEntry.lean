import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceEnds
import Canon.Lemmas.Tangle.Higher.Colimit.PlaceMovedFrame
import Canon.Tangle.Higher.ToBord

/-!
# The frames at the end of the move are those of the framed pieces

The inverse of the framing of a squashed piece of a tangle is the squashing derivative of the
frames of the tangle at the beginning, so the shifted frames at the end of the move are the
shifted frames of the pieces, read in any representative of their graphs.

## Main results

* `HigherTangle.Bridge.entryVec_framedPiece`: the inverse of the framing of a piece.
* `HigherTangle.Bridge.exists_entry_point`, `HigherTangle.Bridge.exists_piece_point`: the points
  of the pieces in another representative.
* `HigherTangle.Bridge.simplexFrame_one_eq_entryPath`: the frames at the end.
-/

open Bundle ProjectionPath
open scoped ContDiff

namespace HigherTangle.Bridge

open HigherBord

/-- The derivatives of unsquashing and squashing are inverse. -/
theorem deriv_unsquash_mul_deriv_squash (u : ℝ) :
    deriv unsquash (squash u) * deriv squash u = 1 := by
  have hU : IsOpen {w : ℝ | w ^ 2 < 1} := isOpen_lt (continuous_pow 2) continuous_const
  have h := ((contDiffOn_unsquash.contDiffAt
      (hU.mem_nhds (squash_sq_lt_one u))).differentiableAt (by simp)).hasDerivAt.comp u
    (contDiff_squash.differentiable (by simp) u).hasDerivAt
  refine h.unique ?_
  rw [show unsquash ∘ squash = id from funext unsquash_squash]
  exact hasDerivAt_id u

variable {M k l : ℕ} {K : Fin (M + k) → ℕ} (σ : TangSimplex 0 M k K l)
  {c : ∀ i : Fin M, Fin (K (Fin.castAdd k i))}

/-- The squashed point of a piece. -/
noncomputable def piecePoint (x : σ.M) (hx : x.1 ∈ σ.piece c) : (σ.framedPiece c).M :=
  ⟨squashTotal x.1, x.1, hx, rfl⟩

/-- **The inverse of the framing of a piece** is the squashing derivative of the frames at the
beginning. -/
theorem entryVec_framedPiece (x : σ.M) (hx : x.1 ∈ σ.piece c) (w : EuclideanSpace ℝ (Fin k)) :
    entryVec (σ.framedPiece c) (piecePoint σ x hx) w =
      ((fun i => deriv squash (x.1.2.1 (Fin.castAdd k i)) *
          σ.planeFrame x 0 w (Sum.inr (Fin.castAdd k i))),
        fun j => σ.planeFrame x 0 w (Sum.inr (Fin.natAdd M j))) := by
  set v : (Fin M → ℝ) × (Fin k → ℝ) :=
    ((fun i => deriv squash (x.1.2.1 (Fin.castAdd k i)) *
        σ.planeFrame x 0 w (Sum.inr (Fin.castAdd k i))),
      fun j => σ.planeFrame x 0 w (Sum.inr (Fin.natAdd M j))) with hv
  have e : euclid 0 (M + k) (unsquashVec (squashTotal x.1).1 v) = σ.planeFrame x 0 w := by
    ext a
    rcases a with a | a
    · exact a.elim0
    induction a using Fin.addCases with
    | left i =>
      refine (unsquashVec_castAdd (squashTotal x.1).1 v i).trans ?_
      rw [hv, ← mul_assoc]
      exact (congrArg (· * _) (deriv_unsquash_mul_deriv_squash _)).trans (one_mul _)
    | right j => exact unsquashVec_natAdd (squashTotal x.1).1 v j
  have hmem : v ∈ verticalSpace (σ.framedPiece c).M (piecePoint σ x hx).1 := by
    refine (σ.mem_verticalSpace_squashPiece c hx v).2 ?_
    have h1 : σ.planeFrame x 0 w ∈ verticalPlane σ.M x.1 := by
      rw [← range_planeFrame_zero]
      exact ⟨w, rfl⟩
    obtain ⟨u, hu, hue⟩ := h1
    exact ((euclid 0 (M + k)).injective (hue.trans e.symm) : u = _) ▸ hu
  have ht : (σ.framedPiece c).triv (piecePoint σ x hx) ⟨v, hmem⟩ = w := by
    refine (σ.framedPiece_triv c (piecePoint σ x hx) ⟨v, hmem⟩).trans ?_
    refine (congrArg (fun y : σ.M => σ.tangentFrame y (unsquashVec (squashTotal x.1).1 v))
      (a₂ := x) (Subtype.ext (unsquashTotal_squashTotal x.1))).trans ?_
    rw [σ.tangentFrame_apply, e, σ.transport_planeFrame_zero]
    exact adjoint_apply_apply (tailIncl M k) w
  exact congrArg Subtype.val ((σ.framedPiece c).triv (piecePoint σ x hx) |>.symm_apply_eq.2 ht.symm)

/-- The shifted frames at the end of the move are those of the pieces. -/
theorem shiftLin_comp_planeFrame_eq_entryFrame {q : ℕ} (x : σ.M) (hx : x.1 ∈ σ.piece c) :
    (shiftLin M k q 1 (moveFactor x.1)).comp (σ.planeFrame x 0) =
      entryFrame (σ.framedPiece c) M q squash 1 (piecePoint σ x hx) := by
  refine ContinuousLinearMap.ext fun w => ?_
  ext a
  rcases a with a | a
  · exact a.elim0
  refine Eq.trans ?_ (congrArg (fun v => shiftLin M k q 1 _ (padVec M M k v) (Sum.inr a))
    (entryVec_framedPiece σ x hx w)).symm
  induction a using Fin.addCases with
  | left i =>
    rw [ContinuousLinearMap.comp_apply, shiftLin_castAdd, shiftLin_padVec_castAdd, shiftCoord]
    simp only [sub_self, zero_mul, zero_add, one_mul]
    by_cases hi : (i : ℕ) < q
    · rw [if_neg (not_le.2 hi), if_pos hi]
    · rw [if_pos (not_lt.1 hi), if_neg hi]
      have hj : (i : ℕ) - q < M := by omega
      simp only [piecePoint, moveFactor, extendZero, dif_pos hj, squashTotal, headTotal]
      rw [deriv_comp _ (contDiff_squash.differentiable (by simp) _)
        (contDiff_squash.differentiable (by simp) _)]
      ring
  | right j =>
    rw [ContinuousLinearMap.comp_apply, shiftLin_natAdd, shiftLin_natAdd, padVec_natAdd]

variable {r : ℕ} {K' : Fin k → ℕ}
  {τ : StrSimplex (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
    r k k K' l}

/-- Points of simplices with the same graph have the same vectors. -/
theorem entryVec_congr {r' : ℕ} {τ' : StrSimplex (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) r' k k K' l}
    (h : τ.graphInf = τ'.graphInf) {y : τ.M} {y' : τ'.M} (hy : y.1.toInf = y'.1.toInf)
    (w : EuclideanSpace ℝ (Fin k)) :
    extendZero r (entryVec τ y w).1 = extendZero r' (entryVec τ' y' w).1 ∧
      (entryVec τ y w).2 = (entryVec τ' y' w).2 := by
  let q : verticalBundle τ.M := ⟨(y.1, entryVec τ y w), y.2, ((τ.triv y).symm w).2⟩
  obtain ⟨⟨⟨p, v⟩, hp, hv⟩, e⟩ : ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), τ.total q) ∈
      τ'.graphInf := h ▸ ⟨q, rfl⟩
  obtain rfl : p = y'.1 := Total.toInf_injective ((congrArg (fun z => z.1.1) e).trans hy)
  have e2 : τ'.triv y' ⟨v, hv⟩ = w := by
    have h2 : τ'.triv ⟨y'.1, hp⟩ ⟨v, hv⟩ = τ.triv y ((τ.triv y).symm w) :=
      congrArg (fun z => z.2.2) e
    exact h2.trans ((τ.triv y).apply_symm_apply w)
  have e3 : entryVec τ' y' w = v :=
    congrArg Subtype.val ((τ'.triv y').symm_apply_eq.2 e2.symm)
  rw [e3]
  exact ⟨(congrArg (fun z => z.1.2.1) e).symm, (congrArg (fun z => z.1.2.2) e).symm⟩

/-- A point of a piece has a point over it in every representative of its graph. -/
theorem exists_entry_point (h : τ.graphInf = (σ.framedPiece c).graphInf) (x : σ.M)
    (hx : x.1 ∈ σ.piece c) : ∃ y : τ.M, y.1.toInf = (piecePoint σ x hx).1.toInf := by
  let q : verticalBundle (σ.framedPiece c).M :=
    ⟨((piecePoint σ x hx).1, 0), (piecePoint σ x hx).2, zero_mem _⟩
  obtain ⟨q', e⟩ : ((q.1.1.toInf, (extendZero M q.1.2.1, q.1.2.2)),
      (σ.framedPiece c).total q) ∈ τ.graphInf := h ▸ ⟨q, rfl⟩
  exact ⟨⟨q'.1.1, q'.2.1⟩, congrArg (fun z => z.1.1) e⟩

/-- A point of a representative of the graph of a piece lies over a point of the piece. -/
theorem exists_piece_point (h : τ.graphInf = (σ.framedPiece c).graphInf) (y : τ.M) :
    ∃ (x : σ.M) (hx : x.1 ∈ σ.piece c), y.1.toInf = (piecePoint σ x hx).1.toInf := by
  let q : verticalBundle τ.M := ⟨(y.1, 0), y.2, zero_mem _⟩
  obtain ⟨⟨⟨p, v⟩, ⟨x, hx, hxp⟩, hv⟩, e⟩ : ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)),
      τ.total q) ∈ (σ.framedPiece c).graphInf := h ▸ ⟨q, rfl⟩
  refine ⟨⟨x, hx.1⟩, hx, (congrArg (fun z => z.1.1) e).symm.trans ?_⟩
  exact congrArg Total.toInf hxp.symm

/-- Including in the same space changes nothing. -/
theorem padIncl_self_apply (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k))) :
    padIncl (le_refl M) k v = v := by
  ext a
  rcases a with a | a
  · exact a.elim0
  induction a using Fin.addCases with
  | left i => exact (padIncl_castAdd (le_refl M) v i).trans (dif_pos i.2)
  | right j => exact padIncl_natAdd (le_refl M) v j

/-- **The frames at the end of the move** are the paths of frames of the representatives of the
pieces. -/
theorem simplexFrame_one_eq_entryPath {q : ℕ} (hkq : k ≤ q) (hqM : q ≤ M) (hM : q + r ≤ M)
    {τ : StrSimplex (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
      r k k (fun j => K (Fin.natAdd M j)) l}
    (h : τ.graphInf = (σ.framedPiece c).graphInf) (x : σ.M) (hx : x.1 ∈ σ.piece c) (y : τ.M)
    (hy : y.1.toInf = (piecePoint σ x hx).1.toInf) (s : unitInterval) :
    simplexFrame hkq hqM σ (fun _ => 1) x s = entryPath τ hkq hqM y s := by
  rw [simplexFrame_one, entryPath, shiftLin_comp_planeFrame_eq_entryFrame σ x hx,
    ← padIncl_entryFrame (le_refl M) hM (congrArg Prod.fst hy :)
      (fun w => entryVec_congr h hy w) squash 1]
  exact congrArg (fun A => detour _ A _ s)
    (ContinuousLinearMap.ext fun w => padIncl_self_apply _)

end HigherTangle.Bridge
