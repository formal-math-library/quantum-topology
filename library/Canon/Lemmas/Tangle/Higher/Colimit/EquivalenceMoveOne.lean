import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceInverse
import Canon.Lemmas.Tangle.Higher.Colimit.PlaceMoved

/-!
# The framed pieces of a placed tangle are the moved entries

A tangle placed for a tuple goes to the tuple of the moved entries at the end of their move: the
squashed centres are the new first coordinates, and the transport along the detour is the
comparison of the moved framing.

## Main results

* `HigherTangle.Bridge.graphInf_framedPiece_of_placed`: the graph of a piece of a placed tangle.
-/

open Bundle ProjectionPath RangeProjection

namespace HigherTangle.Bridge

open HigherBord

variable {M k l r q : ℕ} {K : Fin (M + k) → ℕ} {T : TangSimplex 0 M k K l}
  {τ : (∀ i : Fin M, Fin (K (Fin.castAdd k i))) →
    StrSimplex (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
      r k k (fun j => K (Fin.natAdd M j)) l}

/-- The new first coordinates of the entry of a cell. -/
noncomputable def squashedCentre (c : ∀ i : Fin M, Fin (K (Fin.castAdd k i))) (i : ℕ) : ℝ :=
  squash (centreOf c i)

/-- A first coordinate of a placed point. -/
theorem placedPoint_castAdd (c : ℕ → ℝ) (y : Total r k l) (i : Fin M) :
    (placedPoint q M c y).2.1 (Fin.castAdd k i) =
      if (i : ℕ) < q then c i else squash (extendZero r y.1 ((i : ℕ) - q)) := by
  change (Fin.addCases (mixFin q 1 c squash r M y.1) y.2.1 : Fin (M + k) → ℝ) (Fin.castAdd k i) = _
  simp only [Fin.addCases_left, mixFin, mix_one]

/-- A placed point lies in the piece of its cell. -/
theorem placedPoint_mem_piece (hhead : ∀ i : Fin M, T.I (Fin.castAdd k i) = standardIntervals _ l)
    (hK : ∀ i : Fin M, q ≤ (i : ℕ) → K (Fin.castAdd k i) = 1)
    {c : ∀ i : Fin M, Fin (K (Fin.castAdd k i))} {y : Total r k l}
    (hy : placedPoint q M (centreOf c) y ∈ T.M) :
    placedPoint q M (centreOf c) y ∈ T.piece c := by
  refine ⟨hy, fun i => ?_⟩
  rw [hhead i, placedPoint_castAdd]
  change 4 * (((c i).castSucc : ℕ) : ℝ) - 1 < _ ∧ _ < 4 * (((c i).succ : ℕ) : ℝ) - 3
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  split_ifs with hi
  · rw [centreOf, dif_pos i.2, Fin.eta]
    constructor <;> linarith
  · have h0 : (c i : ℕ) = 0 := by
      have := hK i (not_lt.1 hi)
      omega
    obtain ⟨h1, h2⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1
      (squash_sq_lt_one (extendZero r y.1 ((i : ℕ) - q))))
    rw [h0]
    simp only [Nat.cast_zero, mul_zero]
    constructor <;> linarith

/-- The vector of a piece over a vertical vector. -/
noncomputable def squashVec (x : Total 0 (M + k) l) (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k))) :
    (Fin M → ℝ) × (Fin k → ℝ) :=
  (fun i => deriv squash (x.2.1 (Fin.castAdd k i)) * v (Sum.inr (Fin.castAdd k i)),
    fun j => v (Sum.inr (Fin.natAdd M j)))

/-- Unsquashing undoes squashing on vectors. -/
theorem euclid_unsquashVec_squashVec (x : Total 0 (M + k) l)
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k))) :
    euclid 0 (M + k) (unsquashVec (squashTotal x).1 (squashVec x v)) = v := by
  ext a
  rcases a with a | a
  · exact a.elim0
  induction a using Fin.addCases with
  | left i =>
    refine (unsquashVec_castAdd (squashTotal x).1 (squashVec x v) i).trans ?_
    rw [squashVec, ← mul_assoc]
    exact (congrArg (· * _) (deriv_unsquash_mul_deriv_squash _)).trans (one_mul _)
  | right j => exact unsquashVec_natAdd (squashTotal x).1 (squashVec x v) j

/-- A vector that unsquashes to a given one is its squashing. -/
theorem eq_squashVec (x : Total 0 (M + k) l) {u : (Fin M → ℝ) × (Fin k → ℝ)}
    {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k))}
    (h : euclid 0 (M + k) (unsquashVec (squashTotal x).1 u) = v) : u = squashVec x v := by
  subst h
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · refine Eq.trans ?_ (congrArg (deriv squash _ * ·)
      (unsquashVec_castAdd (squashTotal x).1 u i)).symm
    rw [← mul_assoc, mul_comm (deriv squash _)]
    exact ((congrArg (· * u.1 i) (deriv_unsquash_mul_deriv_squash _)).trans (one_mul _)).symm
  · exact (unsquashVec_natAdd (squashTotal x).1 u j).symm

variable (hkq : k ≤ q) (hqM : q ≤ M) (hM : q + r ≤ M)
  (hhead : ∀ i : Fin M, T.I (Fin.castAdd k i) = standardIntervals _ l)
  (hK : ∀ i : Fin M, q ≤ (i : ℕ) → K (Fin.castAdd k i) = 1)
  (hpts : T.M = ⋃ c, placedPoint q M (centreOf c) '' (τ c).M)
  (hplanes : ∀ c (y : (τ c).M) (z : T.M), z.1 = placedPoint q M (centreOf c) y.1 →
    ∀ s, T.complPath z s = RangeProjection.proj (entryPath (τ c) hkq hqM y s))
  {t : Fin (l + 1) → ℝ} (ht : ∀ j, t j = 1)

include hM hplanes in
/-- The frames at the start of the detour span the vertical planes of a placed tangle. -/
theorem range_entryFrame_placed {c} (y : (τ c).M) (x : T.M)
    (hx : x.1 = placedPoint q M (centreOf c) y.1) :
    (entryFrame (τ c) M q squash 1 y).range = verticalPlane T.M x.1 := by
  have e : entryPath (τ c) hkq hqM y 0 = entryFrame (τ c) M q squash 1 y := detour_zero _ _ _
  rw [← range_planeFrame_zero T x, ← range_proj (T.injective_planeFrame x 0), T.proj_planeFrame,
    hplanes c y x hx 0, e,
    range_proj (injective_entryFrame (τ c) hM deriv_squash_pos ⟨zero_le_one, le_rfl⟩ y)]

include hM hplanes ht in
/-- The point of the graph of a piece over a value of the frame is the moved point of the graph
of the entry. -/
theorem bordPoint_eq_movedGraphPoint {c} (y : (τ c).M) (x : T.M)
    (hx : x.1 = placedPoint q M (centreOf c) y.1) (w : EuclideanSpace ℝ (Fin k)) :
    T.bordPoint x (squashVec x.1 (entryFrame (τ c) M q squash 1 y w)) =
      movedGraphPoint (τ c) t (squashedCentre c) hkq hM y w := by
  have ht1 : moveTime t y.1.2.2 = 1 := (moveTime_frameTime_of_one _ ht).1
  have hcoord : ∀ i : Fin M, x.1.2.1 (Fin.castAdd k i) =
      if (i : ℕ) < q then centreOf c i else squash (extendZero r y.1.1 ((i : ℕ) - q)) := fun i => by
    rw [hx, placedPoint_castAdd]
  have htail : ((fun j => x.1.2.1 (Fin.natAdd M j)), x.1.2.2) = y.1.2 := by
    rw [hx]
    exact congrArg Prod.snd (headTotal_joinTotal _)
  refine Prod.ext (Prod.ext (Prod.ext ?_ htail) (Prod.ext ?_ ?_))
    (congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) PUnit.unit) ?_)
  · refine Eq.trans ?_ (extendZero_mixFin hM (moveTime t y.1.2.2) (squashedCentre c)
      squash_squash_zero y.1.1)
    refine congrArg (extendZero M) (funext fun i => ?_)
    change squash (x.1.2.1 (Fin.castAdd k i)) = _
    rw [hcoord, mixFin, ht1, mix_one]
    simp only [apply_ite squash]
    rfl
  · refine congrArg (extendZero M) (funext fun i => ?_)
    change deriv squash (x.1.2.1 (Fin.castAdd k i)) *
      entryFrame (τ c) M q squash 1 y w (Sum.inr (Fin.castAdd k i)) = _
    rw [entryMovedVec_fst, ht1]
    refine (congrArg (deriv squash _ * ·) (shiftLin_padVec_castAdd 1
      (fun j => deriv squash (extendZero r y.1.1 j)) (entryVec (τ c) y w) i)).trans ?_
    simp only [sub_self, zero_mul, zero_add, one_mul]
    split_ifs with hi
    · rw [mul_zero]
    · rw [hcoord, if_neg hi, deriv_comp _ (contDiff_squash.differentiable (by simp) _)
        (contDiff_squash.differentiable (by simp) _)]
      ring
  · exact funext fun j => (shiftLin_natAdd _ j).trans (padVec_natAdd _ j)
  · have hi : moveInstant t y.1.2.2 = 1 := Subtype.ext ht1
    change T.tangentFrame x (unsquashVec (squashTotal x.1).1
      (squashVec x.1 (entryFrame (τ c) M q squash 1 y w))) = _
    rw [T.tangentFrame_apply, euclid_unsquashVec_squashVec, hi,
      show T.complPath x = fun s => RangeProjection.proj (entryPath (τ c) hkq hqM y s) from
        funext (hplanes c y x hx), frameTransport, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, partialTransport_one,
      show entryPath (τ c) hkq (le_of_add_le_left hM) y 1 = (tailIncl M k).toContinuousLinearMap
        from detour_one _ _ _,
      show entryPath (τ c) hkq (le_of_add_le_left hM) y 0 = entryFrame (τ c) M q squash 1 y
        from detour_zero _ _ _]
    have hleft : leftInv (tailIncl M k).toContinuousLinearMap =
        ContinuousLinearMap.adjoint (tailIncl M k).toContinuousLinearMap := by
      rw [leftInv, show (ContinuousLinearMap.adjoint (tailIncl M k).toContinuousLinearMap).comp
        (tailIncl M k).toContinuousLinearMap = 1 from
          ContinuousLinearMap.ext fun v => adjoint_apply_apply (tailIncl M k) v, Ring.inverse_one]
      rfl
    rw [hleft]

include hkq hqM hM hhead hK hpts hplanes ht in
/-- **The piece of a placed tangle is the moved entry at the end.** -/
theorem graphInf_framedPiece_of_placed (c : ∀ i : Fin M, Fin (K (Fin.castAdd k i))) :
    (T.framedPiece c).graphInf = (movedEntry (τ c) t (squashedCentre c) hkq hM).graphInf := by
  ext z
  rw [T.mem_graphInf_framedPiece, mem_graphInf_movedEntry]
  constructor
  · rintro ⟨x, u, hx, hu, rfl⟩
    obtain ⟨c', y, hy, hxy⟩ := Set.mem_iUnion.1 (hpts.subset x.2)
    have hx' : x.1 ∈ T.piece c' :=
      hxy ▸ placedPoint_mem_piece hhead hK (hxy.symm ▸ x.2)
    obtain rfl : c' = c := (T.existsUnique_piece x.2).unique hx' hx
    have hv : euclid 0 (M + k) (unsquashVec (squashTotal x.1).1 u) ∈
        verticalPlane T.M x.1 := by
      rw [mem_verticalPlane_iff, ContinuousLinearEquiv.symm_apply_apply]
      exact hu
    rw [← range_entryFrame_placed hkq hqM hM hplanes ⟨y, hy⟩ x hxy.symm] at hv
    obtain ⟨w, hw⟩ := hv
    refine ⟨⟨y, hy⟩, w, ?_⟩
    rw [eq_squashVec x.1 hw.symm]
    exact (bordPoint_eq_movedGraphPoint hkq hqM hM hplanes ht ⟨y, hy⟩ x hxy.symm w).symm
  · rintro ⟨y, w, rfl⟩
    have hx : placedPoint q M (centreOf c) y.1 ∈ T.M :=
      hpts.superset (Set.mem_iUnion.2 ⟨c, y.1, y.2, rfl⟩)
    refine ⟨⟨_, hx⟩, squashVec _ (entryFrame (τ c) M q squash 1 y w),
      placedPoint_mem_piece hhead hK hx, ?_,
      bordPoint_eq_movedGraphPoint hkq hqM hM hplanes ht y ⟨_, hx⟩ rfl w⟩
    have hv : entryFrame (τ c) M q squash 1 y w ∈
        verticalPlane T.M (placedPoint q M (centreOf c) y.1) := by
      rw [← range_entryFrame_placed hkq hqM hM hplanes y ⟨_, hx⟩ rfl]
      exact ⟨w, rfl⟩
    rw [← euclid_unsquashVec_squashVec (placedPoint q M (centreOf c) y.1)
      (entryFrame (τ c) M q squash 1 y w), mem_verticalPlane_iff,
      ContinuousLinearEquiv.symm_apply_apply] at hv
    exact hv

end HigherTangle.Bridge
