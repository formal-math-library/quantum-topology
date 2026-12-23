import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceSimplex
import Canon.Lemmas.Tangle.Higher.Colimit.SequenceUnit
import Canon.Lemmas.Tangle.Higher.BordStabilisation

/-!
# The moved family of tangles commutes with stabilisation

A thin family of tangles is thin with one more coordinate, and moving it commutes with putting
the coordinate in.

## Main results

* `HigherTangle.Bridge.movedTang_insertCoord`: the moved family with one more coordinate.
-/

open CategoryTheory Simplicial ContinuousLinearMap ProjectionPath

namespace HigherTangle.Bridge

open HigherBord HigherCat

variable {M k l q : ℕ} {K : Fin (M + k) → SimplexCategory}
  (σ : TangSimplex 0 M k (fun i => (K i).len) l)

/-- An old coordinate of `ℝ^(M+1)`. -/
theorem skipNew_castAdd (i : Fin M) :
    skipNew M k (Fin.castAdd k i) = Fin.castAdd k i.castSucc := by
  simp [skipNew]

/-- A coordinate of `ℝ^k` among the new ones. -/
theorem skipNew_natAdd (j : Fin k) : skipNew M k (Fin.natAdd M j) = Fin.natAdd (M + 1) j := by
  simp [skipNew]

/-- The values of the inclusion of the hyperplane. -/
theorem inclNew_apply (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k))) (i : Fin (M + 1 + k)) :
    inclNew 0 M k v (Sum.inr i) = (insertSlot M k i).elim 0 fun j => v (Sum.inr j) :=
  rfl

/-- With one more coordinate a thin family is thin. -/
theorem IsThin.insertCoord {σ : TangSimplex 0 M k (fun i => (K i).len) l} (h : IsThin σ q) :
    IsThin σ.insertCoord q where
  point x hx i hi := by
    induction i using Fin.lastCases with
    | last => exact hx.2
    | cast j =>
      have e := h.point (dropNew x) hx.1 j (by simp only [Fin.val_castSucc] at hi; omega)
      simpa [dropNew, skipNew_castAdd] using e
  compl x τ v i hi := by
    rw [σ.complPath_insertCoord x]
    simp only [ProjectionPath.conj, ContinuousLinearMap.comp_apply]
    rw [LinearIsometry.coe_toContinuousLinearMap, inclNew_apply]
    induction i using Fin.lastCases with
    | last =>
      rw [show insertSlot M k (Fin.castAdd k (Fin.last M)) = none from insertSlot_newCoord]
      rfl
    | cast j =>
      rw [← skipNew_castAdd, insertSlot_skipNew]
      exact h.compl _ τ _ j (by simp only [Fin.val_castSucc] at hi; omega)

/-- The new direction carries a single gap. -/
theorem len_insertIndex_of_le (hK : ∀ i : Fin M, q ≤ (i : ℕ) → (K (Fin.castAdd k i)).len = 1)
    (i : Fin (M + 1)) (hi : q ≤ (i : ℕ)) :
    (((insertIndex M k).obj K) (Fin.castAdd k i)).len = 1 := by
  induction i using Fin.lastCases with
  | last => simp [insertIndex, selectIndex, Fin.lastCases_last]
  | cast j =>
    simpa [insertIndex, selectIndex] using hK j (by simpa using hi)

/-- The padded sequence of a point of the hyperplane is that of its old coordinates. -/
theorem extendZero_head_of_newCoord {x : Total 0 (M + 1 + k) l}
    (hx : x.2.1 (newCoord M k) = 0) :
    extendZero (M + 1) (headTotal x).1 = extendZero M (headTotal (dropNew x)).1 := by
  funext i
  rcases lt_trichotomy i M with hi | rfl | hi
  · rw [extendZero, extendZero, dif_pos hi, dif_pos (show i < M + 1 by omega)]
    simp only [headTotal, dropNew, skipNew_castAdd]
    rfl
  · rw [extendZero, extendZero, dif_pos (Nat.lt_succ_self i), dif_neg (lt_irrefl i)]
    exact hx
  · rw [extendZero_of_le _ (by omega), extendZero_of_le _ (by omega)]

/-- The centres at a point of the hyperplane. -/
theorem centre_insertCoord {x : Total 0 (M + 1 + k) l} (hx : x ∈ σ.insertCoord.M) :
    centre σ.insertCoord x = centre σ (dropNew x) := by
  obtain ⟨c', hc', -⟩ := σ.insertCoord.existsUnique_piece hx
  obtain ⟨c, hc, -⟩ := σ.existsUnique_piece hx.1
  let c'' : ∀ i : Fin (M + 1), Fin (((insertIndex M k).obj K) (Fin.castAdd k i)).len :=
    Fin.lastCases (motive := fun i => Fin (((insertIndex M k).obj K) (Fin.castAdd k i)).len)
      ⟨0, (c' (Fin.last M)).pos⟩ fun i => ⟨(c i).1, by
        have : (((insertIndex M k).obj K) (Fin.castAdd k i.castSucc)).len =
            (K (Fin.castAdd k i)).len := by simp [insertIndex, selectIndex]
        rw [this]
        exact (c i).2⟩
  have hc'' : x ∈ σ.insertCoord.piece c'' :=
    (σ.mem_piece_insertCoord c'' c (fun i => by simp [c'']) hx).2 hc
  rw [centre_eq hc'', centre_eq hc]
  funext i
  rcases lt_trichotomy i M with hi | rfl | hi
  · rw [centreOf, centreOf, dif_pos hi, dif_pos (show i < M + 1 by omega)]
    have : c'' ⟨i, by omega⟩ = c'' (Fin.castSucc ⟨i, hi⟩) := rfl
    rw [this]
    simp [c'', -Fin.castSucc_mk]
  · rw [centreOf, centreOf, dif_pos (Nat.lt_succ_self i), dif_neg (lt_irrefl i)]
    rw [show (⟨i, Nat.lt_succ_self i⟩ : Fin (i + 1)) = Fin.last i from rfl]
    simp [c'']
  · rw [centreOf, centreOf, dif_neg (by omega), dif_neg (by omega)]

variable {σ} (h : IsThin σ q) (c : Fin (l + 1) → ℝ) (hkq : k ≤ q) (hqM : q ≤ M)

include h hqM in
/-- The moved point of a point of the hyperplane. -/
theorem dropNew_movedPoint {x : Total 0 (M + 1 + k) l} (hx : x ∈ σ.insertCoord.M) :
    dropNew (movedPoint q σ.insertCoord c x) = movedPoint q σ c (dropNew x) ∧
      (movedPoint q σ.insertCoord c x).2.1 (newCoord M k) = 0 := by
  have he := extendZero_head_of_newCoord hx.2
  have hc := centre_insertCoord σ hx
  have hz := h.headTotal_eq_zero (y := headTotal (dropNew x)) ⟨_, hx.1, rfl⟩
  have key : ∀ i : Fin (M + 1), movedHead q σ.insertCoord c (headTotal x) i =
      mix q (moveTime c x.2.2) (centre σ (dropNew x)) (squash ∘ squash)
        (extendZero M (headTotal (dropNew x)).1) i := fun i => by
    rw [movedHead, joinTotal_headTotal, hc, mixFin, he]
    rfl
  refine ⟨Prod.ext rfl (Prod.ext (funext fun a => ?_) rfl), ?_⟩
  · induction a using Fin.addCases with
    | left j =>
      simp only [dropNew, skipNew_castAdd, movedPoint, joinTotal, Fin.addCases_left]
      rw [key, movedHead, joinTotal_headTotal, mixFin]
      rfl
    | right j =>
      simp only [dropNew, skipNew_natAdd, movedPoint, joinTotal, Fin.addCases_right]
      simp [headTotal, skipNew_natAdd]
  · simp only [newCoord, movedPoint, joinTotal, Fin.addCases_left]
    rw [key]
    have e := congrFun (extendZero_mixFin_self hqM (moveTime c x.2.2) (centre σ (dropNew x))
      squash_squash_zero hz) M
    rw [extendZero_of_le _ le_rfl] at e
    exact e.symm

variable (hK : ∀ i : Fin M, q ≤ (i : ℕ) → (K (Fin.castAdd k i)).len = 1)

/-- The moved intervals with one more direction. -/
theorem movedIntervals_insertCoord :
    movedIntervals σ.insertCoord c = insertIntervals K (movedIntervals σ c) := by
  have aux : ∀ o : Option (Fin (M + k)),
      (∀ j, o = some j → movedIntervals σ c j =
        IntSimplex.conv (fun i => 2 * c i) (σ.I j) (standardIntervals _ l)) →
      IntSimplex.conv (fun i => 2 * c i) (insertAux K σ.I o) (standardIntervals _ l) =
        insertAux K (movedIntervals σ c) o := by
    intro o ho
    rcases o with - | j
    · exact IntSimplex.conv_self _ _
    · exact (ho j rfl).symm
  funext i
  induction i using Fin.addCases with
  | left i =>
    rw [movedIntervals_castAdd]
    refine aux (insertSlot M k (Fin.castAdd k i)) fun j hj => ?_
    induction i using Fin.lastCases with
    | last => simp [insertSlot] at hj
    | cast i =>
      obtain rfl : Fin.castAdd k i = j := by simpa [insertSlot] using hj
      exact movedIntervals_castAdd σ c i
  | right i =>
    rw [movedIntervals_natAdd]
    have : ∀ (o : Option (Fin (M + k))), o = some (Fin.natAdd M i) →
        insertAux K σ.I o = insertAux K (movedIntervals σ c) o := by
      rintro o rfl
      exact (movedIntervals_natAdd σ c i).symm
    exact this _ (by simp [insertSlot])

/-- The shifting derivative commutes with the inclusion of the hyperplane on thin vectors. -/
theorem shiftLin_inclNew (t : ℝ) (d : ℕ → ℝ) (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)))
    (hv : ∀ i : Fin M, M ≤ q + i → v (Sum.inr (Fin.castAdd k i)) = 0) :
    shiftLin (M + 1) k q t d (inclNew 0 M k v) = inclNew 0 M k (shiftLin M k q t d v) := by
  have hc : ∀ j : Fin M, inclNew 0 M k v (Sum.inr (Fin.castAdd k j.castSucc)) =
      v (Sum.inr (Fin.castAdd k j)) := fun j => by
    rw [inclNew_apply, ← skipNew_castAdd, insertSlot_skipNew]
    rfl
  ext a
  rcases a with a | a
  · exact a.elim0
  induction a using Fin.addCases with
  | right j =>
    rw [shiftLin_natAdd, ← skipNew_natAdd, inclNew_apply, inclNew_apply, insertSlot_skipNew]
    exact (shiftLin_natAdd v j).symm
  | left i =>
    rw [shiftLin_castAdd, shiftCoord]
    induction i using Fin.lastCases with
    | last =>
      have h0 : ∀ w, inclNew 0 M k w (Sum.inr (Fin.castAdd k (Fin.last M))) = 0 := fun w => by
        rw [inclNew_apply,
          show insertSlot M k (Fin.castAdd k (Fin.last M)) = none from insertSlot_newCoord]
        rfl
      rw [h0, h0]
      split_ifs with hq
      · by_cases hq0 : q = 0
        · have : (⟨((Fin.last M : Fin (M + 1)) : ℕ) - q, by simp⟩ : Fin (M + 1)) =
              Fin.last M := Fin.ext (by simp [hq0])
          rw [this, h0]
          simp
        · have : (⟨((Fin.last M : Fin (M + 1)) : ℕ) - q, by simp⟩ : Fin (M + 1)) =
              (⟨M - q, by simp at hq; omega⟩ : Fin M).castSucc := Fin.ext (by simp)
          rw [this, hc, hv _ (by simp only; omega)]
          simp
      · simp
    | cast j =>
      rw [hc, inclNew_apply (shiftLin M k q t d v), ← skipNew_castAdd, insertSlot_skipNew]
      refine Eq.trans ?_ (shiftLin_castAdd v j).symm
      rw [shiftCoord]
      simp only [Fin.val_castSucc]
      split_ifs with hq
      · have : (⟨(j : ℕ) - q, by omega⟩ : Fin (M + 1)) =
            (⟨(j : ℕ) - q, by omega⟩ : Fin M).castSucc := rfl
        rw [this, hc]
      · rfl

include hqM in
/-- The detour coordinates with one more coordinate. -/
theorem auxIncl_succ : auxIncl (k := k) (M := M + 1) hkq (hqM.trans M.le_succ) =
    (inclNew 0 M k).toContinuousLinearMap.comp (auxIncl hkq hqM) := by
  refine ContinuousLinearMap.ext fun w => ?_
  ext a
  rcases a with a | a
  · exact a.elim0
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, inclNew_apply]
  rcases eq_newCoord_or_skipNew a with rfl | ⟨j, rfl⟩
  · rw [insertSlot_newCoord]
    exact coordIncl_apply_eq_zero _ w fun b hb => by
      have := congrArg Fin.val (Sum.inr_injective hb)
      simp [newCoord] at this
      omega
  · rw [insertSlot_skipNew]
    induction j using Fin.addCases with
    | right j =>
      refine (coordIncl_apply_eq_zero _ w fun b hb => ?_).trans
        (coordIncl_apply_eq_zero _ w fun b hb => ?_).symm
      · have := congrArg Fin.val (Sum.inr_injective hb)
        simp [skipNew] at this
        omega
      · have := congrArg Fin.val (Sum.inr_injective hb)
        simp at this
        omega
    | left j =>
      by_cases hj : ∃ b : Fin k, (j : ℕ) = q - k + b
      · obtain ⟨b, hb⟩ := hj
        have hj' : j = ⟨q - k + b, by omega⟩ := Fin.ext hb
        rw [hj', skipNew_castAdd]
        exact (coordIncl_apply_apply _ w b).trans (coordIncl_apply_apply _ w b).symm
      · refine (coordIncl_apply_eq_zero _ w fun b hb => ?_).trans
          (coordIncl_apply_eq_zero _ w fun b hb => ?_).symm
        · have := congrArg Fin.val (Sum.inr_injective hb)
          simp [skipNew] at this
          exact hj ⟨b, this⟩
        · have := congrArg Fin.val (Sum.inr_injective hb)
          simp at this
          exact hj ⟨b, this⟩

/-- The frames with one more coordinate. -/
theorem planeFrame_insertCoord (x : σ.insertCoord.M) (τ : unitInterval) :
    σ.insertCoord.planeFrame x τ =
      (inclNew 0 M k).toContinuousLinearMap.comp (σ.planeFrame ⟨dropNew x.1, x.2.1⟩ τ) := by
  have hL : (adjoint (tailIncl (M + 1) k).toContinuousLinearMap).comp
      (inclNew 0 M k).toContinuousLinearMap =
      adjoint (tailIncl M k).toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun v => ?_
    ext j
    rw [ContinuousLinearMap.comp_apply, tailIncl, tailIncl, adjoint_coordIncl, adjoint_coordIncl,
      LinearIsometry.coe_toContinuousLinearMap, inclNew_apply, Function.Embedding.coeFn_mk,
      ← skipNew_natAdd, insertSlot_skipNew]
    rfl
  rw [TangSimplex.planeFrame, σ.complPath_insertCoord x, frameAlong_conj, hL]
  rfl

include h in
/-- The moved frames with one more coordinate. -/
theorem simplexFrame_insertCoord (x : σ.insertCoord.M) (τ : unitInterval) :
    simplexFrame hkq (hqM.trans M.le_succ) σ.insertCoord c x τ =
      (inclNew 0 M k).toContinuousLinearMap.comp
        (simplexFrame hkq hqM σ c ⟨dropNew x.1, x.2.1⟩ τ) := by
  have hd : moveFactor x.1 = moveFactor (dropNew x.1) := funext fun i => by
    rw [moveFactor, moveFactor, extendZero_head_of_newCoord x.2.2]
  simp only [simplexFrame, movedFrame]
  rw [auxIncl_succ hkq hqM, hd, ← comp_square]
  refine congrArg (fun A => square _ A _ τ) (funext fun τ' => ContinuousLinearMap.ext fun w => ?_)
  rw [planeFrame_insertCoord]
  exact shiftLin_inclNew _ _ _ fun i hi => h.planeFrame _ τ' w hi

/-- **The moved family commutes with putting a coordinate in.** -/
theorem movedTang_insertCoord :
    movedTang h.insertCoord c hkq (hqM.trans M.le_succ) (len_insertIndex_of_le hK) =
      (movedTang h c hkq hqM hK).insertCoord := by
  have hI : (movedTang h.insertCoord c hkq (hqM.trans M.le_succ) (len_insertIndex_of_le hK)).I =
      insertIntervals K (movedTang h c hkq hqM hK).I := by
    rw [movedTang_I, movedTang_I, movedIntervals_insertCoord]
  have hM : (movedTang h.insertCoord c hkq (hqM.trans M.le_succ) (len_insertIndex_of_le hK)).M =
      insertSet (movedTang h c hkq hqM hK).M := by
    rw [movedTang_M, movedTang_M]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨dropNew x, hx.1, ((dropNew_movedPoint h c hqM hx).1).symm⟩,
        (dropNew_movedPoint h c hqM hx).2⟩
    · rintro ⟨⟨x', hx', he⟩, hy0⟩
      let x : Total 0 (M + 1 + k) l :=
        (x'.1, fun i => (insertSlot M k i).elim 0 x'.2.1, x'.2.2)
      have hxd : dropNew x = x' :=
        Prod.ext rfl (Prod.ext (funext fun j => by simp [x, dropNew]) rfl)
      have hx : x ∈ σ.insertCoord.M := ⟨hxd.symm ▸ hx', by simp [x]⟩
      refine ⟨x, hx, ?_⟩
      obtain ⟨e1, e2⟩ := dropNew_movedPoint h c hqM hx
      rw [hxd, he] at e1
      refine Prod.ext (congrArg Prod.fst e1 :)
        (Prod.ext (funext fun i => ?_) (congrArg (fun z => z.2.2) e1 :))
      rcases eq_newCoord_or_skipNew i with rfl | ⟨j, rfl⟩
      · rw [e2, hy0]
      · exact congrFun (congrArg (fun z => z.2.1) e1) j
  refine ext_complPath (PBordSimplex.ext hI hM) fun y hy τ => ?_
  obtain ⟨x, hx, hxy⟩ := (movedTang_M h.insertCoord c hkq (hqM.trans M.le_succ)
    (len_insertIndex_of_le hK)).subset y.2
  rw [complPath_movedTang h.insertCoord c hkq (hqM.trans M.le_succ) (len_insertIndex_of_le hK)
    ⟨x, hx⟩ y hxy.symm, simplexFrame_insertCoord h c hkq hqM, proj_comp_isometry,
    congrFun ((movedTang h c hkq hqM hK).complPath_insertCoord ⟨y.1, hy⟩) τ]
  refine congrArg _ (complPath_movedTang h c hkq hqM hK ⟨dropNew x, hx.1⟩ ⟨dropNew y.1, hy.1⟩
    ?_ τ).symm
  exact (congrArg dropNew hxy.symm).trans (dropNew_movedPoint h c hqM hx).1

end HigherTangle.Bridge
