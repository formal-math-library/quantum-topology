import Canon.Lemmas.Tangle.Higher.Colimit.TangFamily
import Canon.Lemmas.Tangle.Higher.LittleDisks.Ball
import Canon.Lemmas.Tangle.Higher.LittleDisks.FramedPoints

/-!
# Tangles in the disk and tangles over the ball

A family of framed tangles in `ℝ^m × ℝ^k` whose first `m` coordinates lie in gaps of given
intervals is a family of tangles cut in all `m + k` directions.  Conversely the walls of a family
of tangles over the open unit ball can be forgotten.

## Main definitions

* `HigherTangle.joinI`: intervals in all directions from those in the first and in the last ones.
* `HigherTangle.TangSimplex.atWalls`: a family of tangles cut at walls in the first directions.
* `HigherTangle.TangSimplex.offWalls`: a family of tangles over the ball without its walls.
* `HigherTangle.cellHom`: the map of multi-indices that selects the walls of a cell.
-/

namespace HigherBord

/-- A number lies in at most one gap. -/
theorem IntSimplex.InGap.unique {q l : ℕ} {I : IntSimplex q l} {c c' : Fin q}
    {s : ExtSimplex l} {t : ℝ} (h : I.InGap c s t) (h' : I.InGap c' s t) : c = c' :=
  (I.existsUnique_inGap h.not_mem.1.1 h.not_mem.1.2 h.not_mem.2).unique h h'

end HigherBord

namespace HigherTangle

open HigherBord

variable {m k l : ℕ}

/-- The `m` free coordinates of `ℝ^m × ℝ^k` as the first of the box coordinates of `ℝ^(m+k)`. -/
def boxIndex (m k : ℕ) : Fin m ⊕ Fin (0 + k) ≃ Fin 0 ⊕ Fin (m + k) :=
  ((Equiv.refl _).sumCongr (finCongr (zero_add k))).trans
    (finSumFinEquiv.trans (Equiv.emptySum _ _).symm)

/-- A cut direction stays the same. -/
theorem boxIndex_natAdd (j : Fin k) :
    boxIndex m k (Sum.inr (Fin.natAdd 0 j)) = Sum.inr (Fin.natAdd m j) :=
  congrArg Sum.inr (Fin.ext (by simp))

/-- A cut direction of `ℝ^m × ℝ^k` among those of `ℝ^(m+k)`. -/
abbrev lastIndex (m : ℕ) (i : Fin (0 + k)) : Fin (m + k) :=
  Fin.natAdd m (Fin.cast (zero_add k) i)

/-- Intervals in the first and in the last directions as intervals in all directions. -/
def joinI {K : Fin (m + k) → ℕ} (I : ∀ j, IntSimplex (K (Fin.castAdd k j)) l)
    (J : ∀ i, IntSimplex (K (lastIndex m i)) l) (i : Fin (m + k)) : IntSimplex (K i) l :=
  Fin.addCases I (fun j => J (Fin.cast (zero_add k).symm j)) i

/-- The intervals in the first directions. -/
theorem joinI_castAdd {K : Fin (m + k) → ℕ} (I : ∀ j, IntSimplex (K (Fin.castAdd k j)) l)
    (J : ∀ i, IntSimplex (K (lastIndex m i)) l) (j : Fin m) :
    joinI I J (Fin.castAdd k j) = I j :=
  Fin.addCases_left j

/-- The intervals in the last directions. -/
theorem joinI_lastIndex {K : Fin (m + k) → ℕ} (I : ∀ j, IntSimplex (K (Fin.castAdd k j)) l)
    (J : ∀ i, IntSimplex (K (lastIndex m i)) l) (i : Fin (0 + k)) :
    joinI I J (lastIndex m i) = J i :=
  Fin.addCases_right (Fin.cast (zero_add k) i)

/-- Intervals in all directions are those in the first and in the last ones. -/
theorem eq_joinI {K : Fin (m + k) → ℕ} {I : ∀ i, IntSimplex (K i) l}
    {I₁ : ∀ j, IntSimplex (K (Fin.castAdd k j)) l} {I₂ : ∀ i, IntSimplex (K (lastIndex m i)) l}
    (h₁ : ∀ j, I (Fin.castAdd k j) = I₁ j) (h₂ : ∀ i, I (lastIndex m i) = I₂ i) :
    I = joinI I₁ I₂ := by
  funext i
  induction i using Fin.addCases with
  | left j => exact (h₁ j).trans (joinI_castAdd I₁ I₂ j).symm
  | right j =>
    exact (h₂ (Fin.cast (zero_add k).symm j)).trans
      (joinI_lastIndex I₁ I₂ (Fin.cast (zero_add k).symm j)).symm

/-- The box of joined intervals. -/
theorem mem_boxFamily_joinI {K : Fin (m + k) → ℕ} (I : ∀ j, IntSimplex (K (Fin.castAdd k j)) l)
    (J : ∀ i, IntSimplex (K (lastIndex m i)) l) (x : Total 0 (m + k) l) :
    x.2 ∈ boxFamily (joinI I J) ↔
      ((Total.recoord (boxIndex m k) x).1, x.2.2) ∈ boxFamily I ∧
        (Total.recoord (boxIndex m k) x).2 ∈ boxFamily J := by
  constructor
  · intro h
    refine ⟨fun j => ?_, fun i => ?_⟩
    · have hj := h (Fin.castAdd k j)
      rwa [joinI_castAdd] at hj
    · have hi := h (lastIndex m i)
      rwa [joinI_lastIndex] at hi
  · intro h i
    induction i using Fin.addCases with
    | left j =>
      rw [joinI_castAdd]
      exact h.1 j
    | right j =>
      have hj := h.2 (Fin.cast (zero_add k).symm j)
      rwa [← joinI_lastIndex I J] at hj

/-- A family of tangles in `ℝ^m × ℝ^k` whose first `m` coordinates lie in gaps of given intervals,
as a family of tangles cut in all directions. -/
noncomputable def TangSimplex.atWalls {K : Fin (m + k) → ℕ}
    (τ : TangSimplex m 0 k (fun i => K (lastIndex m i)) l)
    (I : ∀ j, IntSimplex (K (Fin.castAdd k j)) l)
    (h : ∀ x ∈ τ.M, ∀ j, ∃ c, (I j).InGap c x.2.2 (x.1 j)) : TangSimplex 0 m k K l :=
  τ.recoord (boxIndex m k) boxIndex_natAdd (joinI I τ.I)
    (fun x hx => (mem_boxFamily_joinI I τ.I x).2
      ⟨fun j => (h _ hx j).choose_spec.not_mem.1, τ.subset_box _ hx⟩)
    ((Metric.isBounded_closedBall (x := (0 : Fin 0 → ℝ)) (r := 0)).subset fun v _ => by
      simp [Subsingleton.elim v 0])
    (fun Q hQ hQc => by
      let φ : (Fin (m + k) → ℝ) × ExtSimplex l → (Fin (0 + k) → ℝ) × ExtSimplex l :=
        fun q => (fun i => q.1 (lastIndex m i), q.2)
      have hφ : Continuous φ := by fun_prop
      have hc : IsCompact (τ.M ∩ Prod.snd ⁻¹' (φ '' Q)) := τ.proper _ (by
        rintro _ ⟨q, hq, rfl⟩ i
        have := hQ hq (lastIndex m i)
        rwa [joinI_lastIndex] at this) (hQc.image hφ)
      convert (hc.image (Total.continuous_recoord (boxIndex m k).symm)).inter_right
        (hQc.isClosed.preimage continuous_snd) using 1
      refine Set.Subset.antisymm (fun x hx => ⟨⟨_, ⟨hx.1, x.2, hx.2, rfl⟩,
        Total.recoord_recoord_symm (boxIndex m k).symm x⟩, hx.2⟩) ?_
      rintro _ ⟨⟨y, ⟨hy, -⟩, rfl⟩, hyQ⟩
      exact ⟨(congrArg (· ∈ τ.M) (Total.recoord_recoord_symm (boxIndex m k) y)).mpr hy, hyQ⟩)
    (fun x hx i j => by
      obtain ⟨c, hc⟩ := h _ hx i
      rw [joinI_castAdd]
      exact hc.not_mem.2 j)
    (fun i j => by
      have hi : ∀ i' (h : i' = Fin.cast (zero_add k).symm i), ∃ j',
          (τ.I i').a j' = (joinI I τ.I (Fin.natAdd m i)).a j ∧
            (τ.I i').b j' = (joinI I τ.I (Fin.natAdd m i)).b j := by
        rintro _ rfl
        rw [← joinI_lastIndex I τ.I (Fin.cast (zero_add k).symm i)]
        exact ⟨j, rfl, rfl⟩
      exact hi _ (Fin.ext (by simp)))

/-- The last coordinates of a point of `ℝ^m × ℝ^k` read in `ℝ^(m+k)`. -/
theorem recoord_boxIndex_symm_lastIndex (x : Total m (0 + k) l) (i : Fin (0 + k)) :
    (Total.recoord (boxIndex m k).symm x).2.1 (lastIndex m i) = x.2.1 i :=
  congrArg (Sum.elim x.1 x.2.1) ((boxIndex m k).symm_apply_apply (Sum.inr i))

/-- The first coordinates of a point of `ℝ^m × ℝ^k` read in `ℝ^(m+k)`. -/
theorem recoord_boxIndex_symm_castAdd (x : Total m (0 + k) l) (j : Fin m) :
    (Total.recoord (boxIndex m k).symm x).2.1 (Fin.castAdd k j) = x.1 j :=
  congrArg (Sum.elim x.1 x.2.1) ((boxIndex m k).symm_apply_apply (Sum.inl j))

/-- A family of tangles over the ball with its walls forgotten: a family of tangles in the disk. -/
noncomputable def TangSimplex.offWalls {K : Fin (m + k) → ℕ} (σ : TangSimplex 0 m k K l)
    (h : σ.InBall) : TangSimplex m 0 k (fun i => K (lastIndex m i)) l :=
  σ.recoord (boxIndex m k).symm
    (fun j => (Equiv.symm_apply_eq _).2 (boxIndex_natAdd j).symm) (fun i => σ.I (lastIndex m i))
    (fun x hx i => by
      have := σ.subset_box _ hx (lastIndex m i)
      rwa [recoord_boxIndex_symm_lastIndex] at this)
    ((Metric.isBounded_closedBall (x := (0 : Fin m → ℝ)) (r := 1)).subset (by
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      have hj := (PiLp.norm_apply_le _ j).trans (mem_ball_zero_iff.1 (h _ hx)).le
      rwa [← recoord_boxIndex_symm_castAdd x j]))
    (fun Q hQ hQc => by
      let φ : (Fin (0 + k) → ℝ) × ExtSimplex l → (Fin k → ℝ) × ExtSimplex l :=
        fun q => (fun j => q.1 (Fin.cast (zero_add k).symm j), q.2)
      let ψ : Total m k l → Total m (0 + k) l :=
        fun y => (y.1, fun i => y.2.1 (Fin.cast (zero_add k) i), y.2.2)
      have hφ : Continuous φ := by fun_prop
      have hψ : Continuous ψ := by fun_prop
      have hc := σ.isFamily_headTotal.proper (φ '' Q) (by
        rintro _ ⟨q, hq, rfl⟩ j
        exact hQ hq (Fin.cast (zero_add k).symm j)) (hQc.image hφ)
      convert hc.image hψ using 1
      refine Set.Subset.antisymm (fun x hx => ?_) ?_
      · exact ⟨headTotal (Total.recoord (boxIndex m k).symm x), ⟨⟨_, hx.1, rfl⟩, x.2, hx.2,
          Prod.ext (funext fun j => (recoord_boxIndex_symm_lastIndex x _).symm) rfl⟩,
            Total.recoord_recoord_symm (boxIndex m k) x⟩
      · rintro _ ⟨_, ⟨⟨z, hz, rfl⟩, q, hq, hqz⟩, rfl⟩
        refine ⟨(congrArg (· ∈ σ.M) (Total.recoord_recoord_symm (boxIndex m k).symm z)).mpr hz, ?_⟩
        exact (congrArg (fun w : (Fin k → ℝ) × ExtSimplex l =>
          ((fun i => w.1 (Fin.cast (zero_add k) i), w.2) : (Fin (0 + k) → ℝ) × _) ∈ Q) hqz).mp hq)
    (fun x hx i => i.elim0)
    (fun i j => by
      have hi : ∀ i' (h : i' = Fin.natAdd m i) (j : Fin (K i' + 1)), ∃ j',
          (σ.I (Fin.natAdd m i)).a j' = (σ.I i').a j ∧
            (σ.I (Fin.natAdd m i)).b j' = (σ.I i').b j := by
        rintro _ rfl j
        exact ⟨j, rfl, rfl⟩
      exact hi _ (Fin.ext (by simp)) j)

/-- The framed points of a family cut at walls. -/
theorem TangSimplex.framedPoints_atWalls {K : Fin (m + k) → ℕ}
    (τ : TangSimplex m 0 k (fun i => K (lastIndex m i)) l)
    (I : ∀ j, IntSimplex (K (Fin.castAdd k j)) l)
    (h : ∀ x ∈ τ.M, ∀ j, ∃ c, (I j).InGap c x.2.2 (x.1 j)) :
    (τ.atWalls I h).framedPoints = FramedPoint.recoord (boxIndex m k) ⁻¹' τ.framedPoints :=
  τ.framedPoints_recoord _ _ _ _ _ _ _ _

/-- The framed points of a family with its walls forgotten. -/
theorem TangSimplex.recoord_mem_framedPoints_offWalls {K : Fin (m + k) → ℕ}
    (σ : TangSimplex 0 m k K l) (h : σ.InBall) {x : FramedPoint 0 (m + k) l} :
    FramedPoint.recoord (boxIndex m k) x ∈ (σ.offWalls h).framedPoints ↔ x ∈ σ.framedPoints := by
  have e : (σ.offWalls h).framedPoints =
      FramedPoint.recoord (boxIndex m k).symm ⁻¹' σ.framedPoints :=
    σ.framedPoints_recoord _ _ _ _ _ _ _ _
  rw [e, Set.mem_preimage]
  exact iff_of_eq (congrArg (· ∈ _) (FramedPoint.recoord_recoord_symm (boxIndex m k).symm x))

/-- A family of tangles over the ball with its walls forgotten lies in the disk. -/
theorem TangSimplex.inDisk_offWalls {K : Fin (m + k) → ℕ} (σ : TangSimplex 0 m k K l)
    (h : σ.InBall) : (σ.offWalls h).InDisk := fun x hx => by
  have hx' := h _ hx
  simpa only [recoord_boxIndex_symm_castAdd] using hx'

/-- The map that selects the intervals at the ends of a gap. -/
def gapHom {q : ℕ} (c : Fin q) : Fin (q + 1) →o Fin (q + 1) where
  toFun i := if i ≤ c.castSucc then c.castSucc else c.succ
  monotone' i j h := by
    by_cases hj : j ≤ c.castSucc
    · simp [hj, h.trans hj]
    · by_cases hi : i ≤ c.castSucc
      · simp [hi, hj, Fin.castSucc_le_succ]
      · simp [hi, hj]

/-- The first selected interval. -/
theorem gapHom_zero {q : ℕ} (c : Fin q) : gapHom c 0 = c.castSucc := by
  change (if 0 ≤ c.castSucc then c.castSucc else c.succ) = _
  exact if_pos (Fin.zero_le _)

/-- The last selected interval. -/
theorem gapHom_last {q : ℕ} (c : Fin q) : gapHom c (Fin.last q) = c.succ :=
  if_neg (Fin.castSucc_lt_last c).not_ge

/-- The map of multi-indices that selects the walls of a cell. -/
def cellHom {K : Fin (m + k) → ℕ} (c : ∀ j, Fin (K (Fin.castAdd k j))) (i : Fin (m + k)) :
    Fin (K i + 1) →o Fin (K i + 1) :=
  Fin.addCases (motive := fun i => Fin (K i + 1) →o Fin (K i + 1)) (fun j => gapHom (c j))
    (fun _ => OrderHom.id) i

/-- All intervals of the last directions are selected. -/
theorem cellHom_lastIndex {K : Fin (m + k) → ℕ} (c : ∀ j, Fin (K (Fin.castAdd k j)))
    (i : Fin (0 + k)) : cellHom c (lastIndex m i) = OrderHom.id :=
  Fin.addCases_right _

/-- A point of a family of tangles lies between the walls of a cell when it lies in its gaps. -/
theorem TangSimplex.mem_cell_iff {K : Fin (m + k) → ℕ} (σ : TangSimplex 0 m k K l)
    (c : ∀ j, Fin (K (Fin.castAdd k j))) {x : Total 0 (m + k) l} (hx : x ∈ σ.M) :
    (x.2 ∈ boxFamily fun i => (σ.I i).reindex (cellHom c i)) ↔
      ∀ j, (σ.I (Fin.castAdd k j)).InGap (c j) x.2.2 (x.2.1 (Fin.castAdd k j)) := by
  constructor
  · intro h j
    have hj := h (Fin.castAdd k j)
    simp only [cellHom, Fin.addCases_left] at hj
    change (σ.I _).a (gapHom (c j) 0) _ < _ ∧ _ < (σ.I _).b (gapHom (c j) (Fin.last _)) _ at hj
    rw [gapHom_zero, gapHom_last] at hj
    have hw := fun i => σ.not_mem_interval (Fin.castAdd k j) (by simp) i hx
    exact ⟨not_le.1 fun h' => hw _ ⟨hj.1.le, h'⟩, not_le.1 fun h' => hw _ ⟨h', hj.2.le⟩⟩
  · intro h i
    induction i using Fin.addCases with
    | left j =>
      simp only [cellHom, Fin.addCases_left]
      change (σ.I _).a (gapHom (c j) 0) _ < _ ∧ _ < (σ.I _).b (gapHom (c j) (Fin.last _)) _
      rw [gapHom_zero, gapHom_last]
      exact ⟨((σ.I _).lt _ _).trans (h j).1, (h j).2.trans ((σ.I _).lt _ _)⟩
    | right j =>
      simp only [cellHom, Fin.addCases_right]
      exact σ.subset_box x hx _

end HigherTangle
