/-
The cut points of a closed curve and the velocities of its pieces there.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.ChordCrossing.EndSums
import Canon.Lemmas.QuantumTrace.SLn.Classical.ChordCrossing.SideSign
import Canon.Lemmas.QuantumTrace.SLn.Tighten.LiftedLoop
import Canon.Lemmas.Surface.NormalCurvePieces.Smooth

/-!
# The ends of the pieces of a cut curve

The end `k` of the piece `j` of a cut curve lies over the cut point `cutIndex m (j, k)`, at the
position of the cut point on the side, read backwards at the last end of a piece.

## Main statements

* `Surface.IdealTriangulation.IsLiftedLoop.exists_faceMap_end`: the point of an end.
* `Surface.IdealTriangulation.IsLiftedLoop.end_eq_of_cutIndex_eq`: the two ends at one cut point
  lie on different sides.
* `Surface.IdealTriangulation.IsLiftedLoop.isLiftVelocity`: the velocities of the lifts.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface

/-- The position of the entry of the piece `j` on its side. -/
def entryPos (t : ℕ → ℝ) (a : ℕ → Fin 3) (y : ℕ → ℝ → Fin 3 → ℝ) (j : ℕ) : ℝ :=
  y j (t j) (a j + 1)

/-- The number, below `m`, of the cut point at an end of a piece. -/
def cutIndex (m : ℕ) (x : ℕ × Fin 2) : ℕ :=
  if x.2 = 0 then x.1 else (x.1 + 1) % m

/-- The time of an end of a piece. -/
def pieceTime (t : ℕ → ℝ) (x : ℕ × Fin 2) : ℝ :=
  if x.2 = 0 then t x.1 else t (x.1 + 1)

/-- An end of a piece is determined by its cut point and by whether it is the first or the last. -/
theorem cutIndex_inj {m : ℕ} {x x' : ℕ × Fin 2} (hx : x.1 < m) (hx' : x'.1 < m)
    (h : cutIndex m x = cutIndex m x') (hk : x.2 = x'.2) : x = x' := by
  obtain ⟨i, k⟩ := x
  obtain ⟨j, l⟩ := x'
  simp only at hk hx hx'
  subst hk
  refine Prod.ext ?_ rfl
  unfold cutIndex at h
  simp only at h ⊢
  split_ifs at h
  · exact h
  · have hm : ∀ i < m, i + 1 < m ∧ (i + 1) % m = i + 1 ∨ i + 1 = m ∧ (i + 1) % m = 0 := by
      intro i hi
      rcases Nat.lt_or_ge (i + 1) m with h' | h'
      · exact Or.inl ⟨h', Nat.mod_eq_of_lt h'⟩
      · exact Or.inr ⟨by omega, by rw [show i + 1 = m by omega, Nat.mod_self]⟩
    rcases hm i hx with ⟨h1, e⟩ | ⟨h1, e⟩ <;> rcases hm j hx' with ⟨h2, e'⟩ | ⟨h2, e'⟩ <;> omega

/-- A point of the boundary of the triangle determines its side and position. -/
theorem eq_of_sideAt_eq {k k' : Fin 3} {v v' : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1)
    (he : sideAt k v = sideAt k' v') : k = k' ∧ v = v' := by
  have hk : k = k' := side_unique (sideAt_mem k hv.1 hv.2) (sideAt_add_two _ _)
    ((congrFun he _).trans (sideAt_add_two _ _))
  subst hk
  refine ⟨rfl, ?_⟩
  have h := congrFun he (k + 1)
  rwa [sideAt_add_one, sideAt_add_one] at h

namespace IdealTriangulation

namespace IsLiftedLoop

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}
  {γ : ℝ → S} {m : ℕ} {t : ℕ → ℝ} {f : ℕ → F} {a b : ℕ → Fin 3} {y : ℕ → ℝ → Fin 3 → ℝ}

/-- The entry of a piece is inside its side. -/
theorem entryPos_mem (h : lam.IsLiftedLoop γ m t f a b y) (j : ℕ) :
    entryPos t a y j ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hm, -⟩ := h.lift j _ ⟨le_rfl, (h.lt j).le⟩
  exact ⟨(idealTriangle_pos_of_side hm (h.start j)).2, idealTriangle_lt_one hm _⟩

/-- The first point of a piece. -/
theorem start_eq (h : lam.IsLiftedLoop γ m t f a b y) (j : ℕ) :
    y j (t j) = sideAt (a j) (entryPos t a y j) :=
  eq_sideAt (h.lift j _ ⟨le_rfl, (h.lt j).le⟩).1 (h.start j)

/-- The last point of a piece is opposite to the first of the next. -/
theorem stop_eq (h : lam.IsLiftedLoop γ m t f a b y) (j : ℕ) :
    y j (t (j + 1)) = sideAt (b j) (1 - entryPos t a y (j + 1)) := by
  obtain ⟨hm, hf⟩ := h.lift j _ ⟨(h.lt j).le, le_rfl⟩
  obtain ⟨hm', hf'⟩ := h.lift (j + 1) _ ⟨le_rfl, (h.lt (j + 1)).le⟩
  have h1 : lam.IsSidePoint (f (j + 1)) (a (j + 1)) (entryPos t a y (j + 1)) (γ (t (j + 1))) :=
    ⟨⟨_, hm'⟩, h.start (j + 1), rfl, hf'⟩
  have h2 := h1.opposite (h.mate j).1.symm (h.mate j).2.symm
  have h3 : lam.IsSidePoint (f j) (b j) (y j (t (j + 1)) (b j + 1)) (γ (t (j + 1))) :=
    ⟨⟨_, hm⟩, h.stop j, rfl, hf⟩
  rw [← h3.param_eq h2]
  exact eq_sideAt hm (h.stop j)

/-- The entries repeat after a period. -/
theorem entryPos_m (h : lam.IsLiftedLoop γ m t f a b y) :
    entryPos t a y m = entryPos t a y 0 := by
  rw [entryPos, entryPos, h.y_m, h.a_m]

/-- The cut after a piece has the number of the next piece modulo `m`. -/
theorem mod_succ_eq (h : lam.IsLiftedLoop γ m t f a b y) {j : ℕ} (hj : j < m) :
    f ((j + 1) % m) = f (j + 1) ∧ a ((j + 1) % m) = a (j + 1) ∧
      entryPos t a y ((j + 1) % m) = entryPos t a y (j + 1) ∧
      γ (t ((j + 1) % m)) = γ (t (j + 1)) := by
  rcases Nat.lt_or_ge (j + 1) m with h' | h'
  · rw [Nat.mod_eq_of_lt h']
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [show j + 1 = m by omega, Nat.mod_self, h.t_m, h.periodic]
    exact ⟨h.f_m.symm, h.a_m.symm, h.entryPos_m.symm, rfl⟩

/-- The ends lie on the faces of their pieces. -/
theorem end_face (j : ℕ) (k : Fin 2) (σ : ℕ → ℝ) : (rangeEnd f a b σ j k).1.1 = f j := by
  unfold rangeEnd
  split_ifs <;> rfl

/-- The lift at an end. -/
theorem lift_pieceTime (h : lam.IsLiftedLoop γ m t f a b y) (x : ℕ × Fin 2) :
    y x.1 (pieceTime t x) = sideAt (rangeEnd f a b (entryPos t a y) x.1 x.2).1.2
      (rangeEnd f a b (entryPos t a y) x.1 x.2).2 := by
  unfold pieceTime rangeEnd
  split_ifs
  exacts [h.start_eq _, h.stop_eq _]

/-- The positions of the ends are inside their sides. -/
theorem end_mem (h : lam.IsLiftedLoop γ m t f a b y) (x : ℕ × Fin 2) :
    (rangeEnd f a b (entryPos t a y) x.1 x.2).2 ∈ Ioo (0 : ℝ) 1 := by
  unfold rangeEnd
  split_ifs
  · exact h.entryPos_mem _
  · exact ⟨sub_pos.2 (h.entryPos_mem _).2, sub_lt_self 1 (h.entryPos_mem _).1⟩

/-- The point of an end is the cut point of its number. -/
theorem exists_faceMap_end (h : lam.IsLiftedLoop γ m t f a b y) {x : ℕ × Fin 2} (hx : x.1 < m) :
    ∃ hm : sideAt (rangeEnd f a b (entryPos t a y) x.1 x.2).1.2
        (rangeEnd f a b (entryPos t a y) x.1 x.2).2 ∈ idealTriangle,
      lam.faceMap (f x.1) ⟨_, hm⟩ = γ (t (cutIndex m x)) := by
  have hs : pieceTime t x ∈ Icc (t x.1) (t (x.1 + 1)) := by
    unfold pieceTime
    split_ifs
    exacts [⟨le_rfl, (h.lt _).le⟩, ⟨(h.lt _).le, le_rfl⟩]
  obtain ⟨hm, he⟩ := h.lift x.1 _ hs
  refine ⟨sideAt_mem _ (h.end_mem x).1 (h.end_mem x).2,
    ((congrArg _ (Subtype.ext (h.lift_pieceTime x).symm)).trans he).trans ?_⟩
  unfold pieceTime cutIndex
  split_ifs
  exacts [rfl, (h.mod_succ_eq hx).2.2.2.symm]

/-- **The two ends at one cut point lie on different sides.** -/
theorem end_eq_of_cutIndex_eq (h : lam.IsLiftedLoop γ m t f a b y) {σ : ℕ → ℝ}
    {x x' : ℕ × Fin 2} (hx : x.1 < m) (hx' : x'.1 < m) (hc : cutIndex m x = cutIndex m x')
    (he : (rangeEnd f a b σ x.1 x.2).1 = (rangeEnd f a b σ x'.1 x'.2).1) : x = x' := by
  obtain ⟨i, k⟩ := x
  obtain ⟨j, l⟩ := x'
  by_cases hk : k = l
  · exact cutIndex_inj hx hx' hc hk
  exfalso
  have key : ∀ i j, i < m → j < m → i = (j + 1) % m → (f i, a i) ≠ (f j, b j) := by
    intro i j _ hj hij
    rw [hij, (h.mod_succ_eq hj).1, (h.mod_succ_eq hj).2.1]
    exact (h.mate j).1.symm
  match k, l, hk, hc, he with
  | 0, 0, hk, _, _ => exact hk rfl
  | 1, 1, hk, _, _ => exact hk rfl
  | 0, 1, _, hc, he => exact key i j hx hx' hc he
  | 1, 0, _, hc, he => exact key j i hx' hx hc.symm he.symm

end IsLiftedLoop

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}
  {o : Manifold.Orientation (𝓡∂ 2) S} {γ : ℝ → S} {m : ℕ} {t : ℕ → ℝ} {f : ℕ → F}
  {a b : ℕ → Fin 3} {y : ℕ → ℝ → Fin 3 → ℝ}

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A lift velocity of a curve of period `1` at a time is one a period earlier. -/
theorem IsLiftVelocity.sub_one {g : F} {x d : Fin 3 → ℝ} {ν : ℝ → S} {τ : ℝ}
    (hper : Function.Periodic ν 1) (h : lam.IsLiftVelocity g x ν (τ + 1) d) :
    lam.IsLiftVelocity g x ν τ d := by
  obtain ⟨u, v, z, huv, hτ, hzτ, hl, hd⟩ := h
  have hτ' : τ ∈ Icc (u - 1) (v - 1) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  refine ⟨u - 1, v - 1, fun s => z (s + 1), by linarith, hτ',
    hzτ, fun s hs => ?_, ?_⟩
  · obtain ⟨hm, he⟩ := hl (s + 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact ⟨hm, he.trans (hper s)⟩
  · have h1 : HasDerivWithinAt (fun s : ℝ => s + 1) 1 (Icc (u - 1) (v - 1)) τ :=
      (hasDerivWithinAt_id τ _).add_const 1
    have h2 : MapsTo (fun s : ℝ => s + 1) (Icc (u - 1) (v - 1)) (Icc u v) :=
      fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simpa [Function.comp_def] using hd.scomp τ h1 h2

/-- The lifts of a smooth cut curve are differentiable, with the velocities of lifts. -/
theorem IsLiftedLoop.isLiftVelocity (h : lam.IsLiftedLoop γ m t f a b y)
    (hs : lam.IsSmooth (𝓡∂ 2) o) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) (j : ℕ) {s : ℝ}
    (hj : s ∈ Icc (t j) (t (j + 1))) :
    HasDerivWithinAt (y j) (derivWithin (y j) (Icc (t j) (t (j + 1))) s)
        (Icc (t j) (t (j + 1))) s ∧
      lam.IsLiftVelocity (f j) (y j s) γ s (derivWithin (y j) (Icc (t j) (t (j + 1))) s) := by
  have hd := (((hs.contDiffOn_of_faceMap_eq hγ.contMDiffOn (h.continuousOn j) (h.lift j)
    ).differentiableOn (by simp)) s hj).hasDerivWithinAt
  exact ⟨hd, t j, t (j + 1), y j, h.lt j, hj, rfl, h.lift j, hd⟩

/-- The velocity of the lift at an end is one at the cut point of its number. -/
theorem IsLiftedLoop.isLiftVelocity_end (h : lam.IsLiftedLoop γ m t f a b y)
    (hs : lam.IsSmooth (𝓡∂ 2) o) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) {x : ℕ × Fin 2}
    (hx : x.1 < m) :
    lam.IsLiftVelocity (f x.1) (sideAt (rangeEnd f a b (entryPos t a y) x.1 x.2).1.2
        (rangeEnd f a b (entryPos t a y) x.1 x.2).2) γ (t (cutIndex m x))
      (derivWithin (y x.1) (Icc (t x.1) (t (x.1 + 1))) (pieceTime t x)) := by
  have hm : pieceTime t x ∈ Icc (t x.1) (t (x.1 + 1)) := by
    unfold pieceTime
    split_ifs
    exacts [⟨le_rfl, (h.lt _).le⟩, ⟨(h.lt _).le, le_rfl⟩]
  have h1 := (h.isLiftVelocity hs hγ x.1 hm).2
  rw [h.lift_pieceTime x] at h1
  generalize hd : derivWithin (y x.1) (Icc (t x.1) (t (x.1 + 1))) (pieceTime t x) = d at h1 ⊢
  unfold pieceTime at h1
  unfold cutIndex
  split_ifs at h1 ⊢ with hk
  · exact h1
  · rcases Nat.lt_or_ge (x.1 + 1) m with h' | h'
    · rwa [Nat.mod_eq_of_lt h']
    · rw [show x.1 + 1 = m by omega, h.t_m] at h1
      rw [show x.1 + 1 = m by omega, Nat.mod_self]
      exact h1.sub_one h.periodic

end IdealTriangulation

end Surface
