/-
Homotopies with fixed ends of arcs cut into pieces in the closed triangles of a triangulated
closed surface.
-/
import Canon.Lemmas.Surface.NormalCurve.ClosedStripHomotopy

/-!
# The straight homotopy of arcs in the closed triangles

Let `T` be a triangulation of a closed surface by closed triangles.  An arc of the surface,
over the interval from `w 0` to `w (n + 1)`, is *cut into pieces in the closed triangles* when
between the times `w i` and `w (i + 1)` it is the image, under the characteristic map of a
closed triangle, of a continuous path of that triangle.  Two such arcs with the same times, the
same triangles and the same two ends are homotopic with fixed ends, by the straight homotopy in
every triangle, as soon as the straight homotopies agree at the junctions.

A homotopy with fixed ends between the arcs of `γ` and `ν` over `[a, b]` is here a map `G` which
is continuous on `[0, 1] × [a, b]` with `G (0, s) = γ s`, `G (1, s) = ν s`, `G (u, a) = γ a`
and `G (u, b) = γ b`, the shape asked by
`Surface.IdealTriangulation.loopHomotopic_spliceCurve`.  Such homotopies are composed
(`Surface.exists_arc_homotopy_trans`) and put side by side
(`Surface.exists_arc_homotopy_concat`).

## Main statements

* `Surface.exists_continuousOn_of_finite_strips`: continuous maps on finitely many consecutive
  closed strips which agree on the common lines are the restrictions of one continuous map.
* `Surface.exists_arc_homotopy_trans`, `Surface.exists_arc_homotopy_concat`: composing
  homotopies with fixed ends, and putting them side by side.
* `Surface.PuncturedIdealTriangulation.exists_arc_homotopy_of_lift`: the straight homotopy of
  arcs cut into pieces in the closed triangles.
-/

open Set

namespace Surface

section Strips

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ} {w : ℕ → ℝ}

/-- Times `w 0 ≤ w 1 ≤ … ≤ w (n + 1)` increase weakly. -/
theorem le_of_forall_le_succ (hw : ∀ i ≤ n, w i ≤ w (i + 1)) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ n + 1) : w i ≤ w j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (hw j (by omega))

/-- A time between `w 0` and `w (n + 1)`, where `w 0 ≤ w 1 ≤ … ≤ w (n + 1)`, lies between two
consecutive times. -/
theorem exists_mem_Icc_of_forall_le_succ (hw : ∀ i ≤ n, w i ≤ w (i + 1)) {s : ℝ}
    (hs : s ∈ Icc (w 0) (w (n + 1))) : ∃ i ≤ n, s ∈ Icc (w i) (w (i + 1)) := by
  induction n with
  | zero => exact ⟨0, le_rfl, hs⟩
  | succ n ih =>
    rcases le_total s (w (n + 1)) with h | h
    · obtain ⟨i, hi, his⟩ := ih (fun i hi => hw i (by omega)) ⟨hs.1, h⟩
      exact ⟨i, by omega, his⟩
    · exact ⟨n + 1, le_rfl, h, hs.2⟩

/-- **Gluing finitely many strips.**  Continuous maps on the consecutive closed strips
`X × [w i, w (i + 1)]`, `i ≤ n`, which agree on the common lines are the restrictions of one
map which is continuous on `X × [w 0, w (n + 1)]`. -/
theorem exists_continuousOn_of_finite_strips (hw : ∀ i ≤ n, w i ≤ w (i + 1))
    (G : ℕ → X × ℝ → Y) (hG : ∀ i ≤ n, ContinuousOn (G i) (univ ×ˢ Icc (w i) (w (i + 1))))
    (hglue : ∀ i < n, ∀ x, G i (x, w (i + 1)) = G (i + 1) (x, w (i + 1))) :
    ∃ H : X × ℝ → Y, ContinuousOn H (univ ×ˢ Icc (w 0) (w (n + 1))) ∧
      ∀ i ≤ n, ∀ x, ∀ s ∈ Icc (w i) (w (i + 1)), H (x, s) = G i (x, s) := by
  induction n with
  | zero =>
    exact ⟨G 0, hG 0 le_rfl, fun i hi x s _ => by rw [Nat.le_zero.1 hi]⟩
  | succ n ih =>
    classical
    obtain ⟨H, hH, hHG⟩ := ih (fun i hi => hw i (by omega)) (fun i hi => hG i (by omega))
      (fun i hi => hglue i (by omega))
    have hmono : ∀ i ≤ n + 1, w i ≤ w (n + 1) := fun i hi =>
      le_of_forall_le_succ hw hi (by omega)
    have hjoin : ∀ x, H (x, w (n + 1)) = G (n + 1) (x, w (n + 1)) := fun x => by
      rw [hHG n le_rfl x _ ⟨hw n (by omega), le_rfl⟩, hglue n (by omega)]
    refine ⟨fun p => if p.2 ≤ w (n + 1) then H p else G (n + 1) p, ?_, fun i hi x s hs => ?_⟩
    · have e : (univ : Set X) ×ˢ Icc (w 0) (w (n + 1 + 1)) =
          univ ×ˢ Icc (w 0) (w (n + 1)) ∪ univ ×ˢ Icc (w (n + 1)) (w (n + 1 + 1)) := by
        rw [← prod_union, Icc_union_Icc_eq_Icc (hmono 0 (by omega)) (hw (n + 1) le_rfl)]
      rw [e]
      refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod isClosed_Icc)
        (isClosed_univ.prod isClosed_Icc)
      · exact hH.congr fun p hp => if_pos hp.2.2
      · refine (hG (n + 1) le_rfl).congr fun p hp => ?_
        obtain ⟨x, s⟩ := p
        rcases hp.2.1.eq_or_lt with h | h
        · change w (n + 1) = s at h
          subst h
          simp only [le_refl, if_true]
          exact hjoin x
        · exact if_neg (not_le.2 h)
    · rcases Nat.lt_or_ge i (n + 1) with h | h
      · simp only
        rw [if_pos (hs.2.trans (hmono (i + 1) (by omega))), hHG i (by omega) x s hs]
      · obtain rfl : i = n + 1 := by omega
        rcases hs.1.eq_or_lt with h' | h'
        · subst h'
          simp only [le_refl, if_true]
          exact hjoin x
        · simp only
          rw [if_neg (not_le.2 h')]

end Strips

section Arcs

variable {X : Type*} [TopologicalSpace X] {γ ν μ : ℝ → X} {a b c : ℝ}

/-- **Homotopies with fixed ends are composed.** -/
theorem exists_arc_homotopy_trans (hab : a ≤ b)
    (h₁ : ∃ G : ℝ × ℝ → X, ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc a b) ∧
      (∀ s ∈ Icc a b, G (0, s) = γ s) ∧ (∀ s ∈ Icc a b, G (1, s) = ν s) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, G (u, a) = γ a) ∧ ∀ u ∈ Icc (0 : ℝ) 1, G (u, b) = γ b)
    (h₂ : ∃ G : ℝ × ℝ → X, ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc a b) ∧
      (∀ s ∈ Icc a b, G (0, s) = ν s) ∧ (∀ s ∈ Icc a b, G (1, s) = μ s) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, G (u, a) = ν a) ∧ ∀ u ∈ Icc (0 : ℝ) 1, G (u, b) = ν b) :
    ∃ G : ℝ × ℝ → X, ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc a b) ∧
      (∀ s ∈ Icc a b, G (0, s) = γ s) ∧ (∀ s ∈ Icc a b, G (1, s) = μ s) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, G (u, a) = γ a) ∧ ∀ u ∈ Icc (0 : ℝ) 1, G (u, b) = γ b := by
  classical
  obtain ⟨G₁, hG₁, h₁0, h₁1, h₁a, h₁b⟩ := h₁
  obtain ⟨G₂, hG₂, h₂0, h₂1, h₂a, h₂b⟩ := h₂
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have eνa : ν a = γ a := (h₁1 a ha).symm.trans (h₁a 1 h01)
  have eνb : ν b = γ b := (h₁1 b hb).symm.trans (h₁b 1 h01)
  refine ⟨fun p => if p.1 ≤ 1 / 2 then G₁ (2 * p.1, p.2) else G₂ (2 * p.1 - 1, p.2), ?_,
    fun s hs => ?_, fun s hs => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · have e : Icc (0 : ℝ) 1 ×ˢ Icc a b =
        Icc (0 : ℝ) (1 / 2) ×ˢ Icc a b ∪ Icc (1 / 2 : ℝ) 1 ×ˢ Icc a b := by
      rw [← union_prod, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    rw [e]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)
    · have hc : ContinuousOn (fun p : ℝ × ℝ => G₁ (2 * p.1, p.2))
          (Icc (0 : ℝ) (1 / 2) ×ˢ Icc a b) :=
        hG₁.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (2 * p.1, p.2)).continuousOn
          fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
      exact hc.congr fun p hp => if_pos hp.1.2
    · have hc : ContinuousOn (fun p : ℝ × ℝ => G₂ (2 * p.1 - 1, p.2))
          (Icc (1 / 2 : ℝ) 1 ×ˢ Icc a b) :=
        hG₂.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (2 * p.1 - 1, p.2)).continuousOn
          fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
      refine hc.congr fun p hp => ?_
      obtain ⟨u, s⟩ := p
      rcases hp.1.1.eq_or_lt with h | h
      · change (1 / 2 : ℝ) = u at h
        subst h
        simp only [le_refl, if_true]
        rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num,
          h₁1 s hp.2, h₂0 s hp.2]
      · exact if_neg (not_le.2 h)
  · simp only
    rw [if_pos (by norm_num), mul_zero, h₁0 s hs]
  · simp only
    rw [if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, h₂1 s hs]
  · simp only
    split_ifs with h
    · exact h₁a _ ⟨by linarith [hu.1], by linarith⟩
    · rw [h₂a _ ⟨by linarith [not_le.1 h], by linarith [hu.2]⟩, eνa]
  · simp only
    split_ifs with h
    · exact h₁b _ ⟨by linarith [hu.1], by linarith⟩
    · rw [h₂b _ ⟨by linarith [not_le.1 h], by linarith [hu.2]⟩, eνb]

/-- **Homotopies with fixed ends are put side by side.**  A homotopy with fixed ends over
`[a, b]` and one over `[b, c]` give one over `[a, c]`. -/
theorem exists_arc_homotopy_concat
    (h₁ : ∃ G : ℝ × ℝ → X, ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc a b) ∧
      (∀ s ∈ Icc a b, G (0, s) = γ s) ∧ (∀ s ∈ Icc a b, G (1, s) = ν s) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, G (u, a) = γ a) ∧ ∀ u ∈ Icc (0 : ℝ) 1, G (u, b) = γ b)
    (h₂ : ∃ G : ℝ × ℝ → X, ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc b c) ∧
      (∀ s ∈ Icc b c, G (0, s) = γ s) ∧ (∀ s ∈ Icc b c, G (1, s) = ν s) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, G (u, b) = γ b) ∧ ∀ u ∈ Icc (0 : ℝ) 1, G (u, c) = γ c)
    (hab : a ≤ b) (hbc : b ≤ c) :
    ∃ G : ℝ × ℝ → X, ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc a c) ∧
      (∀ s ∈ Icc a c, G (0, s) = γ s) ∧ (∀ s ∈ Icc a c, G (1, s) = ν s) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, G (u, a) = γ a) ∧ ∀ u ∈ Icc (0 : ℝ) 1, G (u, c) = γ c := by
  classical
  obtain ⟨G₁, hG₁, h₁0, h₁1, h₁a, h₁b⟩ := h₁
  obtain ⟨G₂, hG₂, h₂0, h₂1, h₂b, h₂c⟩ := h₂
  have mem₁ : ∀ s ∈ Icc a c, s ≤ b → s ∈ Icc a b := fun s hs h => ⟨hs.1, h⟩
  have mem₂ : ∀ s ∈ Icc a c, ¬ s ≤ b → s ∈ Icc b c := fun s hs h => ⟨(not_le.1 h).le, hs.2⟩
  refine ⟨fun p => if p.2 ≤ b then G₁ p else G₂ p, ?_, fun s hs => ?_, fun s hs => ?_,
    fun u hu => ?_, fun u hu => ?_⟩
  · have e : Icc (0 : ℝ) 1 ×ˢ Icc a c = Icc (0 : ℝ) 1 ×ˢ Icc a b ∪ Icc (0 : ℝ) 1 ×ˢ Icc b c := by
      rw [← prod_union, Icc_union_Icc_eq_Icc hab hbc]
    rw [e]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)
    · exact hG₁.congr fun p hp => if_pos hp.2.2
    · refine hG₂.congr fun p hp => ?_
      obtain ⟨u, s⟩ := p
      rcases hp.2.1.eq_or_lt with h | h
      · change b = s at h
        subst h
        simp only [le_refl, if_true]
        rw [h₁b u hp.1, h₂b u hp.1]
      · exact if_neg (not_le.2 h)
  · simp only
    split_ifs with h
    · exact h₁0 s (mem₁ s hs h)
    · exact h₂0 s (mem₂ s hs h)
  · simp only
    split_ifs with h
    · exact h₁1 s (mem₁ s hs h)
    · exact h₂1 s (mem₂ s hs h)
  · simp only
    rw [if_pos hab]
    exact h₁a u hu
  · simp only
    split_ifs with h
    · obtain rfl : c = b := le_antisymm h hbc
      exact h₁b u hu
    · exact h₂c u hu

end Arcs

namespace PuncturedIdealTriangulation

variable {S : Type*} [TopologicalSpace S] {V : Set S} {F E : Type*}

/-- **The straight homotopy of arcs in the closed triangles.**  Let the arc of `γ` from `w 0` to
`w (n + 1)` be cut into pieces in the closed triangles: between `w i` and `w (i + 1)` it is the
image of the path `y i` of the closed triangle `f i`.  Let `y' i` be further paths of these
triangles over the same intervals, with the same start and the same end as the paths `y i`
altogether, such that at every junction the straight segment between the ends of the two paths
before it and the straight segment between the starts of the two paths after it have the same
image, point by point.  Then the paths `y' i` are the pieces of an arc `γ'` to which the arc of
`γ` is homotopic with fixed ends. -/
theorem exists_arc_homotopy_of_lift (T : PuncturedIdealTriangulation S V F E) {n : ℕ}
    {w : ℕ → ℝ} {f : ℕ → F} {y y' : ℕ → ℝ → Fin 3 → ℝ} {γ : ℝ → S}
    (hw : ∀ i ≤ n, w i ≤ w (i + 1))
    (hy : ∀ i ≤ n, ContinuousOn (y i) (Icc (w i) (w (i + 1))))
    (hy' : ∀ i ≤ n, ContinuousOn (y' i) (Icc (w i) (w (i + 1))))
    (hγ : ∀ i ≤ n, ∀ s ∈ Icc (w i) (w (i + 1)),
      ∃ h : y i s ∈ stdSimplex ℝ (Fin 3), T.faceMap (f i) ⟨y i s, h⟩ = γ s)
    (hmem : ∀ i ≤ n, ∀ s ∈ Icc (w i) (w (i + 1)), y' i s ∈ stdSimplex ℝ (Fin 3))
    (hglue : ∀ i < n, ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      ∀ (h1 : (1 - c) • y i (w (i + 1)) + c • y' i (w (i + 1)) ∈ stdSimplex ℝ (Fin 3))
        (h2 : (1 - c) • y (i + 1) (w (i + 1)) + c • y' (i + 1) (w (i + 1)) ∈
          stdSimplex ℝ (Fin 3)),
        T.faceMap (f i) ⟨_, h1⟩ = T.faceMap (f (i + 1)) ⟨_, h2⟩)
    (h0 : y' 0 (w 0) = y 0 (w 0)) (hn : y' n (w (n + 1)) = y n (w (n + 1))) :
    ∃ γ' : ℝ → S, (∀ i ≤ n, ∀ s ∈ Icc (w i) (w (i + 1)),
        ∃ h : y' i s ∈ stdSimplex ℝ (Fin 3), T.faceMap (f i) ⟨y' i s, h⟩ = γ' s) ∧
      ∃ G : ℝ × ℝ → S, ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc (w 0) (w (n + 1))) ∧
        (∀ s ∈ Icc (w 0) (w (n + 1)), G (0, s) = γ s) ∧
        (∀ s ∈ Icc (w 0) (w (n + 1)), G (1, s) = γ' s) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, G (u, w 0) = γ (w 0)) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, G (u, w (n + 1)) = γ (w (n + 1)) := by
  have hc0 : ∀ u : ℝ, 0 ≤ max 0 (min 1 u) := fun u => le_max_left _ _
  have hc1 : ∀ u : ℝ, max 0 (min 1 u) ≤ 1 := fun u => max_le zero_le_one (min_le_left _ _)
  have hclamp : Continuous fun p : ℝ × ℝ => max 0 (min 1 p.1) :=
    continuous_const.max (continuous_const.min continuous_fst)
  have hin : ∀ i ≤ n, ∀ p : ℝ × ℝ, p.2 ∈ Icc (w i) (w (i + 1)) →
      (1 - max 0 (min 1 p.1)) • y i p.2 + max 0 (min 1 p.1) • y' i p.2 ∈
        stdSimplex ℝ (Fin 3) := fun i hi p hp =>
    convex_stdSimplex ℝ (Fin 3) (hγ i hi p.2 hp).1 (hmem i hi p.2 hp)
      (sub_nonneg.2 (hc1 p.1)) (hc0 p.1) (by ring)
  obtain ⟨H, hH, hHG⟩ := exists_continuousOn_of_finite_strips (X := ℝ) hw
    (fun i p => T.faceMapD (γ (w 0)) (f i)
      ((1 - max 0 (min 1 p.1)) • y i p.2 + max 0 (min 1 p.1) • y' i p.2))
    (fun i hi => T.continuousOn_faceMapD _ (f i)
      (((continuous_const.sub hclamp).continuousOn.smul
        ((hy i hi).comp continuous_snd.continuousOn fun p hp => hp.2)).add
        (hclamp.continuousOn.smul ((hy' i hi).comp continuous_snd.continuousOn
          fun p hp => hp.2)))
      fun p hp => hin i hi p hp.2)
    (fun i hi u => by
      have h1 := hin i hi.le (u, w (i + 1)) ⟨hw i hi.le, le_rfl⟩
      have h2 := hin (i + 1) hi (u, w (i + 1)) ⟨le_rfl, hw (i + 1) hi⟩
      simp only at h1 h2 ⊢
      rw [T.faceMapD_eq _ _ h1, T.faceMapD_eq _ _ h2]
      exact hglue i hi _ (hc0 u) (hc1 u) h1 h2)
  have e0 : max (0 : ℝ) (min 1 0) = 0 := by simp
  have e1 : max (0 : ℝ) (min 1 1) = 1 := by simp
  have hG0 : ∀ i ≤ n, ∀ s ∈ Icc (w i) (w (i + 1)), H (0, s) = γ s := by
    intro i hi s hs
    obtain ⟨h, e⟩ := hγ i hi s hs
    rw [hHG i hi 0 s hs]
    simp only [e0, sub_zero, one_smul, zero_smul, add_zero]
    rw [T.faceMapD_eq _ _ h, e]
  have hG1 : ∀ i ≤ n, ∀ s ∈ Icc (w i) (w (i + 1)),
      ∃ h : y' i s ∈ stdSimplex ℝ (Fin 3), T.faceMap (f i) ⟨y' i s, h⟩ = H (1, s) := by
    intro i hi s hs
    refine ⟨hmem i hi s hs, ?_⟩
    rw [hHG i hi 1 s hs]
    simp only [e1, sub_self, zero_smul, one_smul, zero_add]
    rw [T.faceMapD_eq _ _ (hmem i hi s hs)]
  refine ⟨fun s => H (1, s), hG1, H, hH.mono (prod_mono (subset_univ _) subset_rfl),
    fun s hs => ?_, fun s _ => rfl, fun u _ => ?_, fun u _ => ?_⟩
  · obtain ⟨i, hi, his⟩ := exists_mem_Icc_of_forall_le_succ hw hs
    exact hG0 i hi s his
  · have hs : w 0 ∈ Icc (w 0) (w (0 + 1)) := ⟨le_rfl, hw 0 (Nat.zero_le n)⟩
    obtain ⟨h, e⟩ := hγ 0 (Nat.zero_le n) _ hs
    rw [hHG 0 (Nat.zero_le n) u _ hs]
    simp only
    rw [h0, ← add_smul, sub_add_cancel, one_smul, T.faceMapD_eq _ _ h, e]
  · have hs : w (n + 1) ∈ Icc (w n) (w (n + 1)) := ⟨hw n le_rfl, le_rfl⟩
    obtain ⟨h, e⟩ := hγ n le_rfl _ hs
    rw [hHG n le_rfl u _ hs]
    simp only
    rw [hn, ← add_smul, sub_add_cancel, one_smul, T.faceMapD_eq _ _ h, e]

end PuncturedIdealTriangulation

end Surface
