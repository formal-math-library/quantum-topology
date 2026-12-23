/-
The cyclic order of the strands of a fat map over a vertex of its target.
-/
import Canon.Lemmas.Surface.FatGraph.Order
import Canon.Lemmas.Surface.FatGraph.PathEquiv

/-!
# Cyclic orders of fat graphs and fat maps

* `Surface.FatGraph.Btw.steps_add`, `Surface.FatGraph.btw_pow`: the steps at a vertex.
* `Surface.FatGraph.FatMap.arcLen`: the number of darts of the target which are passed on the way
  from one strand forward to another over one vertex.
* `Surface.FatGraph.FatMap.arcLen_add`: the lengths add along the cyclic order.
* `Surface.FatGraph.FatMap.sameVertex_over`: strands starting at one vertex lie over one vertex.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G H : FatGraph} {a b c : G.Dart}

/-! ### The rotation at a vertex -/

theorem steps_σ_self (a : G.Dart) : G.steps a (G.σ a) = 1 :=
  le_antisymm (steps_le one_pos (by simp)) (steps_pos (sameVertex_σ a))

theorem pow_add_steps_self (a : G.Dart) (i : ℕ) :
    (G.σ ^ (i + G.steps a a)) a = (G.σ ^ i) a := by
  rw [pow_add, Equiv.Perm.mul_apply, pow_steps (SameVertex.refl G a)]

theorem steps_le_self (h : G.SameVertex a b) : G.steps a b ≤ G.steps a a := by
  by_contra hlt
  have h0 := pow_steps h
  rw [← Nat.sub_add_cancel (le_of_not_ge hlt), pow_add_steps_self] at h0
  have hn := steps_pos (SameVertex.refl G a)
  have := steps_le (by omega) h0
  omega

/-- Within one turn the powers of the rotation reach different darts. -/
theorem pow_ne_pow {i j : ℕ} (hij : i < j) (hj : j < i + G.steps a a) :
    (G.σ ^ i) a ≠ (G.σ ^ j) a := by
  intro h
  rw [← Nat.add_sub_cancel' hij.le, pow_add, Equiv.Perm.mul_apply] at h
  have := steps_le (by omega) ((G.σ ^ i).injective h).symm
  omega

theorem steps_lt_self (h : G.SameVertex a b) (hab : a ≠ b) : G.steps a b < G.steps a a := by
  refine lt_of_le_of_ne (steps_le_self h) fun he => hab ?_
  have h0 := pow_steps h
  rw [he, pow_steps (SameVertex.refl G a)] at h0
  exact h0

theorem steps_pow_pow {i j : ℕ} (hij : i < j) (hj : j ≤ i + G.steps a a) :
    G.steps ((G.σ ^ i) a) ((G.σ ^ j) a) = j - i := by
  have h : (G.σ ^ (j - i)) ((G.σ ^ i) a) = (G.σ ^ j) a := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hij.le]
  refine le_antisymm (steps_le (by omega) h) ?_
  by_contra hlt
  have hs : G.SameVertex ((G.σ ^ i) a) ((G.σ ^ j) a) :=
    (sameVertex_σ_pow a i).symm.trans (sameVertex_σ_pow a j)
  have hp := steps_pos hs
  have h' := pow_steps hs
  rw [← Equiv.Perm.mul_apply, ← pow_add] at h'
  exact pow_ne_pow (i := G.steps _ _ + i) (by omega) (by omega) h'

theorem steps_add_steps (h : G.SameVertex a b) (hab : a ≠ b) :
    G.steps a b + G.steps b a = G.steps a a := by
  have hlt := steps_lt_self h hab
  have h' := steps_pow_pow (a := a) (i := G.steps a b) (j := G.steps a a) hlt (Nat.le_add_left _ _)
  rw [pow_steps h, pow_steps (SameVertex.refl G a)] at h'
  omega

theorem Btw.steps_add (h : G.Btw a b c) : G.steps a b + G.steps b c = G.steps a c := by
  obtain ⟨hab, hac, -, hne, hlt⟩ := h
  have h' := steps_pow_pow (a := a) hlt (le_add_left (steps_le_self hac))
  rw [pow_steps hab, pow_steps hac] at h'
  omega

/-- The successive darts of a vertex follow each other in the cyclic order. -/
theorem btw_pow {i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j < G.steps a a) :
    G.Btw a ((G.σ ^ i) a) ((G.σ ^ j) a) := by
  have h₁ := steps_pow_pow (a := a) (i := 0) hi (by omega)
  have h₂ := steps_pow_pow (a := a) (i := 0) (j := j) (by omega) (by omega)
  have n₁ := pow_ne_pow (a := a) (i := 0) hi (by omega)
  have n₂ := pow_ne_pow (a := a) (i := 0) (j := j) (by omega) (by omega)
  simp only [pow_zero, Equiv.Perm.coe_one, id_eq, Nat.sub_zero] at h₁ h₂ n₁ n₂
  exact ⟨sameVertex_σ_pow a i, sameVertex_σ_pow a j, n₁, n₂, by omega⟩

/-! ### The strands over one vertex -/

namespace FatMap

variable (g : FatMap G H) {x y z : g.Strands}

/-- The number of darts of the target passed from the strand `x` forward to the strand `y`. -/
def arcLen (x y : g.Strands) : ℕ :=
  if x.over = y.over ∧ g.lt x y then 0 else H.steps x.over y.over

theorem arcLen_of_lt (h : g.lt x y) : g.arcLen x y = 0 :=
  if_pos ⟨g.lt_over x y h, h⟩

theorem arcLen_of_over_ne (h : x.over ≠ y.over) : g.arcLen x y = H.steps x.over y.over :=
  if_neg fun h' => h h'.1

theorem arcLen_of_not_lt (h : ¬ g.lt x y) : g.arcLen x y = H.steps x.over y.over :=
  if_neg fun h' => h h'.2

theorem arcLen_self (x : g.Strands) : g.arcLen x x = H.steps x.over x.over :=
  g.arcLen_of_not_lt (g.lt_irrefl x)

theorem pow_arcLen (h : H.SameVertex x.over y.over) :
    (H.σ ^ g.arcLen x y) x.over = y.over := by
  unfold arcLen
  split_ifs with h'
  · exact h'.1
  · exact pow_steps h

theorem arcLen_add_arcLen (h : H.SameVertex x.over y.over) (hne : x ≠ y) :
    g.arcLen x y + g.arcLen y x = H.steps x.over x.over := by
  by_cases ho : x.over = y.over
  · rcases g.lt_total x y ho hne with hl | hl
    · rw [g.arcLen_of_lt hl, g.arcLen_of_not_lt (g.lt_asymm hl), ← ho, zero_add]
    · rw [g.arcLen_of_lt hl, g.arcLen_of_not_lt (g.lt_asymm hl), ← ho, add_zero]
  · rw [g.arcLen_of_over_ne ho, g.arcLen_of_over_ne (Ne.symm ho), steps_add_steps h ho]

/-- The lengths of the arcs add along the cyclic order. -/
theorem arcLen_add (h : CycBtw g.lt x y z) : g.arcLen x y + g.arcLen y z = g.arcLen x z := by
  rcases h with h | ⟨h, h', hv, hl⟩ | ⟨h, h', hv, hl⟩ | ⟨h, h', hv, hl⟩ | ⟨h, h', hl⟩
  · rw [g.arcLen_of_over_ne h.2.2.1, g.arcLen_of_over_ne h.ne.2.1, g.arcLen_of_over_ne h.2.2.2.1,
      h.steps_add]
  · rw [g.arcLen_of_lt hl, g.arcLen_of_over_ne h', g.arcLen_of_over_ne (h ▸ h'), ← h, zero_add]
  · rw [g.arcLen_of_over_ne h', g.arcLen_of_lt hl, g.arcLen_of_over_ne (h ▸ h'), h, add_zero]
  · rw [g.arcLen_of_over_ne h', g.arcLen_of_over_ne (h ▸ Ne.symm h'),
      g.arcLen_of_not_lt (g.lt_asymm hl), h, steps_add_steps hv h']
  · rcases hl with ⟨l, l'⟩ | ⟨l, l'⟩ | ⟨l, l'⟩
    · rw [g.arcLen_of_lt l, g.arcLen_of_lt l', g.arcLen_of_lt (g.lt_trans _ _ _ l l')]
    · rw [g.arcLen_of_not_lt (g.lt_asymm (g.lt_trans _ _ _ l l')), g.arcLen_of_lt l,
        g.arcLen_of_not_lt (g.lt_asymm l'), h, h', add_zero]
    · rw [g.arcLen_of_lt l', g.arcLen_of_not_lt (g.lt_asymm (g.lt_trans _ _ _ l l')),
        g.arcLen_of_not_lt (g.lt_asymm l), h, h', zero_add]

/-- The first strand of a dart lies over the image of its tail. -/
theorem over_first (d : G.Dart) : (g.first d).over = g.base d := by
  rw [g.base_eq, List.head_eq_getElem]
  rfl

/-- Two strands which start at one vertex lie over one vertex. -/
theorem sameVertex_over {s t : g.Strands} (h : s.SameVertex t) :
    H.SameVertex s.over t.over := by
  obtain ⟨d, ⟨i, hi⟩⟩ := s
  obtain ⟨e, ⟨j, hj⟩⟩ := t
  rcases h with ⟨h₁, h₂, hv⟩ | ⟨h₁, h | ⟨h₂, h₃⟩⟩
  · simp only at h₁ h₂ hv
    subst h₁ h₂
    simpa only [← g.over_first, first] using g.toWalkMap.sameVertex_base hv
  · rw [h]
  · simp only at h₁ h₂ h₃
    subst h₂
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hw := g.isWalk d
    rw [← List.take_append_drop (k + 1) (g.word d)] at hw
    obtain ⟨w, hw₁, hw₂⟩ := isWalk_append.1 hw
    rw [List.drop_eq_getElem_cons hi, isWalk_cons] at hw₂
    rw [List.take_succ_eq_append_getElem (by omega), isWalk_append] at hw₁
    obtain ⟨w', -, -, hw₁⟩ := hw₁
    have e : (g.word (G.τ d))[j] = H.τ (g.word d)[k] := by
      rw [List.getElem_of_eq (g.word_τ d) hj]
      simp only [revWalk, List.getElem_map, List.getElem_reverse]
      congr 2
      omega
    show H.SameVertex (g.word d)[k + 1] (g.word (G.τ d))[j]
    rw [e]
    exact hw₂.1.symm.trans (SameVertex.symm hw₁)

end FatMap

end FatGraph

end Surface

end
