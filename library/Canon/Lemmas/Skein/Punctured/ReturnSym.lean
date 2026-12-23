/-
Returning arcs of lifted curves up to the symmetries of the walls.
-/
import Canon.Lemmas.Skein.Punctured.WallParams

/-!
# Returning arcs up to symmetry

The reflection `(x, y) ↦ (-x, y)` and the exchange of the coordinates preserve the lattice and
the walls.  They carry lifted simple closed curves to lifted simple closed curves and straight
moves to straight moves, and every returning arc of a curve transverse to the walls becomes,
after one of these symmetries, an arc which leaves a vertical wall to its right and returns to
it.

## Main definitions

* `Skein.Punctured.negX`: the reflection `(x, y) ↦ (-x, y)`.
* `Skein.Punctured.IsRightReturn`: the arc of a curve between two parameters leaves the vertical
  wall `x = m` to the right and returns to it without meeting a wall in between.
* `Skein.Punctured.IsPushable`: a straight move carries the curve to a curve transverse to the
  walls with fewer wall points.

## Main results

* `Skein.Punctured.IsPLoop.clm_comp`, `Skein.Punctured.LMove.clm_comp`: a linear involution of
  the plane which preserves the lattice carries lifted simple closed curves to lifted simple
  closed curves and straight moves to straight moves.
* `Skein.Punctured.isPushable_of_negX`, `Skein.Punctured.isPushable_of_swap`: a curve can be
  pushed if its image under one of the two symmetries can.
* `Skein.Punctured.exists_isRightReturn_of_hasReturn`: a returning arc is, up to the symmetries,
  a returning arc to the right of a vertical wall.
-/

open Set

noncomputable section

namespace Skein.Punctured

variable {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ}

/-- The reflection `(x, y) ↦ (-x, y)` of the plane. -/
def negX (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.1, p.2)

/-- The arc of the curve `c` between the parameters `a < b` is a **returning arc to the right
of the wall** `x = m`: its ends lie on this wall, and between them the curve lies to the right
of the wall and meets no wall. -/
def IsRightReturn (c : ℝ → ℝ × ℝ) (a b : ℝ) (m : ℤ) : Prop :=
  a < b ∧ (c a).1 = m ∧ (c b).1 = m ∧ ∀ s ∈ Ioo a b, (m : ℝ) < (c s).1 ∧ ¬ IsWall c s

/-- The lifted simple closed curve `c`, advancing by `w`, **can be pushed**: a straight move
carries it to a curve transverse to the walls with fewer wall points. -/
def IsPushable (c : ℝ → ℝ × ℝ) (w : ℤ × ℤ) : Prop :=
  ∃ c' : ℝ → ℝ × ℝ, IsPLoop c' w ∧ IsTransverse c' ∧ wallCount c' < wallCount c ∧ LMove c c'

/-! ### Linear involutions preserving the lattice -/

/-- The velocity of the image of a curve under a continuous linear map is the image of its
velocity. -/
theorem deriv_clm_comp (g : ℝ × ℝ →L[ℝ] ℝ × ℝ) {s : ℝ} (h : DifferentiableAt ℝ c s) :
    deriv (fun s => g (c s)) s = g (deriv c s) :=
  (g.hasFDerivAt.comp_hasDerivAt s h.hasDerivAt).deriv

/-- The image of a lifted simple closed curve under a linear involution of the plane which
preserves the lattice is a lifted simple closed curve, advancing by the image of the vector. -/
theorem IsPLoop.clm_comp (hc : IsPLoop c w) {g : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hgg : ∀ p, g (g p) = p)
    (hgl : ∀ p ∈ lattice, g p ∈ lattice) {w' : ℤ × ℤ}
    (hw : g ((w.1 : ℝ), (w.2 : ℝ)) = ((w'.1 : ℝ), (w'.2 : ℝ))) :
    IsPLoop (fun s => g (c s)) w' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  have hinj : Function.Injective g := Function.LeftInverse.injective hgg
  refine ⟨g.contDiff.comp h1, fun s => ?_, fun s => ?_, fun s hs => ?_, fun s s' hs => ?_⟩
  · change g (c (s + 1)) = g (c s) + _
    rw [h2, map_add, hw]
  · rw [deriv_clm_comp g (h1.differentiable (by simp)).differentiableAt]
    exact fun h => h3 s (hinj (h.trans (map_zero g).symm))
  · exact h4 s (hgg (c s) ▸ hgl _ hs)
  · have h := hgl _ hs
    rw [map_sub, hgg, hgg] at h
    exact h5 s s' h

/-- A linear involution of the plane which preserves the lattice carries straight moves to
straight moves. -/
theorem LMove.clm_comp {c c' : ℝ → ℝ × ℝ} (h : LMove c c') {g : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hgg : ∀ p, g (g p) = p) (hgl : ∀ p ∈ lattice, g p ∈ lattice) :
    LMove (fun s => g (c s)) fun s => g (c' s) := by
  obtain ⟨w, s₀, ν, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨w', hw'⟩ : ∃ w' : ℤ × ℤ, g ((w.1 : ℝ), (w.2 : ℝ)) = ((w'.1 : ℝ), (w'.2 : ℝ)) := by
    obtain ⟨w', hw'⟩ := hgl _ (⟨w, rfl⟩ : ((w.1 : ℝ), (w.2 : ℝ)) ∈ lattice)
    exact ⟨w', hw'.symm⟩
  have hline : ∀ (p q : ℝ × ℝ) (t : ℝ),
      AffineMap.lineMap (k := ℝ) (g p) (g q) t = g (AffineMap.lineMap (k := ℝ) p q t) := by
    intro p q t
    simp only [AffineMap.lineMap_apply_module, map_add, map_smul]
  have hmem : ∀ p, g p ∈ lattice → p ∈ lattice := fun p hp => hgg p ▸ hgl _ hp
  have hd1 := deriv_clm_comp g (h1.1.differentiable (by simp) s₀)
  have hd2 := deriv_clm_comp g (h2.1.differentiable (by simp) s₀)
  refine ⟨w', s₀, ν.comp g, h1.clm_comp hgg hgl hw', h2.clm_comp hgg hgl hw', ?_, ?_, ?_, ?_⟩
  · intro t ht s hs
    change AffineMap.lineMap (k := ℝ) (g (c s)) (g (c' s)) t ∈ lattice at hs
    rw [hline] at hs
    exact h3 t ht s (hmem _ hs)
  · rw [ContinuousLinearMap.comp_apply, hd1, hgg]
    exact h4
  · rw [ContinuousLinearMap.comp_apply, hd2, hgg]
    exact h5
  · intro t ht s hs
    change AffineMap.lineMap (k := ℝ) (g (c s)) (g (c' s)) t -
      AffineMap.lineMap (k := ℝ) (g (c s₀)) (g (c' s₀)) t ∈ lattice at hs
    rw [hline, hline, ← map_sub] at hs
    exact h6 t ht s (hmem _ hs)

/-! ### The reflection -/

/-- The reflection `(x, y) ↦ (-x, y)` as a continuous linear map. -/
def negXL : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The continuous linear map `Skein.Punctured.negXL` is the reflection. -/
theorem negXL_apply (p : ℝ × ℝ) : negXL p = negX p :=
  rfl

/-- The reflection is an involution. -/
theorem negX_negX (p : ℝ × ℝ) : negX (negX p) = p := by
  simp [negX]

/-- The reflection, as a continuous linear map, is an involution. -/
theorem negXL_negXL (p : ℝ × ℝ) : negXL (negXL p) = p :=
  negX_negX p

/-- The reflection preserves the lattice. -/
theorem negXL_mem_lattice (p : ℝ × ℝ) (hp : p ∈ lattice) : negXL p ∈ lattice := by
  obtain ⟨⟨m, n⟩, rfl⟩ := hp
  exact ⟨(-m, n), Prod.ext (Int.cast_neg m) rfl⟩

/-- The reflection preserves the walls. -/
theorem isWall_negX {s : ℝ} : IsWall (fun s => negX (c s)) s ↔ IsWall c s := by
  have h : ∀ x : ℝ, (∃ m : ℤ, -x = m) ↔ ∃ m : ℤ, x = m := fun x =>
    ⟨fun ⟨m, hm⟩ => ⟨-m, by rw [Int.cast_neg, ← hm, neg_neg]⟩,
      fun ⟨m, hm⟩ => ⟨-m, by rw [Int.cast_neg, hm]⟩⟩
  exact or_congr (h _) Iff.rfl

/-- The reflection preserves the number of wall points. -/
theorem wallCount_negX : wallCount (fun s => negX (c s)) = wallCount c := by
  simp only [wallCount, isWall_negX]

/-- The reflection of a lifted simple closed curve is one. -/
theorem IsPLoop.negX (hc : IsPLoop c w) : IsPLoop (fun s => negX (c s)) (-w.1, w.2) :=
  hc.clm_comp negXL_negXL negXL_mem_lattice (Prod.ext (Int.cast_neg w.1).symm rfl)

/-- The reflection of a lifted curve transverse to the walls is transverse to the walls. -/
theorem IsTransverse.negX (hc : IsPLoop c w) (ht : IsTransverse c) :
    IsTransverse fun s => negX (c s) := by
  intro s
  have hd : deriv (fun s => negXL (c s)) s = negXL (deriv c s) :=
    deriv_clm_comp negXL (hc.1.differentiable (by simp) s)
  refine ⟨fun ⟨m, hm⟩ => ?_, fun h => ?_⟩
  · have h := (ht s).1 ⟨-m, by rw [Int.cast_neg, ← hm]; exact (neg_neg _).symm⟩
    change (deriv (fun s => negXL (c s)) s).1 ≠ 0
    rw [hd]
    exact neg_ne_zero.2 h
  · change (deriv (fun s => negXL (c s)) s).2 ≠ 0
    rw [hd]
    exact (ht s).2 h

/-- A lifted curve whose reflection can be pushed can be pushed. -/
theorem isPushable_of_negX (h : IsPushable (fun s => negX (c s)) (-w.1, w.2)) :
    IsPushable c w := by
  obtain ⟨c'', h1, h2, h3, h4⟩ := h
  refine ⟨fun s => negX (c'' s), ?_, h2.negX h1, ?_, ?_⟩
  · simpa using h1.negX
  · rw [wallCount_negX] at h3
    exact wallCount_negX.trans_lt h3
  · simpa only [negXL_apply, negX_negX] using h4.clm_comp negXL_negXL negXL_mem_lattice

/-! ### The exchange of the coordinates -/

/-- The exchange of the coordinates as a continuous linear map. -/
def swapL : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- The continuous linear map `Skein.Punctured.swapL` is the exchange of the coordinates. -/
theorem swapL_apply (p : ℝ × ℝ) : swapL p = p.swap :=
  rfl

/-- The exchange of the coordinates, as a continuous linear map, is an involution. -/
theorem swapL_swapL (p : ℝ × ℝ) : swapL (swapL p) = p :=
  p.swap_swap

/-- The exchange of the coordinates preserves the lattice. -/
theorem swapL_mem_lattice (p : ℝ × ℝ) (hp : p ∈ lattice) : swapL p ∈ lattice := by
  obtain ⟨⟨m, n⟩, rfl⟩ := hp
  exact ⟨(n, m), rfl⟩

/-- The exchange of the coordinates preserves the walls. -/
theorem isWall_swap {s : ℝ} : IsWall (fun s => (c s).swap) s ↔ IsWall c s :=
  or_comm

/-- The exchange of the coordinates preserves the number of wall points. -/
theorem wallCount_swap : wallCount (fun s => (c s).swap) = wallCount c := by
  simp only [wallCount, isWall_swap]

/-- The image of a lifted simple closed curve under the exchange of the coordinates is one. -/
theorem IsPLoop.swap (hc : IsPLoop c w) : IsPLoop (fun s => (c s).swap) w.swap :=
  hc.clm_comp swapL_swapL swapL_mem_lattice rfl

/-- The image of a lifted curve transverse to the walls under the exchange of the coordinates is
transverse to the walls. -/
theorem IsTransverse.swap (hc : IsPLoop c w) (ht : IsTransverse c) :
    IsTransverse fun s => (c s).swap := by
  intro s
  have hd : deriv (fun s => swapL (c s)) s = swapL (deriv c s) :=
    deriv_clm_comp swapL (hc.1.differentiable (by simp) s)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · change (deriv (fun s => swapL (c s)) s).1 ≠ 0
    rw [hd]
    exact (ht s).2 h
  · change (deriv (fun s => swapL (c s)) s).2 ≠ 0
    rw [hd]
    exact (ht s).1 h

/-- A lifted curve whose image under the exchange of the coordinates can be pushed can be
pushed. -/
theorem isPushable_of_swap (h : IsPushable (fun s => (c s).swap) w.swap) :
    IsPushable c w := by
  obtain ⟨c'', h1, h2, h3, h4⟩ := h
  refine ⟨fun s => (c'' s).swap, ?_, h2.swap h1, ?_, ?_⟩
  · simpa using h1.swap
  · rw [wallCount_swap] at h3
    exact wallCount_swap.trans_lt h3
  · simpa only [swapL_apply, Prod.swap_swap] using h4.clm_comp swapL_swapL swapL_mem_lattice

/-! ### Returning arcs -/

/-- A returning arc to a vertical wall lies on one side of the wall: it is a returning arc to
the right of the wall, for the curve or for its reflection. -/
theorem isRightReturn_or_isRightReturn_negX (hc : Continuous c) {a b : ℝ} (hab : a < b)
    (hw : ∀ s ∈ Ioo a b, ¬ IsWall c s) {m : ℤ} (ha : (c a).1 = m) (hb : (c b).1 = m) :
    IsRightReturn c a b m ∨ IsRightReturn (fun s => negX (c s)) a b (-m) := by
  have hne : ∀ s ∈ Ioo a b, (c s).1 ≠ m := fun s hs h => hw s hs (Or.inl ⟨m, h⟩)
  by_cases hpos : ∀ s ∈ Ioo a b, (m : ℝ) < (c s).1
  · exact Or.inl ⟨hab, ha, hb, fun s hs => ⟨hpos s hs, hw s hs⟩⟩
  · right
    simp only [not_forall, not_lt] at hpos
    obtain ⟨s₁, hs₁, h₁⟩ := hpos
    have h₁' : (c s₁).1 < m := lt_of_le_of_ne h₁ (hne s₁ hs₁)
    refine ⟨hab, ?_, ?_, fun s hs => ⟨?_, fun h => hw s hs (isWall_negX.1 h)⟩⟩
    · change -(c a).1 = ((-m : ℤ) : ℝ)
      rw [ha, Int.cast_neg]
    · change -(c b).1 = ((-m : ℤ) : ℝ)
      rw [hb, Int.cast_neg]
    · change ((-m : ℤ) : ℝ) < -(c s).1
      rw [Int.cast_neg, neg_lt_neg_iff]
      by_contra hlt
      have h₂ : (m : ℝ) < (c s).1 := lt_of_le_of_ne (not_lt.1 hlt) (hne s hs).symm
      have hcont : ContinuousOn (fun s => (c s).1) (uIcc s₁ s) :=
        (continuous_fst.comp hc).continuousOn
      obtain ⟨s₂, hs₂, h₂'⟩ := intermediate_value_uIcc hcont (mem_uIcc_of_le h₁'.le h₂.le)
      exact hne s₂ (ordConnected_Ioo.uIcc_subset hs₁ hs hs₂) h₂'

/-- **Returning arcs up to symmetry.**  A returning arc of a lifted curve is, for the curve
itself, for its reflection, for its image under the exchange of the
coordinates, or for the reflection of that image, a returning arc to the right of a vertical
wall. -/
theorem exists_isRightReturn_of_hasReturn (hc : IsPLoop c w) (h : HasReturn c) :
    (∃ a b m, IsRightReturn c a b m) ∨ (∃ a b m, IsRightReturn (fun s => negX (c s)) a b m) ∨
      (∃ a b m, IsRightReturn (fun s => (c s).swap) a b m) ∨
        ∃ a b m, IsRightReturn (fun s => negX (c s).swap) a b m := by
  obtain ⟨a, b, hab, hw, ⟨m, ha, hb⟩ | ⟨m, ha, hb⟩⟩ := h
  · rcases isRightReturn_or_isRightReturn_negX hc.1.continuous hab hw ha hb with h | h
    · exact Or.inl ⟨a, b, m, h⟩
    · exact Or.inr (Or.inl ⟨a, b, -m, h⟩)
  · have hcs : Continuous fun s => (c s).swap := continuous_swap.comp hc.1.continuous
    rcases isRightReturn_or_isRightReturn_negX hcs hab
      (fun s hs h => hw s hs (isWall_swap.1 h)) (m := m) ha hb with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨a, b, m, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, b, -m, h⟩))

end Skein.Punctured
