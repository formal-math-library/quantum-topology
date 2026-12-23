/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Coordinates
import Canon.Lemmas.NormalSurfaces.Shrink.CoordinateState

/-!
# The crossings of the state of nested normal arcs

The colour changes along an edge exactly where the segment changes.  So the switches of the state
are the crossings that were given, no arc of it returns, and it has the arcs that were given.

## Main results

* `NormalSurfaces.hasNoReturn_coordinateState`, `NormalSurfaces.arcCount_coordinateState`.
* `NormalSurfaces.hasArcs_coordinateState`: arcs of piece coordinates.
-/

namespace NormalSurfaces

open State NormalSurface TetrahedralGluing

variable {τ : Type} {g : TetrahedralGluing τ} {m : ℕ} {A : τ × Fin 4 → Fin 4 → ℕ}
  {σ : τ → Fin 4 → ZMod 2}

/-- The segment of a point of an edge, read by the weight at the far end. -/
theorem faceLevel_onEdge {f : τ × Fin 4} {p q : Fin 4} {x : Point (2 * m)} (hpq : p ≠ q)
    (hx : x.OnEdge p q) : faceLevel A f p x = segment m (A f p + A f q) (x.1 q) := by
  rw [faceLevel_of_edge hpq.symm hx, show 2 * m + 1 - x.1 p = x.1 q by
    have := hx.add_eq hpq; omega]

/-- Points of an edge between the same arcs of a face at it are in one segment. -/
theorem SameLabel.faceLevel_eq_of_edge {f : τ × Fin 4} {p q : Fin 4} {x y : Point (2 * m)}
    (hpq : p ≠ q) (hx : x.OnEdge p q) (hy : y.OnEdge p q) (h : SameLabel A f x y) :
    faceLevel A f p x = faceLevel A f p y := by
  have sx := faceLevel_add_faceLevel (A := A) (f := f) hpq.symm hx
  have sy := faceLevel_add_faceLevel (A := A) (f := f) hpq.symm hy
  by_cases hp : IsLow A f p x
  · exact (h p).2 hp
  by_cases hq : IsLow A f q x
  · have := (h q).2 hq
    omega
  have low : ∀ {z : Point (2 * m)}, z.OnEdge p q → ¬ IsLow A f p z → ¬ IsLow A f q z →
      A f p ≤ faceLevel A f p z ∧ A f q ≤ faceLevel A f q z := by
    intro z hz h₁ h₂
    rw [isLow_iff_of_edge hpq.symm hz, ← faceLevel_of_edge hpq.symm hz] at h₁
    rw [isLow_iff_of_edge hpq hz.symm, ← faceLevel_of_edge hpq hz.symm] at h₂
    omega
  have := low hx hp hq
  have := low hy (fun e => hp ((h p).1.2 e)) fun e => hq ((h q).1.2 e)
  omega

variable (hA : IsArcSystem g m A) (hσ : IsSideColouring g A σ)

include hA hσ

/-- The colour changes exactly where the segment does. -/
theorem isSwitch_coordinateState_iff {t : τ} {a p q : Fin 4} (hpq : p ≠ q) (hap : a ≠ p)
    (haq : a ≠ q) {j : ℕ} (hj : j ≤ 2 * m) :
    (coordinateState hA hσ).IsSwitch t p q j ↔
      segment m (A (t, a) p + A (t, a) q) (j + 1) =
        segment m (A (t, a) p + A (t, a) q) j + 1 := by
  have col : ∀ {z : Point (2 * m)}, z.OnEdge p q → (z ∈ (coordinateState hA hσ).pts t ↔
      σ t p + segment m (A (t, a) p + A (t, a) q) (z.1 q) = 1) := fun {z} hz => by
    rw [mem_coordinateState_pts, hasColour_iff_of_edge hA hσ hpq.symm hap haq hz,
      show 2 * m + 1 - z.1 p = z.1 q by have := hz.add_eq hpq; omega]
  have h₁ := segment_mono (m := m) (w := A (t, a) p + A (t, a) q) (Nat.le_add_right j 1)
  have h₂ := segment_succ (i := j) (hA.le_steps t a p q hpq hap haq)
  constructor
  · rintro ⟨x, y, hx, hy, hxj, hyj, hne⟩
    by_contra he
    rw [col hx, col hy, hxj, hyj,
      show segment m (A (t, a) p + A (t, a) q) (j + 1) =
        segment m (A (t, a) p + A (t, a) q) j by omega] at hne
    exact hne Iff.rfl
  · intro he
    obtain ⟨x, hx, hxj⟩ := Point.exists_onEdge (N := 2 * m) hpq (show j ≤ 2 * m + 1 by omega)
    obtain ⟨y, hy, hyj⟩ := Point.exists_onEdge (N := 2 * m) hpq (show j + 1 ≤ 2 * m + 1 by omega)
    refine ⟨x, y, hx, hy, hxj, hyj, ?_⟩
    rw [col hx, col hy, hxj, hyj, he, Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact (by decide : ∀ u : ZMod 2, ¬(u = 1 ↔ u + 1 = 1)) _

/-- The switches before a place are its segment. -/
theorem switchesBefore_coordinateState {t : τ} {a p q : Fin 4} (hpq : p ≠ q) (hap : a ≠ p)
    (haq : a ≠ q) : ∀ j, j ≤ 2 * m + 1 →
      (coordinateState hA hσ).switchesBefore t p q j =
        segment m (A (t, a) p + A (t, a) q) j := by
  classical
  intro j
  induction j with
  | zero => simp [switchesBefore]
  | succ j ih =>
    intro hj
    have h₁ := segment_mono (m := m) (w := A (t, a) p + A (t, a) q) (Nat.le_add_right j 1)
    have h₂ := segment_succ (i := j) (hA.le_steps t a p q hpq hap haq)
    have e := ih (by omega)
    have hiff := isSwitch_coordinateState_iff hA hσ (t := t) hpq hap haq (j := j) (by omega)
    unfold switchesBefore at e ⊢
    rw [Nat.count_succ, e]
    split_ifs with h
    · rw [hiff] at h
      omega
    · rw [hiff] at h
      omega

/-- An edge has the given crossings. -/
theorem switchCount_coordinateState {t : τ} {a p q : Fin 4} (hpq : p ≠ q) (hap : a ≠ p)
    (haq : a ≠ q) :
    (coordinateState hA hσ).switchCount t p q = A (t, a) p + A (t, a) q := by
  rw [switchCount, switchesBefore_coordinateState hA hσ hpq hap haq _ le_rfl, segment_last]

/-- **The state has the given numbers of arcs.** -/
theorem arcCount_coordinateState (t : τ) (a b : Fin 4) :
    (coordinateState hA hσ).arcCount t a b = A (t, a) b := by
  rcases eq_or_ne a b with rfl | hab
  · rw [arcCount, if_pos rfl, hA.self_eq (t, a)]
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := (by decide : ∀ a b : Fin 4, a ≠ b → a ≠ thirdCorner a b ∧
    a ≠ lastCorner a b ∧ b ≠ thirdCorner a b ∧ b ≠ lastCorner a b ∧
      thirdCorner a b ≠ lastCorner a b) a b hab
  rw [arcCount, if_neg hab, switchCount_coordinateState hA hσ h₃ hab h₁,
    switchCount_coordinateState hA hσ h₄ hab h₂, switchCount_coordinateState hA hσ h₅ h₁ h₂]
  omega

/-- **No arc of the state returns to its edge.** -/
theorem hasNoReturn_coordinateState : (coordinateState hA hσ).HasNoReturn := by
  intro φ p q hφ hψ
  obtain ⟨hne, ht, hf, hrel, hdual⟩ := φ.isOtherEnd_endFlip
  obtain ⟨hp, hq⟩ := hφ.face_ne
  have hnear : SameLabel A (φ.tetrahedron, φ.face) φ.near φ.endFlip.near := hrel.2.2.2
  have hfar : SameLabel A (φ.tetrahedron, φ.face) φ.far φ.endFlip.far := by
    have h : (coordinateState hA hσ).dual.rel (φ.tetrahedron, φ.face) φ.far φ.endFlip.far := hdual
    rw [dual_coordinateState] at h
    exact h.2.2.2
  have hn := hnear.faceLevel_eq_of_edge hφ.1 hφ.2.1 hψ.2.1
  have hr := hfar.faceLevel_eq_of_edge hφ.1 hφ.2.2 hψ.2.2
  simp only [faceLevel_onEdge hφ.1 hφ.2.1, faceLevel_onEdge hφ.1 hψ.2.1] at hn
  simp only [faceLevel_onEdge hφ.1 hφ.2.2, faceLevel_onEdge hφ.1 hψ.2.2] at hr
  refine hne (hψ.eq_of_switchIndex hφ ht hf ?_)
  simp only [Crossing.switchIndex, Crossing.position, ht]
  rw [    switchesBefore_coordinateState hA hσ hφ.1 hp hq _
      ((min_le_left _ _).trans (φ.endFlip.near.le_succ q)),
    switchesBefore_coordinateState hA hσ hφ.1 hp hq _
      ((min_le_left _ _).trans (φ.near.le_succ q))]
  have mono : ∀ a b : ℕ, segment m (A (φ.tetrahedron, φ.face) p + A (φ.tetrahedron, φ.face) q)
      (min a b) = min (segment m (A (φ.tetrahedron, φ.face) p + A (φ.tetrahedron, φ.face) q) a)
        (segment m (A (φ.tetrahedron, φ.face) p + A (φ.tetrahedron, φ.face) q) b) :=
    fun a b => Monotone.map_min fun _ _ h => segment_mono h
  rw [mono, mono, hn, hr]

omit hA hσ in
/-- **The state of piece coordinates has their arcs.** -/
theorem hasArcs_coordinateState {x : τ × Fin 10 → ℕ} (hA : IsArcSystem g m (arcSum x))
    (hσ : IsSideColouring g (arcSum x) σ) : (coordinateState hA hσ).HasArcs x :=
  fun f b => (arcCount_coordinateState hA hσ f.1 f.2 b).symm

end NormalSurfaces
