/-
The closed triangle with new parameters on its sides.
-/
import Canon.Lemmas.Links2.IdealTriangulation.Flaps
import Canon.Lemmas.Links2.IdealTriangulation.RoundTriangle

/-!
# The closed triangle with new parameters on its sides

The point at the height `h` over the time `t` of the side `k` of a triangle is `flap k t h`; the
side itself is at the height `0`.

* `Surface.SideGluing.exists_flap_eq`, `Surface.SideGluing.flap_eq_flap_iff`: every point of the
  triangle lies over the side, at one time only unless it is the opposite corner.
* `Surface.SideGluing.exists_homeomorph_sides`: increasing homeomorphisms of the three sides extend
  to a homeomorphism of the triangle.
* `Surface.SideGluing.exists_mirror`: the mirror image of the triangle.
-/

open Set Topology unitInterval

namespace Surface.SideGluing

open Published2.IdealTriangulation (flap flap_apply continuous_flap exists_homeomorph_of_fibers)

variable {k : Fin 3}

theorem flap_add_two (k : Fin 3) (t h : I) : flap k t h (k + 2) = h :=
  if_pos rfl

theorem flap_self (k : Fin 3) (t h : I) : flap k t h k = (1 - h) * (1 - t) := by
  rw [flap_apply, if_neg ((show ∀ k : Fin 3, k ≠ k + 2 by decide) k), if_pos rfl]

theorem flap_add_one (k : Fin 3) (t h : I) : flap k t h (k + 1) = (1 - h) * t := by
  rw [flap_apply, if_neg ((show ∀ k : Fin 3, k + 1 ≠ k + 2 by decide) k),
    if_neg ((show ∀ k : Fin 3, k + 1 ≠ k by decide) k)]

/-- Two points of the triangle are equal when two of their coordinates are. -/
theorem ext_of_coords (k : Fin 3) {x y : stdSimplex ℝ (Fin 3)} (h1 : x (k + 1) = y (k + 1))
    (h2 : x (k + 2) = y (k + 2)) : x = y := by
  obtain ⟨-, -, -, hx⟩ := stdSimplex_coords x
  obtain ⟨-, -, -, hy⟩ := stdSimplex_coords y
  refine DFunLike.ext _ _ fun i => ?_
  fin_cases k <;> fin_cases i <;> simp at h1 h2 hx hy ⊢ <;> linarith

/-- Every point of the triangle lies over a point of the side `k`. -/
theorem exists_flap_eq (k : Fin 3) (x : stdSimplex ℝ (Fin 3)) : ∃ t h, flap k t h = x := by
  have hsum : x k + x (k + 1) + x (k + 2) = 1 := by
    obtain ⟨-, -, -, hs⟩ := stdSimplex_coords x
    fin_cases k <;> simp at hs ⊢ <;> linarith
  have a0 : 0 ≤ x k := x.2.1 k
  have a1 : 0 ≤ x (k + 1) := x.2.1 (k + 1)
  have a2 : 0 ≤ x (k + 2) := x.2.1 (k + 2)
  have h1 : x (k + 1) / (1 - x (k + 2)) ∈ I :=
    ⟨div_nonneg a1 (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
  refine ⟨⟨_, h1⟩, ⟨x (k + 2), a2, by linarith⟩, ext_of_coords k ?_ (flap_add_two k _ _)⟩
  rw [flap_add_one]
  exact mul_div_cancel_of_imp' fun h => by linarith

/-- The points of the side `k` are those with the coordinate `k + 2` equal to `0`. -/
theorem exists_flap_zero_eq {x : stdSimplex ℝ (Fin 3)} (hx : x (k + 2) = 0) :
    ∃ t, flap k t 0 = x := by
  obtain ⟨t, h, rfl⟩ := exists_flap_eq k x
  rw [flap_add_two] at hx
  exact ⟨t, by rw [show h = 0 from Subtype.ext hx]⟩

/-- When two points over the side `k` are equal. -/
theorem flap_eq_flap_iff {t t' h h' : I} :
    flap k t h = flap k t' h' ↔ h = h' ∧ (h = 1 ∨ t = t') := by
  constructor
  · intro e
    have e1 : flap k t h (k + 1) = flap k t' h' (k + 1) := by rw [e]
    have e2 : flap k t h (k + 2) = flap k t' h' (k + 2) := by rw [e]
    rw [flap_add_two, flap_add_two] at e2
    obtain rfl : h = h' := Subtype.ext e2
    rw [flap_add_one, flap_add_one, mul_eq_mul_left_iff] at e1
    exact ⟨rfl, e1.symm.imp (fun h => Subtype.ext (sub_eq_zero.1 h).symm) Subtype.ext⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · exact ext_of_coords k (by simp [flap_add_one]) (by simp [flap_add_two])
    · rfl

/-- A change of the parameter of the side `k` is carried over the triangle by the segments to the
opposite corner. -/
theorem exists_homeomorph_flap (k : Fin 3) (u : I ≃ₜ I) :
    ∃ e : stdSimplex ℝ (Fin 3) ≃ₜ stdSimplex ℝ (Fin 3),
      ∀ t h, e (flap k t h) = flap k (u t) h := by
  obtain ⟨e, he⟩ := exists_homeomorph_of_fibers (f := fun p : I × I => flap k p.1 p.2)
    (g := fun p : I × I => flap k (u p.1) p.2) (continuous_flap k)
    ((continuous_flap k).comp ((u.continuous.comp continuous_fst).prodMk continuous_snd))
    (fun x => let ⟨t, h, e⟩ := exists_flap_eq k x; ⟨(t, h), e⟩)
    (fun x => let ⟨t, h, e⟩ := exists_flap_eq k x; ⟨(u.symm t, h), by simpa using e⟩)
    fun a b => by simp only [flap_eq_flap_iff, u.injective.eq_iff]
  exact ⟨e, fun t h => he (t, h)⟩

/-- **The sides of a triangle with new parameters.**  Increasing homeomorphisms of the three sides
extend to a homeomorphism of the triangle. -/
theorem exists_homeomorph_sides (u : Fin 3 → I ≃ₜ I) (h0 : ∀ k, u k 0 = 0) (h1 : ∀ k, u k 1 = 1) :
    ∃ e : stdSimplex ℝ (Fin 3) ≃ₜ stdSimplex ℝ (Fin 3),
      ∀ k t, e (flap k t 0) = flap k (u k t) 0 := by
  choose e he using fun k => exists_homeomorph_flap k (u k)
  have hfix : ∀ {k j : Fin 3} (t : I), j ≠ k → e j (flap k t 0) = flap k t 0 := by
    intro k j t hjk
    obtain ⟨s, h, hs⟩ := exists_flap_eq j (flap k t 0)
    have hz := flap_add_two k t 0
    rw [← hs, he, flap_eq_flap_iff]
    refine ⟨rfl, ?_⟩
    rcases (show ∀ j k : Fin 3, j ≠ k → k + 2 = j ∨ k + 2 = j + 1 by decide) j k hjk with e1 | e1
    · rw [← hs, e1, flap_self, Icc.coe_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz
      refine hz.imp (fun h => Subtype.ext h.symm) fun h => ?_
      rw [show s = 1 from Subtype.ext h.symm, h1]
    · rw [← hs, e1, flap_add_one, Icc.coe_zero, mul_eq_zero, sub_eq_zero] at hz
      refine hz.imp (fun h => Subtype.ext h.symm) fun h => ?_
      rw [show s = 0 from Subtype.ext h, h0]
  refine ⟨(e 2).trans ((e 1).trans (e 0)), fun k t => ?_⟩
  change e 0 (e 1 (e 2 (flap k t 0))) = _
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · rw [hfix _ (by decide), hfix _ (by decide), he]
  · rw [hfix _ (by decide), he, hfix _ (by decide)]
  · rw [he, hfix _ (by decide), hfix _ (by decide)]

/-- A point with two coordinates `0` is a corner. -/
theorem exists_eq_one {x : stdSimplex ℝ (Fin 3)} {i j : Fin 3} (hij : i ≠ j) (hi : x i = 0)
    (hj : x j = 0) : ∃ k, x k = 1 := by
  obtain ⟨-, -, -, hs⟩ := stdSimplex_coords x
  obtain ⟨k, hk⟩ := (show ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j by decide) i j hij
  refine ⟨k, ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hk hi hj hs ⊢ <;> linarith

/-- A point of a side other than its ends is a point of no other side. -/
theorem eq_of_flap_eq {l : Fin 3} {t s : I} (h : flap k t 0 = flap l s 0)
    (hc : ¬ ∃ i, flap k t 0 i = 1) : k = l ∧ t = s := by
  obtain rfl : k = l := by
    by_contra hkl
    exact hc (exists_eq_one (fun h => hkl (add_right_cancel h)) (flap_add_two k t 0)
      (h ▸ flap_add_two l s 0))
  exact ⟨rfl, (flap_eq_flap_iff.1 h).2.resolve_left zero_ne_one⟩

/-- The ends of a side are its corners. -/
theorem exists_flap_eq_one_iff {t : I} : (∃ i, flap k t 0 i = 1) ↔ t = 0 ∨ t = 1 := by
  constructor
  · rintro ⟨i, hi⟩
    rcases (show ∀ i k : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 by decide) i k with rfl | rfl | rfl
    · rw [flap_self] at hi
      exact Or.inl (Subtype.ext (by simpa using hi))
    · rw [flap_add_one] at hi
      exact Or.inr (Subtype.ext (by simpa using hi))
    · rw [flap_add_two] at hi
      exact absurd hi zero_ne_one
  · rintro (rfl | rfl)
    · exact ⟨k, by simp [flap_self]⟩
    · exact ⟨k + 1, by simp [flap_add_one]⟩

/-- The mirror image of the triangle that exchanges the corners `0` and `1`. -/
theorem exists_mirror : ∃ e : stdSimplex ℝ (Fin 3) ≃ₜ stdSimplex ℝ (Fin 3),
    (∀ x i, e x i = x (Equiv.swap 0 1 i)) ∧
      ∀ k t, e (flap k t 0) = flap (Equiv.swap 1 2 k) (σ t) 0 := by
  let e : stdSimplex ℝ (Fin 3) → stdSimplex ℝ (Fin 3) := fun x =>
    ⟨fun i => x (Equiv.swap 0 1 i), fun i => x.2.1 _,
      (Equiv.sum_comp (Equiv.swap 0 1) fun i => x i).trans x.2.2⟩
  have he : ∀ x i, e x i = x (Equiv.swap 0 1 i) := fun _ _ => rfl
  have hc : Continuous e := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_apply (Equiv.swap (0 : Fin 3) 1 i)).comp continuous_subtype_val
  have hi : Function.Involutive e := fun x => DFunLike.ext _ _ fun i => by simp [he]
  refine ⟨⟨hi.toPerm, hc, hc⟩, he, fun k t => ?_⟩
  refine DFunLike.ext _ _ fun i => (he _ i).trans ?_
  fin_cases k <;> fin_cases i <;> simp [flap_apply, Equiv.swap_apply_def]

end Surface.SideGluing
