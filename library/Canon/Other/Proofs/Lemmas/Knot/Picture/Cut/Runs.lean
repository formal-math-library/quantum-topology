import Canon.Other.Proofs.Knot.Diagram.PicturePiece
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar

/-!
# Strands between the boundary points of a piece

A strand through a region is determined by either end, and the numbered ends of a piece are
distinct, so the piece is determined by the ends.
-/

noncomputable section

open Set Function

namespace Canon

namespace Link

variable {L : Link} {U : Set (ℝ × ℝ)} {x y y' : EuclideanSpace ℝ (Fin 3)}

/-- A strand through a region is determined by its first end. -/
theorem RunsThrough.unique (h : L.RunsThrough U x y) (h' : L.RunsThrough U x y') : y = y' := by
  obtain ⟨i, s, δ, hδ, hx, hy, -, hend, hin⟩ := h
  obtain ⟨j, s', δ', hδ', hx', hy', -, hend', hin'⟩ := h'
  obtain ⟨rfl, n, rfl⟩ := L.eq_imp i j s s' (hx.trans hx'.symm)
  have hsh : ∀ u, L.shadow i (u + n) = L.shadow i u := fun u => L.shadow_add_int i u n
  have hcu : L.curve i (s + n + δ') = L.curve i (s + δ') := by
    rw [add_right_comm]; exact L.curve_add_int i _ n
  rcases lt_trichotomy δ δ' with h | rfl | h
  · refine absurd ?_ hend
    rw [← hsh]
    exact hin' _ ⟨by linarith, by linarith⟩
  · rw [← hy, ← hy', hcu]
  · refine absurd ?_ hend'
    rw [add_right_comm, hsh]
    exact hin _ ⟨by linarith, by linarith⟩

/-- A strand through a region is determined by its last end. -/
theorem RunsThrough.unique_left {x' : EuclideanSpace ℝ (Fin 3)} (h : L.RunsThrough U x y)
    (h' : L.RunsThrough U x' y) : x = x' := by
  obtain ⟨i, s, δ, hδ, hx, hy, hstart, -, hin⟩ := h
  obtain ⟨j, s', δ', hδ', hx', hy', hstart', -, hin'⟩ := h'
  obtain ⟨rfl, n, hn⟩ := L.eq_imp i j _ _ (hy.trans hy'.symm)
  have hsh : ∀ u, L.shadow i (u + n) = L.shadow i u := fun u => L.shadow_add_int i u n
  rcases lt_trichotomy δ δ' with h | rfl | h
  · refine absurd ?_ hstart
    rw [← hsh]
    exact hin' _ ⟨by linarith, by linarith⟩
  · rw [← hx, ← hx', show s' = s + n by linarith, L.curve_add_int]
  · refine absurd ?_ hstart'
    rw [show s' = s + δ - δ' + n by linarith, hsh]
    exact hin _ ⟨by linarith, by linarith⟩

/-! ### The numbered ends -/

variable {c : ℝ × ℝ} {r : ℝ} {k : ℕ} {e : Fin k → PictureEnd}

lemma IsRimList.sq_add_sq (h : L.IsRimList c r e) (j : Fin k) :
    ((e j).1 0 - c.1) ^ 2 + ((e j).1 1 - c.2) ^ 2 = r ^ 2 := by
  obtain ⟨-, -, θ, -, -, hθ⟩ := h
  have h0 := congrArg Prod.fst (hθ j)
  have h1 := congrArg Prod.snd (hθ j)
  dsimp only at h0 h1
  rw [h0, h1, add_sub_cancel_left, add_sub_cancel_left, mul_pow, mul_pow, ← mul_add,
    Real.cos_sq_add_sin_sq, mul_one]

lemma IsRimList.mem_roundDisc (h : L.IsRimList c r e) (j : Fin k) :
    ((e j).1 0, (e j).1 1) ∈ roundDisc c r :=
  (h.sq_add_sq j).le

lemma IsRimList.notMem_openRoundDisc (h : L.IsRimList c r e) (j : Fin k) :
    ((e j).1 0, (e j).1 1) ∉ openRoundDisc c r :=
  fun hlt => lt_irrefl _ ((h.sq_add_sq j).symm.trans_lt hlt)

/-- No two points of a rim lie over one point of the circle. -/
lemma IsRimList.injective_shadow (h : L.IsRimList c r e) (hr : 0 < r) :
    Injective fun j => ((e j).1 0, (e j).1 1) := by
  obtain ⟨-, -, θ, hmono, hspan, hθ⟩ := h
  intro a b hab
  simp only [hθ, Prod.mk.injEq, add_right_inj, mul_right_inj' hr.ne'] at hab
  refine hmono.injective ?_
  have hangle : (θ a : Real.Angle) = θ b := Real.Angle.cos_sin_inj hab.1 hab.2
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hangle
  have h1 := hspan a b
  have h2 := hspan b a
  have hpi := Real.two_pi_pos
  have hlo : ((-1 : ℤ) : ℝ) < n := by push_cast; nlinarith
  have hhi : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith
  rw [Int.cast_lt] at hlo hhi
  obtain rfl : n = 0 := by omega
  push_cast at hn
  linarith

lemma IsRimList.injective (h : L.IsRimList c r e) (hr : 0 < r) : Injective e :=
  fun a b hab => h.injective_shadow hr (by simp only [hab])

lemma IsSlotList.shadow_eq {P : ℝ × ℝ} (h : L.IsSlotList P e) (j : Fin k) :
    ((e j).1 0, (e j).1 1) = P := by
  obtain ⟨hk, u, w, positive, hu, hw, -, -, -, -, he⟩ := h
  rw [he j]
  generalize Fin.cast hk j = s
  fin_cases s <;> first | exact hw | exact hu

lemma IsSlotList.injective {P : ℝ × ℝ} (h : L.IsSlotList P e) : Injective e := by
  obtain ⟨hk, u, w, positive, -, -, hz, -, -, -, he⟩ := h
  have hne : L.curve w.1 w.2 ≠ L.curve u.1 u.2 := fun h => by simp [h] at hz
  intro a b hab
  rw [he a, he b] at hab
  refine (Fin.cast_injective hk) ?_
  revert hab
  generalize Fin.cast hk a = s
  generalize Fin.cast hk b = t
  fin_cases s <;> fin_cases t <;> cases positive <;> simp [hne, hne.symm]

lemma IsHoleList.shadow_mem : ∀ {H : PictureHole}, L.IsHoleList H e →
    ∀ j, ((e j).1 0, (e j).1 1) ∈ H.carrier
  | .disc _ _, h, j => h.mem_roundDisc j
  | .crossing _, h, j => h.shadow_eq j

variable {d : ℕ} {k : Fin d → ℕ} {l n : ℕ} {R : PictureRegion d}
  {hole : ∀ i, Fin (k i) → PictureEnd} {rim : Fin l → PictureEnd}
  {circle : Fin n → Set (EuclideanSpace ℝ (Fin 3))}
  {arc arc' : ArcCode.Point k l → ArcCode.Point k l}

lemma setsOff_injective (hR : R.IsProper) (hh : ∀ i, L.IsHoleList (R.hole i) (hole i))
    (hrim : L.IsRimList R.centre R.radius rim) : Injective (setsOff hole rim) := by
  have hhole : ∀ i j, ((hole i j).1 0, (hole i j).1 1) ∈ openRoundDisc R.centre R.radius :=
    fun i j => hR.subset i ((hh i).shadow_mem j)
  rintro (⟨i, a⟩ | o) (⟨i', a'⟩ | o') h
  · have hd : i = i' := by
      by_contra hne
      refine Set.disjoint_left.1 (hR.disjoint hne) ((hh i).shadow_mem a) ?_
      have := (hh i').shadow_mem a'
      rwa [show hole i' a' = hole i a from h.symm] at this
    subst hd
    have hinj : Injective (hole i) := by
      have := hh i
      have hpos := hR.hole_radius_pos i
      cases hH : R.hole i with
      | disc c r => rw [hH] at this; exact IsRimList.injective this (hpos c r hH)
      | crossing P => rw [hH] at this; exact IsSlotList.injective this
    exact congrArg (fun b => (Sum.inl ⟨i, b⟩ : ArcCode.Point k l)) (hinj h)
  · refine absurd (hhole i a) ?_
    have heq : (hole i a).1 = (rim o').1 := by
      simpa [setsOff] using congrArg Prod.fst h
    rw [heq]
    exact hrim.notMem_openRoundDisc o'
  · refine absurd (hhole i' a') ?_
    have heq : (hole i' a').1 = (rim o).1 := by
      simpa [setsOff] using (congrArg Prod.fst h).symm
    rw [heq]
    exact hrim.notMem_openRoundDisc o
  · refine congrArg Sum.inr (hrim.injective_shadow hR.radius_pos ?_)
    have := congrArg Prod.fst h
    simp only [setsOff, Sum.elim_inr] at this
    simp only [this]

lemma IsPiece.setsOff_injective (h : L.IsPiece R hole rim circle arc) :
    Injective (setsOff hole rim) :=
  Link.setsOff_injective h.proper h.isHoleList h.isRimList

/-- The ends determine the number of circles of a piece. -/
theorem IsPiece.numCircles_eq {n' : ℕ} {circle' : Fin n' → Set (EuclideanSpace ℝ (Fin 3))}
    (h : L.IsPiece R hole rim circle arc) (h' : L.IsPiece R hole rim circle' arc') : n = n' := by
  have := congrArg Set.ncard (h.range_circle.trans h'.range_circle.symm)
  rwa [← image_univ, ← image_univ, ncard_image_of_injective _ h.circle_injective,
    ncard_image_of_injective _ h'.circle_injective, ncard_univ, ncard_univ, Nat.card_fin,
    Nat.card_fin] at this

end Link

end Canon
