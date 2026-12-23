import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.CircleDrawing
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.CircleEvent
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.SaddleArcs
import Canon.Other.Proofs.Lemmas.Knot.SaddleSplice.Orientation
import Canon.Other.Proofs.Lemmas.Knot.SaddleSplice.Saddle

/-!
# Saddles in handle windows

A handle window of a saddle is a saddle of a movie: the two arcs over the disc before and after
are a splice, as the surface rests and is oriented along the rim.

## Main results

* `LinkCobordism.IsHandleWindow.exists_step_of_saddle`;
* `LinkCobordism.IsHandleWindow.movieBetween_of_saddle`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon.LinkCobordism

open LinkHomology

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {L₀ L₁ K L : Link} {T : LinkCobordism L₀ L₁}

/-- Where a surface rests, slices at two times of rest pass a common point the same way. -/
theorem IsSliceAt.exists_pos_smul_of_resting {O : Set (ℝ × ℝ)} {a b c d : ℝ}
    (hL : T.IsSliceAt c L) (hK : T.IsSliceAt d K) (hab : a < b) (hO : IsOpen O)
    (hrest : ∀ τ ∈ Icc a b, ∀ y : EuclideanSpace ℝ (Fin 3), (y 0, y 1) ∈ O →
      ((y, τ) ∈ T.carrier ↔ (y, a) ∈ T.carrier))
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) {i : Fin L.numComponents} {u : ℝ}
    {k : Fin K.numComponents} {v : ℝ} (hu : L.shadow i u ∈ O)
    (he : K.curve k v = L.curve i u) :
    ∃ r : ℝ, 0 < r ∧ deriv (L.curve i) u = r • deriv (K.curve k) v := by
  have hLf := hL.isPositiveFrame_resting hab hO hrest hc hd i u hu
  have hKf := hK.isPositiveFrame_resting hab hO hrest hd hd k v
    (by simp only [Link.shadow, he]; exact hu)
  rw [he] at hKf
  exact T.exists_pos_smul_of_isPositiveFrame hKf hLf one_pos one_pos

namespace IsHandleWindow

variable {t ε r a b : ℝ} {w : ℝ → ℝ} {h : ℝ × ℝ → ℝ}

/-- The handle window of a saddle is swept out by a saddle. -/
theorem exists_step_of_saddle (hwin : T.IsHandleWindow t ε r 1 (-1) w h) :
    ∃ (D D' : LinkDiagram) (L L' : Link) (V : D.Drawing L) (V' : D'.Drawing L')
      (step : MovieStep D D'), step.degree = -1 ∧ T.IsSliceAt (t - ε) L ∧
        T.IsSliceAt (t + ε) L' ∧ step.IsSweptOut T (t - ε) (t + ε) V V' := by
  have hε := hwin.eps_pos
  have hr₀ := hwin.radius_pos
  have hεr := hwin.eps_le
  have hlt : t - ε < t + ε := by linarith
  have habs : ∀ τ ∈ Icc (t - ε) (t + ε), |τ - t| ≤ ε := fun τ hτ =>
    abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hcI : t - ε ∈ Icc (t - ε) (t + ε) := left_mem_Icc.2 hlt.le
  have hdI : t + ε ∈ Icc (t - ε) (t + ε) := right_mem_Icc.2 hlt.le
  have hgenc := hwin.generic _ (by linarith : t - ε < t).ne (habs _ hcI)
  have hgend := hwin.generic _ (by linarith : t < t + ε).ne' (habs _ hdI)
  obtain ⟨D, L, hL, ⟨V⟩⟩ := T.exists_drawing_of_isGenericOver (hwin.subset hcI) hgenc
  obtain ⟨E, K, hK, ⟨U⟩⟩ := T.exists_drawing_of_isGenericOver (hwin.subset hdI) hgend
  set O : Set (ℝ × ℝ) := {z | r ^ 2 / 2 < z.1 ^ 2 + z.2 ^ 2}
  have hrest : ∀ τ ∈ Icc (t - ε) (t + ε), ∀ y : R3, (y 0, y 1) ∈ O →
      ((y, τ) ∈ T.carrier ↔ (y, t - ε) ∈ T.carrier) := fun τ hτ y hy =>
    hwin.rest τ (habs τ hτ) y (le_of_lt (show r ^ 2 / 2 < _ from hy))
  have hO : IsOpen O := isOpen_lt continuous_const (by fun_prop)
  have hoff : ∀ z : ℝ × ℝ, z ∉ openRoundDisc (0, 0) r → z ∈ O := fun z hz => by
    simp only [openRoundDisc, mem_ofPred_eq, sub_zero, not_lt] at hz
    show r ^ 2 / 2 < z.1 ^ 2 + z.2 ^ 2
    linarith [sq_pos_of_pos hr₀]
  have hdir : ∀ i u k v, L.shadow i u ∉ openRoundDisc (0, 0) r → K.curve k v = L.curve i u →
      ∃ c : ℝ, 0 < c ∧ deriv (L.curve i) u = c • deriv (K.curve k) v :=
    fun i u k v hu he => hL.exists_pos_smul_of_resting hK hlt hO hrest hcI hdI (hoff _ hu) he
  have hdir' : ∀ k v i u, K.shadow k v ∉ openRoundDisc (0, 0) r → L.curve i u = K.curve k v →
      ∃ c : ℝ, 0 < c ∧ deriv (K.curve k) v = c • deriv (L.curve i) u :=
    fun k v i u hu he => hK.exists_pos_smul_of_resting hL hlt hO hrest hdI hcI (hoff _ hu) he
  have hsame : L.image \ cylinderOver (openRoundDisc (0, 0) r) =
      K.image \ cylinderOver (openRoundDisc (0, 0) r) := by
    rw [← hL.1, ← hK.1]
    exact (hwin.slice_diff_eq (habs _ hdI)).symm
  obtain ⟨A, A', hA, hA', hinA, hdA, hiA, hiA'⟩ := hwin.exists_arcs_before hL
  obtain ⟨B, B', hB, hB', hinB, hdB, hiB, hiB'⟩ := hwin.exists_arcs_after hK
  set P := corner ε r h 1 1
  set P' := corner ε r h (-1) 1
  set Q := corner ε r h 1 (-1)
  set Q' := corner ε r h (-1) (-1)
  have hcl : ∀ {M : Link} {p q : R3} {X : Set R3}, M.IsArc p q X → IsClosed X := by
    rintro M p q X ⟨i, s, u, -, -, -, -, rfl, -⟩
    exact (isCompact_Icc.image (M.smooth i).continuous).isClosed
  have hout : ∀ α β : ℝ, α ^ 2 = 1 → β ^ 2 = 1 →
      corner ε r h α β ∉ cylinderOver (openRoundDisc (0, 0) r) := fun α β hα hβ => by
    simp only [cylinderOver, openRoundDisc, corner, mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero, mul_pow, hα, hβ, one_mul]
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)]
    linarith
  have h11 : ∀ x : ℝ, x = 1 ∨ x = -1 → x ^ 2 = 1 := by rintro x (rfl | rfl) <;> norm_num
  -- no arc of one ends where one of the other begins
  have hno : ∀ {p q e : R3} {X X' Y : Set R3}, L.IsArc e p X → L.image ∩
        cylinderOver (roundDisc (0, 0) r) = X ∪ X' → Disjoint X X' → IsClosed X' →
      K.IsArc p q Y → p ∉ cylinderOver (openRoundDisc (0, 0) r) →
      (∀ y ∈ Y, y ∈ cylinderOver (openRoundDisc (0, 0) r) ∨ y = p ∨ y = q) → False :=
    fun hX hin hd hc hY hp hinY => hX.not_isArc_of_finish V hsame hdir hin.le hc
      (fun hm => Set.disjoint_left.1 hd hX.isRun.left_mem.2 hm) hp hinY hY
  have hno' : ∀ {p q e : R3} {X X' Y : Set R3}, K.IsArc e p X → K.image ∩
        cylinderOver (roundDisc (0, 0) r) = X ∪ X' → Disjoint X X' → IsClosed X' →
      L.IsArc p q Y → p ∉ cylinderOver (openRoundDisc (0, 0) r) →
      (∀ y ∈ Y, y ∈ cylinderOver (openRoundDisc (0, 0) r) ∨ y = p ∨ y = q) → False :=
    fun hX hin hd hc hY hp hinY => hX.not_isArc_of_finish U hsame.symm hdir' hin.le hc
      (fun hm => Set.disjoint_left.1 hd hX.isRun.left_mem.2 hm) hp hinY hY
  have key : ∀ e₁ x₁ e₂ x₂ A₁ A₂ B₁ B₂,
      Link.IsSplice L K (0, 0) r e₁ x₁ e₂ x₂ A₁ A₂ B₁ B₂ →
      ∃ (D D' : LinkDiagram) (L L' : Link) (V : D.Drawing L) (V' : D'.Drawing L')
        (step : MovieStep D D'), step.degree = -1 ∧ T.IsSliceAt (t - ε) L ∧
          T.IsSliceAt (t + ε) L' ∧ step.IsSweptOut T (t - ε) (t + ε) V V' := by
    intro e₁ x₁ e₂ x₂ A₁ A₂ B₁ B₂ hS
    obtain ⟨band, W, hcr, hag, hold, hnew⟩ := hS.exists_saddle (hK.isGeneric hgend) V
    exact ⟨_, _, L, K, V, W, MovieStep.saddle D band, rfl, hL, hK,
      (show T.IsSaddlePiece _ _ band V W from
        ⟨⟨hL, hK⟩, (0, 0), r,
          hwin.isHandlePiece one_ne_zero (neg_ne_zero.2 one_ne_zero) L
            (congrArg (· \ _) hL.1.symm),
          hcr, hag, hold, hnew, fun _ => hwin.not_isLocalExtrOn⟩)⟩
  have oP : P ∉ cylinderOver (openRoundDisc (0, 0) r) :=
    hout _ _ (h11 _ (.inl rfl)) (h11 _ (.inl rfl))
  have oP' : P' ∉ cylinderOver (openRoundDisc (0, 0) r) :=
    hout _ _ (h11 _ (.inr rfl)) (h11 _ (.inl rfl))
  have oQ : Q ∉ cylinderOver (openRoundDisc (0, 0) r) :=
    hout _ _ (h11 _ (.inl rfl)) (h11 _ (.inr rfl))
  have oQ' : Q' ∉ cylinderOver (openRoundDisc (0, 0) r) :=
    hout _ _ (h11 _ (.inr rfl)) (h11 _ (.inr rfl))
  have hinA' := hinA.trans (union_comm A A')
  have hinB' := hinB.trans (union_comm B B')
  rcases hA with hA | hA
  · -- the upper arc runs to the right
    rcases hB with hB | hB
    swap
    · exact (hno hA hinA hdA (hA'.elim hcl hcl) hB oP
        fun y hy => (hiB y hy).imp_right Or.symm).elim
    rcases hB' with hB' | hB'
    · exact (hno' hB' hinB' hdB.symm (hcl hB) hA oP' hiA).elim
    rcases hA' with hA' | hA'
    · exact (hno hA' hinA' hdA.symm (hcl hA) hB oQ hiB).elim
    exact key P' P Q Q' A A' B' B ⟨hsame, hdir, hA, hA', hB', hB, hinA,
      hinB', hdA, hdB.symm, hiA, fun y hy => (hiA' y hy).imp_right Or.symm,
      fun y hy => (hiB' y hy).imp_right Or.symm, hiB, ⟨oP', oQ⟩, ⟨oP, oQ'⟩⟩
  · -- the upper arc runs to the left
    rcases hB with hB | hB
    · exact (hno' hB hinB hdB (hB'.elim hcl hcl) hA oP
        fun y hy => (hiA y hy).imp_right Or.symm).elim
    rcases hB' with hB' | hB'
    swap
    · exact (hno hA hinA hdA (hA'.elim hcl hcl) hB' oP'
        fun y hy => (hiB' y hy).imp_right Or.symm).elim
    rcases hA' with hA' | hA'
    swap
    · exact (hno hA' hinA' hdA.symm (hcl hA) hB' oQ' hiB').elim
    exact key P P' Q' Q A A' B B' ⟨hsame, hdir, hA, hA', hB, hB', hinA,
      hinB, hdA, hdB, fun y hy => (hiA y hy).imp_right Or.symm, hiA',
      fun y hy => (hiB y hy).imp_right Or.symm, hiB', ⟨oP, oQ'⟩, ⟨oP', oQ⟩⟩

/-- The handle window of a saddle joins the stretches on its two sides by a saddle. -/
theorem movieBetween_of_saddle (hwin : T.IsHandleWindow t ε r 1 (-1) w h)
    (hl : T.MovieBetween a (t - ε)) (hr : T.MovieBetween (t + ε) b) : T.MovieBetween a b :=
  let ⟨_, _, _, _, _, _, step, _, hL, hL', hstep⟩ := hwin.exists_step_of_saddle
  MovieBetween.of_step hl hr (by linarith [hwin.eps_pos]) hL hL' step hstep

end IsHandleWindow

end Canon.LinkCobordism
