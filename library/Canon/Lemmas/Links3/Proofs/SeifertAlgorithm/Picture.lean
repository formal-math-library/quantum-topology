/-
The pictures behind Seifert's algorithm in the proofs are official Seifert states.
-/
import Canon.Lemmas.Knot.SeifertAlgorithm.Planar
import Canon.Lemmas.Links3.SeifertAlgorithm.SmoothingArcs

/-!
# The pictures behind Seifert's algorithm

A picture in the proofs consists of closed chains of arcs of the plane, the Seifert circles, and of
an affine window for each crossing.  A valid picture belongs to a knot, made up of the circles off
the windows and of two crossing strands in each window.

## Main results

* `Published3.Links.SeifertPicture.isSeifertPicture`: the circles and windows of a valid picture are
  an official Seifert state of every diagram of its knot that runs upwards in the windows.
* `Published3.Links.SeifertPicture.exists_isValid_iff`: the official Seifert states that come from a
  valid picture are those with affine windows, smooth circles and the arcs of the model.
* `Published3.Links.SeifertPicture.exists_isSeifertPicture`: the picture that the proofs read off
  from a positive diagram is an official Seifert state of this diagram.
-/

open Set Diagram Knot.SeifertAlgorithm

namespace Published3.Links.SeifertPicture

variable {n : ℕ} {ι κ : Type*} {S : SeifertPicture ι κ} {M : BandModel} {P : PlaneDiagram n}

/-- The images under a window, with the points of its square written as pairs. -/
theorem image_win (c : κ) (T : Set (ℝ × ℝ)) :
    (fun q : ℝ × ℝ => S.win c !₂[q.1, q.2]) '' T = S.win c '' {p | (p 0, p 1) ∈ T} := by
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, hq, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨_, hp, congrArg (S.win c) ?_⟩
    ext i
    fin_cases i <;> rfl

/-- The square of the windows, with its points written as pairs. -/
theorem mem_square_iff {p : E2} : (p 0, p 1) ∈ PlaneDiagram.square ↔ p ∈ square := by
  simp only [PlaneDiagram.square, square, mem_ofPred_eq, mem_prod, mem_Icc, abs_le]

/-- The windows, with the points of the square written as pairs. -/
theorem image_win_square (c : κ) :
    (fun q : ℝ × ℝ => S.win c !₂[q.1, q.2]) '' PlaneDiagram.square = S.win c '' square := by
  rw [image_win]
  exact congrArg _ (Set.ext fun _ => mem_square_iff)

/-- The projection of the knot of a picture: the circles off the middle parts of the windows, and
the diagonals of the middle parts. -/
theorem mem_vertProj_image_edge {p : E2} : p ∈ vertProj '' S.edge M ↔
    (p ∈ ⋃ j, S.circle j) ∧ (p ∉ ⋃ c, S.win c '' zone) ∨
      ∃ c, p ∈ S.win c '' {q | |q 0| = |q 1| ∧ |q 1| ≤ 3 / 4} := by
  have h2 : ∀ a b z : ℝ, vertProj (!₂[a, b, z] : E3) = !₂[a, b] := fun a b z => by
    ext i
    fin_cases i <;> rfl
  constructor
  · rintro ⟨q, ⟨-, hq⟩ | hq, rfl⟩
    · exact Or.inl hq
    · obtain ⟨c, _, ⟨y, hy, rfl | rfl⟩, rfl⟩ := mem_iUnion.1 hq
      · exact Or.inr ⟨c, !₂[y, y], ⟨rfl, hy⟩, by rw [S.vertProj_win3, h2]⟩
      · exact Or.inr ⟨c, !₂[-y, y], ⟨abs_neg y, hy⟩, by rw [S.vertProj_win3, h2]⟩
  · rintro (hp | ⟨c, q, ⟨hq, hq'⟩, rfl⟩)
    · exact ⟨lift p 0, Or.inl ⟨rfl, by rwa [vertProj_lift]⟩, vertProj_lift p 0⟩
    · have hq2 : ∀ a, a = q 0 → !₂[a, q 1] = q := by
        rintro _ rfl
        ext i
        fin_cases i <;> rfl
      rcases abs_eq_abs.1 hq with h | h
      · exact ⟨S.win3 c !₂[q 1, q 1, M.ζo (q 1)],
          Or.inr (mem_iUnion.2 ⟨c, _, ⟨q 1, hq', Or.inl rfl⟩, rfl⟩),
          by rw [S.vertProj_win3, h2, hq2 _ h.symm]⟩
      · exact ⟨S.win3 c !₂[-q 1, q 1, M.ζu (q 1)],
          Or.inr (mem_iUnion.2 ⟨c, _, ⟨q 1, hq', Or.inr rfl⟩, rfl⟩),
          by rw [S.vertProj_win3, h2, hq2 _ h.symm]⟩

/-- Off the windows the projection of the knot of a picture consists of the circles. -/
theorem mem_vertProj_image_edge_iff {z : E2} (hz : z ∉ ⋃ c, S.win c '' square) :
    z ∈ vertProj '' S.edge M ↔ z ∈ ⋃ j, S.circle j := by
  have hsub : ∀ {q : E2}, |q 0| ≤ 1 → |q 1| ≤ 3 / 4 → q ∈ square := fun h0 h1 =>
    ⟨h0, h1.trans (by norm_num)⟩
  rw [mem_vertProj_image_edge]
  constructor
  · rintro (h | ⟨c, q, ⟨hq, hq'⟩, rfl⟩)
    · exact h.1
    · exact (hz (mem_iUnion.2
        ⟨c, q, hsub (hq.trans_le (hq'.trans (by norm_num))) hq', rfl⟩)).elim
  · refine fun h => Or.inl ⟨h, fun h' => hz ?_⟩
    obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 h'
    exact mem_iUnion.2 ⟨c, q, hsub hq.1 hq.2.le, rfl⟩

/-- A point of a window square outside its middle part lies in the middle part of no window. -/
theorem win_notMem_zone (hS : S.IsValid M) {c : κ} {p : E2} (hp : p ∈ square) (h : 3 / 4 ≤ |p 1|) :
    S.win c p ∉ ⋃ c, S.win c '' zone := by
  rintro hz
  obtain ⟨c', q, hq, e⟩ := mem_iUnion.1 hz
  have hq' : q ∈ square := ⟨hq.1, hq.2.le.trans (by norm_num)⟩
  obtain rfl : c' = c := by
    by_contra hne
    exact disjoint_left.1 (hS.win_disjoint hne) ⟨q, hq', e⟩ ⟨p, hp, rfl⟩
  rw [S.win_injective c' e] at hq
  exact absurd hq.2 (not_lt.2 h)

/-- Inside a window the projection of the knot of a picture consists of the two diagonals. -/
theorem vertProj_image_edge_inter (hS : S.IsValid M) (c : κ) :
    vertProj '' S.edge M ∩ S.win c '' square = S.win c '' {p ∈ square | |p 0| = |p 1|} := by
  ext z
  constructor
  · rintro ⟨hz, p, hp, rfl⟩
    refine ⟨p, ⟨hp, ?_⟩, rfl⟩
    rcases mem_vertProj_image_edge.1 hz with ⟨h1, h2⟩ | ⟨c', q, ⟨hq, hq'⟩, e⟩
    · obtain ⟨q, ⟨hq, -⟩, e⟩ := (hS.inter_win c).subset ⟨h1, p, hp, rfl⟩
      rw [S.win_injective c e] at hq
      have h3 : 3 / 4 ≤ |p 1| := by
        by_contra h
        exact h2 (mem_iUnion.2 ⟨c, p, ⟨hp.1, not_le.1 h⟩, rfl⟩)
      exact hq.trans (M.ρ_eq _ (by linarith))
    · have hq2 : q ∈ square := ⟨hq.trans_le (hq'.trans (by norm_num)), hq'.trans (by norm_num)⟩
      obtain rfl : c' = c := by
        by_contra hne
        exact disjoint_left.1 (hS.win_disjoint hne) ⟨q, hq2, e⟩ ⟨p, hp, rfl⟩
      rwa [S.win_injective c' e] at hq
  · rintro ⟨p, ⟨hp, h⟩, rfl⟩
    refine ⟨mem_vertProj_image_edge.2 ?_, p, hp, rfl⟩
    rcases le_total |p 1| (3 / 4) with h1 | h1
    · exact Or.inr ⟨c, p, ⟨h, h1⟩, rfl⟩
    · exact Or.inl ⟨((hS.inter_win c).superset
        ⟨p, ⟨h.trans (M.ρ_eq _ (by linarith)).symm, hp⟩, rfl⟩).1, win_notMem_zone hS hp h1⟩

/-- **The Seifert pictures agree.**  Let a plane diagram be the projection of the knot of a valid
picture, and let its curves run upwards along the two diagonals of each window.  Then the circles
and the windows of the picture are an official Seifert state of the diagram. -/
theorem isSeifertPicture (hS : S.IsValid M) (hP : ⋃ i, range (P i) = vertProj '' S.edge M)
    (hup : ∀ c, ∃ (i j : Fin n) (σ τ : ℝ → ℝ),
      StrictMonoOn σ (Icc (-1) 1) ∧ StrictMonoOn τ (Icc (-1) 1) ∧
        ContinuousOn σ (Icc (-1) 1) ∧ ContinuousOn τ (Icc (-1) 1) ∧
        ∀ y ∈ Icc (-1 : ℝ) 1, P i (σ y) = S.win c !₂[y, y] ∧ P j (τ y) = S.win c !₂[-y, y])
    {x : P.crossings → κ} (hx : ∀ p, S.center (x p) = p) :
    IsSeifertState P (fun p q => S.win (x p) !₂[q.1, q.2]) S.circle := by
  have hwin0 : ∀ c, S.win c !₂[0, 0] = S.center c := fun c => by
    have h0 : (!₂[0, 0] : E2) = 0 := by
      ext i
      fin_cases i <;> rfl
    rw [SeifertPicture.win, h0, map_zero, add_zero]
  have hcont : ∀ c, Continuous fun q : ℝ × ℝ => S.win c !₂[q.1, q.2] := fun c => by
    unfold SeifertPicture.win
    fun_prop
  have hinj : ∀ c, Function.Injective fun q : ℝ × ℝ => S.win c !₂[q.1, q.2] := fun c q q' h => by
    have h1 := S.win_injective c h
    exact Prod.ext (congrFun (congrArg WithLp.ofLp h1) 0) (congrFun (congrArg WithLp.ofLp h1) 1)
  have hxinj : Function.Injective x := fun p q h => Subtype.ext (by rw [← hx p, ← hx q, h])
  -- every window belongs to a crossing of the diagram
  have hxsurj : Function.Surjective x := fun c => by
    obtain ⟨i, j, σ, τ, hσ, hτ, cσ, cτ, h⟩ := hup c
    have h0 := h 0 (by norm_num)
    rw [neg_zero, hwin0] at h0
    refine ⟨⟨S.center c, i, j, σ 0, τ 0, h0.1, h0.2,
      Window.not_sameParam (hinj c).injOn hσ hτ cσ cτ h⟩, ?_⟩
    by_contra hne
    have h1 : ∀ c, S.center c ∈ S.win c '' square := fun c =>
      ⟨_, ⟨by norm_num, by norm_num⟩, hwin0 c⟩
    exact disjoint_left.1 (hS.win_disjoint hne) (h1 _) ((hx _).symm ▸ h1 c)
  have hU : ⋃ p, (fun q : ℝ × ℝ => S.win (x p) !₂[q.1, q.2]) '' PlaneDiagram.square =
      ⋃ c, S.win c '' square := by
    simp only [image_win_square]
    exact hxsurj.iUnion_comp fun c => S.win c '' square
  refine ⟨fun p => ⟨1, (hcont _).continuousOn, (hinj _).injOn, (hwin0 _).trans (hx p), ?_,
    hup (x p), continuousOn_const, rfl, rfl, fun y hy => ⟨abs_lt.2 hy, le_rfl⟩⟩,
    fun p q hpq => ?_, fun i => ?_, hS.disjoint, ?_,
    fun p => ⟨⟨fun y => ⟨min (M.ρ y) 1, lt_min (M.ρ_pos y) one_pos, min_le_right _ _⟩,
      (M.contDiff_ρ.continuous.min continuous_const).subtype_mk _⟩, ?_⟩⟩
  · rw [hP, image_win_square, vertProj_image_edge_inter hS, image_win]
    exact congrArg _ (Set.ext fun _ => and_congr_left' mem_square_iff.symm)
  · simp only [image_win_square]
    exact hS.win_disjoint (hxinj.ne hpq)
  · obtain ⟨γ, h1, h2, h3, -⟩ := (hS.isClosedChain i).exists_circle
    exact ⟨γ, h1, h2, h3⟩
  · rw [hU, hP]
    exact Set.ext fun z => and_congr_left fun hz => (mem_vertProj_image_edge_iff hz).symm
  · rw [image_win_square, hS.inter_win, image_win]
    refine congrArg _ (Set.ext fun q => ?_)
    have key : q ∈ square → min (M.ρ (q 1)) 1 = M.ρ (q 1) := fun hq => min_eq_left <| by
      rcases le_total |q 1| (3 / 4) with h | h
      · exact (M.ρ_le _ h).trans (by norm_num)
      · exact (M.ρ_eq _ (by linarith)).trans_le hq.2
    constructor
    · exact fun h => ⟨mem_square_iff.2 h.2, h.1.trans (key h.2).symm⟩
    · exact fun h => ⟨h.2.trans (key (mem_square_iff.1 h.1)), mem_square_iff.1 h.1⟩

/-- **The official Seifert states among the valid pictures.**  Let a plane diagram run upwards along
the two diagonals of each window `φ x`.  The windows and the sets `C i` are those of a valid picture
of a knot with this projection exactly when they are an official Seifert state of the diagram, the
windows are affine, the circles are smooth, and the arcs of the smoothings are those of the
model. -/
theorem exists_isValid_iff {φ : P.crossings → ℝ × ℝ → E2} {C : ι → Set E2}
    (hup : ∀ x, ∃ (i j : Fin n) (σ τ : ℝ → ℝ),
      StrictMonoOn σ (Icc (-1) 1) ∧ StrictMonoOn τ (Icc (-1) 1) ∧
        ContinuousOn σ (Icc (-1) 1) ∧ ContinuousOn τ (Icc (-1) 1) ∧
        ∀ y ∈ Icc (-1 : ℝ) 1, P i (σ y) = φ x (y, y) ∧ P j (τ y) = φ x (-y, y)) :
    (∃ S : SeifertPicture ι P.crossings, S.IsValid M ∧ ⋃ i, range (P i) = vertProj '' S.edge M ∧
        (∀ x, S.center x = x) ∧ (∀ x q, S.win x !₂[q.1, q.2] = φ x q) ∧ ∀ i, S.circle i = C i) ↔
      IsSeifertState P φ C ∧
        (∀ x, ∃ F : E2 ≃L[ℝ] E2, ∀ q, φ x q = x + F !₂[q.1, q.2]) ∧
        (∀ i, ∀ p ∈ C i, IsPlaneCurveAt (C i) p) ∧
        ∀ x, (⋃ i, C i) ∩ φ x '' PlaneDiagram.square =
          φ x '' {p ∈ PlaneDiagram.square | |p.1| = M.ρ p.2} := by
  constructor
  · rintro ⟨S, hS, hP, hx, hφ, hC⟩
    obtain rfl : S.circle = C := funext hC
    obtain rfl : (fun x q => S.win x !₂[q.1, q.2]) = φ := funext fun x => funext (hφ x)
    refine ⟨isSeifertPicture hS hP hup hx, fun x => ⟨S.frame x, fun q => by rw [← hx x]; rfl⟩,
      hS.isPlaneCurveAt, fun x => ?_⟩
    rw [image_win_square, hS.inter_win, image_win]
    exact congrArg _ (Set.ext fun q => and_comm.trans (and_congr_left' mem_square_iff.symm))
  · rintro ⟨h, hφ, hC, hin⟩
    obtain ⟨B⟩ := h.nonempty_branches
    choose F hF using hφ
    let S₀ : SeifertPicture ι P.crossings := ⟨(↑), F, fun _ => []⟩
    let w : P.crossings × Bool → C(unitInterval, E2) := fun q =>
      bif q.2 then S₀.winArc q.1 (leftArc M.ρ M.contDiff_ρ.continuous)
      else S₀.winArc q.1 (rightArc M.ρ M.contDiff_ρ.continuous)
    have hw : ∀ q s, w q s = φ q.1 (smoothing M q.2 (yParam s)) := by
      rintro ⟨x, _ | _⟩ s
      exacts [(hF x (smoothing M false (yParam s))).symm,
        (hF x (smoothing M true (yParam s))).symm]
    obtain ⟨l, hl, hl'⟩ := B.exists_isClosedChain M h.2.2.1 h.2.2.2.2.1 hin w hw
    let S : SeifertPicture ι P.crossings := ⟨(↑), F, l⟩
    have hSφ : ∀ x q, S.win x !₂[q.1, q.2] = φ x q := fun x q => (hF x q).symm
    have hSC : ∀ i, S.circle i = C i := fun i => (hl i).2
    have hφS : ∀ x, φ x = fun q => S.win x !₂[q.1, q.2] := fun x => funext fun q => (hSφ x q).symm
    have hSq : ∀ x, S.win x '' square = φ x '' PlaneDiagram.square := fun x => by
      rw [hφS, image_win_square]
    have hS : S.IsValid M := by
      refine ⟨fun i => (hl i).1, fun i p hp => ?_, fun i j hij => ?_, fun x y hxy => ?_,
        fun x => ?_, fun x => hl' (x, true), fun x => hl' (x, false), fun i => ?_⟩
      · rw [hSC] at hp ⊢
        exact hC i p hp
      · simp only [hSC]
        exact h.2.2.2.1 hij
      · simp only [hSq]
        exact h.2.1 hxy
      · simp only [hSC]
        rw [hSq, hin, hφS, image_win]
        exact congrArg _ (Set.ext fun q => (and_congr_left' mem_square_iff).trans and_comm)
      · obtain ⟨γ, hγ, hγi, hγC⟩ := h.2.2.1 i
        obtain ⟨z, hz⟩ := B.exists_notMem M hγ hγi (fun x p hp hp' => by
          obtain ⟨q, hq, e⟩ := (hin x).subset ⟨mem_iUnion.2 ⟨i, hγC ▸ hp'⟩, p, hp, rfl⟩
          exact B.injOn x hq.1 hp e ▸ hq.2) w hw
        refine ⟨γ z, by rw [hSC, ← hγC]; exact mem_range_self z, fun hm => ?_⟩
        obtain ⟨x, q, hq, e⟩ := mem_iUnion.1 hm
        refine hz x (q 0, q 1) (mem_square_iff.2 ⟨hq.1, hq.2.le.trans (by norm_num)⟩) hq.2 ?_
        rw [← hSφ, ← e]
        congr 1
        ext i
        fin_cases i <;> rfl
    have hoff := h.2.2.2.2.1
    simp only [← hSq, ← hSC] at hoff
    refine ⟨S, hS, Set.ext fun z => ?_, fun _ => rfl, hSφ, hSC⟩
    by_cases hz : z ∈ ⋃ x, S.win x '' square
    · obtain ⟨x, hx⟩ := mem_iUnion.1 hz
      have e : (⋃ i, range (P i)) ∩ S.win x '' square =
          vertProj '' S.edge M ∩ S.win x '' square := by
        rw [vertProj_image_edge_inter hS, hSq, B.inter, hφS, image_win]
        exact congrArg _ (Set.ext fun q => and_congr_left' mem_square_iff)
      exact ⟨fun h => (e.subset ⟨h, hx⟩).1, fun h => (e.superset ⟨h, hx⟩).1⟩
    · rw [mem_vertProj_image_edge_iff hz]
      exact ⟨fun h => (hoff.superset ⟨h, hz⟩).1, fun h => (hoff.subset ⟨h, hz⟩).1⟩

/-- **The picture of a positive diagram.**  The picture that the proofs read off from a positive
diagram of a knot, laid out with straight crossings, is an official Seifert state of the
diagram. -/
theorem exists_isSeifertPicture {C : PD} {o : C.Orientation} {D : PlaneDiagram 1}
    {par step : C.Dart → ℝ} {l : ℝ} (h : IsLayout o D par step l) (M : BandModel) :
    ∃ x : D.crossings → C.Crossing, (∀ p, (layoutPicture o D par step l M).center (x p) = p) ∧
      IsSeifertState D (fun p q => (layoutPicture o D par step l M).win (x p) !₂[q.1, q.2])
        (layoutPicture o D par step l M).circle := by
  have hx : ∀ p : D.crossings, ∃ c, (layoutPicture o D par step l M).center c = p := fun p => by
    obtain ⟨c, -, hc⟩ := h.isMarking.bijOn.surjOn p.2
    exact ⟨c, (h.apply_par (c, 0)).symm.trans hc⟩
  choose x hx using hx
  refine ⟨x, hx, isSeifertPicture (h.isValid M) ?_ (fun c => ?_) hx⟩
  · obtain ⟨L, hL, hc⟩ := h.exists_link M
    rw [← h.iUnion_circle_diff M] at hc
    rw [show (layoutPicture o D par step l M).edge M = L.carrier from hc.symm, Knot.Link.carrier,
      image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [← range_comp]
    exact congrArg range (funext (hL.1 i))
  · have hl := h.l_pos
    have hy : ∀ y ∈ Icc (-1 : ℝ) 1, |y * l| ≤ l := fun y hy => by
      rw [abs_mul, abs_of_pos hl]
      exact mul_le_of_le_one_left hl.le (abs_le.2 hy)
    have hm : ∀ a, StrictMono fun y => a + y * l := fun a y z hyz => by
      simpa using mul_lt_mul_of_pos_right hyz hl
    refine ⟨0, 0, fun y => par (overOut o c) + y * l, fun y => par (underOut o c) + y * l,
      (hm _).strictMonoOn _, (hm _).strictMonoOn _, by fun_prop, by fun_prop, fun y h' => ?_⟩
    have h1 := h.apply_add_of_isOver (isOver_overOut o c) (hy y h')
    have h2 := h.apply_add_of_not_isOver (isOver_underOut o c) (hy y h')
    rw [mul_div_cancel_right₀ _ hl.ne', overOut_fst] at h1
    rw [mul_div_cancel_right₀ _ hl.ne', underOut_fst] at h2
    exact ⟨h1, h2⟩

end Published3.Links.SeifertPicture
