/-
Plane isotopies of pictures by interpolating the corner data.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Basic
import Canon.Lemmas.LowDimensionalTopology.Moves.EventCount
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Diagram.PlaneProjectionEq

/-!
# Isotopies of pictures

Two pictures whose corner data can be joined by linear interpolation through loose data, the
levels keeping their order at every crossing, are plane isotopic.  This is the case when every
pair of segments keeps its order or stays apart in the other coordinate: lines may be moved past
lines of segments that are apart from theirs.

* `LowDimensionalTopology.GridPicture.lerp`: linear interpolation of sequences.
* `LowDimensionalTopology.GridPicture.IsDeformable`: every pair of segments keeps its order or stays apart.
* `LowDimensionalTopology.GridPicture.planeIsotopic_of_lerp`: interpolable pictures are plane isotopic.
* `LowDimensionalTopology.GridPicture.planeIsotopic_of_isDeformable`: deformable data have isotopic pictures.
* `LowDimensionalTopology.GridPicture.IsPicture.planeIsotopic`: the pictures of given data and levels are
  plane isotopic.
-/

open Real Set Grid.RoundStair

open scoped ContDiff Manifold Real

namespace LowDimensionalTopology.GridPicture

variable {n : ℕ} {K c : ℝ} {a b lev a' b' lev' : ℤ → ℝ} {D D' : Diagram.PlaneDiagram 1}

/-- The interpolation of two sequences. -/
def lerp (a a' : ℤ → ℝ) (u : ℝ) (q : ℤ) : ℝ := (1 - u) * a q + u * a' q

theorem lerp_zero (a a' : ℤ → ℝ) : lerp a a' 0 = a := funext fun q => by simp [lerp]

theorem lerp_one (a a' : ℤ → ℝ) : lerp a a' 1 = a' := funext fun q => by simp [lerp]

theorem lerp_self (a : ℤ → ℝ) (u : ℝ) : lerp a a u = a := funext fun q => by simp only [lerp]; ring

/-- The staircase is affine in the sequence. -/
theorem stair_lerp (a a' : ℤ → ℝ) (u τ : ℝ) :
    stair (lerp a a' u) τ = (1 - u) * stair a τ + u * stair a' τ := by
  simp only [stair, lerp]; ring

/-- A smaller rounding is small enough. -/
theorem isSmall_of_le {c' : ℝ} (hK : 0 ≤ K) (hc : IsSmall K c) (h0 : 0 ≤ c') (h : c' ≤ c) :
    IsSmall K c' :=
  ⟨h0, h.trans hc.2.1, lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (smoothTransition_mono (by linarith) (by linarith [hc.2.1])) hK) hc.2.2⟩

/-- The bound of the steps is positive. -/
theorem IsLoose.bound_pos (h : IsLoose n K a b) : 0 < K :=
  one_pos.trans_le ((h.step_fst 0).1.trans (h.step_fst 0).2)

/-- **Interpolable data with interpolable roundings have plane isotopic pictures.** -/
theorem planeIsotopic_of_lerp_rounding {c' : ℝ} (hn : 0 < n)
    (hc : 0 < c) (hc' : 0 < c') (hsm : IsSmall K c) (hsm' : IsSmall K c')
    (hf : ∀ u ∈ Icc (0 : ℝ) 1, IsLoose n K (lerp a a' u) (lerp b b' u) ∧
      IsLevels n (lerp a a' u) (lerp b b' u) (lerp lev lev' u))
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : ∀ s, L 0 s = !₂[curve n a b c s 0, curve n a b c s 1, level lev c (s / (π / n))])
    (hL' : ∀ s, L' 0 s =
      !₂[curve n a' b' c' s 0, curve n a' b' c' s 1, level lev' c' (s / (π / n))])
    (hD : D.IsProjectionOf L) (hD' : D'.IsProjectionOf L') : D.PlaneIsotopic D' := by
  let w : ℝ → ℝ := smoothTransition
  let r : ℝ → ℝ := fun u => c + w u * (c' - c)
  have hw : ∀ u, w u ∈ Icc (0 : ℝ) 1 :=
    fun u => ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have hK : 0 < K := (hf 0 (left_mem_Icc.2 zero_le_one)).1.bound_pos
  have hr : ∀ u, IsSmall K (r u) ∧ 0 < r u := by
    intro u
    obtain ⟨w0, w1⟩ := hw u
    have hpos : 0 < r u := by
      rcases le_total c c' with g | g <;> simp only [r] <;> nlinarith
    refine ⟨?_, hpos⟩
    rcases le_total c c' with g | g
    · exact isSmall_of_le hK.le hsm' hpos.le (by simp only [r]; nlinarith)
    · exact isSmall_of_le hK.le hsm hpos.le (by simp only [r]; nlinarith)
  choose F hF using fun u =>
    exists_link (hf _ (hw u)).1 (hf _ (hw u)).2 hn (hr u).1 (hr u).2
  have hgen : ∀ u, Reidemeister.IsGeneric (2 * π) fun i t => Diagram.vertProj (F u i t) := by
    intro u
    simpa only [vertProj_eq_curve (hF u)] using
      isGeneric_curve (hf _ (hw u)).1 hn (hr u).1 (hr u).2
  choose E hE using fun u => Diagram.exists_isProjectionOf_of_isGeneric (F u) (hgen u)
  have hsmooth : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 i x.2 := by
    intro i
    rw [Subsingleton.elim i 0]
    simp only [hF]
    have hw' : ContDiff ℝ ∞ fun x : ℝ × ℝ => w x.1 := smoothTransition.contDiff.comp contDiff_fst
    have hr' : ContDiff ℝ ∞ fun x : ℝ × ℝ => r x.1 :=
      contDiff_const.add (hw'.mul contDiff_const)
    have ht : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.2 / (π / n) := contDiff_snd.div_const _
    have gs : ∀ (f : ℤ → ℝ) {T : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ T →
        ContDiff ℝ ∞ fun x : ℝ × ℝ => stair f (shift (r x.1) (T x)) :=
      fun f _ hT => (contDiff_stair f).comp (contDiff_shift.comp (hr'.prodMk hT))
    have gl : ∀ (f g : ℤ → ℝ) {T : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ T →
        ContDiff ℝ ∞ fun x : ℝ × ℝ => stair (lerp f g (w x.1)) (shift (r x.1) (T x)) := by
      intro f g T hT
      simp only [stair_lerp]
      exact ((contDiff_const.sub hw').mul (gs f hT)).add (hw'.mul (gs g hT))
    have hwt : ContDiff ℝ ∞ fun x : ℝ × ℝ => weight (r x.1) (x.2 / (π / n)) :=
      smoothTransition.contDiff.comp (contDiff_const.add
        ((contDiff_sin.comp (contDiff_const.mul ht)).div
          (contDiff_const.mul (contDiff_sin.comp (contDiff_const.mul hr')))
          fun x => (mul_pos two_pos (sin_pi_mul_pos (hr x.1).1 (hr x.1).2)).ne'))
    rw [contDiff_euclidean]
    intro j
    fin_cases j
    · exact gl a a' ht
    · exact gl b b' (ht.add contDiff_const)
    · have e1 : ∀ u, (fun q => lerp lev lev' u (2 * q)) =
          lerp (fun q => lev (2 * q)) (fun q => lev' (2 * q)) u := fun u => rfl
      have e2 : ∀ u, (fun q => lerp lev lev' u (2 * q - 1)) =
          lerp (fun q => lev (2 * q - 1)) (fun q => lev' (2 * q - 1)) u := fun u => rfl
      show ContDiff ℝ ∞ fun x : ℝ × ℝ =>
        level (lerp lev lev' (w x.1)) (r x.1) (x.2 / (π / n))
      simp only [level, e1, e2]
      exact (hwt.mul (gl _ _ ht)).add
        ((contDiff_const.sub hwt).mul (gl _ _ (ht.add contDiff_const)))
  have key := Diagram.numberedIsotopic_of_family F hsmooth zero_le_one E fun u _ => hE u
  have h0 : F 0 = L := Knot.Link.ext fun j t => by
    rw [Subsingleton.elim j 0, hF, hL]
    simp [w, r, smoothTransition.zero, lerp_zero]
  have h1 : F 1 = L' := Knot.Link.ext fun j t => by
    rw [Subsingleton.elim j 0, hF, hL']
    simp [w, r, smoothTransition.one, lerp_one]
  have hE0 : (E 0).IsProjectionOf L := h0 ▸ hE 0
  have hE1 : (E 1).IsProjectionOf L' := h1 ▸ hE 1
  rw [hE0.diagram_eq hD, hE1.diagram_eq hD'] at key
  exact Diagram.PlaneDiagram.NumberedIsotopic.planeIsotopic key

/-- **Pictures of given data and levels are plane isotopic.** -/
theorem IsPicture.planeIsotopic (hD : IsPicture n a b lev D) (hD' : IsPicture n a b lev D') :
    D.PlaneIsotopic D' := by
  obtain ⟨K₁, c₁, L₁, hn, hc₁, hs₁, h₁, hl, hL₁, hp₁⟩ := hD
  obtain ⟨K₂, c₂, L₂, -, hc₂, hs₂, h₂, -, hL₂, hp₂⟩ := hD'
  have hl' : ∀ K', IsLoose n K' a b → ∀ u ∈ Icc (0 : ℝ) 1,
      IsLoose n K' (lerp a a u) (lerp b b u) ∧
        IsLevels n (lerp a a u) (lerp b b u) (lerp lev lev u) := fun K' h u _ => by
    simpa only [lerp_self] using And.intro h hl
  rcases le_total c₁ c₂ with g | g
  · exact planeIsotopic_of_lerp_rounding hn hc₁ hc₂ (isSmall_of_le h₂.bound_pos.le hs₂ hc₁.le g)
      hs₂ (hl' _ h₂) hL₁ hL₂ hp₁ hp₂
  · exact planeIsotopic_of_lerp_rounding hn hc₁ hc₂ hs₁
      (isSmall_of_le h₁.bound_pos.le hs₁ hc₂.le g) (hl' _ h₁) hL₁ hL₂ hp₁ hp₂

/-- **Interpolable data have plane isotopic pictures.** -/
theorem planeIsotopic_of_lerp (hD : IsPicture n a b lev D) (hD' : IsPicture n a' b' lev' D')
    (hf : ∀ u ∈ Icc (0 : ℝ) 1, IsLoose n K (lerp a a' u) (lerp b b' u) ∧
      IsLevels n (lerp a a' u) (lerp b b' u) (lerp lev lev' u)) : D.PlaneIsotopic D' := by
  have hn : 0 < n := hD.choose_spec.choose_spec.choose_spec.1
  obtain ⟨c₀, hc₀, hsmall⟩ := exists_isSmall K
  have hs := hsmall c₀ hc₀.le le_rfl
  obtain ⟨g0, l0⟩ := hf 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨g1, l1⟩ := hf 1 (right_mem_Icc.2 zero_le_one)
  rw [lerp_zero, lerp_zero] at g0
  rw [lerp_zero, lerp_zero, lerp_zero] at l0
  rw [lerp_one, lerp_one] at g1
  rw [lerp_one, lerp_one, lerp_one] at l1
  obtain ⟨L, hL⟩ := exists_link g0 l0 hn hs hc₀
  obtain ⟨L', hL'⟩ := exists_link g1 l1 hn hs hc₀
  obtain ⟨E, hE⟩ := Diagram.exists_isProjectionOf_of_isGeneric L
    (by simpa only [vertProj_eq_curve hL] using isGeneric_curve g0 hn hs hc₀)
  obtain ⟨E', hE'⟩ := Diagram.exists_isProjectionOf_of_isGeneric L'
    (by simpa only [vertProj_eq_curve hL'] using isGeneric_curve g1 hn hs hc₀)
  exact (hD.planeIsotopic ⟨K, c₀, L, hn, hc₀, hs, g0, l0, hL, hE⟩).trans
    ((planeIsotopic_of_lerp_rounding hn hc₀ hc₀ hs hs hf hL hL' hE hE').trans
      ((hD'.planeIsotopic ⟨K, c₀, L', hn, hc₀, hs, g1, l1, hL', hE'⟩).symm))

/-- The interval with the ends `u, v` lies at least one below the one with the ends `u', v'`. -/
def Below (u v u' v' : ℝ) : Prop := max u v + 1 ≤ min u' v'

theorem Below.lerp {u v u' v' U V U' V' l : ℝ} (h : Below u v u' v') (h' : Below U V U' V')
    (hl : l ∈ Icc (0 : ℝ) 1) :
    Below ((1 - l) * u + l * U) ((1 - l) * v + l * V) ((1 - l) * u' + l * U')
      ((1 - l) * v' + l * V') := by
  obtain ⟨l0, l1⟩ := hl
  simp only [Below, max_def, min_def] at h h' ⊢
  split_ifs at h h' ⊢ <;> nlinarith

/-- The sequences go over into the primed ones keeping, for each pair of terms, either the order
of the pair or the two segments apart in the other coordinate. -/
structure IsDeformable (n : ℕ) (a a' b b' : ℤ → ℝ) : Prop where
  fst : ∀ q q', (n : ℤ) ∣ q - q' ∨ (1 ≤ a q - a q' ∧ 1 ≤ a' q - a' q') ∨
    (1 ≤ a q' - a q ∧ 1 ≤ a' q' - a' q) ∨
    (Below (b q) (b (q + 1)) (b q') (b (q' + 1)) ∧
      Below (b' q) (b' (q + 1)) (b' q') (b' (q' + 1))) ∨
    (Below (b q') (b (q' + 1)) (b q) (b (q + 1)) ∧
      Below (b' q') (b' (q' + 1)) (b' q) (b' (q + 1)))
  snd : ∀ q q', (n : ℤ) ∣ q - q' ∨ (1 ≤ b q - b q' ∧ 1 ≤ b' q - b' q') ∨
    (1 ≤ b q' - b q ∧ 1 ≤ b' q' - b' q) ∨
    (Below (a (q - 1)) (a q) (a (q' - 1)) (a q') ∧
      Below (a' (q - 1)) (a' q) (a' (q' - 1)) (a' q')) ∨
    (Below (a (q' - 1)) (a q') (a (q - 1)) (a q) ∧
      Below (a' (q' - 1)) (a' q') (a' (q - 1)) (a' q))

/-- Two sequences with the same order between all terms of a period, separated by one. -/
theorem isDeformable_of_sameOrder (h : IsCorners n K a b) (h' : IsCorners n K a' b')
    (ha : ∀ q q', a q < a q' ↔ a' q < a' q') (hb : ∀ q q', b q < b q' ↔ b' q < b' q') :
    IsDeformable n a a' b b' := by
  have key : ∀ f g : ℤ → ℝ, (∀ u v, |f u - f v| < 1 → (n : ℤ) ∣ u - v) →
      (∀ u v, |g u - g v| < 1 → (n : ℤ) ∣ u - v) → (∀ u v, f u < f v ↔ g u < g v) → ∀ u v,
      (n : ℤ) ∣ u - v ∨ (1 ≤ f u - f v ∧ 1 ≤ g u - g v) ∨ (1 ≤ f v - f u ∧ 1 ≤ g v - g u) := by
    intro f g hf hg hfg u v
    by_cases hd : (n : ℤ) ∣ u - v
    · exact Or.inl hd
    refine Or.inr ?_
    rcases le_abs.1 (not_lt.1 fun e => hd (hf u v e)) with e | e <;>
      rcases le_abs.1 (not_lt.1 fun e => hd (hg u v e)) with e' | e'
    · exact Or.inl ⟨e, e'⟩
    · exact absurd ((hfg v u).1 (by linarith)) (by linarith)
    · exact absurd ((hfg u v).1 (by linarith)) (by linarith)
    · exact Or.inr ⟨by linarith, by linarith⟩
  refine ⟨fun q q' => ?_, fun q q' => ?_⟩
  · rcases key a a' h.sep_fst h'.sep_fst ha q q' with g | g | g
    · exact Or.inl g
    · exact Or.inr (Or.inl g)
    · exact Or.inr (Or.inr (Or.inl g))
  · rcases key b b' h.sep_snd h'.sep_snd hb q q' with g | g | g
    · exact Or.inl g
    · exact Or.inr (Or.inl g)
    · exact Or.inr (Or.inr (Or.inl g))

/-- Along a deformation the data stay loose, and a crossing on the way is a crossing at both
ends. -/
theorem IsDeformable.lerp_spec (hd : IsDeformable n a a' b b') (h : IsLoose n K a b)
    (h' : IsLoose n K a' b') {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsLoose n K (lerp a a' u) (lerp b b' u) ∧
      ∀ q p, Crosses (lerp a a' u) (lerp b b' u) q p → Crosses a b q p ∧ Crosses a' b' q p := by
  obtain ⟨u0, u1⟩ := hu
  have conv : ∀ {x y B : ℝ}, x ≤ B → y ≤ B → (1 - u) * x + u * y ≤ B := fun hx hy => by nlinarith
  have conv' : ∀ {x y B : ℝ}, B ≤ x → B ≤ y → B ≤ (1 - u) * x + u * y := fun hx hy => by nlinarith
  have adjacent : ∀ {u v w : ℝ}, ¬ Below u v v w ∧ ¬ Below v w u v := fun {u v w} =>
    ⟨fun hb => by
        linarith [le_max_right u v, min_le_left v w, show max u v + 1 ≤ min v w from hb],
      fun hb => by
        linarith [le_max_left v w, min_le_right u v, show max v w + 1 ≤ min u v from hb]⟩
  have e : ∀ f g : ℤ → ℝ, ∀ q q', lerp f g u q - lerp f g u q' =
      (1 - u) * (f q - f q') + u * (g q - g q') := fun f g q q' => by simp only [lerp]; ring
  have stepA : ∀ q, 1 ≤ |lerp a a' u (q + 1) - lerp a a' u q| ∧
      |lerp a a' u (q + 1) - lerp a a' u q| ≤ K := by
    intro q
    refine ⟨?_, ?_⟩
    · rcases hd.fst (q + 1) q with hn | ⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, -⟩ | ⟨g, -⟩
      · obtain ⟨j, hj⟩ := hn
        have := (h.step_fst q).1
        rw [show q + 1 = q + n * j by omega, add_mul_eq h.periodic_fst, sub_self] at this
        norm_num at this
      · exact le_abs.2 (Or.inl (by rw [e]; exact conv' g g'))
      · exact le_abs.2 (Or.inr (by rw [neg_sub, e]; exact conv' g g'))
      · exact (adjacent.2 g).elim
      · exact (adjacent.1 g).elim
    · obtain ⟨g1, g2⟩ := abs_le.1 (h.step_fst q).2
      obtain ⟨g3, g4⟩ := abs_le.1 (h'.step_fst q).2
      rw [e]
      exact abs_le.2 ⟨conv' g1 g3, conv g2 g4⟩
  have stepB : ∀ q, 1 ≤ |lerp b b' u (q + 1) - lerp b b' u q| ∧
      |lerp b b' u (q + 1) - lerp b b' u q| ≤ K := by
    intro q
    refine ⟨?_, ?_⟩
    · rcases hd.snd (q + 1) q with hn | ⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, -⟩ | ⟨g, -⟩
      · obtain ⟨j, hj⟩ := hn
        have := (h.step_snd q).1
        rw [show q + 1 = q + n * j by omega, add_mul_eq h.periodic_snd, sub_self] at this
        norm_num at this
      · exact le_abs.2 (Or.inl (by rw [e]; exact conv' g g'))
      · exact le_abs.2 (Or.inr (by rw [neg_sub, e]; exact conv' g g'))
      · exact (adjacent.2 (by simpa only [add_sub_cancel_right] using g)).elim
      · exact (adjacent.1 (by simpa only [add_sub_cancel_right] using g)).elim
    · obtain ⟨g1, g2⟩ := abs_le.1 (h.step_snd q).2
      obtain ⟨g3, g4⟩ := abs_le.1 (h'.step_snd q).2
      rw [e]
      exact abs_le.2 ⟨conv' g1 g3, conv g2 g4⟩
  have sepA : ∀ q q', |lerp a a' u q - lerp a a' u q'| < 1 → (n : ℤ) ∣ q - q' ∨
      Apart (lerp b b' u q) (lerp b b' u (q + 1)) (lerp b b' u q') (lerp b b' u (q' + 1)) := by
    intro q q' hlt
    obtain ⟨l1, l2⟩ := abs_lt.1 hlt
    rw [e] at l1 l2
    rcases hd.fst q q' with hn | ⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩
    · exact Or.inl hn
    · linarith [conv' g g']
    · linarith [conv' g g']
    · exact Or.inr (Or.inl (g.lerp g' ⟨u0, u1⟩))
    · exact Or.inr (Or.inr (g.lerp g' ⟨u0, u1⟩))
  have sepB : ∀ q q', |lerp b b' u q - lerp b b' u q'| < 1 → (n : ℤ) ∣ q - q' ∨
      Apart (lerp a a' u (q - 1)) (lerp a a' u q) (lerp a a' u (q' - 1)) (lerp a a' u q') := by
    intro q q' hlt
    obtain ⟨l1, l2⟩ := abs_lt.1 hlt
    rw [e] at l1 l2
    rcases hd.snd q q' with hn | ⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩
    · exact Or.inl hn
    · linarith [conv' g g']
    · linarith [conv' g g']
    · exact Or.inr (Or.inl (g.lerp g' ⟨u0, u1⟩))
    · exact Or.inr (Or.inr (g.lerp g' ⟨u0, u1⟩))
  refine ⟨⟨fun q => by simp only [lerp, h.periodic_fst, h'.periodic_fst],
    fun q => by simp only [lerp, h.periodic_snd, h'.periodic_snd], stepA, stepB, sepA, sepB⟩,
    fun q p hx => ?_⟩
  obtain ⟨hA, hB⟩ := hx
  have perA : ∀ x y : ℤ, (n : ℤ) ∣ x - y → lerp a a' u x = lerp a a' u y := by
    rintro x y ⟨j, hj⟩
    simp only [lerp]
    rw [show x = y + n * j by omega, add_mul_eq h.periodic_fst, add_mul_eq h'.periodic_fst]
  have perB : ∀ x y : ℤ, (n : ℤ) ∣ x - y → lerp b b' u x = lerp b b' u y := by
    rintro x y ⟨j, hj⟩
    simp only [lerp]
    rw [show x = y + n * j by omega, add_mul_eq h.periodic_snd, add_mul_eq h'.periodic_snd]
  -- a value strictly between two others is no end of an interval below or above theirs
  have noBelow : ∀ {x y z w : ℝ}, Strictly x y z →
      ¬ Below w x y z ∧ ¬ Below y z w x ∧ ¬ Below x w y z ∧ ¬ Below y z x w := by
    intro x y z w hs
    simp only [Below]
    have := le_max_left y z
    have := le_max_right y z
    have := min_le_left y z
    have := min_le_right y z
    have := le_max_left x w
    have := le_max_right w x
    have := min_le_left x w
    have := min_le_right w x
    rcases hs with ⟨g, g'⟩ | ⟨g, g'⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hb <;> linarith
  -- the sign of a difference at both ends
  have lift : ∀ {x y x' y' : ℝ}, (1 ≤ x - y ∧ 1 ≤ x' - y') ∨ (1 ≤ y - x ∧ 1 ≤ y' - x') →
      ((1 - u) * x + u * x' < (1 - u) * y + u * y' → x < y ∧ x' < y') ∧
      ((1 - u) * y + u * y' < (1 - u) * x + u * x' → y < x ∧ y' < x') := by
    rintro x y x' y' (⟨g, g'⟩ | ⟨g, g'⟩) <;> constructor <;> intro hlt <;>
      first
      | exact ⟨by linarith, by linarith⟩
      | nlinarith [conv' g g']
  have nb1 := noBelow (w := lerp b b' u q) hB
  have ordA : ∀ y ∈ ({p, p + 1} : Set ℤ),
      (1 ≤ a q - a y ∧ 1 ≤ a' q - a' y) ∨ (1 ≤ a y - a q ∧ 1 ≤ a' y - a' q) := by
    intro y hy
    rcases hd.fst q y with hn | g | g | ⟨g, g'⟩ | ⟨g, g'⟩
    · exfalso
      have := perA _ _ hn
      rcases hy with rfl | rfl <;> rcases hA with ⟨r, r'⟩ | ⟨r, r'⟩ <;> linarith
    · exact Or.inl g
    · exact Or.inr g
    · exfalso
      have gl := g.lerp g' (l := u) ⟨u0, u1⟩
      rcases hy with rfl | rfl
      · exact (noBelow (w := lerp b b' u y) hB).2.1 gl
      · exact (noBelow (w := lerp b b' u (p + 1 + 1)) hB).2.2.2 gl
    · exfalso
      have gl := g.lerp g' (l := u) ⟨u0, u1⟩
      rcases hy with rfl | rfl
      · exact (noBelow (w := lerp b b' u y) hB).1 gl
      · exact (noBelow (w := lerp b b' u (p + 1 + 1)) hB).2.2.1 gl
  have ordB : ∀ y ∈ ({q, q + 1} : Set ℤ),
      (1 ≤ b (p + 1) - b y ∧ 1 ≤ b' (p + 1) - b' y) ∨
        (1 ≤ b y - b (p + 1) ∧ 1 ≤ b' y - b' (p + 1)) := by
    intro y hy
    rcases hd.snd (p + 1) y with hn | g | g | ⟨g, g'⟩ | ⟨g, g'⟩
    · exfalso
      have := perB _ _ hn
      rcases hy with rfl | rfl <;> rcases hB with ⟨r, r'⟩ | ⟨r, r'⟩ <;> linarith
    · exact Or.inl g
    · exact Or.inr g
    · exfalso
      have gl := g.lerp g' (l := u) ⟨u0, u1⟩
      rw [add_sub_cancel_right] at gl
      rcases hy with rfl | rfl
      · exact (noBelow (w := lerp a a' u (y - 1)) hA).2.1 gl
      · rw [add_sub_cancel_right] at gl
        exact (noBelow (w := lerp a a' u (q + 1)) hA).2.2.2 gl
    · exfalso
      have gl := g.lerp g' (l := u) ⟨u0, u1⟩
      rw [add_sub_cancel_right] at gl
      rcases hy with rfl | rfl
      · exact (noBelow (w := lerp a a' u (y - 1)) hA).1 gl
      · rw [add_sub_cancel_right] at gl
        exact (noBelow (w := lerp a a' u (q + 1)) hA).2.2.1 gl
  have A1 := lift (ordA p (Or.inl rfl))
  have A2 := lift (ordA (p + 1) (Or.inr rfl))
  have B1 := lift (ordB q (Or.inl rfl))
  have B2 := lift (ordB (q + 1) (Or.inr rfl))
  constructor <;> constructor
  · rcases hA with ⟨r, r'⟩ | ⟨r, r'⟩
    · exact Or.inl ⟨(A1.2 r).1, (A2.1 r').1⟩
    · exact Or.inr ⟨(A2.2 r).1, (A1.1 r').1⟩
  · rcases hB with ⟨r, r'⟩ | ⟨r, r'⟩
    · exact Or.inl ⟨(B1.2 r).1, (B2.1 r').1⟩
    · exact Or.inr ⟨(B2.2 r).1, (B1.1 r').1⟩
  · rcases hA with ⟨r, r'⟩ | ⟨r, r'⟩
    · exact Or.inl ⟨(A1.2 r).2, (A2.1 r').2⟩
    · exact Or.inr ⟨(A2.2 r).2, (A1.1 r').2⟩
  · rcases hB with ⟨r, r'⟩ | ⟨r, r'⟩
    · exact Or.inl ⟨(B1.2 r).2, (B2.1 r').2⟩
    · exact Or.inr ⟨(B2.2 r).2, (B1.1 r').2⟩

/-- **Deformable data have plane isotopic pictures**, if the levels agree at the crossings. -/
theorem planeIsotopic_of_isDeformable (hD : IsPicture n a b lev D)
    (hD' : IsPicture n a' b' lev' D') (hd : IsDeformable n a a' b b')
    (hlev : ∀ q p, Crosses a b q p → Crosses a' b' q p →
      0 < (lev (2 * q) - lev (2 * p + 1)) * (lev' (2 * q) - lev' (2 * p + 1))) :
    D.PlaneIsotopic D' := by
  obtain ⟨K₁, -, -, -, -, -, h₁, l₁, -, -⟩ := id hD
  obtain ⟨K₂, -, -, -, -, -, h₂, l₂, -, -⟩ := id hD'
  have up : ∀ {K' : ℝ} {f g : ℤ → ℝ}, IsLoose n K' f g → K' ≤ max K₁ K₂ →
      IsLoose n (max K₁ K₂) f g := fun h hK =>
    ⟨h.periodic_fst, h.periodic_snd, fun q => ⟨(h.step_fst q).1, (h.step_fst q).2.trans hK⟩,
      fun q => ⟨(h.step_snd q).1, (h.step_snd q).2.trans hK⟩, h.sep_fst, h.sep_snd⟩
  refine planeIsotopic_of_lerp (K := max K₁ K₂) hD hD' fun u hu => ?_
  obtain ⟨hl, hx⟩ :=
    hd.lerp_spec (up h₁ (le_max_left _ _)) (up h₂ (le_max_right _ _)) hu
  refine ⟨hl, ⟨fun m => by simp only [lerp, l₁.periodic, l₂.periodic], fun q p hcr => ?_⟩⟩
  obtain ⟨c1, c2⟩ := hx q p hcr
  obtain ⟨u0, u1⟩ := hu
  simp only [lerp, ne_eq]
  intro heq
  rcases mul_pos_iff.1 (hlev q p c1 c2) with ⟨g, g'⟩ | ⟨g, g'⟩ <;>
    rcases u0.eq_or_lt with rfl | u0' <;> nlinarith

end LowDimensionalTopology.GridPicture
