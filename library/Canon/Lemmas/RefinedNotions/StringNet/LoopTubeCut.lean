import Canon.Lemmas.RefinedNotions.StringNet.CrossingMate
import Canon.Lemmas.RefinedNotions.StringNet.LoopTube

/-!
# The loop round a strand, cut along a radius

A vertical strand through the annulus is crossed by the horizontal circle. Cut along a radius, this
graph is the colour of the crossing with two ends bent. If the crossing is by a half-braiding, it is
the inverse of that half-braiding, as a morphism of the tube category.

## Main result

* `RefinedNotions.StringNet.cutAnnulus_loopTube`: the loop cut along a radius.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set TensorCat
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]

section Data

variable (Y A : C) (s : Bool) (c : 𝟙_ C ⟶ lineObj [(Y, false), (A, s), (Y, true), (A, !s)])

/-- The points of the graph are on the strand or on the circle. -/
theorem mem_support_loopTubeData {x : Cylinder} (hx : x ∈ (loopTubeData Y A s c).support) :
    x.1 = (1 / 2 : ℝ) ∨ x.2 = 1 / 2 := by
  rcases hx with ⟨i, rfl⟩ | hx
  · change Fin 3 at i
    fin_cases i <;> exact .inl rfl
  · obtain ⟨e, t, -, rfl⟩ := mem_iUnion.1 hx
    change Fin 3 at e
    fin_cases e
    exacts [.inl rfl, .inl rfl, .inr rfl]

/-- A column that does not contain the angle `1 / 2` does not meet the strand. -/
theorem fst_patch_ne {a b s t : ℝ} {z : ℂ} (h : ∀ m : ℤ, a + (b - a) * z.re - 1 / 2 ≠ m) :
    (patch a b s t z).1 ≠ (1 / 2 : ℝ) := fun e => by
  rw [patch_apply] at e
  obtain ⟨⟨m, hm⟩, -⟩ := (proj_eq_iff (w := ⟨1 / 2, s + (t - s) * z.im⟩)).1 (Prod.ext e rfl)
  exact h m hm

/-- The middles of the sides of the square are on its rim. -/
theorem middle_mem_frontier {z : ℂ} (hz : z ∈ [⟨1 / 2, 1⟩, ⟨0, 1 / 2⟩, ⟨1 / 2, 0⟩, ⟨1, 1 / 2⟩]) :
    z ∈ frontier unitSquare := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  refine ⟨subset_closure ?_, fun h => ?_⟩
  · rcases hz with rfl | rfl | rfl | rfl <;> norm_num [unitSquare, Complex.mem_reProdIm]
  · rw [interior_unitSquare] at h
    rcases hz with rfl | rfl | rfl | rfl
    exacts [lt_irrefl _ h.2.2, lt_irrefl _ h.1.1, lt_irrefl _ h.2.1, lt_irrefl _ h.1.2]

variable [PivotalCategoryB C]

/-- The first column is crossed by the circle only. -/
theorem isSquareValue_loop : IsSquareValue (loopTubeData Y A s c)
    (patch (-1 / 8) (1 / 8) 0 1) [] [(A, !s)] [] [(A, s)]
      (linePairing.cup [(A, s)] ≫ castLine rfl) := by
  have hcol (z : ℂ) (hz : z ∈ unitSquare) :
      (patch (-1 / 8) (1 / 8) 0 1 z).1 ≠ (1 / 2 : ℝ) := fst_patch_ne fun m hm => by
    have h1 : (-1 : ℝ) < m := by linarith [hz.1.1]
    have h2 : (m : ℝ) < 0 := by linarith [hz.1.2]
    norm_cast at h1 h2
    omega
  refine ⟨[], [⟨⟨1, 1 / 2⟩, (A, !s)⟩], [], [⟨⟨0, 1 / 2⟩, (A, s)⟩], ⟨.nil,
    List.pairwise_singleton _ _, .nil, List.pairwise_singleton _ _, by simp, by norm_num, by simp,
    by norm_num⟩, rfl, rfl, rfl, rfl, ?_⟩
  have hs : IsStrand (loopTubeData Y A s c) (patch (-1 / 8) (1 / 8) 0 1) unitSquare
      (cond s ⟨1, 1 / 2⟩ ⟨0, 1 / 2⟩) ⟨1 / 2, 1 / 2⟩ (cond s ⟨0, 1 / 2⟩ ⟨1, 1 / 2⟩) A := by
    have hm {f : ℝ → ℝ} {r : ℝ} (hf : ∀ t, f t = r + t / 8) (hr : r ∈ Icc (0 : ℝ) (7 / 8)) :
        StrictMonoOn f (Icc 0 1) ∧ ContinuousOn f (Icc 0 1) ∧ MapsTo f (Icc 0 1) (Icc 0 1) := by
      obtain rfl := funext hf
      exact ⟨fun t _ t' _ h => by simp only; linarith, by fun_prop,
        fun t ht => ⟨by linarith [ht.1, hr.1], by linarith [ht.2, hr.2]⟩⟩
    obtain ⟨h1, h2, h3⟩ := hm (f := fun t => 3 / 8 + t / 8) (fun _ => rfl) (by norm_num)
    obtain ⟨h4, h5, h6⟩ := hm (f := fun t => 1 / 2 + t / 8) (fun _ => rfl) (by norm_num)
    refine ⟨squareCentre_mem_interior, ?_, ?_, ⟨(2 : Fin 3), _, _, rfl, by norm_num, h1, h2, h3,
      h4, h5, h6, fun t _ => ⟨?_, ?_⟩⟩, ?_, ?_⟩
    · cases s <;> exact middle_mem_frontier (by simp)
    · cases s <;> exact middle_mem_frontier (by simp)
    · rw [patch_apply]
      refine proj_eq_iff.2 ⟨⟨cond s 0 1, ?_⟩, ?_⟩
      · cases s <;> simp <;> ring
      · cases s <;> simp <;> ring
    · rw [patch_apply]
      refine proj_eq_iff.2 ⟨⟨cond s 0 1, ?_⟩, ?_⟩
      · cases s <;> simp <;> ring
      · cases s <;> simp <;> ring
    · rintro _ ⟨hx, z, hz, rfl⟩
      refine ⟨z, ?_, rfl⟩
      have h := (mem_support_loopTubeData Y A s c hx).resolve_left (hcol z hz)
      rw [patch_apply] at h
      have him : z.im = 1 / 2 := by simpa [proj] using h
      have h1 (h : z.re ≤ 1 / 2) : z ∈ segment ℝ (⟨0, 1 / 2⟩ : ℂ) ⟨1 / 2, 1 / 2⟩ :=
        mem_segment_iff_exists.2 ⟨2 * z.re, ⟨by linarith [hz.1.1], by linarith⟩,
          Complex.ext (by simp; ring) (by simp [him]; ring)⟩
      have h2 (h : 1 / 2 ≤ z.re) : z ∈ segment ℝ (⟨1 / 2, 1 / 2⟩ : ℂ) ⟨1, 1 / 2⟩ :=
        mem_segment_iff_exists.2 ⟨2 * z.re - 1, ⟨by linarith, by linarith [hz.1.2]⟩,
          Complex.ext (by simp; ring) (by simp [him]; ring)⟩
      cases s
      · exact (le_total z.re (1 / 2)).imp h1 h2
      · exact (le_total (1 / 2) z.re).imp (fun h => segment_symm ℝ _ squareCentre ▸ h2 h)
          fun h => segment_symm ℝ _ squareCentre ▸ h1 h
    · refine disjoint_left.2 ?_
      rintro _ ⟨i, rfl⟩ ⟨z, hz, h⟩
      refine hcol z hz ((congrArg Prod.fst h).trans ?_)
      change Fin 3 at i
      fin_cases i <;> rfl
  exact (congrArg (HasValue _ _ _ _) ((Category.comp_id _).trans (Category.comp_id _))).mpr
    (IsStrand.hasValue_cup (a := (A, s)) hs)

/-- The second column contains the crossing. -/
theorem isSquareValue_crossing : IsSquareValue (loopTubeData Y A s c)
    (patch (1 / 8) (-1 / 8 + 1) 0 1) [(Y, true)] [(A, !s)] [(Y, false)] [(A, s)]
      (linePairing.turn [(Y, false), (A, s)] [(Y, true), (A, !s)] rfl rfl c) := by
  refine ⟨[⟨⟨1 / 2, 0⟩, (Y, true)⟩], [⟨⟨1, 1 / 2⟩, (A, !s)⟩], [⟨⟨1 / 2, 1⟩, (Y, false)⟩],
    [⟨⟨0, 1 / 2⟩, (A, s)⟩], ⟨List.pairwise_singleton _ _,
    List.pairwise_singleton _ _, List.pairwise_singleton _ _, List.pairwise_singleton _ _,
    by norm_num, by norm_num, by norm_num, by norm_num⟩, rfl, rfl, rfl, rfl, ?_⟩
  refine hasValue_turn (U := [⟨⟨1 / 2, 1⟩, (Y, false)⟩, ⟨⟨0, 1 / 2⟩, (A, s)⟩])
    (V := [⟨⟨1 / 2, 0⟩, (Y, true)⟩, ⟨⟨1, 1 / 2⟩, (A, !s)⟩]) rfl rfl (x := c) ?_
  refine HasValue.vertex (G := loopTubeData Y A s c) (2 : Fin 3) squareCentre rfl
    ⟨squareCentre_mem_interior, fun z hz => middle_mem_frontier hz, rfl, ?_, fun i a z ha hz => ?_,
      ?_, ?_⟩
  · rw [patch_apply]
    exact proj_eq_iff.2 ⟨⟨0, by norm_num⟩, by norm_num⟩
  · have hψ {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) : r * 0 = 0 ∧
        StrictMonoOn (fun t => r * t) (Icc 0 1) ∧ ContinuousOn (fun t => r * t) (Icc 0 1) ∧
          MapsTo (fun t => r * t) (Icc 0 1) (Icc 0 1) :=
      ⟨mul_zero r, fun t _ t' _ h => mul_lt_mul_of_pos_left h h0, by fun_prop,
        fun t ht => ⟨mul_nonneg h0.le ht.1, mul_le_one₀ h1 ht.1 ht.2⟩⟩
    match i with
    | 0 =>
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hz
      obtain ⟨h1, h2, h3, h4⟩ := hψ (r := 1 / 3) (by norm_num) (by norm_num)
      refine ⟨_, h1, h2, h3, h4, fun t _ => ?_⟩
      rw [patch_apply]
      exact proj_eq_iff.2 ⟨⟨0, by simp; ring⟩, by simp; ring⟩
    | 1 =>
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hz
      obtain ⟨h1, h2, h3, h4⟩ := hψ (r := 3 / 8) (by norm_num) (by norm_num)
      refine ⟨_, h1, h2, h3, h4, fun t _ => ?_⟩
      rw [patch_apply]
      exact proj_eq_iff.2 ⟨⟨cond s 0 1, by cases s <;> simp <;> ring⟩, by simp; ring⟩
    | 2 =>
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hz
      obtain ⟨h1, h2, h3, h4⟩ := hψ (r := 1 / 3) (by norm_num) (by norm_num)
      refine ⟨_, h1, h2, h3, h4, fun t _ => ?_⟩
      rw [patch_apply]
      exact proj_eq_iff.2 ⟨⟨0, by simp; ring⟩, by simp; ring⟩
    | 3 =>
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hz
      obtain ⟨h1, h2, h3, h4⟩ := hψ (r := 3 / 8) (by norm_num) (by norm_num)
      refine ⟨_, h1, h2, h3, h4, fun t _ => ?_⟩
      rw [patch_apply]
      exact proj_eq_iff.2 ⟨⟨cond s (-1) 0, by cases s <;> simp <;> ring⟩, by simp; ring⟩
    | i + 4 => simp at hz
  · rintro w ⟨z, hz, h⟩
    rw [patch_apply] at h
    have h := congrArg Prod.snd h
    change Fin 3 at w
    fin_cases w
    · simp [proj, loopTubeData] at h
      linarith [hz.2.2]
    · simp [proj, loopTubeData] at h
      linarith [hz.2.1]
    · rfl
  · rintro e t ht ⟨z, hz, h⟩
    have h' := h
    rw [patch_apply] at h'
    have hre (hx : ((loopTubeData Y A s c).edge e t).1 = (1 / 2 : ℝ)) : z.re = 1 / 2 := by
      obtain ⟨⟨m, hm⟩, -⟩ := (proj_eq_iff (w := ⟨1 / 2, 0 + (1 - 0) * z.im⟩)).1
        (Prod.ext ((congrArg Prod.fst h').trans hx) rfl)
      simp at hm
      have h1 : (-1 : ℝ) < m := by linarith [hz.1.1]
      have h2 : (m : ℝ) < 1 := by linarith [hz.1.2]
      norm_cast at h1 h2
      obtain rfl : m = 0 := by omega
      push_cast at hm
      linarith
    have him : z.im = ((loopTubeData Y A s c).edge e t).2 := by
      simpa [proj] using congrArg Prod.snd h'
    change Fin 3 at e
    fin_cases e
    · have him : z.im = 2 - 3 / 2 * t := him
      refine ⟨⟨1 / 2, 1⟩, by simp, z, mem_segment_iff_exists.2 ⟨2 * z.im - 1,
        ⟨by linarith [ht.2], by linarith [hz.2.2]⟩, Complex.ext ?_ ?_⟩, h⟩
      · simp [hre rfl]
        ring
      · simp
        ring
    · have him : z.im = 1 / 2 - 3 / 2 * t := him
      refine ⟨⟨1 / 2, 0⟩, by simp, z, mem_segment_iff_exists.2 ⟨1 - 2 * z.im,
        ⟨by linarith [ht.1], by linarith [hz.2.1]⟩, Complex.ext ?_ ?_⟩, h⟩
      · simp [hre rfl]
        ring
      · simp
        ring
    · have him : z.im = 1 / 2 := him
      rcases le_total z.re (1 / 2) with h1 | h1
      · refine ⟨⟨0, 1 / 2⟩, by simp, z, mem_segment_iff_exists.2 ⟨1 - 2 * z.re,
          ⟨by linarith, by linarith [hz.1.1]⟩, Complex.ext ?_ ?_⟩, h⟩
        · simp
          ring
        · simp [him]
          ring
      · refine ⟨⟨1, 1 / 2⟩, by simp, z, mem_segment_iff_exists.2 ⟨2 * z.re - 1,
          ⟨by linarith, by linarith [hz.1.2]⟩, Complex.ext ?_ ?_⟩, h⟩
        · simp
          ring
        · simp [him]
          ring

end Data

variable [PivotalCategoryB C] (k : Type w) [Field k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (hC : IsUnitCentral C)

/-- The loop cut along a radius, with any colour of the crossing. -/
theorem cutAnnulus_loopTube_of_colour (Y A : C) (s : Bool)
    (c : 𝟙_ C ⟶ lineObj [(Y, false), (A, s), (Y, true), (A, !s)]) :
    cutAnnulus k hC (legValue Y) (legValue Y) (SpaceWithLegs.mk k (loopTube Y A s c)) =
      cutClass k [(A, !s)] [(Y, true)] [(Y, true)] (by cases s <;> rfl)
        (linePairing.turn [(Y, false), (A, s)] [(Y, true), (A, !s)] rfl rfl c) := by
  have hV : ∀ x ∈ (legValue Y).points, x.1 + 1 / 4 ∈ Ioo (0 : ℝ) 1 := by norm_num [legValue]
  let K : Cut (loopTubeData Y A s c) [(Y, true)] [(Y, true)] (-1 / 8) (1 / 8) :=
    { b₁ := []
      M := [(A, !s)]
      t₁ := []
      l := [(A, s)]
      b₂ := [(Y, true)]
      r := [(A, !s)]
      t₂ := [(Y, false)]
      M' := [(A, s)]
      c₁ := _
      c₂ := _
      isValue₁ := isSquareValue_loop Y A s c
      isValue₂ := isSquareValue_crossing Y A s c
      eq_M := by cases s <;> rfl
      eq_l := by cases s <;> rfl
      eq_W := rfl
      eq_V := rfl }
  refine (LinearEquiv.congr_fun (cutAnnulus_eq k hC (δ := 1 / 4) (by norm_num) hV hV) _).trans
    ((cutEquiv_mk hC hV hV (a := -1 / 8 + 1 / 4) (b := 1 / 8 + 1 / 4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [legValue]) (by norm_num [legValue])
      (rotateCut (1 / 4) K)).trans ?_)
  change K.cls k = _
  exact cutClass_congr k rfl (by cases s <;> rfl) _ _ (hGlue_parallel_left K.eq_M rfl _)

/-- **The loop cut along a radius**, when the colour of the crossing is the half-braiding of `Y`:
the inverse of the half-braiding with the letter `(A, !s)`, which leaves the strand on its right. -/
theorem cutAnnulus_loopTube (Y : Center C) (A : C) (s : Bool) :
    cutAnnulus k hC (legValue Y.1) (legValue Y.1)
        (SpaceWithLegs.mk k (loopTube Y.1 A s (letterCrossing Y (A, s)))) =
      Tube.mk k (lineLetter (A, !s)) (lineLetter (A, !s) ◁ (ρ_ Y.1).hom ≫
        (Y.2.β (lineLetter (A, !s))).inv ≫ (ρ_ Y.1).inv ▷ lineLetter (A, !s)) :=
  (cutAnnulus_loopTube_of_colour k hC Y.1 A s _).trans (cutClass_letterCrossing k Y (A, s) _)

end RefinedNotions.StringNet
