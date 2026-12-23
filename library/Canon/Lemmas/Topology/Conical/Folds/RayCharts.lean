import Canon.Lemmas.Topology.Conical.Folds.Speed

/-!
# Charts of an open mapping cylinder along its rays

In a chart of the source of a fold the polar heights have smooth inverses.  So the points of the
rays of the open mapping cylinder depend smoothly on their coordinates and labels, and the other way
round.  A smooth family of labels gives a chart of the cylinder, off the wall of the target.

## Main definitions

* `Topology.Fold.rayLabel`: the label of the ray through a point.
* `Topology.Fold.unray`: the coordinates of a point on the rays.

## Main results

* `Topology.Fold.IsFoldChart.exists_isPolar`: the inverses of the polar heights.
* `Topology.Fold.IsPolar.exists_wallChart`: the charts.
-/

open Set Filter Topology Topology.Conical
open scoped ContDiff

noncomputable section

namespace Topology.Fold

/-- The heights on the sides `s` are those whose side is in `s`. -/
theorem mem_range_height_iff_forall {s : Set ℤˣ} {r : ℝ} :
    r ∈ range (OpenCone.height (s := s)) ↔ ∀ ε : ℤˣ, 0 < (ε : ℤ) * r → ε ∈ s := by
  rw [OpenCone.mem_range_height_iff]
  refine ⟨fun h ε hε => ?_, fun h => ⟨?_, ?_⟩⟩
  · rcases Int.units_eq_one_or ε with rfl | rfl
    · exact h.1.resolve_right (by simpa using hε)
    · exact h.2.resolve_right (by simpa using hε)
  · exact or_iff_not_imp_right.2 fun h' => h 1 (by simpa using h')
  · exact or_iff_not_imp_right.2 fun h' => h (-1) (by simpa using h')

/-- The side of a number, as its sign. -/
theorem sign_eq_iff {ε : ℤˣ} {r : ℝ} :
    SignType.sign r = SignType.sign (ε : ℤ) ↔ 0 < (ε : ℤ) * r := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp [sign_eq_one_iff]
  · simp [sign_eq_neg_one_iff]

variable {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The polar heights of a chart have smooth inverses.** -/
theorem IsFoldChart.exists_isPolar {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U A : Set V} {p : V → V'}
    {s₀ : Set ℤˣ} {δ₀ δ : ℝ} {c₀ : E × ℝ → V'} {C : Chart E V} (hδ : 0 < δ)
    (h : IsFoldChart U A p s₀ δ₀ c₀ δ C) :
    ∃ Q S η, IsPolar C Q S η δ := by
  let Q : Set ℤˣ := {ε ∈ C.sides | ∀ z ∈ sideBox E C.sides δ, 0 < (ε : ℤ) * z.2 →
    0 < z.2 * C.height z * fderiv ℝ C.height z (0, 1)}
  let f : ℤˣ → SignType := fun ε => SignType.sign (ε : ℤ)
  have hf : Function.Injective f := by decide
  have hf0 (ε : ℤˣ) : f ε ≠ 0 := by revert ε; decide
  have hside {z : E × ℝ} {ε : ℤˣ} (hz : ‖z.1‖ < δ) (hz' : |z.2| < δ) (hε : ε ∈ C.sides)
      (hεz : SignType.sign z.2 = f ε) : z ∈ sideBox E C.sides δ :=
    ⟨⟨hz, hz'⟩, mem_range_height_iff_forall.2 fun ε' hε' =>
      hf ((sign_eq_iff.2 hε').symm.trans hεz) ▸ hε⟩
  have h0 (z : E × ℝ) (hz : ‖z.1‖ < δ) (hz' : |z.2| < δ)
      (hs : SignType.sign z.2 ∈ insert 0 (f '' C.sides) \ f '' Q) : C.height z = 0 := by
    obtain ⟨h1 | ⟨ε, hε, h1⟩, h2⟩ := hs
    · rw [show z = (z.1, 0) from Prod.ext rfl (sign_eq_zero_iff.1 h1)]
      exact h.height_zero _ hz
    · exact (h.flat_or ε hε).resolve_right (fun h3 => h2 (h1 ▸ mem_image_of_mem f ⟨hε, h3⟩)) z
        (hside hz hz' hε h1.symm) (sign_eq_iff.1 h1.symm)
  have h1 (z : E × ℝ) (hz : ‖z.1‖ < δ) (hz' : |z.2| < δ) (hs : SignType.sign z.2 ∈ f '' Q) :
      0 < z.2 * C.height z * fderiv ℝ C.height z (0, 1) := by
    obtain ⟨ε, hε, h2⟩ := hs
    exact hε.2 z (hside hz hz' hε.1 h2.symm) (sign_eq_iff.1 h2.symm)
  obtain ⟨η, S, hη, hηδ, hS, hSr, hSc, hSt⟩ :=
    exists_inverse_polarHeight h.contDiffOn h.height_zero h0 h1 hδ
  have hreg : region E C.sides Q η δ = polarRegion E (insert 0 (f '' C.sides)) (f '' Q) η δ := by
    ext ⟨u, G, t⟩
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    dsimp only
    rcases eq_or_ne G 0 with rfl | hG
    · have : (0 : SignType) ∉ f '' Q := fun ⟨ε, _, h⟩ => hf0 ε h
      simp [this, hδ]
    · obtain ⟨ε, hε⟩ := exists_nonneg G
      have hε : 0 < (ε : ℤ) * G := hε.lt_of_ne' (by simp [hG])
      have hε' (ε' : ℤˣ) (h : 0 < (ε' : ℤ) * G) : ε' = ε :=
        hf ((sign_eq_iff.2 h).symm.trans (sign_eq_iff.2 hε))
      rw [show SignType.sign G = f ε from sign_eq_iff.2 hε, hf.mem_set_image, mem_insert_iff,
        hf.mem_set_image]
      simp only [hG, hf0, false_or, false_imp_iff, true_and]
      exact ⟨fun h => h ε hε, fun h ε' h' => hε' ε' h' ▸ h⟩
  refine ⟨Q, S, η, hη, hηδ, fun ε hε => hε.1, fun ε hε => ?_, fun ε hε z hz hz' h2 => ?_,
    fun x hx => ?_, fun u r t hr hx => ?_, hreg ▸ hSc, fun ε hε u hu => ?_⟩
  · exact (h.flat_or ε hε.1).resolve_right fun h3 => hε.2 ⟨hε.1, h3⟩
  · simpa [h2] using hε.2 z hz hz'
  · rw [hreg] at hx
    obtain ⟨h2, h3, h4⟩ := hS x hx
    refine ⟨⟨⟨hx.1.trans hηδ, h2⟩, mem_range_height_iff_forall.2 fun ε hε => ?_⟩, h4⟩
    have h5 := hx.2.2.2.1
    rwa [← h3, sign_eq_iff.2 hε, mem_insert_iff, or_iff_right (hf0 ε), hf.mem_set_image] at h5
  · refine hSr u r t hr.1.1 hr.1.2 ?_ (hreg ▸ hx)
    rcases eq_or_ne r 0 with rfl | h2
    · simp
    · obtain ⟨ε, hε⟩ := exists_nonneg r
      have hε : 0 < (ε : ℤ) * r := hε.lt_of_ne' (by simp [h2])
      exact .inr ⟨ε, mem_range_height_iff_forall.1 hr.2 ε hε, (sign_eq_iff.2 hε).symm⟩
  · exact (hSt u hu).mono_left (nhdsWithin_mono _ fun x hx =>
      ⟨hreg ▸ hx.1, ε, hε, (sign_eq_iff.2 hx.2).symm⟩)

variable {n : ℕ}

/-- The label of the ray through a point. -/
def rayLabel {E : Type} (C : Chart E V) (x : V × ℝ) : ℝ :=
  polarHeight C.height (C.inv x.1, x.2) / x.2

/-- The points of the rays of a chart. -/
def rayRegion (C : Chart (EuclideanSpace ℝ (Fin n)) V) (Q : Set ℤˣ) (η δ : ℝ) : Set (V × ℝ) :=
  {x | x.1 ∈ C.param '' sideBox (EuclideanSpace ℝ (Fin n)) C.sides δ ∧ 0 < x.2 ∧
    ‖(C.inv x.1).1‖ < η ∧ x.2 / speed Q (rayLabel C x) < η}

/-- The coordinates of a point on the rays. -/
def unray (C : Chart (EuclideanSpace ℝ (Fin n)) V) (Q : Set ℤˣ) (η : ℝ) (x : V × ℝ) :
    (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ :=
  (unstretch η ((C.inv x.1).1, x.2 / speed Q (rayLabel C x)), rayLabel C x)

variable {U A : Set V} {p : V → V'} {s₀ Q : Set ℤˣ} {δ₀ δ η l : ℝ}
  {c₀ : EuclideanSpace ℝ (Fin n) × ℝ → V'} {C : Chart (EuclideanSpace ℝ (Fin n)) V}
  {S : EuclideanSpace ℝ (Fin n) × ℝ × ℝ → ℝ} (hC : IsFoldChart U A p s₀ δ₀ c₀ δ C)
  (hS : IsPolar C Q S η δ)

include hC hS

/-- The points of the rays have their coordinates and labels. -/
theorem unray_ray (hl : l ∈ labels C.sides Q δ) (w : EuclideanSpace ℝ (Fin n) × ℝ) :
    ray C Q S (stretch η w, l) ∈ rayRegion C Q η δ ∧
      unray C Q η (ray C Q S (stretch η w, l)) = (w, l) := by
  obtain ⟨h₁, h₂, h₃⟩ := stretch_mem hS.pos w
  obtain ⟨h₄, h₅⟩ := hS.mem _ (mem_region hl h₁ h₂ h₃)
  have hs := speed_pos Q l
  have ht : 0 < (stretch η w).2 * speed Q l := mul_pos h₂ hs
  have hi := hC.isBoxChart.left_inv _ h₄
  have hlab : rayLabel C (ray C Q S (stretch η w, l)) = l := by
    rw [rayLabel, ray]
    dsimp only at h₅ hi ⊢
    rw [hi, h₅, mul_div_cancel_right₀ _ ht.ne']
  have hdiv : (stretch η w).2 * speed Q l / speed Q l = (stretch η w).2 :=
    mul_div_cancel_right₀ _ hs.ne'
  refine ⟨⟨⟨_, h₄, rfl⟩, ht, ?_, ?_⟩, ?_⟩
  · exact (congrArg (fun z => ‖z.1‖) hi).trans_lt h₁
  · rw [hlab]
    exact hdiv.trans_lt h₃
  · have h₆ : ((C.inv (ray C Q S (stretch η w, l)).1).1,
        (ray C Q S (stretch η w, l)).2 / speed Q l) = stretch η w :=
      Prod.ext (congrArg Prod.fst hi :) hdiv
    rw [unray, hlab, h₆, unstretch_stretch hS.pos]

/-- The points with coordinates and labels are those of the rays. -/
theorem ray_unray {x : V × ℝ} (hx : x ∈ rayRegion C Q η δ) :
    rayLabel C x ∈ labels C.sides Q δ ∧
      ray C Q S (stretch η (unray C Q η x).1, rayLabel C x) = x := by
  obtain ⟨y, t⟩ := x
  obtain ⟨⟨⟨u, r⟩, hz, rfl⟩, ht, hu, hρ⟩ := hx
  dsimp only at ht hu hρ
  have hi := hC.isBoxChart.left_inv _ hz
  set G := polarHeight C.height ((u, r), t) with hG
  have hl' : rayLabel C (C.param (u, r), t) = G / t := by rw [rayLabel, hi]
  rw [hi] at hu
  have hl : G / t ∈ labels C.sides Q δ := fun ε hε => by
    have hr : 0 < (ε : ℤ) * r := by
      rw [hG, polarHeight, mul_div_assoc, ← mul_assoc] at hε
      exact pos_of_mul_pos_left hε (by positivity)
    refine ⟨mem_range_height_iff_forall.1 hz.2 ε hr, fun hQ => ?_⟩
    have h0 := hS.height_eq ε ⟨mem_range_height_iff_forall.1 hz.2 ε hr, hQ⟩ _ hz hr
    have h1 := polarHeight_sq (g := C.height) (x := ((u, r), t)) (hC.height_zero u hz.1.1)
    rw [h0, zero_pow two_ne_zero, zero_add, ← mul_pow, ← hG, sq_eq_sq_iff_abs_eq_abs] at h1
    rw [abs_div, h1, abs_mul, mul_div_cancel_right₀ _ (abs_pos.2 ht.ne').ne']
    exact hz.1.2
  rw [hl'] at hρ ⊢
  have hs := speed_pos Q (G / t)
  have h2 := mem_region hl hu (div_pos ht hs) hρ
  rw [div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ ht.ne'] at h2
  refine ⟨hl, ?_⟩
  rw [unray, hl', hi]
  dsimp only
  rw [stretch_unstretch (x := (u, t / speed Q (G / t))) hu (div_pos ht hs) hρ, ray]
  dsimp only
  rw [div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ ht.ne', hS.eq u r t hz h2]

/-- The points of the rays depend smoothly on the coordinates. -/
theorem contDiffOn_ray : ContDiffOn ℝ ∞
    (fun x : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ => ray C Q S (stretch η x.1, x.2))
      {x | x.2 ∈ labels C.sides Q δ} := by
  have h₁ : ContDiff ℝ ∞ fun x : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ => stretch η x.1 :=
    (contDiff_stretch η).comp contDiff_fst
  have h₂ : ContDiff ℝ ∞ fun x : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ =>
      (stretch η x.1).2 * speed Q x.2 := h₁.snd.mul ((contDiff_speed Q).comp contDiff_snd)
  have h₃ : ∀ x ∈ {x : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ | x.2 ∈ labels C.sides Q δ},
      ((stretch η x.1).1, x.2 * ((stretch η x.1).2 * speed Q x.2),
        (stretch η x.1).2 * speed Q x.2) ∈ region _ C.sides Q η δ := fun x hx =>
    let h := stretch_mem hS.pos x.1
    mem_region hx h.1 h.2.1 h.2.2
  refine (hC.isBoxChart.contDiffOn.comp (h₁.fst.contDiffOn.prodMk (hS.contDiffOn.comp
    (h₁.fst.prodMk ((contDiff_snd.mul h₂).prodMk h₂)).contDiffOn h₃)) fun x hx => ?_).prodMk
      h₂.contDiffOn
  exact (hS.mem _ (h₃ x hx)).1.1

omit hS in
/-- The label of the ray through a point is a smooth function. -/
theorem contDiffOn_rayLabel : ContDiffOn ℝ ∞ (rayLabel C)
    {x | x.1 ∈ C.param '' sideBox (EuclideanSpace ℝ (Fin n)) C.sides δ ∧ 0 < x.2} := by
  have h₁ := hC.isBoxChart.contDiffOn_inv.comp contDiffOn_fst fun x (hx : x ∈ {x : V × ℝ |
    x.1 ∈ C.param '' sideBox (EuclideanSpace ℝ (Fin n)) C.sides δ ∧ 0 < x.2}) => hx.1
  refine ContDiffOn.div (fun x hx => ?_) contDiffOn_snd fun x hx => hx.2.ne'
  have h₂ : C.inv x.1 ∈ box (EuclideanSpace ℝ (Fin n)) δ := by
    obtain ⟨z, hz, h⟩ := hx.1
    rw [← h, hC.isBoxChart.left_inv _ hz]
    exact hz.1
  exact (contDiffAt_polarHeight hC.contDiffOn hC.height_zero (x := (C.inv x.1, x.2)) h₂.1 h₂.2
    fun h => absurd h hx.2.ne').comp_contDiffWithinAt x ((h₁ x hx).prodMk contDiffWithinAt_snd)

omit hS in
/-- The coordinates of a point on the rays are smooth functions. -/
theorem contDiffOn_unray : ContDiffOn ℝ ∞ (unray C Q η) (rayRegion C Q η δ) := by
  have h₁ : ContDiffOn ℝ ∞ (rayLabel C) (rayRegion C Q η δ) :=
    (contDiffOn_rayLabel hC).mono fun x hx => ⟨hx.1, hx.2.1⟩
  have h₂ := hC.isBoxChart.contDiffOn_inv.comp contDiffOn_fst
    fun x (hx : x ∈ rayRegion C Q η δ) => hx.1
  have h₃ := contDiffOn_snd.div ((contDiff_speed Q).comp_contDiffOn h₁)
    fun x _ => (speed_pos Q (rayLabel C x)).ne'
  exact (contDiffOn_unstretch.comp (h₂.fst.prodMk h₃) fun x hx =>
    ⟨hx.2.2.1, div_pos hx.2.1 (speed_pos Q _), hx.2.2.2⟩).prodMk h₁

omit [NormedAddCommGroup V] [NormedSpace ℝ V] hC in
/-- A point of a ray lies on the wall exactly if the label is zero. -/
theorem ray_fst_mem_iff (hl : l ∈ labels C.sides Q δ) (w : EuclideanSpace ℝ (Fin n) × ℝ)
    (hA : ∀ z ∈ sideBox (EuclideanSpace ℝ (Fin n)) C.sides δ, C.param z ∈ A ↔ z.2 = 0) :
    (ray C Q S (stretch η w, l)).1 ∈ A ↔ l = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := stretch_mem hS.pos w
  obtain ⟨h₄, h₅⟩ := hS.mem _ (mem_region hl h₁ h₂ h₃)
  have ht : 0 < (stretch η w).2 * speed Q l := mul_pos h₂ (speed_pos Q l)
  refine (hA _ h₄).trans ⟨fun h => ?_, fun h => ?_⟩
  · rw [polarHeight, h, zero_mul, eq_comm] at h₅
    exact (mul_eq_zero.1 h₅).resolve_right ht.ne'
  · subst h
    have h₆ := h₅.trans (zero_mul _)
    rw [polarHeight] at h₆
    exact (mul_eq_zero.1 h₆).resolve_right (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos
      (sq_nonneg _) (pow_pos (mul_pos h₂ (speed_pos Q _)) 2))).ne'

/-- A smooth family of labels gives a chart of the space with walls. -/
theorem exists_mem_wallCharts_of_labels {X₁ : Set V} (hη : η ≤ 1) (hU : ∃ O, IsOpen O ∧ X₁ ∩ O = U)
    {W : Set (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ))} (hW : IsClosed W) (hWA : W = {z | z.1.1 ∈ A})
    {m : ℕ} {s : Set ℤˣ} {τ : EuclideanSpace ℝ (Fin m) × OpenCone s → ℝ} (hτ : IsSmoothBasic τ)
    (hτl : ∃ O, IsOpen O ∧ labels C.sides Q δ ∩ O = range τ)
    (hwall : (∀ w z, (ray C Q S (stretch η w, τ z)).1 ∈ A ↔ z.2 = OpenCone.apex) ∨
      s = ∅ ∧ ∀ w z, (ray C Q S (stretch η w, τ z)).1 ∉ A)
    (N : ℕ) (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) × ℝ) × EuclideanSpace ℝ (Fin m)) :
    ∃ φ : EuclideanSpace ℝ (Fin N) × OpenCone s → (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)),
      (∀ z, (φ z).1 = ray C Q S (stretch η (e z.1).1, τ ((e z.1).2, z.2))) ∧
        (⟨N, finiteStratifiedSpace s, (finiteSet s).str, φ⟩ :
          BasicChart ConicallySmoothStructure (StratifiedSpace.withWalls hW)) ∈
            wallCharts hW := by
  obtain ⟨O, hO, hOτ⟩ := hτl
  obtain ⟨O₁, hO₁, hO₁U⟩ := hU
  obtain ⟨O₂, hO₂, hO₂U⟩ := hC.isBoxChart.exists_isOpen
  have hlab (x) : τ x ∈ labels C.sides Q δ := (hOτ.superset (mem_range_self x)).1
  set f : EuclideanSpace ℝ (Fin N) × OpenCone s → V × ℝ :=
    fun z => ray C Q S (stretch η (e z.1).1, τ ((e z.1).2, z.2)) with hf
  have hfr (z : EuclideanSpace ℝ (Fin N) × OpenCone s) :=
    unray_ray hC hS (hlab ((e z.1).2, z.2)) (e z.1).1
  have hsub {x : V × ℝ} (hx : x ∈ rayRegion C Q η δ) : x ∈ X₁ ×ˢ Ioo (0 : ℝ) 1 := by
    obtain ⟨h₁, h₂, -, h₃⟩ := hx
    rw [← hO₂U, ← hO₁U] at h₁
    refine ⟨h₁.1.1, h₂, ?_⟩
    rw [div_lt_iff₀ (speed_pos Q _)] at h₃
    exact h₃.trans_le (mul_le_one₀ hη (speed_pos Q _).le (speed_le_one Q _))
  have hfs : IsSmoothBasic f := by
    obtain ⟨⟨u, hu, huτ⟩, v, hv, hvτ⟩ := hτ
    refine ⟨⟨fun x => ray C Q S (stretch η (e x.1).1, u ((e x.1).2, x.2)), ?_, fun x => ?_⟩,
      fun y => (e.symm ((unray C Q η y).1, (v (unray C Q η y).2).1), (v (unray C Q η y).2).2), ?_,
        fun x => ?_⟩
    · refine (contDiffOn_ray hC hS).comp ((e.contDiff.comp contDiff_fst).fst.contDiffOn.prodMk
        (hu.comp ((e.contDiff.comp contDiff_fst).snd.prodMk contDiff_snd).contDiffOn ?_)) ?_
      · rintro _ ⟨x, rfl⟩
        exact ⟨((e x.1).2, x.2), rfl⟩
      · rintro _ ⟨x, rfl⟩
        show u ((e x.1).2, OpenCone.height x.2) ∈ labels _ _ _
        rw [huτ ((e x.1).2, x.2)]
        exact hlab _
    · exact congrArg (fun l => ray C Q S (stretch η (e x.1).1, l)) (huτ ((e x.1).2, x.2))
    · have h₁ : ContDiffOn ℝ ∞ (unray C Q η) (range f) :=
        (contDiffOn_unray hC).mono (range_subset_iff.2 fun z => (hfr z).1)
      have h₂ := hv.comp h₁.snd (by
        rintro _ ⟨z, rfl⟩
        exact ⟨((e z.1).2, z.2), (congrArg Prod.snd (hfr z).2).symm⟩)
      exact (e.symm.contDiff.comp_contDiffOn (h₁.fst.prodMk h₂.fst)).prodMk h₂.snd
    · have h₁ := hvτ ((e x.1).2, x.2)
      simp only [hf, (hfr x).2, h₁]
      simp
  refine ⟨fun z => ⟨f z, hsub (hfr z).1⟩, fun z => rfl, N, s, _, rfl, ⟨.of_comp
    (hfs.isEmbedding.continuous.subtype_mk _) continuous_subtype_val hfs.isEmbedding, ?_⟩, hfs, ?_⟩
  · have hB : IsOpen {z : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) | z.1.1 ∈ O₁ ∩ O₂} :=
      (hO₁.inter hO₂).preimage (continuous_fst.comp continuous_subtype_val)
    have hBr {z : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ))} (hz : z.1.1 ∈ O₁ ∩ O₂) :
        z.1.1 ∈ C.param '' sideBox (EuclideanSpace ℝ (Fin n)) C.sides δ :=
      hO₂U ▸ ⟨hO₁U ▸ ⟨z.2.1, hz.1⟩, hz.2⟩
    have hl : ContinuousOn (fun z : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) => rayLabel C z.1)
        {z | z.1.1 ∈ O₁ ∩ O₂} := (contDiffOn_rayLabel hC).continuousOn.comp
      continuous_subtype_val.continuousOn fun z hz => ⟨hBr hz, z.2.2.1⟩
    have hi : ContinuousOn (fun z : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) => C.inv z.1.1)
        {z | z.1.1 ∈ O₁ ∩ O₂} := hC.isBoxChart.contDiffOn_inv.continuousOn.comp
      (continuous_fst.comp continuous_subtype_val).continuousOn fun z hz => hBr hz
    have ht : ContinuousOn (fun z : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) =>
        z.1.2 / speed Q (rayLabel C z.1)) {z | z.1.1 ∈ O₁ ∩ O₂} :=
      (continuous_snd.comp continuous_subtype_val).continuousOn.div
        ((contDiff_speed Q).continuous.comp_continuousOn hl) fun z _ => (speed_pos Q _).ne'
    convert (hi.fst.norm.prodMk (ht.prodMk hl)).isOpen_inter_preimage hB
      (isOpen_Iio (a := η).prod ((isOpen_Iio (a := η)).prod hO)) using 1
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨⟨h₁, h₂, h₃, h₄⟩, h₅⟩ := hfr x
      rw [← hO₂U, ← hO₁U] at h₁
      have h₆ : rayLabel C (f x) = τ ((e x.1).2, x.2) := congrArg Prod.snd h₅
      exact ⟨⟨h₁.1.2, h₁.2⟩, h₃, h₄, mem_of_eq_of_mem h₆ (hOτ.superset (mem_range_self _)).2⟩
    · rintro ⟨hz, h₁, h₂, h₃⟩
      obtain ⟨h₄, h₅⟩ := ray_unray hC hS (x := z.1) ⟨hBr hz, z.2.2.1, h₁, h₂⟩
      obtain ⟨y, hy⟩ := hOτ.subset ⟨h₄, h₃⟩
      refine ⟨(e.symm ((unray C Q η z.1).1, y.1), y.2), Subtype.ext ?_⟩
      simpa [hf, hy] using h₅
  · subst hWA
    exact hwall.imp (fun h x => h (e x.1).1 ((e x.1).2, x.2)) fun h =>
      ⟨h.1, fun x => h.2 (e x.1).1 ((e x.1).2, x.2)⟩

omit hC hS in
/-- The labels are inner points of their set, except for zero if a side is missing. -/
theorem labels_mem_nhds {s : Set ℤˣ} (hδ : 0 < δ) (hl : l ∈ labels s Q δ) (h : l ≠ 0 ∨ s = univ) :
    labels s Q δ ∈ 𝓝 l := by
  rcases eq_or_ne l 0 with rfl | hl0
  · obtain rfl := h.resolve_left (· rfl)
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with x hx ε _
    exact ⟨mem_univ _, fun _ => by simpa using hx⟩
  · obtain ⟨ε, hε⟩ := exists_nonneg l
    have hε : 0 < (ε : ℤ) * l := hε.lt_of_ne' (by simp [hl0])
    obtain ⟨h₁, h₂⟩ := hl ε hε
    have h₃ : ∀ᶠ x in 𝓝 l, ε ∉ Q → |x| < δ := by
      by_cases hQ : ε ∈ Q
      · simp [hQ]
      · exact (continuous_abs.continuousAt.eventually_lt_const (h₂ hQ)).mono fun x hx _ => hx
    filter_upwards [h₃, (continuous_const_mul ((ε : ℤ) : ℝ)).continuousAt.eventually_const_lt hε]
      with x hx hx' ε' hε'
    obtain rfl := eq_of_pos hx' hε'
    exact ⟨h₁, hx⟩

open OpenPartialHomeomorph (univBall univBall_source univBall_target univBall_apply_zero)

/-- **The rays of a chart give charts of the open mapping cylinder.**  Around every label there is a
smooth family of labels, by a Euclidean space or by a basic whose cone-locus lies in the wall. -/
theorem IsPolar.exists_wallChart {X₁ : Set V} (hη : η ≤ 1) (hU : ∃ O, IsOpen O ∧ X₁ ∩ O = U)
    {W : Set (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ))} (hW : IsClosed W) (hWA : W = {z | z.1.1 ∈ A})
    (hl : l ∈ labels C.sides Q δ) :
    ∃ (m : ℕ) (s : Set ℤˣ) (τ : EuclideanSpace ℝ (Fin m) × OpenCone s → ℝ),
      IsEmbedding τ ∧ range τ ⊆ labels C.sides Q δ ∧ l ∈ range τ ∧
      ∀ (N : ℕ) (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ]
          (EuclideanSpace ℝ (Fin n) × ℝ) × EuclideanSpace ℝ (Fin m)),
        ∃ φ : EuclideanSpace ℝ (Fin N) × OpenCone s → (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)),
          (∀ z, (φ z).1 = ray C Q S (stretch η (e z.1).1, τ ((e z.1).2, z.2))) ∧
            (⟨N, finiteStratifiedSpace s, (finiteSet s).str, φ⟩ :
              BasicChart ConicallySmoothStructure (StratifiedSpace.withWalls hW)) ∈
                wallCharts hW := by
  have hδ : 0 < δ := hS.pos.trans hS.lt
  -- it suffices to give a smooth family of labels
  suffices H : ∃ (m : ℕ) (s : Set ℤˣ) (τ : EuclideanSpace ℝ (Fin m) × OpenCone s → ℝ),
      IsSmoothBasic τ ∧ (∃ O, IsOpen O ∧ labels C.sides Q δ ∩ O = range τ) ∧ l ∈ range τ ∧
        ((∀ w z, (ray C Q S (stretch η w, τ z)).1 ∈ A ↔ z.2 = OpenCone.apex) ∨
          s = ∅ ∧ ∀ w z, (ray C Q S (stretch η w, τ z)).1 ∉ A) by
    obtain ⟨m, s, τ, hτ, hτl, hlτ, hwall⟩ := H
    exact ⟨m, s, τ, hτ.isEmbedding, hτl.elim fun O h => h.2 ▸ inter_subset_left, hlτ,
      exists_mem_wallCharts_of_labels hC hS hη hU hW hWA hτ hτl hwall⟩
  by_cases hA : l = 0 ∧ ∀ z ∈ sideBox (EuclideanSpace ℝ (Fin n)) C.sides δ, C.param z ∈ A ↔ z.2 = 0
  · obtain ⟨rfl, hA⟩ := hA
    have hb (x : ℝ) : ∃ t : ℝ, 0 < t ∧ univBall 0 δ x = t * x := by
      refine ⟨δ * (√(1 + ‖x‖ ^ 2))⁻¹, by positivity, ?_⟩
      simp [univBall, hδ, OpenPartialHomeomorph.univUnitBall, mul_assoc]
    have hb' (x : ℝ) : univBall 0 δ x ∈ Metric.ball (0 : ℝ) δ :=
      univBall_target (0 : ℝ) hδ ▸ (univBall 0 δ).map_source (by simp)
    have hr : labels C.sides Q δ ∩ Metric.ball 0 δ =
        range fun z : EuclideanSpace ℝ (Fin 0) × OpenCone C.sides =>
          univBall 0 δ (OpenCone.height z.2) := by
      ext a
      constructor
      · rintro ⟨ha, ha'⟩
        have h₁ : univBall 0 δ ((univBall 0 δ).symm a) = a :=
          (univBall 0 δ).right_inv (univBall_target (0 : ℝ) hδ ▸ ha')
        obtain ⟨t, ht, h₂⟩ := hb ((univBall 0 δ).symm a)
        obtain ⟨c, hc⟩ := mem_range_height_iff_forall.2
          (show ∀ ε : ℤˣ, 0 < (ε : ℤ) * (univBall 0 δ).symm a → ε ∈ C.sides from fun ε hε =>
            (ha ε (by rw [← h₁, h₂, mul_left_comm]; exact mul_pos ht hε)).1)
        exact ⟨(0, c), by simp [hc, h₁]⟩
      · rintro ⟨z, rfl⟩
        refine ⟨fun ε hε => ⟨mem_range_height_iff_forall.1 (mem_range_self z.2) ε ?_, fun _ => ?_⟩,
          hb' _⟩
        · obtain ⟨t, ht, h₂⟩ := hb (OpenCone.height z.2)
          dsimp only at hε
          rw [h₂, mul_left_comm] at hε
          exact pos_of_mul_pos_right hε ht.le
        · simpa using hb' (OpenCone.height z.2)
    refine ⟨0, C.sides, fun z => univBall 0 δ (OpenCone.height z.2), ⟨⟨fun x => univBall 0 δ x.2,
      (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd).contDiffOn, fun _ => rfl⟩,
        fun a => (0, (univBall 0 δ).symm a), contDiffOn_const.prodMk
          (OpenPartialHomeomorph.contDiffOn_univBall_symm.mono (hr ▸ inter_subset_right)),
            fun x => Prod.ext (Subsingleton.elim _ _) ((univBall 0 δ).left_inv (by simp))⟩,
      ⟨_, Metric.isOpen_ball, hr⟩, ⟨(0, OpenCone.apex), ?_⟩, .inl fun w z => ?_⟩
    · exact univBall_apply_zero (0 : ℝ) δ
    · refine (ray_fst_mem_iff hS (hr.superset (mem_range_self z)).1 w hA).trans ?_
      obtain ⟨t, ht, h₂⟩ := hb (OpenCone.height z.2)
      rw [h₂, mul_eq_zero_iff_left ht.ne', ← OpenCone.isLinear_height.map_apex,
        OpenCone.isLinear_height.isClosedEmbedding.injective.eq_iff]
  · have hl' : l ≠ 0 ∨ C.sides = univ := by
      by_contra! h
      exact hA ⟨h.1, hC.isBoxChart.mem_wall.resolve_right fun h' => h.2 h'.1⟩
    have hne : ∀ᶠ a in 𝓝 l, l ≠ 0 → a ≠ 0 :=
      eventually_imp_distrib_left.2 fun h => isOpen_ne.mem_nhds h
    obtain ⟨κ, hκ, hκl⟩ := Metric.mem_nhds_iff.1 (inter_mem (labels_mem_nhds hδ hl hl') hne)
    let e₁ : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)
    have hb (x : ℝ) : univBall l κ x ∈ Metric.ball l κ :=
      univBall_target l hκ ▸ (univBall l κ).map_source (by simp)
    have hr : labels C.sides Q δ ∩ Metric.ball l κ = range fun z : EuclideanSpace ℝ (Fin 1) ×
        OpenCone (∅ : Set ℤˣ) => univBall l κ (e₁ z.1) := by
      refine Subset.antisymm (fun a ha => ⟨(e₁.symm ((univBall l κ).symm a), OpenCone.apex), ?_⟩) ?_
      · simpa using (univBall l κ).right_inv (univBall_target l hκ ▸ ha.2)
      · rintro _ ⟨z, rfl⟩
        exact ⟨(hκl (hb _)).1, hb _⟩
    refine ⟨1, ∅, fun z => univBall l κ (e₁ z.1),
      ⟨⟨fun x => univBall l κ (e₁ x.1), ?_, fun _ => rfl⟩,
        fun a => (e₁.symm ((univBall l κ).symm a), 0), ?_, fun x => ?_⟩,
      ⟨_, Metric.isOpen_ball, hr⟩, hr.subset ⟨hl, Metric.mem_ball_self hκ⟩,
      .inr ⟨rfl, fun w z hz => ?_⟩⟩
    · exact (OpenPartialHomeomorph.contDiff_univBall.comp
        (e₁.contDiff.comp contDiff_fst)).contDiffOn
    · exact (e₁.symm.contDiff.comp_contDiffOn (OpenPartialHomeomorph.contDiffOn_univBall_symm.mono
        (hr ▸ inter_subset_right))).prodMk contDiffOn_const
    · refine Prod.ext ?_ ?_
      · simp [(univBall l κ).left_inv]
      · rw [Subsingleton.elim x.2 OpenCone.apex, OpenCone.isLinear_height.map_apex]
    · have hτ := hr.superset (mem_range_self z)
      rcases hC.isBoxChart.mem_wall with h | ⟨-, h⟩
      · exact (hκl hτ.2).2 (fun h0 => hA ⟨h0, h⟩) ((ray_fst_mem_iff hS hτ.1 w h).1 hz)
      · obtain ⟨⟨⟨z', hz', h'⟩, -⟩, -⟩ := unray_ray hC hS hτ.1 w
        exact h z' hz' (h'.symm ▸ hz)

end Topology.Fold

end
