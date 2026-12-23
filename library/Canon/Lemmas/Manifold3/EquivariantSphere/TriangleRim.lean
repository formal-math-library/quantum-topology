/-
Disjoint arcs across a triangle do not interleave on its rim.
-/
import Canon.Lemmas.Jordan.ConvexCell
import Canon.Lemmas.Jordan.ReturnArcs
import Canon.Lemmas.Manifold3.EquivariantSphere.Setting
import Mathlib.Analysis.Complex.Basic

/-!
# The rim of a triangle

A triangle on `a`, `b`, `c` is read in the plane as the triangle `0, 1, i`, whose rim is run
through once by the numbers from `0` to `3`.  Of two disjoint arcs across the triangle neither has
exactly one end between the ends of the other.

## Main definitions

* `EquivariantSphere.planeOf`, `EquivariantSphere.rimLoop`: the plane triangle and its rim.

## Main results

* `EquivariantSphere.mem_uIcc_iff_of_disjoint_arcs`
-/

open Set

noncomputable section

namespace EquivariantSphere

variable {V : Type*}

/-- The point of the plane with the coordinates of `w` at two vertices. -/
def planeOf (b c : V) (w : V → ℝ) : ℂ :=
  ⟨w b, w c⟩

/-- The rim of the triangle `0, 1, i`, one side for each unit interval from `0` to `3`. -/
def rimLoop (θ : ℝ) : ℂ :=
  ⟨max 0 (min θ (2 - θ)), max 0 (min (θ - 1) (3 - θ))⟩

/-- The first side. -/
theorem rimLoop_of_mem_zero {θ : ℝ} (h : θ ∈ Icc (0 : ℝ) 1) : rimLoop θ = ⟨θ, 0⟩ := by
  obtain ⟨h₀, h₁⟩ := h
  simp only [rimLoop, Complex.mk.injEq]
  exact ⟨by rw [min_eq_left (by linarith), max_eq_right h₀],
    max_eq_left ((min_le_left _ _).trans (by linarith))⟩

/-- The second side. -/
theorem rimLoop_of_mem_one {θ : ℝ} (h : θ ∈ Icc (1 : ℝ) 2) : rimLoop θ = ⟨2 - θ, θ - 1⟩ := by
  obtain ⟨h₀, h₁⟩ := h
  simp only [rimLoop, Complex.mk.injEq]
  exact ⟨by rw [min_eq_right (by linarith), max_eq_right (by linarith)],
    by rw [min_eq_left (by linarith), max_eq_right (by linarith)]⟩

/-- The third side. -/
theorem rimLoop_of_mem_two {θ : ℝ} (h : θ ∈ Icc (2 : ℝ) 3) : rimLoop θ = ⟨0, 3 - θ⟩ := by
  obtain ⟨h₀, h₁⟩ := h
  simp only [rimLoop, Complex.mk.injEq]
  exact ⟨max_eq_left ((min_le_right _ _).trans (by linarith)),
    by rw [min_eq_right (by linarith), max_eq_right (by linarith)]⟩

/-- The rim is run through continuously. -/
theorem continuous_rimLoop : Continuous rimLoop :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous fun θ : ℝ => (max 0 (min θ (2 - θ)), max 0 (min (θ - 1) (3 - θ))) by fun_prop)

/-- The three sides of the open loop. -/
theorem rimLoop_cases {θ : ℝ} (h : θ ∈ Icc (0 : ℝ) 3) :
    (θ ∈ Icc (0 : ℝ) 1 ∧ rimLoop θ = ⟨θ, 0⟩) ∨ (θ ∈ Icc (1 : ℝ) 2 ∧ rimLoop θ = ⟨2 - θ, θ - 1⟩) ∨
      (θ ∈ Icc (2 : ℝ) 3 ∧ rimLoop θ = ⟨0, 3 - θ⟩) := by
  rcases le_or_gt θ 1 with h1 | h1
  · exact Or.inl ⟨⟨h.1, h1⟩, rimLoop_of_mem_zero ⟨h.1, h1⟩⟩
  rcases le_or_gt θ 2 with h2 | h2
  · exact Or.inr (Or.inl ⟨⟨h1.le, h2⟩, rimLoop_of_mem_one ⟨h1.le, h2⟩⟩)
  · exact Or.inr (Or.inr ⟨⟨h2.le, h.2⟩, rimLoop_of_mem_two ⟨h2.le, h.2⟩⟩)

/-- Only the two ends of the loop meet. -/
theorem injOn_rimLoop : InjOn rimLoop (Ioo 0 3) := by
  intro θ hθ φ hφ he
  rcases rimLoop_cases (Ioo_subset_Icc_self hθ) with ⟨hA, hA'⟩ | ⟨hA, hA'⟩ | ⟨hA, hA'⟩ <;>
    rcases rimLoop_cases (Ioo_subset_Icc_self hφ) with ⟨hB, hB'⟩ | ⟨hB, hB'⟩ | ⟨hB, hB'⟩ <;>
      rw [hA', hB', Complex.mk.injEq] at he <;>
        linarith [he.1, he.2, hθ.1, hθ.2, hφ.1, hφ.2, hA.1, hA.2, hB.1, hB.2]

/-- The height of a point of the plane over the triangle `0, 1, i`. -/
private def overTriangle (z : ℂ) : ℝ :=
  max (max (-z.re) (-z.im)) (z.re + z.im - 1)

/-- The triangle `0, 1, i` is a Jordan domain bounded by the loop. -/
private theorem triangle_frontier :
    Jordan.IsJordanCurve {z : ℂ | overTriangle z = 0} ∧
      Jordan.inside {z : ℂ | overTriangle z = 0} = {z | overTriangle z < 0} := by
  have hg : ConvexOn ℝ univ overTriangle :=
    (((-Complex.reLm).convexOn convex_univ).sup ((-Complex.imLm).convexOn convex_univ)).sup
      (((Complex.reLm + Complex.imLm).convexOn convex_univ).add_const (-1))
  have hc : Continuous overTriangle := by
    unfold overTriangle
    fun_prop
  have h₀ : overTriangle ⟨1 / 4, 1 / 4⟩ < 0 := by norm_num [overTriangle]
  have hA : Convex ℝ {z : ℂ | overTriangle z ≤ 0} := by simpa using hg.convex_le 0
  have hAc : IsCompact {z : ℂ | overTriangle z ≤ 0} :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_le hc continuous_const)
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz => by
        simp only [mem_ofPred_eq, overTriangle, max_le_iff] at hz
        rw [mem_closedBall_zero_iff]
        exact (Complex.norm_le_abs_re_add_abs_im z).trans
          (by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith))
  have hAi : (interior {z : ℂ | overTriangle z ≤ 0}).Nonempty := ⟨⟨1 / 4, 1 / 4⟩, by
    rw [Jordan.interior_sublevel_of_convexOn hg hc h₀]; exact h₀⟩
  rw [← Jordan.frontier_sublevel_of_convexOn hg hc h₀]
  exact ⟨Jordan.isJordanCurve_frontier_of_convex hA hAc hAi,
    by rw [Jordan.inside_frontier_of_convex hA hAc hAi,
      Jordan.interior_sublevel_of_convexOn hg hc h₀]⟩

/-- The loop runs on the boundary of the triangle. -/
private theorem overTriangle_rimLoop {θ : ℝ} (h : θ ∈ Icc (0 : ℝ) 3) :
    overTriangle (rimLoop θ) = 0 := by
  rcases rimLoop_cases h with ⟨hA, hA'⟩ | ⟨hA, hA'⟩ | ⟨hA, hA'⟩ <;>
    simp only [hA', overTriangle]
  · rw [neg_zero, max_eq_right (by linarith [hA.1] : -θ ≤ 0), max_eq_left (by linarith [hA.2])]
  · rw [show 2 - θ + (θ - 1) - 1 = 0 by ring,
      max_eq_right (max_le (by linarith [hA.2]) (by linarith [hA.1]))]
  · rw [neg_zero, max_eq_left (by linarith [hA.2] : -(3 - θ) ≤ 0),
      max_eq_left (by linarith [hA.1])]

/-- **Disjoint arcs do not interleave.**  If two disjoint arcs across a triangle have their ends
at the places `p`, `q` and `r`, `t` of the rim, then `r` is between `p` and `q` exactly when `t`
is. -/
theorem mem_uIcc_iff_of_disjoint_arcs [DecidableEq V] {a b c : V} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {A B : Set (V → ℝ)} {γ δ : ℝ → V → ℝ}
    (hγc : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1)) (hγA : γ '' Icc 0 1 = A)
    (hγF : A ⊆ cell {a, b, c}) (hγr : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ rim {a, b, c} ↔ u = 0 ∨ u = 1)
    (hδc : ContinuousOn δ (Icc 0 1)) (hδi : InjOn δ (Icc 0 1)) (hδB : δ '' Icc 0 1 = B)
    (hδF : B ⊆ cell {a, b, c}) (hδr : ∀ u ∈ Icc (0 : ℝ) 1, δ u ∈ rim {a, b, c} ↔ u = 0 ∨ u = 1)
    (hd : Disjoint A B) {p q r t : ℝ} (hp : p ∈ Ioo (0 : ℝ) 3) (hq : q ∈ Ioo (0 : ℝ) 3)
    (hr : r ∈ Ioo (0 : ℝ) 3) (ht : t ∈ Ioo (0 : ℝ) 3) (hγ0 : planeOf b c (γ 0) = rimLoop p)
    (hγ1 : planeOf b c (γ 1) = rimLoop q) (hδ0 : planeOf b c (δ 0) = rimLoop r)
    (hδ1 : planeOf b c (δ 1) = rimLoop t) : r ∈ uIcc p q ↔ t ∈ uIcc p q := by
  set f := planeOf b c with hf
  have hfc : Continuous f := Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous fun w : V → ℝ => (w b, w c) by fun_prop)
  have hsum : ∀ w ∈ cell ({a, b, c} : Finset V), w a + w b + w c = 1 := fun w hw => by
    have h := hw.2.2
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at h
    linarith
  have hinj : InjOn f (cell ({a, b, c} : Finset V)) := fun w hw u hu he => by
    obtain ⟨h₁, h₂⟩ := Complex.mk.injEq .. ▸ he
    funext v
    by_cases hv : v ∈ ({a, b, c} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · linarith [hsum w hw, hsum u hu]
      · exact h₁
      · exact h₂
    · rw [hw.1 v hv, hu.1 v hv]
  have hint : ∀ w ∈ cell ({a, b, c} : Finset V), w ∉ rim ({a, b, c} : Finset V) →
      overTriangle (f w) < 0 := fun w hw hn => by
    have hpos : ∀ v ∈ ({a, b, c} : Finset V), 0 < w v := fun v hv =>
      (hw.2.1 v).lt_of_ne fun he => hn ⟨hw, v, hv, he.symm⟩
    have := hpos a (by simp)
    have := hpos b (by simp)
    have := hpos c (by simp)
    have := hsum w hw
    simp only [overTriangle, f, planeOf, max_lt_iff]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  obtain ⟨hJ, hins⟩ := triangle_frontier
  have harc : ∀ {η : ℝ → V → ℝ} {C : Set (V → ℝ)}, ContinuousOn η (Icc 0 1) →
      InjOn η (Icc 0 1) → η '' Icc 0 1 = C → C ⊆ cell ({a, b, c} : Finset V) →
      (∀ u ∈ Icc (0 : ℝ) 1, η u ∈ rim ({a, b, c} : Finset V) ↔ u = 0 ∨ u = 1) →
      Jordan.IsArc (f '' C) (f (η 0)) (f (η 1)) ∧
        f '' C ⊆ Jordan.inside {z : ℂ | overTriangle z = 0} ∪ {f (η 0), f (η 1)} := by
    rintro η C hc hi rfl hC hrim
    refine ⟨⟨f ∘ η, hfc.comp_continuousOn hc, hinj.comp hi (mapsTo_iff_image_subset.2 hC),
      image_comp f η _, rfl, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    by_cases hur : η u ∈ rim ({a, b, c} : Finset V)
    · rcases (hrim u hu).1 hur with rfl | rfl
      exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    · exact Or.inl (hins ▸ hint _ (hC ⟨u, hu, rfl⟩) hur)
  obtain ⟨hA, hAU⟩ := harc hγc hγi hγA hγF hγr
  obtain ⟨hB, hBU⟩ := harc hδc hδi hδB hδF hδr
  rw [hγ0, hγ1] at hA hAU
  rw [hδ0, hδ1] at hB hBU
  have hsub : uIcc p q ⊆ Ioo 0 3 := (convex_Ioo 0 3).ordConnected.uIcc_subset hp hq
  have hseg : Jordan.IsArc (rimLoop '' uIcc p q) (rimLoop p) (rimLoop q) := by
    have hne : p ≠ q := fun h => hA.ne (congrArg rimLoop h)
    rcases hne.lt_or_gt with h | h
    · rw [uIcc_of_le h.le] at hsub ⊢
      exact Jordan.IsArc.of_Icc h continuous_rimLoop.continuousOn (injOn_rimLoop.mono hsub)
    · rw [uIcc_of_ge h.le] at hsub ⊢
      exact (Jordan.IsArc.of_Icc h continuous_rimLoop.continuousOn
        (injOn_rimLoop.mono hsub)).symm
  have hsegJ : rimLoop '' uIcc p q ⊆ {z : ℂ | overTriangle z = 0} := by
    rintro _ ⟨u, hu, rfl⟩
    exact overTriangle_rimLoop (Ioo_subset_Icc_self (hsub hu))
  have hdis : Disjoint (f '' A) (f '' B) :=
    disjoint_image_image fun w hw u hu he =>
      disjoint_left.1 hd hw (hinj (hγF hw) (hδF hu) he ▸ hu)
  have key : ∀ {x y : ℝ}, x ∈ Ioo (0 : ℝ) 3 → y ∈ Ioo (0 : ℝ) 3 →
      Jordan.IsArc (f '' B) (rimLoop x) (rimLoop y) →
      f '' B ⊆ Jordan.inside {z : ℂ | overTriangle z = 0} ∪ {rimLoop x, rimLoop y} →
      x ∈ uIcc p q → y ∈ uIcc p q := fun {x y} _ hy hM hMU hxs => by
    obtain ⟨u, hu, hue⟩ := hJ.right_mem_of_disjoint_crosscuts hseg hsegJ hA hAU hM hMU hdis
      ⟨x, hxs, rfl⟩ (overTriangle_rimLoop (Ioo_subset_Icc_self hy))
    exact injOn_rimLoop (hsub hu) hy hue ▸ hu
  exact ⟨key hr ht hB hBU, key ht hr hB.symm (by rwa [pair_comm])⟩

end EquivariantSphere

end
