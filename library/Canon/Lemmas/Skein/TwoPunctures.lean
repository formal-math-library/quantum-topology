/-
A surface with two boundary punctures whose corner arcs are not parallel: two disjoint parts of
the half-plane, each without a boundary point.
-/
import Canon.Lemmas.Skein.CornerPair
import Canon.Lemmas.Skein.HalfPlaneOpens
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Two boundary punctures in different components

The closed half-plane `{x₀ ≥ 0}` without the line `x₁ = 0` and without the two boundary points
`(0, 2)` and `(0, -2)` is a surface with two components.  Each component is a quarter of the
plane without one point of its boundary line, and this point is a boundary puncture of it.  The
maps `(x₀, x₁) ↦ (x₀, ± 2 + arctan x₁)` are charts at the two punctures, and the images of the
standard curve are corner arcs at them, one in each component.

## Main definitions and statements

* `Skein.TwoPunctures.squash a`: the map `(x₀, x₁) ↦ (x₀, a + arctan x₁)` of the half-plane.
* `Skein.TwoPunctures.surface`: the half-plane without the line `x₁ = 0` and the points
  `(0, ± 2)`.
* `Skein.TwoPunctures.chart a`: the chart at the puncture `(0, a)`, for `a = 2` and `a = -2`.
* `Skein.TwoPunctures.twoCorners μ ν`: the stated tangle of the two corner arcs, the one at
  `(0, 2)` with the label `μ` at both ends and the one at `(0, -2)` with the label `ν`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.TwoPunctures

open Skein.PuncturedHalfPlane Skein.HalfPlaneBoundary Skein.HalfPlaneOpens Skein.PuncturedBoundary

/-! ### The map `(x₀, x₁) ↦ (x₀, a + arctan x₁)` -/

/-- The map `(z₀, z₁) ↦ (z₀, a + arctan z₁)` of the plane. -/
def squashPlane (a : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  z + (a + Real.arctan (z 1) - z 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- The first coordinate of `(z₀, a + arctan z₁)`. -/
theorem squashPlane_apply_zero (a : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    squashPlane a z 0 = z 0 := by
  simp [squashPlane]

/-- The second coordinate of `(z₀, a + arctan z₁)`. -/
theorem squashPlane_apply_one (a : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    squashPlane a z 1 = a + Real.arctan (z 1) := by
  simp [squashPlane]

/-- The map `(z₀, z₁) ↦ (z₀, a + arctan z₁)` is smooth. -/
theorem contDiff_squashPlane (a : ℝ) : ContDiff ℝ ∞ (squashPlane a) := by
  have h1 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => z 1 := by
    exact ContinuousLinearMap.contDiff
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  unfold squashPlane
  exact contDiff_id.add
    (((contDiff_const.add (Real.contDiff_arctan.comp h1)).sub h1).smul contDiff_const)

/-- The derivative of the map `(z₀, z₁) ↦ (z₀, a + arctan z₁)` is
`(v₀, v₁) ↦ (v₀, v₁ / (1 + z₁²))`. -/
theorem hasFDerivAt_squashPlane (a : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (squashPlane a) (stretchLin (1 / (1 + z 1 ^ 2))) z := by
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => z 1)
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z := by
    exact ContinuousLinearMap.hasFDerivAt
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  have h2 := HasDerivAt.comp_hasFDerivAt z (Real.hasDerivAt_arctan (z 1)) h1
  have h3 := (((hasFDerivAt_const a z).add h2).sub h1).smul_const
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have h4 := (hasFDerivAt_id z).add h3
  have e : stretchLin (1 / (1 + z 1 ^ 2)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) + (1 / (1 + z 1 ^ 2)) •
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) -
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
            (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
    ext v i
    fin_cases i
    · simp [stretchLin]
    · simp [stretchLin]
      ring
  rw [e]
  exact h4

/-- The map `(x₀, x₁) ↦ (x₀, a + arctan x₁)` of the closed half-plane. -/
def squash (a : ℝ) (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨squashPlane a x.1, by rw [squashPlane_apply_zero]; exact x.2⟩

/-- The first coordinate of the image of a point under `(x₀, x₁) ↦ (x₀, a + arctan x₁)`. -/
theorem squash_val_zero (a : ℝ) (x : EuclideanHalfSpace 2) : (squash a x).val 0 = x.val 0 :=
  squashPlane_apply_zero a x.1

/-- The second coordinate of the image of a point under `(x₀, x₁) ↦ (x₀, a + arctan x₁)`. -/
theorem squash_val_one (a : ℝ) (x : EuclideanHalfSpace 2) :
    (squash a x).val 1 = a + Real.arctan (x.val 1) :=
  squashPlane_apply_one a x.1

/-- Read through the model, the map `(x₀, x₁) ↦ (x₀, a + arctan x₁)` of the half-plane is the
map of the plane. -/
theorem model_squash (a : ℝ) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ range (𝓡∂ 2)) :
    (𝓡∂ 2) (squash a ((𝓡∂ 2).symm y)) = squashPlane a y := by
  obtain ⟨x, rfl⟩ := hy
  rw [(𝓡∂ 2).left_inv]
  rfl

/-- The map `(x₀, x₁) ↦ (x₀, a + arctan x₁)` of the half-plane is continuous. -/
theorem continuous_squash (a : ℝ) : Continuous (squash a) :=
  ((contDiff_squashPlane a).continuous.comp continuous_subtype_val).subtype_mk _

/-- The map `(x₀, x₁) ↦ (x₀, a + arctan x₁)` of the half-plane is smooth. -/
theorem contMDiff_squash (a : ℝ) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (squash a) := by
  rw [Manifold.contMDiff_modelSpace_iff]
  exact (contDiff_squashPlane a).contDiffOn.congr fun y hy => model_squash a hy

/-- The map `(x₀, x₁) ↦ (x₀, a + arctan x₁)` of the half-plane preserves the standard
orientation. -/
theorem preserves_squash (a : ℝ) :
    halfPlaneOrientation.Preserves halfPlaneOrientation (squash a) := by
  refine (Manifold.Orientation.preserves_ofModel_iff _ (continuous_squash a)
    ((contDiff_squashPlane a).differentiable (by simp)) fun y hy => model_squash a hy).2
    fun x => ?_
  rw [(hasFDerivAt_squashPlane a _).fderiv, det_stretchLin]
  positivity

/-- The map `(x₀, x₁) ↦ (x₀, a + arctan x₁)` of the half-plane is injective. -/
theorem injective_squash (a : ℝ) : Function.Injective (squash a) := by
  intro x y h
  have h0 : x.val 0 = y.val 0 := by
    rw [← squash_val_zero a x, ← squash_val_zero a y, h]
  have h1 : a + Real.arctan (x.val 1) = a + Real.arctan (y.val 1) := by
    rw [← squash_val_one a x, ← squash_val_one a y, h]
  exact ext_val h0 (Real.arctan_injective (add_left_cancel h1))

/-- The map `(x₀, x₁) ↦ (x₀, a + arctan x₁)` sends the origin to the boundary point `(0, a)`. -/
theorem squash_zero (a : ℝ) : squash a 0 = bd a := by
  have h0 : ∀ i : Fin 2, (0 : EuclideanHalfSpace 2).val i = 0 := fun i => rfl
  refine ext_val ?_ ?_
  · rw [squash_val_zero, h0]
    simp [bd]
  · rw [squash_val_one, h0, Real.arctan_zero]
    simp [bd]

/-- The second coordinate of the image of a point under `(x₀, x₁) ↦ (x₀, a + arctan x₁)` lies
strictly between `a - 2` and `a + 2`. -/
theorem abs_squash_val_one_sub_lt (a : ℝ) (x : EuclideanHalfSpace 2) :
    |(squash a x).val 1 - a| < 2 := by
  rw [squash_val_one, add_sub_cancel_left, abs_lt]
  have h1 := Real.neg_pi_div_two_lt_arctan (x.val 1)
  have h2 := Real.arctan_lt_pi_div_two (x.val 1)
  have h3 := Real.pi_le_four
  constructor <;> linarith

/-! ### The standard half-disc and the half-plane without the origin -/

/-- The standard half-disc is compact. -/
theorem isCompact_standardHalfDisc : IsCompact standardHalfDisc := by
  have hcl : Topology.IsClosedEmbedding
      (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) :=
    Topology.IsClosedEmbedding.subtypeVal
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous)
  have hK : IsCompact {z : EuclideanSpace ℝ (Fin 2) | ∀ k, |z k| ≤ 3} := by
    have h1 : IsCompact (Set.pi univ fun _ : Fin 2 => Icc (-3 : ℝ) 3) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have h2 := h1.image (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ))
    have e : {z : EuclideanSpace ℝ (Fin 2) | ∀ k, |z k| ≤ 3} =
        WithLp.toLp 2 '' Set.pi univ fun _ : Fin 2 => Icc (-3 : ℝ) 3 := by
      ext z
      constructor
      · intro h
        exact ⟨z.ofLp, fun k _ => abs_le.1 (h k), rfl⟩
      · rintro ⟨w, hw, rfl⟩ k
        exact abs_le.2 (hw k (mem_univ k))
    rw [e]
    exact h2
  exact hcl.isCompact_preimage hK

/-- The point `(f a, g a)` of the half-plane depends continuously on `a` when `f ≥ 0` and `g`
are continuous. -/
theorem continuous_pt {α : Type*} [TopologicalSpace α] {f g : α → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ a, 0 ≤ f a) : Continuous fun a => pt (f a) (g a) (h a) := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact hf
  · exact hg

/-- The half-plane without the origin is connected: every point of it is joined to the point
`(1, 0)` by a segment that misses the origin. -/
theorem isPreconnected_compl_zero : IsPreconnected ({0}ᶜ : Set (EuclideanHalfSpace 2)) := by
  have h10 : pt 1 0 zero_le_one ≠ 0 := ne_zero_of_val (Or.inl (by simp))
  refine isPreconnected_of_forall (pt 1 0 zero_le_one) fun y hy => ?_
  have hy0 : 0 ≤ y.val 0 := y.2
  have hcont : Continuous fun τ : ℝ =>
      pt (max (1 - τ + τ * y.val 0) 0) (τ * y.val 1) (le_max_right _ _) :=
    continuous_pt ((by fun_prop : Continuous fun τ : ℝ => 1 - τ + τ * y.val 0).max
      continuous_const) (by fun_prop) _
  refine ⟨(fun τ : ℝ => pt (max (1 - τ + τ * y.val 0) 0) (τ * y.val 1) (le_max_right _ _)) ''
    Icc (0 : ℝ) 1, ?_, ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩, ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩,
    isPreconnected_Icc.image _ hcont.continuousOn⟩
  · rintro _ ⟨τ, hτ, rfl⟩
    have hnn : 0 ≤ 1 - τ + τ * y.val 0 := by nlinarith [hτ.1, hτ.2]
    by_cases h1 : τ = 1
    · subst h1
      rcases val_ne_zero_of_ne hy with h | h
      · exact ne_zero_of_val (Or.inl (by
          rw [pt_val_zero, max_eq_left hnn]
          simpa using h))
      · exact ne_zero_of_val (Or.inr (by
          rw [pt_val_one]
          simpa using h))
    · refine ne_zero_of_val (Or.inl ?_)
      rw [pt_val_zero, max_eq_left hnn]
      have hlt : τ < 1 := lt_of_le_of_ne hτ.2 h1
      nlinarith [hτ.1]
  · exact ext_val (by simp) (by simp)
  · exact ext_val (by simp [hy0]) (by simp)

/-- The origin is not an isolated point of the half-plane. -/
theorem neBot_nhdsNE_zero : (𝓝[≠] (0 : EuclideanHalfSpace 2)).NeBot := by
  have hcont : Continuous fun τ : ℝ => pt |τ| 0 (abs_nonneg τ) :=
    continuous_pt continuous_abs continuous_const _
  have h0 : pt |(0 : ℝ)| 0 (abs_nonneg 0) = 0 := ext_val (by simp; rfl) (by simp; rfl)
  have ht : Filter.Tendsto (fun τ : ℝ => pt |τ| 0 (abs_nonneg τ)) (𝓝[>] (0 : ℝ))
      (𝓝[≠] (0 : EuclideanHalfSpace 2)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [h0] at h1
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact ne_zero_of_val (Or.inl (by
        rw [pt_val_zero]
        exact (abs_pos.2 (ne_of_gt hτ)).ne'))
  exact ht.neBot

/-! ### The surface with two boundary punctures -/

/-- The half-plane without the line `x₁ = 0` and without the two boundary points `(0, 2)` and
`(0, -2)`, as an open subset of the half-plane.  It has two components, `x₁ > 0` and `x₁ < 0`,
and each of them has a boundary puncture. -/
def surface : TopologicalSpace.Opens (EuclideanHalfSpace 2) :=
  ⟨{x | x.val 1 ≠ 0 ∧ x ≠ bd 2 ∧ x ≠ bd (-2)}, by
    have : T1Space (EuclideanHalfSpace 2) :=
      inferInstanceAs (T1Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
    exact (isOpen_ne_fun continuous_val_one continuous_const).inter
      (isOpen_compl_singleton.inter isOpen_compl_singleton)⟩

/-- The point `(1, 1)` of the surface. -/
def base : surface :=
  ⟨pt 1 1 zero_le_one, by
    refine ⟨by simp, fun h => ?_, fun h => ?_⟩
    · have h0 := congrArg (fun x : EuclideanHalfSpace 2 => x.val 0) h
      simp [bd] at h0
    · have h0 := congrArg (fun x : EuclideanHalfSpace 2 => x.val 0) h
      simp [bd] at h0⟩

/-- For `a = 2` and `a = -2` the map `(x₀, x₁) ↦ (x₀, a + arctan x₁)` sends every point other
than the origin into the surface, on the side of the point `(0, a)`. -/
theorem squash_mem_surface {a : ℝ} (ha : a = 2 ∨ a = -2) {x : EuclideanHalfSpace 2}
    (hx : x ≠ 0) : squash a x ∈ surface := by
  have hlt := abs_squash_val_one_sub_lt a x
  rw [abs_lt] at hlt
  have hne : squash a x ≠ bd a := by
    rw [← squash_zero a]
    exact fun h => hx (injective_squash a h)
  have hbd : ∀ b : ℝ, (squash a x).val 1 ≠ b → squash a x ≠ bd b := by
    intro b hb h
    refine hb ?_
    rw [h]
    simp [bd]
  rcases ha with rfl | rfl
  · exact ⟨by linarith [hlt.1], hne, hbd _ (by linarith [hlt.1])⟩
  · exact ⟨by linarith [hlt.2], hbd _ (by linarith [hlt.2]), hne⟩

/-- The chart of the surface at its puncture `(0, a)`, for `a = 2` and `a = -2`: the map
`(x₀, x₁) ↦ (x₀, a + arctan x₁)`. -/
def chart (a : ℝ) (x : EuclideanHalfSpace 2) : surface :=
  toOpens surface base (squash a x)

/-- Away from the origin the chart at `(0, a)` is the map `(x₀, x₁) ↦ (x₀, a + arctan x₁)`. -/
theorem coe_chart {a : ℝ} (ha : a = 2 ∨ a = -2) {x : EuclideanHalfSpace 2} (hx : x ≠ 0) :
    (chart a x : EuclideanHalfSpace 2) = squash a x :=
  coe_toOpens (squash_mem_surface ha hx)

/-- The points of the surface on the side of the puncture `(0, a)`, for `a = 2` and `a = -2`:
those whose second coordinate has the sign of `a`, and differs from `a` by less than `2`. -/
theorem mul_chart_val_one_pos {a : ℝ} (ha : a = 2 ∨ a = -2) {x : EuclideanHalfSpace 2}
    (hx : x ≠ 0) : 0 < a * (chart a x : EuclideanHalfSpace 2).val 1 := by
  rw [coe_chart ha hx]
  have hlt := abs_squash_val_one_sub_lt a x
  rw [abs_lt] at hlt
  rcases ha with rfl | rfl
  · nlinarith [hlt.1]
  · nlinarith [hlt.2]

/-- A continuous map of the half-plane to the surface which sends exactly the boundary line to
the boundary maps the boundary line into one of the four boundary edges: the second coordinates
of the images of two boundary points lie on the same side of each of `0`, `2` and `-2`. -/
theorem sub_mul_sub_pos {ψ : EuclideanHalfSpace 2 → surface} (hc : Continuous ψ)
    (hb : ∀ x, ψ x ∈ (𝓡∂ 2).boundary surface ↔ x.val 0 = 0) {c : ℝ}
    (hcc : c = 0 ∨ c = 2 ∨ c = -2) (s s' : ℝ) :
    0 < ((ψ (bd s) : EuclideanHalfSpace 2).val 1 - c) *
      ((ψ (bd s') : EuclideanHalfSpace 2).val 1 - c) := by
  have hg : Continuous fun s : ℝ => (ψ (bd s) : EuclideanHalfSpace 2).val 1 - c :=
    (continuous_val_one.comp (continuous_subtype_val.comp (hc.comp continuous_bd))).sub
      continuous_const
  have hne : ∀ s : ℝ, (ψ (bd s) : EuclideanHalfSpace 2).val 1 - c ≠ 0 := by
    intro s h1
    have h0 : (ψ (bd s) : EuclideanHalfSpace 2).val 0 = 0 :=
      (mem_boundary_opens_iff _).1 ((hb (bd s)).2 (by simp [bd]))
    have h2 : (ψ (bd s) : EuclideanHalfSpace 2) = bd c :=
      ext_val (by simpa [bd] using h0) (by simpa [bd] using sub_eq_zero.1 h1)
    have hmem := (ψ (bd s)).2
    rcases hcc with rfl | rfl | rfl
    · exact hmem.1 (by linarith)
    · exact hmem.2.1 h2
    · exact hmem.2.2 h2
  have hpre := isPreconnected_range hg
  by_contra hneg
  have hlt : ((ψ (bd s) : EuclideanHalfSpace 2).val 1 - c) *
      ((ψ (bd s') : EuclideanHalfSpace 2).val 1 - c) < 0 :=
    lt_of_le_of_ne (not_lt.1 hneg) (mul_ne_zero (hne s) (hne s'))
  rcases mul_neg_iff.1 hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨u, hu⟩ := hpre.Icc_subset ⟨s', rfl⟩ ⟨s, rfl⟩ ⟨h2.le, h1.le⟩
    exact hne u hu
  · obtain ⟨u, hu⟩ := hpre.Icc_subset ⟨s, rfl⟩ ⟨s', rfl⟩ ⟨h1.le, h2.le⟩
    exact hne u hu

/-- A subset of the surface that contains boundary points on both sides of one of the levels
`0`, `2`, `-2` is not the image of any set under a continuous map of the half-plane that sends
exactly the boundary line to the boundary. -/
theorem image_ne_of_sub_mul_sub_neg {ψ : EuclideanHalfSpace 2 → surface} (hc : Continuous ψ)
    (hb : ∀ x, ψ x ∈ (𝓡∂ 2).boundary surface ↔ x.val 0 = 0) (C : Set (EuclideanHalfSpace 2))
    {A : Set surface} {p q : surface} (hp : p ∈ A) (hq : q ∈ A)
    (hp0 : (p : EuclideanHalfSpace 2).val 0 = 0) (hq0 : (q : EuclideanHalfSpace 2).val 0 = 0)
    {c : ℝ} (hcc : c = 0 ∨ c = 2 ∨ c = -2)
    (hpq : ((p : EuclideanHalfSpace 2).val 1 - c) * ((q : EuclideanHalfSpace 2).val 1 - c) < 0) :
    ψ '' C ≠ A := by
  intro he
  rw [← he] at hp hq
  obtain ⟨x, -, rfl⟩ := hp
  obtain ⟨y, -, rfl⟩ := hq
  have hx : x = bd (x.val 1) :=
    ext_val (by simpa [bd] using (hb x).1 ((mem_boundary_opens_iff _).2 hp0)) (by simp [bd])
  have hy : y = bd (y.val 1) :=
    ext_val (by simpa [bd] using (hb y).1 ((mem_boundary_opens_iff _).2 hq0)) (by simp [bd])
  have hpos := sub_mul_sub_pos hc hb hcc (x.val 1) (y.val 1)
  rw [← hx, ← hy] at hpos
  exact lt_asymm hpos hpq

/-- A map to the surface that is continuous away from the origin sends the half-plane without
the origin into one of the two components of the surface. -/
theorem forall_pos_or_forall_neg {ψ : EuclideanHalfSpace 2 → surface}
    (hc : ContinuousOn ψ {0}ᶜ) :
    (∀ x ≠ 0, 0 < (ψ x : EuclideanHalfSpace 2).val 1) ∨
      ∀ x ≠ 0, (ψ x : EuclideanHalfSpace 2).val 1 < 0 := by
  have hg : ContinuousOn (fun x => (ψ x : EuclideanHalfSpace 2).val 1) {0}ᶜ :=
    continuous_val_one.comp_continuousOn (continuous_subtype_val.comp_continuousOn hc)
  have hpre := isPreconnected_compl_zero.image _ hg
  have hne : ∀ x : EuclideanHalfSpace 2, (ψ x : EuclideanHalfSpace 2).val 1 ≠ 0 :=
    fun x => (ψ x).2.1
  by_cases h : ∀ x ≠ 0, 0 < (ψ x : EuclideanHalfSpace 2).val 1
  · exact Or.inl h
  · right
    intro y hy
    by_contra hy'
    refine h fun x hx => ?_
    by_contra hx'
    obtain ⟨z, -, hz⟩ := hpre.Icc_subset ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      ⟨not_lt.1 hx', not_lt.1 hy'⟩
    exact hne z hz

/-! ### The charts at the two punctures -/

/-- The value of `arctan` at `1` is positive. -/
theorem arctan_one_pos : 0 < Real.arctan 1 := by
  rw [Real.arctan_one]
  positivity

/-- For `a = 2` and `a = -2` the map `(x₀, x₁) ↦ (x₀, a + arctan x₁)` is an
orientation-preserving chart of the surface at its boundary puncture `(0, a)`: the image of the
standard curve joins the two boundary edges that end at the puncture, so it cuts off no
half-disc. -/
theorem isOrientedCorner_chart {a : ℝ} (ha : a = 2 ∨ a = -2) :
    IsOrientedCorner (halfPlaneOrientation.restrictOpens surface) (chart a) := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  refine ⟨?_, fun x hx => ?_, ?_, fun x hx => ?_, ?_⟩
  · exact contMDiffOn_toOpens.comp (contMDiff_squash a).contMDiffOn
      fun x hx => squash_mem_surface ha hx
  · have hmem := squash_mem_surface ha hx
    exact Manifold.Orientation.PreservesAt.comp (preservesAt_toOpens halfPlaneOrientation hmem)
      (preserves_squash a x)
      (((contMDiffOn_toOpens _ hmem).contMDiffAt (surface.isOpen.mem_nhds hmem)).mdifferentiableAt
        (by simp))
      ((contMDiff_squash a).mdifferentiableAt (by simp))
  · have hval : (Subtype.val : surface → EuclideanHalfSpace 2) ∘
        (standardHalfDisc \ {0}).domRestrict (chart a) =
          standardHalfDisc.domRestrict (squash a) ∘ Set.inclusion sdiff_subset := by
      funext x
      exact coe_chart ha x.2.2
    have hcont : Continuous ((standardHalfDisc \ {0}).domRestrict (chart a)) := by
      refine continuous_induced_rng.2 ?_
      rw [hval]
      exact ((continuous_squash a).comp continuous_subtype_val).comp (continuous_inclusion _)
    have : CompactSpace standardHalfDisc :=
      isCompact_iff_compactSpace.1 isCompact_standardHalfDisc
    have hemb : Topology.IsEmbedding (standardHalfDisc.domRestrict (squash a)) :=
      (((continuous_squash a).comp continuous_subtype_val).isClosedEmbedding
        ((injective_squash a).comp Subtype.val_injective)).isEmbedding
    refine ⟨Topology.IsEmbedding.of_comp hcont continuous_subtype_val ?_, ?_⟩
    · rw [hval]
      exact hemb.comp (Topology.IsEmbedding.inclusion sdiff_subset)
    · have hr : range ((standardHalfDisc \ {0}).domRestrict (chart a)) =
          (Subtype.val : surface → EuclideanHalfSpace 2) ⁻¹' (squash a '' standardHalfDisc) := by
        ext y
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x, x.2.1, (coe_chart ha x.2.2).symm⟩
        · rintro ⟨x, hx, hxy⟩
          have hx0 : x ≠ 0 := by
            rintro rfl
            rw [squash_zero] at hxy
            rcases ha with rfl | rfl
            · exact y.2.2.1 hxy.symm
            · exact y.2.2.2 hxy.symm
          exact ⟨⟨x, hx, hx0⟩, Subtype.ext ((coe_chart ha hx0).trans hxy)⟩
      rw [hr]
      exact (isCompact_standardHalfDisc.image (continuous_squash a)).isClosed.preimage
        continuous_subtype_val
  · rw [mem_boundary_opens_iff, coe_chart ha hx, squash_val_zero]
  · rintro ⟨ψ', hψ', he⟩
    have hne : ∀ b : ℝ, b ≠ 0 → bd b ≠ 0 := fun b hb =>
      ne_zero_of_val (Or.inr (by simpa [bd] using hb))
    have hmem : ∀ b : ℝ, b ^ 2 = 1 → chart a (bd b) ∈ chart a '' cornerCurve := by
      intro b hb
      refine mem_image_of_mem (chart a) ?_
      change 4 * (bd b).val 0 = 1 - (bd b).val 1 ^ 2
      simp only [bd, pt_val_zero, pt_val_one, hb]
      norm_num
    have h0 : ∀ b : ℝ, b ≠ 0 → (chart a (bd b) : EuclideanHalfSpace 2).val 0 = 0 := by
      intro b hb
      rw [coe_chart ha (hne b hb), squash_val_zero]
      simp [bd]
    have h1 : ∀ b : ℝ, b ≠ 0 →
        (chart a (bd b) : EuclideanHalfSpace 2).val 1 - a = Real.arctan b := by
      intro b hb
      rw [coe_chart ha (hne b hb), squash_val_one]
      simp [bd]
    refine image_ne_of_sub_mul_sub_neg hψ'.1.continuous hψ'.2.2.2 cornerCurve
      (hmem 1 (by norm_num)) (hmem (-1) (by norm_num)) (h0 1 one_ne_zero)
      (h0 (-1) (by norm_num)) (c := a) (Or.inr ha) ?_ he
    rw [h1 1 one_ne_zero, h1 (-1) (by norm_num), Real.arctan_neg]
    nlinarith [arctan_one_pos]

/-! ### The corner arcs at the two punctures -/

/-- The corner curve at the puncture `(0, a)`: the curve
`t ↦ (t (1 - t), a + arctan (2 t - 1))`, the image of the arc of parabola under the chart.  It
goes around the puncture from the boundary point `(0, a - π/4)` to the boundary point
`(0, a + π/4)`. -/
def arcCurve (a : ℝ) (t : ℝ) : surface :=
  chart a (arch (fun t => 2 * t - 1) t)

/-- The first coordinate of a point of the corner curve at `(0, a)`. -/
theorem arcCurve_val_zero {a : ℝ} (ha : a = 2 ∨ a = -2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (arcCurve a t : EuclideanHalfSpace 2).val 0 = t * (1 - t) := by
  rw [arcCurve, coe_chart ha (arch_ne_zero t), squash_val_zero, arch_val_zero,
    max_eq_left (mul_nonneg ht.1 (by linarith [ht.2]))]

/-- The second coordinate of a point of the corner curve at `(0, a)`. -/
theorem arcCurve_val_one {a : ℝ} (ha : a = 2 ∨ a = -2) (t : ℝ) :
    (arcCurve a t : EuclideanHalfSpace 2).val 1 = a + Real.arctan (2 * t - 1) := by
  rw [arcCurve, coe_chart ha (arch_ne_zero t), squash_val_one, arch_val_one]

/-- The corner curve at `(0, a)` is injective. -/
theorem injective_arcCurve {a : ℝ} (ha : a = 2 ∨ a = -2) : Function.Injective (arcCurve a) := by
  intro t t' e
  have h := congrArg (fun y : surface => (y : EuclideanHalfSpace 2).val 1) e
  simp only [arcCurve_val_one ha] at h
  have h2 := Real.arctan_injective (add_left_cancel h)
  linarith

/-- The corner curves at the two punctures do not meet: they lie in different components of the
surface. -/
theorem arcCurve_two_ne (t t' : ℝ) : arcCurve 2 t ≠ arcCurve (-2) t' := by
  intro e
  have h1 := mul_chart_val_one_pos (a := 2) (Or.inl rfl) (arch_ne_zero t)
  have h2 := mul_chart_val_one_pos (a := -2) (Or.inr rfl) (arch_ne_zero t')
  have h := congrArg (fun y : surface => (y : EuclideanHalfSpace 2).val 1) e
  change (chart 2 (arch (fun t => 2 * t - 1) t) : EuclideanHalfSpace 2).val 1 =
    (chart (-2) (arch (fun t => 2 * t - 1) t') : EuclideanHalfSpace 2).val 1 at h
  rw [h] at h1
  linarith

/-- The corner curve at `(0, a)` is smooth on `[0, 1]`. -/
theorem contMDiffOn_arcCurve {a : ℝ} (ha : a = 2 ∨ a = -2) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (arcCurve a) (Icc 0 1) := by
  have hg : ContDiff ℝ ∞ fun t : ℝ => 2 * t - 1 := by fun_prop
  intro t ht
  refine contMDiffWithinAt_opens_of_coe ?_
  exact (((contMDiff_squash a).comp_contMDiffOn (contMDiffOn_arch hg)) t ht).congr
    (fun s _ => coe_chart ha (arch_ne_zero s)) (coe_chart ha (arch_ne_zero t))

/-- The corner curve at `(0, a)` is continuous on `[0, 1]`. -/
theorem continuousOn_arcCurve {a : ℝ} (ha : a = 2 ∨ a = -2) :
    ContinuousOn (arcCurve a) (Icc 0 1) :=
  (contMDiffOn_arcCurve ha).continuousOn

/-- The corner curve at `(0, a)` meets the boundary exactly at its two ends. -/
theorem arcCurve_mem_boundary_iff {a : ℝ} (ha : a = 2 ∨ a = -2) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    arcCurve a t ∈ (𝓡∂ 2).boundary surface ↔ t = 0 ∨ t = 1 := by
  rw [mem_boundary_opens_iff, arcCurve_val_zero ha ht, mul_eq_zero, sub_eq_zero]
  exact or_congr Iff.rfl eq_comm

/-- The corner curve at `(0, a)` has nonzero velocity on `[0, 1]`. -/
theorem mfderivWithin_arcCurve_ne_zero {a : ℝ} (ha : a = 2 ∨ a = -2) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (arcCurve a) (Icc 0 1) t ≠ 0 := by
  have hπ : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ)
      (fun y : surface => (y : EuclideanHalfSpace 2).val 1) (arcCurve a t) :=
    (Manifold.mdifferentiableAt_halfSpace_coord 1 _).comp _
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  have h0 : HasDerivAt (fun s : ℝ => 2 * s - 1) (2 * 1) t :=
    ((hasDerivAt_id t).const_mul 2).sub_const 1
  have h0' := HasDerivAt.comp (h := fun s : ℝ => 2 * s - 1) t
    (Real.hasDerivAt_arctan (2 * t - 1)) h0
  have h1 : HasDerivAt (fun s : ℝ => a + Real.arctan (2 * s - 1))
      (1 / (1 + (2 * t - 1) ^ 2) * (2 * 1)) t := h0'.const_add a
  have h2 : (fun y : surface => (y : EuclideanHalfSpace 2).val 1) ∘ arcCurve a =
      fun s : ℝ => a + Real.arctan (2 * s - 1) := funext (arcCurve_val_one ha)
  refine Manifold.mfderivWithin_ne_zero_of_comp (c := 1 / (1 + (2 * t - 1) ^ 2) * (2 * 1)) hπ
    ((contMDiffOn_arcCurve ha).mdifferentiableOn (by simp) t ht)
    (uniqueDiffOn_Icc zero_lt_one t ht) ?_ (by positivity)
  rw [h2]
  exact h1.hasDerivWithinAt

/-- The two corner curves of the surface: the one at `(0, 2)` and the one at `(0, -2)`. -/
def pairCurve : Fin 2 → ℝ → surface :=
  ![arcCurve 2, arcCurve (-2)]

/-- The heights of the two corner arcs: the first rises from `0` to `1`, and the second from
`2` to `3`. -/
def pairHeight : Fin 2 → ℝ → ℝ :=
  ![fun t => t, fun t => 2 + t]

/-- The vertical bands of half-width `1/4` over the two corner curves form a boundary tangle of
the thickened surface. -/
theorem isTangleParam_twoCorners :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary surface) (fun i : Fin 0 => i.elim0)
      (fun j : Fin 2 => verticalBand (pairCurve j) (pairHeight j) (1 / 4)) := by
  have h2 : (2 : ℝ) = 2 ∨ (2 : ℝ) = -2 := Or.inl rfl
  have hm2 : (-2 : ℝ) = 2 ∨ (-2 : ℝ) = -2 := Or.inr rfl
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine isTangleParam_verticalArcs (r := fun _ => 1 / 4) (isBandFamily_fin_zero _ _) ?_
    (Fin.forall_fin_two.2 ⟨contMDiffOn_arcCurve h2, contMDiffOn_arcCurve hm2⟩)
    (Fin.forall_fin_two.2 ⟨fun t ht => mfderivWithin_arcCurve_ne_zero h2 ht,
      fun t ht => mfderivWithin_arcCurve_ne_zero hm2 ht⟩)
    (Fin.forall_fin_two.2 ⟨contDiffOn_id, ?_⟩) (fun _ => by norm_num) ?_
    (Fin.forall_fin_two.2 ⟨fun t ht => arcCurve_mem_boundary_iff h2 ht,
      fun t ht => arcCurve_mem_boundary_iff hm2 ht⟩)
    (Fin.forall_fin_two.2 ⟨⟨(arcCurve_mem_boundary_iff h2 h0).2 (Or.inl rfl),
      (arcCurve_mem_boundary_iff h2 h1).2 (Or.inr rfl)⟩,
      ⟨(arcCurve_mem_boundary_iff hm2 h0).2 (Or.inl rfl),
      (arcCurve_mem_boundary_iff hm2 h1).2 (Or.inr rfl)⟩⟩) ?_
  · rw [bandSet_fin_zero]
    exact disjoint_bot_left
  · exact (contDiff_const.add contDiff_id).contDiffOn
  · intro j j' t ht t' ht' h
    fin_cases j <;> fin_cases j'
    · exact Or.inl ⟨rfl, injective_arcCurve h2 h⟩
    · exact absurd h (arcCurve_two_ne t t')
    · exact absurd h.symm (arcCurve_two_ne t' t)
    · exact Or.inl ⟨rfl, injective_arcCurve hm2 h⟩
  · intro j j' t ht t' ht' _
    rw [lt_abs]
    fin_cases j <;> fin_cases j' <;> rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;>
      norm_num [pairHeight]

section TwoCorners

variable {L : Type*} (μ ν : L)

/-- The two corner arcs of the surface as a stated tangle: the vertical ribbon of half-width
`1/4` over the corner curve at the puncture `(0, 2)`, rising from the height `0` to the height
`1`, with the label `μ` at both ends, and the one over the corner curve at the puncture
`(0, -2)`, rising from the height `2` to the height `3`, with the label `ν` at both ends. -/
def twoCorners : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary surface) L :=
  ⟨(bandSystemSet (fun i : Fin 0 => i.elim0)
      (fun j : Fin 2 => verticalBand (pairCurve j) (pairHeight j) (1 / 4)),
    bandEnds (fun j : Fin 2 => verticalBand (pairCurve j) (pairHeight j) (1 / 4))
      (fun j _ => ![μ, ν] j)),
    ⟨0, 2, fun i => i.elim0,
      fun j => verticalBand (pairCurve j) (pairHeight j) (1 / 4), fun j _ => ![μ, ν] j,
      isTangleParam_twoCorners, rfl, rfl⟩⟩

/-- The points of the two corner arcs: those over a point `arcCurve 2 t` whose height differs
from `t` by at most `1/4`, and those over a point `arcCurve (-2) t` whose height differs from
`2 + t` by at most `1/4`. -/
theorem mem_twoCorners_bands (p : surface × ℝ) :
    p ∈ (twoCorners μ ν).1.1 ↔
      (∃ t ∈ Icc (0 : ℝ) 1, p.1 = arcCurve 2 t ∧ |p.2 - t| ≤ 1 / 4) ∨
        ∃ t ∈ Icc (0 : ℝ) 1, p.1 = arcCurve (-2) t ∧ |p.2 - (2 + t)| ≤ 1 / 4 := by
  change p ∈ bandSystemSet (fun i : Fin 0 => i.elim0)
    (fun j : Fin 2 => verticalBand (pairCurve j) (pairHeight j) (1 / 4)) ↔ _
  rw [bandSystemSet, bandSet_fin_zero, empty_union, arcBandSet, mem_iUnion, Fin.exists_fin_two]
  refine or_congr ?_ ?_
  · change p ∈ verticalBand (arcCurve 2) (fun t => t) (1 / 4) '' bandRect ↔ _
    rw [image_verticalBand_bandRect _ _ (by norm_num)]
    rfl
  · change p ∈ verticalBand (arcCurve (-2)) (fun t => 2 + t) (1 / 4) '' bandRect ↔ _
    rw [image_verticalBand_bandRect _ _ (by norm_num)]
    rfl

/-- An end of the two corner arcs with the label `l` lies over the corner curve at `(0, 2)` and
`μ = l`, or over the corner curve at `(0, -2)` and `ν = l`. -/
theorem cases_of_mem_twoCorners_ends {l : L} {p : surface × ℝ}
    (hp : p ∈ (twoCorners μ ν).1.2 l) :
    (μ = l ∧ p.1 ∈ arcCurve 2 '' Icc (0 : ℝ) 1) ∨
      (ν = l ∧ p.1 ∈ arcCurve (-2) '' Icc (0 : ℝ) 1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨j, s, -, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩ := hp <;> fin_cases j
  · exact Or.inl ⟨h, 0, h0, rfl⟩
  · exact Or.inr ⟨h, 0, h0, rfl⟩
  · exact Or.inl ⟨h, 1, h1, rfl⟩
  · exact Or.inr ⟨h, 1, h1, rfl⟩

/-- The end of the corner arc at `(0, 2)` at the height `0` has the label `μ`. -/
theorem first_mem_twoCorners_ends :
    ((arcCurve 2 0, (0 : ℝ)) : surface × ℝ) ∈ (twoCorners μ ν).1.2 μ :=
  ⟨0, 0, ⟨by norm_num, by norm_num⟩, Or.inl ⟨rfl, Prod.ext rfl (by simp [pairHeight])⟩⟩

/-- The end of the corner arc at `(0, -2)` at the height `2` has the label `ν`. -/
theorem second_mem_twoCorners_ends :
    ((arcCurve (-2) 0, (2 : ℝ)) : surface × ℝ) ∈ (twoCorners μ ν).1.2 ν :=
  ⟨1, 0, ⟨by norm_num, by norm_num⟩, Or.inl ⟨rfl, Prod.ext rfl (by simp [pairHeight])⟩⟩

/-- The two corner arcs stand over the union of the two corner curves. -/
theorem fst_image_twoCorners :
    Prod.fst '' (twoCorners μ ν).1.1 =
      arcCurve 2 '' Icc (0 : ℝ) 1 ∪ arcCurve (-2) '' Icc (0 : ℝ) 1 := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases (mem_twoCorners_bands μ ν p).1 hp with ⟨t, ht, e, -⟩ | ⟨t, ht, e, -⟩
    · exact Or.inl ⟨t, ht, e.symm⟩
    · exact Or.inr ⟨t, ht, e.symm⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨(arcCurve 2 t, t), (mem_twoCorners_bands μ ν _).2 (Or.inl ⟨t, ht, rfl, ?_⟩), rfl⟩
      rw [sub_self, abs_zero]
      norm_num
    · refine ⟨(arcCurve (-2) t, 2 + t),
        (mem_twoCorners_bands μ ν _).2 (Or.inr ⟨t, ht, rfl, ?_⟩), rfl⟩
      rw [sub_self, abs_zero]
      norm_num

/-- The points of the two corner arcs over one point of the surface form an interval of the
vertical line. -/
theorem ordConnected_twoCorners (z : surface) :
    {h : ℝ | (z, h) ∈ (twoCorners μ ν).1.1}.OrdConnected := by
  have h2 : (2 : ℝ) = 2 ∨ (2 : ℝ) = -2 := Or.inl rfl
  have hm2 : (-2 : ℝ) = 2 ∨ (-2 : ℝ) = -2 := Or.inr rfl
  refine ⟨fun a ha b hb c hc => ?_⟩
  rcases (mem_twoCorners_bands μ ν _).1 ha with ⟨t, ht, e, ha'⟩ | ⟨t, ht, e, ha'⟩ <;>
    rcases (mem_twoCorners_bands μ ν _).1 hb with ⟨t', ht', e', hb'⟩ | ⟨t', ht', e', hb'⟩
  · have htt : t = t' := injective_arcCurve h2 (e.symm.trans e')
    subst htt
    refine (mem_twoCorners_bands μ ν _).2 (Or.inl ⟨t, ht, e, ?_⟩)
    rw [abs_le] at ha' hb' ⊢
    exact ⟨by linarith [ha'.1, hc.1], by linarith [hb'.2, hc.2]⟩
  · exact absurd (e.symm.trans e') (arcCurve_two_ne t t')
  · exact absurd (e'.symm.trans e) (arcCurve_two_ne t' t)
  · have htt : t = t' := injective_arcCurve hm2 (e.symm.trans e')
    subst htt
    refine (mem_twoCorners_bands μ ν _).2 (Or.inr ⟨t, ht, e, ?_⟩)
    rw [abs_le] at ha' hb' ⊢
    exact ⟨by linarith [ha'.1, hc.1], by linarith [hb'.2, hc.2]⟩

end TwoCorners

/-! ### The two corner arcs in the surface -/

/-- The arc of parabola `4 x₀ = 1 - x₁²` is the curve `t ↦ (t (1 - t), 2 t - 1)`, run through
on `[0, 1]`. -/
theorem cornerCurve_eq_image_arch :
    cornerCurve = arch (fun t => 2 * t - 1) '' Icc (0 : ℝ) 1 := by
  ext x
  constructor
  · intro hx
    have h1 : 4 * x.val 0 = 1 - x.val 1 ^ 2 := hx
    have hx0 : 0 ≤ x.val 0 := x.2
    have hb := abs_le_one_iff_mul_self_le_one.2 (by nlinarith : x.val 1 * x.val 1 ≤ 1)
    rw [abs_le] at hb
    have ht : (x.val 1 + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have h0 : 0 ≤ (x.val 1 + 1) / 2 * (1 - (x.val 1 + 1) / 2) :=
      mul_nonneg ht.1 (by linarith [ht.2])
    have hq : x = arch (fun t => 2 * t - 1) ((x.val 1 + 1) / 2) := by
      refine ext_val ?_ ?_
      · rw [arch_val_zero, max_eq_left h0]
        linarith
      · rw [arch_val_one]
        ring
    exact ⟨(x.val 1 + 1) / 2, ht, hq.symm⟩
  · rintro ⟨t, ht, rfl⟩
    have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    change 4 * (arch (fun t => 2 * t - 1) t).val 0 = 1 - (arch (fun t => 2 * t - 1) t).val 1 ^ 2
    rw [arch_val_zero, arch_val_one, max_eq_left h0]
    ring

/-- The corner arc at `(0, a)` is the image of the standard curve under the chart at
`(0, a)`. -/
theorem image_cornerCurve_chart (a : ℝ) :
    chart a '' cornerCurve = arcCurve a '' Icc (0 : ℝ) 1 := by
  rw [cornerCurve_eq_image_arch, image_image]
  rfl

/-- The corner arc at `(0, a)` is connected. -/
theorem isPreconnected_arc {a : ℝ} (ha : a = 2 ∨ a = -2) :
    IsPreconnected (arcCurve a '' Icc (0 : ℝ) 1) :=
  isPreconnected_Icc.image _ (continuousOn_arcCurve ha)

/-- The corner arc at `(0, a)` is closed. -/
theorem isClosed_arc {a : ℝ} (ha : a = 2 ∨ a = -2) : IsClosed (arcCurve a '' Icc (0 : ℝ) 1) := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  exact (isCompact_Icc.image_of_continuousOn (continuousOn_arcCurve ha)).isClosed

/-- The two corner arcs are disjoint. -/
theorem disjoint_arcs :
    Disjoint (arcCurve 2 '' Icc (0 : ℝ) 1) (arcCurve (-2) '' Icc (0 : ℝ) 1) := by
  rw [disjoint_left]
  rintro _ ⟨t, -, rfl⟩ ⟨t', -, e⟩
  exact arcCurve_two_ne t t' e.symm

/-- The component of a point of the corner arc at `(0, 2)` in the union of the two corner arcs
is this arc. -/
theorem connectedComponentIn_first {x : surface} (hx : x ∈ arcCurve 2 '' Icc (0 : ℝ) 1) :
    connectedComponentIn (arcCurve 2 '' Icc (0 : ℝ) 1 ∪ arcCurve (-2) '' Icc (0 : ℝ) 1) x =
      arcCurve 2 '' Icc (0 : ℝ) 1 :=
  connectedComponentIn_union_left (isPreconnected_arc (Or.inl rfl)) (isClosed_arc (Or.inl rfl))
    (isClosed_arc (Or.inr rfl)) disjoint_arcs hx

/-- The component of a point of the corner arc at `(0, -2)` in the union of the two corner arcs
is this arc. -/
theorem connectedComponentIn_second {x : surface} (hx : x ∈ arcCurve (-2) '' Icc (0 : ℝ) 1) :
    connectedComponentIn (arcCurve 2 '' Icc (0 : ℝ) 1 ∪ arcCurve (-2) '' Icc (0 : ℝ) 1) x =
      arcCurve (-2) '' Icc (0 : ℝ) 1 := by
  rw [union_comm]
  exact connectedComponentIn_union_left (isPreconnected_arc (Or.inr rfl))
    (isClosed_arc (Or.inr rfl)) (isClosed_arc (Or.inl rfl)) disjoint_arcs.symm hx

/-- The second coordinates of the two ends of the corner arc at `(0, a)`. -/
theorem arcCurve_ends_val_one {a : ℝ} (ha : a = 2 ∨ a = -2) :
    (arcCurve a 0 : EuclideanHalfSpace 2).val 1 = a - Real.arctan 1 ∧
      (arcCurve a 1 : EuclideanHalfSpace 2).val 1 = a + Real.arctan 1 := by
  rw [arcCurve_val_one ha, arcCurve_val_one ha]
  have e0 : (2 : ℝ) * 0 - 1 = -1 := by norm_num
  have e1 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
  rw [e0, e1, Real.arctan_neg]
  exact ⟨by ring, rfl⟩

/-- A corner arc of the surface joins the two boundary edges that end at its puncture: it is
not the image of any set under a continuous map of the half-plane that sends exactly the
boundary line to the boundary. -/
theorem image_ne_arc {a : ℝ} (ha : a = 2 ∨ a = -2) {ψ : EuclideanHalfSpace 2 → surface}
    (hc : Continuous ψ) (hb : ∀ x, ψ x ∈ (𝓡∂ 2).boundary surface ↔ x.val 0 = 0)
    (C : Set (EuclideanHalfSpace 2)) : ψ '' C ≠ arcCurve a '' Icc (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine image_ne_of_sub_mul_sub_neg hc hb C (p := arcCurve a 0) (q := arcCurve a 1)
    ⟨0, h0, rfl⟩ ⟨1, h1, rfl⟩ ?_ ?_ (c := a) (Or.inr ha) ?_
  · rw [arcCurve_val_zero ha h0]
    norm_num
  · rw [arcCurve_val_zero ha h1]
    norm_num
  · rw [(arcCurve_ends_val_one ha).1, (arcCurve_ends_val_one ha).2]
    nlinarith [arctan_one_pos]

/-- The union of the two corner arcs is a system of two disjoint properly embedded arcs of the
surface. -/
theorem exists_isRelMulticurve_arcs :
    ∃ P : Set surface, Surface.IsRelMulticurve (𝓡∂ 2) P
      (arcCurve 2 '' Icc (0 : ℝ) 1 ∪ arcCurve (-2) '' Icc (0 : ℝ) 1) := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have h2 : (2 : ℝ) = 2 ∨ (2 : ℝ) = -2 := Or.inl rfl
  have hm2 : (-2 : ℝ) = 2 ∨ (-2 : ℝ) = -2 := Or.inr rfl
  set γ : Fin 2 → unitInterval → surface :=
    ![fun t => arcCurve 2 t, fun t => arcCurve (-2) t] with hγ
  have hemb : ∀ j, Topology.IsEmbedding (γ j) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact ((continuousOn_iff_continuous_domRestrict.1
        (continuousOn_arcCurve h2)).isClosedEmbedding
        fun t t' h => Subtype.ext (injective_arcCurve h2 h)).isEmbedding
    · exact ((continuousOn_iff_continuous_domRestrict.1
        (continuousOn_arcCurve hm2)).isClosedEmbedding
        fun t t' h => Subtype.ext (injective_arcCurve hm2 h)).isEmbedding
  have hb : ∀ j t, γ j t ∈ (𝓡∂ 2).boundary surface ↔ t = 0 ∨ t = 1 := by
    refine Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩
    · change arcCurve 2 t ∈ (𝓡∂ 2).boundary surface ↔ t = 0 ∨ t = 1
      rw [arcCurve_mem_boundary_iff h2 t.2]
      exact or_congr (Subtype.ext_iff (a1 := t) (a2 := 0)).symm
        (Subtype.ext_iff (a1 := t) (a2 := 1)).symm
    · change arcCurve (-2) t ∈ (𝓡∂ 2).boundary surface ↔ t = 0 ∨ t = 1
      rw [arcCurve_mem_boundary_iff hm2 t.2]
      exact or_congr (Subtype.ext_iff (a1 := t) (a2 := 0)).symm
        (Subtype.ext_iff (a1 := t) (a2 := 1)).symm
  have hr0 : range (γ 0) = arcCurve 2 '' Icc (0 : ℝ) 1 := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  have hr1 : range (γ 1) = arcCurve (-2) '' Icc (0 : ℝ) 1 := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  refine ⟨{x | ∃ j, γ j 0 = x ∨ γ j 1 = x}, 0, 2, Fin.elim0, γ, fun i => i.elim0,
    fun j => ⟨hemb j, hb j⟩, fun i => i.elim0, ?_, fun i => i.elim0, ?_, rfl⟩
  · intro j j' hjj'
    fin_cases j <;> fin_cases j'
    · exact absurd rfl hjj'
    · change Disjoint (range (γ 0)) (range (γ 1))
      rw [hr0, hr1]
      exact disjoint_arcs
    · change Disjoint (range (γ 1)) (range (γ 0))
      rw [hr0, hr1]
      exact disjoint_arcs.symm
    · exact absurd rfl hjj'
  · rw [iUnion_of_empty, empty_union]
    ext z
    rw [mem_iUnion, Fin.exists_fin_two, hr0, hr1]
    rfl

section Order

variable {L : Type*} (μ ν : L)

/-- The second coordinate of a point of the two corner arcs over a boundary point is one of the
four values `2 - arctan 1`, `2 + arctan 1`, `-2 - arctan 1`, `-2 + arctan 1`. -/
theorem val_one_of_mem_twoCorners {p : surface × ℝ} (hp : p ∈ (twoCorners μ ν).1.1)
    (hp0 : (p.1 : EuclideanHalfSpace 2).val 0 = 0) :
    (p.1 : EuclideanHalfSpace 2).val 1 = 2 - Real.arctan 1 ∨
      (p.1 : EuclideanHalfSpace 2).val 1 = 2 + Real.arctan 1 ∨
      (p.1 : EuclideanHalfSpace 2).val 1 = -2 - Real.arctan 1 ∨
      (p.1 : EuclideanHalfSpace 2).val 1 = -2 + Real.arctan 1 := by
  have h2 : (2 : ℝ) = 2 ∨ (2 : ℝ) = -2 := Or.inl rfl
  have hm2 : (-2 : ℝ) = 2 ∨ (-2 : ℝ) = -2 := Or.inr rfl
  rcases (mem_twoCorners_bands μ ν p).1 hp with ⟨t, ht, e, -⟩ | ⟨t, ht, e, -⟩
  · rw [e, arcCurve_val_zero h2 ht] at hp0
    rw [e]
    rcases mul_eq_zero.1 hp0 with h0 | h0
    · subst h0
      exact Or.inl (arcCurve_ends_val_one h2).1
    · have h1 : t = 1 := by linarith
      subst h1
      exact Or.inr (Or.inl (arcCurve_ends_val_one h2).2)
  · rw [e, arcCurve_val_zero hm2 ht] at hp0
    rw [e]
    rcases mul_eq_zero.1 hp0 with h0 | h0
    · subst h0
      exact Or.inr (Or.inr (Or.inl (arcCurve_ends_val_one hm2).1))
    · have h1 : t = 1 := by linarith
      subst h1
      exact Or.inr (Or.inr (Or.inr (arcCurve_ends_val_one hm2).2))

/-- **The four ends of the two corner arcs lie on four different boundary edges.**  Two points
of the two corner arcs over boundary points whose second coordinates lie on the same side of
each of the levels `0`, `2` and `-2` lie over the same point. -/
theorem fst_eq_of_mem_twoCorners {p q : surface × ℝ} (hp : p ∈ (twoCorners μ ν).1.1)
    (hq : q ∈ (twoCorners μ ν).1.1) (hp0 : (p.1 : EuclideanHalfSpace 2).val 0 = 0)
    (hq0 : (q.1 : EuclideanHalfSpace 2).val 0 = 0)
    (hside : ∀ c : ℝ, c = 0 ∨ c = 2 ∨ c = -2 →
      0 < ((p.1 : EuclideanHalfSpace 2).val 1 - c) * ((q.1 : EuclideanHalfSpace 2).val 1 - c)) :
    p.1 = q.1 := by
  have hθ := arctan_one_pos
  have hθ2 : Real.arctan 1 < 2 := by
    have h1 := Real.arctan_lt_pi_div_two 1
    have h2 := Real.pi_le_four
    linarith
  have ha := hside 0 (Or.inl rfl)
  have hb := hside 2 (Or.inr (Or.inl rfl))
  have hc := hside (-2) (Or.inr (Or.inr rfl))
  have h1 : 0 < Real.arctan 1 * Real.arctan 1 := mul_pos hθ hθ
  have h2 : 0 < (2 - Real.arctan 1) * (2 + Real.arctan 1) := mul_pos (by linarith) (by linarith)
  have h3 : 0 < (2 - Real.arctan 1) * (2 - Real.arctan 1) := mul_pos (by linarith) (by linarith)
  have h4 : 0 < (2 + Real.arctan 1) * (2 + Real.arctan 1) := mul_pos (by linarith) (by linarith)
  refine Subtype.ext (ext_val (hp0.trans hq0.symm) ?_)
  rcases val_one_of_mem_twoCorners μ ν hp hp0 with h | h | h | h <;>
    rcases val_one_of_mem_twoCorners μ ν hq hq0 with h' | h' | h' | h' <;>
    rw [h, h'] at ha hb hc ⊢ <;> linarith

end Order

/-- **Which puncture a chart belongs to.**  Let `ψ` and `ψ'` be maps to the surface that are
continuous away from the origin, let the image of the standard curve under `ψ'` be the corner
arc at `(0, a)`, and let `ψ'` map all points near the origin into the image under `ψ` of the
standard half-disc without the origin.  Then `ψ` maps the half-plane without the origin into
the component of the surface that contains the puncture `(0, a)`. -/
theorem mul_val_one_pos_of_eventually {ψ ψ' : EuclideanHalfSpace 2 → surface}
    (hc : ContinuousOn ψ {0}ᶜ) (hc' : ContinuousOn ψ' {0}ᶜ)
    (hev : ∀ᶠ x in 𝓝[≠] (0 : EuclideanHalfSpace 2), ψ' x ∈ ψ '' (standardHalfDisc \ {0}))
    {a : ℝ} (ha : a = 2 ∨ a = -2) (himg : ψ' '' cornerCurve = arcCurve a '' Icc (0 : ℝ) 1) :
    ∀ x ≠ 0, 0 < a * (ψ x : EuclideanHalfSpace 2).val 1 := by
  have : (𝓝[≠] (0 : EuclideanHalfSpace 2)).NeBot := neBot_nhdsNE_zero
  -- the arc lies on the side of `a`
  have harc : ∀ y ∈ arcCurve a '' Icc (0 : ℝ) 1, 0 < a * (y : EuclideanHalfSpace 2).val 1 := by
    rintro _ ⟨t, -, rfl⟩
    exact mul_chart_val_one_pos ha (arch_ne_zero t)
  -- so does the image of `ψ'`
  have hapex : pt (1 / 4) 0 (by norm_num) ∈ cornerCurve := by
    change 4 * (pt (1 / 4) 0 (by norm_num)).val 0 = 1 - (pt (1 / 4) 0 (by norm_num)).val 1 ^ 2
    rw [pt_val_zero, pt_val_one]
    norm_num
  have hapex0 : pt (1 / 4) 0 (by norm_num) ≠ 0 := ne_zero_of_val (Or.inl (by simp))
  have h1 := harc _ (himg ▸ mem_image_of_mem ψ' hapex)
  have hψ' : ∀ x ≠ 0, 0 < a * (ψ' x : EuclideanHalfSpace 2).val 1 := by
    intro x hx
    rcases forall_pos_or_forall_neg hc' with h | h
    · have h2 := h _ hapex0
      have h3 := h x hx
      rcases ha with rfl | rfl
      · linarith
      · nlinarith
    · have h2 := h _ hapex0
      have h3 := h x hx
      rcases ha with rfl | rfl
      · nlinarith
      · linarith
  -- a point near the origin is sent by `ψ'` to a value of `ψ`
  obtain ⟨x, ⟨y, ⟨-, hy0⟩, hxy⟩, hx0⟩ := (hev.and self_mem_nhdsWithin).exists
  have h2 := hψ' x hx0
  rw [← hxy] at h2
  intro z hz
  rcases forall_pos_or_forall_neg hc with h | h
  · have h3 := h y hy0
    have h4 := h z hz
    rcases ha with rfl | rfl
    · linarith
    · nlinarith
  · have h3 := h y hy0
    have h4 := h z hz
    rcases ha with rfl | rfl
    · nlinarith
    · linarith

end Skein.TwoPunctures
