/-
Transverse sphere levels as transverse meridional surfaces.
-/
import Canon.Lemmas.Links5.Proofs.LevelGraph.Setting
import Canon.Lemmas.Links5.Proofs.LevelGraph.Transverse

/-!
# Transverse levels

Two sphere levels, one in each manifold of a gluing, with independent differentials of their heights
are transverse in the common exterior.

## Main results

* `Links5.LevelGraph.isTransverse`: the meridional surfaces are transverse.
-/

open Set Topology Function
open Canon (coreCircle)
open Canon.SpherePair (Gluing SphereLevel)
open Published5 (IsTube MeridionalSurface vector)
open scoped Manifold ContDiff Real

noncomputable section

namespace Links5.LevelGraph

/-- The change of the last coordinate `c` of the half-space to `b - n * c`, where `b` is the second
one. -/
def shear {n : ℝ} (hn : n ≠ 0) : EuclideanHalfSpace 3 ≃ₜ EuclideanHalfSpace 3 where
  toFun y := ⟨vector (y.1 0, y.1 1, y.1 1 - n * y.1 2), y.2⟩
  invFun y := ⟨vector (y.1 0, y.1 1, (y.1 1 - y.1 2) / n), y.2⟩
  left_inv y := Subtype.ext (by
    show vector (y.1 0, y.1 1, (y.1 1 - (y.1 1 - n * y.1 2)) / n) = y.1
    rw [sub_sub_cancel, mul_div_cancel_left₀ _ hn]
    exact vector.apply_symm_apply y.1)
  right_inv y := Subtype.ext (by
    show vector (y.1 0, y.1 1, y.1 1 - n * ((y.1 1 - y.1 2) / n)) = y.1
    rw [mul_div_cancel₀ _ hn, sub_sub_cancel]
    exact vector.apply_symm_apply y.1)
  continuous_toFun := Continuous.subtype_mk (vector.continuous.comp (by fun_prop)) _
  continuous_invFun := Continuous.subtype_mk (vector.continuous.comp (by fun_prop)) _

/-- A multiple of the full angle of absolute value less than one is zero. -/
theorem eq_zero_of_abs_lt_one {a : ℝ} (ha : |a| < 1) {n : ℤ} (hn : a = n * (2 * π)) : a = 0 := by
  have hn0 : n = 0 := by
    by_contra hn0
    have h3 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    rw [hn, abs_mul, abs_of_pos Real.two_pi_pos] at ha
    nlinarith [Real.pi_gt_three]
  rw [hn, hn0, Int.cast_zero, zero_mul]

/-- Near a point of a finite subset of the circle there are no others. -/
theorem eventually_exp_mem_iff (Z : Finset Circle) {s : ℝ} (hs : Circle.exp s ∈ Z) :
    ∀ᶠ a in 𝓝 (0 : ℝ), Circle.exp (s + a) ∈ Z ↔ a = 0 := by
  classical
  have h : ContinuousAt (fun a : ℝ => Circle.exp (s + a)) 0 := by fun_prop
  filter_upwards [h.eventually_mem
    (((Z.erase (Circle.exp s)).finite_toSet.isClosed.isOpen_compl).mem_nhds
      (show Circle.exp (s + 0) ∉ (↑(Z.erase (Circle.exp s)) : Set Circle) by simp)),
    Metric.ball_mem_nhds (0 : ℝ) one_pos] with a ha ha1
  refine ⟨fun hm => ?_, fun h0 => by rwa [h0, add_zero]⟩
  have h1 : Circle.exp (s + a) = Circle.exp s := by
    by_contra hne
    exact ha (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hm⟩))
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h1
  exact eq_zero_of_abs_lt_one (by simpa using ha1) (n := n) (by linarith)

section Exterior

variable {M : Type*} [TopologicalSpace M] {f : Circle × ℂ → M} {R : ℝ}

/-- A chart of the manifold at a point off the closed tube as one of the exterior. -/
theorem exists_chart_exterior [T2Space M] (he : IsTube f R) {x : IsTube.Exterior f}
    (hx : (x : M) ∉ IsTube.closedTube f) (Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3))
    (hxΦ : (x : M) ∈ Φ.source) :
    ∃ Ψ : OpenPartialHomeomorph (IsTube.Exterior f) (EuclideanHalfSpace 3), x ∈ Ψ.source ∧
      ∀ y ∈ Ψ.source, (y : M) ∈ Φ.source ∧ Ψ y = Φ y := by
  have : Nonempty ↥(IsTube.closedTube f)ᶜ := ⟨⟨x, hx⟩⟩
  set i := he.isOpenEmbedding_inclusion.toOpenPartialHomeomorph
  set j := (he.isClosed_closedTube.isOpen_compl.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph
  have hi : ∀ y ∈ i.target, (j (i.symm y) : M) = y := fun y hy => by
    have h := i.right_inv hy
    exact congrArg Subtype.val h
  have hxi : x ∈ i.target := ⟨⟨x, hx⟩, mem_univ _, rfl⟩
  refine ⟨(i.symm.trans j).trans Φ, ⟨⟨hxi, mem_univ _⟩, ?_⟩, fun y hy => ?_⟩
  · show j (i.symm x) ∈ Φ.source
    rwa [hi x hxi]
  · have h := hi y hy.1.1
    refine ⟨h ▸ hy.2, ?_⟩
    show Φ (j (i.symm y)) = Φ y
    rw [h]

/-- The chart along the boundary torus takes the point to the origin. -/
theorem exists_chart_torus_zero (he : IsTube f R) (s ψ : ℝ) :
    ∃ Φ : OpenPartialHomeomorph (IsTube.Exterior f) (EuclideanHalfSpace 3),
      he.torus (Circle.exp s, Circle.exp ψ) ∈ Φ.source ∧
      (Φ (he.torus (Circle.exp s, Circle.exp ψ))).1 = vector (0, 0, 0) ∧
      ∀ y ∈ Φ.source, ∃ r a b : ℝ, r < Real.log R ∧
        (y : M) = f (Circle.exp (s + a), (Real.exp r : ℂ) * Circle.exp (ψ + b)) ∧
        (Φ y).1 = vector (r, a, b) := by
  obtain ⟨Φ, hΦ, h⟩ := he.exists_chart_torus s ψ
  have hexp : ∀ r b : ℝ, Complex.exp (r + (ψ + b : ℝ) * Complex.I) =
      (Real.exp r : ℂ) * Circle.exp (ψ + b) := fun r b => by
    rw [Complex.exp_add, Circle.coe_exp, Complex.ofReal_exp]
  refine ⟨Φ, hΦ, ?_, fun y hy => ?_⟩
  · obtain ⟨r, a, b, ha, hb, hr, hy, hv⟩ := h _ hΦ
    rw [hexp] at hy
    have h2 := he.injOn (he.norm_coe_lt (Circle.exp ψ)) (x₂ := (_, _)) (by
      show ‖(Real.exp r : ℂ) * Circle.exp (ψ + b)‖ < R
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos r).le]
      exact (Real.lt_log_iff_exp_lt (one_pos.trans he.one_lt)).1 hr) hy
    simp only [Prod.mk.injEq] at h2
    have hr0 : r = 0 := by
      have h3 := congrArg norm h2.2
      rw [Circle.norm_coe, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos r).le, eq_comm, Real.exp_eq_one_iff] at h3
      exact h3
    have h4 : Circle.exp ψ = Circle.exp (ψ + b) := Circle.ext (by
      rw [h2.2, hr0, Real.exp_zero, Complex.ofReal_one, one_mul])
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h2.1
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h4
    rw [hv, hr0, eq_zero_of_abs_lt_one ha (n := -n) (by push_cast; linarith),
      eq_zero_of_abs_lt_one hb (n := -m) (by push_cast; linarith)]
  · obtain ⟨r, a, b, -, -, hr, hy, hv⟩ := h y hy
    exact ⟨r, a, b, hr, by rw [hy, hexp], hv⟩

end Exterior

/-- In the common exterior two transverse sphere levels are coordinate planes. -/
theorem exists_chart (S : Gluing) (L : SphereLevel S.tube) (L' : SphereLevel S.dualTube)
    (h : ∀ x ∉ coreCircle S.tube, L.side x = 0 → L'.side (S.map x) = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (L.side y, L'.side (S.map y))) x))
    {x : IsTube.Exterior (halfTube S.tube)} (hx : L.side x = 0) (hx' : L'.side (S.map x) = 0) :
    ∃ Φ : OpenPartialHomeomorph (IsTube.Exterior (halfTube S.tube)) (EuclideanHalfSpace 3),
      x ∈ Φ.source ∧ ∀ y ∈ Φ.source, (L.side y = 0 ↔ (Φ y).1 1 = 0) ∧
        (L'.side (S.map y) = 0 ↔ (Φ y).1 2 = 0) := by
  set he := isTube_halfTube S.tube_isOpenEmbedding
  by_cases hxt : (x : S.source.carrier) ∈ IsTube.closedTube (halfTube S.tube)
  · obtain ⟨⟨z, w⟩, rfl⟩ := (he.mem_range_torus_iff x).2 hxt
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨ψ, rfl⟩ := Circle.exp_surjective w
    have hside : ∀ a b r : ℝ, r < Real.log 2 →
        (L.side (halfTube S.tube (Circle.exp (s + a), (Real.exp r : ℂ) * Circle.exp (ψ + b))) = 0 ↔
          Circle.exp (s + a) ∈ L.points) ∧
        (L'.side (S.map (halfTube S.tube (Circle.exp (s + a),
          (Real.exp r : ℂ) * Circle.exp (ψ + b)))) = 0 ↔
          Circle.exp (s - S.framing * ψ + (a - S.framing * b)) ∈ L'.points) := by
      intro a b r hr
      have hr0 : 0 < Real.exp r / 2 := half_pos (Real.exp_pos r)
      have hr1 : Real.exp r / 2 < 1 := by
        have := (Real.lt_log_iff_exp_lt two_pos).1 hr
        linarith
      have hn : ∀ u : Circle, ‖((Real.exp r / 2 : ℝ) : ℂ) * u‖ ≤ 1 := fun u => by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact hr1.le
      have hW : halfTube S.tube (Circle.exp (s + a), (Real.exp r : ℂ) * Circle.exp (ψ + b)) =
          S.tube (Circle.exp (s + a), ((Real.exp r / 2 : ℝ) : ℂ) * Circle.exp (ψ + b)) := by
        rw [halfTube]
        push_cast
        congr 2
        ring
      rw [hW]
      refine ⟨L.tube_mem_iff _ _ (hn _), ?_⟩
      rw [S.map_tube_exp _ _ hr0, L'.tube_mem_iff _ _ (hn _), ← Circle.exp_intCast_mul,
        ← Circle.exp_add]
      congr! 2
      push_cast
      ring
    obtain ⟨Φ, hΦ, hΦ0, hchart⟩ := exists_chart_torus_zero he s ψ
    obtain ⟨r, a, b, hr, hy, hv⟩ := hchart _ hΦ
    obtain ⟨rfl, rfl, rfl⟩ : r = 0 ∧ a = 0 ∧ b = 0 := by
      simpa using vector.injective (hv.symm.trans hΦ0)
    obtain ⟨h1, h2⟩ := hside 0 0 0 hr
    rw [← hy] at h1 h2
    have hs := h1.1 hx
    have hs' := h2.1 hx'
    rw [add_zero] at hs
    rw [mul_zero, sub_zero, add_zero] at hs'
    obtain ⟨U, hU, hUo, h0U⟩ := eventually_nhds_iff.1 (eventually_exp_mem_iff _ hs)
    obtain ⟨V, hV, hVo, h0V⟩ := eventually_nhds_iff.1 (eventually_exp_mem_iff _ hs')
    have hn : (S.framing : ℝ) ≠ 0 := Int.cast_ne_zero.2 S.framing_ne_zero
    have hW : IsOpen {v : EuclideanHalfSpace 3 | v.1 1 ∈ U ∧ v.1 1 - S.framing * v.1 2 ∈ V} :=
      (hUo.preimage (by fun_prop)).inter (hVo.preimage (by fun_prop))
    refine ⟨(Φ.trans (OpenPartialHomeomorph.ofSet _ hW)).trans (shear hn).toOpenPartialHomeomorph,
      ⟨⟨hΦ, ?_⟩, mem_univ _⟩, fun y hy => ?_⟩
    · show (Φ _).1 1 ∈ U ∧ (Φ _).1 1 - S.framing * (Φ _).1 2 ∈ V
      rw [hΦ0]
      refine ⟨h0U, ?_⟩
      show (0 : ℝ) - S.framing * 0 ∈ V
      rwa [mul_zero, sub_zero]
    · obtain ⟨r, a, b, hr, hy', hv⟩ := hchart y hy.1.1
      have hyW : (Φ y).1 1 ∈ U ∧ (Φ y).1 1 - S.framing * (Φ y).1 2 ∈ V := hy.1.2
      show (_ ↔ (Φ y).1 1 = 0) ∧ (_ ↔ (Φ y).1 1 - S.framing * (Φ y).1 2 = 0)
      rw [hv] at hyW ⊢
      obtain ⟨h1, h2⟩ := hside a b r hr
      rw [hy']
      exact ⟨h1.trans (hU a hyW.1), h2.trans (hV _ hyW.2)⟩
  · have hxc : (x : S.source.carrier) ∉ coreCircle S.tube := notMem_coreCircle x
    have hg := (L.contMDiffAt_side (L.mem_range_of_side_eq_zero hx)).prodMk_space
      ((L'.contMDiffAt_side (L'.mem_range_of_side_eq_zero hx')).comp _
        (S.isLocalDiffeomorphAt_map _ hxc).contMDiffAt)
    obtain ⟨Φ, hΦ, hchart⟩ := exists_chart_of_surjective hg (h x hxc hx hx')
    obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_chart_exterior he hxt Φ hΦ
    refine ⟨Ψ, hΨ, fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := hΨ' y hy
    rw [h2, (hchart y h1).1, (hchart y h1).2]
    exact ⟨Iff.rfl, Iff.rfl⟩

variable {X : Type*} [TopologicalSpace X]

/-- **Transverse sphere levels are transverse meridional surfaces.** -/
theorem isTransverse (S : Gluing) (L : SphereLevel S.tube) (L' : SphereLevel S.dualTube)
    (h : ∀ x ∉ coreCircle S.tube, L.side x = 0 → L'.side (S.map x) = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (L.side y, L'.side (S.map y))) x))
    {e : X → S.source.carrier} {P : MeridionalSurface (halfTube S.tube) X}
    {Q : MeridionalSurface (halfTube S.dualTube) X} (hP : IsPunctured e L P)
    (hQ : IsPunctured (fun x => S.map (e x)) L' Q) : MeridionalSurface.IsTransverse P Q := by
  rintro x ⟨hx, hx'⟩
  rw [hP.mem_surface_iff, ← hP.coe_exterior] at hx
  rw [hQ.mem_surface_iff, ← hP.coe_exterior] at hx'
  obtain ⟨Φ, hΦ, hchart⟩ := exists_chart S L L' h (x := P.exterior x) hx hx'
  refine ⟨P.exterior.toOpenPartialHomeomorph.trans Φ, ⟨mem_univ _, hΦ⟩, fun y hy => ?_⟩
  rw [hP.mem_surface_iff, hQ.mem_surface_iff, ← hP.coe_exterior]
  exact hchart _ hy.2

end Links5.LevelGraph

end
