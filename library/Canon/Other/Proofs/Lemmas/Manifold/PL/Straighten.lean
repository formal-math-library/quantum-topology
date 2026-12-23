import Canon.Other.Proofs.Lemmas.Manifold.PL.Cells
import Canon.Other.Proofs.Lemmas.Manifold.PL.Chart
import Canon.Other.Proofs.Lemmas.Manifold.PL.Coordinates
import Canon.Other.Proofs.Lemmas.Manifold.PL.Face

/-!
# Straightening a function which is affine on the faces

Let a function be affine on the faces of a finite complex. At a point of an open face on which it
is not constant the translations along a fixed direction of that face raise it at unit speed. At
a generic such point a piecewise-affine chart commutes with these translations, and this gives
coordinates in which the function is affine.
-/

open Set Topology Filter

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Geometry.SimplicialComplex ℝ E}

/-- Near a point of an open face with vertices `v₀` and `v₁` of different values the small
translations along their difference stay in each face and change the function linearly. -/
theorem exists_translate_mem (hK : K.faces.Finite) (P : E → ℝ) {s : Finset E} (hs : s ∈ K.faces)
    {x : E} (hxs : x ∈ openFace s) {v₀ v₁ : E} (h₀ : v₀ ∈ s) (h₁ : v₁ ∈ s)
    (hP : P v₀ ≠ P v₁) :
    ∃ (V : Set E) (δ : ℝ) (d : E), IsOpen V ∧ x ∈ V ∧ 0 < δ ∧
      ∀ y ∈ K.space ∩ V, ∀ t ∈ K.faces, y ∈ convexHull ℝ (t : Set E) → ∀ r : ℝ, |r| < δ →
        y + r • d ∈ convexHull ℝ (t : Set E) ∧
          vertexMap K P (y + r • d) = vertexMap K P y + r := by
  classical
  have hne : v₁ ≠ v₀ := fun h ↦ hP (by rw [h])
  set k : ℝ := (P v₁ - P v₀)⁻¹ with hkdef
  have hk : k * (P v₁ - P v₀) = 1 := inv_mul_cancel₀ (sub_ne_zero.2 hP.symm)
  obtain ⟨V, hV, hxV, hVs⟩ := exists_star_nhds hK hs hxs
  have hb : ∀ v, ContinuousOn (bary K v) K.space := fun v ↦
    (isPiecewiseAffineOn_vertexMap hK _).1.congr fun y hy ↦ bary_eq_vertexMap v hy
  set β : ℝ := min (bary K v₀ x) (bary K v₁ x) / 2 with hβdef
  have hb₀ := (bary_pos_iff hs hxs v₀).2 h₀
  have hb₁ := (bary_pos_iff hs hxs v₁).2 h₁
  have hβ : 0 < β := half_pos (lt_min hb₀ hb₁)
  obtain ⟨O₀, hO₀, hO₀eq⟩ := continuousOn_iff'.1 (hb v₀) (Ioi β) isOpen_Ioi
  obtain ⟨O₁, hO₁, hO₁eq⟩ := continuousOn_iff'.1 (hb v₁) (Ioi β) isOpen_Ioi
  have hxK := openFace_subset_space hs hxs
  refine ⟨V ∩ (O₀ ∩ O₁), β / (|k| + 1), k • (v₁ - v₀), hV.inter (hO₀.inter hO₁),
    ⟨hxV, (hO₀eq.subset ⟨?_, hxK⟩).1, (hO₁eq.subset ⟨?_, hxK⟩).1⟩, by positivity, ?_⟩
  · show β < bary K v₀ x
    linarith [min_le_left (bary K v₀ x) (bary K v₁ x)]
  · show β < bary K v₁ x
    linarith [min_le_right (bary K v₀ x) (bary K v₁ x)]
  rintro y ⟨hyK, hyV, hy₀, hy₁⟩ t ht hyt r hr
  have hy₀' : β < bary K v₀ y := (hO₀eq.superset ⟨hy₀, hyK⟩).1
  have hy₁' : β < bary K v₁ y := (hO₁eq.superset ⟨hy₁, hyK⟩).1
  obtain ⟨u, hu, hsu, hyu⟩ := hVs y ⟨hyK, hyV⟩
  have hst : s ⊆ t := hsu.trans (face_subset_of_mem hu ht hyu hyt)
  have hrk : |r * k| < β := by
    rw [abs_mul]
    have h := (lt_div_iff₀ (by positivity : 0 < |k| + 1)).1 hr
    nlinarith [abs_nonneg r]
  obtain ⟨hnn, -, hsum, hval⟩ := bary_spec ht hyt
  let w : E → ℝ := fun v ↦
    bary K v y + ((if v = v₁ then r * k else 0) - if v = v₀ then r * k else 0)
  have hw1 : ∑ v ∈ t, w v = 1 := by
    simp [w, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum, hst h₀, hst h₁]
  have hwv : ∑ v ∈ t, w v • v = y + r • k • (v₁ - v₀) := by
    simp [w, add_smul, sub_smul, ite_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, hval,
      hst h₀, hst h₁, smul_sub, mul_smul]
  have hmem : y + r • k • (v₁ - v₀) ∈ convexHull ℝ (t : Set E) := by
    refine Finset.mem_convexHull'.2 ⟨w, fun v _ ↦ ?_, hw1, hwv⟩
    simp only [w]
    rcases abs_lt.1 hrk with ⟨hlo, hhi⟩
    split_ifs with ha hb hb
    · exact absurd (ha.symm.trans hb) hne
    · subst ha; linarith
    · subst hb; linarith
    · linarith [hnn v]
  refine ⟨hmem, ?_⟩
  obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep ht) P
  rw [vertexMap_eq_affine ht hmem hg, vertexMap_eq_affine ht hyt hg]
  conv_lhs => rw [← hwv, affine_sum_smul g hw1]
  conv_rhs => rw [← hval, affine_sum_smul g hsum]
  simp only [w, smul_eq_mul, add_mul, sub_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (hst h₀), if_pos (hst h₁),
    hg v₀ (hst h₀), hg v₁ (hst h₁)]
  linear_combination r * hk

omit [FiniteDimensional ℝ E] in
/-- Near a suitably chosen point on the line through a given one a piecewise-affine map of a
complex commutes with translations along that line. -/
theorem exists_translate_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hK : K.faces.Finite) {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : IsPiecewiseAffineOn f (K.space ∩ U)) {x : E} (hxU : x ∈ U)
    {V : Set E} (hV : IsOpen V) (hxV : x ∈ V) {δ : ℝ} (hδ : 0 < δ) {d : E}
    (hd : ∀ y ∈ K.space ∩ V, ∀ t ∈ K.faces, y ∈ convexHull ℝ (t : Set E) → ∀ r : ℝ, |r| < δ →
      y + r • d ∈ convexHull ℝ (t : Set E)) :
    ∃ (a : ℝ) (D : F) (ρ : ℝ), |a| < δ / 4 ∧ x + a • d ∈ V ∧ 0 < ρ ∧
      ∀ y ∈ K.space, dist y (x + a • d) < ρ → ∀ r : ℝ, |r| < ρ →
        y ∈ V ∧ y + r • d ∈ K.space ∩ U ∧ f (y + r • d) = f y + r • D := by
  classical
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hV.inter hU).mem_nhds ⟨hxV, hxU⟩)
  choose P hP hcov haff using fun t : K.faces ↦
    (hf.mono (subset_inter (inter_subset_left.trans
        (Geometry.SimplicialComplex.convexHull_subset_space t.2))
      (inter_subset_right.trans (hball.trans inter_subset_right)))).exists_polyhedral_cover
      ((convex_convexHull ℝ ((t : Finset E) : Set E)).inter (convex_closedBall x ε))
      ((t.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).inter_right Metric.isClosed_closedBall)
  have := hK.fintype
  let Φ : Finset (E →ᴬ[ℝ] ℝ) :=
    Finset.univ.biUnion fun t : K.faces ↦ (hP t).toFinset.biUnion id
  let bad : Set ℝ := {r | ∃ φ ∈ Φ, φ.contLinear d ≠ 0 ∧ φ (x + r • d) = 0}
  have hlin : ∀ (φ : E →ᴬ[ℝ] ℝ) (z : E) (r : ℝ), φ (z + r • d) = φ z + r * φ.contLinear d := by
    intro φ z r
    have h := φ.decomp
    simp [congrFun h (z + r • d), congrFun h z, map_add, map_smul]
    ring
  have hbad : bad.Finite := by
    refine (Φ.finite_toSet.image fun φ ↦ -φ x / φ.contLinear d).subset ?_
    rintro r ⟨φ, hφ, hne, h0⟩
    refine ⟨φ, hφ, ?_⟩
    rw [hlin] at h0
    field_simp
    linarith
  have hγ : 0 < min (δ / 4) (ε / (2 * (‖d‖ + 1))) := by positivity
  obtain ⟨a, ⟨ha₀, ha₁⟩, ha⟩ := ((Ioo_infinite hγ).sdiff hbad).nonempty
  have hax : x + a • d ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ha₀]
    have h := (lt_div_iff₀ (by positivity)).1 (ha₁.trans_le (min_le_right _ _))
    nlinarith [norm_nonneg d]
  have haδ : |a| < δ / 4 := by
    rw [abs_of_pos ha₀]
    exact ha₁.trans_le (min_le_left _ _)
  set x' : E := x + a • d with hx'def
  have hx'V : x' ∈ V := (hball (Metric.ball_subset_closedBall hax)).1
  have hc : Continuous fun p : E × ℝ ↦ p.1 + p.2 • d := by fun_prop
  have hc0 : x' + (0 : ℝ) • d = x' := by simp
  have hev : ∀ᶠ p : E × ℝ in 𝓝 (x', 0), p.1 ∈ Metric.ball x ε ∧
      p.1 + p.2 • d ∈ Metric.ball x ε ∧ |p.2| < δ ∧
      (∀ t ∈ hK.toFinset, x' ∉ convexHull ℝ (t : Set E) → p.1 ∉ convexHull ℝ (t : Set E)) ∧
      ∀ φ ∈ Φ, (φ x' < 0 → φ p.1 < 0) ∧ (0 < φ x' → 0 < φ (p.1 + p.2 • d)) := by
    refine ((continuous_fst.tendsto (x', (0 : ℝ))).eventually
      (Metric.isOpen_ball.mem_nhds hax)).and (((hc.tendsto (x', (0 : ℝ))).eventually
      (by rw [hc0]; exact Metric.isOpen_ball.mem_nhds hax)).and (Filter.Eventually.and
      ((continuous_snd.abs.tendsto (x', (0 : ℝ))).eventually (gt_mem_nhds (by simpa using hδ)))
      (Filter.Eventually.and ((hK.toFinset.eventually_all).2 fun t _ ↦ ?_)
        ((Φ.eventually_all).2 fun φ _ ↦ Filter.Eventually.and ?_ ?_))))
    · by_cases h : x' ∈ convexHull ℝ (t : Set E)
      · exact Eventually.of_forall fun _ h' ↦ absurd h h'
      · exact ((continuous_fst.tendsto (x', (0 : ℝ))).eventually
          ((t.finite_toSet.isClosed_convexHull ℝ).isOpen_compl.mem_nhds h)).mono fun _ hp _ ↦ hp
    · by_cases h : φ x' < 0
      · exact (((φ.continuous.comp continuous_fst).tendsto (x', (0 : ℝ))).eventually
          (gt_mem_nhds h)).mono fun _ hp _ ↦ hp
      · exact Eventually.of_forall fun _ h' ↦ absurd h' h
    · by_cases h : 0 < φ x'
      · exact (((φ.continuous.comp hc).tendsto (x', (0 : ℝ))).eventually
          (lt_mem_nhds (by simpa [hc0] using h))).mono fun _ hp _ ↦ hp
      · exact Eventually.of_forall fun _ h' ↦ absurd h' h
  obtain ⟨ρ, hρ, hρp⟩ := Metric.eventually_nhds_iff.1 hev
  have key : ∀ y ∈ K.space, dist y x' < ρ → ∃ L : F, ∀ r : ℝ, |r| < ρ →
      y ∈ V ∧ y + r • d ∈ K.space ∩ U ∧
        f (y + r • d) = f y + r • L ∧ f (x' + r • d) = f x' + r • L := by
    intro y hy hyρ
    have hp : ∀ r : ℝ, |r| < ρ → _ := fun r hr ↦
      hρp (show dist (y, r) (x', (0 : ℝ)) < ρ by
        rw [Prod.dist_eq, Real.dist_0_eq_abs]; exact max_lt hyρ hr)
    have hp' : ∀ r : ℝ, |r| < ρ → _ := fun r hr ↦
      hρp (show dist (x', r) (x', (0 : ℝ)) < ρ by
        rw [Prod.dist_eq, Real.dist_0_eq_abs, dist_self]; exact max_lt hρ hr)
    have hzero : |(0 : ℝ)| < ρ := by simpa using hρ
    have hyball : y ∈ Metric.ball x ε := (hp 0 hzero).1
    have hyV : y ∈ V := (hball (Metric.ball_subset_closedBall hyball)).1
    obtain ⟨t, ht, hyt⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hy
    obtain ⟨Q, hQ, hyQ⟩ := hcov ⟨t, ht⟩ y ⟨hyt, Metric.ball_subset_closedBall hyball⟩
    obtain ⟨g, hg⟩ := haff ⟨t, ht⟩ Q hQ
    have hQΦ : ∀ φ ∈ Q, φ ∈ Φ := fun φ hφ ↦ Finset.mem_biUnion.2
      ⟨⟨t, ht⟩, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨Q, (hP ⟨t, ht⟩).mem_toFinset.2 hQ, hφ⟩⟩
    have hgen : ∀ φ ∈ Q, 0 < φ x' ∨ φ x' = 0 ∧ φ.contLinear d = 0 := fun φ hφ ↦ by
      rcases lt_trichotomy (φ x') 0 with h | h | h
      · exact absurd (hyQ φ hφ) (not_le.2 (((hp 0 hzero).2.2.2.2 φ (hQΦ φ hφ)).1 h))
      · exact .inr ⟨h, not_not.1 fun hne ↦ ha ⟨φ, hQΦ φ hφ, hne, h⟩⟩
      · exact .inl h
    have hg' : ∀ (z : E) (r : ℝ), g (z + r • d) = g z + r • g.contLinear d := fun z r ↦ by
      rw [congrFun g.decomp (z + r • d), congrFun g.decomp z]
      simp only [Pi.add_apply, map_add, map_smul, Function.const_apply]
      abel
    have hyr : ∀ r : ℝ, |r| < ρ → y + r • d ∈
        convexHull ℝ (t : Set E) ∩ Metric.closedBall x ε ∩ halfSpaceInter Q := fun r hr ↦ by
      refine ⟨⟨hd y ⟨hy, hyV⟩ t ht hyt r (hp r hr).2.2.1,
        Metric.ball_subset_closedBall (hp r hr).2.1⟩, fun φ hφ ↦ ?_⟩
      rcases hgen φ hφ with h | ⟨-, h⟩
      · exact (((hp r hr).2.2.2.2 φ (hQΦ φ hφ)).2 h).le
      · rw [hlin, h]; simpa using hyQ φ hφ
    have hx't : x' ∈ convexHull ℝ (t : Set E) := by
      by_contra h
      exact (hp 0 hzero).2.2.2.1 t (hK.mem_toFinset.2 ht) h hyt
    have hx'r : ∀ r : ℝ, |r| < ρ → x' + r • d ∈
        convexHull ℝ (t : Set E) ∩ Metric.closedBall x ε ∩ halfSpaceInter Q := fun r hr ↦ by
      refine ⟨⟨hd x' ⟨K.convexHull_subset_space ht hx't, hx'V⟩ t ht hx't r (hp r hr).2.2.1,
        Metric.ball_subset_closedBall (hp' r hr).2.1⟩, fun φ hφ ↦ ?_⟩
      rcases hgen φ hφ with h | ⟨h₀, h⟩
      · exact (((hp' r hr).2.2.2.2 φ (hQΦ φ hφ)).2 h).le
      · rw [hlin, h, h₀]; simp
    refine ⟨g.contLinear d, fun r hr ↦ ⟨hyV, ⟨K.convexHull_subset_space ht (hyr r hr).1.1,
      (hball (hyr r hr).1.2).2⟩, ?_, ?_⟩⟩
    · rw [hg (hyr r hr), hg' y r, ← hg ⟨⟨hyt, Metric.ball_subset_closedBall hyball⟩, hyQ⟩]
    · rw [hg (hx'r r hr), hg' x' r]
      have h0 := hg (hx'r 0 hzero)
      rw [zero_smul, add_zero] at h0
      rw [h0]
  refine ⟨a, (ρ / 2)⁻¹ • (f (x' + (ρ / 2) • d) - f x'), ρ, haδ, hx'V, hρ, fun y hy hyρ r hr ↦ ?_⟩
  obtain ⟨L, hL⟩ := key y hy hyρ
  obtain ⟨hyV, hmem, hfy, -⟩ := hL r hr
  obtain ⟨-, -, -, hL'⟩ := hL (ρ / 2) (by rw [abs_of_pos (half_pos hρ)]; linarith)
  refine ⟨hyV, hmem, ?_⟩
  rw [hfy, hL', add_sub_cancel_left, inv_smul_smul₀ (half_pos hρ).ne']

/-- At a point of an open face on which a function given at the vertices is not constant there are
piecewise-affine coordinates in the half-space in which this function is affine; the coordinate in
whose direction it grows is not the first one if the point is on the boundary. -/
theorem exists_affine_levelCoordinates {n : ℕ} [NeZero n] (hK : K.faces.Finite) (P : E → ℝ)
    {s : Finset E}
    (hs : s ∈ K.faces) {x : E} (hxs : x ∈ openFace s) {v₀ v₁ : E} (h₀ : v₀ ∈ s) (h₁ : v₁ ∈ s)
    (hP : P v₀ ≠ P v₁) {U : Set E} {f : E → Fin n → ℝ} (hf : IsPLChartOn n K.space U f)
    (hxU : x ∈ U) :
    ∃ (W : Set E) (W' : Set (Fin n → ℝ)) (g : E → Fin n → ℝ) (h : (Fin n → ℝ) → E) (i : Fin n)
      (q : ℝ), IsOpen W ∧ IsOpen W' ∧ x ∈ W ∧ IsPiecewiseAffineOn g (K.space ∩ W) ∧
      ContinuousOn h ({u | 0 ≤ u 0} ∩ W') ∧
      MapsTo g (K.space ∩ W) ({u | 0 ≤ u 0} ∩ W') ∧
      MapsTo h ({u | 0 ≤ u 0} ∩ W') (K.space ∩ W) ∧
      LeftInvOn h g (K.space ∩ W) ∧ LeftInvOn g h ({u | 0 ≤ u 0} ∩ W') ∧
      q ≠ 0 ∧ (g x 0 = 0 → i ≠ 0) ∧
      ∀ y ∈ K.space ∩ W, vertexMap K P y - vertexMap K P x = q * (g y i - g x i) := by
  classical
  have : Nonempty E := ⟨x⟩
  have hxK := openFace_subset_space hs hxs
  obtain ⟨V, δ, d, hV, hxV, hδ, hd⟩ := exists_translate_mem hK P hs hxs h₀ h₁ hP
  obtain ⟨a, D, ρ₀, haδ, hx'V, hρ₀, hcomm₀⟩ := exists_translate_comm hK hf.isOpen
    hf.isPiecewiseAffineOn hxU hV hxV hδ fun y hy t ht hyt r hr ↦ (hd y hy t ht hyt r hr).1
  have htr : ∀ y ∈ K.space ∩ V, ∀ r : ℝ, |r| < δ →
      y + r • d ∈ K.space ∧ vertexMap K P (y + r • d) = vertexMap K P y + r := fun y hy r hr ↦ by
    obtain ⟨t, ht, hyt⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hy.1
    exact ⟨K.convexHull_subset_space ht (hd y hy t ht hyt r hr).1, (hd y hy t ht hyt r hr).2⟩
  let ρ := min ρ₀ (δ / 4)
  have hρ : 0 < ρ := lt_min hρ₀ (by linarith)
  have hcomm : ∀ y ∈ K.space, dist y (x + a • d) < ρ → ∀ r : ℝ, |r| < ρ →
      y ∈ V ∧ y + r • d ∈ K.space ∩ U ∧ f (y + r • d) = f y + r • D := fun y hy hyρ r hr ↦
    hcomm₀ y hy (hyρ.trans_le (min_le_left _ _)) r (hr.trans_le (min_le_left _ _))
  set c := vertexMap K P x with hc
  set x' := x + a • d with hx'def
  have hx'K : x' ∈ K.space := (htr x ⟨hxK, hxV⟩ a (haδ.trans (by linarith))).1
  have hlx' : vertexMap K P x' = c + a := (htr x ⟨hxK, hxV⟩ a (haδ.trans (by linarith))).2
  have hzero : |(0 : ℝ)| < ρ := by simpa using hρ
  have hx'U : x' ∈ U := by
    simpa using (hcomm x' hx'K (by simpa using hρ) 0 hzero).2.1.2
  have hD : D ≠ 0 := fun h ↦ by
    obtain ⟨-, hmem, hval⟩ := hcomm x' hx'K (by simpa using hρ) (ρ / 2)
      (by rw [abs_of_pos (half_pos hρ)]; linarith)
    rw [h, smul_zero, add_zero] at hval
    have heq := hf.injOn hmem ⟨hx'K, hx'U⟩ hval
    have := (htr x' ⟨hx'K, hx'V⟩ (ρ / 2) (by
      rw [abs_of_pos (half_pos hρ)]; linarith [min_le_right ρ₀ (δ / 4)])).2
    rw [heq] at this
    linarith
  have hD0 : f x' 0 = 0 → D 0 = 0 := fun h0 ↦ by
    have hside : ∀ r : ℝ, |r| < ρ → 0 ≤ r * D 0 := fun r hr ↦ by
      obtain ⟨-, hmem, hval⟩ := hcomm x' hx'K (by simpa using hρ) r hr
      have := hf.nonneg hmem
      rwa [hval, Pi.add_apply, h0, zero_add, Pi.smul_apply, smul_eq_mul] at this
    have hp := hside (ρ / 2) (by rw [abs_of_pos (half_pos hρ)]; linarith)
    have hn := hside (-(ρ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hρ)]; linarith)
    nlinarith
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hD
  rw [Pi.zero_apply] at hi
  set z₀ := f x' with hz₀
  let ψ : (Fin n → ℝ) →ᴬ[ℝ] ℝ := (D i)⁻¹ •
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ _ (z₀ i))
  have hψ : ∀ u, ψ u = (D i)⁻¹ * (u i - z₀ i) := fun u ↦ by simp [ψ]
  have hψD : ∀ u (r : ℝ), ψ (u + r • D) = ψ u + r := fun u r ↦ by
    simp [hψ]
    field_simp
    ring
  let g : E → Fin n → ℝ := fun y ↦
    f (y + a • d) + (vertexMap K P y - c - ψ (f (y + a • d))) • D
  let h : (Fin n → ℝ) → E := fun u ↦ Function.invFunOn f (K.space ∩ U) u +
    (c + ψ u - vertexMap K P (Function.invFunOn f (K.space ∩ U) u)) • d
  obtain ⟨W₁, hW₁, hW₁eq⟩ := hf.exists_isOpen
  -- the source
  have hta : Continuous fun y : E ↦ y + a • d := by fun_prop
  let A : Set E := V ∩ (fun y ↦ y + a • d) ⁻¹' Metric.ball x' ρ
  have hA : IsOpen A := hV.inter (Metric.isOpen_ball.preimage hta)
  have hxA : x ∈ A := ⟨hxV, Metric.mem_ball_self hρ⟩
  have hAmem : ∀ y ∈ K.space ∩ A, y + a • d ∈ K.space ∩ U := fun y hy ↦ by
    have hK' := (htr y ⟨hy.1, hy.2.1⟩ a (haδ.trans (by linarith))).1
    simpa using (hcomm _ hK' hy.2.2 0 hzero).2.1
  have hfa : IsPiecewiseAffineOn (fun y ↦ f (y + a • d)) (K.space ∩ A) :=
    hf.isPiecewiseAffineOn.comp ((isPiecewiseAffineOn_continuousAffineMap
      (ContinuousAffineMap.id ℝ E + ContinuousAffineMap.const ℝ E (a • d)) _).congr
        fun y _ ↦ by simp) hAmem
  have hlam := (isPiecewiseAffineOn_vertexMap hK P).mono (inter_subset_left (t := A))
  let L : (Fin n → ℝ) × ℝ →ᴬ[ℝ] (Fin n → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ ℝ).toContinuousAffineMap +
      ((ContinuousLinearMap.id ℝ ℝ).smulRight D).toContinuousAffineMap.comp
        ((ContinuousLinearMap.snd ℝ _ ℝ).toContinuousAffineMap -
          ContinuousAffineMap.const ℝ _ c -
          ψ.comp (ContinuousLinearMap.fst ℝ _ ℝ).toContinuousAffineMap)
  have hgA : IsPiecewiseAffineOn g (K.space ∩ A) :=
    ((isPiecewiseAffineOn_continuousAffineMap L univ).comp (hfa.prodMk hlam)
      (mapsTo_univ _ _)).congr
      fun y _ ↦ by simp [g, L, sub_smul]
  have hψz : ψ z₀ = 0 := by simp [hψ]
  have hq : ContinuousOn (fun y ↦ vertexMap K P y - c - ψ (f (y + a • d))) (K.space ∩ A) :=
    (hlam.1.sub continuousOn_const).sub (ψ.continuous.comp_continuousOn hfa.1)
  obtain ⟨O₁, hO₁, hO₁eq⟩ := continuousOn_iff'.1 hq (Ioo (-ρ) ρ) isOpen_Ioo
  have hxO₁ : x ∈ O₁ := (hO₁eq.subset ⟨show vertexMap K P x - c - ψ (f x') ∈ Ioo (-ρ) ρ by
    simp [← hc, ← hz₀, hψz, hρ], hxK, hxA⟩).1
  have hsrc : ∀ y ∈ K.space ∩ (A ∩ O₁), 0 ≤ g y 0 ∧ g y ∈ f '' (K.space ∩ U) ∧ h (g y) = y ∧
      vertexMap K P y - c = ψ (g y) := by
    rintro y ⟨hyK, hyA, hyO⟩
    have hy' := htr y ⟨hyK, hyA.1⟩ a (haδ.trans (by linarith))
    set q := vertexMap K P y - c - ψ (f (y + a • d)) with hqdef
    have hqρ : |q| < ρ := abs_lt.2 (hO₁eq.superset ⟨hyO, hyK, hyA⟩).1
    obtain ⟨hy'V, hmem, hval⟩ := hcomm _ hy'.1 hyA.2 q hqρ
    have hg : g y = f (y + a • d + q • d) := hval.symm
    have hinv : Function.invFunOn f (K.space ∩ U) (g y) = y + a • d + q • d := by
      rw [hg]; exact hf.injOn (Function.invFunOn_mem ⟨_, hmem, rfl⟩) hmem
        (Function.invFunOn_eq ⟨_, hmem, rfl⟩)
    have hψg : ψ (g y) = vertexMap K P y - c := by
      rw [hg, hval, hψD, hqdef]; ring
    refine ⟨hg ▸ hf.nonneg hmem, hg ▸ mem_image_of_mem f hmem, ?_, hψg.symm⟩
    simp only [h, hinv, hψg, (htr _ ⟨hy'.1, hy'V⟩ q (hqρ.trans_le (by
      linarith [min_le_right ρ₀ (δ / 4)]))).2, hy'.2]
    module
  -- the target
  let k : (Fin n → ℝ) → E := Function.invFunOn f (K.space ∩ U)
  have hk : ∀ u ∈ f '' (K.space ∩ U), k u ∈ K.space ∩ U ∧ f (k u) = u := fun u hu ↦
    ⟨Function.invFunOn_mem hu, Function.invFunOn_eq hu⟩
  have hkc : ContinuousOn k (f '' (K.space ∩ U)) := hf.continuousOn_invFunOn
  obtain ⟨O₂, hO₂, hO₂eq⟩ := continuousOn_iff'.1 hkc (Metric.ball x' ρ) Metric.isOpen_ball
  have hkx' : k z₀ = x' :=
    hf.injOn (hk z₀ ⟨x', ⟨hx'K, hx'U⟩, rfl⟩).1 ⟨hx'K, hx'U⟩ (hk z₀ ⟨x', ⟨hx'K, hx'U⟩, rfl⟩).2
  have hr : ContinuousOn (fun u ↦ a + c + ψ u - vertexMap K P (k u)) (f '' (K.space ∩ U)) :=
    ((continuousOn_const.add ψ.continuous.continuousOn)).sub
      ((isPiecewiseAffineOn_vertexMap hK P).1.comp hkc fun u hu ↦ (hk u hu).1.1)
  obtain ⟨O₃, hO₃, hO₃eq⟩ := continuousOn_iff'.1 hr (Ioo (-ρ) ρ) isOpen_Ioo
  let B := W₁ ∩ O₂ ∩ O₃
  have hz₀im : z₀ ∈ f '' (K.space ∩ U) := ⟨x', ⟨hx'K, hx'U⟩, rfl⟩
  have hz₀B : z₀ ∈ B := ⟨⟨(hW₁eq.subset hz₀im).1,
    (hO₂eq.subset ⟨show k z₀ ∈ Metric.ball x' ρ by rw [hkx']; exact Metric.mem_ball_self hρ,
      hz₀im⟩).1⟩,
    (hO₃eq.subset ⟨show a + c + ψ z₀ - vertexMap K P (k z₀) ∈ Ioo (-ρ) ρ by
      rw [hkx', hlx', hψz]; exact ⟨by linarith, by linarith⟩, hz₀im⟩).1⟩
  have htgt : ∀ u ∈ {u : Fin n → ℝ | 0 ≤ u 0} ∩ B,
      u ∈ f '' (K.space ∩ U) ∧ h u ∈ K.space ∧ g (h u) = u := by
    rintro u ⟨hu0, ⟨huW, hu₂⟩, hu₃⟩
    have huim : u ∈ f '' (K.space ∩ U) := hW₁eq.superset ⟨huW, hu0⟩
    obtain ⟨hku, hfk⟩ := hk u huim
    have hkρ : dist (k u) x' < ρ := (hO₂eq.superset ⟨hu₂, huim⟩).1
    set r := a + c + ψ u - vertexMap K P (k u) with hrdef
    have hrρ : |r| < ρ := abs_lt.2 (hO₃eq.superset ⟨hu₃, huim⟩).1
    obtain ⟨hkV, hmem, hval⟩ := hcomm (k u) hku.1 hkρ r hrρ
    have hr' : |r - a| < δ := by
      have := abs_sub r a
      linarith [min_le_right ρ₀ (δ / 4)]
    obtain ⟨hhK, hlh⟩ := htr (k u) ⟨hku.1, hkV⟩ (r - a) hr'
    have hhu : h u = k u + (r - a) • d := by
      show k u + (c + ψ u - vertexMap K P (k u)) • d = _
      rw [hrdef]; module
    refine ⟨huim, hhu ▸ hhK, ?_⟩
    have e : h u + a • d = k u + r • d := by rw [hhu]; module
    simp only [g, e, hval, hfk, hψD]
    rw [hhu, hlh, hrdef]
    module
  have hgA' := hgA.1.mono (inter_subset_inter_right K.space (inter_subset_left (t := O₁)))
  obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 hgA' B ((hW₁.inter hO₂).inter hO₃)
  have hhc : ContinuousOn h ({u | 0 ≤ u 0} ∩ B) := by
    have hsub : {u : Fin n → ℝ | 0 ≤ u 0} ∩ B ⊆ f '' (K.space ∩ U) := fun u hu ↦ (htgt u hu).1
    exact (hkc.mono hsub).add (((continuousOn_const.add ψ.continuous.continuousOn).sub
      ((isPiecewiseAffineOn_vertexMap hK P).1.comp (hkc.mono hsub)
        fun u hu ↦ (hk u (hsub hu)).1.1)).smul continuousOn_const)
  obtain ⟨O', hO', hO'eq⟩ := continuousOn_iff'.1 hhc (A ∩ O₁) (hA.inter hO₁)
  have hgx : g x = z₀ := by simp [g, ← hx'def, ← hz₀, ← hc, hψz]
  have hxO : x ∈ O := (hOeq.subset ⟨show g x ∈ B by rwa [hgx], hxK, hxA, hxO₁⟩).1
  refine ⟨(A ∩ O₁) ∩ O, B ∩ O', g, h, i, (D i)⁻¹, (hA.inter hO₁).inter hO,
    ((hW₁.inter hO₂).inter hO₃).inter hO', ⟨⟨hxA, hxO₁⟩, hxO⟩,
    hgA.mono fun y hy ↦ ⟨hy.1, hy.2.1.1⟩, hhc.mono fun u hu ↦ ⟨hu.1, hu.2.1⟩, ?_, ?_,
    fun y hy ↦ (hsrc y ⟨hy.1, hy.2.1⟩).2.2.1, fun u hu ↦ (htgt u ⟨hu.1, hu.2.1⟩).2.2,
    inv_ne_zero hi, fun hg0 hi0 ↦ ?_, fun y hy ↦ ?_⟩
  · rintro y ⟨hyK, hyA, hyO⟩
    have hs := hsrc y ⟨hyK, hyA⟩
    have hB : g y ∈ B := (hOeq.superset ⟨hyO, hyK, hyA⟩).1
    exact ⟨hs.1, hB, (hO'eq.subset ⟨show h (g y) ∈ A ∩ O₁ by rwa [hs.2.2.1], hs.1, hB⟩).1⟩
  · rintro u ⟨hu0, huB, huO⟩
    have ht := htgt u ⟨hu0, huB⟩
    have hA' : h u ∈ A ∩ O₁ := (hO'eq.superset ⟨huO, hu0, huB⟩).1
    exact ⟨ht.2.1, hA', (hOeq.subset ⟨show g (h u) ∈ B by rwa [ht.2.2], ht.2.1, hA'⟩).1⟩
  · rw [hgx] at hg0
    rw [hi0] at hi
    exact hi (hD0 hg0)
  · rw [(hsrc y ⟨hy.1, hy.2.1⟩).2.2.2, hψ, hgx]

end Canon
