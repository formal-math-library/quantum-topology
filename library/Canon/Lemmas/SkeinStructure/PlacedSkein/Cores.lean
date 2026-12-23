/-
Framed links over a plane region and bands with the same centre lines.
-/
import Canon.Lemmas.Homfly.DiagramSkein.ToDiagrams
import Canon.Lemmas.Homfly.FramedSkein.WindowTurns
import Canon.Lemmas.SkeinStructure.PlacedSkein.Writhe

/-!
# Bands with the centre lines of a link

In the skein of a manifold that is placed over a plane region, a link over the region and bands
whose centre lines are its curves differ by a power of the framing variable, with the difference of
the writhes as exponent.

## Main results

* `SkeinStructure.PlacedSkein.mk_eq_of_core_eq`: bands with the same centre lines.
* `SkeinStructure.PlacedSkein.ofClass_linkClass_eq`: a link and bands along its curves.
-/

open Set Function Homfly Homfly.Writhe Skein SkeinStructure.BandBridge
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.PlacedSkein

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F : Set ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {j : M → R3} {n m : ℕ}
  {R : Type*} [CommRing R]

/-- Bands with the same centre lines differ by a power of the framing variable. -/
theorem mk_eq_of_core_eq [T2Space M] (hj : IsPlacement F o j) (hE : Module.finrank ℝ E = 3)
    (v : Rˣ) (z δ : R) {b b' : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (h : ∀ i s, b' i (s, 0) = b i (s, 0)) :
    FramedSkein.mk o (↑v⁻¹ : R) z δ b' hb' =
      v⁻¹ ^ (placedWrithe j b' - placedWrithe j b) • FramedSkein.mk o (↑v⁻¹ : R) z δ b hb := by
  have key := OrientedFramedLink.apply_eq_of_core_eq (I := I) (M := M) o hE
    (f := fun L => v ^ placedWrithe j L.2.1 • FramedSkein.mk o (↑v⁻¹ : R) z δ L.2.1 L.2.2)
    (fun L L' h => ?_) (fun n b k g hb hg h => ?_) hb hb' h
  · rw [inv_zpow', neg_sub, zpow_sub, mul_comm, mul_smul, key, smul_smul, inv_mul_cancel, one_smul]
  · have e : OrientedLinkClass.mk L.2.1 L.2.2 = OrientedLinkClass.mk L'.2.1 L'.2.2 :=
      Quotient.sound h
    rw [placedWrithe_eq hj e, FramedSkein.mk_congr _ _ _ _ e]
  · rw [placedWrithe_twist hj hb hg h, FramedSkein.mk_twist hb hg h, ← Units.smul_def, smul_smul,
      zpow_add_one, mul_assoc, mul_inv_cancel, mul_one]

/-- Framed closed curves through the same points, run in the same direction at one point of each
curve, differ by a renumbering and reparametrisations of degree one. -/
theorem exists_reparam_of_direction {c N : Fin n → ℝ → R3} {c' N' : Fin m → ℝ → R3}
    (h : IsFramed c N) (h' : IsFramed c' N') (hsub : ∀ i t, ∃ k s, c i t = c' k s)
    (hsub' : ∀ k s, ∃ i t, c' k s = c i t)
    (hdir : ∀ i, ∃ t k s, c i t = c' k s ∧ ∃ p > (0 : ℝ), deriv (c i) t = p • deriv (c' k) s) :
    ∃ (σ : Fin n ≃ Fin m) (θ : Fin n → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (θ i)) ∧
      (∀ i t, 0 < deriv (θ i) t) ∧ (∀ i t, θ i (t + 1) = θ i t + 1) ∧
      ∀ i t, c i t = c' (σ i) (θ i t) := by
  refine h.exists_reparam h' (fun i t => ?_) hsub'
  obtain ⟨k, θ, hθ, e⟩ := h'.exists_lift (h.contDiff i) (hsub i)
  have hd := h'.deriv_lift hθ e
  obtain ⟨t₀, k', s, e0, p, hp, e1⟩ := hdir i
  obtain ⟨rfl, e2, -⟩ := h'.eq_of_eq ((e t₀).symm.trans e0)
  rw [hd, e2] at e1
  have h0 : deriv θ t₀ = p := smul_left_injective ℝ (h'.deriv_ne _ _) e1
  refine ⟨k, θ t, e t, deriv θ t, not_le.1 fun hle => ?_, hd t⟩
  obtain ⟨t₁, h1⟩ := mem_range_of_exists_le_of_exists_ge (hθ.continuous_deriv (by simp))
    ⟨t, hle⟩ ⟨t₀, h0 ▸ hp.le⟩
  exact h.deriv_ne i t₁ (by rw [hd, h1, zero_smul])

/-- The curves of a framed link over the region. -/
theorem isCurvesIn_closedLink (T : ClosedLink F) :
    IsCurvesIn F (fun k => (T.1.2.2.2 k).1) (fun k => (T.1.2.2.2 k).2) ∧
      (closedCurves (fun k => (T.1.2.2.2 k).1) fun k => (T.1.2.2.2 k).2).points = T.1.points := by
  refine ⟨⟨T.2.isFramed, T.2.2.2.2.2.2.2.1⟩, ?_⟩
  ext q
  rw [mem_points_closedCurves, T.2.mem_points_iff]

/-- Framed closed curves over the region can be renumbered and reparametrised. -/
theorem isCurvesIn_comp {c v : Fin m → ℝ → R3} (h : IsCurvesIn F c v) (σ : Fin n ≃ Fin m)
    {θ : Fin n → ℝ → ℝ} (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hpos : ∀ i t, 0 < deriv (θ i) t)
    (h1 : ∀ i t, θ i (t + 1) = θ i t + 1) :
    IsCurvesIn F (fun i t => c (σ i) (θ i t)) (fun i t => v (σ i) (θ i t)) ∧
      (closedCurves (fun i t => c (σ i) (θ i t)) fun i t => v (σ i) (θ i t)).points =
        (closedCurves c v).points := by
  have hd i t : deriv (fun t => c (σ i) (θ i t)) t = deriv (θ i) t • deriv (c (σ i)) (θ i t) :=
    h.1.deriv_lift (hθ i) (fun _ => rfl) t
  refine ⟨⟨⟨fun i => (h.1.contDiff _).comp (hθ i), fun i => (h.1.contDiff_field _).comp (hθ i),
    fun i t => ?_, fun i t => ?_, fun i k s t e => ?_, fun i t => ?_⟩, fun i t => h.2 _ _⟩, ?_⟩
  · simp only [h1, h.1.periodic (σ i) (θ i t)]
  · simp only [h1, h.1.periodic_field (σ i) (θ i t)]
  · obtain ⟨hik, l, hl⟩ := h.1.inj _ _ _ _ e
    obtain rfl := σ.injective hik
    have hper : Periodic (fun t => θ i t - t) 1 := fun t => by simp only [h1]; ring
    have h2 := hper.int_mul l t
    refine ⟨rfl, l, ?_⟩
    have h3 : θ i s = θ i (t + l) := by
      simp only [mul_one] at h2
      linarith
    rw [(strictMono_of_deriv_pos (hpos i)).injective h3, add_sub_cancel_left]
  · refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    rw [hd, smul_smul] at hxy
    obtain ⟨h3, h4⟩ := LinearIndependent.pair_iff.1 (h.1.indep (σ i) (θ i t)) _ _ hxy
    exact ⟨(mul_eq_zero.1 h3).resolve_right (hpos i t).ne', h4⟩
  · ext q
    rw [mem_points_closedCurves, mem_points_closedCurves]
    constructor
    · rintro ⟨i, t, a, y, d, ha, hy, rfl⟩
      exact ⟨σ i, θ i t, a * deriv (θ i) t, y, d * deriv (θ i) t, mul_pos ha (hpos i t), hy, by
        rw [hd, smul_smul, smul_smul]⟩
    · rintro ⟨k, s, a, y, d, ha, hy, rfl⟩
      obtain ⟨i, rfl⟩ := σ.surjective k
      obtain ⟨t, rfl⟩ := surjective_of_period (hθ i).continuous (h1 i) s
      exact ⟨i, t, a / deriv (θ i) t, y, d / deriv (θ i) t, div_pos ha (hpos i t), hy, by
        rw [hd, smul_smul, smul_smul, div_mul_cancel₀ _ (hpos i t).ne',
          div_mul_cancel₀ _ (hpos i t).ne']⟩

/-- The writhe of the bands of a link is that of the link. -/
theorem placedWrithe_of_isBandsOf (hj : IsPlacement F o j) {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) {T : ClosedLink F} (h : IsBandsOf j b T.1) :
    placedWrithe j b = T.1.writhe :=
  ((hj.isBandsIn hb).isCurvesIn_level abs_zero_le_one).isSurfaceTangle.writhe_eq T.2 h

/-- The points of the curves of a framed link. -/
theorem mem_fst_image_points (T : ClosedLink F) {x : R3} :
    x ∈ Prod.fst '' T.1.points ↔ ∃ k s, (T.1.2.2.2 k).1 s = x := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨k, s, a, y, d, -, -, rfl⟩ := T.2.mem_points_iff.1 hq
    exact ⟨k, s, rfl⟩
  · rintro ⟨k, s, rfl⟩
    exact ⟨_, T.2.mem_points_iff.2 ⟨k, s, 1, 1, 0, one_pos, one_pos, rfl⟩, rfl⟩

/-- The directions of the curves of a framed link. -/
theorem mem_corePoints (T : ClosedLink F) {q : R3 × R3} : q ∈ corePoints T.1 ↔
    ∃ k s, (T.1.2.2.2 k).1 s = q.1 ∧ ∃ p > (0 : ℝ), q.2 = p • deriv (T.1.2.2.2 k).1 s := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨k, s, a, y, d, ha, -, rfl⟩ := T.2.mem_points_iff.1 hq
    exact ⟨k, s, rfl, a, ha, rfl⟩
  · rintro ⟨k, s, e, p, hp, e'⟩
    exact ⟨_, T.2.mem_points_iff.2 ⟨k, s, p, 1, 0, hp, one_pos, rfl⟩, Prod.ext e e'.symm⟩

/-- **A framed link and bands along its curves**, in the same direction at one point of each band,
differ by a power of the framing variable. -/
theorem ofClass_linkClass_eq [T2Space M] [FiniteDimensional ℝ E] [I.Boundaryless]
    (hj : IsPlacement F o j) (hF : thickening F ⊆ range j) (hE : Module.finrank ℝ E = 3)
    (v : Rˣ) (z δ : R) {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {T : ClosedLink F}
    (hcore : ∀ x, x ∈ Prod.fst '' T.1.points ↔ ∃ i t, j (b i (t, 0)) = x)
    (hdir : ∀ i, ∃ t, (j (b i (t, 0)), deriv (fun t => j (b i (t, 0))) t) ∈ corePoints T.1) :
    FramedSkein.ofClass o (↑v⁻¹ : R) z δ (linkClass hj hF hE (Quot.mk _ T)) =
      v⁻¹ ^ (T.1.writhe - placedWrithe j b) • FramedSkein.mk o (↑v⁻¹ : R) z δ b hb := by
  have hB := (hj.isBandsIn hb).isCurvesIn_level abs_zero_le_one
  obtain ⟨hT, hTp⟩ := isCurvesIn_closedLink T
  obtain ⟨σ, θ, hθ, hpos, h1, e⟩ := exists_reparam_of_direction hB.1 hT.1 (fun i t => by
      obtain ⟨k, s, e⟩ := (mem_fst_image_points T).1 ((hcore _).2 ⟨i, t, rfl⟩)
      exact ⟨k, s, e.symm⟩) (fun k s => by
      obtain ⟨i, t, e⟩ := (hcore _).1 ((mem_fst_image_points T).2 ⟨k, s, rfl⟩)
      exact ⟨i, t, e.symm⟩) fun i => by
      obtain ⟨t, h⟩ := hdir i
      obtain ⟨k, s, e, p, hp, e'⟩ := (mem_corePoints T).1 h
      exact ⟨t, k, s, e.symm, p, hp, e'⟩
  obtain ⟨hcf, hpts⟩ := isCurvesIn_comp hT σ hθ hpos h1
  rw [hTp] at hpts
  obtain ⟨b', hb', hcore, hbT⟩ := exists_bands hj hF hcf
  rw [linkClass_mk hj hF hE hb' (hbT.trans hpts),
    ← placedWrithe_of_isBandsOf hj hb' (hbT.trans hpts)]
  exact mk_eq_of_core_eq hj hE v z δ hb hb' fun i s =>
    hj.injective ((hcore i s).trans (e i s).symm)

omit [TopologicalSpace M] in
/-- The directions of the centre lines of the bands of a link. -/
theorem mem_corePoints_of_isBandsOf {b : Fin n → ℝ × ℝ → M} {T : FramedCurves}
    (h : IsBandsOf j b T) (i : Fin n) (t : ℝ) :
    (j (b i (t, 0)), deriv (fun t => j (b i (t, 0))) t) ∈ corePoints T :=
  ⟨_, h.le (mem_points_closedCurves.2 ⟨i, t, 1, 1, 0, one_pos, one_pos, rfl⟩), by
    simp only [one_smul]; rfl⟩

omit [TopologicalSpace M] in
/-- The centre lines of the bands of a link run through its points. -/
theorem mem_fst_image_of_isBandsOf {b : Fin n → ℝ × ℝ → M} {T : FramedCurves}
    (h : IsBandsOf j b T) {x : R3} : x ∈ Prod.fst '' T.points ↔ ∃ i t, j (b i (t, 0)) = x := by
  rw [← h]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨i, t, a, y, d, -, -, rfl⟩ := mem_points_closedCurves.1 hq
    exact ⟨i, t, rfl⟩
  · rintro ⟨i, t, rfl⟩
    exact ⟨_, mem_points_closedCurves.2 ⟨i, t, 1, 1, 0, one_pos, one_pos, rfl⟩, rfl⟩

/-- Framed links with one core differ by a power of the framing variable. -/
theorem ofClass_linkClass_eq_of_corePoints [T2Space M] [FiniteDimensional ℝ E] [I.Boundaryless]
    (hj : IsPlacement F o j) (hF : thickening F ⊆ range j) (hE : Module.finrank ℝ E = 3)
    (v : Rˣ) (z δ : R) {T T' : ClosedLink F} (h : corePoints T.1 = corePoints T'.1) :
    FramedSkein.ofClass o (↑v⁻¹ : R) z δ (linkClass hj hF hE (Quot.mk _ T)) =
      v⁻¹ ^ (T.1.writhe - T'.1.writhe) •
        FramedSkein.ofClass o (↑v⁻¹ : R) z δ (linkClass hj hF hE (Quot.mk _ T')) := by
  obtain ⟨n, b, hb, hbT⟩ := exists_isBandsOf hj hF T'
  have hfst (L : FramedCurves) : Prod.fst '' L.points = Prod.fst '' corePoints L := by
    rw [corePoints, image_image]
  rw [linkClass_mk hj hF hE hb hbT, ← placedWrithe_of_isBandsOf hj hb hbT]
  exact ofClass_linkClass_eq hj hF hE v z δ hb
    (fun x => by rw [hfst, h, ← hfst]; exact mem_fst_image_of_isBandsOf hbT)
    fun i => ⟨0, h ▸ mem_corePoints_of_isBandsOf hbT i 0⟩

end SkeinStructure.PlacedSkein
