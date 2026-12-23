import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.Groove

/-!
# The new solid tori in the coordinates of the grooves

After surgery along cores pushed into a side, the groove about a core is filled by the new solid
torus: over each point of the boundary of the triangle lies a disc, whose rim is the loop of that
point of the old tube.

## Main definitions

* `Canon.SurgeryDiagram.groovePoint`: a point of a new solid torus.

## Main results

* `Canon.SurgeryDiagram.eq_of_dent_eq_groovePoint`: where it meets the dented side;
* `Canon.SurgeryDiagram.exists_groovePoint_eq`: it fills the groove.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff
open Canon.Link (onSolidTorus)
open Canon.Link.IsOpenTubeFamily (sphereTube)

namespace Canon.SurgeryDiagram

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {c : LayerCollar F} {m : ℕ} {b : Fin m → SignedBand F}
  {hb : Pairwise (Disjoint on fun i => range (b i).band)}

/-- The point of the solid torus over the boundary point `w` of the triangle at `z` in the disc. -/
def groovePoint {M : Type*} (τ' : Fin m → ℝ × ℂ → M) (i : Fin m) (w z : ℂ) : M :=
  onSolidTorus (τ' i) (Circle.exp w.arg, ‖w‖ * z)

/-- A point of a tube in the collar. -/
theorem sphereTube_surfaceTube (i : Fin m) (u : ℝ) (w : ℂ) :
    sphereTube (L := (surfaceLink c b hb).toLink) (surfaceTube c b) i
      (Circle.exp (2 * Real.pi * u), w) = sphereCollar c ((b i).band (u, w.re), 1 + w.im) :=
  congrArg toSphereThree
    (Link.onSolidTorus_tubeCover ((isOpenTubeFamily_surfaceTube c b hb).periodic i) (u, w))

/-- A nonzero complex number is a radius times a point of the circle at some time. -/
theorem exists_polar_time {z : ℂ} (hz : z ≠ 0) :
    ∃ (r u : ℝ), 0 < r ∧ z = r * (Circle.exp (2 * Real.pi * u) : ℂ) := by
  obtain ⟨r, a, hr, rfl⟩ := Link.IsSurgeryGluing.exists_polar hz
  refine ⟨r, Complex.arg a / (2 * Real.pi), hr, ?_⟩
  rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0), Circle.exp_arg]

/-- The norm of a radius times a point of the circle. -/
theorem norm_radius_mul {r : ℝ} (hr : 0 < r) (a : Circle) : ‖(r : ℂ) * (a : ℂ)‖ = r := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {ψ : SphereThree → M} {τ' : Fin m → ℝ × ℂ → M}
  (G : (surfaceLink c b hb).toLink.IsSurgeryGluing o (surfaceTube c b) ψ τ')
include G

theorem groovePoint_eq (i : Fin m) {w : ℂ} (hw : w ≠ 0) (u : ℝ) {r : ℝ} (hr : 0 < r) :
    groovePoint τ' i w (r * (Circle.exp (2 * Real.pi * u) : ℂ)) =
      ψ (sphereCollar c ((b i).band (u, r * w.re), 1 + r * w.im)) := by
  rw [groovePoint, ← mul_assoc, ← Complex.ofReal_mul]
  refine (G.onSolidTorus_eq i (Circle.exp w.arg) (Circle.exp (2 * Real.pi * u))
    (mul_pos (norm_pos_iff.2 hw) hr)).trans ?_
  have h : ((‖w‖ * r : ℝ) : ℂ) * (Circle.exp w.arg : ℂ) = r * w := by
    rw [Circle.coe_exp, mul_comm ‖w‖, Complex.ofReal_mul, mul_assoc,
      Complex.norm_mul_exp_arg_mul_I]
  rw [h, sphereTube_surfaceTube]
  simp

theorem groovePoint_zero_notMem (i : Fin m) (w : ℂ) :
    groovePoint τ' i w 0 ∉ ψ '' (surfaceLink c b hb).toLink.sphereImageᶜ := by
  rw [groovePoint, mul_zero]
  exact G.core_notMem i _

theorem sphereCollar_notMem_sphereImage (i : Fin m) {u s z : ℝ} (h : s ≠ 0 ∨ z ≠ 1) :
    sphereCollar c ((b i).band (u, s), z) ∉ (surfaceLink c b hb).toLink.sphereImage := by
  have hne : (⟨s, z - 1⟩ : ℂ) ≠ 0 := fun e => by
    rcases h with h | h
    · exact h (congrArg Complex.re e)
    · exact h (sub_eq_zero.1 (congrArg Complex.im e))
  simpa [sphereTube_surfaceTube] using
    G.tubes.sphereTube_notMem (i := i) (a := Circle.exp (2 * Real.pi * u)) hne

theorem continuousOn_groovePoint (i : Fin m) :
    ContinuousOn (fun p : ℂ × ℂ => groovePoint τ' i p.1 p.2) {p | p.1 ≠ 0} := by
  have hd : ContinuousOn (fun w : ℂ => Circle.exp w.arg) {0}ᶜ := by
    have hc : @IsInducing Circle ℂ _ _ ((↑) : Circle → ℂ) := ⟨rfl⟩
    rw [hc.continuousOn_iff]
    have hq : ContinuousOn (fun w : ℂ => w / (‖w‖ : ℂ)) {0}ᶜ :=
      continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
        fun w hw => by simpa using hw
    refine hq.congr fun w hw => ?_
    have h0 : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
    show ((Circle.exp w.arg : Circle) : ℂ) = w / (‖w‖ : ℂ)
    rw [Circle.coe_exp, eq_div_iff h0, mul_comm, Complex.norm_mul_exp_arg_mul_I]
  exact (Link.continuous_onSolidTorus (G.solid_periodic i)
    (continuous_iff_continuousAt.2 fun p =>
      (G.solid_localDiffeomorph i p).contMDiffAt.continuousAt)).comp_continuousOn
    ((hd.comp continuousOn_fst fun _ hp => hp).prodMk
      (((Complex.continuous_ofReal.comp (continuous_norm.comp continuous_fst)).mul
        continuous_snd).continuousOn))

theorem groovePoint_injective {i j : Fin m} {w w' z z' : ℂ} (hw : grooveNorm w = 1)
    (hw' : grooveNorm w' = 1) (h : groovePoint τ' i w z = groovePoint τ' j w' z') :
    i = j ∧ w = w' ∧ z = z' := by
  obtain ⟨rfl, ha, hz⟩ := G.onSolidTorus_injective h
  have key : ∀ w : ℂ, w = ‖w‖ • (Circle.exp w.arg : ℂ) := fun w => by
    rw [Complex.real_smul, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have e : w = w' := by
    have h1 := hw
    have h2 := hw'
    rw [key w, grooveNorm_smul (norm_nonneg _)] at h1
    rw [key w', grooveNorm_smul (norm_nonneg _), ← ha] at h2
    have hn : ‖w‖ = ‖w'‖ := mul_right_cancel₀
      (fun h0 => by rw [h0, mul_zero] at h2; exact zero_ne_one h2) (h1.trans h2.symm)
    rw [key w, key w', hn, ha]
  subst e
  exact ⟨rfl, rfl, mul_left_cancel₀ (by simpa using ne_zero_of_grooveNorm_eq_one hw) hz⟩

variable {W : Set SphereThree} (hside : ∀ p t, toSphereThree (c.toFun (p, t)) ∈ W ↔ 0 ≤ t)

include hside in
/-- Points of the new solid tori over the triangle are not in the other side. -/
theorem groovePoint_notMem_image_compl {i : Fin m} {w z : ℂ} (hw : grooveNorm w = 1)
    (hz : ‖z‖ ≤ 1) : groovePoint τ' i w z ∉ ψ '' Wᶜ := by
  rintro ⟨y, hy, e⟩
  have hyL : y ∉ (surfaceLink c b hb).toLink.sphereImage :=
    disjoint_left.1 (disjoint_sphereImage_surfaceLink c b hb hside) (.inl hy)
  rcases eq_or_ne z 0 with rfl | hz0
  · exact groovePoint_zero_notMem G i w ⟨y, hyL, e⟩
  obtain ⟨r, u, hr, rfl⟩ := exists_polar_time hz0
  have hr1 : r ≤ 1 := (norm_radius_mul hr _).symm.trans_le hz
  rw [groovePoint_eq G i (ne_zero_of_grooveNorm_eq_one hw) u hr] at e
  have him : -w.im ≤ 1 := (le_max_left _ _).trans hw.le
  have h0 : 0 ≤ 1 + r * w.im := by nlinarith
  have hL : sphereCollar c ((b i).band (u, r * w.re), 1 + r * w.im) ∉
      (surfaceLink c b hb).toLink.sphereImage := by
    refine sphereCollar_notMem_sphereImage G i ?_
    by_contra! h
    exact ne_zero_of_grooveNorm_eq_one hw (Complex.ext
      (by simpa [hr.ne'] using h.1) (by simpa [hr.ne'] using h.2))
  exact hy (G.exterior_injective hyL hL e ▸ (hside _ _).2 h0)

include hside in
/-- A point of the new solid tori on the surface is in the rim over the bottom. -/
theorem groovePoint_mem_middle_iff {i : Fin m} {w z : ℂ} (hw : grooveNorm w = 1) (hz : ‖z‖ ≤ 1) :
    groovePoint τ' i w z ∈ ψ '' middle c ↔ ‖z‖ = 1 ∧ w.im = -1 := by
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, e⟩
    have hpL : toSphereThree (c.toFun (p, 0)) ∉ (surfaceLink c b hb).toLink.sphereImage :=
      disjoint_left.1 (disjoint_sphereImage_surfaceLink c b hb hside) (.inr ⟨p, rfl⟩)
    rcases eq_or_ne z 0 with rfl | hz0
    · exact absurd ⟨_, hpL, e⟩ (groovePoint_zero_notMem G i w)
    obtain ⟨r, u, hr, rfl⟩ := exists_polar_time hz0
    rw [groovePoint_eq G i (ne_zero_of_grooveNorm_eq_one hw) u hr] at e
    have hr1 : r ≤ 1 := (norm_radius_mul hr _).symm.trans_le hz
    have him : -w.im ≤ 1 := (le_max_left _ _).trans hw.le
    have hne : r * w.re ≠ 0 ∨ 1 + r * w.im ≠ 1 := by
      by_contra! h
      exact ne_zero_of_grooveNorm_eq_one hw (Complex.ext
        (by simpa [hr.ne'] using h.1) (by simpa [hr.ne'] using h.2))
    have h := congrArg Prod.snd ((isOpenEmbedding_sphereCollar c).injective
      (G.exterior_injective hpL (sphereCollar_notMem_sphereImage G i hne) e))
    simp only at h
    have : r = 1 := by nlinarith
    subst this
    exact ⟨norm_radius_mul hr _, by linarith⟩
  · rintro ⟨hz1, him⟩
    obtain ⟨r, u, hr, rfl⟩ := exists_polar_time (z := z) (by rintro rfl; simp at hz1)
    obtain rfl : r = 1 := (norm_radius_mul hr _).symm.trans hz1
    rw [groovePoint_eq G i (ne_zero_of_grooveNorm_eq_one hw) u hr, one_mul, one_mul, him]
    rw [add_neg_cancel]
    exact mem_image_of_mem ψ ⟨(b i).band (u, w.re), rfl⟩

omit G in
include hb in
/-- The dent of a band. -/
theorem dent_band (i : Fin m) (u : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    dent b c (sphereCollar c ((b i).band (u, s), 0)) =
      sphereCollar c ((b i).band (u, s), 1 + (1 - 2 * |s|)) := by
  rw [dent_apply, tent_apply hb]
  simp only [lift]
  rw [max_eq_left (by linarith : 0 ≤ 1 - |s|), max_eq_left (by norm_num : (0 : ℝ) ≤ 1 - 0 / 4)]
  ring_nf

include hside

omit hside in
/-- Over the top the rim is the dented band. -/
theorem groovePoint_grooveLoop (i : Fin m) (u : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    groovePoint τ' i (grooveLoop s) (Circle.exp (2 * Real.pi * u) : ℂ) =
      ψ (dent b c (sphereCollar c ((b i).band (u, s), 0))) := by
  have hw := ne_zero_of_grooveNorm_eq_one (grooveNorm_grooveLoop (x := s) (by linarith))
  have h := groovePoint_eq G i hw u one_pos
  rw [Complex.ofReal_one, one_mul] at h
  rw [h, grooveLoop_of_abs_le hs, dent_band (c := c) (hb := hb) i u hs]
  simp only [one_mul]

/-- A new solid torus meets the dented side just in its rims over the top. -/
theorem eq_of_dent_eq_groovePoint {x : SphereThree} (hx : x ∈ W) {i : Fin m} {w z : ℂ}
    (hw : grooveNorm w = 1) (hz : ‖z‖ ≤ 1) (h : ψ (dent b c x) = groovePoint τ' i w z) :
    ∃ u : ℝ, |w.re| ≤ 1 ∧ w = grooveLoop w.re ∧ z = (Circle.exp (2 * Real.pi * u) : ℂ) ∧
      x = sphereCollar c ((b i).band (u, w.re), 0) := by
  have hxL := dent_notMem_sphereImage hside hb hx
  rcases eq_or_ne z 0 with rfl | hz0
  · exact absurd ⟨_, hxL, h⟩ (groovePoint_zero_notMem G i w)
  obtain ⟨r, u, hr, rfl⟩ := exists_polar_time hz0
  rw [groovePoint_eq G i (ne_zero_of_grooveNorm_eq_one hw) u hr] at h
  have hr1 : r ≤ 1 := (norm_radius_mul hr _).symm.trans_le hz
  have hne : r * w.re ≠ 0 ∨ 1 + r * w.im ≠ 1 := by
    by_contra! h
    exact ne_zero_of_grooveNorm_eq_one hw (Complex.ext
      (by simpa [hr.ne'] using h.1) (by simpa [hr.ne'] using h.2))
  have e := G.exterior_injective hxL (sphereCollar_notMem_sphereImage G i hne) h
  have hh := ((mem_image_dent_iff hside hb).1 ⟨x, hx, rfl⟩).2
    ((b i).band (u, r * w.re), 1 + r * w.im) e.symm
  simp only [tent_apply hb] at hh
  rw [abs_mul, abs_of_pos hr] at hh
  obtain ⟨h1, h2⟩ := max_le_iff.1 hw.le
  have hre : |w.re| ≤ 1 := by linarith
  have hm : 0 ≤ 1 - r * |w.re| := by nlinarith [abs_nonneg w.re]
  rw [max_eq_left hm] at hh
  -- so `r` is one and `w` on the top
  have hkey : 1 ≤ r * (2 * |w.re| + w.im) := by linarith
  have hpos : 0 < 2 * |w.re| + w.im := by
    by_contra hle
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hr.le (not_lt.1 hle)]
  have hr' : r = 1 := by nlinarith
  subst hr'
  have htop : w.im = 1 - 2 * |w.re| := by linarith
  have hwl : w = grooveLoop w.re := by
    rw [grooveLoop_of_abs_le hre]
    exact Complex.ext rfl htop
  refine ⟨u, hre, hwl, by rw [Complex.ofReal_one, one_mul],
    injOn_dent (c := c) hb hx ((hside _ _).2 le_rfl) ?_⟩
  rw [e, dent_band (c := c) (hb := hb) i u hre, one_mul, one_mul, htop]

/-- A point of the side off the link is a dented point or a point of a new solid torus. -/
theorem exists_groovePoint_eq {x : SphereThree} (hx : x ∈ W)
    (hxL : x ∉ (surfaceLink c b hb).toLink.sphereImage) (hxd : x ∉ dent b c '' W) :
    ∃ i w z, grooveNorm w = 1 ∧ ‖z‖ ≤ 1 ∧ ψ x = groovePoint τ' i w z := by
  obtain ⟨⟨p, z⟩, rfl, hlt⟩ : ∃ a, sphereCollar c a = x ∧ a.2 < tent b a.1 := by
    by_contra! h
    exact hxd ((mem_image_dent_iff hside hb).2 ⟨hx, h⟩)
  have hz : 0 ≤ z := (hside p z).1 hx
  obtain ⟨i, ⟨u, s⟩, rfl, hs, ht⟩ := exists_of_tent_pos hb (lt_of_le_of_lt hz hlt)
  simp only at hlt ht hs
  rw [ht] at hlt
  set v : ℂ := ⟨s, z - 1⟩
  have hv : v ≠ 0 := fun e => hxL <| by
    have hs0 : s = 0 := congrArg Complex.re e
    have hz1 : z = 1 := sub_eq_zero.1 (congrArg Complex.im e)
    subst hs0 hz1
    refine ⟨_, mem_iUnion.2 ⟨i, u, rfl⟩, congrArg toSphereThree ?_⟩
    exact congrArg c.toFun (Prod.ext rfl (add_zero _))
  have hN : 0 < grooveNorm v := grooveNorm_pos hv
  have hN1 : grooveNorm v ≤ 1 := max_le (by simp only [v]; linarith) (by simp only [v]; linarith)
  refine ⟨i, (grooveNorm v)⁻¹ • v, grooveNorm v * (Circle.exp (2 * Real.pi * u) : ℂ), ?_, ?_, ?_⟩
  · rw [grooveNorm_smul (inv_nonneg.2 hN.le), inv_mul_cancel₀ hN.ne']
  · rwa [norm_radius_mul hN]
  · rw [groovePoint_eq G i (smul_ne_zero (inv_ne_zero hN.ne') hv) u hN]
    simp [v, hN.ne', mul_inv_cancel_left₀]

end Canon.SurgeryDiagram
