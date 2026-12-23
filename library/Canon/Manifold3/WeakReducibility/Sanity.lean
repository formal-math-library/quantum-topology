/-
Tests for smooth discs, reducible and weakly reducible splittings and incompressible surfaces.
-/
import Canon.Lemmas.Manifold3.CliffordSplitting
import Canon.Lemmas.Manifold3.GenusBound.SpunDomainDouble
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Manifold.Orientation.ModelChange
import Canon.Manifold.Orientation.Sanity
import Canon.Manifold3.Models.StandardSurfaces
import Canon.Manifold3.Models.TorusBundles
import Canon.Lemmas.Manifold3.LevelSurface
import Canon.Lemmas.Manifold3.LevelCirclePush
import Canon.Lemmas.Manifold3.FlatLevelTorus
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Manifold3.SphereSurfaces
import Canon.Lemmas.Manifold3.WeakReducibilityModels
import Canon.Lemmas.Manifold3.Retract
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Surface.SphereSchoenflies
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Lemmas.Topology.CliffordSplitting
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Torus.Crossing
import Canon.Manifold3.Irreducible.Sanity
import Canon.Manifold3.HeegaardSplitting
import Canon.Manifold3.Incompressible
import Canon.Manifold3.WeakReducibility
import Canon.Surface.Basic.Witnesses.Genus
import Mathlib.Analysis.Complex.Circle

/-!
# Tests for reducibility, weak reducibility and closed incompressible surfaces

Discs are carried along by local diffeomorphisms and by symmetries of a pair; cones, folds and
wrapped discs are no smooth discs.  The flat disc across a solid cylinder is essential, the
equatorial disc of a ball is not.
-/

namespace Manifold3

open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace WeakReducibilityTest

/-- An injective immersion of a neighbourhood of the closed disc gives a smooth disc of space. -/
theorem isSmoothDisc_image {f : ℂ → E3} {U : Set ℂ} (hU : IsOpen U) (hDU : closedBall 0 1 ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (hinj : InjOn f (closedBall 0 1))
    (himm : ∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (fderiv ℝ f z)) :
    IsSmoothDisc (f '' closedBall 0 1) (f '' sphere 0 1) := by
  refine ⟨f, ⟨U, hU, hDU, hf.contMDiffOn⟩, hinj, fun z hz => ?_, rfl, rfl⟩
  rw [mfderiv_eq_fderiv]
  exact himm z hz

end WeakReducibilityTest

open WeakReducibilityTest

section Properties

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A smooth disc is homeomorphic to the closed disc and its boundary is a simple closed curve
contained in it. -/
theorem isSmoothDisc_topology [T2Space M] {D C : Set M} (h : IsSmoothDisc D C) :
    Nonempty (closedBall (0 : ℂ) 1 ≃ₜ D) ∧ C ⊆ D ∧ Surface.IsSimpleClosedCurve C := by
  obtain ⟨f, ⟨U, -, hBU, hf⟩, hinj, -, rfl, rfl⟩ := h
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hc : Continuous fun z : closedBall (0 : ℂ) 1 => f z :=
    (hf.continuousOn.mono hBU).domRestrict
  have hi : Function.Injective fun z : closedBall (0 : ℂ) 1 => f z :=
    fun a b hab => Subtype.ext (hinj a.2 b.2 hab)
  have hsub : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u => mem_closedBall_zero_iff.2 u.norm_coe.le
  refine ⟨⟨((hc.isClosedEmbedding hi).isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr (image_eq_range _ _).symm)⟩, image_mono sphere_subset_closedBall,
    fun u => f u, ?_, ?_⟩
  · have hcu : Continuous fun u : Circle => f u :=
      hc.comp (Continuous.subtype_mk continuous_subtype_val hsub)
    exact (hcu.isClosedEmbedding
      fun a b hab => Circle.ext (hinj (hsub a) (hsub b) hab)).isEmbedding
  · ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, mem_sphere_zero_iff_norm.2 u.norm_coe, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩

/-- A local diffeomorphism injective on a disc carries it to a smooth disc. -/
theorem isSmoothDisc_map {D C : Set M} (h : IsSmoothDisc D C) {F : M → N}
    (hF : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ F D) (hFi : InjOn F D) :
    IsSmoothDisc (F '' D) (F '' C) := by
  obtain ⟨f, ⟨U, hU, hBU, hf⟩, hinj, himm, rfl, rfl⟩ := h
  set W : Set M := interior {x | ContMDiffAt (𝓡 3) (𝓡 3) ∞ F x}
  have hW : f '' closedBall 0 1 ⊆ W := fun x hx => by
    obtain ⟨Φ, hxΦ, heq⟩ := hF ⟨x, hx⟩
    refine mem_interior.2 ⟨Φ.source, fun y hy => ?_, Φ.open_source, hxΦ⟩
    exact (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hy)).congr_of_eventuallyEq
      (heq.eventuallyEq_of_mem (Φ.open_source.mem_nhds hy))
  refine ⟨F ∘ f, ⟨U ∩ f ⁻¹' W, hf.continuousOn.isOpen_inter_preimage hU isOpen_interior,
    fun z hz => ⟨hBU hz, hW ⟨z, hz, rfl⟩⟩, fun z hz => ?_⟩, hFi.comp hinj (mapsTo_image _ _),
    fun z hz => ?_, image_comp _ _ _, image_comp _ _ _⟩
  · exact (ContMDiffAt.comp z (interior_subset hz.2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ F (f z))
      (hf.contMDiffAt (hU.mem_nhds hz.1))).contMDiffWithinAt
  · have hfz := (hf.contMDiffAt (hU.mem_nhds (hBU hz))).mdifferentiableAt (by simp)
    have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F (f z) := hF ⟨f z, z, hz, rfl⟩
    rw [mfderiv_comp z (hl.mdifferentiableAt (by simp)) hfz]
    exact ((hl.mfderivToContinuousLinearEquiv (by simp)).injective).comp (himm z hz)

/-- A disc that bounds in the boundary surface is not essential, and essential discs of a piece
are contained in it. -/
theorem isEssentialDiscIn_spec {H D : Set M} (h : IsEssentialDiscIn H D) :
    D ⊆ H ∧ IsSmoothDisc D (D ∩ frontier H) ∧
      ¬ Surface.BoundsDisk (X := ↥(frontier H)) (Subtype.val ⁻¹' D) :=
  ⟨h.2.1, h.1, h.2.2⟩

/-- The topological loop condition excludes compressing discs. -/
theorem not_isCompressingDisc_of_isLoopIncompressible [T2Space M] {S : Set M}
    (hS : IsLoopIncompressible S) (D : Set M) : ¬ IsCompressingDisc S D := by
  rintro ⟨⟨f, ⟨U, -, hBU, hf⟩, hinj, -, hD, hC⟩, hnot⟩
  exact hnot (boundsDisk_of_isLoopIncompressible hS (hf.continuousOn.mono hBU) hinj hD hC)

/-- A pair exchanged by a diffeomorphism fixing the boundary is reducible as soon as one piece
has an essential disc. -/
theorem isReducibleSplitting_of_symmetric {H₁ H₂ : Set M} (R : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
    (hR : R '' H₁ = H₂) (hfix : ∀ x ∈ frontier H₁, R x = x) {D : Set M}
    (hD : IsEssentialDiscIn H₁ D) :
    IsReducibleSplitting H₁ H₂ ∧ frontier H₂ = frontier H₁ ∧ IsEssentialDiscIn H₂ (R '' D) ∧
      R '' D ∩ frontier H₂ = D ∩ frontier H₁ := by
  have hfr : frontier H₂ = frontier H₁ := by
    rw [← hR]
    exact (R.toHomeomorph.image_frontier H₁).symm.trans
      ((Set.image_congr hfix).trans (image_id' _))
  have hinter : R '' D ∩ frontier H₂ = D ∩ frontier H₁ := by
    rw [hfr]
    ext x
    refine ⟨?_, fun hx => ⟨⟨x, hx.1, hfix x hx.2⟩, hx.2⟩⟩
    rintro ⟨⟨y, hy, rfl⟩, hx⟩
    have h : R y = y := R.injective (hfix _ hx)
    exact ⟨h.symm ▸ hy, hx⟩
  have hE : IsEssentialDiscIn H₂ (R '' D) := by
    refine ⟨?_, hR ▸ image_mono hD.2.1, ?_⟩
    · have := isSmoothDisc_map hD.1 (fun x => R.isLocalDiffeomorph x) R.injective.injOn
      have himg : R '' (D ∩ frontier H₁) = R '' D ∩ frontier H₂ := by
        rw [Set.image_congr (s := D ∩ frontier H₁) fun x hx => hfix x hx.2, image_id', hinter]
      rwa [himg] at this
    · have : (Subtype.val ⁻¹' (R '' D) : Set ↥(frontier H₂)) =
          Homeomorph.setCongr hfr.symm '' (Subtype.val ⁻¹' D) := by
        ext x
        have hiff := Set.ext_iff.1 hinter x
        have hx1 : (x : M) ∈ frontier H₁ := hfr ▸ x.2
        have hx : (x : M) ∈ R '' D ↔ (x : M) ∈ D :=
          ⟨fun h => (hiff.1 ⟨h, x.2⟩).1, fun h => (hiff.2 ⟨h, hx1⟩).1⟩
        exact ⟨fun h => ⟨⟨x, hfr ▸ x.2⟩, hx.1 h, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hx.2 hy⟩
      rw [this, Surface.boundsDisk_image_homeomorph]
      exact hD.2.2
  exact ⟨⟨D, R '' D, hD, hE, hinter.symm⟩, hfr, hE, hinter⟩

end Properties

namespace WeakReducibilityTest

/-- Conditions on a parametrisation giving an essential disc of a piece of space. -/
theorem isEssentialDiscIn_param {H : Set E3} {f : ℂ → E3} {U : Set ℂ} (hU : IsOpen U)
    (hDU : closedBall 0 1 ⊆ U) (hf : ContDiffOn ℝ ∞ f U) {g : E3 → ℂ}
    (hleft : ∀ w ∈ U, g (f w) = w) (hg : ∀ w ∈ U, DifferentiableAt ℝ g (f w))
    (hin : ∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ H)
    (hfr : ∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ frontier H ↔ ‖z‖ = 1)
    (r : C(↥(frontier H), Circle)) (hr : ∀ (x : ↥(frontier H)) (u : Circle), (x : E3) = f u → r x = u) :
    IsEssentialDiscIn H (f '' closedBall 0 1) := by
  have hcirc : f '' closedBall 0 1 ∩ frontier H = f '' sphere 0 1 := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hx⟩
      exact ⟨z, mem_sphere_zero_iff_norm.2 ((hfr z hz).1 hx), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨mem_image_of_mem f (sphere_subset_closedBall hz),
        (hfr z (sphere_subset_closedBall hz)).2 (mem_sphere_zero_iff_norm.1 hz)⟩
  have hinj : InjOn f (closedBall 0 1) := fun a ha b hb h => by
    rw [← hleft a (hDU ha), ← hleft b (hDU hb), h]
  refine ⟨hcirc ▸ isSmoothDisc_image hU hDU hf hinj fun z hz =>
    injective_fderiv_of_leftInverse (hU.mem_nhds (hDU hz))
      ((hf.contDiffAt (hU.mem_nhds (hDU hz))).differentiableAt (by simp)) (hg z (hDU hz)) hleft,
    image_subset_iff.2 hin, ?_⟩
  have hu : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 :=
    fun u => mem_closedBall_zero_iff.2 u.norm_coe.le
  let γ : C(Circle, ↥(frontier H)) :=
    ⟨fun u => ⟨f u, (hfr u (hu u)).2 u.norm_coe⟩, Continuous.subtype_mk
      ((hf.continuousOn.mono hDU).comp_continuous continuous_subtype_val hu) _⟩
  refine not_boundsDisk_of_retraction γ r (fun u => hr _ u rfl) ?_
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact mem_image_of_mem f (hu u)
  · intro hx
    obtain ⟨z, hz, hzx⟩ := hcirc.subset ⟨hx, x.2⟩
    exact ⟨⟨z, hz⟩, Subtype.ext hzx⟩

end WeakReducibilityTest

section Examples

/-- A flat disc across a solid cylinder is an essential disc of it, with the round circle as
boundary. -/
theorem isEssentialDiscIn_cylinder (c h : ℝ) :
    IsEssentialDiscIn (cylinder c) (flat c h '' closedBall 0 1) := by
  refine isEssentialDiscIn_param isOpen_univ (subset_univ _)
    (contDiff_param (contDiff_const.add Complex.reCLM.contDiff) Complex.imCLM.contDiff
      contDiff_const).contDiffOn (g := shadow c)
    (fun w _ => by simp [shadow, flat, param, Complex.re_add_im])
    (fun w _ => by unfold shadow; fun_prop) (fun z hz => ?_) (fun z hz => ?_) (retractCylinder c)
    fun x u hx => Circle.ext ?_
  · rw [(frontier_cylinder c).1]
    simpa [shadow, flat, param, Complex.re_add_im] using hz
  · rw [(frontier_cylinder c).2]
    simp [shadow, flat, param, Complex.re_add_im]
  · show shadow c x = u
    rw [hx]
    simp [shadow, flat, param, Complex.re_add_im]

/-- The same disc lies outside the complementary piece and is no essential disc of it. -/
theorem not_isEssentialDiscIn_outside (h : ℝ) :
    ¬ IsEssentialDiscIn outside (flat 0 h '' closedBall 0 1) := fun hd => by
  have := hd.2.1 ⟨0, by simp, rfl⟩
  norm_num [outside, flat, param] at this

/-- Of two cylinders side by side the pair is weakly reducible and not reducible: the boundary
circles can be disjoint and cannot be equal. -/
theorem isWeaklyReducibleSplitting_two_cylinders :
    IsWeaklyReducibleSplitting (cylinder 0) (cylinder 5) ∧
      ¬ IsReducibleSplitting (cylinder 0) (cylinder 5) := by
  have hdisj : Disjoint (frontier (cylinder 0)) (frontier (cylinder 5)) := by
    rw [Set.disjoint_left]
    intro q hq hq'
    rw [(frontier_cylinder _).2, mem_preimage, mem_sphere_zero_iff_norm] at hq hq'
    have h0 := norm_shadow_sq 0 q
    have h5 := norm_shadow_sq 5 q
    rw [hq] at h0
    rw [hq'] at h5
    nlinarith [sq_nonneg (q 1)]
  refine ⟨⟨_, _, isEssentialDiscIn_cylinder 0 0, isEssentialDiscIn_cylinder 5 0,
    hdisj.mono inter_subset_right inter_subset_right⟩, ?_⟩
  rintro ⟨D, E, hD, hE, h⟩
  obtain ⟨f, -, -, -, -, hC⟩ := hD.1
  have hx : f 1 ∈ D ∩ frontier (cylinder 0) := hC ▸ mem_image_of_mem f (by simp)
  exact Set.disjoint_left.1 hdisj hx.2 (h ▸ hx).2

/-- A piece whose boundary is a sphere has no essential disc. -/
theorem not_isEssentialDiscIn_of_sphere {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] {H D : Set M}
    (e : ↥(frontier H) ≃ₜ sphere (0 : E3) 1) : ¬ IsEssentialDiscIn H D := by
  rintro ⟨hD, -, hnot⟩
  apply hnot
  rw [← boundsDisk_map e (E := Subtype.val '' (e '' (Subtype.val ⁻¹' D))) fun x => by simp]
  refine Surface.IsSimpleClosedCurve.boundsDisk_sphere ?_
  rw [preimage_image_eq _ Subtype.val_injective, Surface.isSimpleClosedCurve_image_homeomorph]
  obtain ⟨γ, hγ, hr⟩ := (isSmoothDisc_topology hD).2.2
  have hmem : ∀ u, γ u ∈ frontier H := fun u => (hr ▸ mem_range_self u : γ u ∈ D ∩ frontier H).2
  refine ⟨fun u => ⟨γ u, hmem u⟩, hγ.codRestrict _ hmem, ?_⟩
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact (hr ▸ mem_range_self u : γ u ∈ D ∩ frontier H).1
  · intro hx
    obtain ⟨u, hu⟩ : (x : M) ∈ range γ := hr ▸ ⟨hx, x.2⟩
    exact ⟨u, Subtype.ext hu⟩

/-- A round ball has no essential disc: so paired with a cylinder, in either order, it gives a
pair neither reducible nor weakly reducible. -/
theorem not_reducible_ball_cylinder :
    (∀ D, ¬ IsEssentialDiscIn (closedBall (0 : E3) 1) D) ∧
      ¬ IsReducibleSplitting (cylinder 0) (closedBall (0 : E3) 1) ∧
      ¬ IsReducibleSplitting (closedBall (0 : E3) 1) (cylinder 0) ∧
      ¬ IsWeaklyReducibleSplitting (cylinder 0) (closedBall (0 : E3) 1) ∧
      ¬ IsWeaklyReducibleSplitting (closedBall (0 : E3) 1) (cylinder 0) := by
  have hb : ∀ D, ¬ IsEssentialDiscIn (closedBall (0 : E3) 1) D := fun D =>
    not_isEssentialDiscIn_of_sphere (Homeomorph.setCongr (frontier_closedBall _ one_ne_zero))
  exact ⟨hb, fun ⟨_, E, _, hE, _⟩ => hb E hE, fun ⟨D, _, hD, _, _⟩ => hb D hD,
    fun ⟨_, E, _, hE, _⟩ => hb E hE, fun ⟨D, _, hD, _, _⟩ => hb D hD⟩

/-- A smooth handlebody of genus zero has no essential disc, so a splitting of genus zero is
neither reducible nor weakly reducible. -/
theorem not_reducible_genus_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    {H₁ H₂ : Set M}
    (h : IsSmoothHeegaardSplitting 0 H₁ H₂) :
    ¬ IsReducibleSplitting H₁ H₂ ∧ ¬ IsWeaklyReducibleSplitting H₁ H₂ := by
  obtain ⟨e⟩ := h.isSmoothHandlebody_fst.nonempty_homeomorph_frontier
  have e' : ↥(frontier H₁) ≃ₜ sphere (0 : E3) 1 := e.trans (Homeomorph.setCongr (by
    ext q
    rw [mem_sphere_zero_iff_norm, Surface.standard, mem_ofPred_eq,
      ← sq_eq_sq₀ (norm_nonneg q) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [sq_abs]
    constructor <;> intro hq <;> linarith))
  exact ⟨fun ⟨D, _, hD, _, _⟩ => not_isEssentialDiscIn_of_sphere e' hD,
    fun ⟨D, _, hD, _, _⟩ => not_isEssentialDiscIn_of_sphere e' hD⟩

end Examples

namespace WeakReducibilityTest

open Surface.StandardModel

/-- The positive factor of the equation of the torus at distance `t` from the axis. -/
noncomputable def torusWidth (t : ℝ) : ℝ := Real.sqrt ((1 + t) * (t + 1 / 3))

/-- The meridian disc of the standard solid torus in the half `s · y > 0` of the plane `x = 0`,
for `s = 1` or `s = -1`. -/
noncomputable def meridian (s : ℝ) : ℂ → E3 :=
  param (fun _ => 0) (fun z => s * (2 / 3 + z.re / 3))
    fun z => torusWidth (2 / 3 + z.re / 3) * z.im / 3

/-- The model of genus one. -/
theorem mem_torusModel_iff (q : E3) :
    (q ∈ smoothHandlebody 1 ↔
      q 2 ^ 2 ≤ (1 - q 0 ^ 2 - q 1 ^ 2) * (q 0 ^ 2 + q 1 ^ 2 - 1 / 9)) ∧
    (q ∈ frontier (smoothHandlebody 1) ↔
      q 2 ^ 2 = (1 - q 0 ^ 2 - q 1 ^ 2) * (q 0 ^ 2 + q 1 ^ 2 - 1 / 9)) := by
  refine ⟨?_, ?_⟩
  · simp only [smoothHandlebody, mem_ofPred_eq, Fin.prod_univ_one, Fin.val_zero, Nat.cast_zero,
      Nat.cast_one]
    norm_num
  · rw [frontier_smoothHandlebody]
    show q ∈ Surface.standard 1 ↔ _
    simp only [Surface.standard, mem_ofPred_eq, Fin.prod_univ_one, Fin.val_zero, Nat.cast_zero,
      Nat.cast_one]
    norm_num

/-- The equation along a meridian disc. -/
theorem meridian_equation {s : ℝ} (hs : s ^ 2 = 1) {z : ℂ} (hz : -1 ≤ z.re) :
    (1 - meridian s z 0 ^ 2 - meridian s z 1 ^ 2) *
        (meridian s z 0 ^ 2 + meridian s z 1 ^ 2 - 1 / 9) - meridian s z 2 ^ 2 =
      (1 + (2 / 3 + z.re / 3)) * (2 / 3 + z.re / 3 + 1 / 3) / 9 *
        (1 - z.re ^ 2 - z.im ^ 2) ∧
    0 < (1 + (2 / 3 + z.re / 3)) * (2 / 3 + z.re / 3 + 1 / 3) := by
  have hq : 0 < (1 + (2 / 3 + z.re / 3)) * (2 / 3 + z.re / 3 + 1 / 3) := by
    apply mul_pos <;> linarith
  refine ⟨?_, hq⟩
  simp only [meridian, param, torusWidth, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, WithLp.ofLp_toLp]
  rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hq.le, hs]
  ring

/-- The distance from the axis. -/
noncomputable def axisDist (q : E3) : ℝ := Real.sqrt (q 0 ^ 2 + q 1 ^ 2)

/-- The angle about the core of the solid torus, before normalising. -/
noncomputable def aroundCore (q : E3) : ℂ :=
  ((3 * axisDist q - 2 : ℝ) : ℂ) + ((3 * q 2 / torusWidth (axisDist q) : ℝ) : ℂ) * Complex.I

/-- The torus misses the core. -/
theorem aroundCore_ne_zero (q : frontier (smoothHandlebody 1)) : aroundCore q ≠ 0 := by
  intro h
  have hq := (mem_torusModel_iff q.1).2.1 q.2
  have h0 : 0 ≤ axisDist q.1 := Real.sqrt_nonneg _
  have hw : 0 < torusWidth (axisDist q.1) := Real.sqrt_pos.2 (by positivity)
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [aroundCore] at hre him
  have hz : q.1 2 = 0 := by
    rcases him with h | h
    · linarith
    · exact absurd h hw.ne'
  have hd : q.1 0 ^ 2 + q.1 1 ^ 2 = axisDist q.1 ^ 2 := (Real.sq_sqrt (by positivity)).symm
  rw [hz] at hq
  have h23 : axisDist q.1 = 2 / 3 := by linarith
  rw [sub_sub, hd, h23] at hq
  norm_num at hq

/-- Turning about the core retracts the torus onto a meridian. -/
noncomputable def retractTorus : C(↥(frontier (smoothHandlebody 1)), Circle) :=
  ⟨fun q => ⟨aroundCore q / ↑‖aroundCore q‖, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm]
      exact div_self (norm_ne_zero_iff.2 (aroundCore_ne_zero q)))⟩,
    by
      have hd : Continuous fun q : ↥(frontier (smoothHandlebody 1)) => axisDist q :=
        Real.continuous_sqrt.comp (by fun_prop)
      have hw : Continuous fun q : ↥(frontier (smoothHandlebody 1)) => torusWidth (axisDist q) :=
        Real.continuous_sqrt.comp (by fun_prop)
      have hc : Continuous fun q : ↥(frontier (smoothHandlebody 1)) => aroundCore q :=
        (Complex.continuous_ofReal.comp ((continuous_const.mul hd).sub continuous_const)).add
          ((Complex.continuous_ofReal.comp
            ((Continuous.mul continuous_const (by fun_prop)).div hw fun q =>
              (Real.sqrt_pos.2 (by
                have := Real.sqrt_nonneg (q.1 0 ^ 2 + q.1 1 ^ 2)
                simp only [axisDist]
                positivity)).ne')).mul continuous_const)
      exact (hc.div (Complex.continuous_ofReal.comp hc.norm) fun q => by
        simpa using aroundCore_ne_zero q).subtype_mk _⟩

end WeakReducibilityTest

section Examples

open Surface.StandardModel

/-- Each meridian disc of the standard solid torus is essential in it. -/
theorem isEssentialDiscIn_meridian {s : ℝ} (hs : s ^ 2 = 1) :
    IsEssentialDiscIn (smoothHandlebody 1) (meridian s '' closedBall 0 1) := by
  have hy : ∀ z ∈ ball (0 : ℂ) 2, 0 < 2 / 3 + z.re / 3 := fun z hz => by
    have := (abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz))).1
    linarith
  have hball : ∀ z ∈ closedBall (0 : ℂ) 1, -1 ≤ z.re ∧ z.re ^ 2 + z.im ^ 2 ≤ 1 := fun z hz => by
    have hn := mem_closedBall_zero_iff.1 hz
    refine ⟨(abs_le.1 ((Complex.abs_re_le_norm z).trans hn)).1, ?_⟩
    have := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg z]
  refine isEssentialDiscIn_param isOpen_ball
    (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))
    ?_ (g := fun q => ((3 * (s * q 1) - 2 : ℝ) : ℂ) +
      ((3 * q 2 / torusWidth (s * q 1) : ℝ) : ℂ) * Complex.I) (fun w hw => ?_) (fun w hw => ?_)
    (fun z hz => ?_) (fun z hz => ?_) retractTorus fun x u hx => Circle.ext ?_
  · refine fun z hz => ContDiffAt.contDiffWithinAt ?_
    have h := hy z hz
    have hsqrt : ContDiffAt ℝ ∞ (fun w : ℂ => torusWidth (2 / 3 + w.re / 3)) z :=
      ((contDiffAt_const.add (contDiffAt_const.add (Complex.reCLM.contDiff.contDiffAt.div_const _)))
        |>.mul ((contDiffAt_const.add (Complex.reCLM.contDiff.contDiffAt.div_const _)).add
          contDiffAt_const)).sqrt (mul_pos (show (0 : ℝ) < 1 + (2 / 3 + z.re / 3) by linarith)
          (show (0 : ℝ) < 2 / 3 + z.re / 3 + 1 / 3 by linarith)).ne'
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i <;> simp [meridian, param]
    · exact contDiffAt_const
    · exact contDiffAt_const.mul
        (contDiffAt_const.add (Complex.reCLM.contDiff.contDiffAt.div_const _))
    · exact (hsqrt.mul Complex.imCLM.contDiff.contDiffAt).div_const _
  · have h := hy w hw
    have hw : torusWidth (2 / 3 + w.re / 3) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hst : s * (s * (2 / 3 + w.re / 3)) = 2 / 3 + w.re / 3 := by rw [← mul_assoc, ← sq, hs,
      one_mul]
    apply Complex.ext <;> simp [meridian, param, hst]
    · ring
    · generalize torusWidth (2 / 3 + w.re / 3) = T at hw ⊢
      field_simp
  · have h := hy w hw
    have hq : 0 < (1 + s * (meridian s w) 1) * (s * (meridian s w) 1 + 1 / 3) := by
      have : s * (meridian s w) 1 = 2 / 3 + w.re / 3 := by
        simp [meridian, param, ← mul_assoc, ← sq, hs]
      rw [this]
      positivity
    have hd1 : DifferentiableAt ℝ (fun q : E3 => torusWidth (s * q 1)) (meridian s w) := by
      unfold torusWidth
      exact DifferentiableAt.sqrt (by fun_prop) hq.ne'
    have hd0 : DifferentiableAt ℝ (fun q : E3 => 3 * q 2) (meridian s w) := by fun_prop
    have hne : torusWidth (s * (meridian s w) 1) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
    have hd : DifferentiableAt ℝ (fun q : E3 => 3 * q 2 / torusWidth (s * q 1)) (meridian s w) :=
      by simpa [div_eq_mul_inv, Pi.mul_def, Pi.inv_def] using hd0.mul (hd1.inv (by simpa using hne))
    exact DifferentiableAt.add
      (Complex.ofRealCLM.differentiableAt.comp _
        (f := fun q : E3 => 3 * (s * q 1) - 2) (by fun_prop))
      ((Complex.ofRealCLM.differentiableAt.comp _ hd).mul_const _)
  · rw [(mem_torusModel_iff _).1]
    have ⟨he, hq⟩ := meridian_equation hs (hball z hz).1
    have := (hball z hz).2
    nlinarith
  · rw [(mem_torusModel_iff _).2]
    have ⟨he, hq⟩ := meridian_equation hs (hball z hz).1
    have hn : ‖z‖ = 1 ↔ 1 - z.re ^ 2 - z.im ^ 2 = 0 := by
      rw [← sq_eq_sq₀ (norm_nonneg z) zero_le_one, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      constructor <;> intro h <;> linarith
    rw [hn]
    constructor
    · intro h
      rw [h, sub_self] at he
      rcases mul_eq_zero.1 he.symm with h' | h'
      · linarith
      · exact h'
    · intro h
      rw [h, mul_zero] at he
      linarith
  · show aroundCore x / ↑‖aroundCore x‖ = u
    have hu := (hball u (mem_closedBall_zero_iff.2 u.norm_coe.le)).1
    have hd : axisDist x = 2 / 3 + (u : ℂ).re / 3 := by
      rw [axisDist, hx]
      simp [meridian, param, mul_pow, hs]
      exact Real.sqrt_sq (by linarith)
    have hw : torusWidth (2 / 3 + (u : ℂ).re / 3) ≠ 0 :=
      (Real.sqrt_pos.2 (meridian_equation hs hu).2).ne'
    have hval : aroundCore x = u := by
      rw [aroundCore, hd, hx]
      apply Complex.ext <;> simp [meridian, param]
      · ring
      · generalize torusWidth (2 / 3 + (u : ℂ).re / 3) = T at hw ⊢
        field_simp
    rw [hval, u.norm_coe, Complex.ofReal_one, div_one]

/-- An injective local diffeomorphism of a compact piece carries its essential discs to essential
discs of the image. -/
theorem isEssentialDiscIn_map {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] {H D : Set E3} {F : E3 → M}
    (hH : IsCompact H) (hF : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ F H) (hFi : InjOn F H)
    (hfr : frontier (F '' H) = F '' frontier H) (hD : IsEssentialDiscIn H D) :
    IsEssentialDiscIn (F '' H) (F '' D) ∧
      F '' D ∩ frontier (F '' H) = F '' (D ∩ frontier H) := by
  have hsub : frontier H ⊆ H := hH.isClosed.frontier_subset
  have hinter : F '' D ∩ frontier (F '' H) = F '' (D ∩ frontier H) := by
    rw [hfr, hFi.image_inter hD.2.1 hsub]
  refine ⟨⟨?_, image_mono hD.2.1, ?_⟩, hinter⟩
  · rw [hinter]
    exact isSmoothDisc_map hD.1 (fun x => hF ⟨x, hD.2.1 x.2⟩) (hFi.mono hD.2.1)
  · have : CompactSpace ↥(frontier H) :=
      isCompact_iff_compactSpace.1 (hH.of_isClosed_subset isClosed_frontier hsub)
    have hc : Continuous fun x : ↥(frontier H) => F x :=
      (hF.contMDiffOn.continuousOn.mono hsub).domRestrict
    intro hb
    have h2 : Subtype.val ⁻¹' (F '' D) =
        (fun x : ↥(frontier H) => (⟨F x, hfr ▸ mem_image_of_mem F x.2⟩ : ↥(frontier (F '' H)))) ''
          (Subtype.val ⁻¹' D) := by
      ext y
      constructor
      · intro hy
        obtain ⟨x, hx, hxy⟩ := hinter.subset ⟨hy, y.2⟩
        exact ⟨⟨x, hx.2⟩, hx.1, Subtype.ext hxy⟩
      · rintro ⟨x, hx, rfl⟩
        exact mem_image_of_mem F hx
    let e' : ↥(frontier H) ≃ₜ ↥(frontier (F '' H)) :=
      Continuous.homeoOfEquivCompactToT2
        (f := Equiv.ofBijective (fun x => ⟨F x, hfr ▸ mem_image_of_mem F x.2⟩)
          ⟨fun a b h => Subtype.ext (hFi (hsub a.2) (hsub b.2) (congrArg Subtype.val h)),
            fun y => by
              obtain ⟨x, hx, hxy⟩ := hfr.subset y.2
              exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩) (hc.subtype_mk _)
    rw [h2] at hb
    exact hD.2.2 ((Surface.boundsDisk_image_homeomorph e' _).1 hb)

/-- Every smooth handlebody of genus one has two essential discs with disjoint boundaries. -/
theorem exists_disjoint_isEssentialDiscIn {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] {H : Set M}
    (h : IsSmoothHandlebody 1 H) :
    ∃ D E, IsEssentialDiscIn H D ∧ IsEssentialDiscIn H E ∧
      Disjoint (D ∩ frontier H) (E ∩ frontier H) := by
  obtain ⟨F, hF, hFi, rfl⟩ := h
  have hfr : frontier (F '' smoothHandlebody 1) = F '' frontier (smoothHandlebody 1) := by
    rw [IsSmoothHandlebody.frontier_eq hF hFi, frontier_smoothHandlebody]
  obtain ⟨hD, hDi⟩ := isEssentialDiscIn_map (isCompact_smoothHandlebody 1) hF hFi hfr
    (isEssentialDiscIn_meridian (s := 1) (by norm_num))
  obtain ⟨hE, hEi⟩ := isEssentialDiscIn_map (isCompact_smoothHandlebody 1) hF hFi hfr
    (isEssentialDiscIn_meridian (s := -1) (by norm_num))
  refine ⟨_, _, hD, hE, ?_⟩
  rw [hDi, hEi, Set.disjoint_left]
  rintro _ ⟨a, ⟨⟨z, hz, rfl⟩, hzf⟩, rfl⟩ ⟨b, ⟨⟨w, hw, rfl⟩, hwf⟩, hbw⟩
  have hsub := (isClosed_smoothHandlebody 1).frontier_subset
  have he := congrArg (fun q : E3 => q 1) (hFi (hsub hwf) (hsub hzf) hbw)
  have h1 := (abs_le.1 ((Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz))).1
  have h2 := (abs_le.1 ((Complex.abs_re_le_norm w).trans (mem_closedBall_zero_iff.1 hw))).1
  simp [meridian, param] at he
  linarith

open Surface.StandardModel in
/-- An essential disc of a smooth handlebody has a copy pushed off it: a second essential disc
with disjoint boundary circle. -/
theorem exists_isEssentialDiscIn_pushed {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] {g : ℕ}
    {H D : Set M} (h : IsSmoothHandlebody g H) (hD : IsEssentialDiscIn H D) :
    ∃ E, IsEssentialDiscIn H E ∧ Disjoint (E ∩ frontier H) (D ∩ frontier H) := by
  obtain ⟨F, hF, hFi, rfl⟩ := h
  set K := smoothHandlebody g with hKdef
  have hK : IsCompact K := isCompact_smoothHandlebody g
  have hfrK : frontier K = carrier g := frontier_smoothHandlebody g
  have hsub : frontier K ⊆ K := hK.isClosed.frontier_subset
  have hfr : frontier (F '' K) = F '' frontier K := by
    rw [IsSmoothHandlebody.frontier_eq hF hFi, hfrK]
  -- an inverse of the embedding, smooth about the handlebody
  obtain ⟨V, hV, hKV, hVi⟩ := hFi.exists_isOpen_superset hK (fun q hq => by
      obtain ⟨Φ, hqΦ, heq⟩ := hF ⟨q, hq⟩
      exact (Φ.contMDiffOn.continuousOn.congr heq).continuousAt (Φ.open_source.mem_nhds hqΦ))
    fun q hq => by
      obtain ⟨Φ, hqΦ, heq⟩ := hF ⟨q, hq⟩
      exact ⟨Φ.source, Φ.open_source.mem_nhds hqΦ,
        Φ.toPartialEquiv.injOn.congr fun a ha => (heq ha).symm⟩
  set G := Function.invFunOn F V
  have hG : ∀ q ∈ V, G (F q) = q := fun q hq => hVi.leftInvOn_invFunOn hq
  have hGs : ∀ y ∈ F '' K, ContMDiffAt (𝓡 3) (𝓡 3) ∞ G y ∧ ∀ᶠ u in 𝓝 y, F (G u) = u := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨Φ, hqΦ, heq⟩ := hF ⟨q, hq⟩
    let e := Φ.toOpenPartialHomeomorph
    have hW : e '' (Φ.source ∩ V) ∈ 𝓝 (F q) :=
      (e.isOpen_image_of_subset_source (Φ.open_source.inter hV) inter_subset_left).mem_nhds
        ⟨q, ⟨hqΦ, hKV hq⟩, (heq hqΦ).symm⟩
    have hGe : ∀ p ∈ Φ.source ∩ V, G (e p) = p := fun p hp => by
      show G (Φ p) = p
      rw [← heq hp.1]
      exact hG p hp.2
    refine ⟨((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds
      (heq hqΦ ▸ Φ.toPartialEquiv.map_source hqΦ))).congr_of_eventuallyEq ?_), ?_⟩
    · filter_upwards [hW]
      rintro _ ⟨p, hp, rfl⟩
      rw [hGe p hp]
      exact (Φ.toPartialEquiv.left_inv hp.1).symm
    · filter_upwards [hW]
      rintro _ ⟨p, hp, rfl⟩
      rw [hGe p hp]
      exact heq hp.1
  -- the disc read in the model, with its circle in the regular zero level of the defect
  obtain ⟨⟨f, ⟨U, hU, hBU, hf⟩, hinj, himm, hfD, hfC⟩, hDH, hess⟩ := hD
  have hfH : ∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ F '' K :=
    fun z hz => hDH (hfD ▸ mem_image_of_mem f hz)
  set f₀ : ℂ → E3 := G ∘ f with hf₀
  have hFf : ∀ z ∈ closedBall (0 : ℂ) 1, F (f₀ z) = f z := fun z hz => by
    exact (hGs _ (hfH z hz)).2.self_of_nhds
  have hf₀at : ∀ z ∈ closedBall (0 : ℂ) 1, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ f₀ z := fun z hz =>
    (hGs _ (hfH z hz)).1.comp z (hf.contMDiffAt (hU.mem_nhds (hBU hz)))
  obtain ⟨U₀, hU₀, hBU₀, hf₀s⟩ : ∃ U₀ : Set ℂ, IsOpen U₀ ∧ closedBall 0 1 ⊆ U₀ ∧
      ContDiffOn ℝ ∞ f₀ U₀ := by
    set W : Set M := interior {y | ContMDiffAt (𝓡 3) (𝓡 3) ∞ G y}
    have hW : F '' K ⊆ W := by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨Φ, hqΦ, heq⟩ := hF ⟨q, hq⟩
      let e := Φ.toOpenPartialHomeomorph
      refine mem_interior.2 ⟨e '' (Φ.source ∩ V), ?_,
        e.isOpen_image_of_subset_source (Φ.open_source.inter hV) inter_subset_left,
        ⟨q, ⟨hqΦ, hKV hq⟩, (heq hqΦ).symm⟩⟩
      rintro _ ⟨p, hp, rfl⟩
      refine (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds
        (Φ.toPartialEquiv.map_source hp.1))).congr_of_eventuallyEq ?_
      filter_upwards [(e.isOpen_image_of_subset_source (Φ.open_source.inter hV)
        inter_subset_left).mem_nhds (mem_image_of_mem e hp)]
      rintro _ ⟨r, hr, rfl⟩
      show G (Φ r) = Φ.toPartialEquiv.symm (Φ r)
      rw [← heq hr.1, hG r hr.2, heq hr.1]
      exact (Φ.toPartialEquiv.left_inv hr.1).symm
    refine ⟨U ∩ f ⁻¹' W, hf.continuousOn.isOpen_inter_preimage hU isOpen_interior,
      fun z hz => ⟨hBU hz, hW (hfH z hz)⟩, fun z hz => ?_⟩
    exact (ContMDiffAt.comp z (interior_subset hz.2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ G (f z))
      (hf.contMDiffAt (hU.mem_nhds hz.1))).contDiffAt.contDiffWithinAt
  have hf₀K : ∀ z ∈ closedBall (0 : ℂ) 1, f₀ z ∈ K := fun z hz => by
    obtain ⟨q, hq, hqz⟩ := hfH z hz
    show G (f z) ∈ K
    rw [← hqz, hG q (hKV hq)]
    exact hq
  have hinj₀ : InjOn f₀ (closedBall 0 1) := fun a ha b hb hab =>
    hinj ha hb (by rw [← hFf a ha, ← hFf b hb, hab])
  have himm₀ : ∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (fderiv ℝ f₀ z) := fun z hz => by
    have hev : f =ᶠ[𝓝 z] F ∘ f₀ :=
      ((hf.continuousOn.continuousAt (hU.mem_nhds (hBU hz))).eventually
        (hGs _ (hfH z hz)).2).mono fun w hw => hw.symm
    have hd : Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (F ∘ f₀) z) := by
      have h := himm z hz
      rwa [hev.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓡 3)] at h
    have hFat : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F (f₀ z) := hF ⟨_, hf₀K z hz⟩
    rw [mfderiv_comp z (hFat.mdifferentiableAt (by simp))
      ((hf₀at z hz).mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at hd
    exact Function.Injective.of_comp hd
  have hcirc : f₀ '' closedBall 0 1 ∩ frontier K = f₀ '' sphere 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨z, hz, rfl⟩, hzf⟩
      have : f z ∈ D ∩ frontier (F '' K) :=
        ⟨hfD ▸ mem_image_of_mem f hz, hfr ▸ ⟨_, hzf, hFf z hz⟩⟩
      obtain ⟨w, hw, hwz⟩ := hfC.ge this
      exact ⟨z, hinj (sphere_subset_closedBall hw) hz hwz ▸ hw, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hzb := sphere_subset_closedBall hz
      obtain ⟨q, hq, hqz⟩ := hfr.subset (hfC.le (mem_image_of_mem f hz)).2
      have : f₀ z = q := by
        show G (f z) = q
        rw [← hqz, hG q (hKV (hsub hq))]
      exact ⟨mem_image_of_mem f₀ hzb, this ▸ hq⟩
  set D₀ := f₀ '' closedBall 0 1
  have hFD₀ : F '' D₀ = D := by
    rw [← hfD, ← image_comp]
    exact image_congr hFf
  have hD₀K : D₀ ⊆ K := image_subset_iff.2 hf₀K
  have hdefect : carrier g = {q | defect g q = 0} := carrier_eq_zeroSet g
  obtain ⟨Φ, hΦ, hdisj⟩ := exists_diffeomorph_push_circle (φ := defect g) (by simpa [GenusBound.domainFun] using (GenusBound.contDiff_domainFun g).neg)
    hU₀ (sphere_subset_closedBall.trans hBU₀) hf₀s (hinj₀.mono sphere_subset_closedBall)
    (fun z hz => himm₀ z (sphere_subset_closedBall hz))
    (fun z hz => hdefect.subset (hfrK ▸ (hcirc.ge (mem_image_of_mem f₀ hz)).2))
    (fun z hz => fderiv_defect_ne_zero (hfrK ▸ (hcirc.ge (mem_image_of_mem f₀ hz)).2))
  have hmem : ∀ x, Φ x ∈ frontier K ↔ x ∈ frontier K := fun x => by
    rw [hfrK, hdefect]
    simp only [mem_ofPred_eq, hΦ]
  have hmemK : ∀ x, Φ x ∈ K ↔ x ∈ K := fun x => by
    rw [hKdef, smoothHandlebody_eq]
    simp only [mem_ofPred_eq, hΦ]
  -- the model disc is essential, since its image bounds no disc
  have : CompactSpace ↥(frontier K) :=
    isCompact_iff_compactSpace.1 (hK.of_isClosed_subset isClosed_frontier hsub)
  let eF : ↥(frontier K) ≃ₜ ↥(frontier (F '' K)) :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun x => ⟨F x, hfr ▸ mem_image_of_mem F x.2⟩)
        ⟨fun a b h => Subtype.ext (hFi (hsub a.2) (hsub b.2) (congrArg Subtype.val h)),
          fun y => by
            obtain ⟨x, hx, hxy⟩ := hfr.subset y.2
            exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩)
      ((hF.contMDiffOn.continuousOn.mono hsub).domRestrict.subtype_mk _)
  let eΦ : ↥(frontier K) ≃ₜ ↥(frontier K) :=
    Φ.toHomeomorph.subtype fun x => (hmem x).symm
  have hess₀ : ¬ Surface.BoundsDisk (X := ↥(frontier K)) (Subtype.val ⁻¹' D₀) := by
    rw [← boundsDisk_map eF (D := D₀) (E := D) fun x => ?_]
    · exact hess
    · show (x : E3) ∈ D₀ ↔ F x ∈ D
      refine ⟨fun hx => hFD₀ ▸ mem_image_of_mem F hx, fun hx => ?_⟩
      obtain ⟨d, hd, hdx⟩ := hFD₀.ge hx
      exact hFi (hD₀K hd) (hsub x.2) hdx ▸ hd
  have hcircΦ : Φ '' D₀ ∩ frontier K = Φ '' (f₀ '' sphere 0 1) := by
    rw [← hcirc]
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      exact ⟨y, ⟨hy, (hmem y).1 hx⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hyf⟩, rfl⟩
      exact ⟨mem_image_of_mem Φ hy, (hmem y).2 hyf⟩
  have hE₀ : IsEssentialDiscIn K (Φ '' D₀) := by
    refine ⟨?_, image_subset_iff.2 fun x hx => (hmemK x).2 (hD₀K hx), ?_⟩
    · rw [hcircΦ]
      exact isSmoothDisc_map (isSmoothDisc_image hU₀ hBU₀ hf₀s hinj₀ himm₀)
        (fun x => Φ.isLocalDiffeomorph x) Φ.injective.injOn
    · rw [boundsDisk_map eΦ (D := D₀) (E := Φ '' D₀) fun x => ?_]
      · exact hess₀
      · exact (Φ.injective.mem_set_image).symm
  obtain ⟨hE, hEi⟩ := isEssentialDiscIn_map hK hF hFi hfr hE₀
  refine ⟨_, hE, ?_⟩
  rw [hEi, hcircΦ, ← hfC, Set.disjoint_left]
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ ⟨z, hz, hzy⟩
  rw [← hFf z (sphere_subset_closedBall hz)] at hzy
  have hy' : Φ y ∈ K := by
    obtain ⟨w, hw, rfl⟩ := hy
    exact (hmemK _).2 (hf₀K w (sphere_subset_closedBall hw))
  exact Set.disjoint_left.1 hdisj (mem_image_of_mem Φ hy)
    ⟨z, hz, hFi (hf₀K z (sphere_subset_closedBall hz)) hy' hzy⟩

/-- A reducible Heegaard splitting is weakly reducible: a disc of the first handlebody is pushed
off its boundary circle, and the disc of the other handlebody is kept. -/
theorem isWeaklyReducibleSplitting_of_isReducibleSplitting {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] {g : ℕ}
    {H₁ H₂ : Set M} (h : IsSmoothHeegaardSplitting g H₁ H₂)
    (hr : IsReducibleSplitting H₁ H₂) : IsWeaklyReducibleSplitting H₁ H₂ := by
  obtain ⟨D, E, hD, hE, hDE⟩ := hr
  obtain ⟨D', hD', hdisj⟩ := exists_isEssentialDiscIn_pushed h.isSmoothHandlebody_fst hD
  exact ⟨D', E, hD', hE, hDE ▸ hdisj⟩

open Manifold.SpunDomain GenusBound in
/-- The double of the solid torus, a copy of `S² × S¹`, is a closed connected orientable
manifold with a genus one splitting which is both reducible and weakly reducible. -/
theorem exists_reducible_splitting_double :
    ∃ H₁ H₂ : Set (isDefining_profileFun 1 Finset.univ).Carrier,
      IsSmoothHeegaardSplitting 1 H₁ H₂ ∧ ConnectedSpace (isDefining_profileFun 1
        Finset.univ).Carrier ∧
      IsReducibleSplitting H₁ H₂ ∧ IsWeaklyReducibleSplitting H₁ H₂ := by
  obtain ⟨H₁, H₂, R, h, -, hR, -, hfix⟩ := exists_double_splitting 1
  have hfix' : ∀ x ∈ frontier H₁, R x = x := fun x hx => hfix x (h.inter_eq_frontier_fst ▸ hx)
  obtain ⟨D, E, hD, hE, hDE⟩ := exists_disjoint_isEssentialDiscIn h.isSmoothHandlebody_fst
  obtain ⟨hred, -, hE', hEi⟩ := isReducibleSplitting_of_symmetric R hR hfix' hE
  refine ⟨H₁, H₂, h, ?_, hred, D, _, hD, hE', hEi.symm ▸ hDE⟩
  have hne : (H₁ ∩ H₂).Nonempty := by
    rw [h.inter_eq_frontier_fst]
    obtain ⟨f, -, -, -, -, hC⟩ := hD.1
    exact ⟨f 1, (hC ▸ mem_image_of_mem f (by simp) : f 1 ∈ D ∩ frontier H₁).2⟩
  have hc := (h.isSmoothHandlebody_fst.isPathConnected.isConnected).union hne
    h.isSmoothHandlebody_snd.isPathConnected.isConnected
  rw [h.union_eq_univ] at hc
  exact connectedSpace_iff_univ.2 hc

/-- A pair is weakly reducible exactly when the opposite pair is: the pieces are not told
apart. -/
theorem isWeaklyReducibleSplitting_comm {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {H₁ H₂ : Set M} :
    IsWeaklyReducibleSplitting H₁ H₂ ↔ IsWeaklyReducibleSplitting H₂ H₁ :=
  ⟨fun ⟨D, E, hD, hE, h⟩ => ⟨E, D, hE, hD, h.symm⟩,
    fun ⟨D, E, hD, hE, h⟩ => ⟨E, D, hE, hD, h.symm⟩⟩

open TopologicalSpace in
/-- A manifold with boundary is represented by its interior, an open set of a larger manifold
without boundary.  The essential discs of a piece there are those of the larger manifold lying in
that set, provided the boundary surface of the piece lies there. -/
theorem isEssentialDiscIn_opens {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] (U : Opens M)
    {H D : Set M} (hH : frontier H ⊆ U) (hD : D ⊆ U) :
    IsEssentialDiscIn ((↑) ⁻¹' H : Set U) ((↑) ⁻¹' D) ↔ IsEssentialDiscIn H D := by
  have hfr : frontier ((↑) ⁻¹' H : Set U) = (↑) ⁻¹' frontier H :=
    (U.isOpenEmbedding'.isOpenMap.preimage_frontier_eq_frontier_preimage
      continuous_subtype_val H).symm
  have himg : ∀ A : Set M, A ⊆ U → (↑) '' ((↑) ⁻¹' A : Set U) = A := fun A hA =>
    image_preimage_eq_of_subset fun x hx => ⟨⟨x, hA hx⟩, rfl⟩
  have hloc := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞) U
  let e : ↥(frontier ((↑) ⁻¹' H : Set U)) ≃ₜ ↥(frontier H) :=
    (Homeomorph.setCongr hfr).trans ((IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr (himg _ hH)))
  have hbd : Surface.BoundsDisk (X := ↥(frontier H)) (Subtype.val ⁻¹' D) ↔
      Surface.BoundsDisk (X := ↥(frontier ((↑) ⁻¹' H : Set U))) (Subtype.val ⁻¹' ((↑) ⁻¹' D)) :=
    boundsDisk_map e fun _ => Iff.rfl
  constructor
  · rintro ⟨hd, hDH, hess⟩
    refine ⟨?_, fun x hx => hDH (show (⟨x, hD hx⟩ : U) ∈ ((↑) ⁻¹' D : Set U) from hx),
      fun hb => hess (hbd.1 hb)⟩
    have h := isSmoothDisc_map hd (fun x => hloc x.1) Subtype.val_injective.injOn
    rwa [hfr, ← preimage_inter, himg _ hD,
      himg _ (inter_subset_left.trans hD : D ∩ frontier H ⊆ U)] at h
  · rintro ⟨⟨f, ⟨V, hV, hBV, hf⟩, hinj, himm, hfD, hfC⟩, hDH, hess⟩
    refine ⟨?_, preimage_mono hDH, fun hb => hess (hbd.2 hb)⟩
    have hfU : ∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ U := fun z hz =>
      hD (hfD ▸ mem_image_of_mem f hz)
    have : Nonempty U := ⟨⟨f 0, hfU 0 (by simp)⟩⟩
    classical
    let f' : ℂ → U := fun z => if h : f z ∈ U then ⟨f z, h⟩ else Classical.arbitrary U
    have hval : ∀ z, f z ∈ U → (f' z : M) = f z := fun z hz => by simp [f', hz]
    have hW : IsOpen (V ∩ f ⁻¹' U) := hf.continuousOn.isOpen_inter_preimage hV U.isOpen
    have hev : ∀ z ∈ V ∩ f ⁻¹' U, (Subtype.val ∘ f') =ᶠ[𝓝 z] f := fun z hz =>
      eventuallyEq_of_mem (hW.mem_nhds hz) fun w hw => hval w hw.2
    have hsm : ∀ z ∈ V ∩ f ⁻¹' U, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ f' z := fun z hz =>
      (ContMDiffAt.subtypeVal_comp_iff U f' z).1
        ((hf.contMDiffAt (hV.mem_nhds hz.1)).congr_of_eventuallyEq (hev z hz))
    rw [hfr, ← preimage_inter]
    refine ⟨f', ⟨_, hW, fun z hz => ⟨hBV hz, hfU z hz⟩, fun z hz => (hsm z hz).contMDiffWithinAt⟩,
      fun a ha b hb hab => hinj ha hb (by
        rw [← hval a (hfU a ha), ← hval b (hfU b hb), hab]), fun z hz => ?_, ?_, ?_⟩
    · have hz' : z ∈ V ∩ f ⁻¹' U := ⟨hBV hz, hfU z hz⟩
      have h := himm z hz
      rw [← (hev z hz').mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓡 3), mfderiv_comp z
        ((hloc (f' z)).mdifferentiableAt (by simp)) ((hsm z hz').mdifferentiableAt (by simp))] at h
      exact Function.Injective.of_comp h
    · apply Subtype.val_injective.image_injective
      rw [← image_comp, himg _ hD, ← hfD]
      exact image_congr fun z hz => hval z (hfU z hz)
    · apply Subtype.val_injective.image_injective
      rw [← image_comp, himg _ (inter_subset_left.trans hD), ← hfC]
      exact image_congr fun z hz => hval z (hfU z (sphere_subset_closedBall hz))

open TopologicalSpace in
/-- Weak reducibility in the interior of a manifold with boundary is weak reducibility by discs
lying in it. -/
theorem isWeaklyReducibleSplitting_opens {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] (U : Opens M)
    {H₁ H₂ D E : Set M} (h₁ : frontier H₁ ⊆ U) (h₂ : frontier H₂ ⊆ U) (hDU : D ⊆ U) (hEU : E ⊆ U)
    (hD : IsEssentialDiscIn H₁ D) (hE : IsEssentialDiscIn H₂ E)
    (hdisj : Disjoint (D ∩ frontier H₁) (E ∩ frontier H₂)) :
    IsWeaklyReducibleSplitting ((↑) ⁻¹' H₁ : Set U) ((↑) ⁻¹' H₂) := by
  refine ⟨_, _, (isEssentialDiscIn_opens U h₁ hDU).2 hD, (isEssentialDiscIn_opens U h₂ hEU).2 hE,
    ?_⟩
  have hf : ∀ H : Set M, frontier ((↑) ⁻¹' H : Set U) = (↑) ⁻¹' frontier H := fun H =>
    (U.isOpenEmbedding'.isOpenMap.preimage_frontier_eq_frontier_preimage
      continuous_subtype_val H).symm
  rw [hf, hf, ← preimage_inter, ← preimage_inter]
  exact hdisj.preimage _

end Examples

namespace WeakReducibilityTest

/-- The middle of the segment from the hole to the rim, of the handlebody of genus two, on the
line through the centre of a hole. -/
noncomputable def midTwo : ℝ := (Real.sqrt (3 / 4) + 1 / 6) / 2

/-- Half the length of that segment. -/
noncomputable def halfTwo : ℝ := (Real.sqrt (3 / 4) - 1 / 6) / 2

/-- The thickness factor along that segment. -/
noncomputable def widthTwo (a : ℝ) : ℝ :=
  (Real.sqrt (3 / 4) + a) * (a + 1 / 6) * (a ^ 2 + 35 / 36)

/-- A meridian disc about the hole at `1 / 2`, on the side given by the sign `s`. -/
noncomputable def meridianTwo (s : ℝ) : ℂ → E3 :=
  param (fun _ => 1 / 2) (fun z => s * (midTwo + halfTwo * z.re))
    fun z => halfTwo * z.im * Real.sqrt (widthTwo (midTwo + halfTwo * z.re))

/-- Bounds on the constants. -/
theorem bounds_two :
    0 < halfTwo ∧ 4 / 5 ≤ Real.sqrt (3 / 4) ∧ Real.sqrt (3 / 4) ≤ 9 / 10 := by
  have h1 : 4 / 5 ≤ Real.sqrt (3 / 4) := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt (3 / 4) ≤ 9 / 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  exact ⟨by unfold halfTwo; linarith, h1, h2⟩

/-- The thickness factor is positive on a neighbourhood of the segment. -/
theorem widthTwo_pos {u : ℝ} (h₁ : -(3 / 2) ≤ u) :
    0 < widthTwo (midTwo + halfTwo * u) := by
  obtain ⟨hh, hY, hY'⟩ := bounds_two
  have hu : -(3 / 2) * halfTwo ≤ halfTwo * u := by nlinarith
  have ha : 0 < midTwo + halfTwo * u + 1 / 6 := by
    unfold midTwo halfTwo at *
    linarith
  have hb : 0 < Real.sqrt (3 / 4) + (midTwo + halfTwo * u) := by linarith
  exact mul_pos (mul_pos hb ha) (by nlinarith [sq_nonneg (midTwo + halfTwo * u)])

/-- The standard handlebody of genus two and its surface, by one polynomial. -/
theorem mem_handlebodyTwo_iff (q : E3) :
    (q ∈ smoothHandlebody 2 ↔ q 2 ^ 2 ≤ (1 - q 0 ^ 2 - q 1 ^ 2) *
      (((q 0 + 1 / 2) ^ 2 + q 1 ^ 2 - 1 / 36) * ((q 0 - 1 / 2) ^ 2 + q 1 ^ 2 - 1 / 36))) ∧
    (q ∈ frontier (smoothHandlebody 2) ↔ q 2 ^ 2 = (1 - q 0 ^ 2 - q 1 ^ 2) *
      (((q 0 + 1 / 2) ^ 2 + q 1 ^ 2 - 1 / 36) * ((q 0 - 1 / 2) ^ 2 + q 1 ^ 2 - 1 / 36))) := by
  refine ⟨?_, ?_⟩
  · rw [smoothHandlebody, mem_ofPred_eq, Fin.prod_univ_two]
    norm_num
  · rw [frontier_smoothHandlebody, Surface.StandardModel.carrier_eq_zeroSet, mem_ofPred_eq,
      Surface.StandardModel.defect, Surface.StandardModel.profile_eq, Fin.prod_univ_two,
      sub_eq_zero]
    norm_num [Surface.StandardModel.hole]

/-- The equation along a meridian disc. -/
theorem meridianTwo_equation {s : ℝ} (hs : s ^ 2 = 1) {z : ℂ} (hz : -(3 / 2) ≤ z.re) :
    (1 - meridianTwo s z 0 ^ 2 - meridianTwo s z 1 ^ 2) *
        (((meridianTwo s z 0 + 1 / 2) ^ 2 + meridianTwo s z 1 ^ 2 - 1 / 36) *
          ((meridianTwo s z 0 - 1 / 2) ^ 2 + meridianTwo s z 1 ^ 2 - 1 / 36)) -
        meridianTwo s z 2 ^ 2 =
      halfTwo ^ 2 * widthTwo (midTwo + halfTwo * z.re) * (1 - z.re ^ 2 - z.im ^ 2) := by
  have hq := widthTwo_pos hz
  simp only [meridianTwo, param, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, WithLp.ofLp_toLp]
  rw [mul_pow, mul_pow, Real.sq_sqrt hq.le, hs]
  have hY : Real.sqrt (3 / 4) ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  unfold widthTwo midTwo halfTwo
  linear_combination (-(((Real.sqrt (3 / 4) + 1 / 6) / 2 +
    (Real.sqrt (3 / 4) - 1 / 6) / 2 * z.re) ^ 2 - 1 / 36) *
    (((Real.sqrt (3 / 4) + 1 / 6) / 2 + (Real.sqrt (3 / 4) - 1 / 6) / 2 * z.re) ^ 2 + 35 / 36)) * hY

/-- The direction around the tunnel at `1 / 2`, before normalising. -/
noncomputable def aroundTwo (q : E3) : ℂ :=
  (((Real.sqrt ((3 / 2 * (q 0 - 1 / 2)) ^ 2 + q 1 ^ 2) - midTwo) / halfTwo : ℝ) : ℂ) +
    ((q 2 / (halfTwo * Real.sqrt (widthTwo |q 1|)) : ℝ) : ℂ) * Complex.I

/-- The thickness factor at a nonnegative height. -/
theorem widthTwo_abs_pos (y : ℝ) : 0 < widthTwo |y| := by
  obtain ⟨-, hY, -⟩ := bounds_two
  have := abs_nonneg y
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by positivity)

/-- The surface misses the core of the tunnel. -/
theorem aroundTwo_ne_zero (q : frontier (smoothHandlebody 2)) : aroundTwo q ≠ 0 := by
  intro h
  obtain ⟨hh, hY, hY'⟩ := bounds_two
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [aroundTwo, -Complex.ofReal_div, hh.ne', sub_eq_zero] at hre him
  have hw := (Real.sqrt_pos.2 (widthTwo_abs_pos (q.1 1))).ne'
  have hz : q.1 2 = 0 := him.resolve_right hw
  have hq := (mem_handlebodyTwo_iff q.1).2.1 q.2
  rw [hz] at hq
  have hm : midTwo ^ 2 = (3 / 2 * (q.1 0 - 1 / 2)) ^ 2 + q.1 1 ^ 2 := by
    rw [← hre, Real.sq_sqrt (by positivity), one_div]
  have hm1 : 29 / 60 ≤ midTwo := by unfold midTwo; linarith
  have hm2 : midTwo ≤ 8 / 15 := by unfold midTwo; linarith
  have hlo : (29 / 60 : ℝ) ^ 2 ≤ midTwo ^ 2 := by nlinarith
  have hhi : midTwo ^ 2 ≤ (8 / 15 : ℝ) ^ 2 := by nlinarith
  set x := q.1 0
  set y := q.1 1
  rcases mul_eq_zero.1 (by linarith : (1 - x ^ 2 - y ^ 2) *
      (((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36) * ((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36)) = 0) with h1 | h1
  · nlinarith [sq_nonneg (x - 9 / 10)]
  rcases mul_eq_zero.1 h1 with h2 | h2
  · have hx : x ≤ -(1 / 3) := by nlinarith [sq_nonneg y]
    nlinarith [sq_nonneg y]
  · nlinarith [sq_nonneg y]

/-- Turning around the tunnel retracts the surface onto a meridian. -/
noncomputable def retractTwo : C(↥(frontier (smoothHandlebody 2)), Circle) :=
  ⟨fun q => ⟨aroundTwo q / ↑‖aroundTwo q‖, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm]
      exact div_self (norm_ne_zero_iff.2 (aroundTwo_ne_zero q)))⟩,
    by
      have hne : ∀ q : ↥(frontier (smoothHandlebody 2)),
          halfTwo * Real.sqrt (widthTwo |q.1 1|) ≠ 0 := fun q =>
        mul_ne_zero bounds_two.1.ne' (Real.sqrt_pos.2 (widthTwo_abs_pos _)).ne'
      have hden : Continuous fun q : ↥(frontier (smoothHandlebody 2)) =>
          halfTwo * Real.sqrt (widthTwo |q.1 1|) := by unfold widthTwo; fun_prop
      have hc : Continuous fun q : ↥(frontier (smoothHandlebody 2)) => aroundTwo q :=
        (Complex.continuous_ofReal.comp
          (((Real.continuous_sqrt.comp (by fun_prop)).sub continuous_const).div_const _)).add
          ((Complex.continuous_ofReal.comp ((Continuous.div (by fun_prop) hden) hne)).mul
            continuous_const)
      exact (hc.div (Complex.continuous_ofReal.comp hc.norm) fun q => by
        simpa using aroundTwo_ne_zero q).subtype_mk _⟩

/-- The core circle of the other handle. -/
noncomputable def coreTwo (u : Circle) : E3 :=
  !₂[-(1 / 2) + (u : ℂ).re / 4, (u : ℂ).im / 4, 0]

/-- The core circle is embedded in the interior and misses both meridian discs. -/
theorem coreTwo_spec :
    Function.Injective coreTwo ∧ Continuous coreTwo ∧
      (∀ u, coreTwo u ∈ smoothHandlebody 2 ∧ coreTwo u ∉ frontier (smoothHandlebody 2)) ∧
      ∀ u s z, coreTwo u ≠ meridianTwo s z := by
  refine ⟨fun a b h => Circle.ext ?_, by unfold coreTwo; fun_prop, fun u => ?_, fun u s z h => ?_⟩
  · have h0 := congrArg (fun q : E3 => q 0) h
    have h1 := congrArg (fun q : E3 => q 1) h
    simp [coreTwo] at h0 h1
    exact Complex.ext h0 h1
  · have hu : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
      have := Circle.normSq_coe u
      rw [Complex.normSq_apply] at this
      linarith
    obtain ⟨h1, h2⟩ := mem_handlebodyTwo_iff (coreTwo u)
    rw [h1, h2]
    have hre : -1 ≤ (u : ℂ).re ∧ (u : ℂ).re ≤ 1 := by constructor <;> nlinarith
    have hlt : (0 : ℝ) ^ 2 < (1 - (-(1 / 2) + (u : ℂ).re / 4) ^ 2 - ((u : ℂ).im / 4) ^ 2) *
        (((-(1 / 2) + (u : ℂ).re / 4 + 1 / 2) ^ 2 + ((u : ℂ).im / 4) ^ 2 - 1 / 36) *
          ((-(1 / 2) + (u : ℂ).re / 4 - 1 / 2) ^ 2 + ((u : ℂ).im / 4) ^ 2 - 1 / 36)) := by
      rw [zero_pow two_ne_zero]
      refine mul_pos (by nlinarith) (mul_pos (by nlinarith) (by nlinarith))
    simpa [coreTwo] using And.intro hlt.le hlt.ne
  · have h0 := congrArg (fun q : E3 => q 0) h
    simp [coreTwo, meridianTwo, param] at h0
    have := Complex.abs_re_le_norm (u : ℂ)
    rw [u.norm_coe, abs_le] at this
    linarith

end WeakReducibilityTest

section Examples

/-- The two meridian discs about a hole of the handlebody of genus two are essential. -/
theorem isEssentialDiscIn_meridianTwo {s : ℝ} (hs : s ^ 2 = 1) :
    IsEssentialDiscIn (smoothHandlebody 2) (meridianTwo s '' closedBall 0 1) := by
  obtain ⟨hh, -, -⟩ := bounds_two
  have hball : ∀ z ∈ closedBall (0 : ℂ) 1, -1 ≤ z.re ∧ z.re ^ 2 + z.im ^ 2 ≤ 1 := fun z hz => by
    have hn := mem_closedBall_zero_iff.1 hz
    refine ⟨(abs_le.1 ((Complex.abs_re_le_norm z).trans hn)).1, ?_⟩
    have := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg z]
  have hre : ∀ z ∈ ball (0 : ℂ) (3 / 2), -(3 / 2) ≤ z.re := fun z hz =>
    (abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz))).1.le
  have hsa : ∀ w : ℂ, s * meridianTwo s w 1 = midTwo + halfTwo * w.re := fun w => by
    simp [meridianTwo, param, ← mul_assoc, ← sq, hs]
  refine isEssentialDiscIn_param isOpen_ball
    (closedBall_subset_ball (by norm_num : (1 : ℝ) < 3 / 2))
    ?_ (g := fun q => (((s * q 1 - midTwo) / halfTwo : ℝ) : ℂ) +
      ((q 2 / (halfTwo * Real.sqrt (widthTwo (s * q 1))) : ℝ) : ℂ) * Complex.I)
    (fun w hw => ?_) (fun w hw => ?_) (fun z hz => ?_) (fun z hz => ?_) retractTwo
    fun x u hx => Circle.ext ?_
  · refine fun z hz => ContDiffAt.contDiffWithinAt ?_
    have h := (widthTwo_pos (hre z hz)).ne'
    have ha : ContDiff ℝ ∞ fun w : ℂ => midTwo + halfTwo * w.re :=
      contDiff_const.add (contDiff_const.mul Complex.reCLM.contDiff)
    have hwid : ContDiffAt ℝ ∞ (fun w : ℂ => widthTwo (midTwo + halfTwo * w.re)) z := by
      have hpoly : ContDiff ℝ ∞ widthTwo := by unfold widthTwo; fun_prop
      exact (hpoly.comp ha).contDiffAt
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i <;> simp [meridianTwo, param]
    · exact contDiffAt_const
    · exact contDiffAt_const.mul ha.contDiffAt
    · exact (contDiffAt_const.mul Complex.imCLM.contDiff.contDiffAt).mul (hwid.sqrt h)
  · have hw' := (Real.sqrt_pos.2 (widthTwo_pos (hre w hw))).ne'
    apply Complex.ext <;> simp [hsa, -Complex.ofReal_div]
    · field_simp
    · simp [meridianTwo, param]
      field_simp
  · have hw' := widthTwo_pos (hre w hw)
    have hd1 : DifferentiableAt ℝ (fun q : E3 => halfTwo * Real.sqrt (widthTwo (s * q 1)))
        (meridianTwo s w) := by
      refine DifferentiableAt.const_mul (DifferentiableAt.sqrt ?_ ?_) _
      · unfold widthTwo; fun_prop
      · rw [hsa]; exact hw'.ne'
    have hne : halfTwo * Real.sqrt (widthTwo (s * meridianTwo s w 1)) ≠ 0 := by
      rw [hsa]
      exact mul_ne_zero hh.ne' (Real.sqrt_pos.2 hw').ne'
    have hd0 : DifferentiableAt ℝ (fun q : E3 => q 2) (meridianTwo s w) := by fun_prop
    have hd2 : DifferentiableAt ℝ (fun q : E3 => q 2 / (halfTwo * Real.sqrt (widthTwo (s * q 1))))
        (meridianTwo s w) := by
      simpa only [div_eq_mul_inv, Pi.mul_def, Pi.inv_def] using hd0.mul (hd1.inv hne)
    exact DifferentiableAt.add
      (Complex.ofRealCLM.differentiableAt.comp _
        (f := fun q : E3 => (s * q 1 - midTwo) / halfTwo) (by fun_prop))
      ((Complex.ofRealCLM.differentiableAt.comp _
        (f := fun q : E3 => q 2 / (halfTwo * Real.sqrt (widthTwo (s * q 1)))) hd2).mul_const _)
  · rw [(mem_handlebodyTwo_iff _).1]
    have he := meridianTwo_equation hs (z := z) (by linarith [(hball z hz).1])
    have := (hball z hz).2
    have := widthTwo_pos (u := z.re) (by linarith [(hball z hz).1])
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg halfTwo) this.le)
      (by linarith : (0 : ℝ) ≤ 1 - z.re ^ 2 - z.im ^ 2)]
  · rw [(mem_handlebodyTwo_iff _).2]
    have he := meridianTwo_equation hs (z := z) (by linarith [(hball z hz).1])
    have hw' := widthTwo_pos (u := z.re) (by linarith [(hball z hz).1])
    have hn : ‖z‖ = 1 ↔ 1 - z.re ^ 2 - z.im ^ 2 = 0 := by
      rw [← sq_eq_sq₀ (norm_nonneg z) zero_le_one, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      constructor <;> intro h <;> linarith
    rw [hn]
    constructor
    · intro h
      rw [← h, sub_self] at he
      exact (mul_eq_zero.1 he.symm).resolve_left
        (mul_ne_zero (pow_ne_zero 2 hh.ne') hw'.ne')
    · intro h
      rw [h, mul_zero] at he
      linarith
  · show aroundTwo x / ↑‖aroundTwo x‖ = u
    have hu := (hball u (mem_closedBall_zero_iff.2 u.norm_coe.le)).1
    have hw' := (Real.sqrt_pos.2 (widthTwo_pos (u := (u : ℂ).re) (by linarith))).ne'
    have ha : 0 ≤ midTwo + halfTwo * (u : ℂ).re := by
      obtain ⟨-, hY, -⟩ := bounds_two
      unfold midTwo halfTwo
      nlinarith
    have hd : Real.sqrt ((3 / 2 * (x.1 0 - 1 / 2)) ^ 2 + x.1 1 ^ 2) =
        midTwo + halfTwo * (u : ℂ).re := by
      rw [hx]
      simp [meridianTwo, param, mul_pow, hs]
      exact Real.sqrt_sq ha
    have habs : |x.1 1| = midTwo + halfTwo * (u : ℂ).re := by
      rw [← Real.sqrt_sq_eq_abs, hx]
      simp [meridianTwo, param, mul_pow, hs, Real.sqrt_sq ha]
    have hval : aroundTwo x = u := by
      rw [aroundTwo, hd, habs, hx]
      apply Complex.ext <;> simp [meridianTwo, param, -Complex.ofReal_div] <;> field_simp
    rw [hval, u.norm_coe, Complex.ofReal_one, div_one]

open Manifold.SpunDomain GenusBound TopologicalSpace in
/-- The setting of manifolds with boundary: in the double of the handlebody of genus two delete a
core circle of one handle of the first piece.  What is left is the interior of a manifold with a
torus boundary, split into a compression body with that torus as its inner boundary and a
handlebody, and this splitting is weakly reducible. -/
theorem exists_isWeaklyReducibleSplitting_boundary :
    ∃ (H₁ H₂ : Set (isDefining_profileFun 2 Finset.univ).Carrier)
      (U : Opens (isDefining_profileFun 2 Finset.univ).Carrier)
      (γ : C(Circle, (isDefining_profileFun 2 Finset.univ).Carrier)),
      IsSmoothHeegaardSplitting 2 H₁ H₂ ∧ IsEmbedding γ ∧ (U : Set _)ᶜ = range γ ∧
        range γ ⊆ H₁ \ H₂ ∧
        IsWeaklyReducibleSplitting ((↑) ⁻¹' H₁ : Set U) ((↑) ⁻¹' H₂) := by
  obtain ⟨H₁, H₂, R, h, -, hR, -, hfix⟩ := exists_double_splitting 2
  have hfix' : ∀ x ∈ frontier H₁, R x = x := fun x hx => hfix x (h.inter_eq_frontier_fst ▸ hx)
  obtain ⟨F, hF, hFi, hFH⟩ := h.isSmoothHandlebody_fst
  have hfr : frontier (F '' smoothHandlebody 2) = F '' frontier (smoothHandlebody 2) := by
    rw [IsSmoothHandlebody.frontier_eq hF hFi, frontier_smoothHandlebody]
  obtain ⟨hD, hDi⟩ := isEssentialDiscIn_map (isCompact_smoothHandlebody 2) hF hFi hfr
    (isEssentialDiscIn_meridianTwo (s := 1) (by norm_num))
  obtain ⟨hE, hEi⟩ := isEssentialDiscIn_map (isCompact_smoothHandlebody 2) hF hFi hfr
    (isEssentialDiscIn_meridianTwo (s := -1) (by norm_num))
  rw [hFH] at hD hE hDi hEi hfr
  obtain ⟨-, hfr₂, hE', hE'i⟩ := isReducibleSplitting_of_symmetric R hR hfix' hE
  obtain ⟨hci, hcc, hcm, hcd⟩ := coreTwo_spec
  let γ : C(Circle, (isDefining_profileFun 2 Finset.univ).Carrier) :=
    ⟨fun u => F (coreTwo u),
      hF.contMDiffOn.continuousOn.comp_continuous hcc fun u => (hcm u).1⟩
  have hγi : Function.Injective γ := fun a b hab => hci (hFi (hcm a).1 (hcm b).1 hab)
  have hγH : range γ ⊆ H₁ \ H₂ := by
    rintro _ ⟨u, rfl⟩
    refine ⟨hFH ▸ mem_image_of_mem F (hcm u).1, fun h₂ => (hcm u).2 ?_⟩
    have : γ u ∈ H₁ ∩ H₂ := ⟨hFH ▸ mem_image_of_mem F (hcm u).1, h₂⟩
    rw [h.inter_eq_frontier_fst, hfr] at this
    obtain ⟨q, hq, hqu⟩ := this
    exact hFi ((isClosed_smoothHandlebody 2).frontier_subset hq) (hcm u).1 hqu ▸ hq
  let U : Opens (isDefining_profileFun 2 Finset.univ).Carrier :=
    ⟨(range γ)ᶜ, (isCompact_range γ.continuous).isClosed.isOpen_compl⟩
  have hsub₂ : ∀ A : Set _, A ⊆ H₂ → A ⊆ U := fun A hA x hx hγ => (hγH hγ).2 (hA hx)
  have hfrH₂ : frontier H₁ ⊆ H₂ := h.inter_eq_frontier_fst ▸ inter_subset_right
  refine ⟨H₁, H₂, U, γ, h, (γ.continuous.isClosedEmbedding hγi).isEmbedding, compl_compl _, hγH,
    isWeaklyReducibleSplitting_opens U (hsub₂ _ hfrH₂) (hsub₂ _ (hfr₂ ▸ hfrH₂)) ?_
      (hsub₂ _ hE'.2.1) hD hE' ?_⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨u, hu⟩
    exact hcd u 1 z (hFi (hcm u).1
      ((isEssentialDiscIn_meridianTwo (s := 1) (by norm_num)).2.1 (mem_image_of_mem _ hz)) hu)
  · rw [hE'i, hDi, hEi, Set.disjoint_left]
    rintro _ ⟨a, ⟨⟨z, hz, rfl⟩, hzf⟩, rfl⟩ ⟨b, ⟨⟨w, hw, rfl⟩, hwf⟩, hbw⟩
    have hs := (isClosed_smoothHandlebody 2).frontier_subset
    have he := congrArg (fun q : E3 => q 1) (hFi (hs hwf) (hs hzf) hbw)
    have h1 := (abs_le.1 ((Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz))).1
    have h2 := (abs_le.1 ((Complex.abs_re_le_norm w).trans (mem_closedBall_zero_iff.1 hw))).1
    obtain ⟨hh, hY, -⟩ := bounds_two
    simp [meridianTwo, param] at he
    unfold halfTwo at hh
    unfold midTwo halfTwo at he
    nlinarith

end Examples

namespace WeakReducibilityTest

/-- An injective linear map of the plane to space cannot have its values on a coordinate axis. -/
theorem false_of_values_on_axis {L : ℂ →L[ℝ] E3} (hinj : Function.Injective L) {i : Fin 3}
    (h : ∀ k, k ≠ i → ∀ v, L v k = 0) : False := by
  have hkey : L ((L Complex.I i : ℝ) • (1 : ℂ) - (L 1 i : ℝ) • Complex.I) = 0 := by
    rw [map_sub, map_smul, map_smul]
    ext k
    by_cases hk : k = i
    · simp [hk, mul_comm]
    · simp [h k hk]
  have h1 : L 1 i = 0 := by
    simpa using congrArg Complex.im (hinj (hkey.trans (map_zero L).symm))
  have h2 : L 1 = 0 := by
    ext k
    by_cases hk : k = i
    · simp [hk, h1]
    · simp [h k hk]
  exact one_ne_zero (hinj (h2.trans (map_zero L).symm))

/-- A smooth surface through the origin is parametrised near it by an immersion of the plane. -/
theorem exists_parametrisation {S : Set E3} (hS : IsSmoothSurface S) (h0S : (0 : E3) ∈ S) :
    ∃ ψ : ℂ → E3, DifferentiableAt ℝ ψ 0 ∧ ψ 0 = 0 ∧ (∀ᶠ w in 𝓝 0, ψ w ∈ S) ∧
      Function.Injective (fderiv ℝ ψ 0) := by
  obtain ⟨Φ, hx, himg⟩ := hS 0 h0S
  have h0 : Φ 0 ∈ Φ.target ∩ TopManifold.coordPlane 3 2 :=
    himg.subset ⟨0, ⟨hx, h0S⟩, rfl⟩
  set a := Φ 0
  let p : ℂ → E3 := fun w => !₂[a 0 + w.re, a 1 + w.im, 0]
  have hp0 : p 0 = a := by
    ext k
    fin_cases k <;> simp [p]
    exact (h0.2 2 le_rfl).symm
  have hpc : ContDiff ℝ ∞ p := contDiff_param (contDiff_const.add Complex.reCLM.contDiff)
    (contDiff_const.add Complex.imCLM.contDiff) contDiff_const
  have hps : ∀ w, p w ∈ TopManifold.coordPlane 3 2 := fun w j hj => by
    have : j = 2 := Fin.ext (by have := j.2; simp only [Fin.val_two]; omega)
    simp [p, this]
  have hnhds : p ⁻¹' Φ.target ∈ 𝓝 (0 : ℂ) :=
    hpc.continuous.continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds (hp0 ▸ h0.1))
  let ψ : ℂ → E3 := fun w => Φ.toPartialEquiv.symm (p w)
  have hψ : ContDiffAt ℝ ∞ ψ 0 :=
    ((Φ.contMDiffOn_invFun.contDiffOn).contDiffAt (Φ.open_target.mem_nhds (hp0 ▸ h0.1))).comp
      0 hpc.contDiffAt
  have hψ0 : ψ 0 = 0 := by
    simp only [ψ, hp0]
    exact Φ.toPartialEquiv.left_inv hx
  have hΦd : DifferentiableAt ℝ (fun q => ((Φ q 0 - a 0 : ℝ) : ℂ) +
      ((Φ q 1 - a 1 : ℝ) : ℂ) * Complex.I) (ψ 0) := by
    rw [hψ0]
    have hd : DifferentiableAt ℝ Φ 0 :=
      ((Φ.contMDiffOn_toFun.contDiffOn).contDiffAt (Φ.open_source.mem_nhds hx)).differentiableAt
        (by simp)
    have hk : ∀ k : Fin 3, DifferentiableAt ℝ (fun q => Φ q k) 0 := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp _ hd
    exact DifferentiableAt.add
      (Complex.ofRealCLM.differentiableAt.comp _ ((hk 0).sub_const _))
      ((Complex.ofRealCLM.differentiableAt.comp _ ((hk 1).sub_const _)).mul_const _)
  have hinj := injective_fderiv_of_leftInverse hnhds (hψ.differentiableAt (by simp)) hΦd
    fun w hw => by
      have : Φ (ψ w) = p w := Φ.toPartialEquiv.right_inv hw
      rw [this]
      simp [p, Complex.re_add_im]
  refine ⟨ψ, hψ.differentiableAt (by simp), hψ0, ?_, hinj⟩
  filter_upwards [hnhds] with w hw
  obtain ⟨q, ⟨hq, hqS⟩, hqw⟩ := himg.ge ⟨hw, hps w⟩
  have : ψ w = q := by
    simp only [ψ]
    rw [← hqw]
    exact Φ.toPartialEquiv.left_inv hq
  exact this ▸ hqS

/-- If `G k / t` has a limit as `t` decreases to `0`, it is the derivative. -/
theorem tendsto_component_div {G : ℝ → E3} {L : E3} (h : HasDerivAt G L 0) (h0 : G 0 = 0)
    (k : Fin 3) : Tendsto (fun t => G t k / t) (𝓝[>] 0) (𝓝 (L k)) := by
  have hk : HasDerivAt (fun t => G t k) (L k) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt 0 h
  have ht := hk.tendsto_slope.mono_left (nhdsWithin_mono 0 fun t (ht : (0 : ℝ) < t) => ht.ne')
  refine ht.congr fun t => ?_
  simp [slope, h0, div_eq_inv_mul]

end WeakReducibilityTest

section Examples

open Surface.StandardModel

/-- The standard closed surface of every genus is a smooth surface of space; in genus zero this
is the unit sphere. -/
theorem isSmoothSurface_standard (g : ℕ) : IsSmoothSurface (Surface.standard g) := by
  have h : ContDiff ℝ ∞ fun q : E3 => GenusBound.domainFun g q := GenusBound.contDiff_domainFun g
  have hset : Surface.standard g = {q | GenusBound.domainFun g q = 0} := by
    show carrier g = _
    rw [carrier_eq_zeroSet]
    simp [GenusBound.domainFun]
  rw [hset]
  refine exists_flat_chart_zeroSet h fun q hq h0 => ?_
  refine fderiv_defect_ne_zero (g := g) (q := q) ?_ ?_
  · rw [carrier_eq_zeroSet]
    simpa [GenusBound.domainFun] using hq
  · have h1 : fderiv ℝ (fun p => -defect g p) q = 0 := h0
    simpa [fderiv_fun_neg] using h1

/-- A plane is a smooth surface, and a line is none. -/
theorem isSmoothSurface_plane :
    IsSmoothSurface {q : E3 | q 2 = 0} ∧ ¬ IsSmoothSurface {q : E3 | q 1 = 0 ∧ q 2 = 0} := by
  refine ⟨exists_flat_chart_zeroSet (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    fun q _ h => ?_, fun h => ?_⟩
  · have hf : fderiv ℝ (fun p : E3 => p 2) q = EuclideanSpace.proj (2 : Fin 3) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.fderiv
    rw [hf] at h
    simpa using congrArg (fun L => L (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) h
  · obtain ⟨ψ, hψ, -, hmem, hinj⟩ := exists_parametrisation h ⟨rfl, rfl⟩
    refine false_of_values_on_axis hinj (i := 0) fun k hk v => ?_
    have hz : (fun w => ψ w k) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [hmem] with w hw
      fin_cases k
      · exact absurd rfl hk
      · exact hw.1
      · exact hw.2
    have h1 : HasFDerivAt (fun w => ψ w k)
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ ψ 0)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp 0 hψ.hasFDerivAt
    simpa using congrArg (fun T => T v)
      (h1.unique ((hasFDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hz))

/-- The boundary of a smooth disc of space is not empty. -/
theorem isSmoothDisc_boundary_nonempty {D C : Set E3} (h : IsSmoothDisc D C) : C.Nonempty := by
  obtain ⟨f, -, -, -, -, rfl⟩ := h
  exact ⟨f 1, 1, by simp, rfl⟩

/-- A spike is no smooth disc, whatever circle is taken on it. -/
theorem not_isSmoothDisc_spike (C : Set E3) : ¬ IsSmoothDisc spike C := by
  rintro ⟨f, ⟨U, hU, hBU, hf⟩, -, himm, hD, -⟩
  obtain ⟨z₀, hz₀, h0⟩ : (0 : E3) ∈ f '' closedBall 0 1 := by
    rw [hD]
    exact ⟨by simp, by simp⟩
  have hd : DifferentiableAt ℝ f z₀ :=
    ((hf.contDiffOn).contDiffAt (hU.mem_nhds (hBU hz₀))).differentiableAt (by simp)
  have hinj := himm z₀ hz₀
  rw [mfderiv_eq_fderiv] at hinj
  set L := fderiv ℝ f z₀
  have hflat : ∀ w ∈ closedBall (0 : ℂ) 1, L (w - z₀) 0 = 0 ∧ L (w - z₀) 1 = 0 := by
    intro w hw
    set G : ℝ → E3 := fun t => f (z₀ + t • (w - z₀))
    have hG0 : G 0 = 0 := by simp [G, h0]
    have hG : HasDerivAt G (L (w - z₀)) 0 := by
      have hl : HasDerivAt (fun t : ℝ => z₀ + t • (w - z₀)) (w - z₀) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w - z₀)).const_add z₀
      exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (G t 0 / t) ^ 2 + (G t 1 / t) ^ 2 = t * (G t 2 / t) ^ 3 := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      have hm : G t ∈ spike := hD ▸ mem_image_of_mem f
        ((convex_closedBall (0 : ℂ) 1).add_smul_sub_mem hz₀ hw ⟨ht.1.le, ht.2.le⟩)
      rw [div_pow, div_pow, div_pow, hm.1]
      field_simp
    have hlim : L (w - z₀) 0 ^ 2 + L (w - z₀) 1 ^ 2 = 0 := by
      refine tendsto_nhds_unique (Tendsto.congr' hev
        (((tendsto_component_div hG hG0 0).pow 2).add ((tendsto_component_div hG hG0 1).pow 2))) ?_
      have : Tendsto (fun t : ℝ => t * (G t 2 / t) ^ 3) (𝓝[>] 0) (𝓝 (0 * L (w - z₀) 2 ^ 3)) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).mul ((tendsto_component_div hG hG0 2).pow 3)
      simpa using this
    constructor <;> nlinarith [sq_nonneg (L (w - z₀) 0), sq_nonneg (L (w - z₀) 1)]
  have hk : ∀ w ∈ closedBall (0 : ℂ) 1, L w 0 = 0 ∧ L w 1 = 0 := by
    intro w hw
    have a := hflat w hw
    have b := hflat 0 (by simp)
    simp [map_sub] at a b
    exact ⟨by linarith [a.1], by linarith [a.2]⟩
  have hA := hk 1 (by simp)
  have hB := hk Complex.I (by simp)
  refine false_of_values_on_axis (L := L) hinj (i := 2) fun k hk v => ?_
  have hv : L v = v.re • L 1 + v.im • L Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg L (by apply Complex.ext <;> simp)
  rw [hv]
  fin_cases k
  · simp [hA.1, hB.1]
  · simp [hA.2, hB.2]
  · exact absurd rfl hk

/-- A sheet folded along a line is no smooth surface. -/
theorem not_isSmoothSurface_folded : ¬ IsSmoothSurface folded := by
  intro h
  obtain ⟨ψ, hψ, hψ0, hmem, hinj⟩ := exists_parametrisation h (by simp [folded])
  have hdψ := hψ.hasFDerivAt
  set L := fderiv ℝ ψ 0
  have hk : ∀ k : Fin 3, HasFDerivAt (fun w => ψ w k)
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp L) 0 := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp 0 hdψ
  have hmin : IsLocalMin (fun w => ψ w 2) 0 := by
    filter_upwards [hmem] with w hw
    rw [hψ0, show ψ w 2 = |ψ w 0| from hw]
    simp
  have hc : ∀ v, L v 2 = 0 := fun v => by
    simpa using congrArg (fun T => T v) ((hk 2).fderiv.symm.trans hmin.fderiv_eq_zero)
  refine false_of_values_on_axis hinj (i := 1) fun k hk1 v => ?_
  fin_cases k
  · set G : ℝ → E3 := fun t => ψ (t • v)
    have hG : HasDerivAt G (L v) 0 := by
      have hl : HasDerivAt (fun t : ℝ => t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      exact hdψ.comp_hasDerivAt_of_eq 0 hl (by simp)
    have hG0 : G 0 = 0 := by simp [G, hψ0]
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), |G t 0 / t| = G t 2 / t := by
      have hc : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
        have h : Continuous fun t : ℝ => t • v := by fun_prop
        simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      filter_upwards [hc.eventually hmem, self_mem_nhdsWithin] with t ht htpos
      rw [abs_div, abs_of_pos (mem_Ioi.1 htpos)]
      exact congrArg (· / t) (show G t 2 = |G t 0| from ht).symm
    have := tendsto_nhds_unique (Tendsto.congr' hev (tendsto_component_div hG hG0 0).abs)
      (tendsto_component_div hG hG0 2)
    rw [hc] at this
    exact abs_eq_zero.1 this
  · exact absurd rfl hk1
  · exact hc v

/-- A disc wrapped once round the axis so as to overlap is no smooth disc. -/
theorem not_isSmoothDisc_wrap (C : Set E3) : ¬ IsSmoothDisc (wrap '' closedBall 0 1) C := by
  intro h
  obtain ⟨e⟩ := (isSmoothDisc_topology h).1
  set D := wrap '' closedBall (0 : ℂ) 1
  have hcirc : ∀ u : Circle, !₂[(u : ℂ).re, (u : ℂ).im, 0] ∈ D := fun u => by
    refine ⟨((Complex.arg u / 4 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_one (by norm_num)]
      exact (Complex.abs_arg_le_pi _).trans Real.pi_le_four
    · have h : Complex.exp (wrapLinear (((Complex.arg u / 4 : ℝ) : ℂ) * Complex.I)) = u := by
        have : wrapLinear (((Complex.arg u / 4 : ℝ) : ℂ) * Complex.I) =
            (Complex.arg u : ℂ) * Complex.I := by
          simp [wrapLinear]
          ring
        rw [this]
        have := Complex.norm_mul_exp_arg_mul_I (u : ℂ)
        rwa [u.norm_coe, Complex.ofReal_one, one_mul] at this
      simp only [wrap, param, h]
  have hne : ∀ q : D, shadow 0 q ≠ 0 := by
    rintro ⟨q, z, hz, rfl⟩ hzero
    refine Complex.exp_ne_zero (wrapLinear z) ?_
    simpa [shadow, wrap, param, Complex.re_add_im] using hzero
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace D := e.symm.contractibleSpace
  let γ : C(Circle, D) := ⟨fun u => ⟨_, hcirc u⟩, by fun_prop⟩
  have hs : Continuous fun q : D => shadow 0 q :=
    (continuous_shadow 0).comp continuous_subtype_val
  let r : C(D, Circle) := ⟨fun q => ⟨shadow 0 q / ↑‖shadow 0 q‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm]
    exact div_self (norm_ne_zero_iff.2 (hne q)))⟩,
    (hs.div (Complex.continuous_ofReal.comp hs.norm) fun q => by simpa using hne q).subtype_mk _⟩
  refine Circle.not_nullhomotopic_of_comp_eq_id γ r (fun u => Circle.ext ?_)
    (Circle.nullhomotopic_of_contractibleSpace γ)
  have : shadow 0 !₂[(u : ℂ).re, (u : ℂ).im, 0] = u := by simp [shadow, Complex.re_add_im]
  show shadow 0 _ / ↑‖shadow 0 _‖ = (u : ℂ)
  simp [γ, this, u.norm_coe]

/-- A surface which is a sphere has no compressing disc. -/
theorem not_isCompressingDisc_of_sphere {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] {S D : Set M}
    (e : ↥S ≃ₜ sphere (0 : E3) 1) : ¬ IsCompressingDisc S D := by
  rintro ⟨hD, hnot⟩
  apply hnot
  rw [← boundsDisk_map e (E := Subtype.val '' (e '' (Subtype.val ⁻¹' D))) fun x => by simp]
  refine Surface.IsSimpleClosedCurve.boundsDisk_sphere ?_
  rw [preimage_image_eq _ Subtype.val_injective, Surface.isSimpleClosedCurve_image_homeomorph]
  obtain ⟨γ, hγ, hr⟩ := (isSmoothDisc_topology hD).2.2
  have hmem : ∀ u, γ u ∈ S := fun u => (hr ▸ mem_range_self u : γ u ∈ D ∩ S).2
  refine ⟨fun u => ⟨γ u, hmem u⟩, hγ.codRestrict _ hmem, ?_⟩
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact (hr ▸ mem_range_self u : γ u ∈ D ∩ S).1
  · intro hx
    obtain ⟨u, hu⟩ : (x : M) ∈ range γ := hr ▸ ⟨hx, x.2⟩
    exact ⟨u, Subtype.ext hu⟩

/-- A sphere of space has no compressing disc and is no incompressible surface of positive
genus; the standard torus is compressed by its meridian disc. -/
theorem isCompressingDisc_standard :
    (∀ D, ¬ IsCompressingDisc (sphere (0 : E3) 1) D) ∧
      IsCompressingDisc (Surface.standard 1) (meridian 1 '' closedBall 0 1) ∧
      ¬ IsClosedIncompressibleSurface (Surface.standard 1) := by
  have hfr : frontier (smoothHandlebody 1) = Surface.standard 1 := frontier_smoothHandlebody 1
  obtain ⟨hD, -, hnot⟩ := isEssentialDiscIn_meridian (s := 1) (by norm_num)
  have h : IsCompressingDisc (Surface.standard 1) (meridian 1 '' closedBall 0 1) :=
    hfr ▸ ⟨hD, hnot⟩
  exact ⟨fun D => not_isCompressingDisc_of_sphere (Homeomorph.refl _), h, fun hi => hi.2.2 _ h⟩

/-- The unit sphere has no compressing disc. -/
theorem not_isCompressingDisc_unit_sphere :
    ∀ D : Set E3, ¬ IsCompressingDisc (sphere (0 : E3) 1) D :=
  isCompressingDisc_standard.1

/-- The standard torus of space is compressible. -/
theorem not_isClosedIncompressibleSurface_torus :
    ¬ IsClosedIncompressibleSurface (Surface.standard 1) :=
  isCompressingDisc_standard.2.2

end Examples

section Examples

open Manifold (FlatTorus)

/-- The three-torus is a closed Haken manifold: it is irreducible and its level torus is a smooth
incompressible surface of genus one. -/
theorem isClosedHaken_flatTorus :
    IsClosedIncompressibleSurface levelSlice ∧ IsClosedHaken (FlatTorus 3) := by
  have hS : IsClosedIncompressibleSurface levelSlice :=
    ⟨fun _ hq => exists_chart_levelSlice hq, ⟨1, le_rfl, isOfType_levelSlice⟩,
      not_isCompressingDisc_of_isLoopIncompressible isLoopIncompressible_levelSlice⟩
  exact ⟨hS, inferInstance,
    inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3))), ⟨FlatTorus.orientation 3⟩,
    isIrreducible_torus.of_homeomorph coords.symm, _, hS⟩

/-- An empty manifold is irreducible and contains no surface of positive genus, so it lacks
the second condition; a manifold in which some sphere bounds no ball lacks the first. -/
theorem not_isIrreducibleWithSurface {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    (IsEmpty M → IsIrreducible M ∧ ¬ IsIrreducibleWithSurface M) ∧
      (¬ IsIrreducible M → ¬ IsIrreducibleWithSurface M) := by
  refine ⟨fun _ => ⟨isIrreducible_of_isEmpty, ?_⟩, fun h hH => h hH.1⟩
  rintro ⟨-, S, -, ⟨g, -, hS⟩, -⟩
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := hS
  obtain rfl : P = ∅ := Finset.card_eq_zero.1 hP
  have hne : (Surface.standard g).Nonempty := by
    refine ⟨!₂[1, 0, 0], ?_⟩
    simp [Surface.standard]
  exact (IsEmpty.false (e.symm ⟨⟨_, hne.choose_spec⟩, by simp⟩).1 :)

/-- The empty open subset of space, an irreducible manifold, has no
incompressible surface. -/
theorem not_isIrreducibleWithSurface_empty : ¬ IsIrreducibleWithSurface ↥(⊥ : TopologicalSpace.Opens E3) :=
  (not_isIrreducibleWithSurface.1 ⟨fun x => x.2⟩).2

/-- The disjoint union of the three-torus and punctured space contains a closed incompressible
surface, but a round sphere around the puncture bounds no ball. -/
theorem not_isIrreducibleWithSurface_torus_sum_punctured :
    IsClosedIncompressibleSurface
        (Sum.inl '' levelSlice :
          Set (FlatTorus 3 ⊕ ↥(⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens E3))) ∧
      ¬ IsIrreducibleWithSurface (FlatTorus 3 ⊕ ↥(⟨{0}ᶜ, isOpen_compl_singleton⟩ :
          TopologicalSpace.Opens E3)) := by
  refine ⟨⟨?_, ⟨1, le_rfl, ?_⟩, not_isCompressingDisc_of_isLoopIncompressible
    (isLoopIncompressible_levelSlice.image_of_isOpenEmbedding IsOpenEmbedding.inl
      isClosed_range_inl)⟩, fun h => not_isIrreducible_punctured
    (h.1.of_isOpenEmbedding_of_isClosed_range IsOpenEmbedding.inr isClosed_range_inr)⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact exists_chart_image_inl (exists_chart_levelSlice hq)
  · obtain ⟨D, P, h1, h2, h3, h4, ⟨e⟩⟩ := isOfType_levelSlice
    exact ⟨D, P, h1, h2, h3, h4,
      ⟨(IsEmbedding.inl.homeomorphImage levelSlice).symm.trans e⟩⟩

/-- The union of two three-tori is compact but disconnected, and space is connected but not
compact: neither is a closed Haken manifold. -/
theorem not_isClosedHaken :
    ¬ IsClosedHaken (FlatTorus 3 ⊕ FlatTorus 3) ∧ ¬ IsClosedHaken E3 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.2.1
    rcases (isClopen_iff.1 ⟨isClosed_range_inl (X := FlatTorus 3) (Y := FlatTorus 3),
      isOpen_range_inl⟩) with h0 | h1
    · exact (range_nonempty _).ne_empty h0
    · obtain ⟨x, hx⟩ := h1 ▸ mem_univ (Sum.inr (0 : FlatTorus 3) : FlatTorus 3 ⊕ FlatTorus 3)
      exact Sum.inl_ne_inr hx
  · exact not_compactSpace_iff.2 inferInstance h.1

/-- A surface that is smooth, of positive genus and incompressible for topological discs is an
incompressible surface in the smooth sense: so the witness of sufficient largeness, when smooth,
is one. -/
theorem isClosedIncompressibleSurface_of_isIncompressible {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] {S : Set M} (hS : IsSmoothSurface S)
    {g : ℕ} (hg : 1 ≤ g) (hT : Surface.IsOfType ↥S g 0 0) (h : IsIncompressible S) :
    IsClosedIncompressibleSurface S :=
  ⟨hS, ⟨g, hg, hT⟩, not_isCompressingDisc_of_isLoopIncompressible h.isLoopIncompressible⟩

/-- The unit sphere, of genus zero, is no incompressible surface in this sense, though it is
smooth and has no compressing disc. -/
theorem not_isClosedIncompressibleSurface_sphere :
    ¬ IsClosedIncompressibleSurface (Surface.standard 0) := by
  rintro ⟨-, ⟨g, hg, hT⟩, -⟩
  have hg' := Surface.isOfType_standard_iff.1 hT
  omega

end Examples

section ClosedHakenClauses

open Manifold (OverEuclidean TorusOverHalfSpace IsOrientableB isLocalDiffeomorph_circleExp)

/-- The product of the circle and the sphere is compact, connected and orientable, and some
sphere in it bounds no ball: it is not a closed Haken manifold. -/
theorem not_isClosedHaken_circleSphere :
    CompactSpace (OverEuclidean 3 CircleSphere) ∧ ConnectedSpace (OverEuclidean 3 CircleSphere) ∧
      IsOrientableB (𝓡 3) (OverEuclidean 3 CircleSphere) ∧
      ¬ IsIrreducible (OverEuclidean 3 CircleSphere) ∧
      ¬ IsClosedHaken (OverEuclidean 3 CircleSphere) :=
  ⟨inferInstance, CircleSphere.connectedSpace,
    (OverEuclidean.isOrientable_iff 3 CircleSphere).2 CircleSphere.isOrientable,
    CircleSphere.not_isIrreducible, fun h => CircleSphere.not_isIrreducible h.2.2.2.1⟩

/-- The quotient map of space onto the torus bundle of the reflection, through the covering of the
torus by the plane: a surjective local diffeomorphism which carries exactly the levels of integral
last coordinate into the fibre. -/
theorem exists_localDiffeomorph_reflectionTorusBundle :
    have := ReflectionTorusBundle.boundarylessManifold
    ∃ F : E3 → OverEuclidean 3 ReflectionTorusBundle,
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ F ∧ Function.Surjective F ∧
        ∀ v, F v ∈ ReflectionTorusBundle.fibre ↔ ∃ n : ℤ, v 2 = n := by
  have := ReflectionTorusBundle.boundarylessManifold
  let L : E3 →L[ℝ] (ℝ × ℝ) × ℝ :=
    ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))).prod
      (EuclideanSpace.proj (2 : Fin 3))
  have hbij : Function.Bijective L := by
    constructor
    · intro v w h
      obtain ⟨h01, h2⟩ := Prod.ext_iff.1 h
      obtain ⟨h0, h1⟩ := Prod.ext_iff.1 h01
      ext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · rintro ⟨⟨a, b⟩, c⟩
      exact ⟨!₂[a, b, c], by simp [L]⟩
  let Le : E3 ≃L[ℝ] (ℝ × ℝ) × ℝ :=
    (LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv
  let T : ℝ × ℝ → TorusOverHalfSpace := fun p => TorusOverHalfSpace.mk (Circle.exp p.1) (Circle.exp p.2)
  refine ⟨fun v => OverEuclidean.diffeomorph 3 ReflectionTorusBundle ∞
    (ReflectionTorusBundle.proj (T (Le v).1, (Le v).2)), ?_, ?_, ?_⟩
  · have hT : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ T := fun p =>
      IsLocalDiffeomorphAt.comp (K := 𝓡∂ 2) (P := TorusOverHalfSpace)
        ((isLocalDiffeomorph_circleExp.prodMap isLocalDiffeomorph_circleExp) p)
        (TorusOverHalfSpace.ofProd.isLocalDiffeomorph _)
    intro v
    have h1 : IsLocalDiffeomorphAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (fun q : (ℝ × ℝ) × ℝ => OverEuclidean.diffeomorph 3 ReflectionTorusBundle ∞
          (ReflectionTorusBundle.proj (T q.1, q.2))) (Le v) :=
      IsLocalDiffeomorphAt.comp (K := 𝓡 3) (P := OverEuclidean 3 ReflectionTorusBundle)
        (IsLocalDiffeomorphAt.comp (K := 𝓡∂ 3) (P := ReflectionTorusBundle)
          ((hT.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph) (Le v))
          (ReflectionTorusBundle.isLocalDiffeomorph_proj _))
        ((OverEuclidean.diffeomorph 3 ReflectionTorusBundle ∞).isLocalDiffeomorph _)
    rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod] at h1
    erw [chartedSpaceSelf_prod, chartedSpaceSelf_prod] at h1
    exact IsLocalDiffeomorphAt.comp (K := 𝓡 3) (P := OverEuclidean 3 ReflectionTorusBundle) (Le.toDiffeomorph.isLocalDiffeomorph v) h1
  · intro y
    obtain ⟨q, hq⟩ := MappingTorusB.mk_surjective TorusOverHalfSpace.reflection.toHomeomorph
      (ReflectionTorusBundle.ofMappingTorus.symm
        ((OverEuclidean.diffeomorph 3 ReflectionTorusBundle ∞).symm y))
    obtain ⟨⟨a, b⟩, hab⟩ := TorusOverHalfSpace.ofProd.surjective q.1
    obtain ⟨s, rfl⟩ := Circle.exp_surjective a
    obtain ⟨t, rfl⟩ := Circle.exp_surjective b
    refine ⟨Le.symm ((s, t), q.2), ?_⟩
    simp only [Le.apply_symm_apply]
    rw [show (T (s, t), q.2) = q from Prod.ext hab rfl]
    simp [ReflectionTorusBundle.proj, hq]
  · intro v
    exact ReflectionTorusBundle.proj_mem_fibre_iff

/-- The torus bundle of a reflection is compact, connected and irreducible, and its fibre is a
smooth incompressible torus, but it is not orientable: it is not a closed Haken manifold. -/
theorem not_isClosedHaken_reflectionTorusBundle :
    have := ReflectionTorusBundle.boundarylessManifold
    CompactSpace (OverEuclidean 3 ReflectionTorusBundle) ∧
      ConnectedSpace (OverEuclidean 3 ReflectionTorusBundle) ∧
      IsIrreducibleWithSurface (OverEuclidean 3 ReflectionTorusBundle) ∧
      ¬ IsClosedHaken (OverEuclidean 3 ReflectionTorusBundle) := by
  have := ReflectionTorusBundle.boundarylessManifold
  refine ⟨ReflectionTorusBundle.compactSpace, ReflectionTorusBundle.connectedSpace,
    ⟨ReflectionTorusBundle.isIrreducible, ReflectionTorusBundle.fibre, ?_, ⟨1, le_rfl, ?_⟩,
      not_isCompressingDisc_of_isLoopIncompressible
        ReflectionTorusBundle.isLoopIncompressible_fibre⟩,
    fun h => ReflectionTorusBundle.not_isOrientable
      ((OverEuclidean.isOrientable_iff 3 ReflectionTorusBundle).1 h.2.2.1)⟩
  · obtain ⟨F, hF, hFs, hmem⟩ := exists_localDiffeomorph_reflectionTorusBundle
    intro q hq
    obtain ⟨x, rfl⟩ := hFs q
    obtain ⟨n, hn⟩ := (hmem x).1 hq
    set c : E3 := !₂[0, 0, (n : ℝ)] with hc
    let τ : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ :=
      { toEquiv := Equiv.addRight c
        contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
        contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
    obtain ⟨Φ, hxΦ, heq⟩ := IsLocalDiffeomorphAt.comp (K := 𝓡 3)
      (P := OverEuclidean 3 ReflectionTorusBundle) (τ.isLocalDiffeomorph (x - c)) (hF _)
    have hτx : τ (x - c) = x := sub_add_cancel x c
    have hopen : IsOpen {y : E3 | |y 2| < 1 / 2} := isOpen_lt (by fun_prop) continuous_const
    have hx2 : (x - c) 2 = 0 := by simp [hc, hn]
    refine ⟨⟨(Φ.toOpenPartialHomeomorph.restrOpen _ hopen).symm.toPartialEquiv,
      (Φ.toOpenPartialHomeomorph.restrOpen _ hopen).open_target,
      (Φ.toOpenPartialHomeomorph.restrOpen _ hopen).open_source,
      Φ.contMDiffOn_invFun.mono inter_subset_left, Φ.contMDiffOn_toFun.mono inter_subset_left⟩,
      ?_, ?_⟩
    · have h := (Φ.toOpenPartialHomeomorph.restrOpen _ hopen).map_source (x := x - c)
        ⟨hxΦ, show |(x - c) 2| < 1 / 2 by rw [hx2]; norm_num⟩
      have hx : Φ (x - c) = F x := (heq hxΦ).symm.trans (congrArg F hτx)
      show F x ∈ (Φ.toOpenPartialHomeomorph.restrOpen _ hopen).target
      rw [← hx]
      exact h
    · ext y
      have hplane : ∀ z : E3, |z 2| < 1 / 2 → z ∈ Φ.source →
          (Φ z ∈ ReflectionTorusBundle.fibre ↔ z ∈ TopManifold.coordPlane 3 2) := by
        intro z hz hzs
        rw [← heq hzs]
        show F (z + c) ∈ ReflectionTorusBundle.fibre ↔ _
        rw [hmem]
        have hz2 : (z + c) 2 = z 2 + n := by simp [hc]
        constructor
        · rintro ⟨m, hm⟩ j hj
          obtain rfl : j = 2 := Fin.ext (by have := j.2; simp only [Fin.val_two]; omega)
          rw [hz2] at hm
          have hzm : z 2 = ((m - n : ℤ) : ℝ) := by push_cast; linarith
          rw [hzm] at hz ⊢
          have h1 : |((m - n : ℤ) : ℝ)| < 1 := hz.trans_le (by norm_num)
          have : |m - n| < 1 := by exact_mod_cast h1
          simp [Int.abs_lt_one_iff.1 this]
        · intro h
          exact ⟨n, by rw [hz2, show z 2 = 0 from h 2 le_rfl, zero_add]⟩
      constructor
      · rintro ⟨p, ⟨hp, hpS⟩, rfl⟩
        have hz := (Φ.toOpenPartialHomeomorph.restrOpen _ hopen).map_target hp
        refine ⟨hz, (hplane _ hz.2 hz.1).1 ?_⟩
        show Φ (Φ.toPartialEquiv.symm p) ∈ ReflectionTorusBundle.fibre
        rw [show Φ (Φ.toPartialEquiv.symm p) = p from Φ.toPartialEquiv.right_inv hp.1]
        exact hpS
      · rintro ⟨hy, hyp⟩
        exact ⟨Φ y, ⟨(Φ.toOpenPartialHomeomorph.restrOpen _ hopen).map_source hy,
          (hplane _ hy.2 hy.1).2 hyp⟩, Φ.toPartialEquiv.left_inv hy.1⟩
  · obtain ⟨D, P, h1, h2, h3, h4, ⟨e⟩⟩ := Surface.isOfType_torus
    obtain ⟨φ⟩ := ReflectionTorusBundle.nonempty_homeomorph_fibre
    exact ⟨D, P, h1, h2, h3, h4, ⟨φ.trans e⟩⟩

/-- Orientability is not implied by the other clauses: some compact connected irreducible smooth
manifold contains a closed incompressible surface and is not closed Haken. -/
theorem exists_not_isClosedHaken_not_orientable :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (_ : T2Space M),
      CompactSpace M ∧ ConnectedSpace M ∧ IsIrreducibleWithSurface M ∧ ¬ IsClosedHaken M :=
  have := ReflectionTorusBundle.boundarylessManifold
  ⟨OverEuclidean 3 ReflectionTorusBundle, inferInstance, inferInstance, inferInstance,
    inferInstance, not_isClosedHaken_reflectionTorusBundle⟩

/-- The three-sphere is compact, connected, orientable and irreducible, but every surface of
positive genus in it has a compressing disc: it is not a closed Haken manifold. -/
theorem not_isClosedHaken_threeSphere :
    CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      IsOrientableB (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      IsIrreducible (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      (∀ S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), ¬ IsClosedIncompressibleSurface S) ∧
      ¬ IsClosedHaken (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨isCompact_iff_compactSpace.1 (isCompact_sphere _ _),
    Subtype.connectedSpace (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one),
    Manifold.isOrientable_unitSphere 3, fun _ hc => exists_ball_of_bicollar_sphere hc,
    not_isClosedIncompressibleSurface_threeSphere,
    fun h => not_isClosedIncompressibleSurface_threeSphere _ h.2.2.2.2.choose_spec⟩

end ClosedHakenClauses

namespace WeakReducibilityTest

/-- The three-sphere. -/
abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The first complex coordinate of a point of the three-sphere. -/
noncomputable def firstCoord (x : S3) : ℂ :=
  (((x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
    (((x : EuclideanSpace ℝ (Fin 4)) 1 : ℝ) : ℂ) * Complex.I

/-- The second complex coordinate of a point of the three-sphere. -/
noncomputable def secondCoord (x : S3) : ℂ :=
  (((x : EuclideanSpace ℝ (Fin 4)) 2 : ℝ) : ℂ) +
    (((x : EuclideanSpace ℝ (Fin 4)) 3 : ℝ) : ℂ) * Complex.I

/-- The solid torus about the circle of the first coordinate. -/
def solidTorusFst : Set S3 :=
  {x : S3 | (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
    (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}

/-- The solid torus about the circle of the second coordinate. -/
def solidTorusSnd : Set S3 :=
  {x : S3 | (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
    (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}

/-- The squared sizes of the coordinates. -/
theorem norm_coord (x : S3) :
    ‖firstCoord x‖ ^ 2 = (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
        (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ∧
      ‖secondCoord x‖ ^ 2 = (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
        (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ∧
      ‖firstCoord x‖ ^ 2 + ‖secondCoord x‖ ^ 2 = 1 := by
  have h1 : ‖firstCoord x‖ ^ 2 = (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [firstCoord]
    ring
  have h2 : ‖secondCoord x‖ ^ 2 = (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [secondCoord]
    ring
  refine ⟨h1, h2, ?_⟩
  have h := x.2
  rw [mem_sphere_zero_iff_norm] at h
  have h4 := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 4))
  rw [h, Fin.sum_univ_four] at h4
  simp [sq_abs] at h4
  rw [h1, h2]
  linarith

/-- The direction of a non-vanishing map to the plane. -/
noncomputable def direction {X : Type*} [TopologicalSpace X] (a : X → ℂ) (ha : Continuous a)
    (h : ∀ x, a x ≠ 0) : C(X, Circle) :=
  ⟨fun x => ⟨a x / ↑‖a x‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm]
    exact div_self (norm_ne_zero_iff.2 (h x)))⟩,
    (ha.div (Complex.continuous_ofReal.comp ha.norm) fun x => by simpa using h x).subtype_mk _⟩

/-- A map of a disc gives a null-homotopic loop on its boundary. -/
theorem nullhomotopic_on_boundary {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {H : Set M} {f : ℂ → M} {U : Set ℂ}
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f U) (hBU : closedBall 0 1 ⊆ U)
    (hin : ∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ H) (r : C(↥H, Circle)) :
    ∃ ρ : C(Circle, Circle), ρ.Nullhomotopic ∧
      ∀ u : Circle, ∀ x : ↥H, (x : M) = f u → ρ u = r x := by
  let d : C(closedBall (0 : ℂ) 1, ↥H) :=
    ⟨fun z => ⟨f z, hin z z.2⟩, ((hf.continuousOn.mono hBU).domRestrict).subtype_mk _⟩
  let j : C(Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun u => ⟨u, mem_closedBall_zero_iff.2 u.norm_coe.le⟩,
      Continuous.subtype_mk continuous_subtype_val _⟩
  refine ⟨(r.comp d).comp j,
    ContinuousMap.nullhomotopic_of_extends_closedBall _ (r.comp d) (fun _ => rfl), ?_⟩
  intro u x hx
  exact congrArg r (Subtype.ext hx.symm)

/-- A parametrisation of the boundary circle of a disc covers the trace of the disc. -/
theorem range_boundary {M : Type*} {H D : Set M} {f : ℂ → M}
    (hfC : f '' sphere (0 : ℂ) 1 = D ∩ H) {X : Type*} [TopologicalSpace X]
    (γ : C(Circle, X)) {val : X → M} (hval : ∀ x, val x ∈ H) (hinj : Function.Injective val)
    (hγ : ∀ u : Circle, val (γ u) = f u) : range γ = val ⁻¹' D := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    show val (γ u) ∈ D
    rw [hγ u]
    exact (hfC.le (mem_image_of_mem f (mem_sphere_zero_iff_norm.2 u.norm_coe))).1
  · intro hx
    obtain ⟨z, hz, hzx⟩ := hfC.ge ⟨hx, hval x⟩
    exact ⟨⟨z, hz⟩, hinj ((hγ _).trans hzx)⟩

end WeakReducibilityTest

section Examples

/-- The boundary torus of the first solid torus in its two angular coordinates, each the
restriction of a map of one of the solid tori to the circle. -/
theorem exists_cliffordCoordinates :
    ∃ (rA : C(↥solidTorusFst, Circle)) (rB : C(↥solidTorusSnd, Circle))
      (e : ↥(frontier solidTorusFst) ≃ₜ Circle × Circle),
      frontier solidTorusSnd = frontier solidTorusFst ∧
        ∀ x : ↥(frontier solidTorusFst),
          ∃ (hA : (x : S3) ∈ solidTorusFst) (hB : (x : S3) ∈ solidTorusSnd),
            e x = (rA ⟨x, hA⟩, rB ⟨x, hB⟩) := by
  have hsplit : IsSmoothHeegaardSplitting 1 solidTorusFst solidTorusSnd :=
    isSmoothHeegaardSplitting_clifford
  have hc : ∀ k : Fin 4, Continuous fun x : S3 => (x : EuclideanSpace ℝ (Fin 4)) k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_subtype_val
  have hca : Continuous firstCoord := (Complex.continuous_ofReal.comp (hc 0)).add
    ((Complex.continuous_ofReal.comp (hc 1)).mul continuous_const)
  have hcb : Continuous secondCoord := (Complex.continuous_ofReal.comp (hc 2)).add
    ((Complex.continuous_ofReal.comp (hc 3)).mul continuous_const)
  have hA : ∀ x : ↥solidTorusFst, firstCoord x ≠ 0 := fun ⟨x, hx⟩ h => by
    obtain ⟨h1, h2, h3⟩ := norm_coord x
    simp only [solidTorusFst, mem_ofPred_eq] at hx
    rw [h, norm_zero] at h1 h3
    nlinarith
  have hB : ∀ x : ↥solidTorusSnd, secondCoord x ≠ 0 := fun ⟨x, hx⟩ h => by
    obtain ⟨h1, h2, h3⟩ := norm_coord x
    simp only [solidTorusSnd, mem_ofPred_eq] at hx
    rw [h, norm_zero] at h2 h3
    nlinarith
  let rA := direction (fun x : ↥solidTorusFst => firstCoord x)
    (hca.comp continuous_subtype_val) hA
  let rB := direction (fun x : ↥solidTorusSnd => secondCoord x)
    (hcb.comp continuous_subtype_val) hB
  have hfr : ∀ x ∈ frontier solidTorusFst, x ∈ solidTorusFst ∧ x ∈ solidTorusSnd := fun x hx =>
    hsplit.inter_eq_frontier_fst.ge hx
  let iA : C(↥(frontier solidTorusFst), ↥solidTorusFst) :=
    ⟨fun x => ⟨x.1, (hfr _ x.2).1⟩, continuous_subtype_val.subtype_mk _⟩
  let iB : C(↥(frontier solidTorusFst), ↥solidTorusSnd) :=
    ⟨fun x => ⟨x.1, (hfr _ x.2).2⟩, continuous_subtype_val.subtype_mk _⟩
  let Φ : C(↥(frontier solidTorusFst), Circle × Circle) := (rA.comp iA).prodMk (rB.comp iB)
  have hhalf : ∀ x : S3, x ∈ frontier solidTorusFst →
      ‖firstCoord x‖ = Real.sqrt (1 / 2) ∧ ‖secondCoord x‖ = Real.sqrt (1 / 2) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hfr x hx
    obtain ⟨k1, k2, k3⟩ := norm_coord x
    simp only [solidTorusFst, solidTorusSnd, mem_ofPred_eq] at h1 h2
    constructor
    · rw [← Real.sqrt_sq (norm_nonneg (firstCoord x))]
      congr 1
      linarith
    · rw [← Real.sqrt_sq (norm_nonneg (secondCoord x))]
      congr 1
      linarith
  have hbij : Function.Bijective Φ := by
    refine ⟨fun x y hxy => Subtype.ext ?_, fun p => ?_⟩
    · have h1 : firstCoord x / ↑‖firstCoord x.1‖ = firstCoord y / ↑‖firstCoord y.1‖ :=
        congrArg (fun p : Circle × Circle => (p.1 : ℂ)) hxy
      have h2 : secondCoord x / ↑‖secondCoord x.1‖ = secondCoord y / ↑‖secondCoord y.1‖ :=
        congrArg (fun p : Circle × Circle => (p.2 : ℂ)) hxy
      rw [(hhalf _ x.2).1, (hhalf _ y.2).1] at h1
      rw [(hhalf _ x.2).2, (hhalf _ y.2).2] at h2
      have hne : ((Real.sqrt (1 / 2) : ℝ) : ℂ) ≠ 0 := by simp
      rw [div_left_inj' hne] at h1 h2
      apply Subtype.ext
      ext k
      fin_cases k
      · simpa [firstCoord] using congrArg Complex.re h1
      · simpa [firstCoord] using congrArg Complex.im h1
      · simpa [secondCoord] using congrArg Complex.re h2
      · simpa [secondCoord] using congrArg Complex.im h2
    · set c := Real.sqrt (1 / 2)
      have hc2 : c ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
      have hcpos : 0 < c := Real.sqrt_pos.2 (by norm_num)
      have hn : ∀ u : Circle, ‖(c : ℂ) * u‖ = c := fun u => by
        rw [norm_mul, u.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hcpos.le]
      let x : S3 := Complex.spherePair (c * p.1) (c * p.2) (by rw [hn, hn, hc2]; norm_num)
      have ha : firstCoord x = c * p.1 := by
        apply Complex.ext <;> simp [firstCoord, x, Complex.spherePair]
      have hb : secondCoord x = c * p.2 := by
        apply Complex.ext <;> simp [secondCoord, x, Complex.spherePair]
      have hx : x ∈ frontier solidTorusFst := by
        rw [← hsplit.inter_eq_frontier_fst]
        obtain ⟨k1, k2, -⟩ := norm_coord x
        rw [ha, hn] at k1
        rw [hb, hn] at k2
        constructor <;> simp only [solidTorusFst, solidTorusSnd, mem_ofPred_eq] <;> linarith
      refine ⟨⟨x, hx⟩, Prod.ext (Circle.ext ?_) (Circle.ext ?_)⟩
      · show firstCoord x / ↑‖firstCoord x‖ = (p.1 : ℂ)
        rw [ha, hn]
        field_simp [hcpos.ne']
      · show secondCoord x / ↑‖secondCoord x‖ = (p.2 : ℂ)
        rw [hb, hn]
        field_simp [hcpos.ne']
  have : CompactSpace ↥(frontier solidTorusFst) :=
    isCompact_iff_compactSpace.1 isClosed_frontier.isCompact
  let e : ↥(frontier solidTorusFst) ≃ₜ Circle × Circle :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hbij) Φ.continuous
  exact ⟨rA, rB, e, by rw [← hsplit.inter_eq_frontier_fst, ← hsplit.inter_eq_frontier_snd],
    fun x => ⟨(hfr _ x.2).1, (hfr _ x.2).2, rfl⟩⟩

/-- The genus one splitting of the three-sphere along the Clifford torus is irreducible: a
circle bounding in both solid tori is null-homotopic in both directions, so in the torus. -/
theorem not_isReducibleSplitting_clifford :
    IsSmoothHeegaardSplitting 1 solidTorusFst solidTorusSnd ∧
      ¬ IsReducibleSplitting solidTorusFst solidTorusSnd := by
  have hsplit : IsSmoothHeegaardSplitting 1 solidTorusFst solidTorusSnd :=
    isSmoothHeegaardSplitting_clifford
  refine ⟨hsplit, ?_⟩
  rintro ⟨D, E, hD, hE, hDE⟩
  obtain ⟨rA, rB, e, hfrE, he⟩ := exists_cliffordCoordinates
  obtain ⟨f, ⟨U, -, hBU, hf⟩, hfi, -, hfD, hfC⟩ := hD.1
  obtain ⟨f', ⟨U', -, hBU', hf'⟩, hfi', -, hfE, hfC'⟩ := hE.1
  obtain ⟨ρ, hρ, hρx⟩ := nullhomotopic_on_boundary hf hBU
    (fun z hz => hD.2.1 (hfD ▸ mem_image_of_mem f hz)) rA
  obtain ⟨σ, hσ, hσx⟩ := nullhomotopic_on_boundary hf' hBU'
    (fun z hz => hE.2.1 (hfE ▸ mem_image_of_mem f' hz)) rB
  -- the two parametrisations of the common circle differ by a homeomorphism of the circle
  have hu : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 :=
    fun u => mem_closedBall_zero_iff.2 u.norm_coe.le
  have hcirc : ∀ u : Circle, f u ∈ D ∩ frontier solidTorusFst := fun u =>
    hfC ▸ mem_image_of_mem f (mem_sphere_zero_iff_norm.2 u.norm_coe)
  have hcirc' : ∀ u : Circle, f' u ∈ E ∩ frontier solidTorusSnd := fun u =>
    hfC' ▸ mem_image_of_mem f' (mem_sphere_zero_iff_norm.2 u.norm_coe)
  let γ : C(Circle, ↥(frontier solidTorusFst)) :=
    ⟨fun u => ⟨f u, (hcirc u).2⟩,
      ((hf.continuousOn.mono hBU).comp_continuous continuous_subtype_val hu).subtype_mk _⟩
  let γ' : C(Circle, ↥(frontier solidTorusFst)) :=
    ⟨fun u => ⟨f' u, hfrE ▸ (hcirc' u).2⟩,
      ((hf'.continuousOn.mono hBU').comp_continuous continuous_subtype_val hu).subtype_mk _⟩
  have hγ : IsEmbedding γ := (γ.continuous.isClosedEmbedding fun a b h =>
    Circle.ext (hfi (hu a) (hu b) (congrArg Subtype.val h))).isEmbedding
  have hγ' : IsEmbedding γ' := (γ'.continuous.isClosedEmbedding fun a b h =>
    Circle.ext (hfi' (hu a) (hu b) (congrArg Subtype.val h))).isEmbedding
  have hrange : range γ = (Subtype.val ⁻¹' D : Set ↥(frontier solidTorusFst)) := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact (hcirc u).1
    · intro hx
      obtain ⟨z, hz, hzx⟩ := hfC.ge ⟨hx, x.2⟩
      exact ⟨⟨z, hz⟩, Subtype.ext hzx⟩
  have hrange' : range γ' = range γ := by
    rw [hrange]
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact (hDE.ge (hcirc' u)).1
    · intro hx
      obtain ⟨z, hz, hzx⟩ := hfC'.ge (hDE.le ⟨hx, x.2⟩)
      exact ⟨⟨z, hz⟩, Subtype.ext hzx⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : C(Circle, Circle), ∀ u, γ' (φ u) = γ u := by
    have hmem : ∀ u, γ u ∈ range γ' := fun u => hrange' ▸ mem_range_self u
    exact ⟨⟨fun u => hγ'.toHomeomorph.symm ⟨γ u, hmem u⟩,
      hγ'.toHomeomorph.symm.continuous.comp (γ.continuous.subtype_mk _)⟩,
      fun u => congrArg Subtype.val (hγ'.toHomeomorph.apply_symm_apply ⟨γ u, hmem u⟩)⟩
  have hcomp : ((⟨e, e.continuous⟩ : C(_, Circle × Circle)).comp γ) = ρ.prodMk (σ.comp φ) := by
    ext1 u
    obtain ⟨hA, hB, hu'⟩ := he (γ u)
    refine Prod.ext ((congrArg Prod.fst hu').trans (hρx u _ rfl).symm) ?_
    refine (congrArg Prod.snd hu').trans ?_
    refine (hσx (φ u) ⟨(γ u).1, hB⟩ ?_).symm
    exact congrArg Subtype.val (hφ u).symm
  obtain ⟨a, ⟨Fa⟩⟩ := hρ
  obtain ⟨b, ⟨Fb⟩⟩ := hσ.comp_left φ
  refine hD.2.2 ?_
  rw [← hrange, ← Surface.boundsDisk_image_homeomorph e, ← range_comp]
  refine (Surface.IsContractibleCurve.boundsDisk_torus
    ⟨(⟨e, e.continuous⟩ : C(_, Circle × Circle)).comp γ, e.isEmbedding.comp hγ, rfl, ?_⟩)
  exact ⟨(a, b), hcomp ▸ ⟨Fa.prodMk Fb⟩⟩

/-- The Clifford splitting has essential discs on both sides, so strong irreducibility is not
vacuous: their boundary circles, one with nonzero degree along each of the two coordinates of the
torus, always meet. -/
theorem not_isWeaklyReducibleSplitting_clifford :
    ¬ IsWeaklyReducibleSplitting solidTorusFst solidTorusSnd := by
  obtain ⟨rA, rB, e, hfrE, he⟩ := exists_cliffordCoordinates
  rintro ⟨D, E, hD, hE, hdisj⟩
  obtain ⟨f, ⟨U, -, hBU, hf⟩, hfi, -, hfD, hfC⟩ := hD.1
  obtain ⟨f', ⟨U', -, hBU', hf'⟩, hfi', -, hfE, hfC'⟩ := hE.1
  obtain ⟨ρ, hρ, hρx⟩ := nullhomotopic_on_boundary hf hBU
    (fun z hz => hD.2.1 (hfD ▸ mem_image_of_mem f hz)) rA
  obtain ⟨σ, hσ, hσx⟩ := nullhomotopic_on_boundary hf' hBU'
    (fun z hz => hE.2.1 (hfE ▸ mem_image_of_mem f' hz)) rB
  have hu : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 :=
    fun u => mem_closedBall_zero_iff.2 u.norm_coe.le
  have hcirc : ∀ u : Circle, f u ∈ D ∩ frontier solidTorusFst := fun u =>
    hfC ▸ mem_image_of_mem f (mem_sphere_zero_iff_norm.2 u.norm_coe)
  have hcirc' : ∀ u : Circle, f' u ∈ E ∩ frontier solidTorusSnd := fun u =>
    hfC' ▸ mem_image_of_mem f' (mem_sphere_zero_iff_norm.2 u.norm_coe)
  let γ : C(Circle, ↥(frontier solidTorusFst)) :=
    ⟨fun u => ⟨f u, (hcirc u).2⟩,
      ((hf.continuousOn.mono hBU).comp_continuous continuous_subtype_val hu).subtype_mk _⟩
  let γ' : C(Circle, ↥(frontier solidTorusFst)) :=
    ⟨fun u => ⟨f' u, hfrE ▸ (hcirc' u).2⟩,
      ((hf'.continuousOn.mono hBU').comp_continuous continuous_subtype_val hu).subtype_mk _⟩
  have hγ : IsEmbedding γ := (γ.continuous.isClosedEmbedding fun a b h =>
    Circle.ext (hfi (hu a) (hu b) (congrArg Subtype.val h))).isEmbedding
  have hγ' : IsEmbedding γ' := (γ'.continuous.isClosedEmbedding fun a b h =>
    Circle.ext (hfi' (hu a) (hu b) (congrArg Subtype.val h))).isEmbedding
  let c : C(Circle, Circle × Circle) := (⟨e, e.continuous⟩ : C(_, Circle × Circle)).comp γ
  let c' : C(Circle, Circle × Circle) := (⟨e, e.continuous⟩ : C(_, Circle × Circle)).comp γ'
  let π₁ : C(Circle × Circle, Circle) := ⟨Prod.fst, continuous_fst⟩
  let π₂ : C(Circle × Circle, Circle) := ⟨Prod.snd, continuous_snd⟩
  have h₁ : π₁.comp c = ρ := by
    ext1 u
    obtain ⟨hA, hB, h⟩ := he (γ u)
    exact (congrArg Prod.fst h).trans (hρx u _ rfl).symm
  have h₂ : π₂.comp c' = σ := by
    ext1 u
    obtain ⟨hA, hB, h⟩ := he (γ' u)
    exact (congrArg Prod.snd h).trans (hσx u _ rfl).symm
  have hq : Circle.degree (π₂.comp c) ≠ 0 := fun h0 => by
    obtain ⟨a, ⟨Fa⟩⟩ := hρ
    obtain ⟨b, ⟨Fb⟩⟩ := Circle.degree_eq_zero_iff_nullhomotopic.1 h0
    refine hD.2.2 ?_
    rw [← range_boundary hfC γ (val := Subtype.val) (fun x => x.2) Subtype.val_injective fun u => rfl, ← Surface.boundsDisk_image_homeomorph e, ← range_comp]
    refine (Surface.IsContractibleCurve.boundsDisk_torus ⟨c, e.isEmbedding.comp hγ, rfl, ?_⟩)
    have hc : c = ρ.prodMk (π₂.comp c) := by rw [← h₁]; rfl
    exact ⟨(a, b), hc ▸ ⟨Fa.prodMk Fb⟩⟩
  have hp : Circle.degree (π₁.comp c') ≠ 0 := fun h0 => by
    obtain ⟨b, ⟨Fb⟩⟩ := hσ
    obtain ⟨a, ⟨Fa⟩⟩ := Circle.degree_eq_zero_iff_nullhomotopic.1 h0
    refine hE.2.2 ?_
    rw [← range_boundary hfC' (⟨fun u => ⟨f' u, (hcirc' u).2⟩,
        ((hf'.continuousOn.mono hBU').comp_continuous continuous_subtype_val hu).subtype_mk _⟩ :
        C(Circle, ↥(frontier solidTorusSnd))) (val := Subtype.val) (fun x => x.2)
        Subtype.val_injective fun u => rfl,
      ← Surface.boundsDisk_image_homeomorph ((Homeomorph.setCongr hfrE).trans e), ← range_comp]
    refine (Surface.IsContractibleCurve.boundsDisk_torus ⟨c', e.isEmbedding.comp hγ', rfl, ?_⟩)
    have hc : c' = (π₁.comp c').prodMk σ := by rw [← h₂]; rfl
    exact ⟨(a, b), hc ▸ ⟨Fa.prodMk Fb⟩⟩
  have hz : ∀ g : C(Circle, Circle), (⟨fun z : Circle => z ^ Circle.degree g,
      continuous_zpow _⟩ : C(Circle, Circle)).Homotopic g := fun g =>
    Circle.homotopic_of_degree_eq (Circle.degree_zpow _)
  obtain ⟨Fa₁⟩ := hz (π₁.comp c)
  obtain ⟨Fa₂⟩ := hz (π₂.comp c)
  obtain ⟨Fb₁⟩ := hz (π₁.comp c')
  obtain ⟨Fb₂⟩ := hz (π₂.comp c')
  have hdet : Circle.degree (π₁.comp c) * Circle.degree (π₂.comp c') -
      Circle.degree (π₂.comp c) * Circle.degree (π₁.comp c') ≠ 0 := by
    rw [h₁, Circle.degree_eq_zero_iff_nullhomotopic.2 hρ, zero_mul, zero_sub, neg_ne_zero]
    exact mul_ne_zero hq hp
  obtain ⟨z, w, hzw⟩ := Torus.exists_eq_of_homotopy
    (A := fun x => (Fa₁ x, Fa₂ x)) (B := fun x => (Fb₁ x, Fb₂ x))
    (Fa₁.continuous.prodMk Fa₂.continuous) (Fb₁.continuous.prodMk Fb₂.continuous)
    (fun z => Prod.ext (Fa₁.apply_zero z) (Fa₂.apply_zero z))
    (fun z => Prod.ext (Fb₁.apply_zero z) (Fb₂.apply_zero z)) hdet
  have hzw' : γ z = γ' w := e.injective (by
    simpa [Fa₁.apply_one, Fa₂.apply_one, Fb₁.apply_one, Fb₂.apply_one, π₁, π₂, c, c'] using hzw)
  have hm : f z = f' w := congrArg Subtype.val hzw'
  exact Set.disjoint_left.1 hdisj (hcirc z) (hm ▸ hcirc' w)

end Examples

end Manifold3
