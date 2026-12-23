/-
A diagram of the shell with two round circles, and its two rigid disks.
-/
import Canon.Lemmas.FloerTheory.StripExamples.SymBigon
import Canon.Lemmas.FloerTheory.SuturedShellSigns.PointTwist
import Canon.Lemmas.FloerAnalysis.OneHandle.MappedDisc
import Canon.Lemmas.FurtherNotions.SuturedFloer.Reparametrised
import Canon.Models.FloerTheory.SuturedShellSigns.RoundedDisks

/-!
# The round diagram of the shell

The shell `S² × [0, 1]` has a balanced diagram on the annulus `ℂ \ {0}` with one lower circle, of
radius `√2` about `1`, and one upper circle, of radius `√2` about `-1`.  They cross at `-i` and `i`,
and each of the two bigons between them is the image of a disk of Maslov index one from `-i` to `i`,
holomorphic for the complex structure itself.  Every coherent system of orientations gives both
disks a sign, and there are systems with equal and with opposite signs.

## Main definitions and results

* `FurtherNotions.RoundDiagram.diagram`: the diagram.
* `FurtherNotions.RoundDiagram.disk`: the two disks.
* `FurtherNotions.RoundDiagram.disk_mem`, `FurtherNotions.RoundDiagram.isMaslovIndex_diskClass`,
  `FurtherNotions.RoundDiagram.exists_hasDiskSign`: they are rigid.
* `FurtherNotions.RoundDiagram.exists_twisted`: a system that gives one of them the other sign.
* `FurtherNotions.RoundDiagram.turn`: the half turn `w ↦ -1 / w`, which exchanges them.

This file contains lemmas and a model only.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer HeegaardFloer.ModuliTransport Sutured Sutured.Shell
open FloerTheory.SuturedShellCount (crossed lowerSet upperSet)
open FloerTheory.SuturedShellSigns
open FloerTheory.SuturedShellSigns.PointPath (single entry entry_single single_entry pullPath)

noncomputable section

namespace FurtherNotions.RoundDiagram

attribute [local instance] finrank_real_complex_fact'
attribute [local instance 50] FirstPower.chartedSpace
attribute [local instance] FirstPower.isManifold

/-- A diffeomorphism of the annulus that makes the circles of the crossed diagram round. -/
def rounding : Equator ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Equator :=
  exists_roundDiffeo.choose_spec.choose

/-- The diffeomorphism `rounding` preserves the orientation: its derivative has a positive
determinant. -/
theorem det_rounding (w : Equator) : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) rounding w : ℂ →L[ℝ] ℂ).det :=
  exists_roundDiffeo.choose_spec.choose_spec.2.2.1 w

/-- For `a = 1` and `a = -1`, the map `rounding` carries the curve on which the logarithm of the
radius is `a` times the cosine of the argument to the circle of radius `√2` about `a`. -/
theorem round_rounding (w : Equator) (a : ℝ) (ha : a = 1 ∨ a = -1) :
    logRadius (w : ℂ) = a * cosArg (w : ℂ) ↔ Complex.normSq ((rounding w : ℂ) - a) = 2 :=
  exists_roundDiffeo.choose_spec.choose_spec.2.2.2.2.1 w a ha

/-- **The round diagram.** -/
abbrev diagram : BalancedDiagram Shell.sutures :=
  reparametrised crossed rounding.symm (PointPath.det_symm_pos rounding det_rounding)

instance : Nonempty diagram.Surface := inferInstanceAs (Nonempty Equator)

/-- The lower circle. -/
abbrev lower : Fin 1 → Set Equator := range ∘ diagram.lower

/-- The upper circle. -/
abbrev upper : Fin 1 → Set Equator := range ∘ diagram.upper

/-- The lower circle has radius `√2` and centre `1`. -/
theorem mem_lower {q : Equator} : q ∈ lower 0 ↔ Complex.normSq ((q : ℂ) - (1 : ℝ)) = 2 := by
  have h := RoundedDisks.mem_lowerSet_iff round_rounding (rounding.symm q)
  rw [rounding.apply_symm_apply] at h
  refine Iff.trans ⟨?_, fun h => ?_⟩ h
  · rintro ⟨t, rfl⟩
    exact ⟨t, (rounding.symm_apply_apply _).symm⟩
  · obtain ⟨t, ht⟩ := h
    exact ⟨t, (congrArg rounding ht).trans (rounding.apply_symm_apply q)⟩

/-- The upper circle has radius `√2` and centre `-1`. -/
theorem mem_upper {q : Equator} :
    q ∈ upper 0 ↔ Complex.normSq ((q : ℂ) - ((-1 : ℝ) : ℂ)) = 2 := by
  have h := RoundedDisks.mem_upperSet_iff round_rounding (rounding.symm q)
  rw [rounding.apply_symm_apply] at h
  refine Iff.trans ⟨?_, fun h => ?_⟩ h
  · rintro ⟨t, rfl⟩
    exact ⟨t, (rounding.symm_apply_apply _).symm⟩
  · obtain ⟨t, ht⟩ := h
    exact ⟨t, (congrArg rounding ht).trans (rounding.apply_symm_apply q)⟩

/-! ### The two disks -/

/-- The embedding of a set of the plane in the first symmetric product. -/
abbrev embedding (s : Bool) := RoundBigons.embedding (Diffeomorph.refl 𝓘(ℝ, ℂ) Equator ∞) s

/-- The embedding carries the real axis to the part of the lower circle in its target. -/
theorem image_realAxis (s : Bool) :
    embedding s '' (((↑) : RoundBigons.planeOpens s → Fin 1 → ℂ) ⁻¹' PlaneModel.realAxisTorus) =
      ((↑) : RoundBigons.targetOpens _ s → SymmetricProductSpace Equator 1) ⁻¹' torus lower := by
  ext x
  obtain ⟨z, rfl⟩ := (embedding s).surjective x
  rw [← (embedding s).coe_toEquiv, (embedding s).toEquiv.injective.mem_set_image, mem_preimage,
    mem_preimage, (embedding s).coe_toEquiv, RoundBigons.coe_embedding, PlaneModel.realAxisTorus,
    PlaneModel.torus_eq, single, PointPath.mk_mem_torus]
  exact (RoundBigons.normSq_map_sub_eq_two_iff z.2.1).symm.trans
    (mem_lower (q := RoundBigons.annulusMap s z)).symm

/-- The embedding carries the punctured unit circle to the part of the upper circle in its target.
-/
theorem image_puncturedCircle (s : Bool) :
    embedding s ''
        (((↑) : RoundBigons.planeOpens s → Fin 1 → ℂ) ⁻¹' PlaneModel.puncturedCircleTorus) =
      ((↑) : RoundBigons.targetOpens _ s → SymmetricProductSpace Equator 1) ⁻¹' torus upper := by
  ext x
  obtain ⟨z, rfl⟩ := (embedding s).surjective x
  rw [← (embedding s).coe_toEquiv, (embedding s).toEquiv.injective.mem_set_image, mem_preimage,
    mem_preimage, (embedding s).coe_toEquiv, RoundBigons.coe_embedding,
    PlaneModel.puncturedCircleTorus, PlaneModel.torus_eq, single, PointPath.mk_mem_torus]
  exact (and_iff_left z.2.2.2).trans ((RoundBigons.normSq_map_add_eq_two_iff z.2.1).symm.trans
    (mem_upper (q := RoundBigons.annulusMap s z)).symm)

/-- The complex structure of the first symmetric product. -/
abbrev complexPath : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace Equator 1) :=
  complexStructurePath (d := 1) (SymmetricProductSpace Equator 1)

/-- The embedding carries multiplication by `i` to the complex structure. -/
theorem intertwines_embedding (s : Bool) : Intertwines (embedding s)
    (FarFloer.Sutured.restrictPath (RoundBigons.planeOpens s) PlaneModel.standardStructure)
    (FarFloer.Sutured.restrictPath (RoundBigons.targetOpens _ s) complexPath) := by
  have h : pullPath (Diffeomorph.refl 𝓘(ℝ, ℂ) Equator ∞) = complexPath :=
    funext fun τ => funext fun x => ContinuousLinearMap.ext fun v =>
      PointPath.pullPath_of_eq _ isOpen_univ (fun _ _ => rfl) τ (mem_univ _) v
  exact h ▸ RoundBigons.intertwines_embedding (Diffeomorph.refl 𝓘(ℝ, ℂ) Equator ∞) s

/-- The disk onto a bigon. -/
def disk (s : Bool) : C(closedBall (0 : ℂ) 1, SymmetricProductSpace Equator 1) :=
  FarFloer.Sutured.embDisk (embedding s) (EmbeddedBigon.disk (RoundedDisks.holds s))

/-- The corner where a disk starts. -/
def start (s : Bool) : ↥(torus lower ∩ torus upper) :=
  FarFloer.Sutured.embPoint (image_realAxis s) (image_puncturedCircle s)
    (EmbeddedBigon.start (RoundedDisks.holds s))

/-- The corner where a disk ends. -/
def finish (s : Bool) : ↥(torus lower ∩ torus upper) :=
  FarFloer.Sutured.embPoint (image_realAxis s) (image_puncturedCircle s)
    (EmbeddedBigon.finish (RoundedDisks.holds s))

/-- Both disks run from `-i` to `i`. -/
theorem corners_eq (s : Bool) : (start s).1 = single ⟨-Complex.I, neg_ne_zero.2 Complex.I_ne_zero⟩ ∧
    (finish s).1 = single ⟨Complex.I, Complex.I_ne_zero⟩ :=
  ⟨(RoundBigons.coe_embedding _ _ _).trans
      (congrArg single (Subtype.ext (RoundBigons.map_neg_one s))),
    (RoundBigons.coe_embedding _ _ _).trans (congrArg single (Subtype.ext (RoundBigons.map_one s)))⟩

/-- The class of a disk. -/
def diskClass (s : Bool) : WhitneyClass (torus lower) (torus upper) (start s).1 (finish s).1 :=
  FarFloer.Sutured.embClass (image_realAxis s) (image_puncturedCircle s)
    (EmbeddedBigon.diskClass (RoundedDisks.holds s))

/-- **The disks are holomorphic** for the complex structure. -/
theorem disk_mem (s : Bool) : disk s ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) complexPath (torus lower)
    (torus upper) (start s).1 (finish s).1 (diskClass s) :=
  EmbeddedBigon.embDisk_mem (RoundedDisks.holds s) (image_realAxis s) (image_puncturedCircle s)
    ComplexStructurePath.isAlmostComplexPath_smul_I (intertwines_embedding s)

/-- **The disks have signs** in every coherent system. -/
theorem exists_hasDiskSign (s : Bool)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace Equator 1))}
    (h : complexPath ∈ 𝒥) (o : CoherentOrientation 𝒥 (torus lower) (torus upper)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ o.HasDiskSign complexPath (diskClass s) {v | IsTranslate (disk s) v}
      ε :=
  EmbeddedBigon.exists_hasDiskSign (RoundedDisks.holds s) (image_realAxis s)
    (image_puncturedCircle s) h ComplexStructurePath.isAlmostComplexPath_smul_I
    (intertwines_embedding s) o

/-! ### The Maslov index -/

/-- A number other than zero as a point of the annulus. -/
def value (z : ℂ) : Equator := if h : z = 0 then ⟨1, one_ne_zero⟩ else ⟨z, h⟩

/-- For `z ≠ 0` the point `value z` of the annulus is `z`. -/
theorem coe_value {z : ℂ} (h : z ≠ 0) : (value z : ℂ) = z := by rw [value, dif_neg h]

/-- Where the denominator of the map onto a bigon is not zero, the denominator of the inverse map at
the image is not zero either. -/
theorem denom_sub_ne_zero {s : Bool} {z : ℂ} (hz : RoundBigons.denom s z ≠ 0) :
    Complex.I * RoundBigons.coeffP s - RoundBigons.coeffQ s * RoundBigons.map s z ≠ 0 := fun h => by
  have e : Complex.I * RoundBigons.coeffP s * RoundBigons.denom s z -
      RoundBigons.coeffQ s * RoundBigons.numer s z = 0 := by
    rw [RoundBigons.map, mul_div_assoc', sub_eq_zero, eq_div_iff hz] at h
    rw [h, sub_self]
  refine mul_ne_zero Complex.I_ne_zero (RoundBigons.det_ne_zero s) ?_
  rw [← e, RoundBigons.numer, RoundBigons.denom]
  ring

/-- Where the denominator and the numerator of the map onto a bigon are not zero, the point `value`
of its image is that image. -/
theorem coe_value_map {s : Bool} {z : ℂ}
    (hz : RoundBigons.denom s z ≠ 0 ∧ RoundBigons.numer s z ≠ 0) :
    (value (RoundBigons.map s z) : ℂ) = RoundBigons.map s z :=
  coe_value (div_ne_zero hz.2 hz.1)

/-- The numerator of the map onto a bigon is analytic. -/
theorem contDiff_numer (s : Bool) : ContDiff ℂ ω (RoundBigons.numer s) :=
  contDiff_const.mul ((contDiff_const.mul contDiff_id).add contDiff_const)

/-- The denominator of the map onto a bigon is analytic. -/
theorem contDiff_denom (s : Bool) : ContDiff ℂ ω (RoundBigons.denom s) :=
  (contDiff_const.mul contDiff_id).add contDiff_const

/-- As a map into the annulus, the map onto a bigon is analytic where its denominator and numerator
are not zero. -/
theorem contMDiffAt_value_map {s : Bool} {z : ℂ}
    (hz : RoundBigons.denom s z ≠ 0 ∧ RoundBigons.numer s z ≠ 0) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun z => value (RoundBigons.map s z)) z := by
  have h1 : ContDiffAt ℂ ω (RoundBigons.map s) z :=
    (contDiff_numer s).contDiffAt.div (contDiff_denom s).contDiffAt hz.1
  have h2 : (fun z => (value (RoundBigons.map s z) : ℂ)) =ᶠ[𝓝 z] RoundBigons.map s := by
    filter_upwards [h1.continuousAt.eventually_ne (div_ne_zero hz.2 hz.1)] with z hz
    exact coe_value hz
  exact contMDiffAt_iff_target.2 ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.2
    (h1.continuousAt.congr h2.symm), h1.contMDiffAt.congr_of_eventuallyEq h2⟩

/-- The plane less two points and the annulus less one, carried to each other by the map onto a
bigon. -/
def chart (s : Bool) : OpenPartialHomeomorph ℂ Equator where
  toFun z := value (RoundBigons.map s z)
  invFun w := RoundBigons.inv s w
  source := {z | RoundBigons.denom s z ≠ 0 ∧ RoundBigons.numer s z ≠ 0}
  target := {w | Complex.I * RoundBigons.coeffP s - RoundBigons.coeffQ s * w ≠ 0}
  map_source' z hz := by
    rw [mem_ofPred_eq, coe_value_map hz]
    exact denom_sub_ne_zero hz.1
  map_target' w hw := by
    have hd : RoundBigons.denom s (RoundBigons.inv s w) ≠ 0 := by
      rw [RoundBigons.denom_inv hw]
      exact div_ne_zero (mul_ne_zero Complex.I_ne_zero (RoundBigons.det_ne_zero s)) hw
    refine ⟨hd, fun hn => w.ne_zero ?_⟩
    rw [← RoundBigons.map_inv hw, RoundBigons.map, hn, zero_div]
  left_inv' z hz := by rw [coe_value_map hz, RoundBigons.inv_map hz.1]
  right_inv' w hw := Subtype.ext (by rw [RoundBigons.map_inv hw, coe_value w.ne_zero])
  open_source := (isOpen_ne_fun (contDiff_denom s).continuous continuous_const).inter
    (isOpen_ne_fun (contDiff_numer s).continuous continuous_const)
  open_target := isOpen_ne_fun (by fun_prop) continuous_const
  continuousOn_toFun z hz := (contMDiffAt_value_map hz).continuousAt.continuousWithinAt
  continuousOn_invFun := ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => hw

/-- The inverse of the chart of a bigon is analytic. -/
theorem contMDiffOn_chart_symm (s : Bool) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (chart s).symm (chart s).target := fun w hw => by
  have h : ContDiffAt ℂ ω (RoundBigons.inv s) (w : ℂ) :=
    (((contDiff_const.mul contDiff_id).sub contDiff_const).contDiffAt).div
      ((contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffAt) hw
  exact (h.contMDiffAt.comp w contMDiff_subtype_val.contMDiffAt).contMDiffWithinAt

/-- Neither the real axis nor the unit circle runs through the points left out. -/
theorem mem_source {s : Bool} {z : ℂ} (hz : z.im = 0 ∨ ‖z‖ = 1) : z ∈ (chart s).source := by
  have hdet : ¬(RoundBigons.numer s z = 0 ∧ RoundBigons.denom s z = 0) := fun ⟨h, h'⟩ => by
    refine RoundBigons.det_ne_zero s ?_
    have h1 : RoundBigons.coeffP s * z + RoundBigons.coeffQ s = 0 :=
      (mul_eq_zero.1 h).resolve_left Complex.I_ne_zero
    have h2 : RoundBigons.coeffQ s * z + RoundBigons.coeffP s = 0 := h'
    linear_combination RoundBigons.coeffP s * h2 - RoundBigons.coeffQ s * h1
  have key : ∀ c : ℂ, Complex.normSq c = 1 →
      Complex.normSq (RoundBigons.numer s z + c * RoundBigons.denom s z) -
        2 * Complex.normSq (RoundBigons.denom s z) = 0 → z ∈ (chart s).source := fun c hc h => by
    refine ⟨fun hd => hdet ⟨?_, hd⟩, fun hn => hdet ⟨hn, ?_⟩⟩
    · rwa [hd, mul_zero, add_zero, map_zero, mul_zero, sub_zero, Complex.normSq_eq_zero] at h
    · rw [hn, zero_add, Complex.normSq_mul, hc, one_mul] at h
      exact Complex.normSq_eq_zero.1 (by linarith)
  rcases hz with hz | hz
  · refine key (-1) (by simp) ?_
    rw [neg_one_mul, ← sub_eq_add_neg, RoundBigons.normSq_numer_sub, hz, mul_zero]
  · refine key 1 (by simp) ?_
    rw [one_mul, RoundBigons.normSq_numer_add, Complex.normSq_eq_norm_sq, hz]
    ring

/-- A disk is the image of the bigon of the plane under the chart. -/
theorem disk_eq_mapPoints (s : Bool) (z : closedBall (0 : ℂ) 1) :
    disk s z = FloerAnalysis.Stab.mapPoints 1 (chart s)
      (FloerTheory.StripExamples.symPlane (PlaneModel.planeDisk bigonDisk z)) := by
  refine Eq.trans ?_ (SymmetricProductSpace.map_mk (chart s) _).symm
  refine congrArg SymmetricProductSpace.mk (funext fun _ => Subtype.ext ?_)
  exact (coe_value_map ⟨(RoundedDisks.holds s z).1, (RoundedDisks.holds s z).2.1⟩).symm

/-- **The disks have Maslov index one.** -/
theorem isMaslovIndex_diskClass (s : Bool) : IsMaslovIndex lower upper (diskClass s) 1 := by
  set Ψ := FloerTheory.StripExamples.symPlane
  have hW := PlaneModel.isWhitneyDisk_planeDisk_bigonDisk
  have h := MaslovTransport.hasMaslovIndex_comp
    (⟨Ψ.toEquiv, Ψ.contMDiff.of_le le_top, Ψ.symm.contMDiff.of_le le_top⟩ :
      (Fin 1 → ℂ) ≃ₘ^1⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯ SymmetricProductSpace ℂ 1)
    ((PlaneModel.hasMaslovIndex_iff_one_of_isWhitneyDisk hW).2 rfl)
  have hsrc : ∀ k, (fun _ => {w | w.im = 0} : Fin 1 → Set ℂ) k ⊆ (chart s).source :=
    fun _ z hz => mem_source (Or.inl hz)
  have hsrc' : ∀ k, (fun _ => {w | ‖w‖ = 1 ∧ w ≠ -Complex.I} : Fin 1 → Set ℂ) k ⊆
      (chart s).source := fun _ z hz => mem_source (Or.inr hz.1)
  obtain ⟨-, hd, hcl, -⟩ := disk_mem s
  have hx : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -Complex.I →
      (start s).1 = FloerAnalysis.Stab.mapPoints 1 (chart s) (Ψ fun _ => -1) := fun z hz => by
    rw [← hd.1 z hz, disk_eq_mapPoints, hW.1 z hz]
  have hy : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = Complex.I →
      (finish s).1 = FloerAnalysis.Stab.mapPoints 1 (chart s) (Ψ fun _ => 1) := fun z hz => by
    rw [← hd.2.1 z hz, disk_eq_mapPoints, hW.2.1 z hz]
  refine ⟨disk s, hd, hcl, ?_⟩
  rw [hx ⟨-Complex.I, by simp⟩ rfl, hy ⟨Complex.I, by simp⟩ rfl]
  refine FloerAnalysis.OneHandle.hasMaslovIndex_mapped (e := chart s)
    (fun z hz => (contMDiffAt_value_map hz).contMDiffWithinAt) (contMDiffOn_chart_symm s)
    (fun z p hp => ?_) (disk_eq_mapPoints s) hsrc hsrc' (fun k z hz => ?_) (fun k z hz => ?_) h
  · obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hp
    exact ⟨(RoundedDisks.holds s z).1, (RoundedDisks.holds s z).2.1⟩
  · rw [Subsingleton.elim k 0, mem_lower]
    have hz' := hsrc 0 hz
    exact (coe_value_map hz').symm ▸ (RoundBigons.normSq_map_sub_eq_two_iff hz'.1).2 hz
  · rw [Subsingleton.elim k 0, mem_upper]
    have hz' := hsrc' 0 hz
    exact (coe_value_map hz').symm ▸ (RoundBigons.normSq_map_add_eq_two_iff hz'.1).2 hz.1

/-! ### Two systems -/

/-- A disk at a point of the closed unit disk. -/
theorem diskExtension_disk (s : Bool) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskExtension (disk s) z = single (chart s (bigonMap z)) := by
  rw [diskExtension, dif_pos hz, disk_eq_mapPoints, ← bigonDisk_apply ⟨z, hz⟩]
  exact SymmetricProductSpace.map_mk (chart s) _

/-- The points of the disk lie in the source of the chart. -/
theorem bigonMap_mem_source (s : Bool) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    bigonMap z ∈ (chart s).source := by
  rw [← bigonDisk_apply ⟨z, hz⟩]
  exact ⟨(RoundedDisks.holds s ⟨z, hz⟩).1, (RoundedDisks.holds s ⟨z, hz⟩).2.1⟩

/-- A disk has multiplicity zero at the points it does not meet. -/
theorem hasMultiplicity_disk_zero {s : Bool} {q : Equator}
    (h : ∀ z ∈ closedBall (0 : ℂ) 1, chart s (bigonMap z) ≠ q) :
    HasMultiplicity SymmetricProductSpace.mk q (disk s) 0 := by
  refine ⟨∅, fun _ => 0, fun z hz => iff_of_false ?_ (by simp), by simp, by simp⟩
  rintro ⟨p, hp, k, rfl⟩
  rw [diskExtension_disk s hz] at hp
  refine h z hz ?_
  have := congrFun (FirstPower.mk_injective hp) k
  exact this.symm

/-- The map onto a bigon has a derivative other than zero. -/
theorem exists_hasDerivAt_map {s : Bool} {z : ℂ} (hz : z ∈ (chart s).source) :
    ∃ a : ℂ, a ≠ 0 ∧ HasDerivAt (RoundBigons.map s) a z := by
  have h1 : DifferentiableAt ℂ (RoundBigons.map s) z :=
    ((contDiff_numer s).differentiable (by simp) z).div
      ((contDiff_denom s).differentiable (by simp) z) hz.1
  have h2 : DifferentiableAt ℂ (RoundBigons.inv s) (RoundBigons.map s z) :=
    DifferentiableAt.div (by fun_prop) (by fun_prop) (denom_sub_ne_zero hz.1)
  refine ⟨_, fun h0 => ?_, h1.hasDerivAt⟩
  have h3 := h2.hasDerivAt.comp z h1.hasDerivAt
  rw [h0, mul_zero] at h3
  refine one_ne_zero ((hasDerivAt_id z).unique (h3.congr_of_eventuallyEq ?_))
  filter_upwards [(chart s).open_source.mem_nhds hz] with w hw
  exact (RoundBigons.inv_map hw.1).symm

/-- A disk has multiplicity one at the points of its open bigon. -/
theorem hasMultiplicity_disk_one (s : Bool) {w : ℂ} (hw : ‖w‖ < 1) (him : 0 < w.im) :
    HasMultiplicity SymmetricProductSpace.mk (chart s w) (disk s) 1 := by
  obtain ⟨z₀, hz₀, rfl⟩ := PlaneModel.exists_bigonMap_eq hw him
  have hz₀' : z₀ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz₀
  have hsrc := fun {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) => bigonMap_mem_source s hz
  refine ⟨{z₀}, fun _ => 1, fun z hz => ?_, fun z hz => ?_, by simp⟩
  · rw [Finset.mem_singleton, diskExtension_disk s hz]
    refine ⟨fun ⟨p, hp, k, hk⟩ => injective_bigonMap ((chart s).injOn (hsrc hz)
      (hsrc (ball_subset_closedBall hz₀')) ?_), fun h => ⟨fun _ => chart s (bigonMap z), rfl, 0, by
        rw [h]⟩⟩
    rw [← hk]
    exact (congrFun (FirstPower.mk_injective hp) k).symm
  · obtain rfl := Finset.mem_singleton.1 hz
    obtain ⟨a, ha, had⟩ := exists_hasDerivAt_map (hsrc (ball_subset_closedBall hz₀'))
    have hb : HasDerivAt bigonMap (deriv bigonMap z) z :=
      (differentiableOn_bigonMap.differentiableAt (isOpen_ball.mem_nhds hz₀')).hasDerivAt
    have hc := (chart s).continuousAt (hsrc (ball_subset_closedBall hz₀'))
    refine ⟨hz₀, fun p hp => ⟨0, ?_, fun k _ => Subsingleton.elim k 0⟩,
      fun z => chart s (bigonMap z),
      (ContinuousLinearMap.toSpanSingleton ℂ (a * deriv bigonMap z)).restrictScalars ℝ, rfl,
      hc.comp hb.continuousAt, ?_, ?_, Or.inl rfl, ?_⟩
    · rw [diskExtension_disk s (ball_subset_closedBall hz₀')] at hp
      exact congrFun (FirstPower.mk_injective hp) 0
    · filter_upwards [isOpen_ball.mem_nhds hz₀'] with z hz
      exact ⟨fun _ => chart s (bigonMap z),
        (diskExtension_disk s (ball_subset_closedBall hz)).symm, 0, rfl⟩
    · refine ((had.comp z hb).hasFDerivAt.restrictScalars ℝ).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hz₀'] with z hz
      exact coe_value_map (hsrc (ball_subset_closedBall hz))
    · rw [Int.cast_one, one_mul, ModelDisk.det_restrictScalars_toSpanSingleton]
      exact Complex.normSq_pos.2 (mul_ne_zero ha (ModelDisk.deriv_bigonMap_ne_zero hz₀))

/-- The distances of the points of a bigon from `1`. -/
theorem normSq_chart_sub {s : Bool} {z : ℂ} (hz : z ∈ (chart s).source) :
    Complex.normSq ((chart s z : ℂ) - (1 : ℝ)) - 2 =
      -16 * √2 * (RoundBigons.side s).re * z.im / Complex.normSq (RoundBigons.denom s z) := by
  have h : (chart s z : ℂ) = RoundBigons.map s z := coe_value_map hz
  rw [h, ← RoundBigons.normSq_numer_sub, RoundBigons.map, Complex.ofReal_one, div_sub_one hz.1,
    Complex.normSq_div, sub_div, mul_div_cancel_right₀ _ (Complex.normSq_pos.2 hz.1).ne']

/-- The distances of the points of a bigon from `-1`. -/
theorem normSq_chart_add {s : Bool} {z : ℂ} (hz : z ∈ (chart s).source) :
    Complex.normSq ((chart s z : ℂ) - ((-1 : ℝ) : ℂ)) - 2 =
      -8 * √2 * (RoundBigons.side s).re * (Complex.normSq z - 1) /
        Complex.normSq (RoundBigons.denom s z) := by
  have h : (chart s z : ℂ) = RoundBigons.map s z := coe_value_map hz
  rw [h, ← RoundBigons.normSq_numer_add, RoundBigons.map, Complex.ofReal_neg, Complex.ofReal_one,
    sub_neg_eq_add, div_add_one hz.1, Complex.normSq_div, sub_div,
    mul_div_cancel_right₀ _ (Complex.normSq_pos.2 hz.1).ne']

/-- The point `i / 2` of the half disk lies in the source of each chart. -/
theorem half_mem_source (s : Bool) : Complex.I / 2 ∈ (chart s).source :=
  RoundBigons.ne_zero_of_mem_halfDisc s (by simp; norm_num) (by simp)

/-- A point of the bigon about `1`. -/
def inner : Equator := chart false (Complex.I / 2)

/-- A point far out. -/
def outer : Equator := ⟨10, show (10 : ℂ) ≠ 0 by norm_num⟩

/-- The point `inner` lies on neither circle. -/
theorem inner_mem_offCurves : inner ∈ FloerAnalysis.offCurves lower upper := by
  have h := half_mem_source false
  have hc : (inner : ℂ) = RoundBigons.map false (Complex.I / 2) := coe_value_map h
  intro hq
  rcases hq with hq | hq <;> obtain ⟨k, hk⟩ := mem_iUnion.1 hq <;> rw [Subsingleton.elim k 0] at hk
  · rw [mem_lower, hc, RoundBigons.normSq_map_sub_eq_two_iff h.1] at hk
    norm_num at hk
  · rw [mem_upper, hc, RoundBigons.normSq_map_add_eq_two_iff h.1] at hk
    norm_num at hk

/-- The point `outer` lies on neither circle. -/
theorem outer_mem_offCurves : outer ∈ FloerAnalysis.offCurves lower upper := by
  intro hq
  rcases hq with hq | hq <;> obtain ⟨k, hk⟩ := mem_iUnion.1 hq <;> rw [Subsingleton.elim k 0] at hk
  · rw [mem_lower, outer] at hk
    norm_num [Complex.normSq_apply] at hk
  · rw [mem_upper, outer] at hk
    norm_num [Complex.normSq_apply] at hk

/-- Where the points of the disks lie. -/
theorem disk_bounds (s : Bool) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    0 ≤ (RoundBigons.side s).re * (2 - Complex.normSq ((chart s (bigonMap z) : ℂ) - (1 : ℝ))) ∧
      0 ≤ (RoundBigons.side s).re *
        (Complex.normSq ((chart s (bigonMap z) : ℂ) - ((-1 : ℝ) : ℂ)) - 2) := by
  obtain ⟨h1, h2, -⟩ := FloerAnalysis.Orientation.bigonMap_mem_upperHalfDisc
    (mem_closedBall_zero_iff.1 hz)
  have hs := bigonMap_mem_source s hz
  have hsq : (RoundBigons.side s).re * (RoundBigons.side s).re = 1 := by
    cases s <;> simp [RoundBigons.side]
  have hD := (Complex.normSq_pos.2 hs.1)
  have hn : Complex.normSq (bigonMap z) ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) h1
  have h3 := normSq_chart_sub hs
  have h4 := normSq_chart_add hs
  constructor
  · have e : (RoundBigons.side s).re *
        (2 - Complex.normSq ((chart s (bigonMap z) : ℂ) - (1 : ℝ))) =
        16 * √2 * (bigonMap z).im / Complex.normSq (RoundBigons.denom s (bigonMap z)) := by
      rw [← neg_sub, h3]
      linear_combination (16 * √2 * (bigonMap z).im /
        Complex.normSq (RoundBigons.denom s (bigonMap z))) * hsq
    rw [e]
    positivity
  · rw [h4]
    have e : (RoundBigons.side s).re * (-8 * √2 * (RoundBigons.side s).re *
        (Complex.normSq (bigonMap z) - 1) /
          Complex.normSq (RoundBigons.denom s (bigonMap z))) =
        8 * √2 * (1 - Complex.normSq (bigonMap z)) /
          Complex.normSq (RoundBigons.denom s (bigonMap z)) := by
      linear_combination (8 * √2 * (1 - Complex.normSq (bigonMap z)) /
        Complex.normSq (RoundBigons.denom s (bigonMap z))) * hsq
    rw [e]
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hn)) hD.le

/-- The disks do not reach the point far out. -/
theorem chart_bigonMap_ne_outer (s : Bool) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    chart s (bigonMap z) ≠ outer := fun h => by
  obtain ⟨h1, h2⟩ := disk_bounds s hz
  rw [h] at h1 h2
  cases s
  · norm_num [RoundBigons.side, outer, Complex.normSq_apply] at h1
  · norm_num [RoundBigons.side, outer, Complex.normSq_apply] at h2

/-- The disk about `-1` does not reach the point of the bigon about `1`. -/
theorem chart_bigonMap_ne_inner {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    chart true (bigonMap z) ≠ inner := fun h => by
  obtain ⟨h1, -⟩ := disk_bounds true hz
  have h2 := normSq_chart_sub (half_mem_source false)
  have hD := Complex.normSq_pos.2 (half_mem_source false).1
  rw [h] at h1
  have h3 : Complex.normSq ((inner : ℂ) - (1 : ℝ)) - 2 < 0 := by
    rw [inner, h2]
    refine div_neg_of_neg_of_pos ?_ hD
    have : 0 < √2 := by positivity
    simp [RoundBigons.side]
  simp only [RoundBigons.side, if_true, Complex.neg_re, Complex.one_re] at h1
  linarith

/-- The domains of the disks at the two points. -/
theorem parity_diskClass (s : Bool) :
    FloerTheory.PointTwist.parity inner outer (diskClass s) = if s then 1 else -1 := by
  obtain ⟨f, hf⟩ := FloerAnalysis.exists_isDomain (diskClass s)
  obtain ⟨-, hd, hcl, -⟩ := disk_mem s
  have h0 : f outer = 0 := ((hf _ outer_mem_offCurves 0).1 ⟨disk s, hd, hcl,
    hasMultiplicity_disk_zero fun z hz => chart_bigonMap_ne_outer s hz⟩).symm
  have h1 : f inner = if s then 0 else 1 := by
    refine ((hf _ inner_mem_offCurves _).1 ⟨disk s, hd, hcl, ?_⟩).symm
    cases s
    · exact hasMultiplicity_disk_one false (by simp; norm_num) (by simp)
    · exact hasMultiplicity_disk_zero fun z hz => chart_bigonMap_ne_inner hz
  rw [FloerTheory.PointTwist.parity_eq inner_mem_offCurves outer_mem_offCurves hf, h0, h1]
  cases s <;> simp

/-- The complex structure is a path of every choice of data. -/
theorem complexPath_mem_paths
    (T : SurfaceFloerData (range ∘ diagram.lower) (range ∘ diagram.upper)) :
    complexPath ∈ T.paths := by
  obtain ⟨F, ⟨⟨hfin, hdis, hV, hdiag, hB, htor, hg⟩, -⟩⟩ := T.exists_isNearlySymmetric
  have hI := ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdiag T.metric
  exact ⟨⟨hI, fun _ _ => ⟨⟨hfin, hdis, hV, hdiag, hB, htor, hg⟩, hI⟩⟩, fun _ => rfl⟩

/-- **A second system**: every system has another, which gives only one of the two disks the
opposite sign. -/
theorem exists_twisted {T : SurfaceFloerData (range ∘ diagram.lower) (range ∘ diagram.upper)}
    (or : T.Orientations) : ∃ or' : T.Orientations, ∀ s ε,
      or.HasDiskSign (x := start s) (y := finish s) complexPath (diskClass s)
        {v | IsTranslate (disk s) v} ε →
      or'.HasDiskSign (x := start s) (y := finish s) complexPath (diskClass s)
        {v | IsTranslate (disk s) v} (if s then ε else -ε) := by
  have : PreconnectedSpace diagram.Surface := Subtype.preconnectedSpace
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ)).isPreconnected
  have : T2Space diagram.SymProduct := inferInstanceAs (T2Space (SymmetricProductSpace Equator 1))
  refine ⟨FloerTheory.PointTwist.twist diagram.isCurveFamily_lower diagram.isCurveFamily_upper
    diagram.transverse inner_mem_offCurves outer_mem_offCurves or, fun s ε h => ?_⟩
  have e : (if s then ε else -ε) =
      (FloerTheory.PointTwist.parity inner outer (diskClass s) : ℤ) * ε := by
    rw [parity_diskClass]
    cases s <;> simp
  exact e ▸ FloerTheory.PointTwist.hasDiskSign_twist diagram.isCurveFamily_lower
    diagram.isCurveFamily_upper diagram.transverse inner_mem_offCurves outer_mem_offCurves h

/-! ### The half turn -/

/-- The half turn `w ↦ -1 / w` of the annulus. -/
def turn (w : Equator) : Equator := ⟨-(w : ℂ)⁻¹, neg_ne_zero.2 (inv_ne_zero w.ne_zero)⟩

/-- The half turn is its own inverse. -/
theorem turn_turn (w : Equator) : turn (turn w) = w := Subtype.ext (by simp [turn])

/-- The half turn is analytic. -/
theorem contMDiff_turn : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω turn := fun w => by
  have h : ContDiffAt ℂ ω (fun z : ℂ => -z⁻¹) w := (contDiffAt_id.inv w.ne_zero).neg
  have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun w : Equator => -(w : ℂ)⁻¹) w :=
    h.contMDiffAt.comp w contMDiff_subtype_val.contMDiffAt
  exact contMDiffAt_iff_target.2 ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.2 h1.continuousAt,
    h1⟩

/-- The half turn is a biholomorphism. -/
theorem isLocalDiffeomorph_turn : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω turn :=
  (⟨⟨turn, turn, turn_turn, turn_turn⟩, contMDiff_turn, contMDiff_turn⟩ :
    Equator ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Equator).isLocalDiffeomorph

/-- The distance of the image of a point from a real number. -/
theorem normSq_turn_sub (w : Equator) (a : ℝ) :
    Complex.normSq ((turn w : ℂ) - a) * Complex.normSq w = Complex.normSq (a * w + 1) := by
  rw [← Complex.normSq_mul, ← Complex.normSq_neg]
  congr 1
  simp only [turn]
  field_simp [w.ne_zero]
  ring

/-- The half turn maps the lower circle, and no other point, to the lower circle. -/
theorem turn_mem_lower {w : Equator} : turn w ∈ lower 0 ↔ w ∈ lower 0 := by
  have h := normSq_turn_sub w 1
  have hw := Complex.normSq_pos.2 w.ne_zero
  rw [mem_lower, mem_lower]
  simp only [Complex.normSq_apply, Complex.ofReal_one, one_mul, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, sub_zero, add_zero] at h hw ⊢
  constructor <;> intro h'
  · rw [h'] at h
    linarith
  · exact mul_right_cancel₀ hw.ne' (by linarith)

/-- The half turn maps the upper circle, and no other point, to the upper circle. -/
theorem turn_mem_upper {w : Equator} : turn w ∈ upper 0 ↔ w ∈ upper 0 := by
  have h := normSq_turn_sub w (-1)
  have hw := Complex.normSq_pos.2 w.ne_zero
  rw [mem_upper, mem_upper]
  simp only [Complex.normSq_apply, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, sub_zero, add_zero, neg_zero] at h hw ⊢
  constructor <;> intro h'
  · rw [h'] at h
    linarith
  · exact mul_right_cancel₀ hw.ne' (by linarith)

/-- It exchanges the two disks. -/
theorem disk_not (s : Bool) (z : closedBall (0 : ℂ) 1) :
    disk (!s) z = SymmetricProductSpace.map turn (disk s z) := by
  have e : ∀ (s : Bool) (ζ : ℂ),
      RoundBigons.numer (!s) ζ = Complex.I * RoundBigons.denom s ζ := fun s ζ => by
    cases s <;> simp [RoundBigons.numer, RoundBigons.denom, RoundBigons.coeffP,
      RoundBigons.coeffQ, RoundBigons.side] <;> ring
  have e' : ∀ ζ : ℂ, RoundBigons.denom (!s) ζ = -Complex.I * RoundBigons.numer s ζ := fun ζ => by
    rw [← Bool.not_not s, e (!s), ← mul_assoc, Bool.not_not]
    simp
  refine Eq.trans ?_ (SymmetricProductSpace.map_mk turn _).symm
  refine congrArg SymmetricProductSpace.mk (funext fun _ => Subtype.ext ?_)
  show RoundBigons.map (!s) _ = -(RoundBigons.map s _)⁻¹
  rw [RoundBigons.map, RoundBigons.map, e, e', neg_mul, div_neg,
    mul_div_mul_left _ _ Complex.I_ne_zero, inv_div]
  rfl

end FurtherNotions.RoundDiagram

end
