import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Examples
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Sphere
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The disc with two holes as a surface of type `(0, 3)`

The closed disc of radius `3` minus the open discs of radius `1/2` about `±1` is a surface of
genus zero with three boundary circles: it is homotopy equivalent to the plane without `±1`,
whose first homology is computed by a Mayer–Vietoris cover.
-/

noncomputable section

open Set Metric Topology Filter

namespace Canon.TwoHoledDisc

/-- The disc of radius `3` without the open discs of radius `1/2` about `±1`. -/
def carrier : Set ℂ := {z | ‖z‖ ≤ 3 ∧ 1 / 2 ≤ ‖z - 1‖ ∧ 1 / 2 ≤ ‖z + 1‖}

/-- The centres of the three boundary circles. -/
def centre : Fin 3 → ℂ := ![0, 1, -1]

/-- The radii of the three boundary circles. -/
def radius : Fin 3 → ℝ := ![3, 1 / 2, 1 / 2]

/-- The side of each boundary circle on which the surface lies. -/
def side : Fin 3 → ℝ := ![-1, 1, 1]

/-- The open piece of the plane in which the surface is cut out by one circle alone. -/
def window : Fin 3 → Set ℂ :=
  ![{z | 1 / 2 < ‖z - 1‖ ∧ 1 / 2 < ‖z + 1‖}, {z | ‖z‖ < 3 ∧ 1 / 2 < ‖z + 1‖},
    {z | ‖z‖ < 3 ∧ 1 / 2 < ‖z - 1‖}]

theorem radius_pos (i : Fin 3) : 0 < radius i := by
  fin_cases i <;> norm_num [radius]

theorem isOpen_window (i : Fin 3) : IsOpen (window i) := by
  have h1 : Continuous fun z : ℂ ↦ ‖z - 1‖ := by fun_prop
  have h2 : Continuous fun z : ℂ ↦ ‖z + 1‖ := by fun_prop
  fin_cases i
  · exact (isOpen_lt continuous_const h1).inter (isOpen_lt continuous_const h2)
  · exact (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const h2)
  · exact (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const h1)

theorem mem_carrier_iff_of_mem_window {i : Fin 3} {z : ℂ} (hz : z ∈ window i) :
    z ∈ carrier ↔ 0 ≤ side i * (‖z - centre i‖ - radius i) := by
  fin_cases i <;> simp [window, carrier, side, centre, radius] at hz ⊢
  · exact fun _ ↦ ⟨hz.1.le, hz.2.le⟩
  · exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨hz.1.le, h, hz.2.le⟩⟩
  · exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hz.1.le, hz.2.le, h⟩⟩

theorem mem_window_of_mem_circle {i : Fin 3} {z : ℂ} (hz : ‖z - centre i‖ = radius i) :
    z ∈ window i := by
  have h1 := norm_le_norm_add_norm_sub (1 : ℂ) z
  have h2 := norm_sub_norm_le z (1 : ℂ)
  have h3 := norm_sub_norm_le z (-1 : ℂ)
  have h4 : ‖(2 : ℂ)‖ ≤ ‖z + 1‖ + ‖z - 1‖ := by
    simpa using norm_sub_le (z + 1) (z - 1) |>.trans_eq' (by norm_num)
  have h5 : ‖z‖ ≤ ‖z - 1‖ + 1 := by simpa using norm_add_le (z - 1) (1 : ℂ)
  have h6 : ‖z‖ ≤ ‖z + 1‖ + 1 := by simpa using norm_add_le (z + 1) (-1 : ℂ)
  norm_num at h4
  fin_cases i <;> simp [window, centre, radius] at hz ⊢ <;> constructor <;> linarith

/-- The surface as a space. -/
abbrev Space : Type := ↥carrier

theorem isCompact_carrier : IsCompact carrier := by
  have h : Continuous fun z : ℂ ↦ ‖z - 1‖ := by fun_prop
  have h' : Continuous fun z : ℂ ↦ ‖z + 1‖ := by fun_prop
  exact (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset
    ((isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const h).inter (isClosed_le continuous_const h')))
    fun z hz ↦ mem_closedBall_zero_iff.2 hz.1

instance : CompactSpace Space := isCompact_iff_compactSpace.1 isCompact_carrier

/-- The open part of the surface. -/
def inner : Set ℂ := {z | ‖z‖ < 3 ∧ 1 / 2 < ‖z - 1‖ ∧ 1 / 2 < ‖z + 1‖}

theorem exists_interior_chart : ∃ e : OpenPartialHomeomorph Space (EuclideanSpace ℝ (Fin 2)),
    e.source = {z : Space | (z : ℂ) ∈ inner} := by
  have h : Continuous fun z : ℂ ↦ ‖z - 1‖ := by fun_prop
  have h' : Continuous fun z : ℂ ↦ ‖z + 1‖ := by fun_prop
  have hopen : IsOpen inner := (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt continuous_const h).inter (isOpen_lt continuous_const h'))
  let U : TopologicalSpace.Opens Space :=
    ⟨{z : Space | (z : ℂ) ∈ inner}, hopen.preimage continuous_subtype_val⟩
  have hne : Nonempty U := ⟨⟨⟨0, by norm_num [carrier]⟩, by norm_num [U, inner]⟩⟩
  let j : U → EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph ∘ fun z : U ↦ ((z : Space) : ℂ)
  have hj : IsOpenEmbedding j := by
    refine Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding.comp
      ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    convert hopen using 1
    ext z
    exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.2,
      fun hz ↦ ⟨⟨⟨z, hz.1.le, hz.2.1.le, hz.2.2.le⟩, hz⟩, rfl⟩⟩
  exact ⟨(U.openPartialHomeomorphSubtypeCoe hne).symm.trans (hj.toOpenPartialHomeomorph j),
    by simp [U]⟩

/-- Logarithmic polar coordinates about `c`, normalised at `p`. -/
def polarLog (c p z : ℂ) : ℂ := Complex.log ((z - c) / (p - c))

theorem re_polarLog {c p z : ℂ} (hp : p ≠ c) (hz : z ≠ c) :
    (polarLog c p z).re = Real.log (‖z - c‖) - Real.log (‖p - c‖) := by
  rw [polarLog, Complex.log_re, norm_div,
    Real.log_div (norm_ne_zero_iff.2 (sub_ne_zero.2 hz)) (norm_ne_zero_iff.2 (sub_ne_zero.2 hp))]

theorem exists_boundary_chart (i : Fin 3) (p : Space)
    (hp : ‖(p : ℂ) - centre i‖ = radius i) :
    ∃ e : OpenPartialHomeomorph Space (EuclideanHalfSpace 2),
      p ∈ e.source ∧ (e p).val 0 = 0 := by
  have hd : (p : ℂ) - centre i ≠ 0 := norm_ne_zero_iff.1 (hp ▸ (radius_pos i).ne')
  have hpc : (p : ℂ) ≠ centre i := sub_ne_zero.1 hd
  have hs : side i * side i = 1 := by fin_cases i <;> norm_num [side]
  let G : EuclideanHalfSpace 2 → ℂ := fun v ↦
    centre i + ((p : ℂ) - centre i) * Complex.exp ((side i * v.1 0 : ℝ) + (v.1 1 : ℝ) * Complex.I)
  have hG : Continuous G := by fun_prop
  have hGn : ∀ v, ‖G v - centre i‖ = radius i * Real.exp (side i * v.1 0) := fun v ↦ by
    simp [G, hp, Complex.norm_exp]
  have hFG : ∀ v, -Real.pi < v.1 1 → v.1 1 < Real.pi →
      polarLog (centre i) p (G v) = (side i * v.1 0 : ℝ) + (v.1 1 : ℝ) * Complex.I := by
    intro v h1 h2
    simp only [polarLog, G, add_sub_cancel_left]
    rw [mul_div_cancel_left₀ _ hd, Complex.log_exp (by simpa using h1) (by simpa using h2.le)]
  have hmem : ∀ v, G v ∈ window i → G v ∈ carrier := fun v hw ↦ by
    rw [mem_carrier_iff_of_mem_window hw, hGn]
    have hv : 0 ≤ v.1 0 := v.2
    have hr := radius_pos i
    fin_cases i <;> simp [side] at hr ⊢ <;> nlinarith [Real.one_le_exp hv,
      Real.exp_le_one_iff.2 (neg_nonpos.2 hv)]
  classical
  refine ⟨
    { toFun := fun z ↦ Annulus.halfPoint (side i * (polarLog (centre i) p z).re)
        (polarLog (centre i) p z).im
      invFun := fun v ↦ if h : G v ∈ carrier then ⟨G v, h⟩ else p
      source := {z | (z : ℂ) ∈ window i ∧ ((z : ℂ) - centre i) / (p - centre i) ∈ Complex.slitPlane}
      target := {v | G v ∈ window i ∧ -Real.pi < v.1 1 ∧ v.1 1 < Real.pi}
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := ?_
      open_target := ?_
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }, ⟨mem_window_of_mem_circle hp, by simp [div_self hd]⟩, ?_⟩
  · rintro z ⟨hw, hsl⟩
    have hz : (z : ℂ) - centre i ≠ 0 := fun h ↦ Complex.slitPlane_ne_zero hsl (by simp [h])
    have h0 : 0 ≤ side i * (polarLog (centre i) p z).re := by
      rw [re_polarLog hpc (sub_ne_zero.1 hz), hp]
      have h1 := (mem_carrier_iff_of_mem_window hw).1 z.2
      have hr := radius_pos i
      have hn : 0 < ‖(z : ℂ) - centre i‖ := norm_pos_iff.2 hz
      fin_cases i <;> simp [side] at h1 hr ⊢
      · exact Real.log_le_log hn h1
      all_goals exact Real.log_le_log hr h1
    have hGz : G (Annulus.halfPoint (side i * (polarLog (centre i) p z).re)
        (polarLog (centre i) p z).im) = z := by
      simp only [G, Annulus.halfPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, max_eq_left h0]
      rw [← mul_assoc, hs, one_mul, Complex.re_add_im, polarLog,
        Complex.exp_log (div_ne_zero hz hd), mul_div_cancel₀ _ hd, add_sub_cancel]
    refine ⟨by rw [hGz]; exact hw, ?_, ?_⟩
    · simp [Annulus.halfPoint, polarLog, Complex.log_im, Complex.neg_pi_lt_arg]
    · simpa [Annulus.halfPoint, polarLog, Complex.log_im] using
        lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hsl)
  · rintro v ⟨hw, h1, h2⟩
    simp only [mem_ofPred_eq, dif_pos (hmem v hw)]
    refine ⟨hw, Complex.mem_slitPlane_iff_arg.2 ⟨?_, by simp [G, hd]⟩⟩
    simp only [G, add_sub_cancel_left]
    rw [mul_div_cancel_left₀ _ hd, ← Complex.log_im,
      Complex.log_exp (by simpa using h1) (by simpa using h2.le)]
    simp [h2.ne]
  · rintro z ⟨hw, hsl⟩
    have hz : (z : ℂ) - centre i ≠ 0 := fun h ↦ Complex.slitPlane_ne_zero hsl (by simp [h])
    have h0 : 0 ≤ side i * (polarLog (centre i) p z).re := by
      rw [re_polarLog hpc (sub_ne_zero.1 hz), hp]
      have h1 := (mem_carrier_iff_of_mem_window hw).1 z.2
      have hr := radius_pos i
      have hn : 0 < ‖(z : ℂ) - centre i‖ := norm_pos_iff.2 hz
      fin_cases i <;> simp [side] at h1 hr ⊢
      · exact Real.log_le_log hn h1
      all_goals exact Real.log_le_log hr h1
    have hGz : G (Annulus.halfPoint (side i * (polarLog (centre i) p z).re)
        (polarLog (centre i) p z).im) = z := by
      simp only [G, Annulus.halfPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, max_eq_left h0]
      rw [← mul_assoc, hs, one_mul, Complex.re_add_im, polarLog,
        Complex.exp_log (div_ne_zero hz hd), mul_div_cancel₀ _ hd, add_sub_cancel]
    simp only [hGz, Subtype.coe_eta, dif_pos z.2]
  · rintro v ⟨hw, h1, h2⟩
    simp only [dif_pos (hmem v hw)]
    rw [hFG v h1 h2]
    refine Subtype.ext ?_
    ext j
    fin_cases j
    · simp [Annulus.halfPoint, ← mul_assoc, hs, v.2]
    · simp [Annulus.halfPoint]
  · have hL : ContinuousOn (fun z : Space ↦ polarLog (centre i) p z)
        {z : Space | ((z : ℂ) - centre i) / (p - centre i) ∈ Complex.slitPlane} :=
      ContinuousOn.clog (by fun_prop) fun z hz ↦ hz
    have hF : Continuous fun q : ℂ ↦ Annulus.halfPoint (side i * q.re) q.im := by
      unfold Annulus.halfPoint
      fun_prop
    exact hF.comp_continuousOn (hL.mono fun z hz ↦ hz.2)
  · refine IsInducing.subtypeVal.continuousOn_iff.2 (hG.continuousOn.congr fun v hv ↦ ?_)
    simp [dif_pos (hmem v hv.1)]
  · exact ((isOpen_window i).preimage continuous_subtype_val).inter
      (Complex.isOpen_slitPlane.preimage
        (f := fun z : Space ↦ ((z : ℂ) - centre i) / (p - centre i)) (by fun_prop))
  · have h1 : Continuous fun v : EuclideanHalfSpace 2 ↦ v.1 1 := by fun_prop
    exact ((isOpen_window i).preimage hG).inter
      ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const))
  · show (Annulus.halfPoint _ _).val 0 = 0
    simp [Annulus.halfPoint, polarLog, div_self hd]

/-- The boundary circles. -/
def onCircles (z : ℂ) : Prop := ∃ i, ‖z - centre i‖ = radius i

theorem mem_inner_of_not_onCircles {z : Space} (h : ¬ onCircles (z : ℂ)) : (z : ℂ) ∈ inner := by
  simp only [onCircles, not_exists] at h
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp [centre, radius] at h0 h1 h2
  exact ⟨lt_of_le_of_ne z.2.1 h0,
    lt_of_le_of_ne (by simpa using z.2.2.1) (by simpa using Ne.symm h1),
    lt_of_le_of_ne (by simpa using z.2.2.2) (by simpa using Ne.symm h2)⟩

theorem manifold : IsTopologicalManifoldWithBoundary 2 Space := by
  obtain ⟨e, he⟩ := exists_interior_chart
  refine ⟨inferInstance, inferInstance, fun z ↦ ?_⟩
  by_cases h : onCircles (z : ℂ)
  · obtain ⟨i, hi⟩ := h
    exact (exists_boundary_chart i z hi).imp fun _ h ↦ h.1
  · exact exists_halfSpace_chart_of_mem_manifoldInterior ⟨e, he ▸ mem_inner_of_not_onCircles h⟩

theorem mem_boundary_iff (z : Space) : z ∈ manifoldBoundary 2 Space ↔ onCircles (z : ℂ) := by
  obtain ⟨e, he⟩ := exists_interior_chart
  refine ⟨fun hz ↦ ?_, fun ⟨i, hi⟩ ↦
    manifold.mem_manifoldBoundary_iff.2 (exists_boundary_chart i z hi)⟩
  by_contra h
  exact hz ⟨e, he ▸ mem_inner_of_not_onCircles h⟩

theorem isOrientableManifold : IsOrientableManifold 2 Space := by
  obtain ⟨e, he⟩ := exists_interior_chart
  refine isOrientableManifold_of_interior_chart manifold e fun z hz ↦ ?_
  rw [he]
  exact mem_inner_of_not_onCircles fun h ↦ (mem_boundary_iff z).2 h hz

theorem nonempty_boundaryComponents_equiv :
    Nonempty (ConnectedComponents (manifoldBoundary 2 Space) ≃ Fin 3) := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  let q : Circle × Fin 3 → ℂ := fun a ↦ centre a.2 + radius a.2 * (a.1 : ℂ)
  have hqn : ∀ a, ‖q a - centre a.2‖ = radius a.2 := fun a ↦ by
    simp [q, abs_of_pos (radius_pos a.2), Circle.norm_coe]
  have hqm : ∀ a, q a ∈ carrier := fun a ↦ by
    rw [mem_carrier_iff_of_mem_window (mem_window_of_mem_circle (hqn a)), hqn]
    simp
  let c : Circle × Fin 3 → manifoldBoundary 2 Space := fun a ↦
    ⟨⟨q a, hqm a⟩, (mem_boundary_iff _).2 ⟨a.2, hqn a⟩⟩
  have hqc : Continuous q :=
    ((continuous_of_discreteTopology (f := centre)).comp continuous_snd).add
      ((Complex.continuous_ofReal.comp ((continuous_of_discreteTopology (f := radius)).comp
        continuous_snd)).mul (continuous_subtype_val.comp continuous_fst))
  have hc : Continuous c := (hqc.subtype_mk _).subtype_mk _
  have hb : Function.Bijective c := by
    refine ⟨fun a b h ↦ ?_, fun z ↦ ?_⟩
    · have h' : q a = q b := congrArg (fun z : manifoldBoundary 2 Space ↦ ((z : Space) : ℂ)) h
      have hi : a.2 = b.2 := by
        by_contra hne
        have ha := hqn a
        have hw := mem_window_of_mem_circle (hqn b)
        rw [← h'] at hw
        obtain ⟨u, i⟩ := a
        obtain ⟨v, j⟩ := b
        fin_cases i <;> fin_cases j <;> simp_all [window, centre, radius]
      refine Prod.ext (Subtype.ext ?_) hi
      simpa [q, hi, (radius_pos b.2).ne'] using h'
    · obtain ⟨i, hi⟩ := (mem_boundary_iff z.1).1 z.2
      refine ⟨(⟨((z : Space) - centre i) / (radius i : ℂ), mem_sphere_zero_iff_norm.2 ?_⟩, i),
        Subtype.ext (Subtype.ext ?_)⟩
      · simp [hi, abs_of_pos (radius_pos i), (radius_pos i).ne']
      · show centre i + (radius i : ℂ) * (((z : Space) - centre i) / (radius i : ℂ)) = _
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (radius_pos i).ne'), add_sub_cancel]
  let H : Circle × Fin 3 ≃ₜ manifoldBoundary 2 Space :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective c hb) hc
  refine nonempty_connectedComponents_equiv (f := fun p ↦ (H.symm p).2) (by fun_prop)
    (fun b ↦ ⟨H (1, b), by simp⟩) fun b ↦ ?_
  have : (fun p ↦ (H.symm p).2) ⁻¹' {b} = range fun z : Circle ↦ H (z, b) := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, mem_range]
    exact ⟨fun h ↦ ⟨(H.symm p).1, by rw [← h]; exact H.apply_symm_apply p⟩,
      fun ⟨z, hz⟩ ↦ by rw [← hz, H.symm_apply_apply]⟩
  rw [this]
  exact isPreconnected_range (by fun_prop)

/-- The plane without `±1`. -/
abbrev Punctured : Type := ↥({1, -1}ᶜ : Set ℂ)

theorem norm_add_one_ge {z : ℂ} (h : ‖z - 1‖ ≤ 1 / 2) : 3 / 2 ≤ ‖z + 1‖ ∧ ‖z‖ ≤ 3 / 2 := by
  have h1 : ‖(2 : ℂ)‖ ≤ ‖z + 1‖ + ‖z - 1‖ :=
    (norm_sub_le (z + 1) (z - 1)).trans_eq' (by norm_num)
  have h2 : ‖z‖ ≤ ‖z - 1‖ + 1 := by simpa using norm_add_le (z - 1) (1 : ℂ)
  norm_num at h1
  exact ⟨by linarith, by linarith⟩

theorem norm_sub_one_ge {z : ℂ} (h : ‖z + 1‖ ≤ 1 / 2) : 3 / 2 ≤ ‖z - 1‖ ∧ ‖z‖ ≤ 3 / 2 := by
  have := norm_add_one_ge (z := -z) (by rwa [← norm_neg, neg_sub, sub_neg_eq_add, add_comm])
  rwa [← norm_neg (-z + 1), neg_add, neg_neg, norm_neg, ← sub_eq_add_neg] at this

/-- The vector that pushes `z` radially away from `c` to distance at least `1/2`. -/
def push (c z : ℂ) : ℂ := (max 0 (1 / 2 - ‖z - c‖) / ‖z - c‖) • (z - c)

theorem push_eq_zero {c z : ℂ} (h : 1 / 2 ≤ ‖z - c‖) : push c z = 0 := by
  rw [push, max_eq_left (by linarith), zero_div, zero_smul]

theorem add_push {c z : ℂ} (h : ‖z - c‖ ≤ 1 / 2) (hc : z ≠ c) :
    z + push c z = c + ((1 / 2) / ‖z - c‖) • (z - c) := by
  rw [push, max_eq_right (by linarith), sub_div,
    div_self (norm_ne_zero_iff.2 (sub_ne_zero.2 hc)), sub_smul, one_smul]
  abel

/-- The radial retraction of the plane onto the disc of radius `3`. -/
def shrink (z : ℂ) : ℂ := (3 / max 3 ‖z‖) • z

/-- The retraction of the punctured plane onto the surface, in the plane. -/
def retractPlane (z : ℂ) : ℂ := shrink (z + push 1 z + push (-1) z)

/-- The retraction moves a point radially: away from a near puncture or towards the origin. -/
theorem retractPlane_spec (z : Punctured) :
    retractPlane z ∈ carrier ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • (z : ℂ) + t • retractPlane z ≠ 1 ∧
        (1 - t) • (z : ℂ) + t • retractPlane z ≠ -1 := by
  obtain ⟨z, hz⟩ := z
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
  have hn1 : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hz.1)
  have hn2 : 0 < ‖z + 1‖ := norm_pos_iff.2 fun h ↦ hz.2 (eq_neg_of_add_eq_zero_left h)
  have hid : ∀ w : ℂ, ‖w‖ ≤ 3 → shrink w = w := fun w hw ↦ by simp [shrink, max_eq_left hw]
  by_cases h1 : ‖z - 1‖ < 1 / 2
  · obtain ⟨hb, -⟩ := norm_add_one_ge h1.le
    have hp : push (-1) z = 0 := push_eq_zero (by rw [sub_neg_eq_add]; linarith)
    have hp' : z + push 1 z = 1 + ((1 / 2) / ‖z - 1‖) • (z - 1) := add_push h1.le hz.1
    set w := z + push 1 z with hw
    have hwn : ‖w - 1‖ = 1 / 2 := by
      rw [hp', add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hn1.ne']
    obtain ⟨hwb, hwn3⟩ := norm_add_one_ge hwn.le
    have hr : retractPlane z = w := by rw [retractPlane, hp, add_zero, hid _ (by linarith)]
    refine ⟨hr ▸ ⟨by linarith, hwn.ge, by linarith⟩, fun t ht ↦ ?_⟩
    have heq : (1 - t) • z + t • w - 1 = ((1 - t) + t * ((1 / 2) / ‖z - 1‖)) • (z - 1) := by
      rw [hp', smul_add, add_smul, smul_smul, smul_sub (1 - t) z (1 : ℂ), sub_smul 1 t (1 : ℂ),
        one_smul]
      abel
    have hpos : 0 < (1 - t) + t * ((1 / 2) / ‖z - 1‖) := by
      have : 1 ≤ (1 / 2) / ‖z - 1‖ := (one_le_div hn1).2 h1.le
      nlinarith [ht.1, ht.2]
    rw [hr]
    refine ⟨fun h ↦ smul_ne_zero hpos.ne' (sub_ne_zero.2 hz.1) (heq ▸ sub_eq_zero.2 h), fun h ↦ ?_⟩
    have hle : ‖(1 - t) • z + t • w - 1‖ ≤ 1 / 2 :=
      mem_closedBall_iff_norm.1 (convex_closedBall (1 : ℂ) (1 / 2) (mem_closedBall_iff_norm.2 h1.le)
        (mem_closedBall_iff_norm.2 hwn.le) (by linarith [ht.2]) ht.1 (by ring))
    rw [h] at hle
    norm_num at hle
  by_cases h2 : ‖z + 1‖ < 1 / 2
  · obtain ⟨hb, -⟩ := norm_sub_one_ge h2.le
    have hp : push 1 z = 0 := push_eq_zero (by linarith)
    have hp' : z + push (-1) z = -1 + ((1 / 2) / ‖z + 1‖) • (z + 1) := by
      simpa only [sub_neg_eq_add] using
        add_push (c := -1) (by rw [sub_neg_eq_add]; exact h2.le) hz.2
    set w := z + push (-1) z with hw
    have hwn : ‖w + 1‖ = 1 / 2 := by
      rw [hp', neg_add_cancel_comm, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hn2.ne']
    obtain ⟨hwb, hwn3⟩ := norm_sub_one_ge hwn.le
    have hr : retractPlane z = w := by rw [retractPlane, hp, add_zero, hid _ (by linarith)]
    refine ⟨hr ▸ ⟨by linarith, by linarith, hwn.ge⟩, fun t ht ↦ ?_⟩
    have heq : (1 - t) • z + t • w + 1 = ((1 - t) + t * ((1 / 2) / ‖z + 1‖)) • (z + 1) := by
      rw [hp', smul_add, add_smul, smul_smul, smul_add (1 - t) z (1 : ℂ), sub_smul 1 t (1 : ℂ),
        one_smul, smul_neg]
      abel
    have hpos : 0 < (1 - t) + t * ((1 / 2) / ‖z + 1‖) := by
      have : 1 ≤ (1 / 2) / ‖z + 1‖ := (one_le_div hn2).2 h2.le
      nlinarith [ht.1, ht.2]
    rw [hr]
    refine ⟨fun h ↦ ?_, fun h ↦ smul_ne_zero hpos.ne'
      (fun h0 ↦ hz.2 (eq_neg_of_add_eq_zero_left h0)) (heq ▸ by rw [h, neg_add_cancel])⟩
    have hle : ‖(1 - t) • z + t • w - -1‖ ≤ 1 / 2 :=
      mem_closedBall_iff_norm.1 (convex_closedBall (-1 : ℂ) (1 / 2)
        (mem_closedBall_iff_norm.2 (by simpa using h2.le))
        (mem_closedBall_iff_norm.2 (by simpa using hwn.le)) (by linarith [ht.2]) ht.1 (by ring))
    rw [h] at hle
    norm_num at hle
  rw [not_lt] at h1 h2
  have hp : z + push 1 z + push (-1) z = z := by
    rw [push_eq_zero h1, push_eq_zero (by rwa [sub_neg_eq_add]), add_zero, add_zero]
  rw [retractPlane, hp]
  by_cases h3 : ‖z‖ ≤ 3
  · rw [hid z h3]
    refine ⟨⟨h3, h1, h2⟩, fun t _ ↦ ?_⟩
    rw [← add_smul, sub_add_cancel, one_smul]
    exact hz
  rw [not_le] at h3
  have hs : shrink z = (3 / ‖z‖) • z := by rw [shrink, max_eq_right h3.le]
  have hsn : ‖shrink z‖ = 3 := by
    rw [hs, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (by linarith)]
  refine ⟨⟨hsn.le, ?_, ?_⟩, fun t ht ↦ ?_⟩
  · have := norm_sub_norm_le (shrink z) 1
    rw [hsn, norm_one] at this
    linarith
  · have := norm_sub_norm_le (shrink z) (-1)
    rw [hsn, norm_neg, norm_one, sub_neg_eq_add] at this
    linarith
  have hn : 1 < ‖(1 - t) • z + t • shrink z‖ := by
    have h30 : 0 ≤ 3 / ‖z‖ := div_nonneg (by norm_num) (norm_nonneg z)
    rw [hs, smul_smul, ← add_smul, norm_smul, Real.norm_of_nonneg (by nlinarith [ht.1, ht.2])]
    have : 3 / ‖z‖ * ‖z‖ = 3 := div_mul_cancel₀ _ (by linarith)
    nlinarith [ht.1, ht.2]
  constructor <;> intro h <;> rw [h] at hn <;> norm_num at hn

/-- The retraction onto the surface. -/
def retraction : C(Punctured, Space) :=
  ⟨fun z ↦ ⟨retractPlane z, (retractPlane_spec z).1⟩, by
    refine Continuous.subtype_mk ?_ _
    have hne : ∀ z : Punctured, ‖(z : ℂ) - 1‖ ≠ 0 ∧ ‖(z : ℂ) - -1‖ ≠ 0 := fun z ↦ by
      have h := z.2
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at h
      exact ⟨norm_ne_zero_iff.2 (sub_ne_zero.2 h.1), norm_ne_zero_iff.2 (sub_ne_zero.2 h.2)⟩
    have hpush : ∀ c : ℂ, (∀ z : Punctured, ‖(z : ℂ) - c‖ ≠ 0) →
        Continuous fun z : Punctured ↦ push c z := fun c hc ↦ by
      unfold push
      exact ((continuous_const.max (by fun_prop)).div (by fun_prop) hc).smul (by fun_prop)
    have hs : Continuous shrink := by
      unfold shrink
      exact (continuous_const.div (by fun_prop) fun z ↦
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) (le_max_left _ _)).ne').smul continuous_id
    exact hs.comp ((continuous_subtype_val.add (hpush 1 fun z ↦ (hne z).1)).add
      (hpush (-1) fun z ↦ (hne z).2))⟩

theorem mem_punctured (z : Space) : (z : ℂ) ∈ ({1, -1}ᶜ : Set ℂ) := by
  rintro (h | h)
  · have := z.2.2.1
    norm_num [h] at this
  · have := z.2.2.2
    norm_num [mem_singleton_iff.1 h] at this

/-- The inclusion of the surface in the punctured plane. -/
def inclusion : C(Space, Punctured) :=
  ⟨fun z ↦ ⟨z, mem_punctured z⟩, continuous_subtype_val.subtype_mk _⟩

theorem retraction_inclusion (z : Space) : retraction (inclusion z) = z := by
  obtain ⟨z, h1, h2, h3⟩ := z
  refine Subtype.ext ?_
  show retractPlane z = z
  rw [retractPlane, push_eq_zero h2, push_eq_zero (by rwa [sub_neg_eq_add]), add_zero, add_zero]
  simp [shrink, max_eq_left h1]

/-- The surface is a deformation retract of the punctured plane. -/
def homotopyEquiv : ContinuousMap.HomotopyEquiv Space Punctured where
  toFun := inclusion
  invFun := retraction
  left_inv := by
    rw [show retraction.comp inclusion = ContinuousMap.id _ from
      ContinuousMap.ext retraction_inclusion]
  right_inv := by
    refine ContinuousMap.Homotopic.symm ⟨
      { toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) • (p.2 : ℂ) + (p.1 : ℝ) • retractPlane p.2,
          fun h ↦ h.elim ((retractPlane_spec p.2).2 p.1 p.1.2).1
            ((retractPlane_spec p.2).2 p.1 p.1.2).2⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          have hr : Continuous fun z : Punctured ↦ retractPlane z :=
            continuous_subtype_val.comp retraction.continuous
          exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp continuous_snd)).add
            ((continuous_subtype_val.comp continuous_fst).smul (hr.comp continuous_snd))
        map_zero_left := fun z ↦ Subtype.ext (by simp)
        map_one_left := fun z ↦ Subtype.ext (by simp [inclusion, retraction]) }⟩

theorem connectedSpace : ConnectedSpace Space := by
  have : ConnectedSpace Punctured := isConnected_iff_connectedSpace.1
    ((Set.toFinite ({1, -1} : Set ℂ)).countable.isConnected_compl_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat))
  exact Function.Surjective.connectedSpace (fun z ↦ ⟨inclusion z, retraction_inclusion z⟩)
    retraction.continuous

/-- The direction from `c`. -/
def direction (c : ℂ) : C({z : ℂ // z ≠ c}, Circle) :=
  ⟨fun z ↦ ⟨((z : ℂ) - c) / ‖(z : ℂ) - c‖,
    mem_sphere_zero_iff_norm.2 (by simp [sub_ne_zero.2 z.2])⟩,
    Continuous.subtype_mk ((continuous_subtype_val.sub continuous_const).div (by fun_prop)
      fun z ↦ by simpa [sub_eq_zero] using z.2) _⟩

/-- The angle about `1`, seen from the punctured plane. -/
def angleRight : C(Punctured, Circle) :=
  (direction 1).comp ⟨fun z ↦ ⟨z, fun h ↦ z.2 (Or.inl h)⟩, continuous_subtype_val.subtype_mk _⟩

theorem neg_mem_punctured (z : Punctured) : -(z : ℂ) ∈ ({1, -1}ᶜ : Set ℂ) := by
  have h := z.2
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or, neg_inj] at h ⊢
  exact ⟨fun e ↦ h.2 (neg_eq_iff_eq_neg.1 e), h.1⟩

/-- The reflection `z ↦ -z` of the punctured plane. -/
def reflection : C(Punctured, Punctured) :=
  ⟨fun z ↦ ⟨-(z : ℂ), neg_mem_punctured z⟩, continuous_subtype_val.neg.subtype_mk _⟩

theorem reflection_reflection (z : Punctured) : reflection (reflection z) = z :=
  Subtype.ext (neg_neg _)

/-- The half-plane right of `-1/2`, in the punctured plane. -/
def rightHalf : Set Punctured := {z | -(1 / 2) < (z : ℂ).re}

/-- The half-plane left of `1/2`, in the punctured plane. -/
def leftHalf : Set Punctured := {z | (z : ℂ).re < 1 / 2}

/-- The small circle about `1`, in the right half. -/
def loopRight : C(Circle, rightHalf) :=
  ⟨fun u ↦ ⟨⟨1 + (1 / 3 : ℝ) • (u : ℂ), by
    have hu : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
    rintro (h | h)
    · simp at h
    · have := congrArg (fun w : ℂ ↦ ‖w - 1‖) (mem_singleton_iff.1 h)
      norm_num [norm_smul, hu] at this⟩, by
    have h := abs_le.1 (Complex.abs_re_le_norm (u : ℂ))
    rw [Circle.norm_coe] at h
    show -(1 / 2 : ℝ) < (1 + (1 / 3 : ℝ) • (u : ℂ)).re
    simp
    linarith [h.1]⟩, by fun_prop⟩

theorem angleRight_loopRight (u : Circle) : angleRight (loopRight u : Punctured) = u := by
  refine Subtype.ext ?_
  show ((1 + (1 / 3 : ℝ) • (u : ℂ)) - 1) / (‖(1 + (1 / 3 : ℝ) • (u : ℂ)) - 1‖ : ℝ) = (u : ℂ)
  simp [Circle.norm_coe]
  ring

/-- The right half retracts to the small circle about `1`. -/
def rightHalfEquiv : ContinuousMap.HomotopyEquiv Circle rightHalf where
  toFun := loopRight
  invFun := angleRight.comp (subtypeInclusion rightHalf)
  left_inv := by
    rw [show (angleRight.comp (subtypeInclusion rightHalf)).comp loopRight = ContinuousMap.id _ from
      ContinuousMap.ext angleRight_loopRight]
  right_inv := by
    have hne : ∀ z : rightHalf, ((z : Punctured) : ℂ) - 1 ≠ 0 := fun z h ↦
      (z : Punctured).2 (Or.inl (sub_eq_zero.1 h))
    let k : unitInterval → rightHalf → ℝ := fun t z ↦
      (1 - t) + t * (1 / 3 / ‖((z : Punctured) : ℂ) - 1‖)
    have hk : ∀ t z, 0 < k t z := fun t z ↦ by
      have h : (0 : ℝ) < 1 / 3 / ‖((z : Punctured) : ℂ) - 1‖ := by
        have := norm_pos_iff.2 (hne z)
        positivity
      rcases t.2.2.eq_or_lt with h1 | h1
      · simp only [k, h1]
        linarith
      · have := mul_nonneg t.2.1 h.le
        simp only [k]
        linarith
    have hre : ∀ t z, -(1 / 2 : ℝ) < (1 + k t z • (((z : Punctured) : ℂ) - 1)).re := fun t z ↦ by
      have hz : -(1 / 2 : ℝ) < ((z : Punctured) : ℂ).re := z.2
      have hn := norm_pos_iff.2 (hne z)
      have h1 : -‖((z : Punctured) : ℂ) - 1‖ ≤ ((z : Punctured) : ℂ).re - 1 := by
        have := (abs_le.1 (Complex.abs_re_le_norm (((z : Punctured) : ℂ) - 1))).1
        simpa using this
      have h2 : -(1 / 3 : ℝ) ≤
          1 / 3 / ‖((z : Punctured) : ℂ) - 1‖ * (((z : Punctured) : ℂ).re - 1) := by
        have h := mul_le_mul_of_nonneg_left h1
          (show (0 : ℝ) ≤ 1 / 3 / ‖((z : Punctured) : ℂ) - 1‖ by positivity)
        rwa [mul_neg, div_mul_cancel₀ _ hn.ne'] at h
      simp [k] at h2 ⊢
      nlinarith [t.2.1, t.2.2, mul_le_mul_of_nonneg_left h2 t.2.1,
        mul_nonneg (sub_nonneg.2 t.2.2)
          (show (0 : ℝ) ≤ ((z : Punctured) : ℂ).re + 1 / 2 by linarith)]
    refine ContinuousMap.Homotopic.symm ⟨
      { toFun := fun p ↦ ⟨⟨1 + k p.1 p.2 • (((p.2 : Punctured) : ℂ) - 1), fun h ↦ by
          rcases h with h | h
          · exact smul_ne_zero (hk p.1 p.2).ne' (hne p.2) (by simpa using h)
          · have := hre p.1 p.2
            rw [mem_singleton_iff.1 h] at this
            norm_num at this⟩, hre p.1 p.2⟩
        continuous_toFun := by
          have hz : Continuous fun p : unitInterval × rightHalf ↦ ((p.2 : Punctured) : ℂ) - 1 :=
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).sub
              continuous_const
          have ht : Continuous fun p : unitInterval × rightHalf ↦ (p.1 : ℝ) :=
            continuous_subtype_val.comp continuous_fst
          exact ((continuous_const.add (((continuous_const.sub ht).add
            (ht.mul (continuous_const.div hz.norm fun p ↦ norm_ne_zero_iff.2 (hne p.2)))).smul
              hz)).subtype_mk _).subtype_mk _
        map_zero_left := fun z ↦ Subtype.ext (Subtype.ext (by simp [k]))
        map_one_left := fun z ↦ Subtype.ext (Subtype.ext (by
          simp only [k, Set.Icc.coe_one, sub_self, zero_add, one_mul]
          show 1 + _ = 1 + (1 / 3 : ℝ) •
            ((((z : Punctured) : ℂ) - 1) / (‖((z : Punctured) : ℂ) - 1‖ : ℝ))
          simp [div_eq_mul_inv]
          ring)) }⟩

theorem reducedMap_angleRight_leftHalf (n : ℕ) (a : ReducedHomology leftHalf n) :
    reducedMap angleRight n (reducedMap (subtypeInclusion leftHalf) n a) = 0 := by
  have hconv : Convex ℝ {z : ℂ | z.re < 1 / 2} := convex_halfSpace_re_lt _
  have : ContractibleSpace ({z : ℂ | z.re < 1 / 2} : Set ℂ) :=
    hconv.contractibleSpace ⟨0, by norm_num⟩
  have := subsingleton_reducedHomology_of_contractible (X := ({z : ℂ | z.re < 1 / 2} : Set ℂ))
    (n := n)
  let i : C(leftHalf, ({z : ℂ | z.re < 1 / 2} : Set ℂ)) :=
    ⟨fun z ↦ ⟨((z : Punctured) : ℂ), z.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let j : C(({z : ℂ | z.re < 1 / 2} : Set ℂ), Circle) :=
    (direction 1).comp ⟨fun z ↦ ⟨z, fun h ↦ by
      have := z.2
      norm_num [h] at this⟩, continuous_subtype_val.subtype_mk _⟩
  rw [← reducedMap_comp, show angleRight.comp (subtypeInclusion leftHalf) = j.comp i from rfl,
    reducedMap_comp, Subsingleton.elim (reducedMap i n a) 0, map_zero]

theorem reflection_mem_leftHalf (z : rightHalf) : reflection z ∈ leftHalf := by
  have := z.2
  simp only [rightHalf, leftHalf, mem_ofPred_eq] at this ⊢
  show (-((z : Punctured) : ℂ)).re < 1 / 2
  rw [Complex.neg_re]
  linarith

theorem reflection_mem_rightHalf (z : leftHalf) : reflection z ∈ rightHalf := by
  have := z.2
  simp only [rightHalf, leftHalf, mem_ofPred_eq] at this ⊢
  show -(1 / 2 : ℝ) < (-((z : Punctured) : ℂ)).re
  rw [Complex.neg_re]
  linarith

/-- Reflection exchanges the halves. -/
def swapHalves : C(rightHalf, leftHalf) :=
  ⟨fun z ↦ ⟨reflection z, reflection_mem_leftHalf z⟩,
    (reflection.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Reflection exchanges the halves. -/
def swapHalves' : C(leftHalf, rightHalf) :=
  ⟨fun z ↦ ⟨reflection z, reflection_mem_rightHalf z⟩,
    (reflection.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem nonempty_reducedHomology_punctured :
    Nonempty (ReducedHomology Punctured 1 ≃+ ℤ × ℤ) := by
  obtain ⟨e⟩ := (reducedHomology_sphere 1 ℂ (by rw [Complex.finrank_real_complex])).1
  let R := reducedMap angleRight 1
  let φ : ReducedHomology Punctured 1 →+ ReducedHomology Circle 1 × ReducedHomology Circle 1 :=
    R.prod (R.comp (reducedMap reflection 1))
  let iU := subtypeInclusion rightHalf
  let iV := subtypeInclusion leftHalf
  have hRU : ∀ a, R (reducedMap iU 1 (reducedMap loopRight 1 a)) = a := fun a ↦ by
    rw [← reducedMap_comp, ← reducedMap_comp, show (angleRight.comp iU).comp loopRight =
      ContinuousMap.id _ from ContinuousMap.ext angleRight_loopRight, reducedMap_id]
  have hsurjU : Function.Surjective (reducedMap loopRight 1) :=
    (reducedEquivOfHomotopyEquiv rightHalfEquiv 1).surjective
  have hflip : ∀ u, reducedMap reflection 1 (reducedMap iU 1 u) =
      reducedMap iV 1 (reducedMap swapHalves 1 u) := fun u ↦ by
    rw [← reducedMap_comp, ← reducedMap_comp]
    rfl
  have hflip' : ∀ v, reducedMap reflection 1 (reducedMap iV 1 v) =
      reducedMap iU 1 (reducedMap swapHalves' 1 v) := fun v ↦ by
    rw [← reducedMap_comp, ← reducedMap_comp]
    rfl
  have hinv : ∀ a, reducedMap reflection 1 (reducedMap reflection 1 a) = a := fun a ↦ by
    rw [← reducedMap_comp, show reflection.comp reflection = ContinuousMap.id _ from
      ContinuousMap.ext reflection_reflection, reducedMap_id]
  have hsurj : Function.Surjective φ := fun ab ↦ by
    refine ⟨reducedMap iU 1 (reducedMap loopRight 1 ab.1) +
      reducedMap reflection 1 (reducedMap iU 1 (reducedMap loopRight 1 ab.2)), Prod.ext ?_ ?_⟩
    · show R _ = ab.1
      rw [map_add, hRU, hflip, reducedMap_angleRight_leftHalf, add_zero]
    · show R (reducedMap reflection 1 _) = ab.2
      rw [map_add, map_add, hinv, hflip, reducedMap_angleRight_leftHalf, hRU, zero_add]
  have hUo : IsOpen rightHalf := isOpen_lt continuous_const (by fun_prop)
  have hVo : IsOpen leftHalf := isOpen_lt (by fun_prop) continuous_const
  have hcover : rightHalf ∪ leftHalf = univ := eq_univ_of_forall fun z ↦ by
    rcases lt_or_ge (-(1 / 2 : ℝ)) (z : ℂ).re with h | h
    · exact Or.inl h
    · exact Or.inr (show (z : ℂ).re < 1 / 2 by linarith)
  have hstrip : Subsingleton (ReducedHomology ↥(rightHalf ∩ leftHalf) 0) := by
    let S : Set ℂ := {z | -(1 / 2 : ℝ) < z.re} ∩ {z | z.re < 1 / 2}
    have hS : ContractibleSpace S :=
      ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).contractibleSpace
        ⟨0, by norm_num [S]⟩
    have hmem : ∀ z : S, (z : ℂ) ∈ ({1, -1}ᶜ : Set ℂ) := fun z ↦ by
      have := z.2
      rintro (h | h)
      · norm_num [S, h] at this
      · norm_num [S, mem_singleton_iff.1 h] at this
    let h : ↥(rightHalf ∩ leftHalf) ≃ₜ S :=
      { toFun := fun z ↦ ⟨((z : Punctured) : ℂ), z.2⟩
        invFun := fun z ↦ ⟨⟨z, hmem z⟩, z.2⟩
        left_inv := fun z ↦ rfl
        right_inv := fun z ↦ rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    have := h.contractibleSpace
    exact subsingleton_reducedHomology_of_contractible
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨u, v, rfl⟩ := exists_eq_add_of_connectingMap_eq_zero hUo hVo hcover (x := x)
      (Subsingleton.elim _ _)
    have h1 : R _ = 0 := (Prod.ext_iff.1 hx).1
    have h2 : R (reducedMap reflection 1 _) = 0 := (Prod.ext_iff.1 hx).2
    rw [map_add, reducedMap_angleRight_leftHalf, add_zero] at h1
    rw [map_add, map_add, hflip, hflip', reducedMap_angleRight_leftHalf, zero_add] at h2
    obtain ⟨a, rfl⟩ := hsurjU u
    obtain ⟨b, hb⟩ := hsurjU (reducedMap swapHalves' 1 v)
    rw [hRU] at h1
    rw [← hb, hRU] at h2
    have hv : reducedMap iV 1 v = 0 := by
      rw [← hinv (reducedMap iV 1 v), hflip', ← hb, h2, map_zero, map_zero, map_zero]
    rw [h1, map_zero, map_zero, zero_add, hv]
  exact ⟨(AddEquiv.ofBijective φ ⟨hinj, hsurj⟩).trans (e.prodCongr e)⟩

theorem nonempty_firstHomology (x : Space) :
    Nonempty (AbelianizedFundamentalGroup Space x ≃+ (Fin 2 → ℤ)) := by
  obtain ⟨e⟩ := nonempty_reducedHomology_punctured
  have := connectedSpace
  have : PathConnectedSpace Punctured := isPathConnected_iff_pathConnectedSpace.1
    ((Set.toFinite ({1, -1} : Set ℂ)).countable.isPathConnected_compl_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat))
  have : PathConnectedSpace Space :=
    Function.Surjective.pathConnectedSpace (f := retraction)
      (fun z ↦ ⟨inclusion z, retraction_inclusion z⟩) retraction.continuous
  let h : AbelianizedFundamentalGroup Space x ≃+ singularHomology 1 Space :=
    (Hurewicz.hurewiczIso x).toLinearEquiv.toAddEquiv
  exact ⟨((h.trans (reducedHomologyEquiv Space 0).symm).trans
    ((reducedEquivOfHomotopyEquiv homotopyEquiv 1).trans e)).trans
      (LinearEquiv.finTwoArrow ℤ ℤ).symm.toAddEquiv⟩

/-- The disc with two holes is a surface of type `(0, 3)`. -/
theorem isSurfaceOfType : IsSurfaceOfType 0 3 Space :=
  ⟨isOrientableManifold, inferInstance, connectedSpace, nonempty_boundaryComponents_equiv,
    nonempty_firstHomology⟩

end Canon.TwoHoledDisc

end
