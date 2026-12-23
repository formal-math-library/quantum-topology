import Canon.Lemmas.Topology.ManifoldGraph.CellEmbedding
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Concentric circles in the plane

Labelled graphs in `ℂ` without vertices: finitely many circles about the origin, of distinct
radii, each run once in either direction and carrying a label.  The file also gives the map that
shrinks the plane onto the open unit disc, a smooth embedding whose image is not the whole plane,
and reads the circles through it.
-/

open Set Metric Topology
open scoped Manifold ContDiff Real

namespace ManifoldGraph.Circles

/-! ### One circle -/

/-- The circle of radius `r` about the origin, run `w` times counterclockwise in unit time. -/
noncomputable def circ (r : ℝ) (w : ℤ) (t : ℝ) : ℂ :=
  r * Complex.exp (((2 * π * w * t : ℝ) : ℂ) * Complex.I)

/-- The points of the circle of radius `r` have modulus `|r|`. -/
theorem norm_circ (r : ℝ) (w : ℤ) (t : ℝ) : ‖circ r w t‖ = |r| := by
  rw [circ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

/-- The circle of radius `r > 0`, run once in either direction, is the round circle of radius
`r` about the origin. -/
theorem range_circ {r : ℝ} (hr : 0 < r) {w : ℤ} (hw : w = 1 ∨ w = -1) :
    range (circ r w) = sphere 0 r := by
  ext z
  rw [mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨t, rfl⟩
    rw [norm_circ, abs_of_pos hr]
  · intro hz
    have hw0 : (w : ℝ) ≠ 0 := by
      rcases hw with h | h <;> simp [h]
    refine ⟨z.arg / (2 * π * w), ?_⟩
    rw [circ, show 2 * π * w * (z.arg / (2 * π * w)) = z.arg by
      field_simp, ← hz]
    exact Complex.norm_mul_exp_arg_mul_I z

/-- Run in the opposite direction, the circle is the circle read backwards. -/
theorem circ_neg (r : ℝ) (w : ℤ) (t : ℝ) : circ r (-w) t = circ r w (-t) := by
  unfold circ
  congr 3
  push_cast
  ring

/-- The velocity of the circle. -/
theorem hasDerivAt_circ (r : ℝ) (w : ℤ) (t : ℝ) :
    HasDerivAt (circ r w) (r * (Complex.exp (((2 * π * w * t : ℝ) : ℂ) * Complex.I) *
      (((2 * π * w : ℝ) : ℂ) * Complex.I))) t := by
  have hp : HasDerivAt (fun y : ℝ => 2 * π * w * y) (2 * π * w) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * π * w)
  exact ((hp.ofReal_comp.mul_const Complex.I).cexp).const_mul (r : ℂ)

/-- The circle is smooth. -/
theorem contDiff_circ (r : ℝ) (w : ℤ) : ContDiff ℝ ∞ (circ r w) := by
  have h : ContDiff ℝ ∞ (fun y : ℝ => (((2 * π * w * y : ℝ) : ℂ))) :=
    Complex.ofRealCLM.contDiff.comp (f := fun y : ℝ => 2 * π * w * y) (by fun_prop)
  exact contDiff_const.mul ((h.mul contDiff_const).cexp)

/-- The circle has period `1`. -/
theorem periodic_circ (r : ℝ) (w : ℤ) : Function.Periodic (circ r w) 1 := by
  intro t
  unfold circ
  rw [show (((2 * π * w * (t + 1) : ℝ) : ℂ) * Complex.I) =
      ((2 * π * w * t : ℝ) : ℂ) * Complex.I + w * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- A circle run once, in either direction, meets each of its points once in a period. -/
theorem circ_injOn {r : ℝ} {w : ℤ} (hr : r ≠ 0) (hw : w = 1 ∨ w = -1) :
    InjOn (circ r w) (Ico 0 1) := by
  intro s hs s' hs' h
  have h2 : Complex.exp (((2 * π * w * s : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * π * w * s' : ℝ) : ℂ) * Complex.I) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr) h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  have hc : (w : ℂ) * s = w * s' + n := by
    have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    apply mul_left_cancel₀ hpi
    push_cast at hn
    linear_combination hn
  have hreal : (w : ℝ) * s = w * s' + n := by exact_mod_cast hc
  have hn0 : n = 0 := by
    have h1 : (n : ℝ) < 1 ∧ (-1 : ℝ) < n := by
      rcases hw with rfl | rfl <;> push_cast at hreal <;>
        constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
    have h3 : n < 1 := by exact_mod_cast h1.1
    have h4 : -1 < n := by exact_mod_cast h1.2
    omega
  subst hn0
  rcases hw with rfl | rfl <;> push_cast at hreal <;> linarith

/-! ### Concentric circles -/

variable {Λ : Type*} {τ : Λ → Λ}

/-- The graph of `n` concentric circles in the plane: the `k`-th has radius `r k` and is run
counterclockwise if `w k = 1`, clockwise if `w k = -1`; along the direction in which it is run it
carries the label `ℓ k`, against it the label `τ (ℓ k)`.  There are no vertices and no edges. -/
noncomputable def circles {n : ℕ} (r : Fin n → ℝ) (hr : ∀ k, 0 < r k)
    (hinj : Function.Injective r) (w : Fin n → ℤ) (hw : ∀ k, w k = 1 ∨ w k = -1)
    (hτ : Function.Involutive τ) (ℓ : Fin n → Λ) : LabeledManifoldGraph 𝓘(ℝ, ℂ) ℂ Λ τ where
  V := ∅
  finite_V := finite_empty
  nE := 0
  nC := n
  edge := Fin.elim0
  loop k := circ (r k) (w k)
  contMDiffOn_edge i := i.elim0
  mfderivWithin_edge_ne_zero i := i.elim0
  contMDiff_loop k := contMDiff_iff_contDiff.2 (contDiff_circ _ _)
  mfderiv_loop_ne_zero k t := by
    rw [mfderiv_eq_fderiv, (hasDerivAt_circ _ _ t).hasFDerivAt.fderiv]
    intro h
    have key : ∀ L : ℝ →L[ℝ] ℂ, L = 0 → L 1 = 0 := fun L hL => by simp [hL]
    have h1 := key _ h
    have hw0 : (w k : ℂ) ≠ 0 := by
      rcases hw k with h | h <;> simp [h]
    simp [(hr k).ne', Real.pi_ne_zero, hw0] at h1
  periodic_loop k := periodic_circ _ _
  edge_end_mem i := i.elim0
  cell_notMem := by
    rintro (i | j) s hs
    · exact i.elim0
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
      simp
  cell_inj := by
    rintro (i | j) (i' | j') s s' hs hs' h
    · exact i.elim0
    · exact i.elim0
    · exact i'.elim0
    · have hjj : j = j' := hinj <| by
        have hn : ‖circ (r j) (w j) s‖ = ‖circ (r j') (w j') s'‖ := congrArg norm h
        rwa [norm_circ, norm_circ, abs_of_pos (hr j), abs_of_pos (hr j')] at hn
      subst hjj
      exact ⟨rfl, circ_injOn (hr j).ne' (hw j) hs hs' h⟩
  valence_ne_two _ hv := False.elim hv
  valence_ext _ hv := False.elim hv
  label c b := Sum.elim (fun i => i.elim0) (fun k => cond b (ℓ k) (τ (ℓ k))) c
  involutive := hτ
  label_not := by
    rintro (i | j) b
    · exact i.elim0
    · cases b
      · exact (hτ _).symm
      · rfl

variable {n : ℕ} (r : Fin n → ℝ) (hr : ∀ k, 0 < r k) (hinj : Function.Injective r)
  (w : Fin n → ℤ) (hw : ∀ k, w k = 1 ∨ w k = -1) (hτ : Function.Involutive τ) (ℓ : Fin n → Λ)

/-- The support of the concentric circles is the union of the circles. -/
theorem circles_support :
    (circles r hr hinj w hw hτ ℓ).support = ⋃ k, range (circ (r k) (w k)) := by
  apply Subset.antisymm
  · rintro y (hy | hy)
    · exact False.elim hy
    · obtain ⟨c, t, -, rfl⟩ := mem_iUnion.1 hy
      rcases c with i | j
      · exact i.elim0
      · exact mem_iUnion.2 ⟨j, t, rfl⟩
  · intro y hy
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hy
    exact Or.inr (mem_iUnion.2 ⟨.inr k, t, mem_univ t, rfl⟩)

/-- The concentric circles as a graph with boundary: the plane has no boundary, so there are no
boundary vertices, whatever the prescribed labels. -/
noncomputable def circlesWB (β : ℂ → Λ) :
    LabeledManifoldGraph.WithBoundary 𝓘(ℝ, ℂ) ℂ τ ∅ β where
  toLabeledManifoldGraph := circles r hr hinj w hw hτ ℓ
  ext_eq := empty_inter _
  label_outward i := i.elim0

/-- The support of the concentric circles, read as a graph with boundary. -/
theorem circlesWB_support (β : ℂ → Λ) :
    (circlesWB r hr hinj w hw hτ ℓ β).support = ⋃ k, range (circ (r k) (w k)) :=
  circles_support r hr hinj w hw hτ ℓ

/-! ### Shrinking the plane onto the unit disc -/

/-- The map `z ↦ z / √(1 + |z|²)`, which shrinks the plane onto the open unit disc. -/
noncomputable def shrink (z : ℂ) : ℂ := OpenPartialHomeomorph.univUnitBall z

/-- The shrunk plane lies in the open unit disc. -/
theorem norm_shrink_lt (z : ℂ) : ‖shrink z‖ < 1 :=
  mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ z))

/-- Shrinking is an open embedding. -/
theorem isOpenEmbedding_shrink : IsOpenEmbedding shrink :=
  OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl

/-- The inverse of the shrinking is a chart of the plane in the maximal atlas. -/
theorem univUnitBall_symm_mem_maximalAtlas :
    (OpenPartialHomeomorph.univUnitBall (E := ℂ)).symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ ℂ := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · rw [contMDiffOn_iff_contDiffOn]
    exact OpenPartialHomeomorph.contDiffOn_univUnitBall_symm
  · rw [contMDiffOn_iff_contDiffOn]
    exact OpenPartialHomeomorph.contDiff_univUnitBall.contDiffOn

/-- Shrinking is a smooth embedding of the plane in itself. -/
theorem isSmoothEmbedding_shrink : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ shrink := by
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := Unit) fun x => ?_,
    isOpenEmbedding_shrink.isEmbedding⟩
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    isOpenEmbedding_shrink.continuous.continuousAt (.prodUnique ℝ ℂ Unit)
    (chartAt ℂ x) (OpenPartialHomeomorph.univUnitBall (E := ℂ)).symm (mem_chart_source ℂ x)
    (mem_ball_zero_iff.2 (norm_shrink_lt x))
    (IsManifold.chart_mem_maximalAtlas x) univUnitBall_symm_mem_maximalAtlas ?_
  intro y _
  simpa [chartAt_self_eq, shrink] using
    (OpenPartialHomeomorph.univUnitBall (E := ℂ)).left_inv (mem_univ y)

/-- Shrinking multiplies a point of modulus `3/4` by `4/5`. -/
theorem shrink_circ (w : ℤ) (t : ℝ) : shrink (circ (3 / 4) w t) = circ (3 / 5) w t := by
  have h : √(1 + ‖circ (3 / 4) w t‖ ^ 2) = 5 / 4 := by
    rw [norm_circ, show (1 : ℝ) + |3 / 4| ^ 2 = (5 / 4) ^ 2 by rw [abs_of_pos] <;> norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [shrink, OpenPartialHomeomorph.univUnitBall_apply, h, circ, circ, Complex.real_smul]
  push_cast
  ring

/-! ### One circle and two circles -/

section Models

variable {Λ : Type*} {τ : Λ → Λ} (hτ : Function.Involutive τ)

/-- The radii `3/5` and `3` of the two circles. -/
noncomputable def twoRadii : Fin 2 → ℝ := ![3 / 5, 3]

/-- The two radii are positive. -/
theorem twoRadii_pos (k : Fin 2) : 0 < twoRadii k := by
  fin_cases k <;> norm_num [twoRadii]

/-- The two radii are distinct. -/
theorem twoRadii_injective : Function.Injective twoRadii := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (norm_num [twoRadii] at h)

/-- The circle of radius `ρ`, run in the direction `w` and labelled `ℓ` along it, as a graph with
boundary in the plane. -/
noncomputable def oneCircle (ρ : ℝ) (hρ : 0 < ρ) (w : ℤ) (hw : w = 1 ∨ w = -1) (ℓ : Λ)
    (β : ℂ → Λ) : LabeledManifoldGraph.WithBoundary 𝓘(ℝ, ℂ) ℂ τ ∅ β :=
  circlesWB (fun _ : Fin 1 => ρ) (fun _ => hρ) (Function.injective_of_subsingleton _)
    (fun _ => w) (fun _ => hw) hτ (fun _ => ℓ) β

/-- The circles of radii `3/5` and `3`, both run counterclockwise, labelled `ℓ` and `ℓ'` along
that direction, as a graph with boundary in the plane. -/
noncomputable def twoCircles (ℓ ℓ' : Λ) (β : ℂ → Λ) :
    LabeledManifoldGraph.WithBoundary 𝓘(ℝ, ℂ) ℂ τ ∅ β :=
  circlesWB twoRadii twoRadii_pos twoRadii_injective (fun _ => 1) (fun _ => Or.inl rfl) hτ
    ![ℓ, ℓ'] β

/-- The support of one circle. -/
theorem support_oneCircle (ρ : ℝ) (hρ : 0 < ρ) (w : ℤ) (hw : w = 1 ∨ w = -1) (ℓ : Λ)
    (β : ℂ → Λ) : (oneCircle hτ ρ hρ w hw ℓ β).support = range (circ ρ w) := by
  rw [oneCircle, circlesWB_support]
  exact iUnion_const _

/-- The support of the two circles. -/
theorem support_twoCircles (ℓ ℓ' : Λ) (β : ℂ → Λ) :
    (twoCircles hτ ℓ ℓ' β).support = range (circ (3 / 5) 1) ∪ range (circ 3 1) := by
  rw [twoCircles, circlesWB_support]
  ext y
  simp only [mem_iUnion, mem_union, Fin.exists_fin_two]
  rfl

/-- The factors `(1 - t) + t q` that join `1` to `q > 0` are positive. -/
theorem dilation_pos {q : ℝ} (hq : 0 < q) (t : unitInterval) : 0 < (1 - (t : ℝ)) + t * q := by
  rcases le_or_gt (t : ℝ) (1 / 2) with h | h
  · linarith [mul_nonneg t.2.1 hq.le]
  · nlinarith [t.2.2]

/-- Round circles about the origin with the same direction and the same label are isotopic,
whatever their radii: the dilations `z ↦ ((1 - t) + t ρ' / ρ) z` carry the first onto the
second. -/
theorem oneCircle_isotopic {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') (w : ℤ) (hw : w = 1 ∨ w = -1)
    (ℓ : Λ) (β : ℂ → Λ) :
    (oneCircle hτ ρ hρ w hw ℓ β).Isotopic
      (oneCircle hτ ρ' hρ' w hw ℓ β).toLabeledManifoldGraph := by
  have hq : 0 < ρ' / ρ := div_pos hρ' hρ
  refine ⟨{
    toFun := fun t => Homeomorph.mulLeft₀ ((((1 - (t : ℝ)) + t * (ρ' / ρ) : ℝ)) : ℂ)
      (by exact_mod_cast (dilation_pos hq t).ne')
    continuous_uncurry := ?_
    toFun_zero := ?_
    fix_boundary := fun t x hx => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim
    image_V := image_empty _
    σ := Equiv.refl _
    rev := fun _ => false
    reparam := fun c => ⟨id, strictMonoOn_id, image_id _, fun t _ => ?_⟩ }, fun c b => ?_⟩
  · show Continuous fun p : unitInterval × ℂ =>
      ((((1 - (p.1 : ℝ)) + p.1 * (ρ' / ρ) : ℝ)) : ℂ) * p.2
    fun_prop
  · ext z
    simp
  · rcases c with i | k
    · exact i.elim0
    · show ((((1 - ((1 : unitInterval) : ℝ)) + ((1 : unitInterval) : ℝ) * (ρ' / ρ) : ℝ)) : ℂ) *
        circ ρ w t = circ ρ' w t
      have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
      rw [circ, circ]
      push_cast
      field_simp
      ring
  · rcases c with i | k
    · exact i.elim0
    · cases b <;> rfl

/-- No point of the circle of radius `3` lies in the shrunk plane. -/
theorem circ_three_notMem_range_shrink (w : ℤ) (t : ℝ) : circ 3 w t ∉ range shrink := by
  rintro ⟨z, hz⟩
  have h := norm_shrink_lt z
  rw [hz, norm_circ] at h
  norm_num at h

/-- The shrunk plane meets the two circles in the shrunk circle of radius `3/4`. -/
theorem support_twoCircles_inter_range_shrink (ℓ ℓ' ℓ₀ : Λ) (β β₀ : ℂ → Λ) :
    (twoCircles hτ ℓ ℓ' β).support ∩ range shrink =
      shrink '' (oneCircle hτ (3 / 4) (by norm_num) 1 (Or.inl rfl) ℓ₀ β₀).support := by
  rw [support_twoCircles, support_oneCircle, ← range_comp]
  ext y
  constructor
  · rintro ⟨⟨t, rfl⟩ | ⟨t, rfl⟩, hy⟩
    · exact ⟨t, shrink_circ 1 t⟩
    · exact absurd hy (circ_three_notMem_range_shrink 1 t)
  · rintro ⟨t, rfl⟩
    exact ⟨Or.inl ⟨t, (shrink_circ 1 t).symm⟩, _, rfl⟩

/-- Shrinking, as a labelled embedding of the circle of radius `3/4` in the two circles, onto the
inner one: the labels of the two agree. -/
noncomputable def shrinkEmbedding (ℓ ℓ' : Λ) (β β₀ : ℂ → Λ) :
    (oneCircle hτ (3 / 4) (by norm_num) 1 (Or.inl rfl) ℓ β₀).Embedding
      (twoCircles hτ ℓ ℓ' β).toLabeledManifoldGraph :=
  LabeledManifoldGraph.Embedding.ofCells shrink isSmoothEmbedding_shrink
    (fun x hx => ((support_twoCircles_inter_range_shrink hτ ℓ ℓ' ℓ β β₀).symm.subset
      (mem_image_of_mem shrink hx)).1)
    (W := range shrink) isOpenEmbedding_shrink.isOpen_range
    (by
      rw [inter_comm, support_twoCircles_inter_range_shrink hτ ℓ ℓ' ℓ β β₀]
      congr 1
      exact (sdiff_eq_left.2 (disjoint_left.2 fun _ _ h => h.1)).symm)
    (by
      rintro (i | k)
      · exact i.elim0
      · refine ⟨(.inr (0 : Fin 2) : Fin 0 ⊕ Fin 2), false, id, fun _ _ _ _ h => h,
          fun _ _ => mem_univ _, fun t _ => ?_, fun b => ?_⟩
        · exact shrink_circ 1 t
        · cases b <;> rfl)

end Models

end ManifoldGraph.Circles
