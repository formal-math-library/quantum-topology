/-
Tests for essential surfaces tested on discs.
-/
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Jordan.Mesh
import Canon.Lemmas.Manifold3.BoundaryIncompressiblePath
import Canon.Lemmas.Manifold3.BoundaryParallelDisc
import Canon.Lemmas.Manifold3.DiameterAnnulus
import Canon.Lemmas.Manifold3.EssentialDoubleModels
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.SpanningDisc
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.Manifold3.TwistedDiameter
import Canon.Lemmas.Manifold3.VerticalAnnulusDiscs
import Canon.Lemmas.Surface.SphereSchoenflies
import Canon.Lemmas.TopManifold.ProdCircle
import Canon.Manifold3.EssentialByDiscs
import Canon.Manifold3.EssentialSurface.Sanity
import Canon.Manifold3.Witnesses.MoebiusDouble

/-!
# Tests for `Manifold3.IsDiscBoundaryIncompressible` and `Manifold3.IsEssentialByDiscs`

Examples, for every boundary of a tubular neighbourhood: the meridian disc of the solid torus;
the Möbius band of the open solid torus, one-sided; the middle torus of the 3-torus.  The vertical
annulus of the thickened torus is incompressible and boundary-incompressible, though an arc across
it cuts off no disc.

Non-examples: the compact Möbius band of the closed solid torus, one-sided and injective on
fundamental groups, whose double is boundary compressed; the annulus `{re z = 0}` of the solid
torus, whose doubles are incompressible and one of them boundary compressed; the standard torus
of the open solid torus, compressed by a meridian disc; the middle disc of the cylinder, parallel
into the boundary; a sphere; the empty set; a torus in a space that is no manifold.

Facts: a disc with a tubular neighbourhood is essential exactly when it cannot be pushed into the
boundary; a homeomorphism preserves the notion; for a one-sided surface of a manifold without
boundary it implies `Manifold3.IsEssentialSurface`.
-/

namespace Manifold3.EssentialByDiscsSanity

open Set Topology

variable {M : Type*} [TopologicalSpace M]

/-- The right end of the two arcs. -/
def one : Metric.closedBall (0 : ℂ) 1 := ⟨1, by simp⟩

/-- The left end of the two arcs. -/
def negOne : Metric.closedBall (0 : ℂ) 1 := ⟨-1, by simp⟩

/-- The two arcs have the same two end points. -/
theorem upperArc_inter_lowerArc : upperArc ∩ lowerArc = {one, negOne} := by
  ext z
  constructor
  · rintro ⟨⟨hn, h1⟩, -, h2⟩
    have him : (z : ℂ).im = 0 := le_antisymm h2 h1
    have hre : |(z : ℂ).re| = 1 := ((Complex.abs_re_eq_norm).2 him).trans hn
    rcases (abs_eq one_pos.le).1 hre with h | h
    · exact Or.inl (Subtype.ext (Complex.ext (by simp [one, h]) (by simp [one, him])))
    · exact Or.inr (Subtype.ext (Complex.ext (by simp [negOne, h]) (by simp [negOne, him])))
  · rintro (rfl | rfl) <;> simp [upperArc, lowerArc, one, negOne]

/-- The two arcs make up the boundary circle of the disc. -/
theorem upperArc_union_lowerArc :
    upperArc ∪ lowerArc = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
  ext z
  refine ⟨fun h => h.elim And.left And.left, fun h => ?_⟩
  exact (le_total 0 (z : ℂ).im).imp (fun h' => ⟨h, h'⟩) fun h' => ⟨h, h'⟩

/-- A point of the circle as a point of the disc. -/
def toBall (u : Circle) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨(u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩

theorem continuous_toBall : Continuous toBall := continuous_subtype_val.subtype_mk _

theorem toBall_mk (z : Metric.closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1) :
    toBall ⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz⟩ = z := Subtype.ext rfl

/-- The angle on the circle which runs linearly in `re u` from `θ'` at `-1` to `θ` at `1`. -/
noncomputable def angle (θ θ' : ℝ) (u : Circle) : ℝ :=
  (1 + (u : ℂ).re) / 2 * θ + (1 - (u : ℂ).re) / 2 * θ'

theorem angle_eq_of_exp_eq {θ θ' : ℝ} (hne : θ ≠ θ') (hlt : |θ - θ'| < 2 * Real.pi) {u v : Circle}
    (h : Circle.exp (angle θ θ' u) = Circle.exp (angle θ θ' v)) : (u : ℂ).re = (v : ℂ).re := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hd : ((u : ℂ).re - (v : ℂ).re) / 2 * (θ - θ') = m * (2 * Real.pi) := by
    simp only [angle] at hm; linarith
  have hu := abs_le.1 ((Complex.abs_re_le_norm (u : ℂ)).trans (Circle.norm_coe u).le)
  have hv := abs_le.1 ((Complex.abs_re_le_norm (v : ℂ)).trans (Circle.norm_coe v).le)
  have hk : |((u : ℂ).re - (v : ℂ).re) / 2| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hb : |((u : ℂ).re - (v : ℂ).re) / 2 * (θ - θ')| < 2 * Real.pi := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hk) hlt
  have hm0 : m = 0 := by
    by_contra hm0
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    rw [hd, abs_mul, abs_of_pos Real.two_pi_pos] at hb
    nlinarith [Real.two_pi_pos]
  rw [hm0, Int.cast_zero, zero_mul, mul_eq_zero] at hd
  rcases hd with hd | hd
  · linarith
  · exact absurd (sub_eq_zero.1 hd) hne

/-- Two points of the circle of equal real part, both above or both below the axis, are equal. -/
theorem circle_ext {u v : Circle} (hre : (u : ℂ).re = (v : ℂ).re)
    (hs : 0 ≤ (u : ℂ).im * (v : ℂ).im) : u = v := by
  have hu : (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  have hv : (v : ℂ).re * (v : ℂ).re + (v : ℂ).im * (v : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  rw [hre] at hu
  refine Circle.ext (Complex.ext hre ?_)
  rcases mul_self_eq_mul_self_iff.1 (show (u : ℂ).im * (u : ℂ).im = (v : ℂ).im * (v : ℂ).im by
    linarith) with h | h
  · exact h
  · rw [h] at hs ⊢
    nlinarith [mul_self_nonneg (v : ℂ).im]

/-! ### The meridian disc -/

/-- Every boundary compressing candidate of the meridian disc of the solid torus is harmless: its
arc and an arc of the meridian circle bound a disc in the meridian disc. -/
theorem isDiscBoundaryIncompressible_meridianDisc :
    IsDiscBoundaryIncompressible SolidTorus.spanningDisc := by
  intro e he hS hB
  rw [TopManifold.boundary_solidTorus] at hB
  have hup : ∀ z ∈ upperArc, (e z).2 = 1 := fun z hz => (Set.ext_iff.1 hS z).2 hz
  have hlow : ∀ z, ‖((e z).1 : ℂ)‖ = 1 ↔ z ∈ lowerArc := fun z => Set.ext_iff.1 hB z
  have hinj : ∀ z ∈ upperArc, ∀ z' ∈ upperArc, ((e z).1 : ℂ) = (e z').1 → z = z' :=
    fun z hz z' hz' h =>
      he.injective (Prod.ext (Subtype.ext h) ((hup z hz).trans (hup z' hz').symm))
  have h1 : one ∈ upperArc ∧ one ∈ lowerArc := upperArc_inter_lowerArc.ge (Or.inl rfl)
  have h2 : negOne ∈ upperArc ∧ negOne ∈ lowerArc := upperArc_inter_lowerArc.ge (Or.inr rfl)
  set θ := Complex.arg (e one).1
  set θ' := Complex.arg (e negOne).1
  have hexp : ∀ z, z ∈ lowerArc → (Circle.exp (Complex.arg (e z).1) : ℂ) = (e z).1 := by
    intro z hz
    have := Complex.norm_mul_exp_arg_mul_I ((e z).1 : ℂ)
    rw [(hlow z).2 hz, Complex.ofReal_one, one_mul] at this
    exact (Circle.coe_exp _).trans this
  have hne : θ ≠ θ' := by
    intro h
    have h' := hinj one h1.1 negOne h2.1
      ((hexp one h1.2).symm.trans ((congrArg (fun t => (Circle.exp t : ℂ)) h).trans
        (hexp negOne h2.2)))
    have := congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ).re) h'
    simp [one, negOne] at this
    linarith
  have hlt : |θ - θ'| < 2 * Real.pi := by
    have a1 := Complex.neg_pi_lt_arg ((e one).1 : ℂ)
    have a2 := Complex.arg_le_pi ((e one).1 : ℂ)
    have b1 := Complex.neg_pi_lt_arg ((e negOne).1 : ℂ)
    have b2 := Complex.arg_le_pi ((e negOne).1 : ℂ)
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  set γ : Circle → ℂ := fun u =>
    if 0 ≤ (u : ℂ).im then ((e (toBall u)).1 : ℂ) else (Circle.exp (angle θ θ' u) : ℂ) with hγdef
  have hγc : Continuous γ := by
    refine Continuous.if_le ?_ ?_ continuous_const (by fun_prop) ?_
    · exact continuous_subtype_val.comp (continuous_fst.comp (he.continuous.comp continuous_toBall))
    · unfold angle; fun_prop
    · intro u hu
      have hm : toBall u ∈ upperArc ∩ lowerArc :=
        ⟨⟨Circle.norm_coe u, hu.le⟩, Circle.norm_coe u, hu.ge⟩
      rw [upperArc_inter_lowerArc] at hm
      rcases hm with hm | hm
      · have : (u : ℂ).re = 1 := congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ).re) hm
        rw [hm, ← hexp one h1.2]
        norm_num [angle, this, θ]
      · have : (u : ℂ).re = -1 := by
          have := congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ).re) hm
          simpa [negOne, toBall] using this
        rw [hm, ← hexp negOne h2.2]
        norm_num [angle, this, θ']
  have hmix : ∀ u v : Circle, 0 ≤ (u : ℂ).im → (v : ℂ).im < 0 →
      ((e (toBall u)).1 : ℂ) = Circle.exp (angle θ θ' v) → False := by
    intro u v hu hv h
    have hn : toBall u ∈ lowerArc := (hlow _).1 (by rw [h, Circle.norm_coe])
    have him : (u : ℂ).im = 0 := le_antisymm hn.2 hu
    have hm : toBall u ∈ upperArc ∩ lowerArc := ⟨⟨Circle.norm_coe u, hu⟩, hn⟩
    rw [upperArc_inter_lowerArc] at hm
    have hur : (u : ℂ).re = 1 ∨ (u : ℂ).re = -1 := by
      rcases hm with hm | hm <;>
        [left; right] <;>
        simpa [one, negOne, toBall] using
          congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ).re) hm
    have hang : Circle.exp (angle θ θ' u) = Circle.exp (angle θ θ' v) := by
      refine Circle.ext ?_
      rcases hm with hm | hm
      · have : (u : ℂ).re = 1 := congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ).re) hm
        rw [← h, hm, ← hexp one h1.2]
        norm_num [angle, this, θ]
      · have : (u : ℂ).re = -1 := by
          have := congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ).re) hm
          simpa [negOne, toBall] using this
        rw [← h, hm, ← hexp negOne h2.2]
        norm_num [angle, this, θ']
    have hre := angle_eq_of_exp_eq hne hlt hang
    have := circle_ext hre (by rw [him, zero_mul])
    rw [this] at him
    linarith
  have hγi : Function.Injective γ := by
    intro u v h
    by_cases hu : 0 ≤ (u : ℂ).im <;> by_cases hv : 0 ≤ (v : ℂ).im <;>
      simp only [hγdef, hu, hv, if_true, if_false] at h
    · exact Circle.ext (congrArg Subtype.val
        (hinj (toBall u) ⟨Circle.norm_coe u, hu⟩ (toBall v) ⟨Circle.norm_coe v, hv⟩ h) :)
    · exact (hmix u v hu (not_le.1 hv) h).elim
    · exact (hmix v u hv (not_le.1 hu) h.symm).elim
    · exact circle_ext (angle_eq_of_exp_eq hne hlt (Circle.ext h))
        (le_of_lt (mul_pos_of_neg_of_neg (not_le.1 hu) (not_le.1 hv)))
  obtain ⟨H, hHc, hHinj, hHimg, hHγ⟩ := Jordan.schoenflies (γ := fun ζ : Circle => (ζ : ℂ))
    (γ' := γ) continuous_subtype_val Circle.coe_injective hγc hγi
  have hcell : Jordan.cell (range fun ζ : Circle => (ζ : ℂ)) = Metric.closedBall 0 1 := by
    rw [Jordan.range_coe_circle, Jordan.cell, Jordan.inside_sphere one_pos]
    exact Metric.ball_union_sphere
  rw [hcell] at hHc hHinj hHimg
  have hsub : range γ ⊆ Metric.closedBall (0 : ℂ) 1 := by
    rintro _ ⟨u, rfl⟩
    by_cases hu : 0 ≤ (u : ℂ).im <;> simp only [hγdef, hu, if_true, if_false]
    · exact (e (toBall u)).1.2
    · exact mem_closedBall_zero_iff.2 (Circle.norm_coe _).le
  have hmem : ∀ z : Metric.closedBall (0 : ℂ) 1, H z ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro z
    have hz : H z ∈ Jordan.cell (range γ) := hHimg ▸ mem_image_of_mem H z.2
    exact hz.elim (fun h => Jordan.inside_subset_closedBall hsub h) fun h => hsub h
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hdval : ∀ (z : Metric.closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1),
      H z = γ ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ := fun z hz =>
    hHγ ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
  have hdup : ∀ z ∈ upperArc, H z = ((e z).1 : ℂ) := by
    intro z hz
    rw [hdval z hz.1, hγdef]
    simp only [toBall_mk z hz.1]
    exact if_pos hz.2
  refine ⟨fun z => (⟨H z, hmem z⟩, 1), ?_, ?_, ?_, ?_⟩
  · refine (Continuous.isClosedEmbedding ?_ fun x y h => Subtype.ext ?_).isEmbedding
    · exact ((continuousOn_iff_continuous_domRestrict.1 hHc).subtype_mk _).prodMk continuous_const
    · exact hHinj x.2 y.2 (congrArg (fun p : Metric.closedBall (0 : ℂ) 1 × Circle => (p.1 : ℂ)) h)
  · rintro _ ⟨z, rfl⟩
    exact rfl
  · exact image_congr fun z hz => Prod.ext (Subtype.ext (hdup z hz)) (hup z hz).symm
  · rw [TopManifold.boundary_solidTorus]
    rintro _ ⟨z, hz, rfl⟩
    change ‖H z‖ = 1
    rcases le_or_gt 0 (z : ℂ).im with h | h
    · rw [hdup z ⟨hz.1, h⟩]
      exact (hlow z).2 hz
    · rw [hdval z hz.1, hγdef]
      simp [not_le.2 h]

/-! ### Half discs in the solid torus -/

/-- The height `√(1 - x²) - y` of the point `x + y i` of the disc below the upper semicircle. -/
noncomputable def below (z : Metric.closedBall (0 : ℂ) 1) : ℝ :=
  Real.sqrt (1 - (z : ℂ).re ^ 2) - (z : ℂ).im

theorem below_bounds (z : Metric.closedBall (0 : ℂ) 1) :
    0 ≤ below z ∧ below z ≤ 2 * Real.sqrt (1 - (z : ℂ).re ^ 2) := by
  have h : |(z : ℂ).im| ≤ Real.sqrt (1 - (z : ℂ).re ^ 2) := by
    apply Real.abs_le_sqrt
    have := mem_closedBall_zero_iff.1 z.2
    have h2 : Complex.normSq (z : ℂ) ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (z : ℂ)]
    rw [Complex.normSq_apply] at h2
    nlinarith
  exact ⟨by unfold below; linarith [(abs_le.1 h).2], by unfold below; linarith [(abs_le.1 h).1]⟩

theorem one_sub_re_sq_nonneg (z : Metric.closedBall (0 : ℂ) 1) : 0 ≤ 1 - (z : ℂ).re ^ 2 := by
  have := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans (mem_closedBall_zero_iff.1 z.2))
  nlinarith

/-- The homeomorphism of the disc onto the right half disc `{re ≥ 0}` that takes the upper
semicircle to the diameter. -/
noncomputable def halfPoint (z : Metric.closedBall (0 : ℂ) 1) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨⟨below z / 2, (z : ℂ).re⟩, mem_closedBall_zero_iff.2 (by
    have hb := below_bounds z
    have hs := Real.sq_sqrt (one_sub_re_sq_nonneg z)
    rw [Complex.norm_def, Real.sqrt_le_one, Complex.normSq_mk]
    nlinarith)⟩

theorem continuous_halfPoint : Continuous halfPoint := by
  refine Continuous.subtype_mk ?_ _
  have : Continuous fun z : Metric.closedBall (0 : ℂ) 1 =>
      (below z / 2 : ℝ) + ((z : ℂ).re : ℝ) * Complex.I := by
    unfold below; fun_prop
  exact this.congr fun z => Complex.ext (by simp) (by simp)

theorem injective_halfPoint : Function.Injective halfPoint := by
  intro z w h
  have h' := Subtype.ext_iff.1 h
  have hre : (z : ℂ).re = (w : ℂ).re := congrArg Complex.im h'
  have hb : below z / 2 = below w / 2 := congrArg Complex.re h'
  unfold below at hb
  rw [hre] at hb
  exact Subtype.ext (Complex.ext hre (by linarith))

theorem mem_upperArc_iff (z : Metric.closedBall (0 : ℂ) 1) : z ∈ upperArc ↔ below z = 0 := by
  have hs := Real.sq_sqrt (one_sub_re_sq_nonneg z)
  have hn : ‖(z : ℂ)‖ = 1 ↔ (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    simp only [sq, one_mul]
  simp only [upperArc, mem_ofPred_eq, below, hn]
  constructor
  · rintro ⟨h1, h2⟩
    rw [show 1 - (z : ℂ).re ^ 2 = (z : ℂ).im ^ 2 by linarith, Real.sqrt_sq h2, sub_self]
  · intro h
    have hi : (z : ℂ).im = Real.sqrt (1 - (z : ℂ).re ^ 2) := by linarith
    exact ⟨by rw [hi, hs]; ring, hi ▸ Real.sqrt_nonneg _⟩

theorem norm_halfPoint_eq_one_iff (z : Metric.closedBall (0 : ℂ) 1) :
    ‖(halfPoint z : ℂ)‖ = 1 ↔ z ∈ lowerArc := by
  have hs := Real.sq_sqrt (one_sub_re_sq_nonneg z)
  have hb := below_bounds z
  have hn : ‖(z : ℂ)‖ = 1 ↔ (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    simp only [sq, one_mul]
  have hh : ‖(halfPoint z : ℂ)‖ = 1 ↔ (below z / 2) ^ 2 + (z : ℂ).re ^ 2 = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    simp only [sq, one_mul, halfPoint]
  simp only [lowerArc, mem_ofPred_eq, hn, hh]
  have hr := Real.sqrt_nonneg (1 - (z : ℂ).re ^ 2)
  constructor
  · intro h
    have h' : below z / 2 = Real.sqrt (1 - (z : ℂ).re ^ 2) := by
      nlinarith [mul_self_nonneg (below z / 2 - Real.sqrt (1 - (z : ℂ).re ^ 2))]
    have hi : (z : ℂ).im = -Real.sqrt (1 - (z : ℂ).re ^ 2) := by unfold below at h'; linarith
    exact ⟨by rw [hi, neg_sq, hs]; ring, by linarith⟩
  · rintro ⟨h1, h2⟩
    have hi : Real.sqrt (1 - (z : ℂ).re ^ 2) = -(z : ℂ).im := by
      rw [show 1 - (z : ℂ).re ^ 2 = (-(z : ℂ).im) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
    have : below z / 2 = Real.sqrt (1 - (z : ℂ).re ^ 2) := by unfold below; linarith
    rw [this, hs]; ring

/-- The meridian disc has a candidate boundary compressing disc, so the condition on it is not
empty. -/
theorem exists_candidate_meridianDisc :
    ∃ e : Metric.closedBall (0 : ℂ) 1 → Metric.closedBall (0 : ℂ) 1 × Circle, IsEmbedding e ∧
      e ⁻¹' SolidTorus.spanningDisc = upperArc ∧
      e ⁻¹' TopManifold.boundary 3 (Metric.closedBall (0 : ℂ) 1 × Circle) = lowerArc := by
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨fun z => (halfPoint z, Circle.exp (below z)), ?_, ?_, ?_⟩
  · refine (Continuous.isClosedEmbedding ?_ fun x y h => injective_halfPoint ?_).isEmbedding
    · exact continuous_halfPoint.prodMk (by unfold below; fun_prop)
    · exact congrArg Prod.fst h
  · ext z
    rw [mem_upperArc_iff]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
      have hb := below_bounds z
      have h2 : Real.sqrt (1 - (z : ℂ).re ^ 2) ≤ 1 :=
        Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (z : ℂ).re])
      have hp := Real.pi_gt_three
      have h0 : (m : ℝ) < 1 := by nlinarith
      have h1 : (-1 : ℝ) < m := by nlinarith
      have : m = 0 := by
        have h0' : m < 1 := by exact_mod_cast h0
        have h1' : -1 < m := by exact_mod_cast h1
        omega
      rw [hm, this]; simp
    · change Circle.exp (below z) = 1
      rw [h, Circle.exp_zero]
  · rw [TopManifold.boundary_solidTorus]
    ext z
    exact norm_halfPoint_eq_one_iff z

/-! ### The diameter annulus -/

/-- The annulus `{re z = 0}` of the solid torus. -/
def diameterAnnulus : Set (Metric.closedBall (0 : ℂ) 1 × Circle) := {p | (p.1 : ℂ).re = 0}

/-- The diameter annulus is boundary compressible: a half disc is a boundary compressing disc. -/
theorem not_isDiscBoundaryIncompressible_diameterAnnulus :
    ¬ IsDiscBoundaryIncompressible diameterAnnulus := by
  intro h
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have he : IsEmbedding fun z => (halfPoint z, (1 : Circle)) :=
    (Continuous.isClosedEmbedding (continuous_halfPoint.prodMk continuous_const)
      fun x y h => injective_halfPoint (congrArg Prod.fst h)).isEmbedding
  obtain ⟨d, hd, hdS, hdu, hdl⟩ := h _ he
    (by
      ext z
      rw [mem_upperArc_iff]
      change below z / 2 = 0 ↔ below z = 0
      constructor <;> intro h <;> linarith)
    (by
      rw [TopManifold.boundary_solidTorus]
      ext z
      exact norm_halfPoint_eq_one_iff z)
  rw [TopManifold.boundary_solidTorus] at hdl
  -- on the lower arc the height is `1` or `-1`
  have hval : ∀ z ∈ lowerArc, ((d z).1 : ℂ).im = 1 ∨ ((d z).1 : ℂ).im = -1 := by
    intro z hz
    have h1 : ‖((d z).1 : ℂ)‖ = 1 := hdl (mem_image_of_mem d hz)
    have h2 : ((d z).1 : ℂ).re = 0 := hdS (mem_range_self z)
    refine (abs_eq one_pos.le).1 ?_
    exact ((Complex.abs_im_eq_norm).2 h2).trans h1
  have hg : Continuous fun z => ((d z).1 : ℂ).im := by
    have := hd.continuous
    fun_prop
  -- hence it is constant there
  have hconst : ∀ z ∈ lowerArc, ∀ w ∈ lowerArc, ((d z).1 : ℂ).im = ((d w).1 : ℂ).im := by
    intro z hz w hw
    rcases hval z hz with a | a <;> rcases hval w hw with b | b
    · rw [a, b]
    · obtain ⟨v, hv, hv0⟩ := isArc_lowerArc.isPreconnected.intermediate_value hw hz hg.continuousOn
        (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
      rcases hval v hv with c | c <;> simp only [c] at hv0 <;> norm_num at hv0
    · obtain ⟨v, hv, hv0⟩ := isArc_lowerArc.isPreconnected.intermediate_value hz hw hg.continuousOn
        (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
      rcases hval v hv with c | c <;> simp only [c] at hv0 <;> norm_num at hv0
    · rw [a, b]
  -- the two ends of the upper arc go to the two ends of the diameter
  have h1 : one ∈ upperArc ∧ one ∈ lowerArc := upperArc_inter_lowerArc.ge (Or.inl rfl)
  have h2 : negOne ∈ upperArc ∧ negOne ∈ lowerArc := upperArc_inter_lowerArc.ge (Or.inr rfl)
  have hne : d one ≠ d negOne := fun h => by
    have := congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ).re) (hd.injective h)
    simp [one, negOne] at this
    linarith
  have hform : ∀ z, z ∈ upperArc → z ∈ lowerArc → (d z).2 = 1 ∧ ((d z).1 : ℂ).re = 0 := by
    intro z hz _
    obtain ⟨w, -, hw⟩ := hdu.le (mem_image_of_mem d hz)
    exact ⟨(congrArg Prod.snd hw).symm, hdS (mem_range_self z)⟩
  refine hne (Prod.ext (Subtype.ext (Complex.ext ?_ ?_)) ?_)
  · rw [(hform _ h1.1 h1.2).2, (hform _ h2.1 h2.2).2]
  · exact hconst _ h1.2 _ h2.2
  · rw [(hform _ h1.1 h1.2).1, (hform _ h2.1 h2.2).1]

/-! ### The vertical annulus -/

/-- The vertical annulus `{1} × [0, 1] × S¹` of the thickened torus `(S¹ × [0, 1]) × S¹` is
incompressible and boundary-incompressible, although the arc `{1} × [0, 1] × {1}` across it cuts off
no disc from it: no boundary compressing disc contains that arc. -/
theorem isDiscBoundaryIncompressible_verticalAnnulus :
    (IsIncompressible ThickenedTorus.verticalAnnulus ∧
      IsDiscBoundaryIncompressible ThickenedTorus.verticalAnnulus) ∧
      ¬ ∃ d : Metric.closedBall (0 : ℂ) 1 → (Circle × Icc (0 : ℝ) 1) × Circle, IsEmbedding d ∧
        range d ⊆ ThickenedTorus.verticalAnnulus ∧
          d '' upperArc = {p | p.1.1 = 1 ∧ p.2 = 1} ∧
            d '' lowerArc ⊆ TopManifold.boundary 3 ((Circle × Icc (0 : ℝ) 1) × Circle) :=
  ⟨⟨ThickenedTorus.isIncompressible_verticalAnnulus,
    ThickenedTorus.isDiscBoundaryIncompressible_verticalAnnulus⟩,
    ThickenedTorus.not_exists_disc_of_across⟩

/-! ### Discs -/

/-- A disc with a tubular neighbourhood is essential exactly when it is not isotopic into the
boundary. -/
theorem isEssentialByDiscs_disc_iff (hM : TopManifold.IsTopologicalManifold 3 M) {S : Set M}
    (hS : IsProperlyEmbeddedSurface S) (φ : S ≃ₜ Metric.closedBall (0 : ℂ) 1)
    (hD : ∃ D, IsTubularBoundary S D ∧ IsProperlyEmbeddedSurface D) :
    IsEssentialByDiscs S ↔ ¬ IsIsotopicIntoBoundary S := by
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) := Circle.contractibleSpace_closedBall
  have : ContractibleSpace S := φ.toHomotopyEquiv.contractibleSpace
  constructor
  · rintro ⟨-, -, -, -, h⟩ hiso
    obtain ⟨D, hSD, hDp⟩ := hD
    have hinc := (h D hSD hDp).1
    obtain ⟨x, hx⟩ := hinc.nonempty
    have hc := TubularBoundary.component_of_simplyConnectedSpace hM hS hDp hSD hx
    exact hinc.2.2.2.2.2.2.2.1 x hx ⟨hc.1.elim fun e _ => ⟨e.symm.trans φ⟩, hc.2.2 hiso⟩
  · exact fun h => ⟨hM, hS, ⟨_, (φ.symm ⟨0, by simp⟩).2⟩, hD, fun D hSD hDp =>
      ⟨TubularBoundary.isIncompressible_of_disc hM hS hDp hSD φ h,
        fun _ he h1 h2 => TubularBoundary.exists_disc_of_disc hM hS hDp hSD φ he h1 h2⟩⟩

/-- The meridian disc of the solid torus is essential. -/
theorem isEssentialByDiscs_meridianDisc : IsEssentialByDiscs SolidTorus.spanningDisc := by
  refine (isEssentialByDiscs_disc_iff (S := SolidTorus.spanningDisc)
    TopManifold.isTopologicalManifold_solidTorus
    EssentialSurfaceSanity.isEssentialSurface_meridianDisc.1 SolidTorus.spanningDiscHomeomorph
    ⟨_, ?_, isProperSubmanifold_meridian_double⟩).2
    SolidTorus.not_isIsotopicIntoBoundary_spanningDisc
  rw [show SolidTorus.spanningDisc =
    (univ : Set (Metric.closedBall (0 : ℂ) 1)) ×ˢ ({1} : Set Circle) by
      ext p; simp [SolidTorus.spanningDisc]]
  exact isTubularBoundary_slice

/-- The middle disc of the cylinder, parallel into the boundary, is not essential. -/
theorem not_isEssentialByDiscs_midDisc : ¬ IsEssentialByDiscs BoundaryParallelDisc.disc :=
  fun h => by
  obtain ⟨φ⟩ := BoundaryParallelDisc.nonempty_homeomorph_closedBall
  exact (isEssentialByDiscs_disc_iff h.1 h.2.1 φ h.2.2.2.1).1 h
    (BoundaryParallelDisc.isBoundaryParallel.isIsotopicIntoBoundary fun x hx =>
      (h.2.1.mem_boundary_subtype_iff x).1 hx)

/-! ### Surfaces without boundary -/

/-- A set that misses the boundary has no boundary compressing disc. -/
theorem isDiscBoundaryIncompressible_of_disjoint {S : Set M}
    (h : Disjoint S (TopManifold.boundary 3 M)) : IsDiscBoundaryIncompressible S := by
  intro e _ hS hB
  have h1 : one ∈ upperArc ∧ one ∈ lowerArc := upperArc_inter_lowerArc.ge (Or.inl rfl)
  exact absurd ((Set.ext_iff.1 hB one).2 h1.2)
    (h.notMem_of_mem_left ((Set.ext_iff.1 hS one).2 h1.1))

/-- In a 3-manifold without boundary, a one-sided surface essential tested on discs is
essential. -/
theorem isEssentialSurface_of_isEssentialByDiscs (hB : TopManifold.boundary 3 M = ∅) {S : Set M}
    (h : IsEssentialByDiscs S) (hS : ¬ IsTwoSided S) : IsEssentialSurface S := by
  obtain ⟨hM, hp, hne, ⟨D, hSD, hDp⟩, hall⟩ := h
  exact ⟨hp, hne, fun ht => absurd ht hS, fun _ => ⟨D, hSD, hDp,
    (hall D hSD hDp).1.isLoopIncompressible,
    isBoundaryIncompressible_of_boundary_eq_empty hB D⟩, hM⟩

/-- The Möbius band of the open solid torus is essential and one-sided. -/
theorem isEssentialByDiscs_moebiusBand :
    IsEssentialByDiscs EssentialSurfaceSanity.moebiusBand ∧
      ¬ IsTwoSided EssentialSurfaceSanity.moebiusBand :=
  have h := EssentialSurfaceSanity.isEssentialSurface_moebiusBand
  ⟨⟨h.2.2.2.2, h.1, h.2.1,
      ⟨moebiusDouble, isTubularBoundary_moebiusBand_moebiusDouble,
        isProperSubmanifold_moebiusDouble⟩,
      fun _ hSD hDp => ⟨TubularBoundary.isIncompressible_moebiusBand hDp hSD,
        isDiscBoundaryIncompressible_of_disjoint
          (by rw [boundary_complex_circle]; exact disjoint_empty _)⟩⟩,
    EssentialSurfaceSanity.not_isTwoSided_moebiusBand⟩

/-- The middle torus of the 3-torus is essential. -/
theorem isEssentialByDiscs_torusSlice :
    IsEssentialByDiscs ((univ : Set (Circle × Circle)) ×ˢ ({1} : Set Circle)) := by
  have hX := exists_chart_torus_plane
  have hM := TopManifold.isTopologicalManifold_prod_circle hX
  refine ⟨hM, isProperSubmanifold_slice hX 1, ⟨((1, 1), 1), mem_univ _, rfl⟩,
    ⟨_, isTubularBoundary_slice, isProperSubmanifold_slice_double hX⟩, fun D hSD hDp => ⟨?_,
      isDiscBoundaryIncompressible_of_disjoint
        (by rw [boundary_prod_circle_eq_empty hX]; exact disjoint_empty _)⟩⟩
  let e : ↥(univ : Set ℂ) ≃ₜ ℝ × ℝ :=
    (Homeomorph.Set.univ ℂ).trans Complex.equivRealProdCLM.toHomeomorph
  let h : Circle × Circle ≃ₜ ↥((univ : Set (Circle × Circle)) ×ˢ ({1} : Set Circle)) :=
    ((Slice.prodSingletonHomeomorph _ (1 : Circle) univ).trans (Homeomorph.Set.univ _)).symm
  exact TubularBoundary.isIncompressible_of_covering hM hDp hSD
    (isPi1Injective_of_retraction (fun p => (p.1, 1)) (by fun_prop) (fun p => ⟨mem_univ _, rfl⟩)
      fun p hp => Prod.ext rfl hp.2.symm)
    convex_univ (noncompact_univ ℂ)
    (((Circle.isCoveringMap_exp.prodMap Circle.isCoveringMap_exp).homeomorph_comp h).comp_homeomorph
      e)
    ((h.surjective.comp (Circle.exp_surjective.prodMap Circle.exp_surjective)).comp e.surjective)

/-- The sphere `S² × {1}` of `S² × S¹` is not essential: spheres are excluded. -/
theorem not_isEssentialByDiscs_sphereSlice :
    ¬ IsEssentialByDiscs
      ((univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ×ˢ ({1} : Set Circle)) := by
  set S := (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ×ˢ ({1} : Set Circle)
  rintro ⟨hM, hS, -, ⟨D, hSD, hDp⟩, h⟩
  let φ : S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (Slice.prodSingletonHomeomorph _ (1 : Circle) univ).trans (Homeomorph.Set.univ _)
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace S := φ.toHomotopyEquiv.simplyConnectedSpace
  have hinc := (h D hSD hDp).1
  obtain ⟨x, hx⟩ := hinc.nonempty
  obtain ⟨⟨ψ, -⟩, -⟩ := TubularBoundary.component_of_simplyConnectedSpace hM hS hDp hSD hx
  exact hinc.2.2.2.2.2.1 x hx ⟨ψ.symm.trans φ⟩

/-- The torus `{‖z‖ = 1}` of the open solid torus. -/
def standardTorus : Set (ℂ × Circle) := {p | ‖p.1‖ = 1}

/-- The standard torus of the open solid torus is not essential: its double is compressible. -/
theorem not_isEssentialByDiscs_standardTorus : ¬ IsEssentialByDiscs standardTorus := fun h =>
  not_isLoopContractible_torus_double
    (h.2.2.2.2 _ isTubularBoundary_standardTorus
      isProperSubmanifold_torus_double).1.isLoopContractible

/-! ### Boundary compressed doubles -/

/-- The double of the diameters of the solid torus is boundary compressible. -/
theorem not_isDiscBoundaryIncompressible_double (ε : C(Circle, Circle)) :
    ¬ IsDiscBoundaryIncompressible (TwistedDiameter.double ε) := fun h =>
  have ⟨e, he, hS, hB, hno⟩ := TwistedDiameter.exists_compressing_disc ε
  hno (h e he hS hB)

/-- The diameter annulus is not essential: the boundaries of its tubular neighbourhoods are
incompressible, and one of them is boundary compressible. -/
theorem not_isEssentialByDiscs_diameterAnnulus :
    (∀ D, IsTubularBoundary diameterAnnulus D → IsProperlyEmbeddedSurface D →
      IsIncompressible D) ∧ ¬ IsEssentialByDiscs diameterAnnulus :=
  ⟨fun _ hSD hDp => TubularBoundary.isIncompressible_diameterAnnulus hDp hSD, fun h =>
    not_isDiscBoundaryIncompressible_double (ContinuousMap.const _ (-1))
      (h.2.2.2.2 _ (by
          have hT := TwistedDiameter.isTubularBoundary (ContinuousMap.const Circle (-1))
          rw [TwistedDiameter.setOf_normal_eq_zero_neg_one] at hT
          exact hT)
        TwistedDiameter.isProperSubmanifold_double_neg_one).2⟩

/-- The compact Möbius band of the closed solid torus is one-sided, properly embedded and
injective on fundamental groups, and not essential: its double is boundary compressible. -/
theorem not_isEssentialByDiscs_compactMoebiusBand :
    (IsProperlyEmbeddedSurface (moebiusBandIn (Metric.closedBall (0 : ℂ) 1)) ∧
      ¬ IsTwoSided (moebiusBandIn (Metric.closedBall (0 : ℂ) 1)) ∧
        IsPi1Injective (moebiusBandIn (Metric.closedBall (0 : ℂ) 1))) ∧
      ¬ IsEssentialByDiscs (moebiusBandIn (Metric.closedBall (0 : ℂ) 1)) :=
  ⟨⟨isProperSubmanifold_moebiusBandIn_closedBall, not_isTwoSided_moebiusBandIn_closedBall,
    isPi1Injective_moebiusBandIn_closedBall⟩, fun h =>
    not_isDiscBoundaryIncompressible_double (ContinuousMap.id _)
      (h.2.2.2.2 _ (by
          have hT := TwistedDiameter.isTubularBoundary (ContinuousMap.id Circle)
          rw [TwistedDiameter.setOf_normal_eq_zero_id] at hT
          exact hT)
        TwistedDiameter.isProperSubmanifold_double_id).2⟩

/-! ### Invariance -/

/-- Homeomorphisms preserve essential surfaces. -/
theorem isEssentialByDiscs_image {N : Type*} [TopologicalSpace N] (f : M ≃ₜ N) {S : Set M}
    (h : IsEssentialByDiscs S) : IsEssentialByDiscs (f '' S) := by
  obtain ⟨hM, hS, hne, ⟨D, hSD, hDp⟩, hall⟩ := h
  refine ⟨hM.of_homeomorph f, hS.image_homeomorph f, hne.image f,
    ⟨f '' D, hSD.image f, hDp.image_homeomorph f⟩, fun D' hSD' hDp' => ?_⟩
  have h1 : IsTubularBoundary S (f.symm '' D') := by
    simpa [image_image] using hSD'.image f.symm
  obtain ⟨hi, hb⟩ := hall _ h1 (hDp'.image_homeomorph f.symm)
  refine ⟨by simpa [image_image] using hi.image f, fun e he hup hlow => ?_⟩
  obtain ⟨d, hd, hdD, hdu, hdl⟩ := hb (f.symm ∘ e) (f.symm.isEmbedding.comp he)
    (by rw [preimage_comp, f.symm.injective.preimage_image, hup])
    (by rw [preimage_comp, TopManifold.preimage_boundary f.symm, hlow])
  refine ⟨f ∘ d, f.isEmbedding.comp hd, ?_, ?_, ?_⟩
  · rw [range_comp]
    simpa [image_image] using image_mono (f := f) hdD
  · rw [image_comp, hdu, ← image_comp, ← Function.comp_assoc]
    simp [Function.comp_def]
  · rintro _ ⟨z, hz, rfl⟩
    show d z ∈ f ⁻¹' TopManifold.boundary 3 N
    rw [TopManifold.preimage_boundary f]
    exact hdl (mem_image_of_mem d hz)

/-- The empty set is not essential. -/
theorem not_isEssentialByDiscs_empty : ¬ IsEssentialByDiscs (∅ : Set M) := fun h =>
  Set.not_nonempty_empty h.2.2.1

/-- The torus in the disjoint union of the 3-torus and a point lies in no 3-manifold. -/
theorem not_isEssentialByDiscs_torusSliceAndPoint :
    ¬ IsEssentialByDiscs EssentialSurfaceSanity.torusSliceAndPoint := fun h =>
  EssentialSurfaceSanity.not_isTopologicalManifold_threeTorus_sum_point h.1

end Manifold3.EssentialByDiscsSanity
