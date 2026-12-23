import Canon.Lemmas.Knot.HandleSurface
import Canon.Lemmas.Knot.SeifertSphere
import Canon.Lemmas.Knot.SeifertBoundary
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.TypeCircle
import Canon.Lemmas.Surface.TypeGenus
import Canon.Surface.Curve

/-!
# The handle surface capped by a disc, and doubled

The torus with one hole `Knot.handleSurface` is bounded by the unit circle of the plane.  Lifted
to `ℝ³ × ℝ` it is closed up either by a lifted copy of the flat unit disc or by a second lifted
copy of itself.  The common edge is a simple closed curve, and its two sides are a torus with one
hole and a disc, respectively two tori with one hole.

## Main results

* `Surface.isSimpleClosedCurve_capEdge`, `Surface.isSimpleClosedCurve_doubleEdge`.
* `Surface.eq_or_eq_of_isClosed_cover`: two connected sides determine every closed cover with the
  same intersection.
* `Surface.capped_cover_eq`: the sides of the edge of the capped surface.
-/

open Set Topology

noncomputable section

namespace Surface

/-- If the two sides of `c` are preconnected off `c`, every closed cover that meets in `c` and has
points off `c` on both sides consists of these two sides. -/
theorem eq_or_eq_of_isClosed_cover {X : Type*} [TopologicalSpace X] {c A₀ B₀ A B : Set X}
    (hu₀ : A₀ ∪ B₀ = univ) (hi₀ : A₀ ∩ B₀ = c) (hA₀ : IsPreconnected (A₀ \ c))
    (hB₀ : IsPreconnected (B₀ \ c)) (hA : IsClosed A) (hB : IsClosed B)
    (hu : A ∪ B = univ) (hi : A ∩ B = c) (hneA : ¬ A ⊆ c) (hneB : ¬ B ⊆ c) :
    (A = A₀ ∧ B = B₀) ∨ (A = B₀ ∧ B = A₀) := by
  have hside : ∀ S : Set X, IsPreconnected (S \ c) → S \ c ⊆ A ∨ S \ c ⊆ B := by
    intro S hS
    by_contra hne
    push Not at hne
    obtain ⟨⟨a, ha, haA⟩, ⟨b, hb, hbB⟩⟩ := And.intro (not_subset.1 hne.1) (not_subset.1 hne.2)
    have hcov : S \ c ⊆ A ∪ B := hu.symm ▸ subset_univ _
    obtain ⟨x, hxS, hxA, hxB⟩ := isPreconnected_closed_iff.1 hS A B hA hB hcov
      ⟨b, hb, (hcov hb).resolve_right hbB⟩ ⟨a, ha, (hcov ha).resolve_left haA⟩
    exact hxS.2 (hi ▸ ⟨hxA, hxB⟩)
  have hsplit : ∀ {P Q R T : Set X}, P ∪ Q = univ → P ∩ Q = c → R ∪ T = univ → R ∩ T = c →
      R \ c ⊆ P → T \ c ⊆ Q → P = R := by
    intro P Q R T hPQ hPQc hRT hRTc hR hT
    apply Subset.antisymm
    · intro x hx
      by_contra hxR
      have hxc : x ∉ c := fun h => hxR (hRTc.symm ▸ h : x ∈ R ∩ T).1
      have hxT : x ∈ T := (hRT.symm ▸ mem_univ x : x ∈ R ∪ T).resolve_left hxR
      exact hxc (hPQc ▸ ⟨hx, hT ⟨hxT, hxc⟩⟩)
    · intro x hx
      by_cases hxc : x ∈ c
      · exact (hPQc.symm ▸ hxc : x ∈ P ∩ Q).1
      · exact hR ⟨hx, hxc⟩
  have hc₀ : B₀ ∩ A₀ = c := inter_comm A₀ B₀ ▸ hi₀
  have hu₁ : B₀ ∪ A₀ = univ := union_comm A₀ B₀ ▸ hu₀
  have hc : B ∩ A = c := inter_comm A B ▸ hi
  have hu' : B ∪ A = univ := union_comm A B ▸ hu
  have hall : ∀ S : Set X, A₀ \ c ⊆ S → B₀ \ c ⊆ S → ∀ x ∉ c, x ∈ S := fun S h h' x hx =>
    (hu₀.symm ▸ mem_univ x : x ∈ A₀ ∪ B₀).elim (fun hm => h ⟨hm, hx⟩) fun hm => h' ⟨hm, hx⟩
  rcases hside A₀ hA₀ with h | h <;> rcases hside B₀ hB₀ with h' | h'
  · refine absurd (fun x hx => ?_) hneB
    by_contra hxc
    exact hxc (hi ▸ ⟨hall A h h' x hxc, hx⟩)
  · exact Or.inl ⟨hsplit hu hi hu₀ hi₀ h h', hsplit hu' hc hu₁ hc₀ h' h⟩
  · exact Or.inr ⟨hsplit hu hi hu₁ hc₀ h' h, hsplit hu' hc hu₀ hi₀ h h'⟩
  · refine absurd (fun x hx => ?_) hneA
    by_contra hxc
    exact hxc (hi ▸ ⟨hx, hall B h h' x hxc⟩)

/-- The handle surface closed up by a flat disc, in `ℝ³ × ℝ`. -/
def cappedHandle : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {p | (p.1 ∈ Knot.handleSurface ∧ p.2 = -(p.1 2)) ∨
    (p.1 2 = 0 ∧ p.2 = p.1 0 ^ 2 + p.1 1 ^ 2 - 1 ∧ p.1 0 ^ 2 + p.1 1 ^ 2 ≤ 1)}

/-- Two copies of the handle surface with their boundaries identified, in `ℝ³ × ℝ`. -/
def doubledHandle : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {p | p.1 ∈ Knot.handleSurface ∧ |p.2| = -(p.1 2)}

/-- The edge between the handle and the disc. -/
def capEdge : Set cappedHandle := {p | p.1.2 = 0}

/-- The edge between the two handles. -/
def doubleEdge : Set doubledHandle := {p | p.1.2 = 0}

/-- A point of the handle surface in the plane of its boundary lies on the unit circle. -/
theorem handleSurface_rim {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ Knot.handleSurface)
    (hz : q 2 = 0) : q 0 ^ 2 + q 1 ^ 2 = 1 :=
  (Knot.handleFun_eq_zero_and_iff.1 ⟨hq.1, hz⟩).1

/-- A point of the unit circle of the plane lies on the handle surface. -/
theorem rim_mem_handleSurface {q : EuclideanSpace ℝ (Fin 3)} (h : q 0 ^ 2 + q 1 ^ 2 = 1)
    (hz : q 2 = 0) : q ∈ Knot.handleSurface :=
  ⟨(Knot.handleFun_eq_zero_and_iff.2 ⟨h, hz⟩).1, hz.le⟩

/-- A point of the capped surface on the handle side. -/
theorem cappedHandle_nonneg {p : cappedHandle} (h : 0 ≤ p.1.2) :
    p.1.1 ∈ Knot.handleSurface ∧ p.1.2 = -(p.1.1 2) := by
  rcases p.2 with hp | ⟨hz, ht, hr⟩
  · exact hp
  · have hr1 : p.1.1 0 ^ 2 + p.1.1 1 ^ 2 = 1 := by linarith
    exact ⟨rim_mem_handleSurface hr1 hz, by rw [hz, ht, hr1]; norm_num⟩

/-- A point of the capped surface on the side of the disc. -/
theorem cappedHandle_nonpos {p : cappedHandle} (h : p.1.2 ≤ 0) :
    p.1.1 2 = 0 ∧ p.1.2 = p.1.1 0 ^ 2 + p.1.1 1 ^ 2 - 1 ∧
      p.1.1 0 ^ 2 + p.1.1 1 ^ 2 ≤ 1 := by
  rcases p.2 with ⟨hp, ht⟩ | hp
  · have hz : p.1.1 2 = 0 := le_antisymm hp.2 (by linarith)
    have hr := handleSurface_rim hp hz
    exact ⟨hz, by rw [ht, hz, hr]; norm_num, hr.le⟩
  · exact hp

/-- The handle side of the capped surface is the handle surface. -/
def capHandleHomeomorph : ↥{p : cappedHandle | 0 ≤ p.1.2} ≃ₜ ↥Knot.handleSurface where
  toFun p := ⟨p.1.1.1, (cappedHandle_nonneg p.2).1⟩
  invFun q := ⟨⟨(q.1, -(q.1 2)), Or.inl ⟨q.2, rfl⟩⟩, neg_nonneg.2 q.2.2⟩
  left_inv p := Subtype.ext (Subtype.ext (Prod.ext rfl (cappedHandle_nonneg p.2).2.symm))
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.prodMk
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val).neg).subtype_mk
      _).subtype_mk _

/-- The disc side of the capped surface is the flat disc. -/
def capDiscHomeomorph : ↥{p : cappedHandle | p.1.2 ≤ 0} ≃ₜ
    ↥{x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} where
  toFun p := ⟨p.1.1.1, (cappedHandle_nonpos p.2).1, (cappedHandle_nonpos p.2).2.2⟩
  invFun q := ⟨⟨(q.1, q.1 0 ^ 2 + q.1 1 ^ 2 - 1), Or.inr ⟨q.2.1, rfl, q.2.2⟩⟩,
    show q.1 0 ^ 2 + q.1 1 ^ 2 - 1 ≤ 0 by linarith [q.2.2]⟩
  left_inv p := Subtype.ext (Subtype.ext (Prod.ext rfl (cappedHandle_nonpos p.2).2.1.symm))
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.prodMk
    ((((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val).pow 2).add
      (((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val).pow 2)
      |>.sub continuous_const)).subtype_mk _).subtype_mk _

/-- The upper side of the doubled surface is the handle surface. -/
def doubleUpperHomeomorph : ↥{p : doubledHandle | 0 ≤ p.1.2} ≃ₜ ↥Knot.handleSurface where
  toFun p := ⟨p.1.1.1, p.1.2.1⟩
  invFun q := ⟨⟨(q.1, -(q.1 2)), q.2, abs_of_nonneg (neg_nonneg.2 q.2.2)⟩, neg_nonneg.2 q.2.2⟩
  left_inv p := Subtype.ext (Subtype.ext (Prod.ext rfl
    (((abs_of_nonneg p.2).symm.trans p.1.2.2).symm)))
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.prodMk
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val).neg).subtype_mk
      _).subtype_mk _

/-- The lower side of the doubled surface is the handle surface. -/
def doubleLowerHomeomorph : ↥{p : doubledHandle | p.1.2 ≤ 0} ≃ₜ ↥Knot.handleSurface where
  toFun p := ⟨p.1.1.1, p.1.2.1⟩
  invFun q := ⟨⟨(q.1, q.1 2), q.2, abs_of_nonpos q.2.2⟩, q.2.2⟩
  left_inv p := Subtype.ext (Subtype.ext (Prod.ext rfl
    (by linarith [abs_of_nonpos (show p.1.1.2 ≤ 0 from p.2), p.1.2.2])))
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.prodMk
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val)).subtype_mk
      _).subtype_mk _

/-- The unit circle in the plane, lifted to height zero. -/
def edgeLift (z : Circle) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  (!₂[(z : ℂ).re, (z : ℂ).im, 0], 0)

/-- The squares of the coordinates of a point of the circle add up to one. -/
theorem circle_sq_add (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]

/-- The lifted circle is injective and continuous. -/
theorem isEmbedding_edgeLift : IsEmbedding edgeLift := by
  refine (Continuous.isClosedEmbedding ?_ fun z w h => ?_).isEmbedding
  · refine Continuous.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
      continuous_const
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
    · exact continuous_const
  · have h' := congrArg (fun v => v.ofLp) (congrArg Prod.fst h)
    exact Circle.ext (Complex.ext (congrFun h' 0) (congrFun h' 1))

/-- Where a set meets height zero in the unit circle, it does so in a simple closed curve. -/
theorem isSimpleClosedCurve_height_zero {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    (hin : ∀ z, edgeLift z ∈ S)
    (hrim : ∀ p : S, p.1.2 = 0 → p.1.1 0 ^ 2 + p.1.1 1 ^ 2 = 1 ∧ p.1.1 2 = 0) :
    IsSimpleClosedCurve {p : S | p.1.2 = 0} := by
  refine ⟨fun z => ⟨edgeLift z, hin z⟩, isEmbedding_edgeLift.codRestrict S hin, ?_⟩
  ext p
  refine ⟨fun ⟨z, hz⟩ => hz ▸ rfl, fun hp => ?_⟩
  obtain ⟨h1, h2⟩ := hrim p hp
  refine ⟨⟨⟨p.1.1 0, p.1.1 1⟩, mem_sphere_zero_iff_norm.2 ?_⟩, Subtype.ext (Prod.ext ?_ hp.symm)⟩
  · rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h1, Real.sqrt_one]
  · ext i
    fin_cases i <;> simp [edgeLift, h2]

/-- The edge of the capped surface is a simple closed curve. -/
theorem isSimpleClosedCurve_capEdge : IsSimpleClosedCurve capEdge := by
  refine isSimpleClosedCurve_height_zero (fun z => ?_) fun p hp => ?_
  · refine Or.inl ⟨rim_mem_handleSurface ?_ ?_, ?_⟩ <;> simp [edgeLift, circle_sq_add z]
  · obtain ⟨hz, -, -⟩ := cappedHandle_nonpos hp.le
    exact ⟨handleSurface_rim (cappedHandle_nonneg hp.ge).1 hz, hz⟩

/-- The edge of the doubled surface is a simple closed curve. -/
theorem isSimpleClosedCurve_doubleEdge : IsSimpleClosedCurve doubleEdge := by
  refine isSimpleClosedCurve_height_zero (fun z => ?_) fun p hp => ?_
  · refine ⟨rim_mem_handleSurface ?_ ?_, ?_⟩ <;> simp [edgeLift, circle_sq_add z]
  · have hz : p.1.1 2 = 0 := by
      have h := p.2.2
      rw [hp, abs_zero] at h
      linarith
    exact ⟨handleSurface_rim p.2.1 hz, hz⟩

/-- The handle side of the capped surface has genus one. -/
theorem isOfType_capHandle : IsOfType ↥{p : cappedHandle | 0 ≤ p.1.2} 1 1 0 :=
  Knot.isOfType_handleSurface.of_homeomorph capHandleHomeomorph.symm

/-- The disc side of the capped surface has genus zero. -/
theorem isOfType_capDisc : IsOfType ↥{p : cappedHandle | p.1.2 ≤ 0} 0 1 0 :=
  Knot.isOfType_planeDisc.of_homeomorph capDiscHomeomorph.symm

/-- The handle side without the edge is preconnected. -/
theorem isPreconnected_capHandle_diff :
    IsPreconnected ({p : cappedHandle | 0 ≤ p.1.2} \ capEdge) := by
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have h := Knot.isSeifertSurface_unknot_handleSurface.isPreconnected_diff.image
    (fun q => (q, -(q 2))) (by fun_prop)
  convert h using 1
  ext p
  constructor
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    obtain ⟨hm, ht⟩ := cappedHandle_nonneg hx
    refine ⟨x.1.1, ⟨hm, fun hk => hx0 ?_⟩, Prod.ext rfl ht.symm⟩
    show x.1.2 = 0
    rw [ht, (Knot.mem_carrier_unknot_iff.1 hk).2, neg_zero]
  · rintro ⟨q, ⟨hq, hk⟩, rfl⟩
    refine ⟨⟨(q, -(q 2)), Or.inl ⟨hq, rfl⟩⟩, ⟨neg_nonneg.2 hq.2, fun h0 => hk ?_⟩, rfl⟩
    have hz : q 2 = 0 := neg_eq_zero.1 h0
    exact Knot.mem_carrier_unknot_iff.2 ⟨handleSurface_rim hq hz, hz⟩

/-- The disc side without the edge is preconnected. -/
theorem isPreconnected_capDisc_diff :
    IsPreconnected ({p : cappedHandle | p.1.2 ≤ 0} \ capEdge) := by
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have h := (Metric.isPreconnected_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 1)).image
    (fun v => ((!₂[v 0, v 1, 0] : EuclideanSpace ℝ (Fin 3)), v 0 ^ 2 + v 1 ^ 2 - 1))
    (by
      refine Continuous.continuousOn (Continuous.prodMk
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) (by fun_prop))
      fin_cases i <;> fun_prop)
  convert h using 1
  ext p
  constructor
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    obtain ⟨hz, ht, -⟩ := cappedHandle_nonpos hx
    refine ⟨!₂[x.1.1 0, x.1.1 1], ?_, Prod.ext ?_ ?_⟩
    · rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), Surface.norm_sq_fin_two]
      have : x.1.2 < 0 := lt_of_le_of_ne hx hx0
      simp
      linarith
    · ext i
      fin_cases i <;> simp [hz]
    · simp [ht]
  · rintro ⟨v, hv, rfl⟩
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), Surface.norm_sq_fin_two] at hv
    refine ⟨⟨((!₂[v 0, v 1, 0] : EuclideanSpace ℝ (Fin 3)), v 0 ^ 2 + v 1 ^ 2 - 1),
      Or.inr ⟨by simp, by simp, by simpa using hv.le⟩⟩, ⟨?_, ?_⟩, rfl⟩
    · show v 0 ^ 2 + v 1 ^ 2 - 1 ≤ 0
      linarith
    · show v 0 ^ 2 + v 1 ^ 2 - 1 ≠ 0
      linarith

/-- Every closed cover of the capped surface that meets in the edge and has points off the edge
on both sides consists of the handle and the disc. -/
theorem capped_cover_eq {A B : Set cappedHandle} (hA : IsClosed A) (hB : IsClosed B)
    (hu : A ∪ B = univ) (hi : A ∩ B = capEdge) (hneA : ¬ A ⊆ capEdge) (hneB : ¬ B ⊆ capEdge) :
    (A = {p | 0 ≤ p.1.2} ∧ B = {p | p.1.2 ≤ 0}) ∨
      (A = {p | p.1.2 ≤ 0} ∧ B = {p | 0 ≤ p.1.2}) :=
  eq_or_eq_of_isClosed_cover (eq_univ_of_forall fun p => le_total 0 p.1.2)
    (by ext p; exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩)
    isPreconnected_capHandle_diff isPreconnected_capDisc_diff hA hB hu hi hneA hneB

/-- No surface with boundary maps continuously and injectively into the circle. -/
theorem IsOfType.false_of_injective_circle {S : Type*} [TopologicalSpace S] {g n : ℕ}
    (h : IsOfType S g n 0) (f : S → Circle) (hf : Continuous f) (hinj : Function.Injective f) :
    False := by
  obtain ⟨⟨x, hx⟩⟩ := h.setOf_isPlanarAt.connectedSpace.toNonempty
  obtain ⟨e, he⟩ := hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_target (e x) (e.map_source he)
  have hr : 0 < ε / 2 := by linarith
  let γ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v => e x + (ε / 2) • v
  have hγ : ∀ v, ‖v‖ ≤ 1 → γ v ∈ e.target := fun v hv => hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    nlinarith)
  have hγi : Function.Injective γ :=
    fun v w hvw => smul_right_injective _ hr.ne' (add_left_cancel hvw)
  let ι : Circle → Circle := fun z => f (e.symm (γ (circlePlane z)))
  have hι : Continuous ι := hf.comp (e.continuousOn_symm.comp_continuous
    (continuous_const.add (continuous_circlePlane.const_smul (ε / 2)))
    fun z => hγ _ (norm_circlePlane z).le)
  have hιi : Function.Injective ι := fun z w hzw => injective_circlePlane (hγi
    (e.symm.injOn (hγ _ (norm_circlePlane z).le) (hγ _ (norm_circlePlane w).le) (hinj hzw)))
  obtain ⟨z, hz⟩ : f (e.symm (γ 0)) ∈ range ι := by
    rw [Circle.eq_univ_of_continuous_injective (fun z => (⟨ι z, z, rfl⟩ : ↥(range ι)))
      (hι.subtype_mk _) fun a b hab => hιi (congrArg Subtype.val hab)]
    exact mem_univ _
  have h0 := hγi (e.symm.injOn (hγ _ (norm_circlePlane z).le) (hγ 0 (by simp)) (hinj hz))
  simpa [h0] using norm_circlePlane z

/-- No subset of a simple closed curve is a surface with boundary. -/
theorem IsSimpleClosedCurve.not_subset_of_isOfType {X : Type*} [TopologicalSpace X] {c A : Set X}
    (hc : IsSimpleClosedCurve c) {g n : ℕ} (h : IsOfType A g n 0) : ¬ A ⊆ c := by
  intro hA
  obtain ⟨γ, hγ, rfl⟩ := hc
  exact h.false_of_injective_circle (fun a => hγ.toHomeomorph.symm ⟨a.1, hA a.2⟩)
    (hγ.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
    fun a b hab => Subtype.ext
      (congrArg (Subtype.val (p := (· ∈ range γ))) (hγ.toHomeomorph.symm.injective hab))

/-- The sides of the edge of the capped surface, as surfaces with one boundary circle, are the
handle and the disc. -/
theorem capped_types {A B : Set cappedHandle} {g g' : ℕ} (hA : IsClosed A) (hB : IsClosed B)
    (hu : A ∪ B = univ) (hi : A ∩ B = capEdge) (ha : IsOfType A g 1 0) (hb : IsOfType B g' 1 0) :
    (g = 1 ∧ g' = 0) ∨ (g = 0 ∧ g' = 1) := by
  rcases capped_cover_eq hA hB hu hi (isSimpleClosedCurve_capEdge.not_subset_of_isOfType ha)
      (isSimpleClosedCurve_capEdge.not_subset_of_isOfType hb) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨ha.genus_unique isOfType_capHandle, hb.genus_unique isOfType_capDisc⟩
  · exact Or.inr ⟨ha.genus_unique isOfType_capDisc, hb.genus_unique isOfType_capHandle⟩

end Surface
