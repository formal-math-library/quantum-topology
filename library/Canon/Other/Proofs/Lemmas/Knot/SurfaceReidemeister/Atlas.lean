import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.FibreCoordinate
import Canon.Other.Proofs.Lemmas.Manifold.InverseWithin
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# An oriented interval bundle over a surface has a fibre atlas

The signed fibre coordinates over the trivialisations are averaged by a partition of unity on the
surface. The average runs through `(-1, 1)` increasingly along each fibre, changes only its sign
with the chart of the surface, and has a smooth inverse, at boundary points and corners too.
-/

noncomputable section

open Set Filter Module Function
open scoped Manifold Topology ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] {p : M → F}

omit [FiniteDimensional ℝ E'] in
/-- The derivative of a real function along a curve in a manifold. -/
theorem hasDerivAt_comp_curve {f : M → ℝ} {γ : ℝ → M} {v : ℝ}
    (hf : MDifferentiableAt J 𝓘(ℝ) f (γ v)) (hγ : MDifferentiableAt 𝓘(ℝ) J γ v) :
    HasDerivAt (fun u => f (γ u))
      (differential J 𝓘(ℝ) f (γ v) (curveVelocity J γ v : E')) v := by
  have h := (hf.hasMFDerivAt.comp v hγ.hasMFDerivAt).2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, modelWithCornersSelf_coe,
    range_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_comp, comp_id, id_eq] at h
  have h' : HasFDerivAt (fun u => f (γ u))
      ((differential J 𝓘(ℝ) f (γ v)).comp (differential 𝓘(ℝ) J γ v)) v :=
    hasFDerivWithinAt_univ.1 h
  exact h'.hasDerivAt

variable [IsManifold J 1 M] [IsManifold I ∞ F] (hp : ContMDiff J I ∞ p)
  (hM : finrank ℝ E' = 3) (o : ManifoldOrientation J M) (L : E ≃L[ℝ] ℝ × ℝ)
  (c : F → FibreCoordinate I J p) (ρ : SmoothPartitionOfUnity F I F univ)

/-- The average of the signed fibre coordinates by a partition of unity. -/
def averageHeight (b : F) (y : M) : ℝ := ∑ᶠ k, ρ k (p y) * (c k).signed o L b y

variable {o L c ρ}

omit hp hM [IsManifold I ∞ F] in
/-- The average is a finite sum over any set of indices containing those with positive weight. -/
theorem averageHeight_eq_sum {b : F} {y : M} {K : Finset F} (hK : ρ.finsupport (p y) ⊆ K) :
    averageHeight o L c ρ b y = ∑ k ∈ K, ρ k (p y) * (c k).signed o L b y := by
  refine finsum_eq_sum_of_support_subset _ fun k hk => hK ?_
  rw [SmoothPartitionOfUnity.mem_finsupport]
  exact left_ne_zero_of_mul hk

variable (hρ : ρ.IsSubordinate fun k => (c k).domain)

include hρ in
omit hp hM [FiniteDimensional ℝ E'] [IsManifold J 1 M] [IsManifold I ∞ F] in
/-- An index with positive weight at a point has that point in its domain. -/
theorem mem_domain_of_mem_finsupport {k x : F} (hk : k ∈ ρ.finsupport x) : x ∈ (c k).domain :=
  hρ k (subset_tsupport _ (by rwa [SmoothPartitionOfUnity.mem_finsupport] at hk))

include hρ in
omit hp hM [IsManifold I ∞ F] in
/-- The average takes values in `(-1, 1)`. -/
theorem averageHeight_mem (b : F) (y : M) : averageHeight o L c ρ b y ∈ Ioo (-1 : ℝ) 1 := by
  rw [averageHeight_eq_sum subset_rfl]
  exact (convex_Ioo (-1 : ℝ) 1).sum_mem (t := ρ.finsupport (p y)) (w := fun k => ρ k (p y))
    (fun k _ => ρ.nonneg k _) (ρ.sum_finsupport (p y) (mem_univ _))
    fun k hk => (c k).signed_mem (mem_domain_of_mem_finsupport hρ hk)

include hρ hp hM in
/-- The average is smooth over the chart at `b`. -/
theorem contMDiffAt_averageHeight {b : F} {y : M} (hyb : p y ∈ (extChartAt I b).source) :
    ContMDiffAt J 𝓘(ℝ) ∞ (averageHeight o L c ρ b) y := by
  have he : averageHeight o L c ρ b =ᶠ[𝓝 y] fun w =>
      ∑ k ∈ ρ.fintsupport (p y), ρ k (p w) * (c k).signed o L b w :=
    (hp.continuous.continuousAt.eventually (ρ.eventually_finsupport_subset (x₀ := p y))).mono
      fun w hw => averageHeight_eq_sum hw
  refine (ContMDiffAt.sum fun k hk => ?_).congr_of_eventuallyEq he
  exact ((ρ k).contMDiff.contMDiffAt.comp y hp.contMDiffAt).mul ((c k).contMDiffAt_signed hp hM
    (hρ k (by rwa [SmoothPartitionOfUnity.mem_fintsupport_iff] at hk)) hyb)

include hp hM in
omit [IsManifold J 1 M] in
/-- Over the chart at `b` there are tangent vectors spanning a unit square below. -/
theorem FibreCoordinate.exists_unit_frame (d : FibreCoordinate I J p) {b : F} {y : M}
    (hy : p y ∈ d.domain) (hyb : p y ∈ (extChartAt I b).source) :
    ∃ za zb zc : E', differential J I p y zc = 0 ∧ differential J 𝓘(ℝ) d.coord y zc = 1 ∧
      Link.planeCross
        (differential I 𝓘(ℝ, ℝ × ℝ) (surfaceCoord I L b) (p y) (differential J I p y za))
        (differential I 𝓘(ℝ, ℝ × ℝ) (surfaceCoord I L b) (p y) (differential J I p y zb)) = 1 := by
  have hb := d.bijective_differential_coordMap (L := L) hp hM hy hyb
  obtain ⟨za, ha⟩ := hb.2 ((1, 0), 0)
  obtain ⟨zb, hb'⟩ := hb.2 ((0, 1), 0)
  obtain ⟨zc, hc⟩ := hb.2 ((0, 0), 1)
  rw [d.differential_coordMap hp hy hyb] at ha hb' hc
  simp only [Prod.mk.injEq] at ha hb' hc
  refine ⟨za, zb, zc, ?_, hc.2, by rw [ha.1, hb'.1]; simp [Link.planeCross]⟩
  obtain ⟨Φ, hΦ⟩ := isInvertible_mfderiv_extChartAt hyb
  have hd : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I b) (p y) :=
    (contMDiffAt_extChartAt' (n := ∞) (by rwa [← extChartAt_source I])).mdifferentiableAt (by simp)
  have he : differential I 𝓘(ℝ, ℝ × ℝ) (surfaceCoord I L b) (p y) (differential J I p y zc) =
      L (Φ (differential J I p y zc)) := by
    rw [differential, show surfaceCoord I L b = L ∘ extChartAt I b from rfl,
      mfderiv_comp (p y) L.differentiableAt.mdifferentiableAt hd, mfderiv_eq_fderiv, L.fderiv, ← hΦ]
    rfl
  exact Φ.map_eq_zero_iff.1 (L.map_eq_zero_iff.1 (he.symm.trans hc.1))

include hρ hp hM in
/-- Each fibre over the chart at `b` is a path along which all signed coordinates increase, and
along which a tangent vector is found from one of them. -/
theorem exists_fibrePath {b x : F} (hxb : x ∈ (extChartAt I b).source) :
    ∃ k₀ ∈ ρ.finsupport x, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ v ∈ Ioo (-1 : ℝ) 1, σ * v ∈ Ioo (-1 : ℝ) 1) ∧
      (∀ y, p y = x → ∃ v ∈ Ioo (-1 : ℝ) 1, (c k₀).lift x (σ * v) = y) ∧
      (∀ v ∈ Ioo (-1 : ℝ) 1,
        MDifferentiableAt 𝓘(ℝ) J (fun u => (c k₀).lift x (σ * u)) v) ∧
      (∀ v ∈ Ioo (-1 : ℝ) 1, ∀ k, x ∈ (c k).domain →
        ∃ d, 0 < d ∧ HasDerivAt (fun u => (c k).signed o L b ((c k₀).lift x (σ * u))) d v) ∧
      ∀ v ∈ Ioo (-1 : ℝ) 1, ∀ z : E',
        differential J I p ((c k₀).lift x (σ * v)) z = 0 →
          z = differential J 𝓘(ℝ) ((c k₀).signed o L b) ((c k₀).lift x (σ * v)) z •
            (curveVelocity J (fun u => (c k₀).lift x (σ * u)) v : E') := by
  obtain ⟨k₀, hk₀⟩ : (ρ.finsupport x).Nonempty := by
    by_contra h
    have h1 := ρ.sum_finsupport x (mem_univ x)
    rw [Finset.not_nonempty_iff_eq_empty.1 h] at h1
    simp at h1
  have hx : x ∈ (c k₀).domain := mem_domain_of_mem_finsupport hρ hk₀
  obtain ⟨σ, hσ, hσs⟩ := (c k₀).exists_sign (o := o) (L := L) hp hM hx hxb
  have hmem : ∀ v ∈ Ioo (-1 : ℝ) 1, σ * v ∈ Ioo (-1 : ℝ) 1 := fun v hv => by
    rcases hσ with rfl | rfl <;> constructor <;> linarith [hv.1, hv.2]
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set P : ℝ → M := fun u => (c k₀).lift x (σ * u) with hP
  have hPp : ∀ v ∈ Ioo (-1 : ℝ) 1, p (P v) = x := fun v hv =>
    (c k₀).proj_lift x hx _ (hmem v hv)
  have hPd : ∀ v ∈ Ioo (-1 : ℝ) 1, MDifferentiableAt 𝓘(ℝ) J P v := fun v hv =>
    (((c k₀).contMDiffAt_lift_right hx (hmem v hv)).comp v
      (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hid : ∀ v ∈ Ioo (-1 : ℝ) 1, (c k₀).signed o L b (P v) = v := fun v hv => by
    rw [hσs _ (hPp v hv), (c k₀).coord_lift x hx _ (hmem v hv), ← mul_assoc, hσσ, one_mul]
  have hvert : ∀ v ∈ Ioo (-1 : ℝ) 1,
      differential J I p (P v) (curveVelocity J P v : E') = 0 := fun v hv => by
    have he : p ∘ P =ᶠ[𝓝 v] fun _ => x :=
      eventually_of_mem (Ioo_mem_nhds hv.1 hv.2) fun u hu => hPp u hu
    have h := mfderiv_comp v (hp.mdifferentiableAt (x := P v) (by simp)) (hPd v hv)
    rw [he.mfderiv_eq, mfderiv_const] at h
    exact (congrArg (fun A : ℝ →L[ℝ] E => A 1) h).symm
  have hone : ∀ v ∈ Ioo (-1 : ℝ) 1,
      differential J 𝓘(ℝ) ((c k₀).signed o L b) (P v) (curveVelocity J P v : E') = 1 :=
    fun v hv => by
      have h := hasDerivAt_comp_curve (((c k₀).contMDiffAt_signed (o := o) (L := L) hp hM
        (by rw [hPp v hv]; exact hx) (by rw [hPp v hv]; exact hxb)).mdifferentiableAt (by simp))
        (hPd v hv)
      exact h.unique ((hasDerivAt_id v).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds hv.1 hv.2) fun u hu => hid u hu))
  refine ⟨k₀, hk₀, σ, hσ, hmem, fun y hy => ?_, hPd, fun v hv k hk => ?_, fun v hv z hz => ?_⟩
  · subst hy
    refine ⟨σ * (c k₀).coord y, ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := (c k₀).coord_mem y hx
      rcases hσ with rfl | rfl <;> constructor <;> linarith
    · rw [← mul_assoc, hσσ, one_mul]
      exact (c k₀).lift_coord y hx
  · have hy₀ : p (P v) ∈ (c k₀).domain := by rw [hPp v hv]; exact hx
    have hy : p (P v) ∈ (c k).domain := by rw [hPp v hv]; exact hk
    have hyb : p (P v) ∈ (extChartAt I b).source := by rw [hPp v hv]; exact hxb
    refine ⟨_, ?_, hasDerivAt_comp_curve
      (((c k).contMDiffAt_signed hp hM hy hyb).mdifferentiableAt (by simp)) (hPd v hv)⟩
    obtain ⟨za, zb, -, -, -, hcr⟩ := (c k).exists_unit_frame (L := L) hp hM hy hyb
    have h1 := (c k₀).positive_signed (o := o) (L := L) hp hM hy₀ hyb za zb _ (hvert v hv)
    rw [(c k).positive_signed (o := o) (L := L) hp hM hy hyb za zb _ (hvert v hv), hone v hv, hcr,
      one_mul, one_mul] at h1
    exact h1.2 one_pos
  · have hy₀ : p (P v) ∈ (c k₀).domain := by rw [hPp v hv]; exact hx
    have hyb : p (P v) ∈ (extChartAt I b).source := by rw [hPp v hv]; exact hxb
    set D := differential J 𝓘(ℝ) ((c k₀).signed o L b) (P v) with hD
    let ζ : E' := curveVelocity J P v
    change z = D z • ζ
    refine sub_eq_zero.1 ((c k₀).eq_zero_of_differential hp hy₀ ?_ ?_)
    · rw [map_sub, map_smul, show differential J I p (P v) ζ = 0 from hvert v hv, smul_zero,
        sub_zero]
      exact hz
    · have h0 : D (z - D z • ζ) = 0 := by
        rw [map_sub, map_smul, show D ζ = 1 from hone v hv, smul_eq_mul, mul_one, sub_self]
      rcases (c k₀).eventually_signed (o := o) (L := L) hp hM hy₀ hyb with ⟨-, he⟩ | ⟨-, he⟩
      · exact (congrArg (fun A : E' →L[ℝ] ℝ => A (z - D z • ζ)) he.mfderiv_eq).symm.trans h0
      · exact neg_eq_zero.1 ((congrArg (fun A : E' →L[ℝ] ℝ => A (z - D z • ζ))
          (he.mfderiv_eq.trans (((c k₀).contMDiffAt_coord hp.continuous
            hy₀).mdifferentiableAt (by simp)).hasMFDerivAt.neg.mfderiv)).symm.trans h0)

include hρ hp hM in
/-- Along each fibre over the chart at `b` the average increases from `-1` to `1`. -/
theorem exists_fibrePath_average {b x : F} (hxb : x ∈ (extChartAt I b).source) :
    ∃ k₀ ∈ ρ.finsupport x, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ v ∈ Ioo (-1 : ℝ) 1, σ * v ∈ Ioo (-1 : ℝ) 1) ∧
      (∀ y, p y = x → ∃ v ∈ Ioo (-1 : ℝ) 1, (c k₀).lift x (σ * v) = y) ∧
      StrictMonoOn (fun u => averageHeight o L c ρ b ((c k₀).lift x (σ * u))) (Ioo (-1 : ℝ) 1) ∧
      (∀ w ∈ Ioo (-1 : ℝ) 1, ∃ v ∈ Ioo (-1 : ℝ) 1,
        averageHeight o L c ρ b ((c k₀).lift x (σ * v)) = w) ∧
      ∀ v ∈ Ioo (-1 : ℝ) 1, ∃ d, 0 < d ∧ ∀ z : E',
        differential J I p ((c k₀).lift x (σ * v)) z = 0 →
          differential J 𝓘(ℝ) (averageHeight o L c ρ b) ((c k₀).lift x (σ * v)) z =
            differential J 𝓘(ℝ) ((c k₀).signed o L b) ((c k₀).lift x (σ * v)) z * d := by
  obtain ⟨k₀, hk₀, σ, hσ, hmem, hall, hPd, hφ, hvec⟩ :=
    exists_fibrePath (o := o) (L := L) hp hM hρ hxb
  have hx : x ∈ (c k₀).domain := mem_domain_of_mem_finsupport hρ hk₀
  set P : ℝ → M := fun u => (c k₀).lift x (σ * u)
  set K := ρ.finsupport x with hK
  have hPp : ∀ v ∈ Ioo (-1 : ℝ) 1, p (P v) = x := fun v hv =>
    (c k₀).proj_lift x hx _ (hmem v hv)
  have hsum : ∀ v ∈ Ioo (-1 : ℝ) 1, averageHeight o L c ρ b (P v) =
      ∑ k ∈ K, ρ k x * (c k).signed o L b (P v) := fun v hv => by
    rw [averageHeight_eq_sum (K := K) (by rw [hPp v hv]), hPp v hv]
  have hder : ∀ v ∈ Ioo (-1 : ℝ) 1, ∃ d, 0 < d ∧
      HasDerivAt (fun u => averageHeight o L c ρ b (P u)) d v := fun v hv => by
    choose! d hd using fun k (hk : k ∈ K) =>
      hφ v hv k (mem_domain_of_mem_finsupport hρ hk)
    refine ⟨∑ k ∈ K, ρ k x * d k, ?_, (HasDerivAt.fun_sum fun k hk =>
      (hd k hk).2.const_mul (ρ k x)).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds hv.1 hv.2) fun u hu => hsum u hu)⟩
    refine Finset.sum_pos' (fun k hk => mul_nonneg (ρ.nonneg k x) (hd k hk).1.le)
      ⟨k₀, hk₀, mul_pos (lt_of_le_of_ne (ρ.nonneg k₀ x) (Ne.symm ?_)) (hd k₀ hk₀).1⟩
    exact (SmoothPartitionOfUnity.mem_finsupport ρ x).1 hk₀
  have hmono : StrictMonoOn (fun u => averageHeight o L c ρ b (P u)) (Ioo (-1 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun v hv => ?_) fun v hv => ?_
    · obtain ⟨d, -, h⟩ := hder v hv
      exact h.continuousAt.continuousWithinAt
    · obtain ⟨d, hd, h⟩ := hder v (interior_subset hv)
      rwa [h.deriv]
  refine ⟨k₀, hk₀, σ, hσ, hmem, hall, hmono, fun w hw => ?_, fun v hv => ?_⟩
  · have hroot : ∀ k ∈ K, ∃ v ∈ Ioo (-1 : ℝ) 1, (c k).signed o L b (P v) = w := fun k hk => by
      have hkx := mem_domain_of_mem_finsupport hρ hk
      obtain ⟨τ, hτ, hτs⟩ := (c k).exists_sign (o := o) (L := L) hp hM hkx hxb
      have hm : τ * w ∈ Ioo (-1 : ℝ) 1 := by
        rcases hτ with rfl | rfl <;> constructor <;> linarith [hw.1, hw.2]
      obtain ⟨v, hv, he⟩ := hall _ ((c k).proj_lift x hkx _ hm)
      refine ⟨v, hv, ?_⟩
      show (c k).signed o L b ((c k₀).lift x (σ * v)) = w
      rw [he, hτs _ ((c k).proj_lift x hkx _ hm), (c k).coord_lift x hkx _ hm]
      rcases hτ with rfl | rfl <;> ring
    choose! r hr using hroot
    obtain ⟨k₁, hk₁, hmin⟩ := K.exists_min_image r ⟨k₀, hk₀⟩
    obtain ⟨k₂, hk₂, hmax⟩ := K.exists_max_image r ⟨k₀, hk₀⟩
    have hmonok : ∀ k ∈ K, MonotoneOn (fun u => (c k).signed o L b (P u)) (Ioo (-1 : ℝ) 1) :=
      fun k hk => by
        refine (strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun v hv => ?_)
          fun v hv => ?_).monotoneOn
        · obtain ⟨d, -, h⟩ := hφ v hv k (mem_domain_of_mem_finsupport hρ hk)
          exact h.continuousAt.continuousWithinAt
        · obtain ⟨d, hd, h⟩ := hφ v (interior_subset hv) k (mem_domain_of_mem_finsupport hρ hk)
          rwa [h.deriv]
    have hone := ρ.sum_finsupport x (mem_univ x)
    have hw' : w = ∑ k ∈ K, ρ k x * w := by rw [← Finset.sum_mul, hone, one_mul]
    have h₁ : averageHeight o L c ρ b (P (r k₁)) ≤ w := by
      rw [hsum _ (hr k₁ hk₁).1, hw']
      refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (ρ.nonneg k x)
      exact (hmonok k hk (hr k₁ hk₁).1 (hr k hk).1 (hmin k hk)).trans_eq (hr k hk).2
    have h₂ : w ≤ averageHeight o L c ρ b (P (r k₂)) := by
      rw [hsum _ (hr k₂ hk₂).1, hw']
      refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (ρ.nonneg k x)
      exact (hr k hk).2.ge.trans (hmonok k hk (hr k hk).1 (hr k₂ hk₂).1 (hmax k hk))
    have hcont : ContinuousOn (fun u => averageHeight o L c ρ b (P u)) (Icc (r k₁) (r k₂)) :=
      fun u hu => by
        obtain ⟨d, -, h⟩ := hder u ⟨(hr k₁ hk₁).1.1.trans_le hu.1, hu.2.trans_lt (hr k₂ hk₂).1.2⟩
        exact h.continuousAt.continuousWithinAt
    obtain ⟨v, hv, hve⟩ := intermediate_value_Icc (hmax k₁ hk₁) hcont ⟨h₁, h₂⟩
    exact ⟨v, ⟨(hr k₁ hk₁).1.1.trans_le hv.1, hv.2.trans_lt (hr k₂ hk₂).1.2⟩, hve⟩
  · obtain ⟨d, hd, h⟩ := hder v hv
    refine ⟨d, hd, fun z hz => ?_⟩
    have hyb : p (P v) ∈ (extChartAt I b).source := by rw [hPp v hv]; exact hxb
    have he : differential J 𝓘(ℝ) (averageHeight o L c ρ b) (P v)
        (curveVelocity J P v : E') = d :=
      (hasDerivAt_comp_curve ((contMDiffAt_averageHeight hp hM hρ hyb).mdifferentiableAt (by simp))
        (hPd v hv)).unique h
    let ζ : E' := curveVelocity J P v
    have hz' : z = differential J 𝓘(ℝ) ((c k₀).signed o L b) (P v) z • ζ := hvec v hv z hz
    show differential J 𝓘(ℝ) (averageHeight o L c ρ b) (P v) z =
      differential J 𝓘(ℝ) ((c k₀).signed o L b) (P v) z * d
    conv_lhs => rw [hz']
    rw [map_smul, show differential J 𝓘(ℝ) (averageHeight o L c ρ b) (P v) ζ = d from he,
      smul_eq_mul]

include hρ hp hM in
/-- The chart at `b` and the average are positively oriented coordinates. -/
theorem positive_averageHeight {b : F} {y : M} (hyb : p y ∈ (extChartAt I b).source)
    (za zb zc : E') (hzc : differential J I p y zc = 0) :
    IsPositiveFrame (o.orient y) (fun k => ![za, zb, zc] (Fin.cast hM k)) ↔
      0 < Link.planeCross
          (differential I 𝓘(ℝ, ℝ × ℝ) (surfaceCoord I L b) (p y) (differential J I p y za))
          (differential I 𝓘(ℝ, ℝ × ℝ) (surfaceCoord I L b) (p y) (differential J I p y zb)) *
        differential J 𝓘(ℝ) (averageHeight o L c ρ b) y zc := by
  obtain ⟨k₀, hk₀, σ, -, -, hall, -, -, hlin⟩ :=
    exists_fibrePath_average (o := o) (L := L) hp hM hρ hyb
  obtain ⟨v, hv, hve⟩ := hall y rfl
  obtain ⟨d, hd, hlin⟩ := hlin v hv
  rw [hve] at hlin
  rw [(c k₀).positive_signed hp hM (mem_domain_of_mem_finsupport hρ hk₀) hyb za zb zc hzc,
    hlin zc hzc, ← mul_assoc, mul_pos_iff_of_pos_right hd]

include hρ hp hM in
/-- At a common point the averages for two charts differ at most in sign. -/
theorem averageHeight_compat {b b' : F} {y : M} (hyb : p y ∈ (extChartAt I b).source)
    (hyb' : p y ∈ (extChartAt I b').source) :
    averageHeight o L c ρ b' y = averageHeight o L c ρ b y ∨
      averageHeight o L c ρ b' y = -averageHeight o L c ρ b y := by
  obtain ⟨k₀, hk₀⟩ : (ρ.finsupport (p y)).Nonempty := by
    by_contra h
    have h1 := ρ.sum_finsupport (p y) (mem_univ (p y))
    rw [Finset.not_nonempty_iff_eq_empty.1 h] at h1
    simp at h1
  obtain ⟨za, zb, -, -, -, hcr⟩ :=
    (c k₀).exists_unit_frame (L := L) hp hM (mem_domain_of_mem_finsupport hρ hk₀) hyb
  have hswap : ∀ u w : ℝ × ℝ, Link.planeCross w u = -Link.planeCross u w := fun u w => by
    simp only [Link.planeCross]
    ring
  set q := Link.planeCross
    (differential I 𝓘(ℝ, ℝ × ℝ) (surfaceCoord I L b') (p y) (differential J I p y za))
    (differential I 𝓘(ℝ, ℝ × ℝ) (surfaceCoord I L b') (p y) (differential J I p y zb)) with hq
  have hk : ∀ k, p y ∈ (c k).domain → q ≠ 0 ∧
      (c k).signed o L b' y = (if 0 < q then 1 else -1) * (c k).signed o L b y := fun k hk => by
    obtain ⟨-, -, zc, hzc, hone, -⟩ := (c k).exists_unit_frame (L := L) hp hM hk hyb
    have sgn : ∀ b'' : F, p y ∈ (extChartAt I b'').source →
        ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ (c k).signed o L b'' y = τ * (c k).coord y ∧
          differential J 𝓘(ℝ) ((c k).signed o L b'') y zc = τ := fun b'' hb'' => by
      rcases (c k).eventually_signed (o := o) (L := L) hp hM hk hb'' with ⟨-, he⟩ | ⟨-, he⟩
      · refine ⟨1, .inl rfl, by rw [one_mul]; exact he.self_of_nhds, ?_⟩
        exact (congrArg (fun A : E' →L[ℝ] ℝ => A zc) he.mfderiv_eq).trans hone
      · refine ⟨-1, .inr rfl, by rw [neg_one_mul]; exact he.self_of_nhds, ?_⟩
        refine (congrArg (fun A : E' →L[ℝ] ℝ => A zc) (he.mfderiv_eq.trans
          (((c k).contMDiffAt_coord hp.continuous hk).mdifferentiableAt
            (by simp)).hasMFDerivAt.neg.mfderiv)).trans ?_
        exact congrArg Neg.neg hone
    obtain ⟨τ, hτ, hτy, hτd⟩ := sgn b hyb
    obtain ⟨τ', hτ', hτy', hτd'⟩ := sgn b' hyb'
    have h1 := (c k).positive_signed (o := o) (L := L) hp hM hk hyb za zb zc hzc
    rw [(c k).positive_signed (o := o) (L := L) hp hM hk hyb' za zb zc hzc, hcr, hτd, hτd',
      ← hq] at h1
    have h2 := (c k).positive_signed (o := o) (L := L) hp hM hk hyb zb za zc hzc
    rw [(c k).positive_signed (o := o) (L := L) hp hM hk hyb' zb za zc hzc, hτd, hτd',
      hswap, ← hq, hswap (differential I 𝓘(ℝ, ℝ × ℝ)
        (surfaceCoord I L b) (p y) (differential J I p y za)), hcr] at h2
    have hne : q ≠ 0 := fun h0 => by
      rcases hτ with rfl | rfl
      · norm_num [h0] at h1
      · norm_num [h0] at h2
    refine ⟨hne, ?_⟩
    rw [hτy, hτy']
    rcases hne.lt_or_gt with hlt | hlt
    · rw [if_neg (not_lt.2 hlt.le)]
      rcases hτ with rfl | rfl <;> rcases hτ' with rfl | rfl <;>
        first | ring1 | (exfalso; revert h1 h2; norm_num [hlt, not_lt.2 hlt.le])
    · rw [if_pos hlt]
      rcases hτ with rfl | rfl <;> rcases hτ' with rfl | rfl <;>
        first | ring1 | (exfalso; revert h1 h2; norm_num [hlt, not_lt.2 hlt.le])
  have hsum : averageHeight o L c ρ b' y =
      (if 0 < q then 1 else -1) * averageHeight o L c ρ b y := by
    rw [averageHeight_eq_sum subset_rfl, averageHeight_eq_sum subset_rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk' => ?_
    rw [(hk k (mem_domain_of_mem_finsupport hρ hk')).2]
    ring
  rw [hsum]
  split_ifs <;> simp

include hρ hp hM in
/-- The projection and the average separate tangent vectors over the chart. -/
theorem eq_zero_of_differential_averageHeight {b : F} {y : M}
    (hyb : p y ∈ (extChartAt I b).source) {z : E'} (h1 : differential J I p y z = 0)
    (h2 : differential J 𝓘(ℝ) (averageHeight o L c ρ b) y z = 0) : z = 0 := by
  obtain ⟨k₀, hk₀, σ, -, -, hall, -, -, hlin⟩ :=
    exists_fibrePath_average (o := o) (L := L) hp hM hρ hyb
  obtain ⟨v, hv, hve⟩ := hall y rfl
  obtain ⟨d, hd, hlin⟩ := hlin v hv
  rw [hve] at hlin
  have hy := mem_domain_of_mem_finsupport hρ hk₀
  refine (c k₀).eq_zero_of_differential hp hy h1 ?_
  have h0 : differential J 𝓘(ℝ) ((c k₀).signed o L b) y z = 0 :=
    ((mul_eq_zero.1 ((hlin z h1).symm.trans h2)).resolve_right hd.ne')
  rcases (c k₀).eventually_signed (o := o) (L := L) hp hM hy hyb with ⟨-, he⟩ | ⟨-, he⟩
  · exact (congrArg (fun A : E' →L[ℝ] ℝ => A z) he.mfderiv_eq).symm.trans h0
  · exact neg_eq_zero.1 ((congrArg (fun A : E' →L[ℝ] ℝ => A z) (he.mfderiv_eq.trans
      (((c k₀).contMDiffAt_coord hp.continuous hy).mdifferentiableAt
        (by simp)).hasMFDerivAt.neg.mfderiv)).symm.trans h0)

include hρ hp hM in
/-- The projection and the average map a space over the chart bijectively to the product. -/
theorem existsUnique_averageHeight {b x : F} (hxb : x ∈ (extChartAt I b).source) {w : ℝ}
    (hw : w ∈ Ioo (-1 : ℝ) 1) : ∃! y, p y = x ∧ averageHeight o L c ρ b y = w := by
  obtain ⟨k₀, hk₀, σ, -, hmem, hall, hmono, hsurj, -⟩ :=
    exists_fibrePath_average (o := o) (L := L) hp hM hρ hxb
  obtain ⟨v, hv, hve⟩ := hsurj w hw
  refine ⟨_, ⟨(c k₀).proj_lift x (mem_domain_of_mem_finsupport hρ hk₀) _ (hmem v hv), hve⟩, ?_⟩
  rintro y ⟨hy, hyw⟩
  obtain ⟨u, hu, rfl⟩ := hall y hy
  rw [hmono.injOn hu hv (hyw.trans hve.symm)]

include hρ hp hM in
/-- A continuous inverse of the projection with the average is smooth. -/
theorem contMDiffOn_averageHeight_inverse [IsManifold J ∞ M] [FiniteDimensional ℝ E] {b : F}
    {U : Set F} (hU : IsOpen U) (hUb : U ⊆ (extChartAt I b).source) {g : F × ℝ → M}
    (hg : ∀ x ∈ U, ∀ w ∈ Ioo (-1 : ℝ) 1,
      p (g (x, w)) = x ∧ averageHeight o L c ρ b (g (x, w)) = w) :
    ContMDiffOn (I.prod 𝓘(ℝ)) J ∞ g (U ×ˢ Ioo (-1 : ℝ) 1) := by
  have hs : IsOpen (p ⁻¹' U) := hU.preimage hp.continuous
  have hsmooth : ∀ y ∈ p ⁻¹' U,
      ContMDiffAt J (I.prod 𝓘(ℝ)) ∞ (fun w => (p w, averageHeight o L c ρ b w)) y := fun y hy =>
    hp.contMDiffAt.prodMk (contMDiffAt_averageHeight hp hM hρ (hUb hy))
  refine contMDiffOn_of_rightInvOn (f := fun w => (p w, averageHeight o L c ρ b w)) hs
    (hU.prod isOpen_Ioo) (fun y hy => (hsmooth y hy).contMDiffWithinAt) ?_
    (fun z hz => by simpa [(hg z.1 hz.1 z.2 hz.2).1] using hz.1)
    (fun z hz => Prod.ext (hg z.1 hz.1 z.2 hz.2).1 (hg z.1 hz.1 z.2 hz.2).2) fun z hz => ?_
  · rintro ⟨x₀, w₀⟩ ⟨hx₀, hw₀⟩
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨hy₀, hyw₀⟩ := hg x₀ hx₀ w₀ hw₀
    obtain ⟨k₀, hk₀, σ, hσ, hmem, hall, hmono, -, -⟩ :=
      exists_fibrePath_average (o := o) (L := L) hp hM hρ (hUb hx₀)
    obtain ⟨v₀, hv₀, hve⟩ := hall _ hy₀
    have hx₀k := mem_domain_of_mem_finsupport hρ hk₀
    set V := ((c k₀).domain ∩ U) ×ˢ Ioo (-1 : ℝ) 1
    set Q : F × ℝ → M := fun q => (c k₀).lift q.1 (σ * q.2)
    have hQ : ∀ q ∈ V, ContinuousAt Q q ∧ p (Q q) = q.1 := fun q hq =>
      ⟨((c k₀).contMDiffAt_lift hq.1.1 (hmem _ hq.2)).continuousAt.comp
        (f := fun q : F × ℝ => (q.1, σ * q.2)) (by fun_prop),
        (c k₀).proj_lift _ hq.1.1 _ (hmem _ hq.2)⟩
    have hG : ∀ q ∈ V, ContinuousAt (fun q => averageHeight o L c ρ b (Q q)) q := fun q hq =>
      ((contMDiffAt_averageHeight hp hM hρ (hUb (by rw [(hQ q hq).2]; exact hq.1.2))).continuousAt
        ).comp' (hQ q hq).1
    intro N hN
    rw [mem_map]
    have hQN : Q ⁻¹' N ∈ 𝓝 (x₀, v₀) :=
      (hQ (x₀, v₀) ⟨⟨hx₀k, hx₀⟩, hv₀⟩).1.preimage_mem_nhds
        (show N ∈ 𝓝 ((c k₀).lift x₀ (σ * v₀)) by rw [hve]; exact hN)
    rw [nhds_prod_eq] at hQN
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 hQN
    obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1 (inter_mem hB (Ioo_mem_nhds hv₀.1 hv₀.2))
    have hin : ∀ u ∈ Icc (v₀ - ε / 2) (v₀ + ε / 2), u ∈ B ∩ Ioo (-1 : ℝ) 1 := fun u hu =>
      hεB (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
    have hm₁ := hin (v₀ - ε / 2) ⟨le_rfl, by linarith⟩
    have hm₂ := hin (v₀ + ε / 2) ⟨by linarith, le_rfl⟩
    have hlt : averageHeight o L c ρ b (Q (x₀, v₀ - ε / 2)) < w₀ ∧
        w₀ < averageHeight o L c ρ b (Q (x₀, v₀ + ε / 2)) := by
      have h₁ := hmono hm₁.2 hv₀ (by linarith)
      have h₂ := hmono hv₀ hm₂.2 (by linarith)
      simp only [hve, hyw₀] at h₁ h₂
      exact ⟨h₁, h₂⟩
    have he₁ : ∀ᶠ q : F × ℝ in 𝓝 (x₀, w₀),
        averageHeight o L c ρ b (Q (q.1, v₀ - ε / 2)) < q.2 :=
      ((hG (x₀, v₀ - ε / 2) ⟨⟨hx₀k, hx₀⟩, hm₁.2⟩).comp' (f := fun q : F × ℝ => (q.1, v₀ - ε / 2))
        (x := (x₀, w₀)) (by fun_prop)).eventually_lt continuousAt_snd hlt.1
    have he₂ : ∀ᶠ q : F × ℝ in 𝓝 (x₀, w₀),
        q.2 < averageHeight o L c ρ b (Q (q.1, v₀ + ε / 2)) :=
      continuousAt_snd.eventually_lt
        ((hG (x₀, v₀ + ε / 2) ⟨⟨hx₀k, hx₀⟩, hm₂.2⟩).comp' (f := fun q : F × ℝ => (q.1, v₀ + ε / 2))
          (x := (x₀, w₀)) (by fun_prop)) hlt.2
    filter_upwards [he₁, he₂, continuousAt_fst.preimage_mem_nhds (inter_mem hA
      (((c k₀).isOpen_domain.inter hU).mem_nhds ⟨hx₀k, hx₀⟩)),
      continuousAt_snd.preimage_mem_nhds (Ioo_mem_nhds hw₀.1 hw₀.2)] with ⟨x, w⟩ h₁ h₂ hx hw
    have hc : ContinuousOn (fun u => averageHeight o L c ρ b (Q (x, u)))
        (Icc (v₀ - ε / 2) (v₀ + ε / 2)) := fun u hu =>
      ((hG (x, u) ⟨hx.2, (hin u hu).2⟩).comp' (f := fun u => (x, u))
        (by fun_prop)).continuousWithinAt
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc (by linarith) hc ⟨h₁.le, h₂.le⟩
    have heq : g (x, w) = Q (x, u) :=
      (existsUnique_averageHeight hp hM hρ (hUb hx.2.2) hw).unique (hg x hx.2.2 w hw)
        ⟨(hQ (x, u) ⟨hx.2, (hin u hu).2⟩).2, hue⟩
    rw [mem_preimage, heq]
    exact hAB ⟨hx.1, (hin u hu).1⟩
  · obtain ⟨hy, -⟩ := hg z.1 hz.1 z.2 hz.2
    have hyU : p (g z) ∈ U := by rw [show g z = g (z.1, z.2) from rfl, hy]; exact hz.1
    have hyb := hUb hyU
    obtain ⟨k₀, hk₀, -⟩ := exists_fibrePath_average (o := o) (L := L) hp hM hρ hyb
    set A : E' →L[ℝ] E × ℝ :=
      (differential J I p (g z)).prod (differential J 𝓘(ℝ) (averageHeight o L c ρ b) (g z))
    have hd : mfderiv J (I.prod 𝓘(ℝ)) (fun w => (p w, averageHeight o L c ρ b w)) (g z) = A :=
      mfderiv_prodMk (hp.mdifferentiableAt (by simp))
        ((contMDiffAt_averageHeight hp hM hρ hyb).mdifferentiableAt (by simp))
    rw [hd]
    have hi : Injective A := (injective_iff_map_eq_zero _).2 fun v hv =>
      eq_zero_of_differential_averageHeight hp hM hρ hyb (congrArg Prod.fst hv)
        (congrArg Prod.snd hv)
    have hfr : finrank ℝ E' = finrank ℝ (E × ℝ) := by
      have hbij := (c k₀).bijective_differential_coordMap (L := L) hp hM
        (mem_domain_of_mem_finsupport hρ hk₀) hyb
      rw [(LinearEquiv.ofBijective _ (show Bijective (differential J 𝓘(ℝ, (ℝ × ℝ) × ℝ)
        ((c k₀).coordMap L b) (g z)).toLinearMap from hbij)).finrank_eq]
      exact (L.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ)).finrank_eq.symm
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := A.toLinearMap) hfr).1 hi⟩

omit hp hM in
/-- An oriented interval bundle over a surface has a fibre atlas. -/
theorem exists_fibreAtlas [FiniteDimensional ℝ E] [T2Space F] [SecondCountableTopology F]
    [IsManifold J ∞ M] (hF : finrank ℝ E = 2) (hM : finrank ℝ E' = 3)
    (o : ManifoldOrientation J M) {s : F → M} (hp : IsIntervalBundleWithZeroSection I J p s) :
    Nonempty (FibreAtlas I J hM o p) := by
  classical
  obtain ⟨hps, -⟩ := id hp
  choose c hc using hp.exists_fibreCoordinate
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace F := ChartedSpace.locallyCompactSpace H F
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun k => (c k).domain) (fun k => (c k).isOpen_domain)
    fun x _ => mem_iUnion.2 ⟨x, hc x⟩
  let L : E ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp [hF])
  let base : F → Set F := fun b => (extChartAt I b).source
  have hopen : ∀ b, IsOpen (base b) := isOpen_extChartAt_source
  have hmem : ∀ b, b ∈ base b := mem_extChartAt_source
  have hsub : ∀ b, base b ⊆ (extChartAt I b).source := fun _ => subset_rfl
  let point : F → F → ℝ → M := fun b x w =>
    if h : ∃ y, p y = x ∧ averageHeight o L c ρ b y = w then h.choose else s x
  have hpoint : ∀ b, ∀ x ∈ base b, ∀ w ∈ Ioo (-1 : ℝ) 1,
      p (point b x w) = x ∧ averageHeight o L c ρ b (point b x w) = w := fun b x hx w hw => by
    have h := (existsUnique_averageHeight (o := o) (L := L) hps hM hρ (hsub b hx) hw).exists
    simp only [point, dif_pos h]
    exact h.choose_spec
  exact ⟨{
    model := L
    base := base
    height := averageHeight o L c ρ
    point := point
    contMDiff_proj := hps
    isOpen_base := hopen
    mem_base := hmem
    base_subset := hsub
    height_mem := fun b y _ => averageHeight_mem hρ b y
    proj_point := fun b x hx w hw => (hpoint b x hx w hw).1
    height_point := fun b x hx w hw => (hpoint b x hx w hw).2
    point_height := fun b y hy =>
      (existsUnique_averageHeight hps hM hρ (hsub b hy) (averageHeight_mem hρ b y)).unique
        (hpoint b _ hy _ (averageHeight_mem hρ b y)) ⟨rfl, rfl⟩
    contMDiffOn_height := fun b y hy =>
      (contMDiffAt_averageHeight hps hM hρ (hsub b hy)).contMDiffWithinAt
    contMDiffOn_point := fun b => contMDiffOn_averageHeight_inverse hps hM hρ (hopen b) (hsub b)
      (g := fun z => point b z.1 z.2) (hpoint b)
    height_compat := fun b b' y hy hy' =>
      averageHeight_compat hps hM hρ (hsub b hy) (hsub b' hy')
    positive := fun b y hy za zb zc hzc =>
      positive_averageHeight hps hM hρ (hsub b hy) za zb zc hzc }⟩

end Canon
