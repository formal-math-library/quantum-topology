/-
The width of a class of maps of the three-sphere as the manifold and its metric vary.
-/
import Canon.Lemmas.Riemannian.Global.RicciBound
import Canon.Lemmas.Riemannian.Surgery.Width.BoundedForm
import Canon.Lemmas.Riemannian.Surgery.Width.SweepOutClass
import Canon.Lemmas.Riemannian.Surgery.Width.Target
import Canon.Lemmas.Riemannian.Surgery.Width.Value

/-!
# The width of a class

The width of a class of maps of the three-sphere into a closed manifold in a tube is that of its
sweep-outs for the ambient metric.  It is positive if the class is not trivial, it moves
continuously along a flow, and a smooth map that does not increase lengths, as the collapse at a
surgery, carries it to a class of no larger width.

## Main definitions

* `Riemannian.Width.classWidth`.

## Main results

* `Riemannian.Width.classWidth_pos`: positivity.
* `Riemannian.Width.eventually_classWidth_le_add`: continuity along a flow.
* `Riemannian.Width.exists_classWidth_map_le`: maps that do not increase lengths.
-/

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold Topology unitInterval

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- **Metrics along a flow are comparable.** Where `|Ric(v, v)| ≤ C g(v, v)`, the squared length of
a vector at any time is at most that at another time times `exp (2 C |t - s|)`. -/
theorem IsRicciFlowOn.inner_le_exp_mul
    {G : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} {a b C : ℝ}
    (hG : IsRicciFlowOn G (Icc a b)) {x : M} {v : TangentSpace (𝓡 n) x}
    (hR : ∀ u ∈ Icc a b, |ricciTensor (G u) x v v| ≤ C * (G u).inner x v v) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (G t).inner x v v ≤ Real.exp (2 * C * |t - s|) * (G s).inner x v v := by
  have he : ∀ c : ℝ, ∀ u ∈ Icc a b, HasDerivWithinAt
      (fun u => Real.exp (c * u) * (G u).inner x v v)
      (Real.exp (c * u) * (c * (G u).inner x v v + -2 * ricciTensor (G u) x v v)) (Icc a b) u :=
    fun c u hu => by
      refine ((((hasDerivAt_id u).const_mul c).exp.hasDerivWithinAt).mul
        (hG.hasDerivWithinAt_inner u hu x v v)).congr_deriv ?_
      simp only [id, mul_one]
      ring
  have hint : ∀ u ∈ interior (Icc a b), u ∈ Icc a b := fun u hu => interior_subset hu
  rcases le_total s t with hst | hst
  · have h := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun u hu => (he (-(2 * C)) u hu).continuousWithinAt)
      (fun u hu => (he _ u (hint u hu)).mono interior_subset) (fun u hu =>
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by
          linarith [(abs_le.1 (hR u (hint u hu))).1])) hs ht hst
    rw [abs_of_nonneg (sub_nonneg.2 hst)]
    refine le_of_mul_le_mul_left (h.trans_eq ?_) (Real.exp_pos (-(2 * C) * t))
    rw [← mul_assoc, ← Real.exp_add]
    exact congrArg (fun z => Real.exp z * (G s).inner x v v) (by ring)
  · have h := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun u hu => (he (2 * C) u hu).continuousWithinAt)
      (fun u hu => (he _ u (hint u hu)).mono interior_subset) (fun u hu =>
        mul_nonneg (Real.exp_pos _).le (by
          linarith [(abs_le.1 (hR u (hint u hu))).2])) ht hs hst
    rw [abs_of_nonpos (sub_nonpos.2 hst)]
    refine le_of_mul_le_mul_left (h.trans_eq ?_) (Real.exp_pos (2 * C * t))
    rw [← mul_assoc, ← Real.exp_add]
    exact congrArg (fun z => Real.exp z * (G s).inner x v v) (by ring)

namespace Width

variable {ι : M → EuclideanSpace ℝ (Fin N)} {r : EuclideanSpace ℝ (Fin N) → M}
  {χ : EuclideanSpace ℝ (Fin N) → ℝ} {U : Set (EuclideanSpace ℝ (Fin N))}

/-- The width of a class of maps of the three-sphere. -/
def classWidth (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (ι : M → EuclideanSpace ℝ (Fin N))
    (r : EuclideanSpace ℝ (Fin N) → M) (χ : EuclideanSpace ℝ (Fin N) → ℝ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, range ι)) : ℝ :=
  perturbedWidth (ambientMetric g ι r χ) 1 {u | IsSweepOutOf f u}

section

variable (hT : IsTube (n := n) ι r χ U)
include hT

omit [IsManifold (𝓡 n) ∞ M] in
/-- The manifold lies in the domain of the retraction, where the cut-off is one. -/
theorem IsTube.mem (p : M) : ι p ∈ U ∧ χ (ι p) = 1 := by
  have h := (hT.eventually_eq_one p).self_of_nhds
  exact ⟨hT.tsupport_subset (subset_tsupport _ (by simp [Function.mem_support, h])), h⟩

omit [IsManifold (𝓡 n) ∞ M] in
/-- The retraction of the tube onto the embedded manifold is smooth. -/
theorem IsTube.contDiffOn_comp : ContDiffOn ℝ ∞ (ι ∘ r) U :=
  contMDiffOn_iff_contDiffOn.1 (hT.contMDiff_embedding.comp_contMDiffOn hT.contMDiffOn_retraction)

omit [IsManifold (𝓡 n) ∞ M] in
/-- Every class has a sweep-out. -/
theorem IsTube.nonempty_sweepOuts [CompactSpace M]
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, range ι)) :
    {u | IsSweepOutOf f u}.Nonempty :=
  exists_isSweepOutOf (isCompact_range hT.contMDiff_embedding.continuous) hT.isOpen
    (range_subset_iff.2 fun p => (hT.mem p).1) hT.contDiffOn_comp (fun _ _ => ⟨_, rfl⟩)
    (by rintro _ ⟨p, rfl⟩; simp [hT.left_inv]) f

variable {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
  (fun x : M => TangentSpace (𝓡 n) x)}

/-- The ambient metric is continuous. -/
theorem continuous_ambientMetric : Continuous (ambientMetric g ι r χ) :=
  continuousOn_univ.1 (isMetricOn_ambientMetric (g := g) hT).contDiffOn.continuousOn

/-- The ambient metric is symmetric. -/
theorem ambientMetric_symm (x a b : EuclideanSpace ℝ (Fin N)) :
    ambientMetric g ι r χ x a b = ambientMetric g ι r χ x b a :=
  (isMetricOn_ambientMetric (g := g) hT).symm x a b

/-- The ambient metric is non-negative. -/
theorem ambientMetric_nonneg (x a : EuclideanSpace ℝ (Fin N)) :
    0 ≤ ambientMetric g ι r χ x a a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · exact ((isMetricOn_ambientMetric (g := g) hT).pos x (mem_univ x) a ha).le

/-- The width is non-negative and bounded by any bound of the slices of a member. -/
theorem classWidth_le {f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, range ι)}
    {u : ℝ → ℂ → EuclideanSpace ℝ (Fin N)} (hu : IsSweepOutOf f u) {W : ℝ}
    (hW : ∀ s, energy (ambientMetric g ι r χ) (u s) ≤ W) : classWidth g ι r χ f ≤ W :=
  perturbedWidth_le (ambientMetric_nonneg hT) le_rfl hu fun s => by
    rw [perturbedEnergy_one]
    exact hW s

variable [CompactSpace M]

/-- Members of a class come arbitrarily close to its width. -/
theorem exists_le_classWidth_add
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, range ι)) {ε : ℝ} (hε : 0 < ε) :
    ∃ u, IsSweepOutOf f u ∧ ∀ s,
      energy (ambientMetric g ι r χ) (u s) ≤ classWidth g ι r χ f + ε := by
  obtain ⟨u, hu, h⟩ := exists_le_perturbedWidth_add (K := range ι) (fun u hu => hu.1)
    (hT.nonempty_sweepOuts f) (ambientMetric_symm (g := g) hT) (ambientMetric_nonneg hT)
    (continuous_ambientMetric hT) le_rfl hε
  exact ⟨u, hu, fun s => (perturbedEnergy_one (u s)).symm.trans_le (h s)⟩

/-- **The width of a class that is not trivial is positive.** -/
theorem classWidth_pos {f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, range ι)}
    (hf : ¬ f.Nullhomotopic) : 0 < classWidth g ι r χ f := by
  have hK : IsCompact (range ι) := isCompact_range hT.contMDiff_embedding.continuous
  obtain ⟨c, hc, hcG⟩ := exists_pos_forall_mul_sq_le hK
    (continuous_ambientMetric (g := g) hT).continuousOn
    fun x _ v hv => (isMetricOn_ambientMetric (g := g) hT).pos x (mem_univ x) v hv
  obtain ⟨θ, hθ, hθu⟩ := exists_pos_le_energy hK hT.isOpen
    (range_subset_iff.2 fun p => (hT.mem p).1) hT.contDiffOn_comp.continuousOn
    (fun _ _ => ⟨_, rfl⟩ : MapsTo (ι ∘ r) U (range ι)) (by rintro _ ⟨p, rfl⟩; simp [hT.left_inv])
    (ambientMetric_symm (g := g) hT) (continuous_ambientMetric hT) hc hcG hf
  obtain ⟨u, hu, hW⟩ := exists_le_classWidth_add (g := g) hT f (half_pos hθ)
  obtain ⟨s, -, hs⟩ := hθu u hu
  linarith [hW s]

end

/-- **Continuity along a flow.** The width at a time exceeds that at nearby times by little. -/
theorem eventually_classWidth_le_add [CompactSpace M] (hT : IsTube (n := n) ι r χ U)
    {G : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} {a b t : ℝ} (hG : IsRicciFlowOn G (Icc a b))
    (ht : t ∈ Icc a b) (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, range ι)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[Icc a b] t, classWidth (G t) ι r χ f ≤ classWidth (G s) ι r χ f + ε := by
  obtain ⟨C, hC, hR⟩ := exists_ricci_bound hG Subset.rfl
  set q : ℝ → ℝ := fun s => Real.exp (2 * C * |t - s|) - 1 with hq
  have hq0 : ∀ s, 0 ≤ q s := fun s =>
    sub_nonneg.2 (Real.one_le_exp (by positivity))
  -- comparison of the ambient metrics on the manifold
  have hle : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b,
      ∀ x ∈ range ι, ∀ v, ambientMetric (G s') ι r χ x v v ≤
        Real.exp (2 * C * |s' - s|) * ambientMetric (G s) ι r χ x v v := by
    rintro s hs s' hs' _ ⟨p, rfl⟩ v
    rw [ambientMetric_apply, ambientMetric_apply, (hT.mem p).2, sub_self (1 : ℝ)]
    simp only [zero_mul, one_mul, add_zero]
    rw [mul_add]
    refine add_le_add (hG.inner_le_exp_mul (fun u hu => hR u hu _ _) hs hs') ?_
    exact le_mul_of_one_le_left real_inner_self_nonneg (Real.one_le_exp (by positivity))
  set V : ℝ := ∫ z, roundDensity z
  have hV : 0 ≤ V := integral_nonneg fun z => (roundDensity_pos z).le
  set W := classWidth (G t) ι r χ f with hW
  have hcmp : ∀ s ∈ Icc a b, q s ≤ 1 / 4 →
      W ≤ (1 + 4 * q s) * classWidth (G s) ι r χ f + 2 * q s * V ∧
        classWidth (G s) ι r χ f ≤ (1 + 4 * q s) * W + 2 * q s * V := by
    intro s hs h4
    have h : ∀ s₀ ∈ Icc a b, ∀ s₁ ∈ Icc a b, Real.exp (2 * C * |s₁ - s₀|) = 1 + q s →
        classWidth (G s₁) ι r χ f ≤
          (1 + 4 * q s) * classWidth (G s₀) ι r χ f + 2 * q s * V := fun s₀ h₀ s₁ h₁ he =>
      perturbedWidth_le_of_le_mul (K := range ι) (fun u hu => hu.1) (hT.nonempty_sweepOuts f)
        (ambientMetric_symm hT) (ambientMetric_nonneg hT) (continuous_ambientMetric hT)
        (ambientMetric_symm hT) (ambientMetric_nonneg hT) (continuous_ambientMetric hT)
        le_rfl one_le_two (hq0 s) h4 fun x hx v => he ▸ hle s₀ h₀ s₁ h₁ x hx v
    exact ⟨h s hs t ht (by simp [hq]), h t ht s hs (by simp [hq, abs_sub_comm])⟩
  have hqc : Continuous q := by fun_prop
  set R : ℝ → ℝ := fun s => 4 * q s * ((1 + 4 * q s) * W + 2 * q s * V) + 2 * q s * V with hRd
  have hev : ∀ᶠ s in 𝓝 t, q s < 1 / 4 ∧ R s < ε :=
    ((hqc.tendsto t).eventually (eventually_lt_nhds (by simp [hq]))).and
      (((show Continuous R by fun_prop).tendsto t).eventually
        (eventually_lt_nhds (by simpa [hRd, hq] using hε)))
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin]
    with s ⟨h4, hRs⟩ hs
  obtain ⟨h1, h2⟩ := hcmp s hs h4.le
  have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * q s by linarith [hq0 s])
  simp only [hRd] at hRs
  linarith

variable {n' N' : ℕ} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin n')) M'] [IsManifold (𝓡 n') ∞ M'] [CompactSpace M]
  {ι' : M' → EuclideanSpace ℝ (Fin N')} {r' : EuclideanSpace ℝ (Fin N') → M'}
  {χ' : EuclideanSpace ℝ (Fin N') → ℝ} {U' : Set (EuclideanSpace ℝ (Fin N'))}

/-- **Maps that do not increase lengths do not increase widths.** -/
theorem exists_classWidth_map_le (hT : IsTube (n := n) ι r χ U)
    (hT' : IsTube (n := n') ι' r' χ' U')
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)}
    {g' : ContMDiffRiemannianMetric (𝓡 n') ∞ (EuclideanSpace ℝ (Fin n'))
      (fun x : M' => TangentSpace (𝓡 n') x)}
    {c : M → M'} (hc : ContMDiff (𝓡 n) (𝓡 n') ∞ c)
    (hle : ∀ x v, g'.inner (c x) (mfderiv (𝓡 n) (𝓡 n') c x v) (mfderiv (𝓡 n) (𝓡 n') c x v) ≤
      g.inner x v v)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, range ι)) :
    ∃ f' : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, range ι'),
      (∀ x, (f' x : EuclideanSpace ℝ (Fin N')) = ι' (c (r (f x)))) ∧
        classWidth g' ι' r' χ' f' ≤ classWidth g ι r χ f := by
  set h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N') := fun x => ι' (c (r x))
  have hKU : range ι ⊆ U := range_subset_iff.2 fun p => (hT.mem p).1
  have hh : ContDiffOn ℝ ∞ h U := contMDiffOn_iff_contDiffOn.1
    (hT'.contMDiff_embedding.comp_contMDiffOn (hc.comp_contMDiffOn hT.contMDiffOn_retraction))
  let hK : C(range ι, range ι') := ⟨fun x => ⟨h x, _, rfl⟩,
    (hh.continuousOn.comp_continuous continuous_subtype_val fun x => hKU x.2).subtype_mk _⟩
  refine ⟨hK.comp f, fun x => rfl, le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨u, hu, hW⟩ := exists_le_classWidth_add (g := g) hT f hε
  obtain ⟨⟨hsm, ⟨v, hv, huv⟩, hmem, h0, h1⟩, F, hF, hhom⟩ := hu
  have hvmem : ∀ s z, v s z ∈ range ι := fun s z => by
    have hcl : IsClosed {z | v s z ∈ range ι} :=
      (isCompact_range hT.contMDiff_embedding.continuous).isClosed.preimage
        (hv.continuous.comp (by fun_prop : Continuous fun z : ℂ => (s, z)))
    refine hcl.closure_subset_iff.2 (fun w (hw : w ≠ 0) => ?_) ((dense_compl_singleton 0) z)
    show v s w ∈ range ι
    simpa [huv s _ (inv_ne_zero hw)] using hmem s w⁻¹
  have hu' : IsSweepOut (range ι') fun s z => h (u s z) :=
    ⟨hh.comp_contDiff hsm fun p => hKU (hmem p.1 p.2),
      ⟨fun s z => h (v s z), hh.comp_contDiff hv fun p => hKU (hvmem p.1 p.2),
        fun s z hz => by simp only [huv s z hz]⟩,
      fun s z => ⟨_, rfl⟩, fun s hs z => by simp only [h0 s hs z],
      fun s hs z => by simp only [h1 s hs z]⟩
  refine classWidth_le hT' ⟨hu', hK.comp F, fun s z => ?_, ?_⟩ fun s => ?_
  · show h (F (sweepMap (s, (z : OnePoint ℂ))) : EuclideanSpace ℝ (Fin N)) = h (u s z)
    rw [hF]
  · exact (ContinuousMap.Homotopic.refl hK).comp hhom
  refine le_trans ?_ (hW s)
  have hus : IsSweepOut (range ι) u := ⟨hsm, ⟨v, hv, huv⟩, hmem, h0, h1⟩
  have hdens : ∀ z, meanDensity (ambientMetric g' ι' r' χ') (fun z => h (u s z)) z ≤
      meanDensity (ambientMetric g ι r χ) (u s) z := fun z => by
    obtain ⟨p, hp⟩ := hmem s z
    have hpU := (hT.mem p).1
    have hr := (hT.contMDiffOn_retraction.contMDiffAt
      (hT.isOpen.mem_nhds hpU)).mdifferentiableAt (by simp)
    have key : ∀ a, ambientMetric g' ι' r' χ' (h (ι p)) (fderiv ℝ h (ι p) a) (fderiv ℝ h (ι p) a) ≤
        ambientMetric g ι r χ (ι p) a a := fun a => by
      have hd : fderiv ℝ h (ι p) a = mfderiv (𝓡 n') (𝓡 N') ι' (c (r (ι p)))
          (mfderiv (𝓡 n) (𝓡 n') c (r (ι p)) (mfderiv (𝓡 N) (𝓡 n) r (ι p) a)) := by
        rw [← mfderiv_eq_fderiv, show h = ι' ∘ (c ∘ r) from rfl,
          mfderiv_comp (ι p) (hT'.contMDiff_embedding.mdifferentiable (by simp) _)
            ((hc.mdifferentiable (by simp) _).comp _ hr),
          mfderiv_comp (ι p) (hc.mdifferentiable (by simp) _) hr]
        rfl
      rw [hd, show h (ι p) = ι' (c (r (ι p))) from rfl, ambientMetric_map hT']
      refine (hle _ _).trans ?_
      rw [ambientMetric_apply, (hT.mem p).2, sub_self (1 : ℝ), zero_mul, add_zero, one_mul]
      exact le_add_of_nonneg_right real_inner_self_nonneg
    have hu2 : DifferentiableAt ℝ (u s) z :=
      ((hus.isSphereMap s).1.differentiable (by simp)) z
    rw [meanDensity, meanDensity]
    simp only [fderiv_fun_comp z ((hh.contDiffAt (hT.isOpen.mem_nhds (hp ▸ hpU))).differentiableAt
      (by simp)) hu2, ContinuousLinearMap.comp_apply, ← hp]
    linarith [key (fderiv ℝ (u s) z 1), key (fderiv ℝ (u s) z Complex.I)]
  exact integral_mono
    ((hu'.isSphereMap s).integrable_meanDensity (ambientMetric_symm hT')
      (continuous_ambientMetric hT') fun z =>
        meanDensity_nonneg (ambientMetric_nonneg hT') _ z)
    ((hus.isSphereMap s).integrable_meanDensity (ambientMetric_symm hT)
      (continuous_ambientMetric hT) fun z => meanDensity_nonneg (ambientMetric_nonneg hT) _ z)
    hdens

end Width

end Riemannian

end
