/-
Links in cylinders and diffeomorphisms which keep the lower end below.
-/
import Canon.Lemmas.Manifold.CylinderDiffeomorph
import Canon.Lemmas.Knot.Isotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.Convex.Basic

/-!
# Rigidity of links near the lower end of a thickened manifold

A diffeomorphism `Φ` of `M × [0, 1]` onto `N × [0, 1]`, `M` and `N` closed, which carries `M × 0`
onto `N × 0` need not be of product form.  Its effect on a link is, up to isotopy, that of a
product `f × id`, orientation preserving if `Φ` is: squeeze the link towards the lower end, where
`Φ⁻¹` is a change of height along fibres after a path of slices.

## Main results

* `Knot.Link.isotopicB_of_cylinderFamily`: an isotopy from a family of projections and heights.
* `Knot.Link.exists_diffeomorph_isotopicB_mapDiffeo`: the rigidity.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N] {n : ℕ}

omit [IsManifold I ∞ M] [T2Space M] in
/-- A smooth family of projections and heights which is at each time an embedding of the circles
gives an isotopy in the cylinder between the links that it ends at. -/
theorem isotopicB_of_cylinderFamily {L L' : Link (I.prod (𝓡∂ 1)) (M × unitInterval) n}
    (p : Fin n → ℝ → ℝ → M) (h : Fin n → ℝ → ℝ → ℝ)
    (hp : ∀ i, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) I ∞ fun z : ℝ × ℝ => p i z.1 z.2)
    (hh : ∀ i, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ fun z : ℝ × ℝ => h i z.1 z.2)
    (h01 : ∀ i s t, h i s t ∈ Ioo (0 : ℝ) 1)
    (hper : ∀ i s t, p i s (t + 2 * Real.pi) = p i s t ∧ h i s (t + 2 * Real.pi) = h i s t)
    (himm : ∀ i s t, mfderiv 𝓘(ℝ) I (p i s) t (1 : ℝ) = 0 → deriv (h i s) t = 0 → False)
    (hinj : ∀ i j s t t', p i s t = p j s t' → h i s t = h j s t' →
      i = j ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi))
    (h0 : ∀ i t, (L i t).1 = p i 0 t ∧ ((L i t).2 : ℝ) = h i 0 t)
    (h1 : ∀ i t, (L' i t).1 = p i 1 t ∧ ((L' i t).2 : ℝ) = h i 1 t) : L.IsotopicB L' := by
  have := L.isManifold
  have := L.t2Space
  have hIcc : ∀ i s t, h i s t ∈ Icc (0 : ℝ) 1 := fun i s t => Ioo_subset_Icc_self (h01 i s t)
  have hval : ∀ i s t, ((projIcc (0 : ℝ) 1 zero_le_one (h i s t) : unitInterval) : ℝ) = h i s t :=
    fun i s t => congrArg Subtype.val (projIcc_of_mem zero_le_one (hIcc i s t))
  let γ : Fin n → ℝ → ℝ → M × unitInterval := fun i s t =>
    (p i s t, projIcc 0 1 zero_le_one (h i s t))
  have hγ : ∀ i, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (I.prod (𝓡∂ 1)) ∞ fun z : ℝ × ℝ => γ i z.1 z.2 :=
    fun i => Manifold.contMDiff_prodMk_projIcc (hp i) (hh i) fun z => hIcc i z.1 z.2
  have hγs : ∀ i s, ContMDiff 𝓘(ℝ) (I.prod (𝓡∂ 1)) ∞ (γ i s) := fun i s =>
    (hγ i).comp (contMDiff_const.prodMk contMDiff_id)
  let F' : ℝ → Link (I.prod (𝓡∂ 1)) (M × unitInterval) n := fun s =>
    { toFun := fun i => γ i s
      contMDiff' := fun i => hγs i s
      periodic' := fun i t => by
        show γ i s _ = γ i s t
        simp only [γ, (hper i s t).1, (hper i s t).2]
      mfderiv_ne_zero' := fun i t => by
        refine Manifold.mfderiv_ne_zero_of_cylinder ((hγs i s).mdifferentiable (by simp) t)
          ?_ fun a b => himm i s t a ?_
        · show ((projIcc (0 : ℝ) 1 zero_le_one (h i s t) : unitInterval) : ℝ) < 1
          rw [hval]
          exact (h01 i s t).2
        · simpa [γ, hval] using b
      injective' := fun i j t t' e => hinj i j s t t' (congrArg Prod.fst e)
        ((hval i s t).symm.trans ((congrArg (fun q : M × unitInterval => (q.2 : ℝ)) e).trans
          (hval j s t'))) }
  refine ⟨F', hγ, Link.ext fun i t => ?_, Link.ext fun i t => ?_⟩
  · exact Prod.ext (h0 i t).1.symm (Subtype.ext ((hval i 0 t).trans (h0 i t).2.symm))
  · exact Prod.ext (h1 i t).1.symm (Subtype.ext ((hval i 1 t).trans (h1 i t).2.symm))

/-- A link in the interior of a cylinder is isotopic to the link squeezed towards the lower end by
a factor in `(0, 1]`. -/
theorem exists_isotopicB_lowered (L : Link (I.prod (𝓡∂ 1)) (M × unitInterval) n)
    (hL : ∀ i t, ((L i t).2 : ℝ) ∈ Ioo (0 : ℝ) 1) {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    ∃ L' : Link (I.prod (𝓡∂ 1)) (M × unitInterval) n,
      (∀ i t, (L' i t).1 = (L i t).1 ∧ ((L' i t).2 : ℝ) = a * (L i t).2) ∧ L.IsotopicB L' := by
  have hh : ∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun t => ((L i t).2 : ℝ) := fun i =>
    Manifold.contMDiff_val_snd.comp (L.contMDiff i)
  have hsq : ∀ i t, a * (L i t).2 ∈ Icc (0 : ℝ) 1 := fun i t =>
    ⟨mul_nonneg ha.1.le (L i t).2.2.1, mul_le_one₀ ha.2 (L i t).2.2.1 (L i t).2.2.2⟩
  have himm : ∀ i t c, c ≠ 0 → mfderiv 𝓘(ℝ) I (fun u => (L i u).1) t (1 : ℝ) = 0 →
      deriv (fun u => c * ((L i u).2 : ℝ)) t = 0 → False := fun i t c hc h1 h2 => by
    rw [deriv_const_mul_field] at h2
    refine L.mfderiv_ne_zero i t (ContinuousLinearMap.ext_ring ?_)
    have hd := (L.contMDiff i).mdifferentiable (by simp) t
    refine Prod.ext ((Manifold.mfderiv_cylinder_fst_apply hd).trans h1)
      (Manifold.euclideanSpaceOne_ext ?_)
    exact (Manifold.mfderiv_cylinder_snd_apply_zero hd (hL i t).2).trans
      ((mul_eq_zero.1 h2).resolve_left hc)
  let L' : Link (I.prod (𝓡∂ 1)) (M × unitInterval) n :=
    { toFun := fun i t => ((L i t).1, projIcc 0 1 zero_le_one (a * (L i t).2))
      contMDiff' := fun i => Manifold.contMDiff_prodMk_projIcc
        (contMDiff_fst.comp (L.contMDiff i))
        ((contDiff_const.mul contDiff_id).contMDiff.comp (hh i)) fun t => hsq i t
      periodic' := fun i t => by simp only [L.periodic i t]
      mfderiv_ne_zero' := fun i t => Manifold.mfderiv_ne_zero_of_cylinder
        ((Manifold.contMDiff_prodMk_projIcc (contMDiff_fst.comp (L.contMDiff i))
          ((contDiff_const.mul contDiff_id).contMDiff.comp (hh i)) fun t => hsq i t).mdifferentiable
            (by simp : (∞ : ℕ∞ω) ≠ 0) t)
        (by
          simp only [projIcc_of_mem zero_le_one (hsq i t)]
          exact lt_of_le_of_lt (mul_le_of_le_one_left (L i t).2.2.1 ha.2) (hL i t).2)
        fun h1 h2 => himm i t a ha.1.ne' h1 (by simpa [projIcc_of_mem zero_le_one (hsq i _)] using h2)
      injective' := fun i j t t' e => by
        refine L.injective (Prod.ext (congrArg Prod.fst e :) (Subtype.ext ?_))
        have e2 := congrArg (fun q : M × unitInterval => (q.2 : ℝ)) e
        simp only [projIcc_of_mem zero_le_one (hsq i t),
          projIcc_of_mem zero_le_one (hsq j t')] at e2
        exact mul_left_cancel₀ ha.1.ne' e2 }
  refine ⟨L', fun i t => ⟨rfl, congrArg Subtype.val (projIcc_of_mem zero_le_one (hsq i t))⟩, ?_⟩
  have hr : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  set c : ℝ → ℝ := fun s => (1 - Real.smoothTransition s) * 1 + Real.smoothTransition s * a
  have hc : ∀ s, c s ∈ Ioc (0 : ℝ) 1 := fun s => by
    obtain ⟨h0, h1⟩ := hr s
    refine ⟨?_, ?_⟩ <;> simp only [c] <;> nlinarith [ha.1, ha.2]
  have hcd : ContDiff ℝ ∞ c :=
    ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
      (Real.smoothTransition.contDiff.mul contDiff_const)
  refine isotopicB_of_cylinderFamily (fun i _ t => (L i t).1)
    (fun i s t => c s * (L i t).2) (fun i => (contMDiff_fst.comp (L.contMDiff i)).comp contMDiff_snd)
    (fun i => (hcd.contMDiff.comp contMDiff_fst).mul ((hh i).comp contMDiff_snd))
    (fun i s t => ⟨mul_pos (hc s).1 (hL i t).1,
      lt_of_le_of_lt (mul_le_of_le_one_left (L i t).2.2.1 (hc s).2) (hL i t).2⟩)
    (fun i s t => ⟨by rw [L.periodic i t], by rw [L.periodic i t]⟩)
    (fun i s t => himm i t (c s) (hc s).1.ne')
    (fun i j s t t' e1 e2 => L.injective (Prod.ext e1 (Subtype.ext
      (mul_left_cancel₀ (hc s).1.ne' e2))))
    (fun i t => ⟨rfl, by simp [c]⟩) fun i t => ⟨rfl, ?_⟩
  simp only [L', c, Real.smoothTransition.one, sub_self, zero_mul, zero_add, one_mul,
    projIcc_of_mem zero_le_one (hsq i t)]

variable [CompactSpace M] [CompactSpace N] [BoundarylessManifold I M] [BoundarylessManifold J N]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- A diffeomorphism of cylinders over closed manifolds which keeps the lower end below and
preserves the product orientations acts on a link in the interior, up to isotopy, as the product
of an orientation-preserving diffeomorphism with the identity of the interval. -/
theorem exists_diffeomorph_isotopicB_mapDiffeo {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation J N}
    (Φ : (M × unitInterval) ≃ₘ⟮I.prod (𝓡∂ 1), J.prod (𝓡∂ 1)⟯ (N × unitInterval))
    (hpres : (o.prod (Manifold.Orientation.icc 0 1)).Preserves
      (o'.prod (Manifold.Orientation.icc 0 1)) Φ)
    (hΦ : ∀ q, (Φ q).2 = 0 ↔ q.2 = 0)
    (L : Link (I.prod (𝓡∂ 1)) (M × unitInterval) n)
    (hL : ∀ i t, ((L i t).2 : ℝ) ∈ Ioo (0 : ℝ) 1) :
    ∃ f : M ≃ₘ⟮I, J⟯ N, o.Preserves o' f ∧
      (L.mapDiffeo Φ).IsotopicB
        (L.mapDiffeo (f.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞))) := by
  have hmI := L.isManifold
  obtain ⟨ε, η, hcol⟩ := Manifold.exists_isThinCollar Φ hΦ
  -- squeeze the link so far down that its image lies below `η`
  obtain ⟨a, ha, haη⟩ : ∃ a ∈ Ioc (0 : ℝ) 1, ∀ (x : M) (u : unitInterval), (u : ℝ) ≤ a →
      ((Φ (x, u)).2 : ℝ) ≤ η := by
    have hev : ∀ᶠ u in 𝓝 (0 : unitInterval), ∀ x ∈ (univ : Set M), ((Φ (x, u)).2 : ℝ) < η := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
      have hc : Continuous fun z : unitInterval × M => ((Φ (z.2, z.1)).2 : ℝ) :=
        continuous_subtype_val.comp (continuous_snd.comp
          (Φ.continuous.comp (continuous_snd.prodMk continuous_fst)))
      refine hc.continuousAt.eventually (gt_mem_nhds ?_)
      show ((Φ (x, (0 : unitInterval))).2 : ℝ) < η
      rw [(hΦ (x, (0 : unitInterval))).2 rfl]
      exact hcol.pos
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min (δ / 2) 1, ⟨lt_min (by linarith) one_pos, min_le_right _ _⟩, fun x u hu =>
      (hball ?_ x (mem_univ x)).le⟩
    rw [Subtype.dist_eq, Real.dist_eq, show ((0 : unitInterval) : ℝ) = 0 from rfl, sub_zero,
      abs_of_nonneg u.2.1]
    linarith [min_le_left (δ / 2) 1]
  obtain ⟨La, hLa, hisoA⟩ := exists_isotopicB_lowered L hL ha
  let K := La.mapDiffeo Φ
  have hLapos : ∀ i t, 0 < ((La i t).2 : ℝ) := fun i t => by
    rw [(hLa i t).2]
    exact mul_pos ha.1 (hL i t).1
  have hK : ∀ i t, 0 < ((K i t).2 : ℝ) ∧ ((K i t).2 : ℝ) ≤ η := fun i t => by
    refine ⟨lt_of_le_of_ne (K i t).2.2.1 fun h0 => ?_, ?_⟩
    · have h1 := hLapos i t
      rw [(hΦ (La i t)).1 (Subtype.ext h0.symm)] at h1
      exact lt_irrefl _ h1
    · refine haη (La i t).1 (La i t).2 ?_
      rw [(hLa i t).2]
      exact mul_le_of_le_one_right ha.1.le (L i t).2.2.2
  have hGK : ∀ i t, Φ.symm (K i t) = La i t := fun i t => Φ.symm_apply_apply _
  set η' : unitInterval := ⟨η, hcol.pos.le, hcol.eta_lt_one.le⟩
  let b := hcol.sliceDiffeomorph η' hcol.pos le_rfl
  have hr : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hσ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ fun z : ℝ × ℝ => Real.smoothTransition z.1 :=
    Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
  have hKs : ∀ i, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (J.prod (𝓡∂ 1)) ∞ fun z : ℝ × ℝ => K i z.2 :=
    fun i => (K.contMDiff i).comp contMDiff_snd
  have hu : ∀ i, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ fun z : ℝ × ℝ => ((K i z.2).2 : ℝ) :=
    fun i => Manifold.contMDiff_val_snd.comp (hKs i)
  have hKd : ∀ i t, MDifferentiableAt 𝓘(ℝ) (J.prod (𝓡∂ 1)) (K i) t := fun i t =>
    (K.contMDiff i).mdifferentiable (by simp) t
  have hGd : ∀ q, MDifferentiableAt (J.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) Φ.symm q :=
    Φ.symm.mdifferentiable (by simp)
  have hKne : ∀ i t, mfderiv 𝓘(ℝ) (J.prod (𝓡∂ 1)) (K i) t (1 : ℝ) ≠ 0 := fun i t h0 =>
    K.mfderiv_ne_zero i t (ContinuousLinearMap.ext_ring h0)
  have hfstG : ∀ (γ : ℝ → N × unitInterval) (t : ℝ), MDifferentiableAt 𝓘(ℝ) (J.prod (𝓡∂ 1)) γ t →
      (show E × EuclideanSpace ℝ (Fin 1) from mfderiv (J.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) Φ.symm (γ t)
        (mfderiv 𝓘(ℝ) (J.prod (𝓡∂ 1)) γ t (1 : ℝ))).1 =
      mfderiv 𝓘(ℝ) I (fun s => (Φ.symm (γ s)).1) t (1 : ℝ) := fun γ t hd => by
    have hc := (hGd (γ t)).hasMFDerivAt.comp t hd.hasMFDerivAt
    have h := Manifold.mfderiv_cylinder_fst_apply hc.mdifferentiableAt
    rw [hc.mfderiv] at h
    exact h
  -- the change of height
  have hisoC : La.IsotopicB ((K.mapDiffeo Φ.symm)) := IsotopicB.of_eq
    (Link.ext fun i t => (hGK i t).symm)
  obtain ⟨T, hT⟩ : ∃ T : Link (I.prod (𝓡∂ 1)) (M × unitInterval) n,
      ∀ i t, (T i t).1 = (Φ.symm (K i t)).1 ∧ (T i t).2 = (K i t).2 :=
    ⟨{ toFun := fun i t => ((Φ.symm (K i t)).1, (K i t).2)
       contMDiff' := fun i => (contMDiff_fst.comp (Φ.symm.contMDiff.comp (K.contMDiff i))).prodMk
         (contMDiff_snd.comp (K.contMDiff i))
       periodic' := fun i t => by simp only [K.periodic i t]
       mfderiv_ne_zero' := fun i t => by
         refine Manifold.mfderiv_ne_zero_of_cylinder
           (((contMDiff_fst.comp (Φ.symm.contMDiff.comp (K.contMDiff i))).prodMk
             (contMDiff_snd.comp (K.contMDiff i))).mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0) t)
           (lt_of_le_of_lt (hK i t).2 hcol.eta_lt_one) fun h1 h2 => hKne i t ?_
         refine hcol.eq_zero_of_mfderiv_symm (K i t).1 (u := (K i t).2) (hK i t).1 (hK i t).2
           (r := 1) (right_mem_Icc.2 zero_le_one) ?_ ?_
         · exact (hfstG _ t (hKd i t)).trans h1
         · rw [sub_self, zero_mul, zero_add, one_mul]
           exact (Manifold.mfderiv_cylinder_snd_apply_zero (hKd i t)
             (lt_of_le_of_lt (hK i t).2 hcol.eta_lt_one)).trans h2
       injective' := fun i j t t' e => by
         refine K.injective (Prod.ext ?_ (congrArg Prod.snd e :))
         have e2 : (K i t).2 = (K j t').2 := (congrArg Prod.snd e :)
         have e1 : (Φ.symm (K i t)).1 = (Φ.symm (K j t')).1 := (congrArg Prod.fst e :)
         exact hcol.slice_injective (hK i t).2
           (e1.trans (congrArg (fun q => (Φ.symm q).1) (Prod.ext rfl e2.symm))) },
      fun i t => ⟨rfl, rfl⟩⟩
  have hisoT : (K.mapDiffeo Φ.symm).IsotopicB T := by
    refine isotopicB_of_cylinderFamily (fun i _ t => (Φ.symm (K i t)).1)
      (fun i s t => (1 - Real.smoothTransition s) * (Φ.symm (K i t)).2 +
        Real.smoothTransition s * (K i t).2)
      (fun i => contMDiff_fst.comp (Φ.symm.contMDiff.comp (hKs i)))
      (fun i => ((contMDiff_const.sub hσ).mul
        (Manifold.contMDiff_val_snd.comp (Φ.symm.contMDiff.comp (hKs i)))).add (hσ.mul (hu i)))
      (fun i s t => convex_Ioo (0 : ℝ) 1
        (x := ((Φ.symm (K i t)).2 : ℝ))
        ⟨hcol.symm_pos (K i t).1 (hK i t).1, (hcol.symm_lt _ _ (hK i t).2).trans hcol.lt_one⟩
        (y := ((K i t).2 : ℝ)) ⟨(hK i t).1, lt_of_le_of_lt (hK i t).2 hcol.eta_lt_one⟩
        (sub_nonneg.2 (hr s).2) (hr s).1 (sub_add_cancel _ _))
      (fun i s t => ⟨by rw [K.periodic i t], by rw [K.periodic i t]⟩)
      (fun i s t h1 h2 => hKne i t ?_) (fun i j s t t' e1 e2 => ?_) ?_ ?_
    · have hc := (hGd (K i t)).hasMFDerivAt.comp t (hKd i t).hasMFDerivAt
      refine hcol.eq_zero_of_mfderiv_symm (K i t).1 (u := (K i t).2) (hK i t).1 (hK i t).2
        (hr s) ?_ ?_
      · exact (hfstG _ t (hKd i t)).trans h1
      · have hlt : ((Φ.symm (K i t)).2 : ℝ) < 1 :=
          (hcol.symm_lt (K i t).1 _ (hK i t).2).trans hcol.lt_one
        have d1 : DifferentiableAt ℝ (fun u => ((Φ.symm (K i u)).2 : ℝ)) t :=
          ((contMDiff_iff_contDiff.1 (Manifold.contMDiff_val_snd.comp
            (Φ.symm.contMDiff.comp (K.contMDiff i)))).differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)) t
        have d2 : DifferentiableAt ℝ (fun u => ((K i u).2 : ℝ)) t :=
          ((contMDiff_iff_contDiff.1 (Manifold.contMDiff_val_snd.comp
            (K.contMDiff i))).differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)) t
        rw [deriv_fun_add (d1.const_mul _) (d2.const_mul _), deriv_const_mul_field,
          deriv_const_mul_field] at h2
        refine Eq.trans ?_ h2
        rw [← Manifold.mfderiv_cylinder_snd_apply_zero (hKd i t)
          (lt_of_le_of_lt (hK i t).2 hcol.eta_lt_one)]
        have h4 := Manifold.mfderiv_cylinder_snd_apply_zero hc.mdifferentiableAt hlt
        rw [hc.mfderiv] at h4
        exact congrArg (fun z => (1 - Real.smoothTransition s) * z + _) h4
    · have key : ∀ (i j : Fin n) (t t' : ℝ), (Φ.symm (K i t)).1 = (Φ.symm (K j t')).1 →
          ((K i t).2 : ℝ) < (K j t').2 →
          (1 - Real.smoothTransition s) * (Φ.symm (K i t)).2 + Real.smoothTransition s * (K i t).2 <
          (1 - Real.smoothTransition s) * (Φ.symm (K j t')).2 +
            Real.smoothTransition s * (K j t').2 := fun i j t t' e hlt => by
        have h2 : ((Φ.symm (K i t)).2 : ℝ) < (Φ.symm (K j t')).2 :=
          (hcol.symm_snd_lt_iff (hK i t).2 (hK j t').2 e).2 hlt
        obtain ⟨r0, r1⟩ := hr s
        rcases r0.eq_or_lt with h | h
        · rw [← h]; simpa using h2
        · nlinarith [mul_lt_mul_of_pos_left hlt h, mul_le_mul_of_nonneg_left h2.le (sub_nonneg.2 r1)]
      have h3 : ((K i t).2 : ℝ) = (K j t').2 := le_antisymm
        (not_lt.1 fun hlt => (key j i t' t e1.symm hlt).ne' e2)
        (not_lt.1 fun hlt => (key i j t t' e1 hlt).ne e2)
      exact K.injective (Prod.ext (hcol.slice_injective (hK i t).2 (e1.trans
        (congrArg (fun q => (Φ.symm q).1) (Prod.ext rfl (Subtype.ext h3.symm))))) (Subtype.ext h3))
    · intro i t
      simp
    · intro i t
      simp [(hT i t).1, (hT i t).2]
  -- the path of slices
  set w : Fin n → ℝ → ℝ → ℝ := fun i s t =>
    (1 - Real.smoothTransition s) * (K i t).2 + Real.smoothTransition s * η with hw
  have hwm : ∀ i s t, 0 < w i s t ∧ w i s t ≤ η := fun i s t => by
    obtain ⟨r0, r1⟩ := hr s
    refine ⟨?_, ?_⟩
    · rcases r0.eq_or_lt with h | h
      · simp [hw, ← h, (hK i t).1]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 r1) (K i t).2.2.1)
          (mul_pos h hcol.pos)
    · simp only [hw]
      nlinarith [(hK i t).2]
  have hw01 : ∀ i s t, w i s t ∈ Icc (0 : ℝ) 1 := fun i s t =>
    ⟨(hwm i s t).1.le, (hwm i s t).2.trans hcol.eta_lt_one.le⟩
  have hwv : ∀ i s t, ((projIcc (0 : ℝ) 1 zero_le_one (w i s t) : unitInterval) : ℝ) = w i s t :=
    fun i s t => congrArg Subtype.val (projIcc_of_mem zero_le_one (hw01 i s t))
  have hmove : T.IsotopicB
      (K.mapDiffeo (b.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞))) := by
    have hγ : ∀ i, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (J.prod (𝓡∂ 1)) ∞ fun z : ℝ × ℝ =>
        (((K i z.2).1, projIcc 0 1 zero_le_one (w i z.1 z.2)) : N × unitInterval) := fun i =>
      Manifold.contMDiff_prodMk_projIcc (contMDiff_fst.comp (hKs i))
        (((contMDiff_const.sub hσ).mul (hu i)).add (hσ.mul contMDiff_const))
        fun z => hw01 i z.1 z.2
    refine isotopicB_of_cylinderFamily
      (fun i s t => (Φ.symm ((K i t).1, projIcc 0 1 zero_le_one (w i s t))).1)
      (fun i _ t => ((K i t).2 : ℝ))
      (fun i => contMDiff_fst.comp (Φ.symm.contMDiff.comp (hγ i))) hu
      (fun i s t => ⟨(hK i t).1, lt_of_le_of_lt (hK i t).2 hcol.eta_lt_one⟩)
      (fun i s t => ⟨by simp only [hw, K.periodic i t], by rw [K.periodic i t]⟩)
      (fun i s t h1 h2 => hKne i t ?_) (fun i j s t t' e1 e2 => ?_) ?_ ?_
    · have hγd : MDifferentiableAt 𝓘(ℝ) (J.prod (𝓡∂ 1))
          (fun u => (((K i u).1, projIcc 0 1 zero_le_one (w i s u)) : N × unitInterval)) t :=
        (((hγ i).comp ((contMDiff_const (c := s)).prodMk contMDiff_id)).mdifferentiable
          (by simp : (∞ : ℕ∞ω) ≠ 0)) t
      have hlt : w i s t < 1 := lt_of_le_of_lt (hwm i s t).2 hcol.eta_lt_one
      have hsnd := Manifold.mfderiv_cylinder_snd_apply_zero hγd (by rw [hwv]; exact hlt)
      simp only [hwv] at hsnd
      have d2 : DifferentiableAt ℝ (fun u => ((K i u).2 : ℝ)) t :=
        ((contMDiff_iff_contDiff.1 (Manifold.contMDiff_val_snd.comp
          (K.contMDiff i))).differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)) t
      rw [show deriv (fun u => w i s u) t = 0 by
        simp only [hw, deriv_add_const, deriv_const_mul_field]
        exact mul_eq_zero_of_right _ h2] at hsnd
      have hfst := Manifold.mfderiv_cylinder_fst_apply hγd
      have hzero := hcol.eq_zero_of_mfderiv_symm (K i t).1
        (u := projIcc 0 1 zero_le_one (w i s t)) (by rw [hwv]; exact (hwm i s t).1)
        (by rw [hwv]; exact (hwm i s t).2) (r := 1) (right_mem_Icc.2 zero_le_one)
        (v := mfderiv 𝓘(ℝ) (J.prod (𝓡∂ 1))
          (fun u => (((K i u).1, projIcc 0 1 zero_le_one (w i s u)) : N × unitInterval)) t (1 : ℝ))
        ((hfstG _ t hγd).trans h1)
        (by rw [sub_self, zero_mul, zero_add, one_mul]; exact hsnd)
      refine Prod.ext ?_ (Manifold.euclideanSpaceOne_ext
        ((Manifold.mfderiv_cylinder_snd_apply_zero (hKd i t)
          (lt_of_le_of_lt (hK i t).2 hcol.eta_lt_one)).trans h2))
      refine (Manifold.mfderiv_cylinder_fst_apply (hKd i t)).trans (hfst.symm.trans ?_)
      exact congrArg Prod.fst hzero
    · have hwe : w i s t = w j s t' := by simp only [hw, e2]
      refine K.injective (Prod.ext (hcol.slice_injective (u := projIcc 0 1 zero_le_one (w i s t))
        (by rw [hwv]; exact (hwm i s t).2) ?_) (Subtype.ext e2))
      rw [hwe] at e1 ⊢
      exact e1
    · intro i t
      simp [hw, (hT i t).1, (hT i t).2, projIcc_val]
    · intro i t
      simp [hw, b, η', projIcc_of_mem zero_le_one
        (⟨hcol.pos.le, hcol.eta_lt_one.le⟩ : η ∈ Icc (0 : ℝ) 1)]
  -- undo the slice
  have hb : ∀ q, (b.symm.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞))
      ((b.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞)) q) = q := fun q =>
    Prod.ext (b.symm_apply_apply q.1) rfl
  refine ⟨b.symm, fun x => ?_, ?_⟩
  · have hx := hcol.preserves_sliceDiffeomorph hpres (u := η') hcol.pos le_rfl (b.symm x)
    have hid := o'.preservesAt_id (b.symm x)
    rw [show (id : N → N) = b.symm ∘ b from (funext b.symm_apply_apply).symm] at hid
    have := Manifold.Orientation.PreservesAt.of_comp_right hx hid
      (b.symm.mdifferentiable (by simp) _) (b.mdifferentiable (by simp) _)
    simpa [b] using this
  · have hall : L.IsotopicB (K.mapDiffeo (b.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞))) :=
      (hisoA.trans hisoC).trans (hisoT.trans hmove)
    have h2 := hall.mapDiffeo (b.symm.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞))
    have heq : (K.mapDiffeo (b.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞))).mapDiffeo
        (b.symm.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞)) = K :=
      Link.ext fun i t => hb (K i t)
    rw [heq] at h2
    exact (hisoA.mapDiffeo Φ).trans h2.symm

end Knot.Link
