/-
The graphs of a glued manifold part by part.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationStokes
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossedState
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedBulk
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedData

/-!
# The graphs of a glued manifold part by part

For forms made from those of the pieces, a graph that is not crossed for given parts contributes
nothing there, and the integral of a graph is the sum of its integrals over the parts, the
configurations with a point on the seam forming a null set.

## Main results

* `QuantisationTheory.BVBFV.partIntegrand_eq_zero`,
  `QuantisationTheory.BVBFV.configurationIntegral_partIntegrand_eq_zero`
* `QuantisationTheory.BVBFV.ae_configurationIntegrand_eq_sum_parts`
* `QuantisationTheory.BVBFV.ae_configurationBulkPoint_notMem_seam`
* `QuantisationTheory.BVBFV.configurationIntegral_eq_sum_parts`
-/

open MeasureTheory Function Set
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (Gl : BoundaryGluing P₁ P₂ P)

/-- A seam point of the first piece lies over the seam. -/
theorem fold_seamPointFst (s : Gl.S) : Gl.fold (Sum.inl (seamPointFst Gl s)) = Gl.seam s :=
  congrFun Gl.isCutAlong.2.2.2.2.2.2.1.1 s

/-- A seam point of the second piece lies over the seam. -/
theorem fold_seamPointSnd (s : Gl.S) : Gl.fold (Sum.inr (seamPointSnd Gl s)) = Gl.seam s :=
  congrFun Gl.isCutAlong.2.2.2.2.2.2.1.2.1 s

/-- Interior points off the seam lie inside one piece. -/
theorem mem_joinedBulk_of_interior {p : P.M} (hp : (𝓡∂ (n + 1)).IsInteriorPoint p)
    (hs : p ∉ range Gl.seam) : ∃ b, p ∈ joinedBulk Gl b := by
  obtain ⟨-, -, -, -, -, ⟨-, -, hsurj, -⟩, ⟨hjp, hjm, -, -⟩, hbd⟩ := Gl.isCutAlong
  obtain ⟨z, rfl⟩ := hsurj p
  have hz : (𝓡∂ (n + 1)).IsInteriorPoint z := by
    refine ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint z).2 fun h => ?_
    rcases hbd.subset h with hb | ⟨s, hs'⟩ | ⟨s, hs'⟩
    · exact ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hp hb
    · exact hs ⟨s, by rw [← hs']; exact (congrFun hjp s).symm⟩
    · exact hs ⟨s, by rw [← hs']; exact (congrFun hjm s).symm⟩
  have hz' : z ∈ (𝓡∂ (n + 1)).interior (P₁.M ⊕ P₂.M) := hz
  rw [ModelWithCorners.interior_disjointUnion] at hz'
  rcases hz' with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · exact ⟨false, _, ⟨x, hx, rfl⟩, rfl⟩
  · exact ⟨true, _, ⟨x, hx, rfl⟩, rfl⟩

/-- A point inside a piece is interior and off the seam. -/
theorem interior_of_mem_joinedBulk {p : P.M} {b : Bool} (h : p ∈ joinedBulk Gl b) :
    (𝓡∂ (n + 1)).IsInteriorPoint p ∧ p ∉ range Gl.seam := by
  cases b <;> obtain ⟨z, ⟨x, hx, rfl⟩, rfl⟩ := h
  · obtain ⟨hs, hi⟩ := fold_interior Gl (ModelWithCorners.interiorPoint_inl x hx)
    exact ⟨hi, hs⟩
  · obtain ⟨hs, hi⟩ := fold_interior Gl (ModelWithCorners.interiorPoint_inr x hx)
    exact ⟨hi, hs⟩

/-- The interior of a piece is an open part of the glued manifold. -/
theorem isOpen_joinedBulk (b : Bool) : IsOpen (joinedBulk Gl b) := by
  have hf : Continuous Gl.fold := Gl.isCutAlong.2.2.2.2.2.1.1.continuous
  have key : joinedBulk Gl b = (𝓡∂ (n + 1)).interior P.M \
      Gl.fold '' (bif b then range Sum.inl else range Sum.inr) := by
    cases b <;> ext p <;> constructor
    · intro h
      refine ⟨(interior_of_mem_joinedBulk Gl h).1, ?_⟩
      obtain ⟨z, ⟨x, hx, rfl⟩, rfl⟩ := h
      rintro ⟨z', ⟨y, rfl⟩, e⟩
      have hs := (fold_interior Gl (ModelWithCorners.interiorPoint_inl x hx)).1
      refine Sum.inr_ne_inl (injOn_fold_offSeam Gl (fun h => hs ?_) hs e)
      show Gl.fold (Sum.inl x) ∈ range Gl.seam
      exact e ▸ h
    · rintro ⟨hi, hn⟩
      obtain ⟨b, hb⟩ := mem_joinedBulk_of_interior Gl hi fun ⟨s, hs⟩ =>
        hn ⟨_, ⟨_, rfl⟩, (fold_seamPointSnd Gl s).trans hs⟩
      cases b
      · exact hb
      · obtain ⟨z, ⟨y, -, rfl⟩, e⟩ := hb
        exact absurd ⟨_, ⟨y, rfl⟩, e⟩ hn
    · intro h
      refine ⟨(interior_of_mem_joinedBulk Gl h).1, ?_⟩
      obtain ⟨z, ⟨x, hx, rfl⟩, rfl⟩ := h
      rintro ⟨z', ⟨y, rfl⟩, e⟩
      have hs := (fold_interior Gl (ModelWithCorners.interiorPoint_inr x hx)).1
      refine Sum.inl_ne_inr (injOn_fold_offSeam Gl (fun h => hs ?_) hs e)
      show Gl.fold (Sum.inr x) ∈ range Gl.seam
      exact e ▸ h
    · rintro ⟨hi, hn⟩
      obtain ⟨b, hb⟩ := mem_joinedBulk_of_interior Gl hi fun ⟨s, hs⟩ =>
        hn ⟨_, ⟨_, rfl⟩, (fold_seamPointFst Gl s).trans hs⟩
      cases b
      · obtain ⟨z, ⟨y, -, rfl⟩, e⟩ := hb
        exact absurd ⟨_, ⟨y, rfl⟩, e⟩ hn
      · exact hb
  rw [key]
  refine (ModelWithCorners.isOpen_interior (n := ∞) (by simp)).sdiff ?_
  cases b
  · exact ((isCompact_range continuous_inr).image hf).isClosed
  · exact ((isCompact_range continuous_inl).image hf).isClosed

/-- A boundary part is open. -/
theorem isOpen_joinedBdry (b : Bool) : IsOpen (joinedBdry Gl b) := by
  cases b
  · exact isOpen_range_inl.preimage Gl.outer_spec.1.continuous
  · exact isOpen_range_inr.preimage Gl.outer_spec.1.continuous

/-- A point inside the first piece comes from a point of it off the seam. -/
theorem exists_inl_of_mem_joinedBulk {p : P.M} (h : p ∈ joinedBulk Gl false) :
    ∃ x, x ∉ range (seamPointFst Gl) ∧ p = Gl.fold (Sum.inl x) := by
  obtain ⟨z, ⟨x, hx, rfl⟩, rfl⟩ := h
  refine ⟨x, ?_, rfl⟩
  rintro ⟨s, rfl⟩
  exact (fold_interior Gl (ModelWithCorners.interiorPoint_inl _ hx)).1
    ⟨s, (fold_seamPointFst Gl s).symm⟩

/-- A point inside the second piece comes from a point of it off the seam. -/
theorem exists_inr_of_mem_joinedBulk {p : P.M} (h : p ∈ joinedBulk Gl true) :
    ∃ x, x ∉ range (seamPointSnd Gl) ∧ p = Gl.fold (Sum.inr x) := by
  obtain ⟨z, ⟨x, hx, rfl⟩, rfl⟩ := h
  refine ⟨x, ?_, rfl⟩
  rintro ⟨s, rfl⟩
  exact (fold_interior Gl (ModelWithCorners.interiorPoint_inr _ hx)).1
    ⟨s, (fold_seamPointSnd Gl s).symm⟩

/-- A boundary point of the first part comes from a point of the first piece off the seam. -/
theorem exists_inl_of_mem_joinedBdry {z : P.N} (h : z ∈ joinedBdry Gl false) :
    ∃ x, x ∉ range (seamPointFst Gl) ∧ P.incl z = Gl.fold (Sum.inl x) := by
  obtain ⟨y, hy⟩ := h
  refine ⟨P₁.incl y, ?_, by rw [Gl.outer_spec.2.2.2.1 z, ← hy]; rfl⟩
  have hmem : (Sum.inl y : P₁.N ⊕ P₂.N) ∈ range Gl.outer ∩ range Sum.inl :=
    ⟨⟨z, hy.symm⟩, y, rfl⟩
  rw [← image_inl_compl_seam Gl] at hmem
  obtain ⟨y', hy', e⟩ := hmem
  obtain rfl := Sum.inl_injective e
  exact fun ⟨s, hs⟩ => hy' ⟨s, P₁.incl_spec.1.injective hs⟩

/-- A boundary point of the second part comes from a point of the second piece off the seam. -/
theorem exists_inr_of_mem_joinedBdry {z : P.N} (h : z ∈ joinedBdry Gl true) :
    ∃ x, x ∉ range (seamPointSnd Gl) ∧ P.incl z = Gl.fold (Sum.inr x) := by
  obtain ⟨y, hy⟩ := h
  refine ⟨P₂.incl y, ?_, by rw [Gl.outer_spec.2.2.2.1 z, ← hy]; rfl⟩
  have hmem : (Sum.inr y : P₁.N ⊕ P₂.N) ∈ range Gl.outer ∩ range Sum.inr :=
    ⟨⟨z, hy.symm⟩, y, rfl⟩
  rw [← image_inr_compl_seam Gl] at hmem
  obtain ⟨y', hy', e⟩ := hmem
  obtain rfl := Sum.inr_injective e
  exact fun ⟨s, hs⟩ => hy' ⟨s, P₂.incl_spec.1.injective hs⟩

/-- **Configurations with a bulk point on the seam form a null set** in any charts. -/
theorem ae_configurationBulkPoint_notMem_seam {k m : ℕ} (c : Fin k → P.M) :
    ∀ᵐ u : ConfigurationVector n k m, ∀ v, u.1 v ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).target →
      configurationBulkPoint c u v ∉ range Gl.seam := by
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := k) (m := m)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun s : Gl.S => (extChartAt (𝓡 n) s).source) (fun s => isOpen_extChartAt_source s)
    fun s _ => mem_iUnion.2 ⟨s, mem_extChartAt_source s⟩
  have hseam := Gl.isCutAlong.2.1.1
  let T := fun (v : Fin k) (s : Gl.S) (h : EuclideanSpace ℝ (Fin n)) =>
    extChartAt (𝓡∂ (n + 1)) (c v) (Gl.seam ((extChartAt (𝓡 n) s).symm h))
  let D := fun (v : Fin k) (s : Gl.S) => {w : ConfigurationVector n k m | w.1 v 0 = 0 ∧
    horizontalProj n (w.1 v) ∈ (extChartAt (𝓡 n) s).target ∧
    Gl.seam ((extChartAt (𝓡 n) s).symm (horizontalProj n (w.1 v))) ∈
      (extChartAt (𝓡∂ (n + 1)) (c v)).source}
  let Ψ := fun (v : Fin k) (s : Gl.S) (w : ConfigurationVector n k m) =>
    ((update w.1 v (T v s (horizontalProj n (w.1 v))), w.2) : ConfigurationVector n k m)
  have hnull : ∀ v s, volume (Ψ v s '' D v s) = 0 := fun v s => by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (fun w hw => ?_)
      (measure_mono_null (fun w hw => hw.1) (volume_height_eq_zero v))
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.prodMk
      (differentiableAt_pi.2 fun a => ?_) differentiableAt_snd)
    by_cases ha : a = v
    · subst ha
      simp only [update_self]
      have hT : ContDiffAt ℝ ∞ (T a s) (horizontalProj n (w.1 a)) := contMDiffAt_iff_contDiffAt.1
        (((contMDiffAt_extChartAt' (by
            rw [← extChartAt_source (I := 𝓡∂ (n + 1))]
            exact hw.2.2)).comp _ hseam.contMDiffAt).comp _
          ((contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) s _ hw.2.1).contMDiffAt
            ((isOpen_extChartAt_target s).mem_nhds hw.2.1)))
      exact DifferentiableAt.comp (g := T a s)
        (f := fun w : ConfigurationVector n k m => horizontalProj n (w.1 a)) w
        (hT.differentiableAt (by simp))
        ((horizontalProj n).differentiableAt.comp w (differentiableAt_pi.1 differentiableAt_fst a))
    · simp only [update_of_ne ha]
      exact differentiableAt_pi.1 differentiableAt_fst a
  filter_upwards [ae_all_iff.2 fun v => (Filter.eventually_all_finset t).2 fun s _ =>
    measure_eq_zero_iff_ae_notMem.1 (hnull v s)] with u hu v hv
  rintro ⟨s', hs'⟩
  obtain ⟨s, hs, hs''⟩ := mem_iUnion₂.1 (ht (mem_univ s'))
  have hproj : horizontalProj n (horizontalLift n (extChartAt (𝓡 n) s s')) =
      extChartAt (𝓡 n) s s' := by
    ext j
    rfl
  refine hu v s hs ⟨(update u.1 v (horizontalLift n (extChartAt (𝓡 n) s s')), u.2),
    ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [horizontalLift_apply_zero]
  · simp only [update_self, hproj]
    exact (extChartAt (𝓡 n) s).map_source hs''
  · simp only [update_self, hproj, (extChartAt (𝓡 n) s).left_inv hs'', hs']
    exact (extChartAt (𝓡∂ (n + 1)) (c v)).map_target hv
  · refine Prod.ext ?_ rfl
    simp only [Ψ, T, update_idem, update_self, hproj, (extChartAt (𝓡 n) s).left_inv hs'', hs']
    rw [show configurationBulkPoint c u v = (extChartAt (𝓡∂ (n + 1)) (c v)).symm (u.1 v) from rfl,
      (extChartAt (𝓡∂ (n + 1)) (c v)).right_inv hv]
    exact update_eq_self v u.1

open Classical in
/-- **A graph is almost everywhere the sum of its parts.** -/
theorem ae_configurationIntegrand_eq_sum_parts {G : GaugeData n P.M P.N} {ι : Type}
    {V : Interaction n P.M ι} {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}
    (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (c : Fin k → P.M)
    (e : Fin (boundaryCount G l) → P.N) :
    configurationIntegrand P.orientation P.boundaryOrientation (graphIntegrand V G τ l Γ) c e
      =ᵐ[volume.restrict (configurationTarget c e)]
        configurationIntegrand P.orientation P.boundaryOrientation (fun x y w => ∑ part,
          partIntegrand V G τ l (joinedBulk Gl) (joinedBdry Gl) part Γ x y w) c e := by
  have hnull : volume (⋃ v : Fin k,
      {u : ConfigurationVector n k (boundaryCount G l) | u.1 v 0 = 0}) = 0 :=
    measure_iUnion_null fun v => volume_height_eq_zero v
  filter_upwards [ae_restrict_mem measurableSet_target,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hnull),
    ae_restrict_of_ae (ae_configurationBulkPoint_notMem_seam Gl c)] with u hu hu0 hus
  set x := configurationBulkPoint c u
  set y := configurationBoundaryPoint e u
  have hint' : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v) := fun v => by
    have hnn := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) (c v) (hu.1 v)
    rw [range_modelWithCornersEuclideanHalfSpace] at hnn
    exact isInteriorPoint_symm_of_pos (hu.1 v)
      (lt_of_le_of_ne hnn fun h0 => hu0 (mem_iUnion.2 ⟨v, h0.symm⟩))
  choose b hb using fun v => mem_joinedBulk_of_interior Gl (hint' v) (hus v (hu.1 v))
  refine congrArg (_ * ·) ?_
  dsimp only
  rw [Finset.sum_eq_single (Sum.elim b fun j => (Gl.outer (y j)).isRight)]
  · exact (if_pos ⟨hb, fun j => (mem_joinedBdry_iff Gl _ _).2 rfl⟩).symm
  · intro part _ hne
    refine if_neg fun hp => hne (funext ?_)
    rintro (v | j)
    · show part (Sum.inl v) = b v
      have h1 : x v ∈ joinedBulk Gl (part (Sum.inl v)) := hp.1 v
      by_contra h2
      cases hq : part (Sum.inl v) <;> cases hq' : b v <;> simp only [hq, hq', not_true] at h2
      · exact (disjoint_joinedBulk Gl).notMem_of_mem_left (hq ▸ h1) (hq' ▸ hb v)
      · exact (disjoint_joinedBulk Gl).notMem_of_mem_left (hq' ▸ hb v) (hq ▸ h1)
    · exact ((mem_joinedBdry_iff Gl _ _).1 (hp.2 j)).symm
  · simp

open Classical in
/-- **The integral of a graph is the sum over the parts.** -/
theorem configurationIntegral_eq_sum_parts {G : GaugeData n P.M P.N} {ι : Type}
    {V : Interaction n P.M ι} {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}
    (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (hint : IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (graphIntegrand V G τ l Γ)) :
    configurationIntegral P.orientation P.boundaryOrientation (graphIntegrand V G τ l Γ) =
      ∑ part, configurationIntegral P.orientation P.boundaryOrientation
        (partIntegrand V G τ l (joinedBulk Gl) (joinedBdry Gl)
          part Γ) := by
  have hi : ∀ part, IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (partIntegrand V G τ l (joinedBulk Gl) (joinedBdry Gl) part Γ) := by
    intro part
    constructor
    · intro x y h₁ h₂ h₃
      obtain ⟨Ω, hΩ⟩ := hint.1 x y h₁ h₂ h₃
      by_cases hp : (∀ v, x v ∈ joinedBulk Gl (part (Sum.inl v))) ∧
          ∀ b, y b ∈ joinedBdry Gl (part (Sum.inr b))
      · exact ⟨Ω, fun w => (if_pos hp).trans (hΩ w)⟩
      · exact ⟨0, fun w => if_neg hp⟩
    intro c e
    set A : Set (ConfigurationVector n k (boundaryCount G l)) :=
      {u | (∀ v, configurationBulkPoint c u v ∈ joinedBulk Gl (part (Sum.inl v))) ∧
        ∀ b, configurationBoundaryPoint e u b ∈ joinedBdry Gl (part (Sum.inr b))}
    have hA : MeasurableSet (configurationTarget (n := n) c e ∩ A) := by
      have hb : ∀ v, ∃ W, IsOpen W ∧
          (fun u : ConfigurationVector n k (boundaryCount G l) => configurationBulkPoint c u v) ⁻¹'
            joinedBulk Gl (part (Sum.inl v)) ∩ configurationTarget c e =
          W ∩ configurationTarget c e := fun v =>
        continuousOn_iff'.1 ((continuousOn_extChartAt_symm (c v)).comp
          ((continuous_apply v).comp continuous_fst).continuousOn fun u hu => hu.1 v) _
          (isOpen_joinedBulk Gl _)
      have hd : ∀ b, ∃ W, IsOpen W ∧
          (fun u : ConfigurationVector n k (boundaryCount G l) =>
            configurationBoundaryPoint e u b) ⁻¹'
            joinedBdry Gl (part (Sum.inr b)) ∩ configurationTarget c e =
          W ∩ configurationTarget c e := fun b =>
        continuousOn_iff'.1 ((continuousOn_extChartAt_symm (e b)).comp
          ((continuous_apply b).comp continuous_snd).continuousOn fun u hu => hu.2.1 b) _
          (isOpen_joinedBdry Gl _)
      choose W hW eW using hb
      choose W' hW' eW' using hd
      convert (measurableSet_target (c := c) (e := e)).inter
        ((MeasurableSet.iInter fun v => (hW v).measurableSet).inter
          (MeasurableSet.iInter fun b => (hW' b).measurableSet)) using 1
      ext u
      refine and_congr_right fun hu => ?_
      simp only [A, mem_inter_iff, mem_iInter, mem_ofPred_eq]
      exact and_congr (forall_congr' fun v => (and_iff_left hu).symm.trans
          ((Set.ext_iff.1 (eW v) u).trans (and_iff_left hu)))
        (forall_congr' fun b => (and_iff_left hu).symm.trans
          ((Set.ext_iff.1 (eW' b) u).trans (and_iff_left hu)))
    refine ((hint.2 c e).integrable_indicator measurableSet_target).indicator hA
      |>.integrableOn.congr_fun (fun u hu => ?_) measurableSet_target
    by_cases hu' : u ∈ A
    · rw [indicator_of_mem (show u ∈ configurationTarget c e ∩ A from ⟨hu, hu'⟩),
        indicator_of_mem hu]
      exact congrArg (_ * ·) (if_pos hu').symm
    · rw [indicator_of_notMem fun h => hu' h.2]
      exact (mul_eq_zero_of_right _ (if_neg hu')).symm
  have hs : IsConfigurationIntegrable P.orientation P.boundaryOrientation (fun x y w => ∑ part,
      partIntegrand V G τ l (joinedBulk Gl) (joinedBdry Gl) part Γ x y w) :=
    (configurationIntegral_finsetSum _ _ fun part _ => hi part).1
  have hI := fun c e => integral_congr_ae (ae_configurationIntegrand_eq_sum_parts Gl Γ c e)
  rw [← (configurationIntegral_finsetSum _ _ fun part _ => hi part).2]
  simp only [configurationIntegral, hint, hs, hI, if_true]

variable {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁)
  (c₂ : ResidualBases gf₂)
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : (p : P.M × P.M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {ι : Type} {V : Interaction n P.M ι} {k : ℕ} {τ : Fin k → V.Monomial}
  {l : List ((joinedData c₁ c₂ Gl chi chiDual eta).variables ι).Point}

/-- An insertion of the first part stands at a point of the first piece off the seam. -/
theorem exists_point_fst {x : Fin k → P.M}
    {y : Fin (boundaryCount (joinedData c₁ c₂ Gl chi chiDual eta) l) → P.N}
    {part : Fin k ⊕ Fin (boundaryCount (joinedData c₁ c₂ Gl chi chiDual eta) l) → Bool}
    (hx : ∀ v, x v ∈ joinedBulk Gl (part (Sum.inl v)))
    (hy : ∀ b, y b ∈ joinedBdry Gl (part (Sum.inr b)))
    (h : HalfEdge V (joinedData c₁ c₂ Gl chi chiDual eta) τ l)
    (hh : endPart Sum.isRight part (Sum.inl h) = false) :
    ∃ z, z ∉ range (seamPointFst Gl) ∧ h.point x y = Gl.fold (Sum.inl z) := by
  rcases h with ⟨v, p⟩ | ⟨b, p⟩
  · have hv : part (Sum.inl v) = false := hh
    exact exists_inl_of_mem_joinedBulk Gl (hv ▸ hx v)
  · have hb : part (Sum.inr b) = false := hh
    exact exists_inl_of_mem_joinedBdry Gl (hb ▸ hy b)

/-- An insertion of the second part stands at a point of the second piece off the seam. -/
theorem exists_point_snd {x : Fin k → P.M}
    {y : Fin (boundaryCount (joinedData c₁ c₂ Gl chi chiDual eta) l) → P.N}
    {part : Fin k ⊕ Fin (boundaryCount (joinedData c₁ c₂ Gl chi chiDual eta) l) → Bool}
    (hx : ∀ v, x v ∈ joinedBulk Gl (part (Sum.inl v)))
    (hy : ∀ b, y b ∈ joinedBdry Gl (part (Sum.inr b)))
    (h : HalfEdge V (joinedData c₁ c₂ Gl chi chiDual eta) τ l)
    (hh : endPart Sum.isRight part (Sum.inl h) = true) :
    ∃ z, z ∉ range (seamPointSnd Gl) ∧ h.point x y = Gl.fold (Sum.inr z) := by
  rcases h with ⟨v, p⟩ | ⟨b, p⟩
  · have hv : part (Sum.inl v) = true := hh
    exact exists_inr_of_mem_joinedBulk Gl (hv ▸ hx v)
  · have hb : part (Sum.inr b) = true := hh
    exact exists_inr_of_mem_joinedBdry Gl (hb ▸ hy b)

/-- The factor at a leaf whose form vanishes at the point is zero. -/
theorem exists_factor_eq_zero_of_residualForm {G : GaugeData n P.M P.N}
    {l : List (G.variables ι).Point} {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    {g : HalfEdge V G τ l} {a : Fin l.length} {x : Fin k → P.M}
    {y : Fin (boundaryCount G l) → P.N} (hg : Γ g = Sum.inr a)
    (h : ∀ v, (residualForm a (g.point x y)).2 v = 0) :
    ∃ q f, g.factor Γ x y = some f ∧ f.1 = ⟨q, 0⟩ := by
  refine ⟨(residualForm a (g.point x y)).1,
    (⟨(residualForm a (g.point x y)).1,
      (residualForm a (g.point x y)).2.compContinuousLinearMap (g.pointDeriv y)⟩, some a), ?_,
    congrArg (fun φ => (⟨(residualForm a (g.point x y)).1, φ⟩ :
        HomForm (ConfigurationVector n k (boundaryCount G l))))
      (ContinuousAlternatingMap.ext fun v => h _)⟩
  rw [HalfEdge.factor, hg]

/-- An `A`-representative vanishing at the point gives a zero form. -/
theorem residualForm_apply_of_chi_eq_zero {G : GaugeData n P.M P.N}
    {l : List (G.variables ι).Point} {a : Fin l.length} {i : ι} {r : G.Res}
    (hl : (l.get a).1 = Sum.inl (true, i, r)) {p : P.M}
    (h : ∀ v, (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (G.deg r)]→L[ℝ] ℝ from G.chi r p) v = 0) :
    ∀ v, (residualForm a p).2 v = 0 := by
  unfold residualForm
  generalize l.get a = e at hl ⊢
  obtain ⟨e, c⟩ := e
  cases hl
  intro v
  exact mul_eq_zero_of_right _ (h v)

/-- A `B`-representative vanishing at the point gives a zero form. -/
theorem residualForm_apply_of_chiDual_eq_zero {G : GaugeData n P.M P.N}
    {l : List (G.variables ι).Point} {a : Fin l.length} {i : ι} {r : G.Res}
    (hl : (l.get a).1 = Sum.inl (false, i, r)) {p : P.M}
    (h : ∀ v, (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - G.deg r)]→L[ℝ] ℝ from
      G.chiDual r p) v = 0) : ∀ v, (residualForm a p).2 v = 0 := by
  unfold residualForm
  generalize l.get a = e at hl ⊢
  obtain ⟨e, c⟩ := e
  cases hl
  intro v
  exact mul_eq_zero_of_right _ (h v)

/-- **A graph that is not crossed has no integrand there**: across the parts the forms vanish in
one direction. -/
theorem partIntegrand_eq_zero
    (hJ : IsJoinedForms Gl c₁ c₂ chi chiDual eta)
    (Γ : {Γ // IsGraph V (joinedData c₁ c₂ Gl chi chiDual eta) τ l Γ})
    (part : Fin k ⊕ Fin (boundaryCount (joinedData c₁ c₂ Gl chi chiDual eta) l) → Bool)
    (h : ¬ IsCrossedPairing Sum.isRight part (graphPairing Γ)) :
    partIntegrand V (joinedData c₁ c₂ Gl chi chiDual eta) τ l (joinedBulk Gl) (joinedBdry Gl)
      part Γ.1 = fun _ _ _ => 0 := by
  have hp := isEndPairing_graphPairing Γ
  obtain ⟨a, ha, hpa, hfa⟩ : ∃ a, endPart Sum.isRight part a = false ∧
      endPart Sum.isRight part (graphPairing Γ a) = true ∧ (endField a).isRight = false := by
    by_contra hno
    push Not at hno
    refine h fun u => ⟨(hp u).1, (hp u).2.1, ?_⟩
    unfold crossedOk
    split_ifs with heq hu
    · exact (hp u).2.2
    · have := hno (graphPairing Γ u) ((Bool.eq_not.2 (Ne.symm heq)).trans (congrArg (!·) hu))
        ((congrArg (endPart Sum.isRight part) (hp u).1).trans hu)
      simpa using this
    · have hu' := Bool.eq_false_iff.2 hu
      have := hno u hu' ((Bool.eq_not.2 (Ne.symm heq)).trans (congrArg (!·) hu'))
      simpa using this
  classical
  funext x y w
  rw [partIntegrand]
  refine (ite_eq_right_iff).2 fun ⟨hx, hy⟩ => ?_
  suffices hmem : ∃ g q f, HalfEdge.factor Γ.1 x y g = some f ∧ f.1 = ⟨q, 0⟩ by
    obtain ⟨g, q, f, hf, hq⟩ := hmem
    rw [graphIntegrand, wedgeValue_eq_zero_of_mem (q := q) (hq ▸ List.mem_map_of_mem
      (List.mem_append_right _ (List.mem_filterMap.2 ⟨g, mem_insertionList g, hf⟩))),
      Complex.ofReal_zero, mul_zero]
  have hΓ : ∀ g, Γ.1 g = Sum.map id Subtype.val (graphPairing Γ (Sum.inl g)) := fun g =>
    (congrFun (pairingGraph_graphPairing Γ) g).symm
  rcases a with g | r
  · refine ⟨g, ?_⟩
    obtain ⟨z, hz, ez⟩ := exists_point_fst Gl c₁ c₂ hx hy g ha
    rcases ef : g.field with i | i
    swap
    · exact absurd hfa (by simp [endField, ef])
    have hswap := (hp (Sum.inl g)).2.1
    rcases e : graphPairing Γ (Sum.inl g) with g' | r <;> rw [e] at hpa hswap
    · obtain ⟨z', hz', ez'⟩ := exists_point_snd Gl c₁ c₂ hx hy g' hpa
      refine ⟨n, (g.edgeForm x y g', none), ?_, congrArg (Sigma.mk n)
        (ContinuousAlternatingMap.ext fun v => ?_)⟩
      · simp [HalfEdge.factor, hΓ, e, ef]
      · show (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
            eta (g.point x y, g'.point x y)) _ = 0
        rw [ez, ez']
        exact DFunLike.congr_fun (hJ.eta_opposite z z' hz hz') _
    · refine exists_factor_eq_zero_of_residualForm (a := r.1) (by simp [hΓ, e]) ?_
      rcases hl : (l.get r.1).1 with ⟨_ | _, j, s⟩ | q
      · change residualEndField (l.get r.1).1 = g.field.swap at hswap
        rw [hl, ef] at hswap
        cases hswap
      · rcases s with s | s
        · change variablePart Sum.isRight (l.get r.1).1 = true at hpa
          rw [hl] at hpa
          cases hpa
        · refine residualForm_apply_of_chi_eq_zero hl fun v => ?_
          rw [ez]
          exact DFunLike.congr_fun (hJ.chi_opposite s z hz) v
      · have hn := r.2
        rw [hl] at hn
        cases hn
  · obtain ⟨g, e⟩ : ∃ g, graphPairing Γ (Sum.inr r) = Sum.inl g := ⟨_, rfl⟩
    have e' : graphPairing Γ (Sum.inl g) = Sum.inr r := e ▸ (hp (Sum.inr r)).1
    rw [e] at hpa
    obtain ⟨z, hz, ez⟩ := exists_point_snd Gl c₁ c₂ hx hy g hpa
    refine ⟨g, exists_factor_eq_zero_of_residualForm (a := r.1) (by simp [hΓ, e']) ?_⟩
    rcases hl : (l.get r.1).1 with ⟨_ | _, j, s⟩ | q
    · rcases s with s | s
      · refine residualForm_apply_of_chiDual_eq_zero hl fun v => ?_
        rw [ez]
        exact DFunLike.congr_fun (hJ.chiDual_opposite s z hz) v
      · change variablePart Sum.isRight (l.get r.1).1 = false at ha
        rw [hl] at ha
        cases ha
    · change (residualEndField (l.get r.1).1).isRight = false at hfa
      rw [hl] at hfa
      cases hfa
    · have hn := r.2
      rw [hl] at hn
      cases hn

/-- **A graph that is not crossed contributes nothing.** -/
theorem configurationIntegral_partIntegrand_eq_zero
    (hJ : IsJoinedForms Gl c₁ c₂ chi chiDual eta)
    (Γ : {Γ // IsGraph V (joinedData c₁ c₂ Gl chi chiDual eta) τ l Γ})
    (part : Fin k ⊕ Fin (boundaryCount (joinedData c₁ c₂ Gl chi chiDual eta) l) → Bool)
    (h : ¬ IsCrossedPairing Sum.isRight part (graphPairing Γ)) :
    configurationIntegral P.orientation P.boundaryOrientation
      (partIntegrand V (joinedData c₁ c₂ Gl chi chiDual eta) τ l (joinedBulk Gl) (joinedBdry Gl)
        part Γ.1) = 0 := by
  rw [partIntegrand_eq_zero Gl c₁ c₂ hJ Γ part h]
  simp [configurationIntegral, configurationIntegrand]

end QuantisationTheory.BVBFV
