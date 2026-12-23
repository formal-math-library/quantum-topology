/-
The orbit sets of a contact form as multiplicities of tubes.
-/
import Canon.EmbeddedContact.Homology
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitAction
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitClass
import Canon.Lemmas.SeibergWitten.VortexSurface.Proofs.OrbitTranslate

/-!
# Orbit sets and multiplicities

Let linear tubes surround all closed Reeb orbits of period less than `L`. The generators of embedded
contact homology of action less than `L` are the multiplicities along the tubes that belong to the
spin-c structure.

## Main results

* `SeibergWitten.VortexSurface.bijOn_generator`: this statement.
-/

open AlgebraicTopology EmbeddedContact Manifold Manifold3 Set SmoothEulerStructure
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} {T : ι → LinearTube e}

variable [IsManifold (𝓡 3) ∞ Y] [Fintype ι] {q : Set Y →₀ ℕ}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The core of a tube has one class. -/
theorem HasCoreClass.unique {T : LinearTube e}
    {h h' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} (hT : HasCoreClass T h)
    (hT' : HasCoreClass T h') : h = h' := by
  obtain ⟨σ, hσ, rfl⟩ := hT
  obtain ⟨σ', hσ', rfl⟩ := hT'
  rw [ContinuousMap.ext fun s => (hσ s).trans (hσ' s).symm]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The core of a tube has a class. -/
theorem exists_hasCoreClass (T : LinearTube e) : ∃ h, HasCoreClass T h := by
  have h0 (t : ℝ) : ‖((t, 0) : ℝ × ℂ).2‖ < T.radius := by simpa using T.radius_pos
  have hc : Continuous fun t : ℝ => T (t, 0) := continuous_iff_continuousAt.2 fun t =>
    (LinearTube.contMDiffAt (h0 t)).continuousAt.comp (f := fun t : ℝ => (t, (0 : ℂ)))
      (by fun_prop)
  exact ⟨_, ⟨fun s => T (T.period * (s : Fin 2 → ℝ) 1, 0),
    hc.comp (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))⟩,
    fun _ => rfl, rfl⟩

variable [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsContactForm o α)
  (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
  (hT : ∀ i t, IsReebVector α (T i (t, 0)) (e 0 (T i (t, 0))))
include hα hd hT

/-- The class of a set of cores. -/
theorem hasOrbitSetClass_iff (hq : ∀ C ∈ q.support, ∃ i, C = (T i).orbit)
    {h : ι → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} (hh : ∀ i, HasCoreClass (T i) (h i)) {Γ} :
    HasOrbitSetClass α q Γ ↔ ∑ i, q (T i).orbit • h i = Γ := by
  have key (f : Set Y → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y))
      (hf : ∀ C ∈ q.support, HasOrbitClass α C (f C)) :
      q.sum (fun C k => k • f C) = ∑ i, q (T i).orbit • h i := by
    conv_lhs => rw [eq_sum_single hd hq]
    rw [← Finsupp.sum_finsetSum_index (by simp) fun C k l => add_smul k l _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_single_index (zero_smul ℕ (f _))]
    by_cases hi : q (T i).orbit = 0
    · rw [hi, zero_smul, zero_smul]
    · have h1 := hf _ (Finsupp.mem_support_iff.2 hi)
      rw [← (T i).range_core, hasOrbitClass_iff_hasCoreClass hα (hT i)] at h1
      rw [← (T i).range_core, h1.unique (hh i)]
  refine ⟨fun ⟨f, hf, h1⟩ => (key f hf).symm.trans h1, fun h1 => ?_⟩
  have hf : ∀ C ∈ q.support, HasOrbitClass α C (Function.extend (fun i => (T i).orbit) h 0 C) := by
    intro C hC
    obtain ⟨i, rfl⟩ := hq C hC
    rw [(injective_orbit hd).extend_apply h 0 i, ← (T i).range_core,
      hasOrbitClass_iff_hasCoreClass hα (hT i)]
    exact hh i
  exact ⟨_, hf, (key _ hf).trans h1⟩

/-- **The generators of embedded contact homology** of action less than `L` are the multiplicities
along the tubes that belong to the spin-c structure. -/
theorem bijOn_generator [CompactSpace Y] [ConnectedSpace Y]
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ} {L : ℝ}
    (hL : ∀ γ τ, IsReebOrbit α γ τ → τ < L → ∃ i, range γ = (T i).orbit)
    (hh : ∀ i, IsHyperbolicOrbit α (T i).orbit ↔ (T i).shear ≠ 0)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hvT : ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius → v (T i p) = ![1, 0, 0])
    (hvα : ∀ y, 0 < α y fun _ => ∑ k, v y k • e k y) {s₀ t : VectorFieldClass (𝓡 3) Y}
    (hs : IsContactSpinClass o α s₀)
    {Γ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} (ht : IsTranslate Γ s₀ t)
    {u : (y : Y) → TangentSpace (𝓡 3) y} (hu : IsRelativeVectorField (𝓡 3) u)
    (hut : VectorFieldClass.mk u hu = t)
    (hus : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (huT : ∀ i, ∃ d > 0, ∀ p : ℝ × ℂ, ‖p.2‖ < d → direction he u (T i p) = ![-1, 0, 0]) :
    BijOn (fun (q : EmbeddedContact.Generator α Γ) i => q.1 (T i).orbit) {q | action α q.1 < L}
        {m | IsOrbitMultiplicity he u v T L m} ∧
      ∀ q : EmbeddedContact.Generator α Γ, action α q.1 < L →
        action α q.1 = ∑ i, q.1 (T i).orbit * (T i).period := by
  choose h hhT using fun i => exists_hasCoreClass (T i)
  -- short orbit sets consist of cores
  have hcore {q : Set Y →₀ ℕ} (hq : IsOrbitSet α q) (hqL : action α q < L) :
      ∀ C ∈ q.support, ∃ i, C = (T i).orbit := fun C hC => by
    obtain ⟨γ, τ, hγ, rfl⟩ := hq C hC
    refine hL γ τ hγ ?_
    rw [← sInf_period_eq hα hγ]
    exact (sInf_period_le_action hC).trans_lt hqL
  -- the class of the flow
  obtain ⟨w, hws, hw0, hwv⟩ := Cylinder.exists_field_direction hv hv1 he
  have hw := isRelativeVectorField_of_contMDiff hws hw0
  have hws₀ : VectorFieldClass.mk w hw = s₀ := by
    refine (GaugeAnalysis.existsUnique_isContactSpinClass o hα).unique ⟨hα, w, hw, fun y => ?_, rfl⟩ hs
    have h1 := he.coeff_sum_eq w (mem_univ y)
    set c := √(∑ j, he.coeff j y (w y) ^ 2) with hc
    have hc0 : 0 < c := by
      refine Real.sqrt_pos.2 <| lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        fun h2 => ?_
      refine hw0 y (h1.trans (Finset.sum_eq_zero fun j hj => ?_))
      rw [sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h2.symm j
        hj), zero_smul]
    have h2 : w y = c • ∑ k, v y k • e k y := by
      rw [h1, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hwv, direction, Pi.smul_apply, smul_smul, smul_eq_mul, ← hc,
        mul_inv_cancel_left₀ hc0.ne']
    rw [h2]
    refine lt_of_lt_of_eq (mul_pos hc0 (hvα y)) ?_
    exact (map_smul ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) y) ℝ
      (0 : Fin 1)).symm (α y)) c _).symm
  have hsec (m : ι → ℕ) : (∃ σ, IsOrbitSection he u v T m σ) ↔ ∑ i, m i • h i = Γ := by
    rw [exists_isOrbitSection_iff hd hv hv1 hvT hw (fun y => congrFun hwv y) hhT hu hus huT,
      finsum_eq_sum_of_fintype]
    subst hws₀ hut
    exact ⟨fun h1 => (GaugeAnalysis.existsUnique_class_isTranslate o _ _).unique h1 ht,
      fun h1 => h1 ▸ ht⟩
  refine ⟨⟨fun q hq => ?_, fun q hq q' hq' h1 => ?_, fun m hm => ?_⟩, fun q hq =>
    action_eq_sum_period hα hd hT (hcore q.2.1.1 hq)⟩
  · have h1 := hcore q.2.1.1 hq
    refine ⟨(hsec _).2 ((hasOrbitSetClass_iff hα hd hT h1 hhT).1 q.2.2),
      fun i hi => q.2.1.2 _ ((hh i).2 hi), ?_⟩
    rw [← action_eq_sum_period hα hd hT h1]
    exact hq
  · refine Subtype.ext ?_
    rw [eq_sum_single hd (hcore q.2.1.1 hq), eq_sum_single hd (hcore q'.2.1.1 hq')]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (congrFun h1 i)
  · let q : Set Y →₀ ℕ := ∑ i, Finsupp.single (T i).orbit (m i)
    have hqm (i : ι) : q (T i).orbit = m i := by
      classical
      simp only [q, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single i (fun j _ hj => Finsupp.single_eq_of_ne
        fun h => hj (injective_orbit hd h.symm)) (by simp), Finsupp.single_eq_same]
    have hqT : ∀ C ∈ q.support, ∃ i, C = (T i).orbit := fun C hC => by
      classical
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hC)
      exact ⟨i, Finset.mem_singleton.1 (Finsupp.support_single_subset hi)⟩
    refine ⟨⟨q, ⟨fun C hC => ?_, fun C hC => ?_⟩, (hasOrbitSetClass_iff hα hd hT hqT hhT).2 ?_⟩, ?_,
      funext hqm⟩
    · obtain ⟨i, rfl⟩ := hqT C hC
      exact ⟨_, _, LinearTube.isReebOrbit_of_forall (hT i), (T _).range_core⟩
    · by_cases h1 : C ∈ q.support
      · obtain ⟨i, rfl⟩ := hqT C h1
        rw [hqm]
        exact hm.le_one i ((hh i).1 hC)
      · rw [Finsupp.notMem_support_iff.1 h1]
        exact zero_le_one
    · simp only [hqm]
      exact (hsec m).1 hm.exists_isOrbitSection
    · refine lt_of_eq_of_lt (action_eq_sum_period hα hd hT hqT) ?_
      simp only [hqm]
      exact hm.sum_lt

end SeibergWitten.VortexSurface
