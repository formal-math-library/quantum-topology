/-
Root limits of sequences of discs.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Root.Infinity
import Canon.Lemmas.Symplectic.GromovCompactness.Root.Reading

/-!
# Root limits exist

A sequence of discs whose readings converge off finitely many points is read from a point of the
edge that is none of them: that point becomes infinity, near which the convergence is smooth.  So
a subsequence converges there off finitely many points with no energy lost at infinity.

## Main definition

* `Symplectic.GromovCompactness.edgeFlip t`: the inversion followed by the translation to `(0, t)`.

## Main results

* `IsCurveSetting.exists_isRootLimit_edgeFlip`: the root limit after such a change.
* `IsCurveSetting.exists_isRootLimit`: root limits exist, after one transformation.
-/

open Set Filter Metric Matrix MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

/-- The inversion followed by the translation to the point `(0, t)` of the edge. -/
def edgeFlip (t : ℝ) : GL (Fin 2) ℂ := planeFrame (0, t) 1 * invGL

/-- It preserves the half plane with `∞`. -/
theorem preservesHalfSphere_edgeFlip (t : ℝ) : PreservesHalfSphere (edgeFlip t) :=
  (preservesHalfSphere_planeFrame rfl one_pos).mul preservesHalfSphere_invGL

/-- A finite set misses a point of the edge. -/
theorem exists_edge_notMem (B : Finset (ℝ × ℝ)) : ∃ t : ℝ, ((0 : ℝ), t) ∉ B := by
  obtain ⟨t, ht⟩ := (B.finite_toSet.preimage fun a _ b _ h => (congrArg Prod.snd h :)
    : ((fun t : ℝ => ((0 : ℝ), t)) ⁻¹' (B : Set (ℝ × ℝ))).Finite).exists_notMem
  exact ⟨t, ht⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {L : Set X} {e : X → W}
  {Ω : X → W →L[ℝ] W →L[ℝ] ℝ} {κ : ℕ → ℕ} {F : ℕ → OnePoint ℂ → X} {E₀ : ℕ → ℝ} {C : ℝ}

omit [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] in
/-- The flipped reading off the origin. -/
theorem halfReading_edgeFlip_apply (f : OnePoint ℂ → X) (t : ℝ) {x : ℝ × ℝ} (hx : x ≠ 0) :
    halfReading f (edgeFlip t) x = halfReading f 1 (affineMap (0, t) 1 (planeInv x)) := by
  rw [edgeFlip, halfReading_mul_invGL_apply f _ hx, ← one_mul (planeFrame (0, t) 1),
    halfReading_mul_planeFrame f 1 one_ne_zero, Function.comp_apply]

variable [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- Curves converging off finitely many points with their masses there: their energy measures
have a punctured limit. -/
theorem IsCurveSetting.isPuncturedMeasureLimit_energyMeasure (h : IsCurveSetting L e Ω J)
    {S : Set (ℝ × ℝ)} (hS : IsCurveSide S) {i : ℕ → Option ℕ} {v : ℕ → ℝ × ℝ → X}
    {w : ℝ × ℝ → X} {B : Finset (ℝ × ℝ)} {mass : ℝ × ℝ → ℝ}
    (hv : ∀ n, IsHolomorphicOn L (J (i n)) S univ (v n))
    (hw : IsHolomorphicOn L (J none) S univ w)
    (hconv : TendstoSmoothlyOn e S (B : Set (ℝ × ℝ))ᶜ v w)
    (hmass : ∀ z ∈ B, HasMassAt Ω e S v z (mass z)) :
    IsPuncturedMeasureLimit (fun n => energyMeasure Ω e S univ (v n))
      (energyMeasure Ω e S univ w) B mass := by
  refine ⟨fun z hz => (hmass z hz).hasLimitMass univ_mem, fun K hK hKB => ?_,
    fun x r => energyMeasure_sphere w x r, fun n x r => energyMeasure_sphere (v n) x r⟩
  simp only [measureReal_def, energyMeasure_apply_of_subset _ hK.measurableSet (subset_univ _)]
  exact tendsto_energyOn h hS.isSideSet hv hw hconv hK (subset_univ _)
    (fun x hx => disjoint_left.1 hKB hx) (Eventually.of_forall fun _ => subset_univ _)
    hK.measurableSet Subset.rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]

/-- **The root limit seen from a good point of the edge.** -/
theorem IsCurveSetting.exists_isRootLimit_edgeFlip (h : IsCurveSetting L e Ω J) :
    ∃ ħ₀ > 0, ∀ ħ ≤ ħ₀, ∀ (κ : ℕ → ℕ) (F : ℕ → OnePoint ℂ → X) (E₀ : ℕ → ℝ) (C : ℝ),
      IsDiscSequence L e Ω J κ F E₀ C → ∀ (B₀ : Finset (ℝ × ℝ)) (w₀ : ℝ × ℝ → X) (t : ℝ),
      IsHolomorphicOn L (J none) halfPlane univ w₀ →
      TendstoSmoothlyOn e halfPlane (B₀ : Set (ℝ × ℝ))ᶜ (fun n => halfReading (F n) 1) w₀ →
      ((0 : ℝ), t) ∉ B₀ →
      ∃ (ψ : ℕ → ℕ) (w w' : ℝ × ℝ → X) (B : Finset (ℝ × ℝ)) (mass : ℝ × ℝ → ℝ),
        StrictMono ψ ∧ IsRootLimit L e Ω (J none) ħ (fun n x => F (ψ n) (edgeFlip t • x))
          (E₀ ∘ ψ) w w' B mass := by
  obtain ⟨ħ₀, hħ₀, hlimit⟩ := h.exists_subseq_limit
  refine ⟨ħ₀, hħ₀, fun ħ hħ κ F E₀ C hF B₀ w₀ t hw₀ hconv₀ ht => ?_⟩
  have hS : IsCurveSide halfPlane := Or.inr rfl
  have hF' := hF.comp_smul fun _ => preservesHalfSphere_edgeFlip t
  set F' : ℕ → OnePoint ℂ → X := fun n x => F n (edgeFlip t • x) with hF'def
  obtain ⟨ψ, B, w, hψ, hBS, hw, hconv, hEw, hm⟩ := hlimit halfPlane hS κ hF.index univ isOpen_univ
    (fun _ => univ) (fun n => halfReading (F' n) 1)
    (fun n => hF'.holomorphic n 1 preservesHalfSphere_one)
    (fun z _ => ⟨1, one_pos, Eventually.of_forall fun _ => subset_univ _⟩) C
    (fun n => (hF'.energy_eq n 1 preservesHalfSphere_one).trans_le
      (ENNReal.ofReal_le_ofReal (hF.le n)))
  choose! mass hmassge hmassAt using hm
  have hconv' : TendstoSmoothlyOn e halfPlane (B : Set (ℝ × ℝ))ᶜ
      (fun n => halfReading (F' (ψ n)) 1) w := by rwa [compl_eq_univ_sdiff]
  have hEw' : energyOn Ω e halfPlane w univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEw
  have hG := hF'.comp hψ.tendsto_atTop
  set c : ℝ × ℝ := ((0 : ℝ), t)
  have hside : ∀ ζ ∈ (univ : Set (ℝ × ℝ)), affineMap c 1 ζ ∈ halfPlane ↔ ζ ∈ halfPlane :=
    fun ζ _ => affineMap_mem_halfPlane_iff rfl one_pos ζ
  set v : ℕ → ℝ × ℝ → X := fun n => halfReading (F' (ψ n)) 1 with hvdef
  set v' : ℕ → ℝ × ℝ → X := fun n => halfReading (F' (ψ n)) invGL with hv'def
  have hv'eq : ∀ n, v' n = halfReading (F (ψ n)) 1 ∘ affineMap c 1 := fun n => by
    rw [hv'def, ← halfReading_mul_planeFrame _ _ one_ne_zero, one_mul]
    simp only [hF'def, halfReading_comp, edgeFlip, mul_assoc, invGL_mul_invGL, mul_one, c]
  have hw₁ : IsHolomorphicOn L (J none) halfPlane univ (w₀ ∘ affineMap c 1) :=
    hw₀.comp_affine one_ne_zero isOpen_univ (mapsTo_univ _ _) hside
  set U : Set (ℝ × ℝ) := affineMap c 1 ⁻¹' (B₀ : Set (ℝ × ℝ))ᶜ
  have hU : IsOpen U :=
    B₀.finite_toSet.isClosed.isOpen_compl.preimage (contDiff_affineMap (n := 0)).continuous
  have hconvU : TendstoSmoothlyOn e halfPlane U v' (w₀ ∘ affineMap c 1) := by
    rw [funext hv'eq]
    exact (hconv₀.comp_subseq hψ.tendsto_atTop).comp_translate c hU (fun _ h => h)
      (fun ζ _ => hside ζ trivial) hS.isSideSet.uniqueDiffOn
  have hh : ∀ n, IsHolomorphicOn L (J (some (κ (ψ n)))) halfPlane univ (v n) :=
    fun n => hG.holomorphic n 1 preservesHalfSphere_one
  have hh' : ∀ n, IsHolomorphicOn L (J (some (κ (ψ n)))) halfPlane univ (v' n) :=
    fun n => hG.holomorphic n invGL preservesHalfSphere_invGL
  have hvv' : ∀ n x, x ≠ 0 → v' n x = v n (planeInv x) := fun n x hx => by
    simpa [hv'def, hvdef] using halfReading_mul_invGL_apply (F' (ψ n)) 1 hx
  -- the energies
  set ν : ℕ → Measure (ℝ × ℝ) := fun n => energyMeasure Ω e halfPlane univ (v n)
  set ν' := energyMeasure Ω e halfPlane univ w
  have hEv : ∀ n, energyOn Ω e halfPlane (v n) univ = ENNReal.ofReal (E₀ (ψ n)) :=
    fun n => hG.energy_eq n 1 preservesHalfSphere_one
  have : ∀ n, IsFiniteMeasure (ν n) := fun n =>
    isFiniteMeasure_energyMeasure _ (hEv n ▸ ENNReal.ofReal_ne_top)
  have : IsFiniteMeasure ν' := isFiniteMeasure_energyMeasure _ hEw'
  have hlim := h.isPuncturedMeasureLimit_energyMeasure hS hh hw hconv' hmassAt
  have happly : ∀ (u : ℝ × ℝ → X) {A : Set (ℝ × ℝ)}, MeasurableSet A →
      (energyMeasure Ω e halfPlane univ u).real A = (energyOn Ω e halfPlane u A).toReal :=
    fun u A hA => by rw [measureReal_def, energyMeasure_apply_of_subset u hA (subset_univ _)]
  have htot : Tendsto (E₀ ∘ ψ) atTop
      (𝓝 ((energyOn Ω e halfPlane w univ).toReal + ∑ z ∈ B, mass z)) := by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    -- a small square about infinity
    obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (hU.mem_nhds (show (0 : ℝ × ℝ) ∈ U by simpa [U, affineMap, c] using ht))
    obtain ⟨r, hr, hrle, hrE⟩ := exists_small_setLIntegral_closedBall hr₀
      (show ∫⁻ x in halfPlane ∩ closedBall 0 r₀,
          ENNReal.ofReal (energyDensity Ω e halfPlane (w₀ ∘ affineMap c 1) x) ≠ ⊤ from
        energyOn_ne_top_of_isCompact hw₁ h.target.contMDiff h.continuous_form hS.isSideSet
          (isCompact_closedBall _ _) (subset_univ _))
      (ENNReal.ofReal_pos.2 (show 0 < η / 4 by linarith)).ne'
    have hinner : ∀ᶠ n in atTop, (energyOn Ω e halfPlane (v' n) (closedBall 0 r)).toReal < η / 3 :=
      (tendsto_energyOn h hS.isSideSet hh' hw₁ hconvU (isCompact_closedBall 0 r) (subset_univ _)
        ((closedBall_subset_closedBall hrle).trans hr₀U)
        (Eventually.of_forall fun _ => subset_univ _) measurableSet_closedBall
        Subset.rfl).eventually_lt_const
        ((ENNReal.toReal_le_of_le_ofReal (by linarith) hrE.le).trans_lt (by linarith))
    have hballs : Tendsto (fun R : ℝ => ν'.real (closedBall 0 R)) atTop (𝓝 (ν'.real univ)) := by
      refine (ENNReal.tendsto_toReal (measure_ne_top ν' _)).comp ?_
      have hu : ⋃ R : ℝ, closedBall (0 : ℝ × ℝ) R = univ :=
        eq_univ_of_forall fun x => mem_iUnion.2 ⟨‖x‖, by simp⟩
      rw [← hu]
      exact tendsto_measure_iUnion_atTop fun a b hab => closedBall_subset_closedBall hab
    obtain ⟨R, ⟨hR, hBR⟩, hRr⟩ := (((hballs.eventually_const_lt
      (show ν'.real univ - η / 3 < ν'.real univ by linarith)).and
      ((eventually_all_finset B).2 fun z _ => (eventually_gt_atTop ‖z‖).mono
        fun R hR => show z ∈ ball (0 : ℝ × ℝ) R from mem_ball_zero_iff.2 hR)).and
      (eventually_gt_atTop r⁻¹)).exists
    have hout : ∀ n, (ν n).real (closedBall 0 R)ᶜ ≤
        (energyOn Ω e halfPlane (v' n) (closedBall 0 r)).toReal := fun n => by
      rw [happly _ measurableSet_closedBall.compl]
      refine ENNReal.toReal_mono (energyOn_ne_top_of_isCompact (hh' n) h.target.contMDiff
        h.continuous_form hS.isSideSet (isCompact_closedBall _ _) (subset_univ _)) ?_
      rw [energyOn_planeInv hS (hh n) h.target.contMDiff h.form_self (hvv' n)
        measurableSet_closedBall fun _ _ _ => mem_univ _]
      refine energyOn_mono fun x hx => ⟨planeInv x, ⟨?_, ?_⟩, planeInv_planeInv x⟩
      · rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
        exact mem_closedBall_zero_iff.2 ((norm_planeInv_le x).trans
          (inv_le_of_inv_le₀ hr (hRr.trans hx).le))
      · simp only [mem_singleton_iff, planeInv_eq_zero]
        rintro rfl
        exact hx (mem_closedBall_self ((inv_pos.2 hr).trans hRr).le)
    filter_upwards [hinner, Metric.tendsto_nhds.1 (hlim.tendsto_real_closedBall hBR) (η / 3)
      (by linarith)] with n hn1 hn2
    have hsum : E₀ (ψ n) = (ν n).real (closedBall 0 R) + (ν n).real (closedBall 0 R)ᶜ := by
      rw [measureReal_add_measureReal_compl measurableSet_closedBall, happly _ MeasurableSet.univ,
        hEv, ENNReal.toReal_ofReal (hF.nonneg _)]
    rw [Real.dist_eq] at hn2 ⊢
    have h1 := hout n
    have h2 : ν'.real (closedBall 0 R) ≤ ν'.real univ := measureReal_mono (subset_univ _)
    have h3 : ν'.real univ = (energyOn Ω e halfPlane w univ).toReal := happly _ MeasurableSet.univ
    have h4 : 0 ≤ (ν n).real (closedBall 0 R)ᶜ := measureReal_nonneg
    rw [Function.comp_apply, hsum, abs_lt]
    rw [abs_lt] at hn2
    constructor <;> linarith [hn2.1, hn2.2]
  obtain ⟨w', hw', hww', hconvinf⟩ := h.exists_tendstoSmoothlyOn_planeInv hS
    (hF.index.comp hψ.tendsto_atTop) hh hh' hvv' hw hEw' hconv' hmassAt
    (fun n => hEv n ▸ ENNReal.ofReal_ne_top)
    (htot.congr fun n => by rw [hEv, ENNReal.toReal_ofReal (hF.nonneg _), Function.comp_apply])
  exact ⟨ψ, w, w', B, mass, hψ,
    { holomorphic := hw
      holomorphic_inv := hw'
      inv_eq := hww'
      energy_ne_top := hEw'
      subset := fun z hz => (hBS hz).2
      tendsto := hconv'
      tendsto_inv := hconvinf
      hasMassAt := hmassAt
      le_mass := fun z hz => hħ.trans (hmassge z hz)
      tendsto_energy := htot }⟩

/-- **Root limits exist**: after one transformation and along a subsequence. -/
theorem IsCurveSetting.exists_isRootLimit (h : IsCurveSetting L e Ω J) :
    ∃ ħ₀ > 0, ∀ ħ ≤ ħ₀, ∀ (κ : ℕ → ℕ) (F : ℕ → OnePoint ℂ → X) (E₀ : ℕ → ℝ) (C : ℝ),
      IsDiscSequence L e Ω J κ F E₀ C →
      ∃ (ψ : ℕ → ℕ) (A : GL (Fin 2) ℂ) (w w' : ℝ × ℝ → X) (B : Finset (ℝ × ℝ))
        (mass : ℝ × ℝ → ℝ), StrictMono ψ ∧ PreservesHalfSphere A ∧
        IsRootLimit L e Ω (J none) ħ (fun n x => F (ψ n) (A • x)) (E₀ ∘ ψ) w w' B mass := by
  obtain ⟨ħ₁, hħ₁, hflip⟩ := h.exists_isRootLimit_edgeFlip
  obtain ⟨_, -, hlimit⟩ := h.exists_subseq_limit
  refine ⟨ħ₁, hħ₁, fun ħ hħ κ F E₀ C hF => ?_⟩
  obtain ⟨ψ₁, B₁, w₁, hψ₁, -, hw₁, hconv₁, -, -⟩ := hlimit halfPlane (Or.inr rfl) κ hF.index univ
    isOpen_univ (fun _ => univ) (fun n => halfReading (F n) 1)
    (fun n => hF.holomorphic n 1 preservesHalfSphere_one)
    (fun z _ => ⟨1, one_pos, Eventually.of_forall fun _ => subset_univ _⟩) C
    (fun n => (hF.energy_eq n 1 preservesHalfSphere_one).trans_le
      (ENNReal.ofReal_le_ofReal (hF.le n)))
  obtain ⟨t, ht⟩ := exists_edge_notMem B₁
  rw [← compl_eq_univ_sdiff] at hconv₁
  obtain ⟨ψ, w, w', B, mass, hψ, hroot⟩ := hflip ħ hħ _ _ _ C (hF.comp hψ₁.tendsto_atTop)
    B₁ w₁ t hw₁ hconv₁ ht
  exact ⟨ψ₁ ∘ ψ, edgeFlip t, w, w', B, mass, hψ₁.comp hψ, preservesHalfSphere_edgeFlip t, hroot⟩

end Symplectic.GromovCompactness
