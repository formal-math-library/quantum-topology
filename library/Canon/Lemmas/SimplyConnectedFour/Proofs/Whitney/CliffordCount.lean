/-
Meetings of two folded Clifford spheres.
-/
import Canon.Lemmas.DiscEmbedding.Dual.SignChart
import Canon.Lemmas.DiscEmbedding.GeneralData.Persistence
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.CliffordBranches

/-!
# Meetings of folded spheres

Two maps reading capped tori meet only over interior points of the caps, apart from excused pairs
near the diagonal when the maps are one.  The folded spheres then meet, for small parameters, only
along their two sheets, near the meetings of the caps, transversely, and the two sheets contribute
opposite signs.

## Main definitions

* `SimplyConnectedFour.capMap`: the cap, parametrised by the plane.
* `SimplyConnectedFour.CapMeetings`: two capped tori meeting over their caps.

## Main results

* `SimplyConnectedFour.CapMeetings.exists_separation`: nearby meetings.
* `SimplyConnectedFour.eventually_foldCore_meetings`: the meetings of the folded spheres cancel.
-/

open Set Function Filter Topology Metric Module Manifold
open HandleCalculus.Wall (squash squash_zero injective_squash norm_squash_lt
  isLocalDiffeomorph_squash)
open scoped Manifold ContDiff Real

noncomputable section

namespace SimplyConnectedFour

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

attribute [local instance] Manifold.HalfSpace.SphereModel.fact_finrank

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {Γ Γ' : ℂ × ℂ → M} {E : Set ((ℂ × ℂ) × (ℂ × ℂ))}

/-- The cap, parametrised by the plane. -/
def capMap {M : Type*} (Γ : ℂ × ℂ → M) (z : ℂ) : M := Γ (-1, squash 1 z)

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] in
/-- At the parameter zero the sheets are the cap. -/
theorem apply_foldBranch_zero (b : Bool) (z : ℂ) : Γ (foldBranch b z 0) = capMap Γ z := by
  rw [foldBranch_zero, capMap, squash, Complex.real_smul, one_div, Complex.sq_norm]

/-- An interior point of the cap is a point of its parametrisation. -/
theorem exists_capPoint_eq {w : ℂ × ℂ} (h1 : w.1 = -1) (h2 : ‖w.2‖ < 1) :
    ∃ z : ℂ, ((-1 : ℂ), squash 1 z) = w := by
  refine ⟨(OpenPartialHomeomorph.univBall (0 : ℂ) 1).symm w.2, Prod.ext h1.symm ?_⟩
  rw [← HandleCalculus.Wall.univBall_eq_squash one_pos]
  refine (OpenPartialHomeomorph.univBall (0 : ℂ) 1).right_inv ?_
  rw [OpenPartialHomeomorph.univBall_target _ one_pos]
  exact mem_ball_zero_iff.2 h2

/-- Two maps of the coordinate space which read capped tori meeting only over interior points of
the caps, pairs in `E` apart, and there transversely. -/
structure CapMeetings (Γ Γ' : ℂ × ℂ → M) (E : Set ((ℂ × ℂ) × (ℂ × ℂ))) : Prop where
  smooth : ∀ w ∈ cappedTorus, ∀ᶠ v in 𝓝 w, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) 1 Γ v
  smooth' : ∀ w ∈ cappedTorus, ∀ᶠ v in 𝓝 w, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) 1 Γ' v
  isOpen : IsOpen E
  eq_of_mem : ∀ p ∈ E, Γ p.1 = Γ' p.2 → p.1 = p.2
  diagonal : E.Nonempty → ∀ w ∈ cappedTorus, (w, w) ∈ E
  meeting : ∀ w ∈ cappedTorus, ∀ w' ∈ cappedTorus, Γ w = Γ' w' →
    (w, w') ∈ E ∨ (w.1 = -1 ∧ ‖w.2‖ < 1) ∧ w'.1 = -1 ∧ ‖w'.2‖ < 1
  transverse : ∀ z z' : ℂ, (E.Nonempty → z ≠ z') → capMap Γ z = capMap Γ' z' →
    Surjective (sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓡∂ 4) (capMap Γ) (capMap Γ') z z')

omit [T2Space M] [IsManifold (𝓡∂ 4) ∞ M] in
/-- A map smooth near each point of the capped torus is smooth on a neighbourhood. -/
theorem exists_isOpen_smooth
    (h : ∀ w ∈ cappedTorus, ∀ᶠ v in 𝓝 w, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) 1 Γ v) :
    ∃ U : Set (ℂ × ℂ), IsOpen U ∧ cappedTorus ⊆ U ∧
      ∀ v ∈ U, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) 1 Γ v :=
  ⟨interior {v | ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) 1 Γ v}, isOpen_interior,
    fun w hw => mem_interior_iff_mem_nhds.2 (h w hw), fun _ hv =>
      interior_subset (s := {v | ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) 1 Γ v}) hv⟩

/-- The part of the coordinate space near the open cap of radius `ρ`. -/
def nearCap (ρ : ℝ) : Set (ℂ × ℂ) := {w | w.1.re < 0 ∧ ‖w.2‖ < ρ}

theorem isOpen_nearCap (ρ : ℝ) : IsOpen (nearCap ρ) :=
  (isOpen_lt (Complex.continuous_re.comp continuous_fst) continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- **Nearby meetings** are excused or over a smaller cap. -/
theorem CapMeetings.exists_separation (h : CapMeetings Γ Γ' E) :
    ∃ (ρ : ℝ) (U : Set (ℂ × ℂ)), 0 < ρ ∧ ρ < 1 ∧ IsOpen U ∧ cappedTorus ⊆ U ∧
      (∀ v ∈ U, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) 1 Γ v ∧
        ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) 1 Γ' v) ∧
      ∀ w ∈ U, ∀ w' ∈ U, Γ w = Γ' w' → (w, w') ∈ E ∨ w ∈ nearCap ρ ∧ w' ∈ nearCap ρ := by
  obtain ⟨U₁, hU₁, hKU₁, h₁⟩ := exists_isOpen_smooth h.smooth
  obtain ⟨U₂, hU₂, hKU₂, h₂⟩ := exists_isOpen_smooth h.smooth'
  have hc : ∀ w ∈ cappedTorus, ContinuousAt Γ w ∧ ContinuousAt Γ' w := fun w hw =>
    ⟨(h₁ w (hKU₁ hw)).continuousAt, (h₂ w (hKU₂ hw)).continuousAt⟩
  -- the meetings on the capped tori
  set P : Set ((ℂ × ℂ) × (ℂ × ℂ)) :=
    {p ∈ (cappedTorus ×ˢ cappedTorus) \ E | Γ p.1 = Γ' p.2} with hP
  have hKc : IsCompact ((cappedTorus ×ˢ cappedTorus) \ E) :=
    (isCompact_cappedTorus.prod isCompact_cappedTorus).diff h.isOpen
  have hPc : IsCompact P := by
    refine hKc.of_isClosed_subset ?_ fun p hp => hp.1
    exact (hKc.isClosed.isClosed_eq
      ((continuousOn_of_forall_continuousAt fun w hw => (hc w hw).1).comp continuous_fst.continuousOn
        fun p hp => hp.1.1)
      ((continuousOn_of_forall_continuousAt fun w hw => (hc w hw).2).comp continuous_snd.continuousOn
        fun p hp => hp.1.2))
  obtain ⟨ρ₀, hρ₀, hρP⟩ : ∃ ρ < 1, ∀ p ∈ P, ‖p.1.2‖ ≤ ρ ∧ ‖p.2.2‖ ≤ ρ := by
    rcases P.eq_empty_or_nonempty with he | hne
    · exact ⟨0, one_pos, by simp [he]⟩
    · obtain ⟨p, hp, hmax⟩ := hPc.exists_isMaxOn hne
        (f := fun p : (ℂ × ℂ) × (ℂ × ℂ) => max ‖p.1.2‖ ‖p.2.2‖) (by fun_prop)
      have hq := (h.meeting p.1 hp.1.1.1 p.2 hp.1.1.2 hp.2).resolve_left hp.1.2
      exact ⟨_, max_lt hq.1.2 hq.2.2, fun q hq' => max_le_iff.1 (hmax hq')⟩
  set ρ := max ((ρ₀ + 1) / 2) (1 / 2) with hρ
  have hρ1 : ρ < 1 := max_lt (by linarith) (by norm_num)
  set G : Set ((ℂ × ℂ) × (ℂ × ℂ)) :=
    interior {p | Γ p.1 = Γ' p.2 → p ∈ E ∨ p.1 ∈ nearCap ρ ∧ p.2 ∈ nearCap ρ}
  have hKG : cappedTorus ×ˢ cappedTorus ⊆ G := by
    rintro ⟨w, w'⟩ ⟨hw, hw'⟩
    refine mem_interior_iff_mem_nhds.2 ?_
    by_cases hmE : (w, w') ∈ E
    · exact mem_of_superset (h.isOpen.mem_nhds hmE) fun p hp _ => Or.inl hp
    by_cases hm : Γ w = Γ' w'
    · have hp := hρP (w, w') ⟨⟨⟨hw, hw'⟩, hmE⟩, hm⟩
      obtain ⟨⟨h1, -⟩, h3, -⟩ := (h.meeting w hw w' hw' hm).resolve_left hmE
      have hlt : ρ₀ < ρ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hm1 : w ∈ nearCap ρ := ⟨by simp [h1], hp.1.trans_lt hlt⟩
      have hm2 : w' ∈ nearCap ρ := ⟨by simp [h3], hp.2.trans_lt hlt⟩
      exact mem_of_superset (prod_mem_nhds ((isOpen_nearCap ρ).mem_nhds hm1)
        ((isOpen_nearCap ρ).mem_nhds hm2)) fun p hp _ => Or.inr hp
    · have hc' : ContinuousAt (fun p : (ℂ × ℂ) × (ℂ × ℂ) => (Γ p.1, Γ' p.2)) (w, w') :=
        ((hc w hw).1.comp' continuousAt_fst).prodMk ((hc w' hw').2.comp' continuousAt_snd)
      exact mem_of_superset (hc'.preimage_mem_nhds
        ((isClosed_diagonal (X := M)).isOpen_compl.mem_nhds hm)) fun p hp he => absurd he hp
  obtain ⟨V₁, V₂, hV₁, hV₂, hK₁, hK₂, hVG⟩ :=
    generalized_tube_lemma isCompact_cappedTorus isCompact_cappedTorus isOpen_interior hKG
  exact ⟨ρ, U₁ ∩ U₂ ∩ (V₁ ∩ V₂), lt_max_of_lt_right (by norm_num), hρ1,
    (hU₁.inter hU₂).inter (hV₁.inter hV₂),
    subset_inter (subset_inter hKU₁ hKU₂) (subset_inter hK₁ hK₂),
    fun v hv => ⟨h₁ v hv.1.1, h₂ v hv.1.2⟩,
    fun w hw w' hw' he => interior_subset (hVG (⟨hw.2.1, hw'.2.2⟩ : (w, w') ∈ V₁ ×ˢ V₂)) he⟩

/-! ### The parameters -/

/-- For small parameters the sheets and the spheres are in a neighbourhood of the capped torus. -/
theorem exists_fold_mem {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hKU : cappedTorus ⊆ U) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ (∀ (b : Bool) (z : ℂ) (s : ℝ), |s| < c → foldBranch b z s ∈ U) ∧
      ∀ (x : S2) (s : ℝ), 0 < s → s < c → foldCore (s ^ 2) x ∈ U := by
  obtain ⟨ε, hε, hεU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_foldCore_mem hU hKU)
  have hsq : ∀ s : ℝ, s ≠ 0 → |s| < min ε 1 → ∀ x, foldCore (s ^ 2) x ∈ U := fun s hs hsε =>
    hεU (show s ^ 2 ∈ Ioo (0 : ℝ) ε by
      refine ⟨by positivity, ?_⟩
      rw [← sq_abs]
      nlinarith [lt_min_iff.1 hsε, abs_nonneg s])
  refine ⟨min ε 1 / 2, half_pos (lt_min hε one_pos), by linarith [min_le_right ε 1], fun b z s hs => ?_,
    fun x s h0 hs => hsq s h0.ne' (by rw [abs_of_pos h0]; linarith) x⟩
  rcases eq_or_ne s 0 with rfl | hs0
  · refine hKU (Or.inr ⟨?_, ?_⟩)
    · exact congrArg Prod.fst (foldBranch_zero b z)
    · have h' : (foldBranch b z 0).2 = squash 1 z := by
        rw [foldBranch_zero, squash, Complex.real_smul, one_div, Complex.sq_norm]
      rw [mem_closedBall_zero_iff, h']
      exact (norm_squash_lt one_pos z).le
  · rw [← foldCore_hemisphere b z hs0]
    exact hsq s hs0 (by linarith [abs_nonneg s]) _

/-- A property of small squashed parameters is a property of small parameters. -/
theorem eventually_of_squash {P : ℝ → Prop} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ τ in 𝓝 (0 : ℝ), P (squash c τ)) : ∀ᶠ s in 𝓝[>] (0 : ℝ), P s := by
  have hopen := (isLocalDiffeomorph_squash (E := ℝ) hc).isLocalHomeomorph.isOpenMap
  have := hopen.nhds_le (0 : ℝ)
  rw [squash_zero] at this
  exact nhdsWithin_le_nhds (this (mem_map.2 h))

omit [T2Space M] [IsManifold (𝓡∂ 4) ∞ M] in
/-- A sheet as a smooth family. -/
theorem contMDiff_branchFamily {U : Set (ℂ × ℂ)}
    (hΓ : ∀ v ∈ U, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) 1 Γ v) {c : ℝ} (hc : 0 < c) (b : Bool)
    (hcU : ∀ z s, |s| < c → foldBranch b z s ∈ U) :
    ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) 1
      (fun p : ℂ × ℝ => Γ (foldBranch b p.1 (squash c p.2))) := by
  have hs : ContDiff ℝ ∞ (squash c : ℝ → ℝ) :=
    contMDiff_iff_contDiff.1 (isLocalDiffeomorph_squash hc).contMDiff
  have hf : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℂ) 1
      (fun p : ℂ × ℝ => foldBranch b p.1 (squash c p.2)) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (((contDiff_foldBranch b).comp (contDiff_fst.prodMk (hs.comp contDiff_snd))).of_le
      (by simp)).contMDiff
  intro p
  exact (hΓ _ (hcU _ _ (by simpa [Real.norm_eq_abs] using norm_squash_lt hc p.2))).comp p (hf p)

/-- A sheet near the open cap comes from a bounded part of the plane. -/
theorem norm_le_of_mem_nearCap {b : Bool} {z : ℂ} {s ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hs : s ^ 2 ≤ (1 - ρ ^ 2) / 2) (h : foldBranch b z s ∈ nearCap ρ) :
    ‖z‖ ≤ 2 / (1 - ρ ^ 2) := by
  have h2 := h.2
  have hρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hB : 0 < 1 + (1 + s ^ 2) * Complex.normSq z :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by positivity) (Complex.normSq_nonneg z))
  simp only [foldBranch, norm_mul, Complex.norm_real, norm_inv, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.2 hB), inv_mul_eq_div, div_lt_iff₀ (Real.sqrt_pos.2 hB)] at h2
  have h3 := mul_self_lt_mul_self (norm_nonneg z) h2
  rw [mul_mul_mul_comm, Real.mul_self_sqrt hB.le, Complex.normSq_eq_norm_sq] at h3
  rw [le_div_iff₀ hρ2]
  nlinarith [sq_nonneg (‖z‖ - 1), mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg ρ)
    (sq_nonneg ‖z‖)), mul_nonneg (mul_nonneg hρ2.le hρ2.le) (sq_nonneg ‖z‖)]

/-- A point of the folded sphere near the open cap is on a sheet. -/
theorem exists_foldBranch_eq {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {s ρ : ℝ} (hs : 0 < s)
    (h : foldCore (s ^ 2) x ∈ nearCap ρ) :
    ∃ b z, hemisphere b (s • z) = x ∧ foldCore (s ^ 2) x = foldBranch b z s := by
  have hx : (x : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0 := fun h0 => by
    have h1 := h.1
    rw [foldCore_apply, h0] at h1
    simp at h1
    linarith
  obtain ⟨b, w, rfl⟩ := exists_hemisphere_eq hx
  have hw : s • s⁻¹ • w = w := by rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  refine ⟨b, s⁻¹ • w, by rw [hw], ?_⟩
  rw [← foldCore_hemisphere b (s⁻¹ • w) hs.ne', abs_of_pos hs, hw]

omit [T2Space M] [IsManifold (𝓡∂ 4) ∞ M] in
/-- The folded sphere is smooth. -/
theorem contMDiff_foldCore_comp {U : Set (ℂ × ℂ)}
    (hΓ : ∀ v ∈ U, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) 1 Γ v) {t : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hU : ∀ x : S2, foldCore t x ∈ U) :
    ContMDiff (𝓡 2) (𝓡∂ 4) 1 (fun x : S2 => Γ (foldCore t x)) := fun x => by
  have hc : ContMDiff (𝓡 2) (𝓡 4) ∞
      (fun y : S2 => Manifold.HalfSpace.SphereModel.coord (y, (0 : EuclideanSpace ℝ (Fin 2)))) :=
    Manifold.HalfSpace.SphereModel.contMDiff_coord.comp (contMDiff_id.prodMk contMDiff_const)
  have hy : Manifold.HalfSpace.SphereModel.coord (x, (0 : EuclideanSpace ℝ (Fin 2))) 0 ≠ 0 ∧
      Manifold.HalfSpace.SphereModel.coord (x, (0 : EuclideanSpace ℝ (Fin 2))) 3 ^ 2 < 1 + t := by
    simp only [Manifold.HalfSpace.SphereModel.coord,
      Manifold.HalfSpace.SphereModel.ambientCoord]
    refine ⟨by simp, ?_⟩
    simp
    linarith [sq_height_le x]
  have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ × ℂ) 1 (foldCore t) x :=
    ((isLocalDiffeomorphAt_foldPlane ht1 hy.1 hy.2).contMDiffAt.comp x (hc x)).of_le (by simp)
  exact (hΓ _ (hU x)).comp x h1

/-! ### The sum over the sheets -/

/-- The pairs which are counted: all, or the distinct ones when there are excused pairs. -/
def countedPairs {α : Type*} (E : Set ((ℂ × ℂ) × (ℂ × ℂ))) : Set (α × α) :=
  {p | E.Nonempty → p.1 ≠ p.2}

theorem isOpen_countedPairs {α : Type*} [TopologicalSpace α] [T2Space α]
    (E : Set ((ℂ × ℂ) × (ℂ × ℂ))) : IsOpen (countedPairs (α := α) E) := by
  by_cases hE : E.Nonempty
  · simpa [countedPairs, hE] using isOpen_ne_fun continuous_fst continuous_snd
  · simp [countedPairs, hE]

/-- **Sums over the sheets.**  A function carried by the disjoint images of finitely many
injective maps has the sum of their sums. -/
theorem finsum_mem_eq_sum_sheets {α β ι : Type*} [Fintype ι] (O : Set α) (σ : α → ℤ)
    (φ : ι → β → α)
    (O' : ι → Set β) (hO : ∀ i, MapsTo (φ i) (O' i) O) (hφ : ∀ i, Injective (φ i))
    (hdisj : ∀ i j, i ≠ j → ∀ p ∈ O' i, ∀ q ∈ O' j, φ i p ≠ φ j q)
    (hcov : ∀ a ∈ O, σ a ≠ 0 → ∃ i, ∃ p ∈ O' i, φ i p = a)
    (hfin : ∀ i, (O' i ∩ support (σ ∘ φ i)).Finite) :
    ∑ᶠ a ∈ O, σ a = ∑ i, ∑ᶠ p ∈ O' i, σ (φ i p) := by
  set T : ι → Set α := fun i => φ i '' (O' i ∩ support (σ ∘ φ i))
  have hset : O ∩ support σ = ⋃ i, T i := by
    refine Subset.antisymm (fun a ha => ?_) (fun a ha => ?_)
    · obtain ⟨i, p, hp, rfl⟩ := hcov a ha.1 ha.2
      exact mem_iUnion.2 ⟨i, p, ⟨hp, ha.2⟩, rfl⟩
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 ha
      exact ⟨hO i hp.1, hp.2⟩
  have h1 : ∑ᶠ a ∈ O, σ a = ∑ᶠ a ∈ ⋃ i, T i, σ a := by
    rw [← finsum_mem_inter_support, hset]
  rw [h1, finsum_mem_iUnion (t := T) (fun i j hij => disjoint_left.2 fun a ⟨p, hp', hp⟩ ⟨q, hq', hq⟩ =>
    hdisj i j hij p hp'.1 q hq'.1 (hp.trans hq.symm)) (fun i => (hfin i).image _), finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finsum_mem_image (hφ i).injOn]
  exact finsum_mem_inter_support (fun p => σ (φ i p)) (O' i)

/-- The sign of a sheet. -/
private def sheetSign (b : Bool) : ℤ := cond b 1 (-1)

omit [T2Space M] in
/-- Opposite orientations give opposite signs. -/
private theorem intersectionSign_cond (o : Manifold.Orientation (𝓡∂ 4) M) (b b' : Bool)
    (F F' : S2 → M) (x y : S2) :
    intersectionSign (cond b (sphereOrientation 2) (-sphereOrientation 2))
      (cond b' (sphereOrientation 2) (-sphereOrientation 2)) o F F' x y =
      sheetSign b * sheetSign b' *
        intersectionSign (sphereOrientation 2) (sphereOrientation 2) o F F' x y := by
  cases b <;> cases b' <;>
    simp [sheetSign, intersectionSign_neg_left, intersectionSign_neg_right]

omit [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] in
/-- A surjective sum of differentials of composites has a surjective sum of differentials. -/
theorem surjective_sumDeriv_of_comp {F F' : S2 → M} {h h' : ℂ → S2} {z z' : ℂ}
    (hF : MDifferentiableAt (𝓡 2) (𝓡∂ 4) F (h z)) (hF' : MDifferentiableAt (𝓡 2) (𝓡∂ 4) F' (h' z'))
    (hh : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) h z) (hh' : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) h' z')
    (hs : Surjective (sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓡∂ 4) (F ∘ h) (F' ∘ h') z z')) :
    Surjective (sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) F F' (h z) (h' z')) := fun v => by
  obtain ⟨⟨u, u'⟩, hu⟩ := hs v
  refine ⟨(mfderiv 𝓘(ℝ, ℂ) (𝓡 2) h z u, mfderiv 𝓘(ℝ, ℂ) (𝓡 2) h' z' u'), Eq.trans ?_ hu⟩
  exact (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 4) => x + y)
    (congrArg (fun L => L u) (mfderiv_comp z hF hh))
    (congrArg (fun L => L u') (mfderiv_comp z' hF' hh'))).symm

/-- A sheet is continuous in its arguments. -/
private theorem continuous_foldBranch {Y : Type*} [TopologicalSpace Y] (b : Bool) {f : Y → ℂ}
    {g : Y → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun y => foldBranch b (f y) (g y) :=
  (contDiff_foldBranch b).continuous.comp₂ hf hg

/-- The pairs of sheets with both points in `E` are open. -/
private theorem isOpen_sheets_mem (hE : IsOpen E) :
    IsOpen {p : (ℂ × ℂ) × ℝ | ∀ i : Bool × Bool,
      (foldBranch i.1 p.1.1 p.2, foldBranch i.2 p.1.2 p.2) ∈ E} := by
  suffices h : ∀ b b' : Bool, IsOpen ((fun p : (ℂ × ℂ) × ℝ =>
      (foldBranch b p.1.1 p.2, foldBranch b' p.1.2 p.2)) ⁻¹' E) by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => h i.1 i.2
  intro b b'
  exact hE.preimage ((continuous_foldBranch b (f := fun p : (ℂ × ℂ) × ℝ => p.1.1)
    (g := fun p => p.2) (continuous_fst.comp continuous_fst) continuous_snd).prodMk
    (continuous_foldBranch b' (f := fun p : (ℂ × ℂ) × ℝ => p.1.2)
    (g := fun p => p.2) (continuous_snd.comp continuous_fst) continuous_snd))

omit [T2Space M] [IsManifold (𝓡∂ 4) ∞ M] in
/-- Excused sheets for pairs on the diagonal at the parameter zero. -/
private theorem sheets_mem_of_diagonal (h : CapMeetings Γ Γ' E) (hE : E.Nonempty) (z : ℂ)
    (i : Bool × Bool) : (foldBranch i.1 z 0, foldBranch i.2 z 0) ∈ E := by
  have hz : (foldBranch true z 0) ∈ cappedTorus := by
    refine Or.inr ⟨congrArg Prod.fst (foldBranch_zero true z), ?_⟩
    have h' : (foldBranch true z 0).2 = squash 1 z := by
      rw [foldBranch_zero, squash, Complex.real_smul, one_div, Complex.sq_norm]
    rw [mem_closedBall_zero_iff, h']
    exact (norm_squash_lt one_pos z).le
  have he : ∀ b, foldBranch b z 0 = foldBranch true z 0 := fun b => by
    rw [foldBranch_zero, foldBranch_zero]
  rw [he i.1, he i.2]
  exact h.diagonal hE _ hz

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- **Meetings of sheets and spheres are localised.** -/
theorem exists_localisation (h : CapMeetings Γ Γ' E) :
    ∃ (c : ℝ) (U : Set (ℂ × ℂ)) (K : Set (ℂ × ℂ)), 0 < c ∧ c < 1 ∧
      (∀ v ∈ U, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) 1 Γ v ∧
        ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) 1 Γ' v) ∧
      (∀ b z s, |s| < c → foldBranch b z s ∈ U) ∧
      (∀ (x : S2) (s : ℝ), 0 < s → s < c → foldCore (s ^ 2) x ∈ U) ∧
      IsCompact K ∧ K ⊆ countedPairs (α := ℂ) E ∧
      (∀ (s : ℝ) (i : Bool × Bool), |s| < c → ∀ p ∈ countedPairs (α := ℂ) E,
        Γ (foldBranch i.1 p.1 s) = Γ' (foldBranch i.2 p.2 s) → p ∈ K) ∧
      ∀ (s : ℝ), 0 < s → s < c → ∀ q ∈ countedPairs (α := S2) E,
        Γ (foldCore (s ^ 2) q.1) = Γ' (foldCore (s ^ 2) q.2) →
        ∃ i : Bool × Bool, ∃ p ∈ countedPairs (α := ℂ) E,
          (hemisphere i.1 (s • p.1), hemisphere i.2 (s • p.2)) = q := by
  obtain ⟨ρ, U, hρ0, hρ1, hU, hKU, hsm, hsep⟩ := h.exists_separation
  obtain ⟨c, hc, hc1, hbU, hxU⟩ := exists_fold_mem hU hKU
  set R := 2 / (1 - ρ ^ 2) with hR
  set D : Set (ℂ × ℂ) := (closedBall 0 R ×ˢ closedBall 0 R) \ countedPairs (α := ℂ) E
  have hD : IsCompact D :=
    ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_closedBall (0 : ℂ) R)).diff
      (isOpen_countedPairs (α := ℂ) E)
  obtain ⟨W, I, hW, hI, hDW, hI0, hWI⟩ := generalized_tube_lemma hD
    (isCompact_singleton (x := (0 : ℝ))) (isOpen_sheets_mem h.isOpen) (by
      rintro ⟨⟨z, z'⟩, s⟩ ⟨hzz, rfl : s = 0⟩ i
      obtain ⟨hE, rfl⟩ : E.Nonempty ∧ z = z' := by simpa [countedPairs] using hzz.2
      exact sheets_mem_of_diagonal h hE z i)
  set K : Set (ℂ × ℂ) := (closedBall 0 R ×ˢ closedBall 0 R) \ W
  have hK : IsCompact K :=
    ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_closedBall (0 : ℂ) R)).diff hW
  have hKO : K ⊆ countedPairs (α := ℂ) E := fun p hp => by
    by_contra hp'
    exact hp.2 (hDW ⟨hp.1, hp'⟩)
  obtain ⟨c', hc', hcI⟩ := Metric.mem_nhds_iff.1 (inter_mem (hI.mem_nhds (hI0 rfl))
    ((continuous_pow 2).continuousAt.eventually (eventually_le_nhds
      (show (0 : ℝ) ^ 2 < (1 - ρ ^ 2) / 2 by nlinarith))))
  have hmem : ∀ (i : Bool × Bool) (p : ℂ × ℂ) (s : ℝ), |s| < min c c' →
      Γ (foldBranch i.1 p.1 s) = Γ' (foldBranch i.2 p.2 s) →
      p ∈ K ∨ foldBranch i.1 p.1 s = foldBranch i.2 p.2 s ∧ E.Nonempty := by
    intro i p s hs he
    obtain ⟨hsI, hs2⟩ := hcI (mem_ball_zero_iff.2 (lt_min_iff.1 hs).2)
    have hsc := (lt_min_iff.1 hs).1
    rcases hsep _ (hbU _ _ _ hsc) _ (hbU _ _ _ hsc) he with hE | ⟨h1, h2⟩
    · exact Or.inr ⟨h.eq_of_mem _ hE he, _, hE⟩
    · by_cases hp : p ∈ W
      · have hE := hWI (⟨hp, hsI⟩ : (p, s) ∈ W ×ˢ I) i
        exact Or.inr ⟨h.eq_of_mem _ hE he, _, hE⟩
      · exact Or.inl ⟨⟨mem_closedBall_zero_iff.2 (norm_le_of_mem_nearCap hρ0 hρ1 hs2 h1),
          mem_closedBall_zero_iff.2 (norm_le_of_mem_nearCap hρ0 hρ1 hs2 h2)⟩, hp⟩
  refine ⟨min c c', U, K, lt_min hc hc', (min_le_left _ _).trans_lt hc1, hsm,
    fun b z s hs => hbU b z s (hs.trans_le (min_le_left _ _)),
    fun x s h0 hs => hxU x s h0 (hs.trans_le (min_le_left _ _)), hK, hKO,
    fun s i hs p hp he => (hmem i p s hs he).resolve_right fun ⟨h', hE⟩ =>
      hp hE (injective_snd_foldBranch i.1 s
        (congrArg (fun w : ℂ × ℂ => w.2) h' :)),
    fun s hs0 hs q hq he => ?_⟩
  have hsc := hs.trans_le (min_le_left _ _)
  have hne : E.Nonempty → foldCore (s ^ 2) q.1 ≠ foldCore (s ^ 2) q.2 := fun hE h' =>
    hq hE (injective_foldCore (by positivity) (by nlinarith) h')
  rcases hsep _ (hxU q.1 s hs0 hsc) _ (hxU q.2 s hs0 hsc) he with hE | ⟨h1, h2⟩
  · exact absurd (h.eq_of_mem _ hE he) (hne ⟨_, hE⟩)
  obtain ⟨b, z, hz, hzb⟩ := exists_foldBranch_eq hs0 h1
  obtain ⟨b', z', hz', hzb'⟩ := exists_foldBranch_eq hs0 h2
  refine ⟨(b, b'), (z, z'), ?_, Prod.ext hz hz'⟩
  rcases hmem (b, b') (z, z') s (by rwa [abs_of_pos hs0]) (by rwa [← hzb, ← hzb'])
    with hk | ⟨hk, hE⟩
  · exact hKO hk
  · exact absurd (hzb.trans (hk.trans hzb'.symm)) (hne hE)

/-- **Meetings of two sheets persist** from the meetings of the caps. -/
theorem eventually_sheet_meetings (h : CapMeetings Γ Γ' E)
    (oC : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (oM : Manifold.Orientation (𝓡∂ 4) M)
    (i : Bool × Bool) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      {p ∈ countedPairs (α := ℂ) E |
        Γ (foldBranch i.1 p.1 s) = Γ' (foldBranch i.2 p.2 s)}.Finite ∧
      (∀ p ∈ countedPairs (α := ℂ) E, Γ (foldBranch i.1 p.1 s) = Γ' (foldBranch i.2 p.2 s) →
        Surjective (sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓡∂ 4) (fun z => Γ (foldBranch i.1 z s))
          (fun z => Γ' (foldBranch i.2 z s)) p.1 p.2)) ∧
      ∑ᶠ p ∈ countedPairs (α := ℂ) E, intersectionSign oC oC oM
        (fun z => Γ (foldBranch i.1 z s)) (fun z => Γ' (foldBranch i.2 z s)) p.1 p.2 =
      ∑ᶠ p ∈ countedPairs (α := ℂ) E,
        intersectionSign oC oC oM (capMap Γ) (capMap Γ') p.1 p.2 := by
  obtain ⟨c, U, K, hc, -, hsm, hbU, -, hK, hKO, hmeet, -⟩ := exists_localisation h
  refine eventually_of_squash hc ?_
  have habs : ∀ τ : ℝ, |squash c τ| < c := fun τ => by
    simpa [Real.norm_eq_abs] using norm_squash_lt hc τ
  set F : ℂ × ℝ → M := fun p => Γ (foldBranch i.1 p.1 (squash c p.2)) with hF
  set F' : ℂ × ℝ → M := fun p => Γ' (foldBranch i.2 p.1 (squash c p.2)) with hF'
  have hF0 : (fun z => F (z, (0 : ℝ))) = capMap Γ := funext fun z => by
    show Γ (foldBranch i.1 z (squash c (0 : ℝ))) = _
    rw [squash_zero]
    exact apply_foldBranch_zero _ z
  have hF0' : (fun z => F' (z, (0 : ℝ))) = capMap Γ' := funext fun z => by
    show Γ' (foldBranch i.2 z (squash c (0 : ℝ))) = _
    rw [squash_zero]
    exact apply_foldBranch_zero _ z
  have := DiscEmbedding.eventually_forall_meeting oC oC oM (F := F) (G := F')
    (contMDiff_branchFamily (fun v hv => (hsm v hv).1) hc i.1 (hbU i.1))
    (contMDiff_branchFamily (fun v hv => (hsm v hv).2) hc i.2 (hbU i.2))
    (by simp [Complex.finrank_real_complex]) (w₀ := (0 : ℝ)) (isOpen_countedPairs (α := ℂ) E)
    hK hKO (Eventually.of_forall fun τ p hp he => hmeet _ i (habs τ) p hp he)
    (fun p hp he => by
      rw [hF0, hF0']
      exact h.transverse p.1 p.2 hp
        ((congrFun hF0 p.1).symm.trans (he.trans (congrFun hF0' p.2))))
  refine this.mono fun τ hτ => ⟨hτ.1, hτ.2.1, hτ.2.2.trans ?_⟩
  rw [hF0, hF0']

omit [T2Space M] in
/-- The sign of a pair of sheets read on the sphere. -/
private theorem intersectionSign_sheets (oM : Manifold.Orientation (𝓡∂ 4) M)
    {oC : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ} {F F' : S2 → M} {h h' : ℂ → S2} {b b' : Bool} {z z' : ℂ}
    (hb : oC.PreservesAt (cond b (sphereOrientation 2) (-sphereOrientation 2)) h z)
    (hb' : oC.PreservesAt (cond b' (sphereOrientation 2) (-sphereOrientation 2)) h' z')
    (hF : MDifferentiableAt (𝓡 2) (𝓡∂ 4) F (h z)) (hF' : MDifferentiableAt (𝓡 2) (𝓡∂ 4) F' (h' z'))
    (hh : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) h z) (hh' : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) h' z') :
    intersectionSign (sphereOrientation 2) (sphereOrientation 2) oM F F' (h z) (h' z') =
      sheetSign b * sheetSign b' * intersectionSign oC oC oM (F ∘ h) (F' ∘ h') z z' := by
  rw [DiscEmbedding.intersectionSign_comp oM hb hb' hh hh' hF hF', intersectionSign_cond,
    ← mul_assoc]
  cases b <;> cases b' <;> simp [sheetSign]

/-- **The meetings of two folded spheres cancel.** -/
theorem eventually_foldCore_meetings (h : CapMeetings Γ Γ' E)
    (oM : Manifold.Orientation (𝓡∂ 4) M) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      {p ∈ countedPairs (α := S2) E |
        Γ (foldCore (s ^ 2) p.1) = Γ' (foldCore (s ^ 2) p.2)}.Finite ∧
      (∀ p ∈ countedPairs (α := S2) E, Γ (foldCore (s ^ 2) p.1) = Γ' (foldCore (s ^ 2) p.2) →
        Surjective (sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) (fun x => Γ (foldCore (s ^ 2) x))
          (fun x => Γ' (foldCore (s ^ 2) x)) p.1 p.2)) ∧
      ∑ᶠ p ∈ countedPairs (α := S2) E, intersectionSign (sphereOrientation 2) (sphereOrientation 2)
        oM (fun x => Γ (foldCore (s ^ 2) x)) (fun x => Γ' (foldCore (s ^ 2) x)) p.1 p.2 = 0 := by
  classical
  obtain ⟨oC, hoC⟩ := exists_preserves_hemisphere
  obtain ⟨c, U, K, hc, hc1, hsm, -, hxU, -, -, -, hcov'⟩ := exists_localisation h
  filter_upwards [eventually_all.2 (eventually_sheet_meetings h oC oM), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hc)] with s hs (hs0 : 0 < s) (hsc : s < c)
  have hs1 : s ^ 2 < 1 := by nlinarith
  set φ : Bool × Bool → ℂ × ℂ → S2 × S2 := fun i p =>
    (hemisphere i.1 (s • p.1), hemisphere i.2 (s • p.2)) with hφ
  have hcov := hcov' s hs0 hsc
  have hcore : ∀ (b : Bool) (z : ℂ), foldCore (s ^ 2) (hemisphere b (s • z)) = foldBranch b z s :=
    fun b z => by rw [← foldCore_hemisphere b z hs0.ne', abs_of_pos hs0]
  have hbinj : ∀ b, Injective fun z : ℂ => hemisphere b (s • z) := fun b =>
    (injective_hemisphere b).comp (smul_right_injective ℂ hs0.ne')
  set G : S2 → M := fun x => Γ (foldCore (s ^ 2) x) with hG
  set G' : S2 → M := fun x => Γ' (foldCore (s ^ 2) x) with hG'
  have hmaps : ∀ i, MapsTo (φ i) (countedPairs (α := ℂ) E) (countedPairs (α := S2) E) :=
    fun i p hp hE heq => by
      obtain ⟨b, b'⟩ := i
      by_cases hb : b = b'
      · subst hb; exact hp hE (hbinj b heq)
      · exact hemisphere_ne hb _ _ heq
  have hbr : ∀ i p, G (φ i p).1 = G' (φ i p).2 →
      Γ (foldBranch i.1 p.1 s) = Γ' (foldBranch i.2 p.2 s) := fun i p he =>
    ((congrArg Γ (hcore i.1 p.1)).symm.trans he).trans (congrArg Γ' (hcore i.2 p.2))
  have hfin : ∀ i, {p ∈ countedPairs (α := ℂ) E | G (φ i p).1 = G' (φ i p).2}.Finite := fun i =>
    ((hs i).1).subset fun p hp => ⟨hp.1, hbr i p hp.2⟩
  have hGd : ContMDiff (𝓡 2) (𝓡∂ 4) 1 G := contMDiff_foldCore_comp (fun v hv => (hsm v hv).1)
    (by positivity) hs1 fun x => hxU x s hs0 hsc
  have hGd' : ContMDiff (𝓡 2) (𝓡∂ 4) 1 G' := contMDiff_foldCore_comp (fun v hv => (hsm v hv).2)
    (by positivity) hs1 fun x => hxU x s hs0 hsc
  have hhd : ∀ (b : Bool) (z : ℂ),
      MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) (fun z => hemisphere b (s • z)) z := fun b z =>
    ((contMDiff_hemisphere b).mdifferentiableAt (by simp)).comp z
      (differentiableAt_id.const_smul s).mdifferentiableAt
  have hcomp : ∀ i : Bool × Bool, G ∘ (fun z => hemisphere i.1 (s • z)) =
      (fun z => Γ (foldBranch i.1 z s)) ∧ G' ∘ (fun z => hemisphere i.2 (s • z)) =
      (fun z => Γ' (foldBranch i.2 z s)) := fun i =>
    ⟨funext fun z => congrArg Γ (hcore i.1 z), funext fun z => congrArg Γ' (hcore i.2 z)⟩
  refine ⟨?_, ?_, ?_⟩
  · refine (finite_iUnion fun i => (hfin i).image (φ i)).subset fun q hq => ?_
    obtain ⟨i, p, hp, rfl⟩ := hcov q hq.1 hq.2
    exact mem_iUnion.2 ⟨i, p, ⟨hp, hq.2⟩, rfl⟩
  · intro q hq he
    obtain ⟨i, p, hp, rfl⟩ := hcov q hq he
    have hsur : Surjective (sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓡∂ 4)
        (G ∘ fun z => hemisphere i.1 (s • z)) (G' ∘ fun z => hemisphere i.2 (s • z)) p.1 p.2) := by
      rw [(hcomp i).1, (hcomp i).2]
      exact (hs i).2.1 p hp (hbr i p he)
    exact surjective_sumDeriv_of_comp (F := G) (F' := G')
      (h := fun z => hemisphere i.1 (s • z)) (h' := fun z => hemisphere i.2 (s • z))
      (hGd.mdifferentiableAt one_ne_zero) (hGd'.mdifferentiableAt one_ne_zero)
      (hhd i.1 p.1) (hhd i.2 p.2) hsur
  · rw [finsum_mem_eq_sum_sheets _ _ φ (fun _ => countedPairs (α := ℂ) E) hmaps
      (fun i p q hpq => Prod.ext (hbinj i.1 (congrArg Prod.fst hpq))
        (hbinj i.2 (congrArg Prod.snd hpq)))
      (fun i j hij p _ q _ hpq => by
        by_cases hh : i.1 = j.1
        · exact hemisphere_ne (fun h2 => hij (Prod.ext hh h2)) _ _ (congrArg Prod.snd hpq)
        · exact hemisphere_ne hh _ _ (congrArg Prod.fst hpq))
      (fun q hq hne => hcov q hq (by
        by_contra he
        exact hne (intersectionSign_of_ne he)))
      (fun i => (hfin i).subset fun p hp => ⟨hp.1, by
        by_contra he
        exact hp.2 (intersectionSign_of_ne he)⟩)]
    have hi : ∀ i : Bool × Bool, (∑ᶠ p ∈ countedPairs (α := ℂ) E,
        intersectionSign (sphereOrientation 2) (sphereOrientation 2) oM G G' (φ i p).1 (φ i p).2) =
        sheetSign i.1 * sheetSign i.2 * ∑ᶠ p ∈ countedPairs (α := ℂ) E,
          intersectionSign oC oC oM (capMap Γ) (capMap Γ') p.1 p.2 := fun i => by
      rw [← (hs i).2.2, mul_finsum_mem]
      refine finsum_mem_congr rfl fun p _ => ?_
      rw [← (hcomp i).1, ← (hcomp i).2]
      exact intersectionSign_sheets oM (F := G) (F' := G')
        (h := fun z => hemisphere i.1 (s • z)) (h' := fun z => hemisphere i.2 (s • z)) (hoC i.1 s hs0 p.1) (hoC i.2 s hs0 p.2)
        (hGd.mdifferentiableAt one_ne_zero) (hGd'.mdifferentiableAt one_ne_zero)
        (hhd i.1 p.1) (hhd i.2 p.2)
    simp only [hi, Fintype.sum_prod_type, Fintype.sum_bool, sheetSign, cond_true, cond_false]
    ring

end SimplyConnectedFour
