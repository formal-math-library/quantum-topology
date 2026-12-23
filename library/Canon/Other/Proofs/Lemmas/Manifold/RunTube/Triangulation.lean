import Canon.Other.Proofs.Lemmas.Manifold.ListedTetrahedra.Triangulation
import Canon.Other.Proofs.Lemmas.Manifold.RunTube.Prisms

/-!
# The triangulation of the exterior of a tube of runs

The prisms off the tube fill the cube less the tube, and the tetrahedra through the pole are
stretched radially from their bases on the boundary of the cube out to infinity. So the listed
tetrahedra triangulate the exterior of the tube in the three-sphere, with a number of tetrahedra
linear in the pairs of runs with meeting shadows.

## Main results

* `Canon.RunTube.exists_triangulation_exterior`.
-/

noncomputable section

open Set Filter Topology

namespace Canon.RunTube

open PLDisc (IsWeight)
open SphereThree

/-- Far out in the numbers of the planes is near the north pole. -/
theorem exists_norm_bound_northPole {V : Set SphereThree} (hV : V ∈ 𝓝 northPole) :
    ∃ r : ℝ, ∀ q : Fin 3 → ℝ, r < ‖q‖ → toSphereThree (gridMap q) ∈ V := by
  obtain ⟨W, hWV, hW, hN⟩ := mem_nhds_iff.1 hV
  have hK : IsCompact ((fun q => toSphereThree (gridMap q)) ⁻¹' Wᶜ) := by
    refine (isOpenEmbedding_toSphereThree.comp gridMap.isOpenEmbedding).toIsEmbedding.isInducing
      |>.isCompact_preimage' hW.isClosed_compl.isCompact fun q hq => ?_
    rw [range_comp, gridMap.surjective.range_eq, image_univ, range_toSphereThree]
    exact fun h => hq (h.symm ▸ hN)
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨r, fun q hq => hWV (by_contra fun h => ?_)⟩
  exact (mem_closedBall_zero_iff.1 (hr h)).not_gt hq

variable {R : List Run}

/-- Being in the cube is having norm at most its half side. -/
theorem mem_gridCube_iff_norm {u : Fin 3 → ℝ} : u ∈ gridCube R ↔ ‖u‖ ≤ boxRadius R := by
  simp [gridCube, pi_norm_le_iff_of_nonneg, Real.norm_eq_abs]

/-- A point of the tube lies inside the cube. -/
theorem norm_lt_of_mem_coveredSet {u : Fin 3 → ℝ} (hu : u ∈ coveredSet R) :
    ‖u‖ < boxRadius R :=
  (pi_norm_lt_iff (by simp [boxRadius]; positivity)).2 fun i => by
    simpa [Real.norm_eq_abs] using abs_lt_of_mem_coveredSet hu i

/-- A point of the cube on one of its sides has the norm of its half side. -/
theorem norm_eq_of_side {u : Fin 3 → ℝ} (hu : u ∈ gridCube R) {i : Fin 3}
    (hi : |u i| = boxRadius R) : ‖u‖ = boxRadius R :=
  le_antisymm (mem_gridCube_iff_norm.1 hu)
    (hi.symm.trans_le (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u i))

/-- A point with the norm of the half side is on one of the sides. -/
theorem exists_side_of_norm_eq {u : Fin 3 → ℝ} (hu : ‖u‖ = boxRadius R) :
    u ∈ gridCube R ∧ ∃ i, |u i| = boxRadius R := by
  refine ⟨mem_gridCube_iff_norm.2 hu.le, ?_⟩
  by_contra hno
  push Not at hno
  refine hu.not_lt ((pi_norm_lt_iff (by simp [boxRadius]; positivity)).2 fun i => ?_)
  rw [Real.norm_eq_abs]
  exact lt_of_le_of_ne (mem_gridCube_iff_norm.2 hu.le i) (hno i)

/-- The sum of the weighted points of the vertices other than the pole. -/
def baseSum (R : List Run) (w : ℕ → ℝ) : Fin 3 → ℝ :=
  ∑ v ∈ Finset.range (poleVertex R), w v • vertexPoint R v

/-- The point of the sphere with given weights: the base stretched by the mass off the pole. -/
def spherePlace (R : List Run) (w : ℕ → ℝ) : SphereThree :=
  if w (poleVertex R) = 1 then northPole
  else toSphereThree (gridMap (((1 - w (poleVertex R)) ^ 2)⁻¹ • baseSum R w))

/-- A weight off the pole has its own point as base. -/
theorem baseSum_eq {s : List ℕ} (hs : s ∈ tetrahedra R) {w : ℕ → ℝ} (hw : IsWeight s.toFinset w)
    (h0 : w (poleVertex R) = 0) : baseSum R w = weightPoint R s w := by
  classical
  rw [weightPoint, baseSum]
  refine (Finset.sum_subset_zero_on_sdiff (s₁ := s.toFinset \ {poleVertex R}) ?_ ?_
    fun _ _ => rfl).symm.trans (Finset.sum_subset Finset.sdiff_subset fun v hv hv' => ?_)
  · intro v hv
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
    have := (tetrahedra_increasing hs).2.1 v (List.mem_toFinset.1 h1)
    simp at h2 ⊢
    omega
  · intro v hv
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
    rw [hw.eq_zero v fun h => h2 (Finset.mem_sdiff.2 ⟨h, by
      simp at h1 ⊢; omega⟩), zero_smul]
  · obtain rfl : v = poleVertex R := by simpa [hv] using hv'
    rw [h0, zero_smul]

/-- A weight on a listed tetrahedron is all at the pole, or a share of the pole and a weight off
it, whose base is in the cube off the tube, and on its boundary if the share is positive. -/
theorem weight_cases (hz : ∀ r ∈ R, |r.1.2.2| ≤ 1 ∧ |r.2.2.2| ≤ 1) {s : List ℕ}
    (hs : s ∈ tetrahedra R) {w : ℕ → ℝ} (hw : IsWeight s.toFinset w) :
    w = Pi.single (poleVertex R) 1 ∨
      ∃ (a : ℝ) (w₀ : ℕ → ℝ), 0 ≤ a ∧ a < 1 ∧ IsWeight s.toFinset w₀ ∧ w₀ (poleVertex R) = 0 ∧
        w = Pi.single (poleVertex R) a + (1 - a) • w₀ ∧ weightPoint R s w₀ ∈ gridCube R ∧
        weightPoint R s w₀ ∉ coveredSet R ∧ (0 < a → ‖weightPoint R s w₀‖ = boxRadius R) := by
  classical
  have hdec : w (poleVertex R) ≤ 1 := by
    by_cases hp : poleVertex R ∈ s.toFinset
    · exact (Finset.single_le_sum (fun v _ => hw.nonneg v) hp).trans_eq hw.sum_eq
    · rw [hw.eq_zero _ hp]; exact zero_le_one
  rcases hdec.eq_or_lt with h1 | h1
  · left
    funext v
    rcases eq_or_ne v (poleVertex R) with rfl | hv
    · simp [h1]
    · rw [Pi.single_eq_of_ne hv]
      by_cases hvs : v ∈ s.toFinset
      · have hp : poleVertex R ∈ s.toFinset := by
          by_contra hp; rw [hw.eq_zero _ hp] at h1; exact zero_ne_one h1
        have h := Finset.sum_le_sum_of_subset_of_nonneg (s := {poleVertex R, v})
          (Finset.insert_subset hp (Finset.singleton_subset_iff.2 hvs)) fun u _ _ => hw.nonneg u
        rw [Finset.sum_pair hv.symm, hw.sum_eq, h1] at h
        linarith [hw.nonneg v]
      · exact hw.eq_zero v hvs
  right
  set a := w (poleVertex R) with ha
  have ha1 : 0 < 1 - a := sub_pos.2 h1
  let w₀ : ℕ → ℝ := fun v => if v = poleVertex R then 0 else w v / (1 - a)
  have hw₀ : IsWeight s.toFinset w₀ := by
    refine ⟨fun v => ?_, fun v hv => ?_, ?_⟩
    · simp only [w₀]; split_ifs
      exacts [le_rfl, div_nonneg (hw.nonneg v) ha1.le]
    · simp [w₀, hw.eq_zero v hv]
    · have : ∀ v, w₀ v = (w v - if v = poleVertex R then a else 0) / (1 - a) := fun v => by
        simp only [w₀]; split_ifs with h <;> simp [h, ha]
      simp_rw [this, ← Finset.sum_div, Finset.sum_sub_distrib, hw.sum_eq, Finset.sum_ite_eq']
      by_cases hp : poleVertex R ∈ s.toFinset
      · rw [if_pos hp, div_self ha1.ne']
      · have h0 : a = 0 := hw.eq_zero _ hp
        rw [if_neg hp, h0]; norm_num
  refine ⟨a, w₀, hw.nonneg _, h1, hw₀, if_pos rfl, ?_, ?_⟩
  · funext v
    rcases eq_or_ne v (poleVertex R) with rfl | hv
    · simp [w₀, ha]
    · simp [w₀, hv, mul_div_cancel₀ _ ha1.ne']
  rcases List.mem_append.1 (show s ∈ prismTetrahedra R ++ (capCone R ++ sideCone R) by
    rwa [← List.append_assoc]) with hp | hc
  · obtain ⟨k1, k2⟩ := weightPoint_mem_prism hz hp hw₀
    refine ⟨k1, k2, fun h => absurd ?_ h.ne'⟩
    exact hw.eq_zero _ fun h => pole_notMem_prism hp (List.mem_toFinset.1 h)
  · obtain ⟨b, rfl, hnot, ⟨i, c, hc', hside⟩, hcube⟩ := mem_coneTetrahedron_base hc
    obtain ⟨hb, hbe⟩ := weight_to_prism (R := R) (s' := b) (fun v hv hne => by
      simpa [hne] using hv) hw₀ (if_pos rfl)
    have hval : |weightPoint R b w₀ i| = boxRadius R := by
      rw [weightPoint_apply, Finset.sum_congr rfl fun v hv => by
        rw [hside v (List.mem_toFinset.1 hv)], ← Finset.sum_mul, hb.sum_eq, one_mul]
      rcases hc' with rfl | rfl <;> simp
    have hn := norm_eq_of_side (hcube w₀ hb) hval
    rw [← hbe]
    exact ⟨hcube w₀ hb, fun h => (norm_lt_of_mem_coveredSet h).ne hn, fun _ => hn⟩

/-- The point of a share of the pole and a weight off it. -/
theorem spherePlace_combination {s : List ℕ} (hs : s ∈ tetrahedra R) {a : ℝ} (ha : a < 1)
    {w₀ : ℕ → ℝ} (hw₀ : IsWeight s.toFinset w₀) (h0 : w₀ (poleVertex R) = 0) :
    spherePlace R (Pi.single (poleVertex R) a + (1 - a) • w₀) =
      toSphereThree (gridMap ((1 - a)⁻¹ • weightPoint R s w₀)) := by
  have hp : (Pi.single (poleVertex R) a + (1 - a) • w₀ : ℕ → ℝ) (poleVertex R) = a := by
    simp [h0]
  rw [spherePlace, hp, if_neg ha.ne, ← baseSum_eq hs hw₀ h0]
  congr 2
  rw [baseSum, baseSum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv' : v ≠ poleVertex R := (Finset.mem_range.1 hv).ne
  simp [hv', smul_smul]
  congr 1
  have : (1 : ℝ) - a ≠ 0 := (sub_pos.2 ha).ne'
  field_simp

/-- The stretched base of a weight is in the cube only if the share of the pole is nought. -/
theorem norm_stretch {a : ℝ} {b : Fin 3 → ℝ} (h0 : 0 ≤ a) (h1 : a < 1) (hb : b ∈ gridCube R)
    (hn : 0 < a → ‖b‖ = boxRadius R) :
    (a = 0 ∧ ‖(1 - a)⁻¹ • b‖ ≤ boxRadius R) ∨
      (0 < a ∧ ‖(1 - a)⁻¹ • b‖ = (1 - a)⁻¹ * boxRadius R ∧
        (boxRadius R : ℝ) < (1 - a)⁻¹ * boxRadius R) := by
  rcases h0.eq_or_lt with rfl | h
  · exact .inl ⟨rfl, by simpa using mem_gridCube_iff_norm.1 hb⟩
  · refine .inr ⟨h, by rw [norm_smul, hn h, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (sub_pos.2 h1))],
      lt_mul_of_one_lt_left (by simp [boxRadius]; positivity)
      ((one_lt_inv₀ (sub_pos.2 h1)).2 (by linarith))⟩

/-- The exterior of a tube of axis-parallel runs of heights in `{-1, 0, 1}` has a triangulation
listed by `faceList`, whose size is linear in the number of pairs of runs with meeting shadows. -/
theorem exists_triangulation_exterior (hR : ∀ r ∈ R, IsAxisParallel r)
    (hz : ∀ r ∈ R, |r.1.2.2| ≤ 1 ∧ |r.2.2.2| ≤ 1) :
    ∃ T : Triangulation (exterior R), T.IsListedBy (faceList R) ∧
      T.numTetrahedra ≤ 6000 * ((meetingPairs R).length + 1) := by
  classical
  have hN : (0 : ℝ) < boxRadius R := by simp [boxRadius]; positivity
  have hext : ∀ p, p ∈ exterior R ↔ ∀ u ∈ coveredSet R, toSphereThree (gridMap u) ≠ p := fun p => by
    simp [exterior, tube_eq_image hR]
  -- the place of a weight is off the tube
  have hmem : ∀ {s}, s ∈ tetrahedra R → ∀ {w}, IsWeight s.toFinset w →
      spherePlace R w ∈ exterior R := by
    intro s hs w hw
    refine (hext _).2 fun u hu he => ?_
    rcases weight_cases hz hs hw with rfl | ⟨a, w₀, h0, h1, hw₀, hp, rfl, hb, hnb, hn⟩
    · simp [spherePlace, toSphereThree_ne_northPole] at he
    · rw [spherePlace_combination hs h1 hw₀ hp] at he
      have e := gridMap.injective (toSphereThree_injective he)
      rcases norm_stretch h0 h1 hb hn with ⟨rfl, -⟩ | ⟨-, hnorm, hlt⟩
      · exact hnb (by simpa [e] using hu)
      · rw [← e] at hnorm
        exact absurd (norm_lt_of_mem_coveredSet hu) (not_lt.2 (hnorm ▸ hlt.le))
  have hpole : ∃ s ∈ tetrahedra R, poleVertex R ∈ s := by
    obtain ⟨hb, hside⟩ := exists_side_of_norm_eq (R := R)
      (u := fun _ => (boxRadius R : ℝ)) (by simp)
    obtain ⟨s, hs, -⟩ := exists_cone_weight hb hside
    obtain ⟨b, rfl, -⟩ := mem_coneTetrahedron_base hs
    exact ⟨_, by rw [tetrahedra, List.append_assoc]; exact List.mem_append_right _ hs,
      by simp⟩
  obtain ⟨s₀, hs₀, hps₀⟩ := hpole
  have hne : northPole ∈ exterior R :=
    (hext _).2 fun u _ => toSphereThree_ne_northPole _
  let F : (ℕ → ℝ) → exterior R := fun w =>
    if h : spherePlace R w ∈ exterior R then ⟨_, h⟩ else ⟨northPole, hne⟩
  have hF : ∀ {s}, s ∈ tetrahedra R → ∀ {w}, IsWeight s.toFinset w →
      (F w : SphereThree) = spherePlace R w := by
    intro s hs w hw
    simp [F, hmem hs hw]
  have := exists_triangulation_compactFaceList (M := exterior R) (K := poleVertex R + 1)
    (ts := tetrahedra R) (fun s hs => (tetrahedra_increasing hs).1)
    (fun s hs => (tetrahedra_increasing hs).2.1) (fun s hs => (tetrahedra_increasing hs).2.2) F
    ?cont ?inj ?surj
  · obtain ⟨T, hT, hcard⟩ := this
    exact ⟨T, hT, hcard.trans (length_tetrahedra_le R)⟩
  case cont =>
    intro s hs
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr (f := spherePlace R) ?_ fun w hw => hF hs hw
    intro w hw
    rcases weight_cases hz hs hw with rfl | ⟨a, w₀, h0, h1, -, hp, rfl, -⟩
    · -- at the pole
      rw [ContinuousWithinAt, show spherePlace R (Pi.single (poleVertex R) 1) = northPole by
        simp [spherePlace]]
      intro V hV
      obtain ⟨r, hr⟩ := exists_norm_bound_northPole hV
      have hev : ∀ᶠ w' in 𝓝[{w | IsWeight s.toFinset w}] (Pi.single (poleVertex R) 1 : ℕ → ℝ),
          max 0 (1 - boxRadius R / (|r| + 1)) < w' (poleVertex R) := by
        refine eventually_nhdsWithin_of_eventually_nhds
          ((continuous_apply (poleVertex R)).continuousAt.eventually (eventually_gt_nhds ?_))
        simp only [Pi.single_eq_same, max_lt_iff, zero_lt_one, true_and]
        exact sub_lt_self 1 (by positivity)
      rw [mem_map]
      filter_upwards [hev, self_mem_nhdsWithin] with w' hw' hW
      show spherePlace R w' ∈ V
      rcases weight_cases hz hs hW with rfl | ⟨a, w₀, h0, h1, hw₀, hp, rfl, hb, -, hn⟩
      · simpa [spherePlace] using mem_of_mem_nhds hV
      · rw [spherePlace_combination hs h1 hw₀ hp]
        have ha : max 0 (1 - boxRadius R / (|r| + 1)) < a := by simpa [hp] using hw'
        obtain ⟨hapos, hagt⟩ := max_lt_iff.1 ha
        refine hr _ ?_
        rcases norm_stretch h0 h1 hb hn with ⟨rfl, -⟩ | ⟨-, hnorm, -⟩
        · exact absurd hapos (lt_irrefl 0)
        · rw [hnorm]
          have h2 : (1 - a) * (|r| + 1) < boxRadius R :=
            (lt_div_iff₀ (by positivity)).1 (by linarith)
          rw [inv_mul_eq_div, lt_div_iff₀ (sub_pos.2 h1)]
          nlinarith [le_abs_self r]
    · -- elsewhere
      have hopen : {v : ℕ → ℝ | v (poleVertex R) ≠ 1} ∈
          𝓝 (Pi.single (poleVertex R) a + (1 - a) • w₀ : ℕ → ℝ) :=
        (isOpen_ne_fun (continuous_apply _) continuous_const).mem_nhds (by simp [hp, h1.ne])
      refine ContinuousAt.continuousWithinAt (ContinuousOn.continuousAt ?_ hopen)
      refine ContinuousOn.congr (f := fun v => toSphereThree (gridMap
        (((1 - v (poleVertex R)) ^ 2)⁻¹ • baseSum R v))) ?_ fun v hv => if_neg hv
      refine continuous_toSphereThree.comp_continuousOn (gridMap.continuous.comp_continuousOn ?_)
      have hden : Continuous fun v : ℕ → ℝ => (1 - v (poleVertex R)) ^ 2 := by fun_prop
      refine ContinuousOn.smul (hden.continuousOn.inv₀
        fun v hv => pow_ne_zero 2 (sub_ne_zero.2 (Ne.symm hv))) (Continuous.continuousOn ?_)
      unfold baseSum
      fun_prop
  case inj =>
    intro s hs s' hs' w w' hw hw' he
    have he' : spherePlace R w = spherePlace R w' := by
      rw [← hF hs hw, ← hF hs' hw', he]
    rcases weight_cases hz hs hw with rfl | ⟨a, w₀, h0, h1, hw₀, hp, rfl, hb, -, hn⟩ <;>
      rcases weight_cases hz hs' hw' with rfl | ⟨a', w₀', h0', h1', hw₀', hp', rfl, hb', -, hn'⟩
    · rfl
    · rw [spherePlace_combination hs' h1' hw₀' hp'] at he'
      simp [spherePlace] at he'
      exact absurd he'.symm (toSphereThree_ne_northPole _)
    · rw [spherePlace_combination hs h1 hw₀ hp] at he'
      simp [spherePlace] at he'
      exact absurd he' (toSphereThree_ne_northPole _)
    · rw [spherePlace_combination hs h1 hw₀ hp, spherePlace_combination hs' h1' hw₀' hp'] at he'
      have e := gridMap.injective (toSphereThree_injective he')
      have haa : a = a' := by
        rcases norm_stretch h0 h1 hb hn with ⟨rfl, k⟩ | ⟨-, k, l⟩ <;>
          rcases norm_stretch h0' h1' hb' hn' with ⟨rfl, k'⟩ | ⟨-, k', l'⟩
        · rfl
        · rw [e, k'] at k; linarith
        · rw [← e, k] at k'; linarith
        · rw [e, k'] at k
          have := mul_right_cancel₀ hN.ne' k
          linarith [inv_inj.1 this]
      subst haa
      have e' := smul_right_injective _ (inv_ne_zero (sub_pos.2 h1).ne') e
      rw [weightPoint_inj hs hs' hw₀ hw₀' hp hp' e']
  case surj =>
    rintro ⟨x, hx⟩
    by_cases hxN : x = northPole
    · have hw : IsWeight s₀.toFinset (Pi.single (poleVertex R) (1 : ℝ)) :=
        IsWeight.single (List.mem_toFinset.2 hps₀)
      exact ⟨s₀, hs₀, _, hw, Subtype.ext ((hF hs₀ hw).trans (by simp [spherePlace, hxN]))⟩
    obtain ⟨u, hu⟩ : ∃ u, toSphereThree (gridMap u) = x :=
      ⟨gridMap.symm (ofSphereThree x), by simp [toSphereThree_ofSphereThree hxN]⟩
    have hnot : u ∉ coveredSet R := fun h => (hext x).1 hx u h hu
    have key : ∀ s ∈ tetrahedra R, ∀ w₀, IsWeight s.toFinset w₀ → w₀ (poleVertex R) = 0 →
        ∀ a : ℝ, 0 ≤ a → a < 1 → (a = 0 ∨ poleVertex R ∈ s) →
        (1 - a)⁻¹ • weightPoint R s w₀ = u → ∃ t ∈ tetrahedra R, ∃ w,
          IsWeight t.toFinset w ∧ F w = ⟨x, hx⟩ := by
      intro s hs w₀ hw₀ hp a h0 h1 hcase he
      have hw : IsWeight s.toFinset (Pi.single (poleVertex R) a + (1 - a) • w₀) := by
        refine ⟨fun v => ?_, fun v hv => ?_, ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
          have := mul_nonneg (sub_pos.2 h1).le (hw₀.nonneg v)
          split_ifs <;> linarith
        · rcases eq_or_ne v (poleVertex R) with rfl | hne'
          · rcases hcase with rfl | h
            · simp [hw₀.eq_zero _ hv]
            · exact absurd (List.mem_toFinset.2 h) hv
          · simp [hne', hw₀.eq_zero v hv]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hw₀.sum_eq, Finset.sum_pi_single']
          rcases hcase with rfl | h
          · simp
          · rw [if_pos (List.mem_toFinset.2 h)]; ring
      exact ⟨s, hs, _, hw, Subtype.ext
        ((hF hs hw).trans (by rw [spherePlace_combination hs h1 hw₀ hp, he, hu]))⟩
    by_cases hin : u ∈ gridCube R
    · obtain ⟨s, hs, w₀, hw₀, he⟩ := exists_prism_weight hz hin hnot
      exact key s (by rw [tetrahedra, List.append_assoc]; exact List.mem_append_left _ hs) w₀ hw₀
        (hw₀.eq_zero _ fun h => pole_notMem_prism hs (List.mem_toFinset.1 h)) 0 le_rfl one_pos
        (.inl rfl) (by simpa using he)
    · rw [mem_gridCube_iff_norm, not_le] at hin
      have hu0 : 0 < ‖u‖ := hN.trans hin
      obtain ⟨hb, hside⟩ := exists_side_of_norm_eq (R := R)
        (u := ((boxRadius R : ℝ) / ‖u‖) • u) (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hN hu0),
            div_mul_cancel₀ _ hu0.ne'])
      obtain ⟨s, hs, w₀, hw₀, hp, he⟩ := exists_cone_weight hb hside
      have hsm : s ∈ tetrahedra R := by
        rw [tetrahedra, List.append_assoc]; exact List.mem_append_right _ hs
      obtain ⟨b, hsb, -⟩ := mem_coneTetrahedron_base hs
      refine key s hsm w₀ hw₀ hp (1 - boxRadius R / ‖u‖) ?_
        (sub_lt_self 1 (div_pos hN hu0)) (.inr (by simp [hsb])) ?_
      · rw [sub_nonneg, div_le_one hu0]; exact hin.le
      · rw [he, sub_sub_cancel, inv_smul_smul₀ (div_pos hN hu0).ne']

end Canon.RunTube

end
