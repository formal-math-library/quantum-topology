/-
The glued complex of a closed braid fills the 3-sphere once.
-/
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Rays

/-!
# The glued complex of a closed braid is the 3-sphere

The map to the sphere is one-to-one, as the columns over the faces meet only over their boundaries
and there the triangles fill each half wall once.  It is onto, as the faces cover the equator.

## Main definitions

* `QuantumHyperbolic.BraidComplex.sphereHomeo`: the homeomorphism onto the 3-sphere.

## Main results

* `QuantumHyperbolic.BraidComplex.sphereMap_injective`, `sphereMap_surjective`.
-/

noncomputable section

open Real Set Metric TuraevViro

namespace QuantumHyperbolic.BraidComplex

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k)

include hgen in
/-- The map at a point of a tetrahedron. -/
theorem sphereMap_pointAt (t : Tet w) {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    sphereMap w hgen (pointAt w t x) = tetPoint w t x := by
  rw [pointAt_of_mem t hx]
  rfl

/-- The pole is a point of the triangle. -/
theorem pole_mem : (![1, 0, 0] : Fin 3 → ℝ) ∈ stdSimplex ℝ (Fin 3) :=
  ⟨fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_three]⟩

/-- Every point of a tetrahedron is on a ray through a triangle. -/
theorem exists_coneVec {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    ∃ μ z y, 0 ≤ μ ∧ μ ≤ 1 ∧ y ∈ stdSimplex ℝ (Fin 3) ∧ coneVec μ z y = x := by
  obtain ⟨h0, h1⟩ := coneRadius_mem hx
  rcases eq_or_ne (coneRadius x) 0 with h | h
  · refine ⟨0, true, ![1, 0, 0], le_rfl, zero_le_one, pole_mem, ?_⟩
    obtain ⟨hn, hs⟩ := hx
    rw [Fin.sum_univ_four] at hs
    have := hn 2; have := hn 3
    unfold coneRadius at h
    have := min_le_left (x 0) (x 1); have := min_le_right (x 0) (x 1)
    funext i
    fin_cases i <;> simp [coneVec] <;> linarith
  · exact ⟨_, _, _, h0, h1, coneBase_mem hx h, coneVec_coneBase h⟩

include hgen in
/-- On a ray the column is linear. -/
theorem tetPoint_coneVec (t : Tet w) {μ : ℝ} (h0 : 0 ≤ μ) (z : Bool) {y : Fin 3 → ℝ}
    (hy : y ∈ stdSimplex ℝ (Fin 3)) :
    tetPoint w t (coneVec μ z y) =
      columnPoint (chart w (tetFace w t)) (chart_apply_two _) (μ • tetTriangle w t z y) := by
  unfold tetPoint
  congr 1
  have hr : coneRadius (coneVec μ z y) = μ := by
    have := mul_nonneg h0 (hy.1 0)
    cases z <;> simp [coneRadius, coneVec, this] <;> ring
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp [coneMap, hr]
  have hb : coneBase (coneVec μ z y) = y := by
    funext i
    unfold coneBase
    rw [hr]
    fin_cases i <;> cases z <;>
      simp [coneVec, abs_of_nonneg, h0, hy.1 0, mul_nonneg, hμ]
  simp only [coneMap, hr, hb]
  congr 1
  cases z
  · split_ifs with h
    · refine tetTriangle_agree hgen t hy ?_
      have hpos : 0 < μ := lt_of_le_of_ne h0 (Ne.symm hμ)
      simp [coneVec] at h
      nlinarith [hy.1 0]
    · rfl
  · exact if_pos (by simp [coneVec, mul_nonneg h0 (hy.1 0)])

/-- The triangles lie on the boundary of the double cone. -/
theorem norm_tetTriangle (t : Tet w) (z : Bool) {y : Fin 3 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 3)) :
    |(tetTriangle w t z y).1| + ‖(tetTriangle w t z y).2‖ = 1 := by
  obtain ⟨-, h0, h1⟩ := wallCoord_mem t z hy
  rw [tetTriangle_eq]
  have h := abs_wallHeight_le_one (abs_poleValue z) (abs_edgeElevation_lt_one (w := w)
    (wallLane w t z).1 (edgeTime w (wallLane w t z).1 (wallCoord w t z y).1)).le h0 h1
  simp only [halfWall, wallPoint, norm_smul, norm_lanePlace, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 h)]
  ring

include hgen in
/-- One face has one edge of the poles. -/
theorem pointAt_axis {t t' : Tet w} (hF : tetFace w t = tetFace w t') {x : Fin 4 → ℝ}
    (hx : x ∈ stdSimplex ℝ (Fin 4)) (h2 : x 2 = 0) (h3 : x 3 = 0) :
    pointAt w t x = pointAt w t' x := by
  have hr : ∀ t : Tet w, regionLabel w t = .outer ∨ regionLabel w t = .centre ∨
      ∃ c, regionLabel w t = .region c := by
    intro t
    rcases t with k | l <;> simp only [regionLabel, regionAt] <;> split_ifs <;> simp
  have hl : regionLabel w t = regionLabel w t' := by
    have h : faceOfLabel w (regionLabel w t) = faceOfLabel w (regionLabel w t') := hF
    rcases hr t with e | e | ⟨c, e⟩ <;> rcases hr t' with e' | e' | ⟨c', e'⟩ <;>
      rw [e, e'] at h ⊢ <;> simp [faceOfLabel] at h
    rw [h]
  have he : ∀ t, edgeLabel w t (pairEdge ((0 : Fin 3), true)) = regionLabel w t := fun t => by
    rw [edgeLabel, show edgePair (pairEdge ((0 : Fin 3), true)) = (0, true) from
      edgePair.right_inv _]
    simp [pairLabel]
  have hc : ∀ t, edgeCoord (code w t) (pairEdge ((0 : Fin 3), true))
      (fun m => if m = 0 then x 0 else x 1) = x := fun t => by
    obtain ⟨c0, c1⟩ := code_zero_one w t
    funext a
    fin_cases a <;> simp [edgeCoord, pairEdge, c0, c1, h2, h3]
  rcases pointAt_eq_of_label hgen ((he t).trans (hl.trans (he t').symm))
    (fun m => if m = 0 then x 0 else x 1) with h | h
  · rwa [hc, hc] at h
  · exact absurd ((hc t).symm ▸ hx) h

include hgen in
/-- One place in the column of a face is one ray, also at the poles. -/
theorem ray_eq_total {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {t t' : Tet w} {z z' : Bool}
    {y y' : Fin 3 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 3)) (hy' : y' ∈ stdSimplex ℝ (Fin 3))
    (hF : tetFace w t = tetFace w t') (h : tetTriangle w t z y = tetTriangle w t' z' y') :
    pointAt w t (coneVec μ z y) = pointAt w t' (coneVec μ z' y') := by
  obtain ⟨-, hA0, hA1⟩ := wallCoord_mem t z hy
  obtain ⟨-, hA0', hA1'⟩ := wallCoord_mem t' z' hy'
  have hlt : ∀ {t : Tet w} {z : Bool} {y : Fin 3 → ℝ}, 0 ≤ (wallCoord w t z y).2 →
      (wallCoord w t z y).2 < 1 → |(tetTriangle w t z y).1| < 1 := fun h0 h1 => by
    rw [tetTriangle_eq]
    exact (halfWall_place _ _ h0 h1).1
  have htop : ∀ {t : Tet w} {z : Bool} {y : Fin 3 → ℝ}, (wallCoord w t z y).2 = 1 →
      (tetTriangle w t z y).1 = poleValue z := fun h => by
    rw [tetTriangle_eq, halfWall_top _ _ h]
  rcases hA1.lt_or_eq with hA | hA <;> rcases hA1'.lt_or_eq with hA' | hA'
  · exact ray_eq hgen hμ0 hμ1 hy hy' hF hA hA' h
  · have := hlt hA0 hA
    rw [h, htop hA', abs_poleValue] at this
    exact absurd this (lt_irrefl _)
  · have := hlt hA0' hA'
    rw [← h, htop hA, abs_poleValue] at this
    exact absurd this (lt_irrefl _)
  · obtain rfl : z = z' := by
      have e := (htop hA).symm.trans ((congrArg Prod.fst h).trans (htop hA'))
      cases z <;> cases z' <;> simp [poleValue] at e ⊢ <;> norm_num at e
    rw [eq_pole_of_wallCoord t z hy hA, eq_pole_of_wallCoord t' z hy' hA']
    exact pointAt_axis hgen hF (coneVec_mem hμ0 hμ1 z pole_mem) (by simp [coneVec])
      (by simp [coneVec])

include hgen in
/-- Two rays over one place of the equator reach it at one point. -/
theorem ray_eq_of_chart {t t' : Tet w} {z z' : Bool} {y y' : Fin 3 → ℝ}
    (hy : y ∈ stdSimplex ℝ (Fin 3)) (hy' : y' ∈ stdSimplex ℝ (Fin 3))
    (hA : (wallCoord w t z y).2 < 1) (hA' : (wallCoord w t' z' y').2 < 1)
    (hZ : (tetTriangle w t z y).1 = (tetTriangle w t' z' y').1)
    (h : chart w (tetFace w t) ((1 - |(tetTriangle w t z y).1|)⁻¹ • (tetTriangle w t z y).2) =
      chart w (tetFace w t')
        ((1 - |(tetTriangle w t' z' y').1|)⁻¹ • (tetTriangle w t' z' y').2)) :
    pointAt w t (coneVec 1 z y) = pointAt w t' (coneVec 1 z' y') := by
  obtain ⟨⟨hs0, hs1⟩, hA0, -⟩ := wallCoord_mem t z hy
  obtain ⟨⟨hs0', hs1'⟩, hA0', -⟩ := wallCoord_mem t' z' hy'
  rw [tetTriangle_eq t z y, tetTriangle_eq t' z' y', (halfWall_place _ z hA0 hA).2,
    (halfWall_place _ z' hA0' hA').2, ← tetFace_wallLane hgen t z,
    ← tetFace_wallLane hgen t' z', chart_lanePlace hgen _ hs0 hs1,
    chart_lanePlace hgen _ hs0' hs1'] at h
  by_cases hi : (wallCoord w t z y).1 ∈ Ioo (0 : ℝ) 1
  · obtain ⟨he, hs⟩ := edge_point_unique hi.1 hi.2 hs0' hs1' h
    obtain ⟨t₂, hl₂, hc₂, hP₂⟩ : ∃ t₂, wallLane w t₂ z = wallLane w t' z' ∧
        wallCoord w t₂ z y = wallCoord w t z y ∧
        pointAt w t (coneVec 1 z y) = pointAt w t₂ (coneVec 1 z y) := by
      by_cases hb : (wallLane w t z).2 = (wallLane w t' z').2
      · exact ⟨t, Prod.ext he hb, rfl, rfl⟩
      · obtain ⟨t₂, hl, hc, hP⟩ := exists_other_side t z hy
        refine ⟨t₂, hl.trans (Prod.ext he ?_), hc, hP⟩
        cases hb1 : (wallLane w t z).2 <;> cases hb2 : (wallLane w t' z').2 <;>
          simp [hb1, hb2] at hb ⊢
    rw [hP₂]
    refine ray_eq hgen zero_le_one le_rfl hy hy'
      (by rw [← tetFace_wallLane hgen t₂ z, hl₂, tetFace_wallLane hgen]) (hc₂ ▸ hA) hA' ?_
    have e1 : (tetTriangle w t₂ z y).1 = (tetTriangle w t z y).1 := by
      rw [tetTriangle_eq, tetTriangle_eq, halfWall_fst, halfWall_fst, hc₂, hl₂, ← he]
    rw [hZ] at e1
    refine Prod.ext e1 ?_
    simp only [tetTriangle_eq, halfWall, wallPoint] at e1 ⊢
    rw [e1, hc₂, hl₂, hs]
  · have hi' : ¬((wallCoord w t' z' y').1 ∈ Ioo (0 : ℝ) 1) := fun hi' =>
      hi ((edge_point_unique hi'.1 hi'.2 hs0 hs1 h.symm).2 ▸ hi')
    obtain ⟨k, x, hx, hD, hkF, hkT, hkP⟩ := exists_corner hgen zero_le_one le_rfl t z hy hA hi
    obtain ⟨k', x', hx', hD', hkF', hkT', hkP'⟩ :=
      exists_corner hgen zero_le_one le_rfl t' z' hy' hA' hi'
    have hv : ∀ {t : Tet w} {z : Bool} {y : Fin 3 → ℝ} {k : Fin w.length × Bool × Bool}
        {x : Fin 3 → ℝ}, 0 ≤ (wallCoord w t z y).2 → (wallCoord w t z y).2 < 1 →
        (cornerWall (otherHeight w k.1) (bif z then x else x ∘ Equiv.swap 1 2)).1 = 0 →
        tetTriangle w (.inl k) z x = tetTriangle w t z y →
        cornerPlace w k = lanePlace w (wallLane w t z) (wallCoord w t z y).1 := by
      intro t z y k x h0 h1 hD hT
      obtain ⟨hlt, hp⟩ := halfWall_place (wallLane w t z) z (q := wallCoord w t z y) h0 h1
      rw [← tetTriangle_eq, ← hT, tetTriangle_corner hgen k z hD] at hlt hp
      simp only at hlt hp
      rw [← hp, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
    have hc := chart_cornerPlace hgen k
    rw [hv hA0 hA hD hkT, hkF, ← tetFace_wallLane hgen t z, chart_lanePlace hgen _ hs0 hs1, h,
      ← chart_lanePlace hgen _ hs0' hs1', tetFace_wallLane hgen t' z', ← hkF',
      ← hv hA0' hA' hD' hkT', chart_cornerPlace hgen k'] at hc
    have hm : ∀ c : Fin w.length, gen w c < n := fun c => by have := gen_succ_lt c; omega
    obtain ⟨-, hj⟩ := (diagramPoint_eq_iff k'.1.pos (abs_slotColat_lt_one (hm _) _).le
      (abs_slotColat_lt_one (hm _) _).le).1 hc
    obtain ⟨j, hj⟩ := hj.resolve_left (abs_slotColat_lt_one (hm _) _).ne
    have hkk : k'.1 = k.1 := crossing_time_inj hj
    rw [← hkP, ← hkP', ray_crossing hgen hkk.symm z hx hD]
    have hlt : ∀ {t : Tet w} {z : Bool} {y x : Fin 3 → ℝ} {k : Fin w.length × Bool × Bool},
        x ∈ stdSimplex ℝ (Fin 3) → 0 ≤ (wallCoord w t z y).2 → (wallCoord w t z y).2 < 1 →
        tetTriangle w (.inl k) z x = tetTriangle w t z y → (wallCoord w (.inl k) z x).2 < 1 := by
      intro t z y x k hx h0 h1 hT
      refine lt_of_le_of_ne (wallCoord_mem _ z hx).2.2 fun e => ?_
      have := (halfWall_place (wallLane w t z) z (q := wallCoord w t z y) h0 h1).1
      rw [← tetTriangle_eq, ← hT, tetTriangle_eq, halfWall_top _ _ e] at this
      simp [abs_poleValue] at this
    have hlt₁ := hlt hx hA0 hA hkT
    refine ray_eq hgen zero_le_one le_rfl hx hx' rfl ?_ (hlt hx' hA0' hA' hkT') ?_
    · simpa only [wallCoord, hkk] using hlt₁
    · rw [← hkT, ← hkT', tetTriangle_corner hgen k z hD, tetTriangle_corner hgen k' z' hD'] at hZ
      simp only at hZ
      rw [tetTriangle_corner hgen k' z (hkk.symm ▸ hD), tetTriangle_corner hgen k' z' hD']
      have e : cornerHeight w k'.1 z (wallCoord w (.inl k') z x).2 =
          cornerHeight w k'.1 z' (wallCoord w (.inl k') z' x').2 := by
        rw [← hZ]
        simp only [wallCoord, hkk]
      rw [e]

include hgen in
/-- Two points of tetrahedra at one place of the sphere are glued. -/
theorem pointAt_eq_of_tetPoint {t t' : Tet w} {x x' : Fin 4 → ℝ}
    (hx : x ∈ stdSimplex ℝ (Fin 4)) (hx' : x' ∈ stdSimplex ℝ (Fin 4))
    (h : tetPoint w t x = tetPoint w t' x') : pointAt w t x = pointAt w t' x' := by
  obtain ⟨μ, z, y, hμ0, hμ1, hy, rfl⟩ := exists_coneVec hx
  obtain ⟨μ', z', y', hμ0', hμ1', hy', rfl⟩ := exists_coneVec hx'
  rw [tetPoint_coneVec hgen t hμ0 z hy, tetPoint_coneVec hgen t' hμ0' z' hy'] at h
  have hrad : ∀ {μ : ℝ} {t : Tet w} {z : Bool} {y : Fin 3 → ℝ}, 0 ≤ μ →
      y ∈ stdSimplex ℝ (Fin 3) →
      |(μ • tetTriangle w t z y).1| + ‖(μ • tetTriangle w t z y).2‖ = μ := by
    intro μ t z y h0 hy
    rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg h0, ← mul_add, norm_tetTriangle t z hy, mul_one]
  have hmem : ∀ {μ : ℝ} {t : Tet w} {z : Bool} {y : Fin 3 → ℝ}, 0 ≤ μ → μ ≤ 1 →
      y ∈ stdSimplex ℝ (Fin 3) → μ • tetTriangle w t z y ∈ biconeSet :=
    fun h0 h1 hy => (hrad h0 hy).le.trans h1
  obtain ⟨hZ, hch⟩ := (columnPoint_eq_iff (hmem hμ0 hμ1 hy) (hmem hμ0' hμ1' hy')).1 h
  have e := hrad (t := t) (z := z) hμ0 hy
  have e' := hrad (t := t') (z := z') hμ0' hy'
  set p := μ • tetTriangle w t z y with hp
  set p' := μ' • tetTriangle w t' z' y' with hp'
  by_cases h1 : |p.1| = 1
  · -- both points are the pole
    have hfull : ∀ {μ : ℝ} {t : Tet w} {z : Bool} {y : Fin 3 → ℝ}, 0 ≤ μ → μ ≤ 1 →
        y ∈ stdSimplex ℝ (Fin 3) → |(μ • tetTriangle w t z y).1| = 1 →
        coneVec μ z y = Pi.single (bif z then 0 else 1) 1 ∧
          (μ • tetTriangle w t z y).1 = poleValue z := by
      intro μ t z y h0 h1 hy hp
      obtain ⟨-, hA0, hA1⟩ := wallCoord_mem t z hy
      have hn := norm_tetTriangle t z hy
      rw [Prod.smul_fst, smul_eq_mul, abs_mul, abs_of_nonneg h0] at hp
      have hT1 := norm_nonneg (tetTriangle w t z y).2
      obtain rfl : μ = 1 := by nlinarith
      have hA : (wallCoord w t z y).2 = 1 := hA1.eq_of_not_lt fun hA => by
        have := (halfWall_place (wallLane w t z) z (q := wallCoord w t z y) hA0 hA).1
        rw [← tetTriangle_eq] at this
        linarith
      constructor
      · rw [eq_pole_of_wallCoord t z hy hA]
        funext i
        cases z <;> fin_cases i <;> simp [coneVec]
      · rw [one_smul, tetTriangle_eq, halfWall_top _ _ hA]
    obtain ⟨ec, ez⟩ := hfull hμ0 hμ1 hy h1
    obtain ⟨ec', ez'⟩ := hfull hμ0' hμ1' hy' (show |p'.1| = 1 by rw [← hZ]; exact h1)
    obtain rfl : z = z' := by
      have := ez.symm.trans (hZ.trans ez')
      cases z <;> cases z' <;> simp [poleValue] at this ⊢ <;> norm_num at this
    rw [ec, ec']
    exact pointAt_pole hgen t t' (by cases z <;> simp)
  have hch := hch.resolve_left h1
  have hp1 : |p.1| < 1 := lt_of_le_of_ne (abs_fst_le_one (hmem hμ0 hμ1 hy)) h1
  have hnorm : ∀ {q : ℝ × ℂ}, |q.1| < 1 →
      ‖(1 - |q.1|)⁻¹ • q.2‖ = ‖q.2‖ / (1 - |q.1|) := fun {q} hq => by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hq), inv_mul_eq_div]
  have hinj : ∀ {q q' : ℝ × ℂ}, |q.1| < 1 → q.1 = q'.1 →
      (1 - |q.1|)⁻¹ • q.2 = (1 - |q'.1|)⁻¹ • q'.2 → q = q' := fun {q q'} hq h1 h2 => by
    rw [← h1] at h2
    exact Prod.ext h1 (smul_right_injective ℂ (inv_ne_zero (sub_pos.2 hq).ne') h2)
  have hn : 0 < n := by
    rcases t with k | l
    · have := gen_succ_lt k.1; omega
    · have := gen_succ_lt l.1.1; omega
  have hw : 0 < w.length := by
    rcases t with k | l
    · exact k.1.pos
    · exact l.1.1.pos
  have hp'1 : |p'.1| < 1 := hZ ▸ hp1
  have inner : μ < 1 ∨ μ' < 1 → tetFace w t = tetFace w t' ∧ p = p' := by
    rintro (hlt | hlt)
    · obtain ⟨hF, hv⟩ := chart_eq_of_norm_lt hn hw
        (by rw [hnorm hp1, div_lt_one (sub_pos.2 hp1)]; linarith)
        (mem_closedBall_zero_iff.1 (disc_mem (hmem hμ0' hμ1' hy'))) hch
      exact ⟨hF, hinj hp1 hZ hv⟩
    · obtain ⟨hF, hv⟩ := chart_eq_of_norm_lt hn hw
        (by rw [hnorm hp'1, div_lt_one (sub_pos.2 hp'1)]; linarith)
        (mem_closedBall_zero_iff.1 (disc_mem (hmem hμ0 hμ1 hy))) hch.symm
      exact ⟨hF.symm, hinj hp1 hZ hv.symm⟩
  by_cases hlt : μ < 1 ∨ μ' < 1
  · obtain ⟨hF, hpp⟩ := inner hlt
    obtain rfl : μ = μ' := by rw [← e, ← e', hpp]
    rcases eq_or_ne μ 0 with rfl | hμ
    · have hc : ∀ z y, coneVec 0 z y = coneVec 0 true ![1, 0, 0] := fun z y => by
        funext i
        cases z <;> fin_cases i <;> simp [coneVec]
      rw [hc z y, hc z' y']
      exact pointAt_axis hgen hF (coneVec_mem le_rfl zero_le_one true pole_mem)
        (by simp [coneVec]) (by simp [coneVec])
    · exact ray_eq_total hgen hμ0 hμ1 hy hy' hF (smul_right_injective (ℝ × ℂ) hμ hpp)
  · simp only [not_or, not_lt] at hlt
    obtain rfl : μ = 1 := le_antisymm hμ1 hlt.1
    obtain rfl : μ' = 1 := le_antisymm hμ1' hlt.2
    simp only [hp, hp', one_smul] at hZ hch hp1 hp'1
    have hA : ∀ {t : Tet w} {z : Bool} {y : Fin 3 → ℝ}, y ∈ stdSimplex ℝ (Fin 3) →
        |(tetTriangle w t z y).1| < 1 → (wallCoord w t z y).2 < 1 := fun {t z y} hy h =>
      lt_of_le_of_ne (wallCoord_mem t z hy).2.2 fun e => by
        rw [tetTriangle_eq, halfWall_top _ _ e] at h
        simp [abs_poleValue] at h
    exact ray_eq_of_chart hgen hy hy' (hA hy hp1) (hA hy' hp'1) hZ hch

include hgen in
/-- **The map to the sphere is one-to-one.** -/
theorem sphereMap_injective : Function.Injective (sphereMap w hgen) := by
  intro p p' h
  obtain ⟨t, x, hx, rfl⟩ := exists_pointAt p
  obtain ⟨t', x', hx', rfl⟩ := exists_pointAt p'
  rw [sphereMap_pointAt hgen t hx, sphereMap_pointAt hgen t' hx'] at h
  exact pointAt_eq_of_tetPoint hgen hx hx' h

include hgen in
/-- The triangles fill the boundary of the double cone of each face. -/
theorem exists_tetTriangle_eq (hn : 2 ≤ n) (F : DFace w) {B : ℝ × ℂ}
    (hB : |B.1| + ‖B.2‖ = 1) :
    ∃ t z y, y ∈ stdSimplex ℝ (Fin 3) ∧ tetFace w t = F ∧ tetTriangle w t z y = B := by
  by_cases h1 : |B.1| = 1
  · obtain ⟨l, -, -, -, hF, -⟩ := exists_lanePlace_eq hgen hn F (v := 1) norm_one
    refine ⟨.inr l, decide (0 ≤ B.1), ![1, 0, 0], pole_mem, hF, ?_⟩
    rw [tetTriangle_eq, halfWall_top _ _ (by simp [wallCoord, middleWall, sourceFirst_zero])]
    refine Prod.ext ?_ (norm_eq_zero.1 (by linarith)).symm
    rcases abs_choice B.1 with e | e <;> rw [e] at h1
    · simp [h1, poleValue]
    · simp [show B.1 = -1 by linarith, poleValue]
  have hb : |B.1| < 1 := lt_of_le_of_ne (by linarith [norm_nonneg B.2]) h1
  have hu : ‖(1 - |B.1|)⁻¹ • B.2‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hb),
      inv_mul_eq_div, div_eq_one_iff_eq (sub_pos.2 hb).ne']
    linarith
  obtain ⟨⟨e, i⟩, s, hs0, hs1, hF, hv⟩ := exists_lanePlace_eq hgen hn F hu
  obtain ⟨η0, η1⟩ := abs_lt.1 (abs_edgeElevation_lt_one (w := w) e (edgeTime w e s))
  set η := edgeElevation w e (edgeTime w e s)
  set z := decide (η ≤ B.1) with hz
  obtain ⟨b0, b1⟩ := abs_lt.1 hb
  obtain ⟨A, hA0, hA1, hA⟩ : ∃ A, 0 ≤ A ∧ A < 1 ∧ wallHeight (poleValue z) η A = B.1 := by
    by_cases hle : η ≤ B.1
    · refine ⟨(B.1 - η) / (1 - η), div_nonneg (by linarith) (by linarith),
        (div_lt_one (by linarith)).2 (by linarith), ?_⟩
      rw [hz, decide_eq_true hle]
      simp [wallHeight, poleValue]
      field_simp [show (1 : ℝ) - η ≠ 0 by linarith]
      ring
    · refine ⟨(η - B.1) / (1 + η), div_nonneg (by linarith) (by linarith),
        (div_lt_one (by linarith)).2 (by linarith), ?_⟩
      rw [hz, decide_eq_false hle]
      simp [wallHeight, poleValue]
      field_simp [show (1 : ℝ) + η ≠ 0 by linarith]
      ring
  have hwall : ∀ {t : Tet w} {y : Fin 3 → ℝ}, wallLane w t z = (e, i) →
      wallCoord w t z y = (s, A) → tetTriangle w t z y = B := by
    intro t y hl hc
    rw [tetTriangle_eq, hl, hc]
    simp only [halfWall, wallPoint, hv]
    refine Prod.ext hA ?_
    show (1 - |wallHeight (poleValue z) η A|) • ((1 - |B.1|)⁻¹ • B.2) = B.2
    rw [hA, smul_smul, mul_inv_cancel₀ (sub_pos.2 hb).ne', one_smul]
  have hcorner : ∀ h : End w, edgeAt w h = e → hasCorner w z h = true → ∀ D, 0 ≤ D →
      D ≤ margin true A → inward w h D = s →
      ∃ t z' y, y ∈ stdSimplex ℝ (Fin 3) ∧ tetFace w t = F ∧ tetTriangle w t z' y = B := by
    intro h he hc D hD0 hD1 hs
    subst he
    have ho : isOver w h = !z := by
      simp only [hasCorner] at hc
      cases hi : isOver w h <;> cases hz' : z <;> simp [hi, hz'] at hc ⊢
    obtain ⟨hE, hE1⟩ := otherHeight_mem (w := w) h.1
    obtain ⟨x, hx, hxe⟩ := exists_cornerWall_eq hE hE1 hA0 hA1.le hD0 hD1
    have hlane : cornerLane w (cornerOf w h (i == h.2.2)) (!z) = (edgeAt w h, i) := by
      rw [← ho]; exact cornerLane_cornerOf h i
    have hend : cornerEnd w (cornerOf w h (i == h.2.2)) (!z) = h := by
      rw [← ho]; exact cornerEnd_self w h _
    refine ⟨.inl (cornerOf w h (i == h.2.2)), z, bif z then x else x ∘ Equiv.swap 1 2,
      bif_swap_mem hx, ?_, hwall hlane ?_⟩
    · rw [← tetFace_wallLane hgen _ z]
      exact (congrArg (fun l => tetFace w (.inr l)) hlane).trans hF
    · have e : (bif z then (bif z then x else x ∘ Equiv.swap 1 2)
          else (bif z then x else x ∘ Equiv.swap 1 2) ∘ Equiv.swap 1 2) = x := by
        cases z <;> funext j <;> simp
      simp only [wallCoord, e, hend]
      rw [show (cornerOf w h (i == h.2.2)).1 = h.1 from rfl, hxe, hs]
  obtain ⟨m0, m0'⟩ := margin_mem (hasCorner w z (source w e)) hA0 hA1.le
  obtain ⟨m1, m1'⟩ := margin_mem (hasCorner w z (target w e)) hA0 hA1.le
  rcases lt_or_ge s (margin (hasCorner w z (source w e)) A) with hlo | hlo
  · have hc : hasCorner w z (source w e) = true := by
      by_contra hc
      simp [margin, Bool.eq_false_of_not_eq_true hc] at hlo
      linarith
    exact hcorner _ (edgeAt_source w e) hc s hs0 (hc ▸ hlo.le) (by simp [inward, source])
  rcases lt_or_ge (1 - margin (hasCorner w z (target w e)) A) s with hhi | hhi
  · have hc : hasCorner w z (target w e) = true := by
      by_contra hc
      simp [margin, Bool.eq_false_of_not_eq_true hc] at hhi
      linarith
    rw [hc] at hhi
    exact hcorner _ (edgeAt_target w e) hc (1 - s) (by linarith) (by linarith)
      (by simp [inward, target_snd_fst])
  obtain ⟨x, hx, hxe⟩ := exists_middleWall_eq hA0 hA1 hlo hhi
  refine ⟨.inr (e, i), z, sourceFirst w e x, sourceFirst_mem e hx, hF, hwall rfl ?_⟩
  simp only [wallCoord, sourceFirst_sourceFirst, hxe]

include hgen in
/-- **The map to the sphere is onto.** -/
theorem sphereMap_surjective (hn : 2 ≤ n) : Function.Surjective (sphereMap w hgen) := by
  intro p
  obtain ⟨c, -⟩ := hgen 0 (by omega)
  have hsum : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.1 p.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
    simpa [Fin.sum_univ_four] using h
  set Z := p.1 2 with hZ
  have hZ1 : |Z| ≤ 1 := (sq_le_one_iff_abs_le_one Z).1 (by nlinarith)
  -- the direction in the equator
  obtain ⟨q, hq2, hq⟩ : ∃ q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, q.1 2 = 0 ∧
      joinVec Z q.1 = p.1 := by
    rcases eq_or_ne (√(1 - Z ^ 2)) 0 with h | h
    · refine ⟨diagramPoint w 0 0, diagramPoint_apply_two 0 0, ?_⟩
      have h1 : Z ^ 2 = 1 := by
        have := (sqrt_eq_zero (sub_nonneg.2 ((sq_le_one_iff_abs_le_one Z).2 hZ1))).1 h
        linarith
      rw [joinVec, h, zero_smul, zero_add]
      ext j
      fin_cases j <;> simp [hZ] <;> nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1),
        sq_nonneg (p.1 3)]
    · refine ⟨⟨(√(1 - Z ^ 2))⁻¹ • (p.1 - Z • EuclideanSpace.single 2 1), ?_⟩, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
        have h2 : 0 ≤ 1 - Z ^ 2 := sub_nonneg.2 ((sq_le_one_iff_abs_le_one Z).2 hZ1)
        have h3 : (√(1 - Z ^ 2))⁻¹ ^ 2 * (1 - Z ^ 2) = 1 := by
          rw [inv_pow, sq_sqrt h2, inv_mul_cancel₀]
          exact fun e => h (by rw [e, sqrt_zero])
        simp only [PiLp.smul_apply, PiLp.sub_apply, Fin.sum_univ_four,
          smul_eq_mul, Real.norm_eq_abs, sq_abs]
        simp [mul_pow, hZ]
        linear_combination (√(1 - Z ^ 2))⁻¹ ^ 2 * hsum + h3
      · simp [hZ]
      · rw [joinVec, smul_smul, mul_inv_cancel₀ h, one_smul, sub_add_cancel]
  obtain ⟨F, v, hv, hFv⟩ := exists_chart_eq c.pos hgen (by omega) hq2
  set B : ℝ × ℂ := (Z, (1 - |Z|) • v) with hBdef
  have hcol : columnPoint (chart w F) (chart_apply_two _) B = p := by
    refine Subtype.ext ?_
    obtain ⟨h1, h2⟩ := abs_le.1 hZ1
    show joinVec (max (-1) (min Z 1)) (chart w F ((1 - |Z|)⁻¹ • ((1 - |Z|) • v))).1 = p.1
    rw [min_eq_left h2, max_eq_right h1]
    rcases eq_or_ne |Z| 1 with h | h
    · have : √(1 - Z ^ 2) = 0 := by rw [← sq_abs, h]; simp
      rw [← hq, joinVec, joinVec, this, zero_smul, zero_smul]
    · rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm h)), one_smul, hFv, hq]
  set μ : ℝ := |Z| + ‖(1 - |Z|) • v‖ with hμdef
  have hμ0 : 0 ≤ μ := by positivity
  have hμ1 : μ ≤ 1 := by
    rw [hμdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hZ1)]
    nlinarith [norm_nonneg v, abs_nonneg Z]
  obtain ⟨t, z, y, hy, hF, hT⟩ : ∃ t z y, y ∈ stdSimplex ℝ (Fin 3) ∧ tetFace w t = F ∧
      μ • tetTriangle w t z y = B := by
    rcases eq_or_ne μ 0 with h | h
    · obtain ⟨l, -, -, -, hF, -⟩ := exists_lanePlace_eq hgen hn F (v := 1) norm_one
      refine ⟨.inr l, true, ![1, 0, 0], pole_mem, hF, ?_⟩
      rw [h, zero_smul, hBdef]
      have h1 : |Z| = 0 := le_antisymm (by linarith [norm_nonneg ((1 - |Z|) • v)]) (abs_nonneg _)
      have h2 : ‖(1 - |Z|) • v‖ = 0 := by linarith
      rw [norm_eq_zero.1 h2, abs_eq_zero.1 h1]
      rfl
    · have hB : |(μ⁻¹ • B).1| + ‖(μ⁻¹ • B).2‖ = 1 := by
        rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.2 hμ0), ← mul_add]
        exact inv_mul_cancel₀ h
      obtain ⟨t, z, y, hy, hF, hT⟩ := exists_tetTriangle_eq hgen hn F hB
      exact ⟨t, z, y, hy, hF, by rw [hT, smul_smul, mul_inv_cancel₀ h, one_smul]⟩
  refine ⟨pointAt w t (coneVec μ z y), ?_⟩
  rw [sphereMap_pointAt hgen t (coneVec_mem hμ0 hμ1 z hy), tetPoint_coneVec hgen t hμ0 z hy, hT]
  subst hF
  exact hcol

variable (w)

/-- The glued complex is compact. -/
theorem compactSpace_gluedSpace : CompactSpace (GluedSpace (side w) (perm w) fun _ _ => False) := by
  have hc : CompactSpace (truncatedTetrahedron fun _ : Fin 4 => False) := by
    refine isCompact_iff_compactSpace.1 ?_
    simpa [truncatedTetrahedron] using isCompact_stdSimplex ℝ (Fin 4)
  exact Quot.compactSpace

/-- **The glued complex of a closed braid is the 3-sphere.** -/
def sphereHomeo (hn : 2 ≤ n) (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k) :
    GluedSpace (side w) (perm w) (fun _ _ => False) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  haveI := compactSpace_gluedSpace w
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (sphereMap w hgen)
      ⟨sphereMap_injective hgen, sphereMap_surjective hgen hn⟩)
    (continuous_sphereMap hgen)

variable {w}

/-- The homeomorphism is the map to the sphere. -/
@[simp]
theorem coe_sphereHomeo (hn : 2 ≤ n) : ⇑(sphereHomeo w hn hgen) = sphereMap w hgen := rfl

end QuantumHyperbolic.BraidComplex

end
