import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Dimension
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.PuncturedBall
import Canon.Other.Proofs.Lemmas.Topology.LocalPotential

/-!
# The tetrahedra around an edge of a triangulated three-manifold

The tetrahedra around an edge are joined through triangles on it. Otherwise the sign of the
height along the edge, counted on one class of tetrahedra only, is a cocycle on small sets of a
punctured neighbourhood of an inner point of the edge; it changes by one on one way round the
point and by zero on another, but the punctured neighbourhood can be taken simply connected.

## Main results

* `Canon.reflTransGen_adjAround_edge`
-/

open Set Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Geometry.SimplicialComplex ℝ E}

/-- On a face the barycentric coordinates are affine. -/
theorem bary_affine {t : Finset E} (ht : t ∈ K.faces) {y z : E}
    (hy : y ∈ convexHull ℝ (t : Set E)) (hz : z ∈ convexHull ℝ (t : Set E)) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) (v : E) :
    bary K v (a • y + b • z) = a * bary K v y + b * bary K v z := by
  classical
  obtain ⟨hy0, hy1, hy2, hy3⟩ := bary_spec ht hy
  obtain ⟨hz0, hz1, hz2, hz3⟩ := bary_spec ht hz
  have hsum : ∑ u ∈ t, (a * bary K u y + b * bary K u z) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hy2, hz2]
    linarith
  have hpt : ∑ u ∈ t, (a * bary K u y + b * bary K u z) • u = a • y + b • z := by
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hy3, hz3]
  conv_lhs => rw [← hpt]
  rw [bary_eq ht (fun u _ ↦ add_nonneg (mul_nonneg ha (hy0 u)) (mul_nonneg hb (hz0 u))) hsum]
  split_ifs with hv
  · rfl
  · rw [hy1 v hv, hz1 v hv]
    simp

variable [FiniteDimensional ℝ E]

/-- The barycentric coordinates are continuous on the space of a finite complex. -/
theorem continuous_bary (hK : K.faces.Finite) (v : E) :
    Continuous fun y : K.space ↦ bary K v y := by
  classical
  have := (isPiecewiseAffineOn_vertexMap (F := ℝ) hK fun y ↦ if y = v then (1 : ℝ) else 0).1
  rw [continuousOn_iff_continuous_domRestrict] at this
  exact this.congr fun y ↦ (bary_eq_vertexMap v y.2).symm

/-- In a triangulated three-manifold the tetrahedra around an edge are joined through triangles
on the edge. -/
theorem reflTransGen_adjAround_edge [DecidableEq E] (hK : K.faces.Finite)
    (hM : IsTopologicalManifoldWithBoundary 3 K.space) {v w : E} (hvw : v ≠ w)
    (he : {v, w} ∈ K.faces) {a b : Finset E} (ha : a ∈ topFaces hK 3) (hea : {v, w} ⊆ a)
    (hb : b ∈ topFaces hK 3) (heb : {v, w} ⊆ b) :
    Relation.ReflTransGen (AdjAround K 3 {v, w}) a b := by
  classical
  by_contra hab
  set e : Finset E := {v, w}
  -- the class of the first tetrahedron, and what it sees off the edge
  let A : Finset E → Prop := fun t ↦ Relation.ReflTransGen (AdjAround K 3 e) a t
  have htop : ∀ t ∈ topFaces hK 3, e ⊆ t → t ∈ K.faces ∧ e ⊆ t ∧ t.card = 3 + 1 := fun t ht het ↦
    ⟨((mem_topFaces hK).1 ht).1, het, ((mem_topFaces hK).1 ht).2⟩
  have hAiff : ∀ s, e ⊆ s → s ≠ e → ∀ t ∈ topFaces hK 3, s ⊆ t → ∀ t' ∈ topFaces hK 3, s ⊆ t' →
      A t → A t' := by
    intro s hes hse t ht hst t' ht' hst' hA
    rcases eq_or_ne t t' with rfl | hne
    · exact hA
    refine hA.tail ⟨htop t ht (hes.trans hst), htop t' ht' (hes.trans hst'), le_antisymm ?_ ?_⟩
    · by_contra! hlt
      have h4 := ((mem_topFaces hK).1 ht).2
      have h4' := ((mem_topFaces hK).1 ht').2
      exact hne ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)))
    · have h2 : e.card = 2 := Finset.card_pair hvw
      have := Finset.card_lt_card (hes.ssubset_of_ne hse.symm)
      have := Finset.card_le_card (Finset.subset_inter hst hst')
      omega
  -- the middle of the edge and a small neighbourhood of it
  set x : E := (2⁻¹ : ℝ) • v + (2⁻¹ : ℝ) • w
  have hxe : x ∈ openFace e :=
    ⟨fun _ ↦ 2⁻¹, fun _ _ ↦ by norm_num, by simp [e, hvw], by simp [e, hvw, x]⟩
  have hxK := openFace_subset_space he hxe
  obtain ⟨V, hV, hxV, hVstar⟩ := exists_star_nhds hK he hxe
  obtain ⟨B, hB, hxB, hBV, hsc⟩ := hM.exists_isOpen_isSimplyConnected_diff (⟨x, hxK⟩ : K.space)
    ((hV.preimage continuous_subtype_val).mem_nhds hxV)
  set X := B \ {(⟨x, hxK⟩ : K.space)}
  have : SimplyConnectedSpace X := hsc
  obtain ⟨O, hO, hOB⟩ := isOpen_induced_iff.1 hB
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO x (hOB.superset hxB)
  -- the height along the edge and the class seen
  let h : X → ℝ := fun p ↦ bary K v p.1.1 - 2⁻¹
  have hhc : Continuous h := ((continuous_bary hK v).comp continuous_subtype_val).sub
    continuous_const
  let g : X → ZMod 2 := fun p ↦
    if ∃ t ∈ topFaces hK 3, e ⊆ t ∧ A t ∧ (p.1.1 : E) ∈ convexHull ℝ (t : Set E) then 1 else 0
  let neg : X → ZMod 2 := fun p ↦ if h p < 0 then 1 else 0
  have hon : ∀ p : X, (p.1.1 : E) ∈ openFace e → h p ≠ 0 := fun p hp h0 ↦ p.2.2 <| by
    obtain ⟨-, -, h1, h2⟩ := bary_spec he (openFace_subset_convexHull e hp)
    rw [Finset.sum_pair hvw] at h1 h2
    have hv : bary K v p.1.1 = 2⁻¹ := sub_eq_zero.1 h0
    rw [hv] at h1 h2
    rw [show bary K w p.1.1 = 2⁻¹ by linarith] at h2
    exact Subtype.ext h2.symm
  -- off the edge the class seen is constant near each point
  have hoff : ∀ (p : X) s, s ∈ K.faces → e ⊆ s → s ≠ e → (p.1.1 : E) ∈ openFace s →
      ∀ t ∈ topFaces hK 3, s ⊆ t → g p = if A t then 1 else 0 := by
    intro p s hs hes hse hp t ht hst
    refine if_congr ⟨fun ⟨t', ht', _, hA, hpt'⟩ ↦ ?_, fun hA ↦ ⟨t, ht, hes.trans hst, hA,
      convexHull_mono (Finset.coe_subset.2 hst) (openFace_subset_convexHull s hp)⟩⟩ rfl rfl
    exact hAiff s hes hse t' ht' (face_subset_of_mem hs ((mem_topFaces hK).1 ht').1 hp hpt') t ht
      hst hA
  have hstar : ∀ p : X, ∃ s ∈ K.faces, e ⊆ s ∧ (p.1.1 : E) ∈ openFace s :=
    fun p ↦ hVstar _ ⟨p.1.2, hBV p.2.1⟩
  let U : X → Set X := fun z ↦
    if (z.1.1 : E) ∈ openFace e then (if 0 < h z then {p | 0 < h p} else {p | h p < 0})
    else {p | (p.1.1 : E) ∉ openFace e ∧ g p = g z}
  have hUo : ∀ z, IsOpen (U z) := fun z ↦ by
    simp only [U]
    split_ifs
    · exact isOpen_lt continuous_const hhc
    · exact isOpen_lt hhc continuous_const
    refine isOpen_iff_forall_mem_open.2 fun p ⟨hpe, hpg⟩ ↦ ?_
    obtain ⟨s, hs, hes, hps⟩ := hstar p
    have hse : s ≠ e := fun hh ↦ hpe (hh ▸ hps)
    obtain ⟨W, hW, hpW, hWs⟩ := exists_star_nhds hK hs hps
    refine ⟨{q : X | (q.1.1 : E) ∈ W}, fun q hq ↦ ?_,
      hW.preimage (continuous_subtype_val.comp continuous_subtype_val), hpW⟩
    obtain ⟨s', hs', hss', hqs'⟩ := hWs _ ⟨q.1.2, hq⟩
    have hse' : s' ≠ e := fun hh ↦ hse ((hss'.trans hh.le).antisymm hes)
    refine ⟨fun hh ↦ hse' (face_eq_of_mem_openFace hs' he hqs' hh), ?_⟩
    obtain ⟨t, ht, hst⟩ := exists_topFace_superset_of_manifold hK hM hs'
    rw [← hpg, hoff q s' hs' (hes.trans hss') hse' hqs' t ht hst,
      hoff p s hs hes hse hps t ht (hss'.trans hst)]
  have hmem : ∀ z, z ∈ U z := fun z ↦ by
    simp only [U]
    split_ifs with h1 h2
    · exact h2
    · exact lt_of_le_of_ne (not_lt.1 h2) (hon z h1)
    · exact ⟨h1, rfl⟩
  let τ : X → X → Multiplicative (ZMod 2) := fun p q ↦
    Multiplicative.ofAdd (g p * (neg p + neg q))
  have hτ : ∀ z, ∀ p ∈ U z, ∀ q ∈ U z, ∀ r ∈ U z, τ p q * τ q r = τ p r := by
    intro z p hp q hq r hr
    simp only [τ, ← ofAdd_add]
    congr 1
    simp only [U] at hp hq hr
    have h2 : ∀ c : ZMod 2, c + c = 0 := by decide
    split_ifs at hp hq hr with h1 h3
    · simp [neg, not_lt.2 (le_of_lt (show 0 < h p from hp)),
        not_lt.2 (le_of_lt (show 0 < h q from hq)), not_lt.2 (le_of_lt (show 0 < h r from hr))]
    · simp [neg, show h p < 0 from hp, show h q < 0 from hq, show h r < 0 from hr, h2]
    · rw [hp.2, hq.2]
      linear_combination h2 (g z * neg q)
  obtain ⟨ψ, hψ⟩ := exists_potential_of_localCocycle hUo hmem τ hτ
  -- points near the middle, and segments between them in a tetrahedron
  have hin : ∀ y ∈ K.space, y ∈ Metric.ball x ε → y ≠ x →
      ∃ p : X, (p.1.1 : E) = y := fun y hy hb hne ↦
    ⟨⟨⟨y, hy⟩, hOB.subset (show (⟨y, hy⟩ : K.space).1 ∈ O from hball hb),
      fun hh ↦ hne (congrArg Subtype.val hh)⟩, rfl⟩
  have hseg : ∀ t ∈ topFaces hK 3, e ⊆ t → ∀ p q : X,
      (p.1.1 : E) ∈ convexHull ℝ (t : Set E) → (q.1.1 : E) ∈ openFace t →
      (p.1.1 : E) ∈ Metric.ball x ε → (q.1.1 : E) ∈ Metric.ball x ε → ∀ z,
      (∀ (r : X) (l : ℝ), 0 ≤ l → l ≤ 1 → (r.1.1 : E) = (1 - l) • p.1.1 + l • q.1.1 → r ∈ U z) →
      ψ p * τ p q = ψ q := by
    intro t ht het p q hp hq hpb hqb z hz
    have hmemX : ∀ l ∈ Icc (0 : ℝ) 1, ∃ r : X, (r.1.1 : E) = (1 - l) • p.1.1 + l • q.1.1 := by
      intro l hl
      rcases hl.1.eq_or_lt with rfl | hl0
      · exact ⟨p, by simp⟩
      have hof := combo_mem_openFace hp hq hl0 hl.2
      refine hin _ (openFace_subset_space ((mem_topFaces hK).1 ht).1 hof)
        (convex_ball x ε hpb hqb (by linarith [hl.2]) hl.1 (by ring)) fun hh ↦ ?_
      have h4 := ((mem_topFaces hK).1 ht).2
      rw [← face_eq_of_mem_openFace he ((mem_topFaces hK).1 ht).1 hxe (hh ▸ hof),
        Finset.card_pair hvw] at h4
      omega
    choose R hR using fun l : unitInterval ↦ hmemX l.1 l.2
    let γ : Path p q :=
      { toFun := R
        continuous_toFun := by
          refine IsInducing.subtypeVal.continuous_iff.2 (IsInducing.subtypeVal.continuous_iff.2 ?_)
          show Continuous fun l ↦ ((R l).1.1 : E)
          simp only [hR]
          fun_prop
        source' := Subtype.ext (Subtype.ext (by simp [hR]))
        target' := Subtype.ext (Subtype.ext (by simp [hR])) }
    exact hψ z p q γ (range_subset_iff.2 fun l ↦ hz _ l.1 l.2.1 l.2.2 (hR l))
  -- the two points on the edge
  set δ := min (4⁻¹ : ℝ) (ε / (2 * (‖v - w‖ + 1))) with hδdef
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hpoint : ∀ d : ℝ, |d| = δ → ∃ p : X, (p.1.1 : E) ∈ openFace e ∧ h p = d ∧
      (p.1.1 : E) ∈ Metric.ball x ε := by
    intro d hd
    have hd4 : |d| ≤ 4⁻¹ := hd ▸ min_le_left _ _
    have := abs_le.1 hd4
    set y : E := (2⁻¹ + d) • v + (2⁻¹ - d) • w
    have hy : y ∈ openFace e := by
      refine ⟨fun u ↦ if u = v then 2⁻¹ + d else 2⁻¹ - d, fun u _ ↦ ?_, ?_, ?_⟩
      · dsimp only
        split_ifs <;> linarith
      · simp [e, hvw, hvw.symm]; ring
      · simp [e, hvw, hvw.symm, y]
    have hbary : bary K v y = 2⁻¹ + d := by
      obtain ⟨-, -, h1, h2⟩ := bary_spec he (openFace_subset_convexHull e hy)
      have := weights_unique (K.indep he) (w := fun u ↦ bary K u y)
        (w' := fun u ↦ if u = v then 2⁻¹ + d else 2⁻¹ - d)
        (by rw [h1]; simp [e, hvw, hvw.symm]; ring)
        (by rw [h2]; simp [e, hvw, hvw.symm, y]) v (by simp [e])
      simpa using this
    have hyb : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, show y - x = d • (v - w) by
        simp [y, x, add_smul, sub_smul, smul_sub]; abel, norm_smul, Real.norm_eq_abs, hd]
      have h1 : δ * (2 * (‖v - w‖ + 1)) ≤ ε :=
        (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      nlinarith [norm_nonneg (v - w)]
    obtain ⟨p, hp⟩ := hin y (openFace_subset_space he hy) hyb fun hh ↦ by
      rw [hh] at hbary
      have := bary_eq_of_pos he (w := fun _ ↦ (2⁻¹ : ℝ)) (fun _ _ ↦ by norm_num)
        (by simp [e, hvw]) v
      rw [show ∑ u ∈ e, (2⁻¹ : ℝ) • u = x by simp [e, hvw, x], if_pos (by simp [e]), hbary] at this
      have : d = 0 := by linarith
      rw [this, abs_zero] at hd
      exact hδ.ne hd
    exact ⟨p, hp ▸ hy, by simp only [h, hp, hbary]; ring, hp ▸ hyb⟩
  obtain ⟨pp, hppe, hpph, hppb⟩ := hpoint δ (abs_of_pos hδ)
  obtain ⟨pm, hpme, hpmh, hpmb⟩ := hpoint (-δ) (by rw [abs_neg, abs_of_pos hδ])
  -- the change from one point to the other through a tetrahedron
  have hchange : ∀ t ∈ topFaces hK 3, e ⊆ t →
      ψ pm = ψ pp * Multiplicative.ofAdd (if A t then (1 : ZMod 2) else 0) := by
    intro t ht het
    have htf := ((mem_topFaces hK).1 ht).1
    have het' : convexHull ℝ (e : Set E) ⊆ convexHull ℝ (t : Set E) :=
      convexHull_mono (Finset.coe_subset.2 het)
    have hte : t ≠ e := fun hh ↦ by
      have := ((mem_topFaces hK).1 ht).2
      rw [hh, Finset.card_pair hvw] at this
      omega
    have hgt : ∀ r : X, (r.1.1 : E) ∈ openFace t →
        (r.1.1 : E) ∉ openFace e ∧ g r = if A t then 1 else 0 := fun r hr ↦
      ⟨fun hh ↦ hte (face_eq_of_mem_openFace htf he hr hh), hoff r t htf het hte hr t ht subset_rfl⟩
    -- from a point on the edge to a point of the tetrahedron on the same side
    have hside : ∀ p : X, (p.1.1 : E) ∈ openFace e → (p.1.1 : E) ∈ Metric.ball x ε →
        ∃ q : X, (q.1.1 : E) ∈ openFace t ∧ (q.1.1 : E) ∈ Metric.ball x ε ∧
          (0 < h p → 0 < h q) ∧ (h p < 0 → h q < 0) ∧ ψ p = ψ q := by
      intro p hpe hpb
      obtain ⟨W, hW, hWeq⟩ := isOpen_induced_iff.1 (hUo p)
      obtain ⟨W', hW', hW'eq⟩ := isOpen_induced_iff.1 hW
      obtain ⟨y, hyt, hyb, hyW⟩ := exists_mem_openFace_inter
        (het' (openFace_subset_convexHull e hpe)) (Metric.isOpen_ball.inter hW')
        ⟨hpb, hW'eq.superset (hWeq.superset (hmem p))⟩
      obtain ⟨q, hq⟩ := hin y (openFace_subset_space htf hyt) hyb fun hh ↦
        hte (face_eq_of_mem_openFace htf he hyt (hh ▸ hxe))
      have hqU : q ∈ U p := hWeq.subset (hW'eq.subset (show q.1.1 ∈ W' from hq ▸ hyW))
      have hU : U p = if 0 < h p then {r | 0 < h r} else {r | h r < 0} := if_pos hpe
      rw [hU] at hqU
      have hpos : 0 < h p → 0 < h q := fun hh ↦ by rwa [if_pos hh] at hqU
      have hnegq : h p < 0 → h q < 0 := fun hh ↦ by rwa [if_neg (not_lt.2 hh.le)] at hqU
      refine ⟨q, hq ▸ hyt, hq ▸ hyb, hpos, hnegq, ?_⟩
      have := hseg t ht het p q (het' (openFace_subset_convexHull e hpe)) (hq ▸ hyt) hpb (hq ▸ hyb)
        p fun r l hl0 hl1 hr ↦ by
          rw [hU]
          have hr' : h r = (1 - l) * h p + l * h q := by
            simp only [h, hr, bary_affine htf (het' (openFace_subset_convexHull e hpe))
              (hq ▸ openFace_subset_convexHull t hyt) (by linarith : (0 : ℝ) ≤ 1 - l) hl0
              (by ring) v]
            ring
          split_ifs with hh
          · show 0 < h r
            have := hpos hh
            rw [hr']
            rcases hl0.eq_or_lt with rfl | hl
            · simpa using hh
            · nlinarith
          · show h r < 0
            have hlt := lt_of_le_of_ne (not_lt.1 hh) (hon p hpe)
            have := hnegq hlt
            rw [hr']
            rcases hl0.eq_or_lt with rfl | hl
            · simpa using hlt
            · nlinarith
      rw [← this]
      have hnn : neg p = neg q := by
        rcases lt_or_gt_of_ne (hon p hpe) with hh | hh
        · simp [neg, hh, hnegq hh]
        · simp [neg, hh.not_gt, (hpos hh).not_gt]
      have h2 : neg p + neg q = 0 := by
        rw [hnn]
        exact (by decide : ∀ c : ZMod 2, c + c = 0) _
      simp [τ, h2]
    obtain ⟨qp, hqpt, hqpb, hqp, -, hψp⟩ := hside pp hppe hppb
    obtain ⟨qm, hqmt, hqmb, -, hqm, hψm⟩ := hside pm hpme hpmb
    have hUq : U qp = {r | (r.1.1 : E) ∉ openFace e ∧ g r = g qp} := if_neg (hgt qp hqpt).1
    have := hseg t ht het qp qm (openFace_subset_convexHull t hqpt) hqmt hqpb hqmb qp
      fun r l hl0 hl1 hr ↦ by
        have hrt : (r.1.1 : E) ∈ openFace t := hr ▸ convex_openFace t hqpt hqmt
          (by linarith) hl0 (by ring)
        rw [hUq]
        exact ⟨(hgt r hrt).1, (hgt r hrt).2.trans (hgt qp hqpt).2.symm⟩
    rw [hψp, hψm, ← this]
    simp [τ, neg, (hgt qp hqpt).2, (hqp (hpph ▸ hδ)).not_gt, hqm (hpmh ▸ neg_neg_of_pos hδ)]
  have ha' := hchange a ha hea
  rw [hchange b hb heb, if_neg hab, if_pos Relation.ReflTransGen.refl] at ha'
  exact absurd (congrArg Multiplicative.toAdd (mul_left_cancel ha')) (by decide)

end Canon
