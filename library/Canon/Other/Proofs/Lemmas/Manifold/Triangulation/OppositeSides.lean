import Canon.Other.Proofs.Manifold.Triangulation.Smooth
import Canon.Other.Proofs.Lemmas.Manifold.RidgeCofaces
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.StiefelFieldContinuous

/-!
# The two sides of a ridge of a smooth triangulation

At an interior point of a ridge the two top simplices on it lie on opposite sides of the tangent
hyperplane: otherwise their images would miss a half space to first order, but they cover a
neighbourhood of the point.

## Main results

* `Canon.SmoothTriangulation.card_face_le`;
* `Canon.SmoothTriangulation.eventually_mem_cofaces`;
* `Canon.SmoothTriangulation.mfderivWithin_coface_neg`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

namespace SmoothTriangulation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] [Nonempty M] (T : SmoothTriangulation n M)

/-- A face of a smooth triangulation has at most one vertex more than the dimension. -/
theorem card_face_le {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces) :
    s.card ≤ n + 1 := by
  classical
  obtain ⟨x₀, hx₀⟩ := (T.complex.isRelLowerSet_faces hs).1
  have hsum : ∀ g : {v // v ∈ s.erase x₀} → ℝ,
      ∑ i, (∑ v, g v • (Pi.single (v : Fin T.numVertices) (1 : ℝ) - Pi.single x₀ 1) :
        Fin T.numVertices → ℝ) i = 0 := fun g => by
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, Finset.sum_sub_distrib]
  have hsupp : ∀ g : {v // v ∈ s.erase x₀} → ℝ, ∀ i ∉ s,
      (∑ v, g v • (Pi.single (v : Fin T.numVertices) (1 : ℝ) - Pi.single x₀ 1) :
        Fin T.numVertices → ℝ) i = 0 := fun g i hi => by
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun v _ => ?_
    have h1 : i ≠ v := fun h => hi (h ▸ Finset.mem_of_mem_erase v.2)
    have h2 : i ≠ x₀ := fun h => hi (h ▸ hx₀)
    simp [h1, h2]
  have hy : Pi.single x₀ 1 ∈ closedSimplex s :=
    ⟨single_mem_stdSimplex ℝ x₀, fun v hv => Pi.single_eq_of_ne (fun h => hv (by rwa [h])) _⟩
  let d : (Fin T.numVertices → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 n) T.extend (closedSimplex s) (Pi.single x₀ 1)
  let L : ({v // v ∈ s.erase x₀} → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    d.toLinearMap ∘ₗ Fintype.linearCombination ℝ
      fun v => Pi.single (v : Fin T.numVertices) (1 : ℝ) - Pi.single x₀ 1
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun g hg => funext fun v => ?_
    have h0 := T.injective_mfderivWithin s hs _ hy _ (hsum g) (hsupp g)
      (show d _ = 0 by simpa [L, Fintype.linearCombination_apply] using hg)
    have := congrFun h0 v
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [Finset.sum_eq_single v] at this
    · simpa [Pi.single_eq_of_ne (Finset.ne_of_mem_erase v.2)] using this
    · intro w _ hw
      simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase v.2),
        Pi.single_eq_of_ne (fun h : (v : Fin T.numVertices) = w => hw (Subtype.ext h.symm))]
    · simp
  have h := LinearMap.finrank_le_finrank_of_injective hL
  rw [Module.finrank_pi, Fintype.card_coe, finrank_euclideanSpace_fin,
    Finset.card_erase_of_mem hx₀] at h
  omega

variable {T} {t : Finset (Fin T.numVertices)} {a b : Fin T.numVertices}

/-- Near an interior point of a ridge the two top simplices on it are all there is. -/
theorem eventually_mem_cofaces (ht : t ∈ T.complex.faces) (hc : t.card = n) (hn : 0 < n)
    (hat : a ∉ t) (hbt : b ∉ t) (hab : a ≠ b) (ha : insert a t ∈ T.complex.faces)
    (hb : insert b t ∈ T.complex.faces) {x : geometricRealization T.complex}
    (hx : (x : Fin T.numVertices → ℝ) ∈ openSimplex t) :
    ∀ᶠ y : geometricRealization T.complex in 𝓝 x,
      (y : Fin T.numVertices → ℝ) ∈ closedSimplex (insert a t) ∪ closedSimplex (insert b t) := by
  classical
  obtain ⟨a', b', -, -, -, -, -, hall⟩ := exists_pair_cofaces hn T.complex (fun z =>
    ⟨T.homeo.toOpenPartialHomeomorph.trans (chartAt (EuclideanSpace ℝ (Fin n)) (T.homeo z)), by
      simp⟩) ht hc
  have hall' : ∀ c, c ∉ t → insert c t ∈ T.complex.faces → c = a ∨ c = b := fun c hct hcf => by
    rcases hall a hat ha with rfl | rfl <;> rcases hall b hbt hb with rfl | rfl <;>
      rcases hall c hct hcf with rfl | rfl <;> simp_all
  have hnear : ∀ᶠ y : geometricRealization T.complex in 𝓝 x, ∀ s : Finset (Fin T.numVertices),
      (x : Fin T.numVertices → ℝ) ∉ closedSimplex s →
        (y : Fin T.numVertices → ℝ) ∉ closedSimplex s := by
    rw [eventually_all]
    intro s
    by_cases h : (x : Fin T.numVertices → ℝ) ∈ closedSimplex s
    · exact Eventually.of_forall fun y h' => absurd h h'
    · filter_upwards [(((isClosed_closedSimplex s).preimage continuous_subtype_val).isOpen_compl
        ).mem_nhds h] with y hy _ using hy
  filter_upwards [hnear] with y hy
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
  have hxs : (x : Fin T.numVertices → ℝ) ∈ closedSimplex s := by
    by_contra h
    exact hy s h hys
  have hts : t ⊆ s := fun v hv => by
    by_contra h
    exact (hx.2 v hv).ne' (hxs.2 v h)
  have hsub : ∀ c ∈ s, c ∈ t ∨ c = a ∨ c = b := fun c hcs => or_iff_not_imp_left.2 fun hct =>
    hall' c hct ((T.complex.isRelLowerSet_faces hs).2 (Finset.insert_subset hcs hts)
      (Finset.insert_nonempty _ _))
  by_cases has : a ∈ s
  · left
    have hbs : b ∉ s := fun hbs => by
      have h1 : (insert a (insert b t)).card ≤ n + 1 :=
        (Finset.card_le_card (Finset.insert_subset has (Finset.insert_subset hbs hts))).trans
          (T.card_face_le hs)
      rw [Finset.card_insert_of_notMem (by simp [hab, hat]), Finset.card_insert_of_notMem hbt,
        hc] at h1
      omega
    exact ⟨hys.1, fun v hv => hys.2 v fun hvs => hv (by
      rcases hsub v hvs with h | rfl | rfl
      · exact Finset.mem_insert_of_mem h
      · exact Finset.mem_insert_self _ _
      · exact absurd hvs hbs)⟩
  · right
    exact ⟨hys.1, fun v hv => hys.2 v fun hvs => hv (by
      rcases hsub v hvs with h | rfl | rfl
      · exact Finset.mem_insert_of_mem h
      · exact absurd hvs has
      · exact Finset.mem_insert_self _ _)⟩

/-- A covector that kills the ridge and is positive into one of the two top simplices on it is
negative into the other. -/
theorem mfderivWithin_coface_neg (ht : t ∈ T.complex.faces) (hc : t.card = n) (hn : 0 < n)
    (hat : a ∉ t) (hbt : b ∉ t) (hab : a ≠ b) (ha : insert a t ∈ T.complex.faces)
    (hb : insert b t ∈ T.complex.faces) {x : geometricRealization T.complex}
    (hx : (x : Fin T.numVertices → ℝ) ∈ openSimplex t) (ν : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hν : ∀ w : Fin T.numVertices → ℝ, ∑ v, w v = 0 → (∀ v ∉ t, w v = 0) →
      ν (mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 n) T.extend (closedSimplex t) x w) = 0)
    {w w' : Fin T.numVertices → ℝ} (hw : ∑ v, w v = 0) (hws : ∀ v ∉ insert a t, w v = 0)
    (hwa : 0 < w a) (hw' : ∑ v, w' v = 0) (hws' : ∀ v ∉ insert b t, w' v = 0) (hwb : 0 < w' b)
    (hpos : 0 < ν (mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 n) T.extend
      (closedSimplex (insert a t)) x w)) :
    ν (mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 n) T.extend
      (closedSimplex (insert b t)) x w') < 0 := by
  classical
  by_contra hneg
  rw [not_lt] at hneg
  set X := (x : Fin T.numVertices → ℝ)
  let g : (Fin T.numVertices → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun y => chartAt (EuclideanSpace ℝ (Fin n)) (T.extend X) (T.extend y)
  let d : Finset (Fin T.numVertices) → ((Fin T.numVertices → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun s => mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 n) T.extend (closedSimplex s) X
  have hd : ∀ s ∈ T.complex.faces, X ∈ closedSimplex s →
      HasFDerivWithinAt g (d s) (closedSimplex s) X := fun s hs hXs => by
    have h := ((T.contMDiffOn s hs X hXs).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt.2
    simp only [writtenInExtChartAt, modelWithCornersSelf_coe, range_id, inter_univ,
      Function.comp_def, extChartAt, OpenPartialHomeomorph.extend,
      PartialEquiv.coe_trans, OpenPartialHomeomorph.toFun_eq_coe] at h
    exact h
  have hXt : ∀ c, X ∈ closedSimplex (insert c t) := fun c =>
    closedSimplex_mono (Finset.subset_insert c t) hx.1
  -- on both cones the covector is nonnegative and the differential is bounded below
  have hcone : ∀ c (u : Fin T.numVertices → ℝ), c ∉ t → insert c t ∈ T.complex.faces →
      ∑ v, u v = 0 → (∀ v ∉ insert c t, u v = 0) → 0 < u c → 0 ≤ ν (d (insert c t) u) →
      ∀ v : Fin T.numVertices → ℝ, ∑ i, v i = 0 → (∀ i ∉ insert c t, v i = 0) → 0 ≤ v c →
        0 ≤ ν (d (insert c t) v) := by
    intro c u hct hcf hu hus huc hνu v hv hvs hvc
    set r : Fin T.numVertices → ℝ := v - (v c / u c) • u
    have hr : ∀ i ∉ t, r i = 0 := fun i hi => by
      by_cases hic : i = c
      · simp [r, hic, huc.ne']
      · have : i ∉ insert c t := by simp [hi, hic]
        simp [r, hvs i this, hus i this]
    have hr0 : ∑ i, r i = 0 := by simp [r, Finset.sum_sub_distrib, ← Finset.mul_sum, hv, hu]
    have e : d (insert c t) r = d t r :=
      (mfderivWithin_closedSimplex_apply_of_subset (Finset.subset_insert c t) hx.1
        ((T.contMDiffOn _ hcf X (hXt c)).mdifferentiableWithinAt one_ne_zero) hr0 hr).symm
    have e' : d (insert c t) v = d (insert c t) r + (v c / u c) • d (insert c t) u := by
      simp [r]
    rw [e', map_add, map_smul, e, show ν (d t r) = 0 from hν r hr0 hr, zero_add, smul_eq_mul]
    exact mul_nonneg (div_nonneg hvc huc.le) hνu
  have hlow : ∀ c, insert c t ∈ T.complex.faces → ∃ K > 0, ∀ v : Fin T.numVertices → ℝ,
      ∑ i, v i = 0 → (∀ i ∉ insert c t, v i = 0) → ‖v‖ ≤ K * ‖d (insert c t) v‖ := by
    intro c hcf
    let S : Submodule ℝ (Fin T.numVertices → ℝ) :=
      { carrier := {v | ∑ i, v i = 0 ∧ ∀ i ∉ insert c t, v i = 0}
        add_mem' := fun {p q} hp hq => ⟨by simp [Finset.sum_add_distrib, hp.1, hq.1],
          fun i hi => by simp [hp.2 i hi, hq.2 i hi]⟩
        zero_mem' := ⟨by simp, fun i _ => rfl⟩
        smul_mem' := fun r p hp => ⟨by simp [← Finset.mul_sum, hp.1],
          fun i hi => by simp [hp.2 i hi]⟩ }
    obtain ⟨K, hK, hA⟩ := ((d (insert c t)).toLinearMap ∘ₗ S.subtype).exists_antilipschitzWith
      (LinearMap.ker_eq_bot'.2 fun v hv => Subtype.ext
        (T.injective_mfderivWithin _ hcf X (hXt c) _ v.2.1 v.2.2 hv))
    exact ⟨K, hK, fun v hv hvs => by simpa using hA.le_mul_norm (map_zero _) ⟨v, hv, hvs⟩⟩
  obtain ⟨Ka, hKa, hla⟩ := hlow a ha
  obtain ⟨Kb, hKb, hlb⟩ := hlow b hb
  -- a direction against the covector
  obtain ⟨e, he⟩ : ∃ e, 0 < ν e := ⟨_, hpos⟩
  set K := max Ka Kb
  have hK : 0 < K := lt_max_of_lt_left hKa
  set ε := min (ν e / (4 * (‖ν‖ + 1) * K * (‖e‖ + 1))) (1 / (2 * K))
  have hε : 0 < ε := by positivity
  have hnear : ∀ c, X ∈ closedSimplex (insert c t) → insert c t ∈ T.complex.faces →
      ∀ᶠ y : Fin T.numVertices → ℝ in 𝓝 X, y ∈ closedSimplex (insert c t) →
        ‖g y - g X - d (insert c t) (y - X)‖ ≤ ε * ‖y - X‖ := fun c hXc hcf =>
    eventually_nhdsWithin_iff.1 ((hd _ hcf hXc).isLittleO.def hε)
  let χ := chartAt (EuclideanSpace ℝ (Fin n)) (T.extend X)
  have hcont : ContinuousAt (fun h : ℝ => T.homeo.symm (χ.symm (g X - h • e))) 0 := by
    have h1 : g X ∈ χ.target := χ.map_source (mem_chart_source _ _)
    refine T.homeo.symm.continuous.continuousAt.comp
      (ContinuousAt.comp ?_ (by fun_prop : ContinuousAt (fun h : ℝ => g X - h • e) 0))
    simpa using χ.continuousAt_symm h1
  have hlim : Tendsto (fun h : ℝ => T.homeo.symm (χ.symm (g X - h • e))) (𝓝 0) (𝓝 x) := by
    have hx0 : χ.symm (g X) = T.homeo x := by
      rw [← T.extend_apply x]
      exact χ.left_inv (mem_chart_source _ _)
    simpa [hx0] using hcont.tendsto
  have htgt : ∀ᶠ h : ℝ in 𝓝 0, g X - h • e ∈ χ.target :=
    (by fun_prop : ContinuousAt (fun h : ℝ => g X - h • e) 0).eventually_mem
      (χ.open_target.mem_nhds (by simpa using χ.map_source (mem_chart_source _ _)))
  have hev := ((hlim.eventually ((eventually_mem_cofaces ht hc hn hat hbt hab ha hb hx).and
    ((continuous_subtype_val.tendsto x).eventually ((hnear a (hXt a) ha).and (hnear b (hXt b) hb))))
    ).and htgt)
  obtain ⟨h, ⟨⟨hmem, hna, hnb⟩, hh⟩, hh0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  set y := T.homeo.symm (χ.symm (g X - h • e))
  have hgy : g y = g X - h • e := by
    show χ (T.extend y) = _
    rw [T.extend_apply, Homeomorph.apply_symm_apply]
    exact χ.right_inv hh
  have key : ∀ c u, c ∉ t → insert c t ∈ T.complex.faces → ∑ v, u v = 0 →
      (∀ v ∉ insert c t, u v = 0) → 0 < u c → 0 ≤ ν (d (insert c t) u) →
      (∀ v : Fin T.numVertices → ℝ, ∑ i, v i = 0 → (∀ i ∉ insert c t, v i = 0) →
        ‖v‖ ≤ K * ‖d (insert c t) v‖) →
      ((y : Fin T.numVertices → ℝ) ∈ closedSimplex (insert c t) →
        ‖g y - g X - d (insert c t) (y - X)‖ ≤ ε * ‖(y : Fin T.numVertices → ℝ) - X‖) →
      (y : Fin T.numVertices → ℝ) ∈ closedSimplex (insert c t) → False := by
    intro c u hct hcf hu hus huc hνu hl hn' hy
    have hsum : ∑ i, ((y : Fin T.numVertices → ℝ) - X) i = 0 := by
      simp [Finset.sum_sub_distrib, hy.1.2, hx.1.1.2]
    have hsupp : ∀ i ∉ insert c t, ((y : Fin T.numVertices → ℝ) - X) i = 0 := fun i hi => by
      simp [hy.2 i hi, (hXt c).2 i hi]
    set D := d (insert c t) ((y : Fin T.numVertices → ℝ) - X)
    set v := ‖(y : Fin T.numVertices → ℝ) - X‖
    have hD : 0 ≤ ν D := hcone c u hct hcf hu hus huc hνu _ hsum hsupp (by
      simp [hx.1.2 c hct, hy.1.1 c])
    have h1 : ‖-(h • e) - D‖ ≤ ε * v := by
      refine le_trans (le_of_eq (congrArg norm ?_)) (hn' hy)
      rw [hgy]
      abel
    have hv : v ≤ K * (h * ‖e‖ + ε * v) := (hl _ hsum hsupp).trans (mul_le_mul_of_nonneg_left (by
      have := norm_sub_norm_le D (-(h • e))
      rw [norm_sub_rev D (-(h • e)), norm_neg, norm_smul, Real.norm_of_nonneg hh0.le] at this
      linarith) hK.le)
    have hKε : K * ε ≤ 1 / 2 := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le).trans (le_of_eq ?_)
      field_simp
    have hv0 : 0 ≤ v := norm_nonneg _
    have hv' : v ≤ 2 * K * h * ‖e‖ := by nlinarith
    have h2 : h * ν e + ν D ≤ ‖ν‖ * (ε * v) := by
      have := (ν.le_opNorm (-(h • e) - D)).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
      rw [Real.norm_eq_abs, map_sub, map_neg, map_smul, smul_eq_mul] at this
      linarith [(abs_le.1 this).1]
    have h3 : ε * (4 * (‖ν‖ + 1) * K * (‖e‖ + 1)) ≤ ν e :=
      (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
    have h4 : ‖ν‖ * (ε * v) ≤ h * (ε * (2 * ((‖ν‖ + 1) * K * (‖e‖ + 1)))) :=
      calc ‖ν‖ * (ε * v) ≤ (‖ν‖ + 1) * (ε * (2 * K * h * (‖e‖ + 1))) := by
            gcongr
            · linarith
            · exact hv'.trans (by gcongr; linarith)
        _ = h * (ε * (2 * ((‖ν‖ + 1) * K * (‖e‖ + 1)))) := by ring
    nlinarith [mul_le_mul_of_nonneg_left h3 hh0.le, mul_pos hh0 he]
  rcases hmem with hy | hy
  · exact key a w hat ha hw hws hwa hpos.le (fun v h1 h2 => (hla v h1 h2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) hna hy
  · exact key b w' hbt hb hw' hws' hwb hneg (fun v h1 h2 => (hlb v h1 h2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) hnb hy

end SmoothTriangulation

end Canon

end
