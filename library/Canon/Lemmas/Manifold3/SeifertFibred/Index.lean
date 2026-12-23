import Canon.Lemmas.Manifold3.SeifertFibred.PositiveAt
import Canon.Lemmas.Manifold3.SeifertFibred.Section
import Canon.Lemmas.Manifold3.SeifertFibred.TubeAdapt

/-!
# The index of a section at a point of the space of fibres

Let `φ` be an open tube of type `(p, q)`, positive at the centre of its core, over a chart `j` of
the space of fibres.  A section near the centre is a curve in the tube over the identity of the
chart; the index is the winding of its circle coordinate around the centre.  At a point where the
section extends it vanishes, and with the winding `a` of the other coordinate `a q - d p = 1`.

* `Manifold3.SeifertFibration.HasIndex`: the index.
* `Manifold3.SeifertFibration.exists_eqOn_of_winding_eq`: two sections of one index are made to
  agree near the point.
-/

open Set Filter Topology Metric
open scoped Manifold
open Jordan (dir)

namespace Circle

/-- A point of the circle from its powers with two coprime exponents. -/
theorem zpow_zpow_eq_self {p q x y : ℤ} (h : x * p + y * q = 1) (η : Circle) :
    (η ^ p) ^ x * (η ^ q) ^ y = η := by
  rw [← zpow_mul, ← zpow_mul, ← zpow_add, show p * x + q * y = 1 by linarith, zpow_one]

/-- A map of winding zero on a circle is carried on outside it to the constant one at twice the
radius. -/
theorem exists_continuation {g : ℂ → Circle} {r : ℝ} (hr : 0 < r)
    (hg : ContinuousOn g (closedBall 0 r \ {0})) (h0 : winding g 0 r = 0) :
    ∃ G : ℂ → Circle, ContinuousOn G {0}ᶜ ∧ EqOn G g (closedBall 0 r \ {0}) ∧
      ∀ v, 2 * r ≤ ‖v‖ → G v = 1 := by
  classical
  have hsph : sphere (0 : ℂ) r ⊆ closedBall 0 r \ {0} := fun v hv =>
    ⟨sphere_subset_closedBall hv, ne_of_mem_sphere hv hr.ne'⟩
  rw [winding_eq_degree hr.le (hg.mono hsph)] at h0
  obtain ⟨φ, hφ⟩ := exists_eq_exp_comp_of_degree_eq_zero h0
  let O : ℂ → Circle := fun v => Circle.exp (max 0 (2 - ‖v‖ / r) * φ (dir v))
  have hO : ContinuousOn O {0}ᶜ := Circle.exp.continuous.comp_continuousOn
    ((by fun_prop : Continuous fun v : ℂ => max 0 (2 - ‖v‖ / r)).continuousOn.mul
      (φ.continuous.comp_continuousOn Jordan.continuousOn_dir))
  let G : ℂ → Circle := fun v => if ‖v‖ ≤ r then g v else O v
  have hGg : EqOn G g (closedBall 0 r \ {0}) := fun v hv => if_pos (mem_closedBall_zero_iff.1 hv.1)
  refine ⟨G, ?_, hGg, fun v hv => ?_⟩
  · have hGO : EqOn G O {v | r ≤ ‖v‖} := by
      intro v hv
      rcases (show r ≤ ‖v‖ from hv).eq_or_lt with h | h
      · have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (h ▸ hr.ne')
        simp only [G, O, if_pos h.ge, ← h, div_self hr.ne',
          show max (0 : ℝ) (2 - 1) = 1 by norm_num, one_mul]
        rw [← hφ (dir v)]
        simp only [ContinuousMap.coe_mk, zero_add]
        rw [h, Jordan.norm_mul_dir hv0]
      · exact if_neg h.not_ge
    intro v hv
    have hv0 : v ≠ 0 := hv
    have hin : ContinuousWithinAt G ({0}ᶜ ∩ closedBall 0 r) v ∨ r < ‖v‖ := by
      refine (le_or_gt ‖v‖ r).imp (fun h => ?_) id
      exact ((hg.congr hGg) v ⟨mem_closedBall_zero_iff.2 h, hv0⟩).mono
        fun w (hw : w ∈ ({0}ᶜ : Set ℂ) ∩ closedBall 0 r) => ⟨hw.2, hw.1⟩
    rcases hin with hin | hlt
    · by_cases h : r ≤ ‖v‖
      · have hout : ContinuousWithinAt G ({0}ᶜ ∩ {v : ℂ | r ≤ ‖v‖}) v :=
          ((hO.mono inter_subset_left).congr (hGO.mono inter_subset_right)) v ⟨hv, h⟩
        refine (hin.union hout).mono fun w hw => ?_
        rcases le_or_gt ‖w‖ r with hw' | hw'
        · exact Or.inl ⟨hw, mem_closedBall_zero_iff.2 hw'⟩
        · exact Or.inr ⟨hw, hw'.le⟩
      · refine hin.mono_of_mem_nhdsWithin (mem_nhdsWithin.2
          ⟨ball 0 r, isOpen_ball, mem_ball_zero_iff.2 (not_le.1 h), fun w hw =>
            ⟨hw.2, ball_subset_closedBall hw.1⟩⟩)
    · refine ((hO.continuousAt (isOpen_compl_singleton.mem_nhds hv0)).congr ?_).continuousWithinAt
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlt] with w hw
      exact (hGO (show r ≤ ‖w‖ from (show r < ‖w‖ from hw).le)).symm
  · have h : ¬ ‖v‖ ≤ r := by linarith
    have h2 : 2 - ‖v‖ / r ≤ 0 := sub_nonpos.2 ((le_div_iff₀ hr).2 hv)
    simp only [G, O, if_neg h, max_eq_left h2, zero_mul, Circle.exp_zero]

end Circle

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M} {p : ℤ} {q : ℕ}
  {φ : ℂ × Circle → M} {j : ℂ → Quotient S.fibres}

/-- An open tube over a chart of the space of fibres. -/
structure SeifertFibration.IsTubeChart (S : SeifertFibration M) (p : ℤ) (q : ℕ)
    (φ : ℂ × Circle → M) (j : ℂ → Quotient S.fibres) : Prop where
  /-- The tube. -/
  isTube : S.IsTube p q φ
  /-- The chart. -/
  isOpenEmbedding : IsOpenEmbedding j
  /-- The tube lies over the chart. -/
  fibreMk_eq : ∀ a, j (tubeProj p q a) = S.fibreMk (φ a)

/-- A point over the chart is in the tube, over its coordinate. -/
theorem SeifertFibration.IsTubeChart.exists_eq (h : S.IsTubeChart p q φ j) {x : M} {v : ℂ}
    (hx : S.fibreMk x = j v) : ∃ a, φ a = x ∧ tubeProj p q a = v := by
  obtain ⟨b, hb⟩ := tubeProj_surjective (p := p) h.isTube.ne_zero v
  obtain ⟨θ, hθ⟩ := (h.isTube.rel_iff b x).1
    (S.fibreMk_eq_iff.1 (by rw [← h.fibreMk_eq, hb, hx]))
  exact ⟨_, hθ.symm, by rw [tubeProj_tubeAct, hb]⟩

/-- A section read in a tube. -/
theorem SeifertFibration.IsTubeChart.exists_lift (h : S.IsTubeChart p q φ j)
    {U F : Set (Quotient S.fibres)} {s : Quotient S.fibres → M} (hs : S.IsSectionOn U F s) :
    ∃ c : ℂ → ℂ × Circle, ContinuousOn c (j ⁻¹' (U \ F)) ∧
      ∀ v ∈ j ⁻¹' (U \ F), tubeProj p q (c v) = v ∧ φ (c v) = s (j v) := by
  let e := h.isTube.isOpenEmbedding.toOpenPartialHomeomorph φ
  have hmem : ∀ v ∈ j ⁻¹' (U \ F), ∃ a, φ a = s (j v) ∧ tubeProj p q a = v := fun v hv =>
    h.exists_eq (hs.fibreMk_eq _ hv)
  have he : ∀ v ∈ j ⁻¹' (U \ F), ∀ a, φ a = s (j v) → e.symm (s (j v)) = a := fun v _ a ha => by
    rw [← ha]
    exact h.isTube.isOpenEmbedding.toOpenPartialHomeomorph_left_inv
  refine ⟨fun v => e.symm (s (j v)), e.continuousOn_symm.comp
    (hs.continuousOn.comp h.isOpenEmbedding.continuous.continuousOn fun v hv => hv)
    fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨a, ha, -⟩ := hmem v hv
    exact ⟨a, by simpa [e] using ha⟩
  · obtain ⟨a, ha, ha'⟩ := hmem v hv
    simp only [he v hv a ha]
    exact ⟨ha', ha⟩

/-- Off the centre a curve over the identity misses the core. -/
theorem fst_ne_zero_of_tubeProj_eq (hq : q ≠ 0) {a : ℂ × Circle} {v : ℂ}
    (h : tubeProj p q a = v) (hv : v ≠ 0) : a.1 ≠ 0 := fun ha =>
  hv (h.symm.trans ((tubeProj_eq_zero_iff hq).2 ha))

/-- On a curve over the identity the directions satisfy the equation of the projection. -/
theorem dir_eq_of_tubeProj_eq (hq : q ≠ 0) {a : ℂ × Circle} {v : ℂ} (h : tubeProj p q a = v)
    (hv : v ≠ 0) : dir v = dir a.1 ^ (q : ℤ) * a.2 ^ (-p) := by
  have ha := fst_ne_zero_of_tubeProj_eq hq h hv
  have hkey : v = ((‖a.1‖ ^ q : ℝ) : ℂ) * ((dir a.1 ^ (q : ℤ) * a.2 ^ (-p) : Circle) : ℂ) := by
    rw [← h, tubeProj, zpow_natCast, Circle.coe_mul, Circle.coe_pow, ← mul_assoc]
    push_cast
    rw [← mul_pow, Jordan.norm_mul_dir ha]
  rw [hkey, Jordan.dir_ofReal_mul (pow_pos (norm_pos_iff.2 ha) q)]

/-- For a curve over the identity, `q` times the winding of the first coordinate less `p` times
that of the second is one. -/
theorem winding_det (hq : q ≠ 0) {c : ℂ → ℂ × Circle} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn c (sphere 0 r)) (hcv : ∀ v ∈ sphere 0 r, tubeProj p q (c v) = v) :
    Circle.winding (fun v => dir (c v).1) 0 r * q - Circle.winding (fun v => (c v).2) 0 r * p =
      1 := by
  have hv0 : ∀ v ∈ sphere (0 : ℂ) r, v ≠ 0 := fun v hv => ne_of_mem_sphere hv hr.ne'
  have h1 : ContinuousOn (fun v => dir (c v).1) (sphere 0 r) :=
    Jordan.continuousOn_dir.comp hc.fst fun v hv =>
      fst_ne_zero_of_tubeProj_eq hq (hcv v hv) (hv0 v hv)
  have key := Circle.degree_zpow_mul_zpow ⟨_, Circle.continuous_loop hr.le h1⟩
    ⟨_, Circle.continuous_loop hr.le hc.snd⟩ q (-p)
  rw [← Circle.winding_eq_degree hr.le h1, ← Circle.winding_eq_degree hr.le hc.snd] at key
  have hid : Circle.degree ⟨fun z : Circle => dir (c (0 + r * z)).1 ^ (q : ℤ) *
      (c (0 + r * z)).2 ^ (-p), ((continuous_zpow (q : ℤ)).comp
        (Circle.continuous_loop hr.le h1)).mul ((continuous_zpow (-p)).comp
        (Circle.continuous_loop hr.le hc.snd))⟩ = 1 := by
    rw [← Circle.degree_id]
    congr 1
    ext1 z
    simp only [ContinuousMap.coe_mk, ContinuousMap.id_apply]
    have hz := Circle.add_mul_mem_sphere (p := (0 : ℂ)) hr.le z
    rw [← dir_eq_of_tubeProj_eq hq (hcv _ hz) (hv0 _ hz), zero_add, Jordan.dir_ofReal_mul hr]
  simp only [ContinuousMap.coe_mk] at key
  rw [hid] at key
  linarith

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The index of a section at a point: the winding of the circle coordinate in a positive tube
over a chart centred at the point. -/
def SeifertFibration.HasIndex (S : SeifertFibration M) (o : Manifold.Orientation (𝓡 3) M)
    (s : Quotient S.fibres → M) (b : Quotient S.fibres) (d : ℤ) : Prop :=
  ∃ (p : ℤ) (q : ℕ) (φ : ℂ × Circle → M) (j : ℂ → Quotient S.fibres) (δ : ℝ)
    (c : ℂ → ℂ × Circle), S.IsTubeChart p q φ j ∧ IsPositiveAt o φ (0, 1) ∧ j 0 = b ∧ 0 < δ ∧
      ContinuousOn c (closedBall 0 δ \ {0}) ∧
      (∀ v ∈ closedBall 0 δ \ {0}, tubeProj p q (c v) = v ∧ φ (c v) = s (j v)) ∧
      Circle.winding (fun v => (c v).2) 0 δ = d

/-- A smaller radius gives the same winding. -/
theorem winding_snd_eq {c : ℂ → ℂ × Circle} {δ r : ℝ} (hr : 0 < r) (hrδ : r ≤ δ)
    (hc : ContinuousOn c (closedBall 0 δ \ {0})) :
    Circle.winding (fun v => (c v).2) 0 r = Circle.winding (fun v => (c v).2) 0 δ :=
  Circle.winding_eq_of_continuousOn_annulus hr.le hrδ (hc.snd.mono fun _ hv =>
    ⟨hv.1, fun h => hv.2 (by rw [mem_singleton_iff.1 h]; exact mem_ball_self hr)⟩)

/-- The index depends only on the section near the point. -/
theorem SeifertFibration.HasIndex.congr {s s' : Quotient S.fibres → M} {b : Quotient S.fibres}
    {d : ℤ} (h : S.HasIndex o s b d) (hs : s' =ᶠ[𝓝[≠] b] s) : S.HasIndex o s' b d := by
  obtain ⟨p, q, φ, j, δ, c, hφ, hpos, rfl, hδ, hc, hcs, hd⟩ := h
  obtain ⟨r, hr, hrs⟩ := nhdsWithin_basis_ball.mem_iff.1
    ((hφ.isOpenEmbedding.continuous.continuousWithinAt.tendsto_nhdsWithin (s := {0}ᶜ)
      (t := {j 0}ᶜ) fun v hv h0 => hv (hφ.isOpenEmbedding.injective h0)) hs)
  obtain ⟨r', hr', hr'δ, hr'r⟩ : ∃ r', 0 < r' ∧ r' ≤ δ ∧ r' < r :=
    ⟨min δ (r / 2), lt_min hδ (half_pos hr), min_le_left _ _,
      (min_le_right _ _).trans_lt (half_lt_self hr)⟩
  have hsub : closedBall (0 : ℂ) r' \ {0} ⊆ closedBall 0 δ \ {0} :=
    sdiff_subset_sdiff_left (closedBall_subset_closedBall hr'δ)
  refine ⟨p, q, φ, j, r', c, hφ, hpos, rfl, hr', hc.mono hsub, fun v hv => ?_,
    (winding_snd_eq hr' hr'δ hc).trans hd⟩
  have he : s' (j v) = s (j v) := hrs ⟨closedBall_subset_ball hr'r hv.1, hv.2⟩
  exact ⟨(hcs v (hsub hv)).1, (hcs v (hsub hv)).2.trans he.symm⟩

/-- A section near a point has an index there in each positive tube centred there. -/
theorem SeifertFibration.IsTubeChart.exists_hasIndex (h : S.IsTubeChart p q φ j)
    (hpos : IsPositiveAt o φ (0, 1)) {U F : Set (Quotient S.fibres)}
    {s : Quotient S.fibres → M} (hs : S.IsSectionOn U F s) (hU : U ∈ 𝓝 (j 0)) :
    ∃ (δ : ℝ) (c : ℂ → ℂ × Circle), 0 < δ ∧ closedBall 0 δ \ {0} ⊆ j ⁻¹' (U \ F) ∧
      ContinuousOn c (j ⁻¹' (U \ F)) ∧
      (∀ v ∈ j ⁻¹' (U \ F), tubeProj p q (c v) = v ∧ φ (c v) = s (j v)) ∧
      S.HasIndex o s (j 0) (Circle.winding (fun v => (c v).2) 0 δ) := by
  obtain ⟨c, hc, hcs⟩ := h.exists_lift hs
  have hfin : ((j ⁻¹' F) \ {0}).Finite :=
    (hs.finite.preimage h.isOpenEmbedding.injective.injOn).sdiff
  obtain ⟨δ, hδ, hδs⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem
    (h.isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds hU)
    (hfin.isClosed.isOpen_compl.mem_nhds fun h0 => h0.2 rfl))
  have hsub : closedBall (0 : ℂ) δ \ {0} ⊆ j ⁻¹' (U \ F) := fun v hv =>
    ⟨(hδs hv.1).1, fun hF => (hδs hv.1).2 ⟨hF, hv.2⟩⟩
  exact ⟨δ, c, hδ, hsub, hc, hcs, p, q, φ, j, δ, c, h, hpos, rfl, hδ, hc.mono hsub,
    fun v hv => hcs v (hsub hv), rfl⟩

/-- Where a section extends over the point its index is zero. -/
theorem SeifertFibration.IsTubeChart.hasIndex_zero (h : S.IsTubeChart p q φ j)
    (hpos : IsPositiveAt o φ (0, 1)) {U F : Set (Quotient S.fibres)}
    {s : Quotient S.fibres → M} (hs : S.IsSectionOn U F s) (hU : U ∈ 𝓝 (j 0)) (hF : j 0 ∉ F) :
    S.HasIndex o s (j 0) 0 := by
  obtain ⟨δ, c, hδ, hsub, hc, -, hd⟩ := h.exists_hasIndex hpos hs hU
  have h0 : (0 : ℂ) ∈ j ⁻¹' (U \ F) := ⟨mem_of_mem_nhds hU, hF⟩
  rwa [Circle.winding_eq_zero hδ.le (hc.snd.mono fun v hv => ?_)] at hd
  rcases eq_or_ne v 0 with rfl | hv0
  exacts [h0, hsub ⟨hv, hv0⟩]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] in
/-- The type of the tube and the index `d` satisfy `a q - d p = 1` for some integer `a`. -/
theorem SeifertFibration.IsTubeChart.exists_det (h : S.IsTubeChart p q φ j) {c : ℂ → ℂ × Circle}
    {δ : ℝ} (hδ : 0 < δ) (hc : ContinuousOn c (closedBall 0 δ \ {0}))
    (hcv : ∀ v ∈ closedBall 0 δ \ {0}, tubeProj p q (c v) = v) :
    ∃ a : ℤ, a * q - Circle.winding (fun v => (c v).2) 0 δ * p = 1 := by
  have hsub : sphere (0 : ℂ) δ ⊆ closedBall 0 δ \ {0} := fun v hv =>
    ⟨sphere_subset_closedBall hv, ne_of_mem_sphere hv hδ.ne'⟩
  exact ⟨_, winding_det h.isTube.ne_zero hδ (hc.mono hsub) fun v hv => hcv v (hsub hv)⟩

/-- Two curves over the identity with one winding differ by a motion along the fibres that does
not wind. -/
theorem exists_motion (hpq : IsCoprime p q) (hq : q ≠ 0) {c c' : ℂ → ℂ × Circle} {r : ℝ}
    (hr : 0 < r) (hc : ContinuousOn c (closedBall 0 r \ {0}))
    (hc' : ContinuousOn c' (closedBall 0 r \ {0}))
    (hcv : ∀ v ∈ closedBall 0 r \ {0}, tubeProj p q (c v) = v)
    (hcv' : ∀ v ∈ closedBall 0 r \ {0}, tubeProj p q (c' v) = v)
    (hw : Circle.winding (fun v => (c v).2) 0 r = Circle.winding (fun v => (c' v).2) 0 r) :
    ∃ θ : ℂ → Circle, ContinuousOn θ (closedBall 0 r \ {0}) ∧ Circle.winding θ 0 r = 0 ∧
      ∀ v ∈ closedBall 0 r \ {0}, tubeAct p q (θ v) (c' v) = c v := by
  obtain ⟨x, y, hxy⟩ := id hpq
  have hsub : sphere (0 : ℂ) r ⊆ closedBall 0 r \ {0} := fun v hv =>
    ⟨sphere_subset_closedBall hv, ne_of_mem_sphere hv hr.ne'⟩
  have hd : ∀ {c : ℂ → ℂ × Circle}, ContinuousOn c (closedBall 0 r \ {0}) →
      (∀ v ∈ closedBall 0 r \ {0}, tubeProj p q (c v) = v) →
      ContinuousOn (fun v => dir (c v).1) (closedBall 0 r \ {0}) := fun hc hcv =>
    Jordan.continuousOn_dir.comp hc.fst fun v hv =>
      fst_ne_zero_of_tubeProj_eq hq (hcv v hv) hv.2
  have hU : ContinuousOn (fun v => dir (c v).1 * dir (c' v).1 ^ (-1 : ℤ))
      (closedBall 0 r \ {0}) :=
    (hd hc hcv).mul ((continuous_zpow (-1)).comp_continuousOn (hd hc' hcv'))
  have hT : ContinuousOn (fun v => (c v).2 * (c' v).2 ^ (-1 : ℤ)) (closedBall 0 r \ {0}) :=
    hc.snd.mul ((continuous_zpow (-1)).comp_continuousOn hc'.snd)
  have ha : Circle.winding (fun v => dir (c v).1) 0 r =
      Circle.winding (fun v => dir (c' v).1) 0 r := by
    refine mul_right_cancel₀ (Int.natCast_ne_zero.2 hq) ?_
    have e := winding_det hq hr (hc.mono hsub) fun v hv => hcv v (hsub hv)
    have e' := winding_det hq hr (hc'.mono hsub) fun v hv => hcv' v (hsub hv)
    rw [hw] at e
    linarith
  refine ⟨fun v => (dir (c v).1 * dir (c' v).1 ^ (-1 : ℤ)) ^ x *
      ((c v).2 * (c' v).2 ^ (-1 : ℤ)) ^ y,
    ((continuous_zpow x).comp_continuousOn hU).mul ((continuous_zpow y).comp_continuousOn hT),
    ?_, fun v hv => ?_⟩
  · rw [Circle.winding_mul_zpow (g := fun v => (dir (c v).1 * dir (c' v).1 ^ (-1 : ℤ)) ^ x) hr.le
        (((continuous_zpow x).comp_continuousOn hU).mono hsub) (hT.mono hsub),
      ← funext (fun v => one_mul ((dir (c v).1 * dir (c' v).1 ^ (-1 : ℤ)) ^ x)),
      Circle.winding_mul_zpow (g := fun _ => (1 : Circle)) hr.le continuousOn_const (hU.mono hsub),
      Circle.winding_eq_zero hr.le continuousOn_const,
      Circle.winding_mul_zpow hr.le ((hd hc hcv).mono hsub) ((hd hc' hcv').mono hsub),
      Circle.winding_mul_zpow hr.le (hc.snd.mono hsub) (hc'.snd.mono hsub), ha, hw]
    ring
  · obtain ⟨η, hη⟩ := (tubeProj_eq_iff hpq hq).1 ((hcv' v hv).trans (hcv v hv).symm)
    have hne := fst_ne_zero_of_tubeProj_eq hq (hcv' v hv) hv.2
    have h1 : dir (c v).1 = η ^ p * dir (c' v).1 := by
      have e : (c v).1 = ((‖(c' v).1‖ : ℝ) : ℂ) * ((η ^ p * dir (c' v).1 : Circle) : ℂ) := by
        rw [hη, Circle.coe_mul, mul_left_comm, Jordan.norm_mul_dir hne]
        rfl
      rw [e, Jordan.dir_ofReal_mul (norm_pos_iff.2 hne)]
    have h2 : (c v).2 = η ^ (q : ℤ) * (c' v).2 := by rw [hη, zpow_natCast]; rfl
    simp only [h1, h2, zpow_neg_one, mul_inv_cancel_right, Circle.zpow_zpow_eq_self hxy]
    exact hη.symm

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] in
/-- A section is changed near a point to agree there with another section of the same index. -/
theorem SeifertFibration.exists_eqOn_of_winding_eq [T2Space M] (h : S.IsTubeChart p q φ j)
    {F' : Set (Quotient S.fibres)} {s s' : Quotient S.fibres → M}
    (hs' : S.IsSectionOn univ F' s') {c c' : ℂ → ℂ × Circle}
    {δ r : ℝ} (hr : 0 < r) (hrδ : 2 * r < δ)
    (hc : ContinuousOn c (closedBall 0 δ \ {0})) (hc' : ContinuousOn c' (closedBall 0 δ \ {0}))
    (hcs : ∀ v ∈ closedBall 0 δ \ {0}, tubeProj p q (c v) = v ∧ φ (c v) = s (j v))
    (hcs' : ∀ v ∈ closedBall 0 δ \ {0}, tubeProj p q (c' v) = v ∧ φ (c' v) = s' (j v))
    (hw : Circle.winding (fun v => (c v).2) 0 r = Circle.winding (fun v => (c' v).2) 0 r) :
    ∃ s'', S.IsSectionOn univ (insert (j 0) F') s'' ∧ s'' =ᶠ[𝓝[≠] j 0] s ∧
      EqOn s'' s' (j '' closedBall 0 (2 * r))ᶜ := by
  classical
  have := S.t2Space_fibreSpace
  have hj := h.isOpenEmbedding
  have hle : closedBall (0 : ℂ) r \ {0} ⊆ closedBall 0 δ \ {0} :=
    sdiff_subset_sdiff_left (closedBall_subset_closedBall (by linarith))
  obtain ⟨θ, hθ, hθ0, hθc⟩ := exists_motion h.isTube.isCoprime h.isTube.ne_zero hr (hc.mono hle)
    (hc'.mono hle) (fun v hv => (hcs v (hle hv)).1) (fun v hv => (hcs' v (hle hv)).1) hw
  obtain ⟨G, hG, hGθ, hG1⟩ := Circle.exists_continuation hr hθ hθ0
  let e := hj.toOpenPartialHomeomorph j
  have he : ∀ v, e.symm (j v) = v := fun v => hj.toOpenPartialHomeomorph_left_inv
  let m : ℂ → M := fun v => φ (tubeAct p q (G v) (c' v))
  let s'' : Quotient S.fibres → M := fun b =>
    if b ∈ j '' ball 0 δ then m (e.symm b) else s' b
  have hin : ∀ v ∈ ball (0 : ℂ) δ, s'' (j v) = m v := fun v hv => by
    simp only [s'', if_pos (mem_image_of_mem j hv), he]
  have hout : EqOn s'' s' (j '' closedBall 0 (2 * r))ᶜ := by
    intro b hb
    by_cases hbδ : b ∈ j '' ball 0 δ
    · obtain ⟨v, hv, rfl⟩ := hbδ
      have hv2 : 2 * r < ‖v‖ := not_le.1 fun hle' =>
        hb (mem_image_of_mem j (mem_closedBall_zero_iff.2 hle'))
      rw [hin v hv]
      simp only [m, hG1 v hv2.le, tubeAct_one]
      exact (hcs' v ⟨ball_subset_closedBall hv, by
        rintro rfl; simp at hv2; linarith⟩).2
    · exact if_neg hbδ
  refine ⟨s'', ⟨hs'.finite.insert _, fun b hb => ?_, fun b hb => ?_⟩, ?_, hout⟩
  · rw [Set.mem_sdiff, mem_insert_iff, not_or] at hb
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hbδ : b ∈ j '' ball 0 δ
    · obtain ⟨v, hv, rfl⟩ := hbδ
      have hv0 : v ≠ 0 := fun h0 => hb.2.1 (h0 ▸ rfl)
      have hn : ball (0 : ℂ) δ \ {0} ∈ 𝓝 v := (isOpen_ball.sdiff isClosed_singleton).mem_nhds
        ⟨hv, hv0⟩
      have hm : ContinuousAt m v := by
        refine h.isTube.isOpenEmbedding.continuous.continuousAt.comp ?_
        refine continuous_tubeAct.continuousAt.comp
          ((hG.continuousAt (isOpen_compl_singleton.mem_nhds hv0)).prodMk ?_)
        exact hc'.continuousAt (mem_of_superset hn (sdiff_subset_sdiff_left ball_subset_closedBall))
      rw [← hj.continuousAt_iff]
      exact hm.congr (eventuallyEq_of_mem (isOpen_ball.mem_nhds hv) fun w hw => (hin w hw).symm)
    · have hcl : IsClosed (j '' closedBall 0 (2 * r)) :=
        ((isCompact_closedBall _ _).image hj.continuous).isClosed
      have hb' : b ∉ j '' closedBall 0 (2 * r) := fun hmem =>
        hbδ (image_mono (closedBall_subset_ball hrδ) hmem)
      exact (hs'.continuousOn.continuousAt (((isOpen_univ.sdiff hs'.finite.isClosed)).mem_nhds
        ⟨trivial, hb.2.2⟩)).congr
        (eventuallyEq_of_mem (hcl.isOpen_compl.mem_nhds hb') fun w hw => (hout hw).symm)
  · rw [Set.mem_sdiff, mem_insert_iff, not_or] at hb
    by_cases hbδ : b ∈ j '' ball 0 δ
    · obtain ⟨v, hv, rfl⟩ := hbδ
      have hv0 : v ≠ 0 := fun h0 => hb.2.1 (h0 ▸ rfl)
      rw [hin v hv]
      simp only [m, ← h.fibreMk_eq, tubeProj_tubeAct,
        (hcs' v ⟨ball_subset_closedBall hv, hv0⟩).1]
    · simp only [s'', if_neg hbδ]
      exact hs'.fibreMk_eq b ⟨trivial, hb.2.2⟩
  · refine mem_nhdsWithin.2 ⟨j '' ball 0 r, hj.isOpenMap _ isOpen_ball,
      mem_image_of_mem j (mem_ball_self hr), ?_⟩
    rintro _ ⟨⟨v, hv, rfl⟩, hne⟩
    have hv0 : v ∈ closedBall (0 : ℂ) r \ {0} :=
      ⟨ball_subset_closedBall hv, fun h0 => hne (by rw [mem_singleton_iff.1 h0]; rfl)⟩
    show s'' (j v) = s (j v)
    rw [hin v (ball_subset_ball (by linarith) hv)]
    simp only [m, hGθ hv0, hθc v hv0]
    exact (hcs v (hle hv0)).2

end Manifold3
