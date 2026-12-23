/-
Functions vanishing at the critical points of a moving function, with given poles at two points.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Components.Inserting
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.PathJets

/-!
# Functions vanishing at moving critical points

Near a time of a smooth path with fixed points, let `g` be the family of a critical frame.  There
are functions with poles at the points which vanish at the critical points of `g` and whose poles
at two given points are one order higher than those of `g`, with bounds uniform in time.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.exists_markedFunctions_values`: interpolation
  regular at the marked points of the surface.
* `FarTopology.ConformalBlocks.PointedCurve.eventually_exists_vanishing`: the functions.
-/

noncomputable section

open BordismB CFT Metric Set Filter
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S : MarkedSurface} {m : ℕ} {c : ℝ → PointedCurve S m}

/-- Functions with the values of a basis at finitely many other points, regular at the marked
points of the surface. -/
theorem exists_markedFunctions_values (c : PointedCurve S m)
    (hp : ∀ x, ∃ k, c.point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x)
    {T : Finset S.surface.carrier} (hT : ∀ w ∈ T, w ∉ range c.point) {z : S.surface.carrier}
    (hz : z ∈ T) :
    ∃ f : markedFunctions c.insertion, f.1 z = 1 ∧ (∀ w ∈ T, w ≠ z → f.1 w = 0) ∧
      ∀ r : S.points, ∀ j < (0 : ℤ), (expansionHom c.insertion f (Sum.inl r)).coeff j = 0 := by
  let P : InsertionData c.complexStructure.Curve (PointIndex S m) := c.insertion
  let P' := pullPoints P ⟨Sum.inr, Sum.inr_injective⟩
  have hP' : ∀ y : c.complexStructure.Curve, y ∉ range P.point → y ∉ range P'.point :=
    fun y hy ⟨k, hk⟩ => hy ⟨Sum.inr k, hk⟩
  obtain ⟨f, hf, hfm, hf1, hf0⟩ := exists_function_values P' (T := T)
    (fun y => hp y) (fun w hw => hP' w (hT w hw)) hz
  have han : ∀ r : S.points, AnalyticAt ℂ (f ∘ (P.coord (Sum.inl r)).symm) 0 := fun r => by
    have h0 : (0 : ℂ) ∈ (P.coord (Sum.inl r)).target := zero_mem_coord_target P _
    have hne : ∀ᶠ y in 𝓝 (P.point (Sum.inl r)), ∀ k, P.point (Sum.inr k) ≠ y :=
      eventually_all.2 fun k => (isOpen_ne.eventually_mem
        (P.point_injective.ne (Sum.inl_ne_inr (b := k)))).mono fun y hy => Ne.symm hy
    have hf' : ∀ᶠ w in 𝓝 (0 : ℂ),
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f ((P.coord (Sum.inl r)).symm w) := by
      refine ((P.coord (Sum.inl r)).continuousAt_symm h0).eventually ?_
      rw [coord_symm_zero_eq_point P]
      exact hne.mono fun y hy => hf y fun ⟨k, hk⟩ => hy k hk
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hf', (P.coord (Sum.inl r)).open_target.mem_nhds h0] with w hw hwt
    exact mdifferentiableAt_iff_differentiableAt.1 <| hw.comp w
      (((contMDiffOn_symm_of_mem_maximalAtlas (P.2 (Sum.inl r)).1).mdifferentiableOn (by simp) w
        hwt).mdifferentiableAt ((P.coord (Sum.inl r)).open_target.mem_nhds hwt))
  have hex : ∀ i, ∃ d : LaurentSeries ℂ, d.IsExpansionAtZero (f ∘ (P.coord i).symm) := by
    rintro (r | k)
    · obtain ⟨d, hd, -⟩ := LaurentSeries.exists_isExpansionAtZero_of_analyticAt (han r)
      exact ⟨d, hd⟩
    · exact LaurentSeries.exists_isExpansionAtZero_of_meromorphicAt (hfm k)
  refine ⟨⟨f, fun y hy => hf y (hP' y hy), hex⟩, hf1, hf0, fun r j hj => ?_⟩
  obtain ⟨d, hd, hd0⟩ := LaurentSeries.exists_isExpansionAtZero_of_analyticAt (han r)
  rw [(isExpansionAtZero_expansionHom _ _ _).eq_series hd]
  exact hd0 j hj

/-- **Functions vanishing at moving critical points**: their poles at the two branches are exactly
one order above those of the function of the frame, their other poles of bounded order, and they
are bounded on a compact set free of points uniformly in time. -/
theorem eventually_exists_vanishing (hc : IsSmoothPath c) (hpt : ∀ s, (c s).point = (c 0).point)
    {p q : S.points} (hpq : p ≠ q)
    (hp : ∀ x, ∃ k, (c 0).point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x)
    (s₀ : ℝ) {K : Set S.surface.carrier} (hK : IsCompact K) (hKp : ∀ i, (c s₀).point i ∉ K) :
    ∃ (κ : Type) (_ : Fintype κ) (J : Set ℝ) (N M' : PointIndex S m → ℕ)
      (g : ℝ → S.surface.carrier → ℂ) (x : κ → ℝ → S.surface.carrier)
      (e : κ → OpenPartialHomeomorph S.surface.carrier ℂ) (F : κ → ℝ → S.surface.carrier → ℂ),
      s₀ ∈ J ∧ IsCriticalFrame c J N M' g x e F ∧
      ∃ (L : ℕ) (A α : ℝ), 0 ≤ A ∧ 0 < α ∧ ∀ᶠ s in 𝓝 s₀,
        ∃ φ : markedFunctions (c s).insertion, (∀ y, φ.1 (x y s) = 0) ∧
          (∀ i, ∀ j < -(L : ℤ), (expansionHom (c s).insertion φ i).coeff j = 0) ∧
          (∀ b, ∀ j < -((N (Sum.inl (cond b q p)) + 1 : ℕ) : ℤ),
            (expansionHom (c s).insertion φ (Sum.inl (cond b q p))).coeff j = 0) ∧
          (∀ b, α ≤ ‖(expansionHom (c s).insertion φ (Sum.inl (cond b q p))).coeff
            (-((N (Sum.inl (cond b q p)) + 1 : ℕ) : ℤ))‖) ∧
          ∀ y ∈ K, ‖φ.1 y‖ ≤ A := by
  classical
  have hc' := isSmoothFamily_iff_isSmoothPath.2 hc
  obtain ⟨d, U, hU, hsU, hfam⟩ := hc.exists_markedFamilies s₀
  obtain ⟨κ, _, J, N, M', g, x, e, F', hsJ, hNd, h⟩ :=
    hc'.exists_isCriticalFrame s₀ (hc'.exists_functionFamily_eq s₀) d
  refine ⟨κ, inferInstance, J, N, M', g, x, e, F', hsJ, h, ?_⟩
  have hJ := h.isOpen
  -- interpolation at the critical points
  obtain ⟨solx, -, hsolx⟩ := h.exists_coefficients
  have hinj : Function.Injective fun y => x y s₀ := fun y y' hyy => by
    by_contra hne
    have h1 := hsolx s₀ hsJ (Pi.single y (1 : ℂ)) y
    have h2 := hsolx s₀ hsJ (Pi.single y (1 : ℂ)) y'
    rw [show x y' s₀ = x y s₀ from hyy.symm, h1, Pi.single_eq_same, Pi.single_eq_of_ne' hne] at h2
    exact one_ne_zero h2
  let T : Finset S.surface.carrier := Finset.univ.image fun y => x y s₀
  have hpc : ∀ y, ∃ k, (c s₀).point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) y :=
    fun y => (hp y).imp fun k hk => by rwa [hpt s₀]
  choose fz hfz1 hfz0 hfzr using fun y : κ => exists_markedFunctions_values (c s₀) hpc (T := T)
    (fun w hw => by
      obtain ⟨y', -, rfl⟩ := Finset.mem_image.1 hw
      exact (h.critical_mem y' s₀ hsJ).1)
    (Finset.mem_image_of_mem _ (Finset.mem_univ y))
  let nz : PointIndex S m → ℕ := Sum.elim (fun _ => d) fun k =>
    d + ∑ y, (-(expansionHom (c s₀).insertion (fz y) (Sum.inr k)).order).toNat
  choose Fz ez hFz hezs hFz₀ hez₀ hmemz using fun y => hfam (fz y) nz
    (fun i => by cases i <;> simp [nz]) fun i j hj => by
      rcases i with r | k
      · simp only [nz, Sum.elim_inl] at hj
        exact hfzr y r j (by omega)
      · simp only [nz, Sum.elim_inr] at hj
        refine HahnSeries.coeff_eq_zero_of_lt_order ?_
        have : (-(expansionHom (c s₀).insertion (fz y) (Sum.inr k)).order).toNat ≤
            ∑ y, (-(expansionHom (c s₀).insertion (fz y) (Sum.inr k)).order).toNat :=
          Finset.single_le_sum
            (f := fun y => (-(expansionHom (c s₀).insertion (fz y) (Sum.inr k)).order).toNat)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
        omega
  -- a function with the poles of the differential at the branches
  let P := (c s₀).insertion
  let br : Bool → PointIndex S m := fun b => Sum.inl (cond b q p)
  have hk : ∀ r : S.points, ∃ y : PointIndex S m, y ≠ Sum.inl p ∧ y ≠ Sum.inl q ∧
      P.point y ∈ connectedComponent (P.point (Sum.inl r)) := fun r => by
    obtain ⟨k, hk⟩ := hpc ((c s₀).point (Sum.inl r))
    exact ⟨Sum.inr k, Sum.inr_ne_inl, Sum.inr_ne_inl, hk⟩
  obtain ⟨ef₀, hef₀, hefp, hefq⟩ := exists_expansions_jets P
    (fun h => hpq (Sum.inl_injective h)) (hk p) (hk q)
    (HahnSeries.single (-((N (br false) + 1 : ℕ) : ℤ)) 1)
    (HahnSeries.single (-((N (br true) + 1 : ℕ) : ℤ)) 1) 0
  obtain ⟨f₀, rfl⟩ := (mem_expansions_iff_expansionHom (P := P)).1 hef₀
  have hf₀b : ∀ b, ∀ j < (0 : ℤ), (expansionHom P f₀ (br b)).coeff j =
      if j = -((N (br b) + 1 : ℕ) : ℤ) then 1 else 0 := by
    have hc0 : ∀ (r : LaurentSeries ℂ) i, Propagation.VanishesBelow 0 (expansionHom P f₀ i - r) →
        ∀ j < (0 : ℤ), (expansionHom P f₀ i).coeff j = r.coeff j := fun r i h j hj =>
      sub_eq_zero.1 (by rw [← HahnSeries.coeff_sub]; exact h j hj)
    intro b j hj
    cases b
    · rw [hc0 _ (br false) hefp j hj]
      simp [HahnSeries.coeff_single]
    · rw [hc0 _ (br true) hefq j hj]
      simp [HahnSeries.coeff_single]
  let nf : PointIndex S m → ℕ := fun i => if i = br false ∨ i = br true then N i + 1
    else d + (-(expansionHom P f₀ i).order).toNat
  obtain ⟨Ff, ef, hFf, hefs, -, hef₁, hmemf⟩ := hfam f₀ nf (fun i => by
      have := hNd i
      simp only [nf]
      split_ifs <;> omega) fun i j hj => by
      by_cases hi : i = br false ∨ i = br true
      · simp only [nf, if_pos hi] at hj
        rcases hi with rfl | rfl <;> rw [hf₀b _ j (by omega), if_neg (by omega)]
      · simp only [nf, if_neg hi] at hj
        refine HahnSeries.coeff_eq_zero_of_lt_order ?_
        show j < (expansionHom P f₀ i).order
        omega
  -- the coefficients of the interpolation
  have hW : IsOpen (U ∩ J) := hU.inter hJ
  have hval : ∀ (G : ℝ → S.surface.carrier → ℂ) (n : PointIndex S m → ℕ),
      IsFunctionFamily c U n G → ∀ y, ContDiffOn ℝ ∞ (fun s => G s (x y s)) (U ∩ J) :=
    fun G n hG y => contMDiffOn_iff_contDiffOn.1 (hG.contMDiffOn.comp
      (contMDiffOn_id.prodMk ((h.contMDiffOn_critical y).mono inter_subset_right))
      fun s hs => ⟨hs.1, (h.critical_mem y s hs.2).1⟩)
  obtain ⟨W, sol, hWo, hsW, hWsub, hsol, hsolve⟩ := exists_smooth_solution_near hW ⟨hsU, hsJ⟩
    (A := fun s => Matrix.of fun y z => Fz z s (x y s)) (fun y z => hval _ _ (hFz z) y) (by
      ext y z
      show Fz z s₀ (x y s₀) = _
      rw [hFz₀ z (h.critical_mem y s₀ hsJ).1, Matrix.one_apply]
      split_ifs with hyz
      · rw [hyz]
        exact hfz1 z
      · exact hfz0 z _ (Finset.mem_image_of_mem _ (Finset.mem_univ y)) fun h' => hyz (hinj h'))
  set a : ℝ → κ → ℂ := fun s => sol s fun y => Ff s (x y s)
  have ha : ∀ z, ContinuousAt (fun s => a s z) s₀ := fun z =>
    ((hsol _ (fun y => (hval _ _ hFf y).mono hWsub) z).continuousOn).continuousAt
      (hWo.mem_nhds hsW)
  choose Bz hBz hFzb using fun z => (hFz z).eventually_norm_le hc' hU hsU hK hKp
  obtain ⟨Bf, hBf, hFfb⟩ := hFf.eventually_norm_le hc' hU hsU hK hKp
  -- the leading coefficients
  have hlead : ∀ b, ∀ᶠ s in 𝓝 s₀, (1 / 2 : ℝ) ≤
      ‖(ef s (br b)).coeff (-((N (br b) + 1 : ℕ) : ℤ))‖ := fun b =>
    ((hefs _ _).continuousOn.continuousAt (hU.mem_nhds hsU)).norm.eventually_const_le (by
      show (1 / 2 : ℝ) < ‖(ef s₀ (br b)).coeff (-((N (br b) + 1 : ℕ) : ℤ))‖
      rw [hef₁, hf₀b b _ (by omega), if_pos rfl, norm_one]
      norm_num)
  refine ⟨Finset.univ.sup nf + Finset.univ.sup nz, Bf + ∑ z, (‖a s₀ z‖ + 1) * Bz z, 1 / 2,
    add_nonneg hBf (Finset.sum_nonneg fun z _ => mul_nonneg (by positivity) (hBz z)), by norm_num,
    ?_⟩
  filter_upwards [hWo.eventually_mem hsW, eventually_all.2 hFzb, hFfb,
    eventually_all.2 fun z => (ha z).norm.eventually_le_const (lt_add_one ‖a s₀ z‖),
    eventually_all.2 hlead] with s hsW' hFzs hFfs has hls
  obtain ⟨hsU', hsJ'⟩ := hWsub hsW'
  obtain ⟨ff, hff, hffe⟩ := (hmemf s hsU').2
  choose fm hfm hfme using fun z => (hmemz z s hsU').2
  set φ : markedFunctions (c s).insertion := ff - ∑ z, a s z • fm z
  have hφval : ∀ y, φ.1 y = Ff s y - ∑ z, a s z * Fz z s y := fun y => by
    simp only [φ, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul]
    erw [Pi.sub_apply, Finset.sum_apply]
    simp only [hff, hfm]
    rfl
  have hφc : ∀ i j, (expansionHom (c s).insertion φ i).coeff j =
      (ef s i).coeff j - ∑ z, a s z * (ez z s i).coeff j := fun i j => by
    simp only [φ, map_sub, map_sum, map_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, hffe,
      hfme]
  have hzbr : ∀ b, ∀ j < -(d : ℤ), ∀ z, a s z * (ez z s (br b)).coeff j = 0 := fun b j hj z => by
    rw [(hmemz z s hsU').1 (br b) j hj, mul_zero]
  refine ⟨φ, fun y => ?_, fun i j hj => ?_, fun b j hj => ?_, fun b => ?_, fun y hy => ?_⟩
  · refine (hφval _).trans ?_
    exact sub_eq_zero.2 (hsolve s hsW' (fun y => Ff s (x y s)) y).symm
  · have h1 := Finset.le_sup (f := nf) (Finset.mem_univ i)
    have h2 := Finset.le_sup (f := nz) (Finset.mem_univ i)
    rw [hφc, (hmemf s hsU').1 i j (by omega), zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun z _ => by rw [(hmemz z s hsU').1 i j (by omega), mul_zero]
  · have hn : nf (br b) = N (br b) + 1 := if_pos (by cases b <;> simp [br])
    have := hNd (br b)
    rw [hφc, (hmemf s hsU').1 (br b) j (by rw [hn]; exact hj), zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun z _ => hzbr b j (by simp only [br] at this; omega) z
  · have := hNd (br b)
    simp only [br] at this
    rw [hφc, Finset.sum_eq_zero fun z _ => hzbr b _ (by omega) z, sub_zero]
    exact hls b
  · refine (congrArg norm (hφval y)).trans_le ?_
    refine (norm_sub_le _ _).trans (add_le_add (hFfs y hy) (norm_sum_le_of_le _ fun z _ => ?_))
    rw [norm_mul]
    exact mul_le_mul (has z) (hFzs z y hy) (norm_nonneg _) (by positivity)

end FarTopology.ConformalBlocks.PointedCurve

end
