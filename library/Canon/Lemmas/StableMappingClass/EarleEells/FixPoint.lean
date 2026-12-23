/-
Making a homotopy fix a neighbourhood of a point.
-/
import Canon.Lemmas.StableMappingClass.EarleEells.Absorb
import Canon.Lemmas.StableMappingClass.EarleEells.Germ
import Canon.Lemmas.StableMappingClass.EarleEells.IsotopyExtension
import Canon.Lemmas.StableMappingClass.EarleEells.MoveLift
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.CircleExp

/-!
# Homotopies fixing a point

A homotopy of loops of families of a gate surface with one sheet, both of whose ends fix a
neighbourhood of a point, is deformed relative to its ends to one fixing a neighbourhood of this
point at all times: in the universal covering the paths of germs at the point are absorbed into one
half plane, where they straighten, and the straightening extends to an ambient isotopy. This is
the contractibility of the spaces of based loops of the surface and of frames at a point.

## Main results

* `StableMappingClass.EarleEells.GateData.exists_fixing_point`.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.EarleEells

/-- The graph of a map whose differential is injective in the second variable is a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_graph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {e : E × ℂ → ℂ} {V : Set (E × ℂ)} (hV : IsOpen V)
    (he : ContDiffOn ℝ ∞ e V) {x : E × ℂ} (hx : x ∈ V)
    (hinj : Injective fun v : ℂ => fderiv ℝ e x (0, v)) :
    IsLocalDiffeomorphAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) ∞
      (fun x => (x.1, e x)) x := by
  suffices key : IsLocalDiffeomorphAt 𝓘(ℝ, E × ℂ) 𝓘(ℝ, E × ℂ) ∞ (fun x => (x.1, e x)) x by
    rw [← chartedSpaceSelf_prod, modelWithCornersSelf_prod] at key
    exact key
  have hd : ∀ y ∈ V, ContDiffAt ℝ ∞ (fun x : E × ℂ => (x.1, e x)) y := fun y hy =>
    contDiffAt_fst.prodMk (he.contDiffAt (hV.mem_nhds hy))
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hV.mem_nhds hx) fun y hy => (hd y hy).contMDiffAt) ?_
  rw [mfderiv_eq_fderiv]
  have hf : fderiv ℝ (fun x : E × ℂ => (x.1, e x)) x =
      (ContinuousLinearMap.fst ℝ E ℂ).prod (fderiv ℝ e x) :=
    (hasFDerivAt_fst.prodMk
      ((he.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [hf]
  have hi : Injective ((ContinuousLinearMap.fst ℝ E ℂ).prod (fderiv ℝ e x)) := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨a, v⟩ h => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain rfl : a = 0 := h1
    refine Prod.ext rfl (hinj ?_)
    change fderiv ℝ e x (0, v) = fderiv ℝ e x (0, 0)
    rw [show ((0 : E), (0 : ℂ)) = 0 from rfl, map_zero]
    exact h2
  exact ⟨hi, (LinearMap.injective_iff_surjective
    (f := ((ContinuousLinearMap.fst ℝ E ℂ).prod (fderiv ℝ e x)).toLinearMap)).1 hi⟩

namespace GateData

variable {D : GateData}

/-- The points where a map is a local diffeomorphism form an open set. -/
theorem isOpen_isLocalDiffeomorphAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G G' : Type*} [TopologicalSpace G]
    [TopologicalSpace G'] {I : ModelWithCorners ℝ E G} {J : ModelWithCorners ℝ F G'}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace G M] [ChartedSpace G' N]
    (f : M → N) : IsOpen {x | IsLocalDiffeomorphAt I J ∞ f x} := by
  refine isOpen_iff_mem_nhds.2 fun x ⟨Φ, hx, hΦ⟩ => ?_
  exact mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, hΦ⟩

variable [Subsingleton D.Sheet] [Countable D.Gate] {Q : Type*} [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [Nontrivial Q]

/-- A homotopy of loops whose ends fix a neighbourhood of a point is deformed, relative to its
ends, to one which fixes a neighbourhood of the point at all times. -/
theorem exists_fixing_point (e : D.Gate) {x₀ : ℝ} (hx₀ : x₀ ∈ D.interval e)
    (H : Move 𝓘(ℝ, ℂ) (ℝ × Q) D.Point) {R : ℝ}
    (hR : ∀ t q x, R ≤ ‖q‖ → H.toFun ((t, q), x) = x)
    (hend : ∃ W ∈ 𝓝 (D.linePoint e x₀), ∀ q, ∀ x ∈ W,
      H.toFun ((0, q), x) = x ∧ H.toFun ((1, q), x) = x) :
    ∃ K : Move 𝓘(ℝ, ℂ) (ℝ × Q) D.Point,
      (∀ q x, K.toFun ((0, q), x) = H.toFun ((0, q), x)) ∧
      (∀ q x, K.toFun ((1, q), x) = H.toFun ((1, q), x)) ∧
      (∀ t q x, R ≤ ‖q‖ → K.toFun ((t, q), x) = x) ∧
      ∃ W, IsOpen W ∧ D.linePoint e x₀ ∈ W ∧ ∀ w, ∀ x ∈ W, K.toFun (w, x) = x := by
  obtain ⟨W, hW, hWH⟩ := hend
  set τ := Real.smoothTransition
  obtain ⟨qb, hqb⟩ := NormedSpace.exists_lt_norm ℝ Q R
  have : LocallyCompactSpace D.Point := ChartedSpace.locallyCompactSpace ℂ _
  -- the universal covering, with the half plane as root piece
  have hR0 : ∀ g ∈ (∅ : Set D.Gate), D.mate g ∈ (∅ : Set D.Gate) := fun g hg => hg.elim
  let D₀ : GateData :=
    { Sheet := D.Sheet
      Gate := Empty
      sheet := nofun
      lo := nofun
      hi := nofun
      mate := nofun
      lo_lt_hi := nofun
      mate_mate := nofun
      mate_ne := nofun
      length_mate := nofun
      disjoint := nofun }
  let F : Hom D₀ D := ⟨id, nofun, nofun, nofun, nofun, nofun⟩
  have : Subsingleton D₀.Sheet := ‹Subsingleton D.Sheet›
  have : Nonempty D₀.Sheet := ⟨D.sheet e⟩
  have hF : ∀ g, F.onGate g ∈ (∅ : Set D.Gate) := nofun
  let Y := D.tree ∅ hR0
  let π := D.treeProj ∅ hR0 (D.sheet e)
  let ι := F.toTree hR0 hF
  let root := D.treeRoot ∅ hR0
  have hcov := π.isCoveringMap_toFun (D.isCovering_treeProj ∅ hR0 (D.sheet e))
  have : LocallyCompactSpace Y.Point := ChartedSpace.locallyCompactSpace ℂ _
  -- the point and its lift
  let gY : ℂ → Y.Point := fun z => Y.gateMap (root, e) ((x₀ : ℂ) + z)
  let g : ℂ → D.Point := fun z => D.gateMap e ((x₀ : ℂ) + z)
  have hg0 : g 0 = D.linePoint e x₀ := by
    change D.gateMap e _ = _
    rw [add_zero, D.gateMap_of_zero (by simp), Complex.ofReal_re]
  obtain ⟨r, hr, hrI, hrW⟩ : ∃ r > 0, (∀ z ∈ Metric.ball (0 : ℂ) r,
      ((x₀ : ℂ) + z).re ∈ D.interval e) ∧ ∀ z ∈ Metric.ball (0 : ℂ) r, g z ∈ W := by
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ((x₀ : ℂ) + z).re ∈ D.interval e :=
      ((Complex.continuous_re.comp (continuous_const.add continuous_id)).continuousAt
        (x := (0 : ℂ))).eventually (isOpen_Ioo.mem_nhds (by simpa [interval] using hx₀))
    have h2 : ContinuousAt g 0 :=
      ((D.continuousOn_param (Sum.inr e)).continuousAt ((D.isOpen_dom (Sum.inr e)).mem_nhds
        (show ((x₀ : ℂ) + 0).re ∈ D.interval e by simpa [interval] using hx₀))).comp
        (continuous_const.add continuous_id).continuousAt
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1
      (h1.and (h2.eventually (by rw [hg0]; exact hW)))
    exact ⟨r, hr, fun z hz => (h z hz).1, fun z hz => (h z hz).2⟩
  have hπg : ∀ z ∈ Metric.ball (0 : ℂ) r, π.toFun (gY z) = g z := fun z hz =>
    π.toFun_param (i := Sum.inr (root, e)) (hrI z hz)
  have hgYs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ gY (Metric.ball 0 r) :=
    (Y.contMDiffOn_param (Sum.inr (root, e))).comp
      (contDiff_const.add contDiff_id).contMDiff.contMDiffOn fun z hz => hrI z hz
  -- the lifted paths
  obtain ⟨κ, hκ⟩ : ∃ κ : Move 𝓘(ℝ, ℂ) (ℝ × Q) D.Point,
      ∀ s q x, κ.toFun ((s, q), x) = H.toFun ((s, q), H.invFun ((0, q), x)) :=
    ⟨H.mul (H.comap (fun w : ℝ × Q => (0, w.2)) (contDiff_const.prodMk contDiff_snd)).symm,
      fun _ _ _ => rfl⟩
  have hκ0 : ∀ q x, κ.toFun ((0, q), x) = x := fun q x => by rw [hκ, H.right_inv]
  have hκW : ∀ s q, ∀ x ∈ W, κ.toFun ((s, q), x) = H.toFun ((s, q), x) := fun s q x hx => by
    have hi : H.invFun ((0, q), x) = x := by
      conv_lhs => rw [← (hWH q x hx).1, H.left_inv]
    rw [hκ, hi]
  have hκR : ∀ s q x, R ≤ ‖q‖ → κ.toFun ((s, q), x) = x := fun s q x hq => by
    have hi : H.invFun ((0, q), x) = x := by
      conv_lhs => rw [← hR 0 q x hq, H.left_inv]
    rw [hκ, hi, hR s q x hq]
  obtain ⟨L, L', hL, hL', hL'L, hLL', hLπ, hL0, hLrest⟩ :=
    κ.exists_lift hcov π.isLocalDiffeomorph_toFun hκ0
  have hLR : ∀ u q y, R ≤ ‖q‖ → L ((u, q), y) = y := fun u q y hq =>
    hLrest q y (fun s => hκR s q _ hq) u
  let ℓ : (ℝ × Q) × ℂ → Y.Point := fun a => L ((τ a.1.1, a.1.2), gY a.2)
  set T : Set (ℝ × Q) := {w | w.1 ≤ 0 ∨ 1 ≤ w.1 ∨ R ≤ ‖w.2‖}
  have hℓT : ∀ w ∈ T, ∀ z ∈ Metric.ball (0 : ℂ) r, ℓ (w, z) = gY z := by
    rintro ⟨s, q⟩ hw z hz
    change L ((τ s, q), gY z) = gY z
    rcases hw with hs | hs | hq
    · rw [show τ s = 0 from Real.smoothTransition.zero_of_nonpos hs, hL0 0 q _ le_rfl]
    · rw [show τ s = 1 from Real.smoothTransition.one_of_one_le hs]
      refine congrFun (hcov.eq_of_comp_eq (g₁ := fun q => L ((1, q), gY z))
        (g₂ := fun _ => gY z)
        (hL.continuous.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const))
        continuous_const (funext fun q => ?_) qb (hLR 1 qb _ hqb.le)) q
      change π.toFun (L ((1, q), gY z)) = π.toFun (gY z)
      rw [hLπ, hπg z hz, Real.smoothTransition.one, hκW _ _ _ (hrW z hz),
        (hWH q _ (hrW z hz)).2]
    · exact hLR _ q _ hq
  -- absorption into the root sheet
  set r' := r / 2
  have hr' : 0 < r' := by positivity
  have hball : Metric.closedBall (0 : ℂ) r' ⊆ Metric.ball 0 r :=
    Metric.closedBall_subset_ball (by simp only [r']; linarith)
  set S := ℓ '' ((Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Q) (max R 0)) ×ˢ
    Metric.closedBall (0 : ℂ) r')
  have hℓs : ContMDiffOn (𝓘(ℝ, ℝ × Q).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ ℓ
      (univ ×ˢ Metric.ball (0 : ℂ) r) :=
    hL.comp_contMDiffOn
      (((((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff).comp
        contMDiff_fst).contMDiffOn.prodMk (hgYs.comp contMDiff_snd.contMDiffOn fun a ha => ha.2))
  have hS : IsCompact S := ((isCompact_Icc.prod (isCompact_closedBall _ _)).prod
    (isCompact_closedBall _ _)).image_of_continuousOn
      (hℓs.continuousOn.mono fun a ha => ⟨trivial, hball ha.2⟩)
  obtain ⟨Pv, -, -, -, -, hPS⟩ := exists_absorb (P := ℝ) (F := F) (hF := hF) (hR := hR0)
    (empty_subset _) nofun hS isCompact_empty (empty_subset _)
  have hroot : ∀ w, ∀ z ∈ Metric.closedBall (0 : ℂ) r',
      Pv.toFun (0, ℓ (w, z)) ∈ (Y.chart (Sum.inl root)).source := by
    intro w z hz
    have hmem : ℓ (w, z) ∈ S := by
      by_cases hw : w.1 ∈ Icc (0 : ℝ) 1 ∧ ‖w.2‖ ≤ max R 0
      · exact ⟨(w, z), ⟨⟨hw.1, mem_closedBall_zero_iff.2 hw.2⟩, hz⟩, rfl⟩
      have hwT : w ∈ T := by
        rw [not_and_or, mem_Icc, not_and_or, not_le, not_le, not_le] at hw
        rcases hw with (h | h) | h
        · exact Or.inl h.le
        · exact Or.inr (Or.inl h.le)
        · exact Or.inr (Or.inr ((le_max_left _ _).trans h.le))
      rw [hℓT w hwT z (hball hz), ← hℓT (0, 0) (Or.inl le_rfl) z (hball hz)]
      exact ⟨((0, 0), z), ⟨⟨⟨le_rfl, zero_le_one⟩, mem_closedBall_zero_iff.2 (by simp)⟩, hz⟩, rfl⟩
    obtain ⟨y, hy⟩ := hPS 0 _ hmem
    rcases D₀.exists_rep y with ⟨j, u, hu, rfl⟩ | ⟨a, -⟩
    · rw [ι.toFun_sheetPoint hu] at hy
      exact ⟨u, hu, hy⟩
    · exact a.elim
  -- germs in the half plane
  let h : (ℝ × Q) × ℂ → ℂ := fun a => Y.chart (Sum.inl root) (Pv.toFun (0, ℓ a))
  let g₁ : ℂ → ℂ := fun z => Y.chart (Sum.inl root) (Pv.toFun (0, gY z))
  have hPvs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun y : Y.Point => Pv.toFun ((0 : ℝ), y) :=
    Pv.contMDiff_toFun.comp (contMDiff_const.prodMk contMDiff_id)
  have hQvs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun y : Y.Point => Pv.invFun ((0 : ℝ), y) :=
    Pv.contMDiff_invFun.comp (contMDiff_const.prodMk contMDiff_id)
  have hchart : ∀ i : Y.Sheet ⊕ Y.Gate,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Y.chart i) (Y.chart i).source := fun i =>
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (Y.chart_mem_atlas i))
  have hhs : ContDiffOn ℝ ∞ h (univ ×ˢ Metric.ball 0 r') := by
    have h1 := (hchart (Sum.inl root)).comp (hPvs.comp_contMDiffOn
      (hℓs.mono (prod_mono_right (Metric.ball_subset_closedBall.trans hball))))
      fun a ha => hroot a.1 a.2 (Metric.ball_subset_closedBall ha.2)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
    exact contMDiffOn_iff_contDiffOn.1 h1
  have hgs : ContDiffOn ℝ ∞ g₁ (Metric.ball 0 r') := by
    refine (hhs.comp ((contDiff_const (c := (0 : ℝ × Q))).prodMk contDiff_id).contDiffOn
      (fun z hz => mk_mem_prod (mem_univ _) hz)).congr fun z hz => ?_
    change g₁ z = h (0, z)
    simp only [h, g₁, hℓT 0 (Or.inl le_rfl) z (hball (Metric.ball_subset_closedBall hz))]
  have h0r : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) r' := Metric.mem_closedBall_self hr'.le
  have hpos : ∀ w, 0 < (h (w, 0)).im := fun w =>
    (Y.chart (Sum.inl root)).map_source (hroot w 0 h0r)
  have hgpos : 0 < (g₁ 0).im := by
    have := hpos 0
    simpa only [h, hℓT 0 (Or.inl le_rfl) 0 (hball h0r)] using this
  have hinj : ∀ w, Injective fun v : ℂ => fderiv ℝ h (w, 0) (0, v) := by
    intro w
    let B : ℂ → ℂ := fun u => Y.chart (Sum.inr (root, e))
      (L' ((τ w.1, w.2), Pv.invFun (0, Y.param (Sum.inl root) u))) - x₀
    have hBh : ∀ z ∈ Metric.ball (0 : ℂ) r', B (h (w, z)) = z := by
      intro z hz
      have hz' := Metric.ball_subset_closedBall hz
      change Y.chart (Sum.inr (root, e)) (L' ((τ w.1, w.2),
        Pv.invFun (0, Y.param (Sum.inl root) (h (w, z))))) - x₀ = z
      rw [Y.param_chart (hroot w z hz'), Pv.left_inv, hL'L]
      change Y.chart (Sum.inr (root, e)) (Y.param (Sum.inr (root, e)) ((x₀ : ℂ) + z)) - x₀ = z
      rw [Y.chart_param (show (x₀ : ℂ) + z ∈ Y.dom (Sum.inr (root, e)) from hrI z (hball hz'))]
      ring
    have hB : DifferentiableAt ℝ B (h (w, 0)) := by
      refine DifferentiableAt.sub_const ?_ _
      have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun u => Y.chart (Sum.inr (root, e))
          (L' ((τ w.1, w.2), Pv.invFun (0, Y.param (Sum.inl root) u)))) (h (w, 0)) := by
        refine ContMDiffAt.comp _ ((hchart _).contMDiffAt
          ((Y.chart _).open_source.mem_nhds ?_)) ?_
        · rw [Y.param_chart (hroot w 0 h0r), Pv.left_inv, hL'L]
          exact ⟨_, hrI 0 (Metric.mem_ball_self hr), rfl⟩
        · exact (hL'.comp (contMDiff_const.prodMk hQvs)).contMDiffAt.comp _
            ((Y.contMDiffOn_param (Sum.inl root)).contMDiffAt
              ((Y.isOpen_dom (Sum.inl root)).mem_nhds (hpos w)))
      exact (contMDiffAt_iff_contDiffAt.1 h1).differentiableAt (by simp)
    have hc := hB.hasFDerivAt.comp (0 : ℂ) (((hhs.contDiffAt
      ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds
        (mk_mem_prod (mem_univ w) (Metric.mem_ball_self hr')))).differentiableAt
        (by simp)).hasFDerivAt.comp (0 : ℂ) (hasFDerivAt_prodMk_right w 0))
    have hid : HasFDerivAt (B ∘ h ∘ fun z => (w, z)) (ContinuousLinearMap.id ℝ ℂ) 0 :=
      (hasFDerivAt_id (0 : ℂ)).congr_of_eventuallyEq
        (eventually_of_mem (Metric.ball_mem_nhds 0 hr') hBh)
    intro v v' hv
    have h1 := ContinuousLinearMap.ext_iff.1 (hc.unique hid)
    rw [← show _ = v from h1 v, ← show _ = v' from h1 v']
    exact congrArg (fun t => fderiv ℝ B (h (w, 0)) t) hv
  have hT : IsPreconnected T := by
    refine isPreconnected_of_forall (0, 0) fun w hw => ?_
    set A₀ : Set (ℝ × Q) := Iic 0 ×ˢ univ
    set A₁ : Set (ℝ × Q) := Ici 1 ×ˢ univ
    have hA₀ : IsPreconnected A₀ := isPreconnected_Iic.prod isPreconnected_univ
    have hline : ∀ q : Q, R ≤ ‖q‖ → IsPreconnected (A₀ ∪ univ ×ˢ {q}) := fun q _ =>
      hA₀.union (0, q) ⟨le_refl (0 : ℝ), trivial⟩ ⟨trivial, rfl⟩
        (isPreconnected_univ.prod isPreconnected_singleton)
    have hsub : ∀ q : Q, R ≤ ‖q‖ → A₀ ∪ univ ×ˢ {q} ⊆ T := by
      rintro q hq v (hv | ⟨-, rfl⟩)
      · exact Or.inl hv.1
      · exact Or.inr (Or.inr hq)
    rcases hw with hs | hs | hq
    · exact ⟨A₀, fun v hv => Or.inl hv.1, ⟨le_refl (0 : ℝ), trivial⟩, ⟨hs, trivial⟩, hA₀⟩
    · refine ⟨A₀ ∪ univ ×ˢ {qb} ∪ A₁, union_subset (hsub qb hqb.le) fun v hv =>
        Or.inr (Or.inl hv.1), Or.inl (Or.inl ⟨le_refl (0 : ℝ), trivial⟩), Or.inr ⟨hs, trivial⟩,
        (hline qb hqb.le).union ((1 : ℝ), qb) (Or.inr ⟨trivial, rfl⟩) ⟨le_refl (1 : ℝ), trivial⟩
          (isPreconnected_Ici.prod isPreconnected_univ)⟩
    · exact ⟨A₀ ∪ univ ×ˢ {w.2}, hsub _ hq, Or.inl ⟨le_refl (0 : ℝ), trivial⟩,
        Or.inr ⟨trivial, rfl⟩, hline _ hq⟩
  obtain ⟨ε, hεs, hε0, hε1, hεT, hεpos, hεinj⟩ := exists_germ_path hr' hhs hgs hpos hgpos hinj hT
    (a₀ := (0, 0)) (Or.inl le_rfl) fun w hw z hz => by
      simp only [h, g₁, hℓT w hw z (hball (Metric.ball_subset_closedBall hz))]
  -- the isotopy in the surface
  let Φ : ℂ → D.Point := fun u => π.toFun (Pv.invFun (0, Y.param (Sum.inl root) u))
  have hΦ : ∀ u : ℂ, 0 < u.im → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ u := by
    intro u hu
    let Pd : Y.Point ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y.Point :=
      { toFun := fun y => Pv.invFun (0, y)
        invFun := fun y => Pv.toFun (0, y)
        left_inv := fun y => Pv.right_inv 0 y
        right_inv := fun y => Pv.left_inv 0 y
        contMDiff_toFun := hQvs
        contMDiff_invFun := hPvs }
    exact IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
      (Y.isLocalDiffeomorphAt_param (i := Sum.inl root) hu) (Pd.isLocalDiffeomorph _))
      (π.isLocalDiffeomorph_toFun _)
  let eD : (ℝ × (ℝ × Q)) × ℂ → D.Point := fun a => Φ (ε a)
  set U₀ : Set ((ℝ × (ℝ × Q)) × ℂ) :=
    (univ ×ˢ Metric.ball (0 : ℂ) r') ∩ ε ⁻¹' {u | 0 < u.im}
  have hU₀ : IsOpen U₀ := hεs.continuousOn.isOpen_inter_preimage
    (isOpen_univ.prod Metric.isOpen_ball) (isOpen_lt continuous_const Complex.continuous_im)
  have hU₀0 : ∀ a, (a, (0 : ℂ)) ∈ U₀ := fun a => ⟨⟨trivial, Metric.mem_ball_self hr'⟩, hεpos a⟩
  have heDs : ContMDiffOn (𝓘(ℝ, ℝ × (ℝ × Q)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ eD U₀ := by
    intro a ha
    refine ((hΦ _ ha.2).contMDiffAt.comp a ?_).contMDiffWithinAt
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt]
    exact hεs.contDiffAt ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds ha.1)
  set G : (ℝ × (ℝ × Q)) × ℂ → (ℝ × (ℝ × Q)) × D.Point := fun a => (a.1, eD a)
  have hGd : ∀ a, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × (ℝ × Q)).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, ℝ × (ℝ × Q)).prod 𝓘(ℝ, ℂ)) ∞ G (a, 0) := fun a =>
    IsLocalDiffeomorphAt.comp _ _
      (isLocalDiffeomorphAt_graph (isOpen_univ.prod Metric.isOpen_ball) hεs
        ⟨trivial, Metric.mem_ball_self hr'⟩ (hεinj a))
      (((Diffeomorph.refl 𝓘(ℝ, ℝ × (ℝ × Q)) (ℝ × (ℝ × Q)) ∞).isLocalDiffeomorph a).prodMap
        (hΦ _ (hεpos a)))
  set a₀ := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Q) (max R 0))
  have ha₀ : IsCompact a₀ :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hinjC : InjOn G (a₀ ×ˢ {(0 : ℂ)}) := by
    rintro ⟨a, z⟩ ⟨-, hz⟩ ⟨b, z'⟩ ⟨-, hz'⟩ h
    obtain rfl : a = b := congrArg Prod.fst h
    exact Prod.ext rfl (hz.trans hz'.symm)
  obtain ⟨t, ht, hinjt⟩ := hinjC.exists_mem_nhdsSet (ha₀.prod isCompact_singleton)
    (fun x hx => by
      obtain ⟨x, z⟩ := x
      obtain rfl : z = 0 := hx.2
      exact (hGd x).contMDiffAt.continuousAt)
    (fun x hx => by
      obtain ⟨x, z⟩ := x
      obtain rfl : z = 0 := hx.2
      obtain ⟨Ψ, hx', hΨ⟩ := hGd x
      refine ⟨Ψ.source, Ψ.open_source.mem_nhds hx', fun a ha b hb h => ?_⟩
      rw [hΨ ha, hΨ hb] at h
      exact Ψ.toPartialEquiv.injOn ha hb h)
  set U := interior t ∩ U₀ ∩ {x | IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × (ℝ × Q)).prod 𝓘(ℝ, ℂ))
    (𝓘(ℝ, ℝ × (ℝ × Q)).prod 𝓘(ℝ, ℂ)) ∞ G x}
  have hU : IsOpen U := (isOpen_interior.inter hU₀).inter (isOpen_isLocalDiffeomorphAt G)
  have hC₀U : a₀ ×ˢ {(0 : ℂ)} ⊆ U := by
    rintro ⟨a, z⟩ ha
    obtain rfl : z = 0 := ha.2
    exact ⟨⟨subset_interior_iff_mem_nhdsSet.2 ht ha, hU₀0 a⟩, hGd a⟩
  obtain ⟨u, v, -, hv, hau, hv0, huv⟩ :=
    generalized_tube_lemma ha₀ isCompact_singleton hU hC₀U
  obtain ⟨r₁, hr₁, hr₁v⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  set C := a₀ ×ˢ Metric.closedBall (0 : ℂ) (r₁ / 2)
  have hCU : C ⊆ U := fun x hx =>
    huv ⟨hau hx.1, hr₁v (Metric.closedBall_subset_ball (by linarith) hx.2)⟩
  obtain ⟨Ξ, -, hΞC, hΞrest⟩ := exists_move_extending hU (heDs.mono fun x hx => hx.1.2)
    (hinjt.mono fun x hx => interior_subset hx.1.1) (fun x hx => hx.2)
    (ha₀.prod (isCompact_closedBall _ _)) hCU
  -- endpoints of the isotopy
  have hU_r : ∀ x ∈ U, x.2 ∈ Metric.ball (0 : ℂ) r' := fun x hx => hx.1.2.1.2
  have hstart : ∀ w : ℝ × Q, ∀ z ∈ Metric.ball (0 : ℂ) r',
      eD ((0, w), z) = H.toFun ((τ (τ w.1), w.2), g z) := by
    intro w z hz
    have hz' := hball (Metric.ball_subset_closedBall hz)
    change π.toFun (Pv.invFun (0, Y.param (Sum.inl root) (ε ((0, w), z)))) = _
    rw [hε0 0 w z le_rfl, Y.param_chart (hroot w z (Metric.ball_subset_closedBall hz)),
      Pv.left_inv]
    change π.toFun (L ((τ w.1, w.2), gY z)) = _
    rw [hLπ, hπg z hz', hκW _ _ _ (hrW z hz')]
  have hfinal : ∀ s, ∀ w : ℝ × Q, ∀ z ∈ Metric.ball (0 : ℂ) r', (1 ≤ s ∨ w ∈ T) →
      eD ((s, w), z) = g z := by
    intro s w z hz hsw
    have hz' := Metric.ball_subset_closedBall hz
    have hε : ε ((s, w), z) = g₁ z :=
      hsw.elim (hε1 s w z) (hεT s w z hz)
    have hmem : Pv.toFun (0, gY z) ∈ (Y.chart (Sum.inl root)).source := by
      rw [← hℓT (0, 0) (Or.inl le_rfl) z (hball hz')]
      exact hroot _ z hz'
    change π.toFun (Pv.invFun (0, Y.param (Sum.inl root) (ε ((s, w), z)))) = g z
    rw [hε, Y.param_chart hmem, Pv.left_inv, hπg z (hball hz')]
  have hΞT : ∀ w ∈ T, ∀ s y, Ξ.toFun ((s, w), y) = y := fun w hw s y =>
    hΞrest w y (fun s' z hz _ => Eventually.of_forall fun s'' => by
      rw [hfinal s'' w z (hU_r _ hz) (Or.inr hw), hfinal s' w z (hU_r _ hz) (Or.inr hw)]) s
  -- the new homotopy
  let ρ : ℝ × Q → ℝ × Q := fun w => (τ (τ w.1), w.2)
  have hρ : ContDiff ℝ ∞ ρ :=
    ((Real.smoothTransition.contDiff.comp Real.smoothTransition.contDiff).comp
      contDiff_fst).prodMk contDiff_snd
  refine ⟨(Ξ.comap (fun w : ℝ × Q => ((1 : ℝ), w)) (contDiff_const.prodMk contDiff_id)).mul
    (H.comap ρ hρ), fun q x => ?_, fun q x => ?_, fun t q x hq => ?_,
    g '' (Metric.ball 0 (min (r₁ / 2) r')), ?_, ?_, ?_⟩
  · change Ξ.toFun ((1, (0, q)), H.toFun ((τ (τ 0), q), x)) = _
    rw [hΞT _ (Or.inl le_rfl)]
    simp only [τ, Real.smoothTransition.zero]
  · change Ξ.toFun ((1, (1, q)), H.toFun ((τ (τ 1), q), x)) = _
    rw [hΞT _ (Or.inr (Or.inl le_rfl))]
    simp only [τ, Real.smoothTransition.one]
  · change Ξ.toFun ((1, (t, q)), H.toFun ((τ (τ t), q), x)) = x
    rw [hR _ q x hq, hΞT _ (Or.inr (Or.inr hq))]
  · have hopen := D.isOpen_param_image (Sum.inr e)
      ((Homeomorph.addLeft (x₀ : ℂ)).isOpenMap _
        (Metric.isOpen_ball (x := (0 : ℂ)) (ε := min (r₁ / 2) r')))
      (by
        rintro _ ⟨z, hz, rfl⟩
        exact hrI z (hball (Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (min_le_right _ _) hz))))
    rw [image_image] at hopen
    exact hopen
  · exact ⟨0, Metric.mem_ball_self (lt_min (by linarith) hr'), hg0⟩
  · rintro ⟨s, q⟩ _ ⟨z, hz, rfl⟩
    have hz₁ : z ∈ Metric.closedBall (0 : ℂ) (r₁ / 2) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hz)
    have hz₂ : z ∈ Metric.ball (0 : ℂ) r' := Metric.ball_subset_ball (min_le_right _ _) hz
    change Ξ.toFun ((1, (s, q)), H.toFun ((τ (τ s), q), g z)) = g z
    rw [← hstart (s, q) z hz₂]
    by_cases hw : s ∈ Icc (0 : ℝ) 1 ∧ ‖q‖ ≤ max R 0
    · rw [hΞC (s, q) z (fun u hu => ⟨⟨hu, hw.1, mem_closedBall_zero_iff.2 hw.2⟩, hz₁⟩) 1,
        Real.smoothTransition.one, hfinal 1 (s, q) z hz₂ (Or.inl le_rfl)]
    have hwT : ((s, q) : ℝ × Q) ∈ T := by
      rw [not_and_or, mem_Icc, not_and_or, not_le, not_le, not_le] at hw
      rcases hw with (h | h) | h
      · exact Or.inl h.le
      · exact Or.inr (Or.inl h.le)
      · exact Or.inr (Or.inr ((le_max_left _ _).trans h.le))
    rw [hΞT _ hwT, hfinal 0 (s, q) z hz₂ (Or.inr hwT)]

end GateData

end StableMappingClass.EarleEells
