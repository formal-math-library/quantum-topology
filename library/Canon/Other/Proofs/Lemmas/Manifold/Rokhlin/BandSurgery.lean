import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.BandLevels
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SaddleCoordinates
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SaddleLevelTubes

/-!
# The surgery of a band of saddles

Where the feet of the saddles of a band are disjoint from a closed set of the lower level, the
upper level is the result of surgery on tubes about the feet whose closures avoid that set, the
gluing following the orbits.

## Main results

* `Canon.IsSaddleBand.isCompact_foot`: the foot of a saddle in the lower level is compact;
* `Canon.IsSaddleWidth.isOrientedSaddleChart`: a chart of a band is an oriented saddle chart;
* `Canon.IsSaddleBand.exists_surgeryGluing`.
-/

noncomputable section

open Module Set Function Filter Bundle
open scoped Manifold ContDiff Topology

namespace Canon

/-- The foot of a saddle in the lower level is compact. -/
theorem IsSaddleBand.isCompact_foot {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X] [T2Space X]
    {F : X → ℝ} {V : X → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → X → X} {κ : Type*}
    {S : κ → SaddleData F V} {lo a b hi : ℝ} (B : IsSaddleBand F V φ S lo a b hi) (i : κ) :
    IsCompact {x | F x = a ∧ Tendsto (fun t => φ t x) atTop (𝓝 (S i).point)} := by
  have h := B.gradientLike
  have hr := (S i).radius_pos
  set ρ := (S i).radius
  let c : Circle → X := fun z => (S i).embed (ρ • (z : ℂ), 0)
  have hn : ∀ z : Circle, ‖((ρ • (z : ℂ), 0) : ℂ × ℂ)‖ = ρ := fun z => by
    simp [Prod.norm_def, abs_of_pos hr, hr.le, Circle.norm_coe]
  have hnc : ∀ z, ¬ IsCriticalPoint (𝓡 4) F (c z) := fun z =>
    (S i).not_isCriticalPoint_embed h (hn z).le fun e => hr.ne' (by rw [← hn z, e, norm_zero])
  have hlim : ∀ z, Tendsto (fun t => φ t (c z)) atTop (𝓝 (S i).point) := fun z =>
    (S i).tendsto_embed h B.isFlow (le_of_eq (by simp [ρ, abs_of_pos hr, Circle.norm_coe]))
  have hd : ∀ z, (c z, a) ∈ hitDomain 4 F φ := fun z =>
    ⟨hnc z, B.descending i _ (IsSaddleBand.ne_point_of_not_isCriticalPoint (hnc z)) (hlim z)⟩
  have hc : Continuous fun z => hitPoint F φ (c z, a) := by
    have hcc : Continuous c := (S i).contMDiffOn_embed.continuousOn.comp_continuous
      (f := fun z : Circle => ((ρ • (z : ℂ), 0) : ℂ × ℂ)) (by fun_prop)
      fun z => (S i).equiv_mem_target (hn z).le
    exact (h.contMDiffOn_hitPoint B.isFlow B.contMDiff).continuousOn.comp_continuous
      (hcc.prodMk continuous_const) hd
  convert isCompact_range hc
  refine Subset.antisymm (fun x hx => ?_) ?_
  swap
  · rintro _ ⟨z, rfl⟩
    exact ⟨apply_hitPoint (hd z),
      (B.tendsto_flow_iff _ fun _ => tendsto_atTop_add_const_right atTop _ tendsto_id).2 (hlim z)⟩
  obtain ⟨hxa, hxl⟩ := hx
  have hxc : ¬ IsCriticalPoint (𝓡 4) F x := fun hp => by
    have := tendsto_nhds_unique
      (tendsto_const_nhds.congr fun t => (h.flow_eq_self B.isFlow hp t).symm) hxl
    exact (B.value_mem i).1.ne' ((congrArg F this).symm.trans hxa)
  obtain ⟨t, u, -, huS, ht⟩ := (S i).exists_embed_fst h B.isFlow hxl hr
  have hu : 0 < ‖u‖ := norm_pos_iff.2 fun e => by
    refine h.not_isCriticalPoint_flow B.isFlow hxc t ?_
    rw [ht, e, show ((0 : ℂ), (0 : ℂ)) = 0 from rfl, (S i).embed_zero]
    exact (S i).isCriticalPoint
  set z := Circle.exp u.arg
  set τ := Real.log (‖u‖ / ρ)
  have hfl : saddleFlow τ (u, 0) = (ρ • (z : ℂ), 0) := by
    rw [saddleFlow, Real.exp_neg, Real.exp_log (div_pos hu hr), inv_div]
    refine Prod.ext ?_ (smul_zero _)
    show (ρ / ‖u‖) • u = ρ • (z : ℂ)
    conv_lhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I u]
    rw [← Circle.coe_exp, ← Complex.real_smul, smul_smul, div_mul_cancel₀ _ hu.ne']
  have hcz : c z = φ (τ + t) x := by
    rw [B.isFlow.map_add, ht, (S i).flow_embed h B.isFlow
      (by simpa [Prod.norm_def] using huS) (by rw [hfl]; exact (hn z).le), hfl]
  refine ⟨z, ?_⟩
  show hitPoint F φ (c z, a) = x
  rw [hcz, h.hitPoint_flow B.isFlow B.contMDiff ⟨hxc, B.isFlow.mem_levelReach hxa⟩, ← hxa,
    h.hitPoint_self B.isFlow B.contMDiff hxc]

/-- Finitely many disjoint compact sets of a Hausdorff space lie in disjoint open sets. -/
private theorem exists_disjoint_opens {X : Type*} [TopologicalSpace X] [T2Space X] {κ : Type*}
    [Finite κ] {K : κ → Set X} (hK : ∀ i, IsCompact (K i))
    (hd : Pairwise fun i j => Disjoint (K i) (K j)) :
    ∃ O : κ → Set X, (∀ i, IsOpen (O i)) ∧ (∀ i, K i ⊆ O i) ∧
      Pairwise fun i j => Disjoint (O i) (O j) := by
  have hsep : ∀ p : {p : κ × κ // p.1 ≠ p.2}, SeparatedNhds (K p.1.1) (K p.1.2) := fun p =>
    SeparatedNhds.of_isCompact_isCompact (hK _) (hK _) (hd p.2)
  choose U U' hU hU' hKU hKU' hUU using hsep
  refine ⟨fun i => ⋂ j, ⋂ h : i ≠ j, U ⟨(i, j), h⟩ ∩ U' ⟨(j, i), h.symm⟩, fun i =>
    isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun h => (hU _).inter (hU' _),
    fun i => subset_iInter₂ fun j h => subset_inter (hKU ⟨(i, j), h⟩) (hKU' ⟨(j, i), h.symm⟩),
    fun i j h => (hUU ⟨(i, j), h⟩).mono
      ((iInter₂_subset j h).trans inter_subset_left)
      ((iInter₂_subset i h.symm).trans inter_subset_right)⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] [T2Space X] {oX : ManifoldOrientation (𝓡 4) X}
  {F : X → ℝ} {V : X → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → X → X} {ι : Type*}
  {S : ι → SaddleData F V} {lo a b hi e δ : ℝ} {O : ι → Set X}

namespace IsSaddleWidth

variable (w : IsSaddleWidth F φ S lo a hi O e δ) (B : IsSaddleBand F V φ S lo a b hi)

include w B

/-- A chart of a band is an oriented saddle chart, the coordinates at the point being oriented. -/
theorem isOrientedSaddleChart (i : ι)
    (hS : IsPositiveTangentFrame oX fun j => tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (S i).embed
      ⟨(0 : ℂ × ℂ), (![(Complex.I, 0), (1, 0), (0, 1), (0, Complex.I)] j : ℂ × ℂ)⟩) :
    IsOrientedSaddleChart oX F δ lo hi (F (S i).point) ((S i).chart φ e) := by
  set c := F (S i).point with hc
  set Q := saddleDomain δ lo hi c with hQ
  set g := (S i).chart φ e with hg
  have hv := B.value_mem i
  have hcI : c ∈ Ioo lo hi := ⟨B.lo_lt.trans hv.1, hv.2.trans B.lt_hi⟩
  have hloc : ∀ p ∈ Q, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ g p := fun p hp =>
    (S i).isLocalDiffeomorphAt_chart B.gradientLike B.isFlow B.contMDiff (w.extent i) hp
  refine
    { width_pos := w.width_pos
      value_mem := hcI
      isLocalDiffeomorphAt := hloc
      injOn := (S i).injOn_chart B.gradientLike B.isFlow B.contMDiff (w.extent i)
      height := fun p hp => (S i).apply_chart B.gradientLike (w.extent i) hp
      oriented := fun p hp => ?_ }
  have : PreconnectedSpace Q :=
    Subtype.preconnectedSpace (isPreconnected_saddleDomain hcI w.width_pos)
  have h0 : (0 : ℂ × ℂ) ∈ Q := ⟨by simpa using w.width_pos, by simpa using hcI⟩
  have hQo : IsOpen Q := isOpen_saddleDomain δ lo hi c
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ g Q := fun q hq =>
    (hloc q hq).contMDiffAt.contMDiffWithinAt
  let axes : Fin 4 → ℂ × ℂ := ![(Complex.I, 0), (1, 0), (0, 1), (0, Complex.I)]
  let D : ℂ × ℂ → (ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) := fun q =>
    differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) g q
  refine IsPositiveTangentFrame.of_path (S := Q) (b := fun q => g q.1)
    (w := fun q k => D q.1 (axes k)) (by simp) (fun k => ?_) (fun q => ?_) (s₀ := ⟨0, h0⟩) ?_
    ⟨p, hp⟩
  · have hpair : Continuous fun q : Q =>
        (⟨q.1, axes k⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ × ℂ)).symm.continuous.comp
        (continuous_subtype_val.prodMk continuous_const)
    refine ((hsm.continuousOn_tangentMapWithin (by simp) hQo.uniqueMDiffOn).comp_continuous hpair
      fun q => q.2).congr fun q => ?_
    exact tangentMapWithin_eq_tangentMap (hQo.uniqueMDiffWithinAt q.2)
      ((hloc q.1 q.2).mdifferentiableAt (by simp))
  · have hli : LinearIndependent ℝ axes := Fintype.linearIndependent_iff.2 fun c hc => by
      simp [axes, Fin.sum_univ_four, Prod.ext_iff, Complex.ext_iff] at hc
      intro k
      fin_cases k <;> simp <;> tauto
    exact hli.map' (D q.1).toLinearMap
      (LinearMap.ker_eq_bot.2 (bijective_differential (hloc q.1 q.2) (by simp)).1)
  · have hev : g =ᶠ[𝓝 (0 : ℂ × ℂ)] (S i).embed := by
      filter_upwards [hQo.mem_nhds h0,
        Metric.closedBall_mem_nhds (0 : ℂ × ℂ) (S i).radius_pos] with q hq hq'
      exact (S i).chart_eq_embed B.gradientLike B.isFlow B.contMDiff (w.extent i) hq
        (mem_closedBall_zero_iff.1 hq')
    refine (iff_of_eq (congrArg _ (funext fun k => ?_))).1 hS
    exact TotalSpace.ext hev.eq_of_nhds.symm
      (heq_of_eq (DFunLike.congr_fun hev.mfderiv_eq (axes k)).symm)

/-- The orbit of a saddle point off the axes passes through those of the other heights. -/
theorem hitPoint_saddlePoint (i : ι) (z : Circle) {v : ℂ} (hv : v ≠ 0) {s t : ℝ}
    (hs : s ∈ Ioo lo hi) (ht : t ∈ Ioo lo hi) :
    hitPoint F φ ((S i).chart φ e (saddlePoint δ (F (S i).point - s) z v), t) =
      (S i).chart φ e (saddlePoint δ (F (S i).point - t) z v) := by
  set c := F (S i).point
  obtain ⟨τ, hτ⟩ := exists_saddleFlow_saddlePoint (δ := δ) (s := c - s) (s' := c - t)
    (z := z) (.inl hv) (.inl hv)
  have h0 : saddlePoint δ (c - s) z v ≠ 0 := fun h0 => hv (squeeze_eq_zero_iff.1
    (norm_eq_zero.1 ((norm_mul_saddlePoint (δ := δ) (s := c - s) (z := z) (.inl hv)).symm.trans
      (by simp [h0]))))
  have := (w.hitPoint_chart B (saddlePoint_mem_saddleDomain w.width_pos hs (.inl hv))
    (saddlePoint_mem_saddleDomain w.width_pos ht (.inl hv)) h0 hτ).2
  rwa [show (S i).height (saddlePoint δ (c - t) z v) = t by
    have := norm_sq_sub_saddlePoint (δ := δ) (s := c - t) (z := z) (.inl hv)
    simp only [SaddleData.height]
    show c - _ + _ = t
    linarith] at this

end IsSaddleWidth

variable {N₀ N₁ : ClosedOrientedManifold 3} {κ₀ : N₀.carrier → X} {κ₁ : N₁.carrier → X}

/-- The upper level of a band of oriented saddles is the result of surgery on tubes about their
feet in the lower level, whose closures avoid a given closed set off the feet, by a gluing which
follows the orbits. -/
theorem IsSaddleBand.exists_surgeryGluing [Finite ι] (B : IsSaddleBand F V φ S lo a b hi)
    (hab : a < b)
    (hS : ∀ i, IsPositiveTangentFrame oX fun j => tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (S i).embed
      ⟨(0 : ℂ × ℂ), (![(Complex.I, 0), (1, 0), (0, 1), (0, Complex.I)] j : ℂ × ℂ)⟩)
    (h₀ : IsFlowSlice oX V N₀.orientation κ₀) (he₀ : Topology.IsEmbedding κ₀)
    (hr₀ : range κ₀ = F ⁻¹' {a}) (h₁ : IsFlowSlice oX V N₁.orientation κ₁)
    (he₁ : Topology.IsEmbedding κ₁) (hr₁ : range κ₁ = F ⁻¹' {b})
    {Z : Set N₀.carrier} (hZ : IsClosed Z)
    (hfeet : ∀ i, ∀ z ∈ Z, ¬ Tendsto (fun t => φ t (κ₀ z)) atTop (𝓝 (S i).point)) :
    ∃ (e δ : ℝ) (O : ι → Set X) (T : ι → Circle × ℂ → N₀.carrier)
      (σ : ι → Circle × ℂ → N₁.carrier) (C : N₀.carrier → N₁.carrier),
      IsSaddleWidth F φ S lo a hi O e δ ∧
      (Pairwise fun i j => Disjoint ((S i).chart φ e '' saddleDomain δ lo hi (F (S i).point))
        ((S j).chart φ e '' saddleDomain δ lo hi (F (S j).point))) ∧
      (∀ i z v, κ₀ (T i (z, v)) =
        (S i).chart φ e (saddlePoint δ (F (S i).point - a) z v)) ∧
      (∀ i u v, κ₁ (σ i (u, v)) =
        (S i).chart φ e (saddlePoint δ (b - F (S i).point) u v).swap) ∧
      saddleLimitSet φ S κ₀ atTop = (⋃ i, coreCircle (T i)) ∧
      (∀ y ∉ ⋃ i, coreCircle (T i), κ₁ (C y) = hitPoint F φ (κ₀ y, b)) ∧
      IsFramedSurgeryGluing N₀.orientation N₁.orientation T σ C ∧
      ∀ i, Disjoint (closure (range (T i))) Z := by
  have hV := B.gradientLike
  have hlev : ∀ y, F (κ₀ y) = a := fun y => hr₀.le (mem_range_self y)
  have hlev' : ∀ y, F (κ₁ y) = b := fun y => hr₁.le (mem_range_self y)
  -- the feet of the saddles and neighbourhoods of them away from the given set
  let K : Option ι → Set X := fun o => o.elim (κ₀ '' Z) fun i =>
    {x | F x = a ∧ Tendsto (fun t => φ t x) atTop (𝓝 (S i).point)}
  have hKc : ∀ o, IsCompact (K o) := by
    rintro (_ | i)
    · exact hZ.isCompact.image h₀.contMDiff.continuous
    · exact B.isCompact_foot i
  have hKZ : ∀ i, Disjoint (K (some i)) (K none) := fun i => by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨-, hxl⟩ ⟨z, hz, rfl⟩
    exact hfeet i z hz hxl
  have hKd : Pairwise fun o o' => Disjoint (K o) (K o') := by
    rintro (_ | i) (_ | j) hne
    · exact absurd rfl hne
    · exact (hKZ j).symm
    · exact hKZ i
    · exact Set.disjoint_left.2 fun x hx hx' =>
        hne (congrArg some (B.injective_point (tendsto_nhds_unique hx.2 hx'.2)))
  obtain ⟨O', hO', hKO, hOd⟩ := exists_disjoint_opens hKc hKd
  obtain ⟨e, δ, w⟩ := B.exists_isWidth (O := fun i => O' (some i)) (fun i => hO' _)
    (fun i j h => hOd (by simpa using h)) fun i x hl hx => hKO (some i) ⟨hx, hl⟩
  let c : ι → ℝ := fun i => F (S i).point
  have hg : ∀ i, IsOrientedSaddleChart oX F δ lo hi (c i) ((S i).chart φ e) := fun i =>
    w.isOrientedSaddleChart B i (hS i)
  have ha : a ∈ Ioo lo hi := ⟨B.lo_lt, hab.trans B.lt_hi⟩
  have hb : b ∈ Ioo lo hi := ⟨B.lo_lt.trans hab, B.lt_hi⟩
  choose T hTκ hTube hTran using fun i =>
    (hg i).exists_tube h₀ he₀ hr₀ B.contMDiff hV ha (B.value_mem i).1
  choose σ hσκ hσe hσl hσran using fun i =>
    (hg i).exists_newTube h₁ he₁ hr₁ hb (B.value_mem i).2
  have hdisj : Pairwise fun i j => Disjoint ((S i).chart φ e '' saddleDomain δ lo hi (c i))
      ((S j).chart φ e '' saddleDomain δ lo hi (c j)) := fun i j h =>
    w.disjoint_chart B (fun i j h => hOd (by simpa using h)) h
  have hpt : ∀ i (z : Circle) (v : ℂ) (t : ℝ), t ∈ Ioo lo hi → (v ≠ 0 ∨ t < c i) →
      saddlePoint δ (c i - t) z v ∈ saddleDomain δ lo hi (c i) := fun i z v t ht h =>
    saddlePoint_mem_saddleDomain w.width_pos ht h
  set A := saddleLimitSet φ S κ₀ atTop with hAdef
  have hA : A = ⋃ i, coreCircle (T i) := by
    ext y
    rw [hAdef, w.mem_saddleLimitSet_atTop_iff B (hlev y) hab.le, mem_iUnion]
    refine exists_congr fun i => ⟨fun ⟨u, hu, he⟩ => ?_, ?_⟩
    · obtain ⟨⟨z, v⟩, hzv⟩ := (hTran i).ge ⟨_, hu, he⟩
      refine ⟨z, ?_⟩
      subst hzv
      have := (S i).injOn_chart B.gradientLike B.isFlow B.contMDiff (w.extent i) hu
        (hpt i z v a ha (.inr (B.value_mem i).1)) (he.trans (hTκ i z v))
      have hv : v = 0 := by
        by_contra hv
        have h2 : (saddlePoint δ (c i - a) z v).2 = 0 := (congrArg Prod.snd this).symm
        have h3 := norm_mul_saddlePoint (δ := δ) (s := c i - a) (z := z) (.inl hv)
        rw [h2, norm_zero, mul_zero] at h3
        exact hv (squeeze_eq_zero_iff.1 (norm_eq_zero.1 h3.symm))
      rw [hv]
    · rintro ⟨z, rfl⟩
      refine ⟨(saddlePoint δ (c i - a) z 0).1, ?_, ?_⟩ <;>
        rw [show ((saddlePoint δ (c i - a) z 0).1, (0 : ℂ)) = saddlePoint δ (c i - a) z 0 from
          Prod.ext rfl (by simp [saddlePoint, squeeze_zero])]
      · exact hpt i z 0 a ha (.inr (B.value_mem i).1)
      · exact (hTκ i z 0).symm
  have hAo : IsOpen Aᶜ := by
    rw [hA]
    refine @IsClosed.isOpen_compl _ _ _ (isClosed_iUnion_of_finite fun i => ?_)
    exact (isCompact_range ((hTube i).isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  have hA' : saddleLimitSet φ S κ₁ atBot = ⋃ i, coreCircle (σ i) := by
    ext y
    rw [w.mem_saddleLimitSet_atBot_iff B (hlev' y) hab.le, mem_iUnion]
    have hdom : ∀ i (u : Circle) (v : ℂ),
        (saddlePoint δ (b - c i) u v).swap ∈ saddleDomain δ lo hi (c i) := fun i u v => by
      have hs : v ≠ 0 ∨ 0 < b - c i := .inr (sub_pos.2 (B.value_mem i).2)
      have h1 := norm_mul_saddlePoint (δ := δ) (z := u) hs
      have h2 := norm_sq_sub_saddlePoint (δ := δ) (z := u) hs
      refine ⟨?_, ?_⟩
      · rw [Prod.fst_swap, Prod.snd_swap, mul_comm, h1]; exact norm_squeeze_lt w.width_pos v
      · rw [Prod.fst_swap, Prod.snd_swap,
          show c i - ‖(saddlePoint δ (b - c i) u v).2‖ ^ 2 +
            ‖(saddlePoint δ (b - c i) u v).1‖ ^ 2 = b by linarith]
        exact hb
    refine exists_congr fun i => ⟨fun ⟨v', hv', he⟩ => ?_, ?_⟩
    · obtain ⟨⟨u, v⟩, huv⟩ := (hσran i).ge ⟨_, hv', he⟩
      refine ⟨u, ?_⟩
      subst huv
      have := (S i).injOn_chart B.gradientLike B.isFlow B.contMDiff (w.extent i) hv' (hdom i u v)
        (he.trans (hσκ i u v))
      have hv : v = 0 := by
        by_contra hv
        have h2 : (saddlePoint δ (b - c i) u v).2 = 0 := (congrArg Prod.fst this).symm
        have h3 := norm_mul_saddlePoint (δ := δ) (s := b - c i) (z := u) (.inl hv)
        rw [h2, norm_zero, mul_zero] at h3
        exact hv (squeeze_eq_zero_iff.1 (norm_eq_zero.1 h3.symm))
      rw [hv]
    · rintro ⟨u, rfl⟩
      have e0 : ((0 : ℂ), (saddlePoint δ (b - c i) u 0).1) = (saddlePoint δ (b - c i) u 0).swap :=
        Prod.ext (by simp [saddlePoint, squeeze_zero]) rfl
      refine ⟨(saddlePoint δ (b - c i) u 0).1, ?_, ?_⟩ <;> rw [e0]
      · exact hdom i u 0
      · exact (hσκ i u 0).symm
  obtain ⟨C, hC, hCs, hCi, hCim, hCo⟩ := B.exists_climb hab.le h₀ he₀.injective hr₀ hAo h₁ he₁
    hr₁ fun y ⟨i, _⟩ => ⟨σ i (1, 0)⟩
  rw [← hAdef, hA] at hCs hCi
  rw [hA', ← hAdef, hA] at hCim
  have hnA : ∀ y, y ∉ (⋃ i, coreCircle (T i)) → y ∉ A := fun y hy => hA ▸ hy
  refine ⟨e, δ, _, T, σ, C, w, hdisj, hTκ, hσκ, hA, fun y hy => hC y (hnA y hy),
    { link :=
        { tube := hTube
          disjoint := fun i j h => ?_
          finite := inferInstance }
      newTube_isOpenEmbedding := hσe
      newTube_isLocalDiffeomorph := hσl
      newTube_disjoint := fun i j h => ?_
      contMDiffOn := hCs
      injOn := hCi
      image_compl := hCim
      orientation := fun p hp => hCo p (hnA p fun hm => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hm
        exact hp i hi)
      gluing := fun i z v hv => ?_ }, fun i => ?_⟩
  · show Disjoint (range (T i)) (range (T j))
    rw [hTran, hTran]
    exact (hdisj h).preimage κ₀
  · refine (Disjoint.mono ?_ ?_ ((hdisj h).preimage κ₁) : Disjoint (coreCircle (σ i)) _) <;>
      · rw [← hσran]
        exact fun x ⟨u, hu⟩ => ⟨_, hu⟩
  · have hp : T i (z, v) ∉ A := by
      rw [hA, mem_iUnion]
      rintro ⟨j, u, hu⟩
      by_cases hij : j = i
      · subst hij
        exact hv (congrArg Prod.snd ((hTube j).isOpenEmbedding.injective hu)).symm
      · exact Set.disjoint_left.1 (((hdisj hij).preimage κ₀).mono (hTran j).le (hTran i).le)
          ⟨_, hu⟩ (mem_range_self (z, v))
    refine he₁.injective ((hC _ hp).trans ?_)
    show _ = κ₁ (σ i (exchangeCircles (z, v)))
    rw [hTκ, w.hitPoint_saddlePoint B i z hv ha hb, hσκ, ← neg_sub (c i) b,
      ← swap_saddlePoint w.width_pos hv, Prod.swap_swap]
  · have hsep : Disjoint (κ₀ ⁻¹' O' (some i)) (κ₀ ⁻¹' O' none) :=
      (hOd (Option.some_ne_none i)).preimage κ₀
    have hsub : range (T i) ⊆ κ₀ ⁻¹' O' (some i) := by
      rintro _ ⟨⟨z, v⟩, rfl⟩
      have hpos : (saddlePoint δ (c i - a) z v).1 ≠ 0 := fun h0 => by
        have h1 := norm_sq_sub_saddlePoint (δ := δ) (z := z) (w := v)
          (.inr (sub_pos.2 (B.value_mem i).1) : v ≠ 0 ∨ 0 < c i - a)
        rw [h0, norm_zero] at h1
        nlinarith [sub_pos.2 (B.value_mem i).1, show a < c i from (B.value_mem i).1]
      have hfoot := (w.foot i _ (hpt i z v a ha (.inr (B.value_mem i).1)) hpos).2
      rw [← hTκ, ← hlev (T i (z, v)), hV.hitPoint_self B.isFlow B.contMDiff
        fun hp => h₀.field_ne_zero _ (hV.field_eq_zero hp)] at hfoot
      exact hfoot
    have hop : IsOpen (κ₀ ⁻¹' O' none) := (hO' none).preimage h₀.contMDiff.continuous
    refine (Disjoint.mono (closure_mono hsub) ?_ (hsep.closure_left hop) :)
    exact fun z hz => hKO none ⟨z, hz, rfl⟩

end Canon

end
