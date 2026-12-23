/-
The signs of the transitions between positive tubes of a Seifert fibration.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.Manifold3.SeifertFibred.Index
import Canon.Lemmas.Manifold3.SeifertFibred.PositiveMap
import Canon.Lemmas.Manifold3.SeifertFibred.RoundTubes
import Canon.Lemmas.Manifold3.SeifertFibred.TubeExtension
import Canon.Lemmas.Topology.CircleWindingComp
import Canon.Lemmas.Topology.LocalDegreeFibred
import Canon.Lemmas.Topology.LocalSignComp
import Canon.Lemmas.Topology.PlanarSignConstant

/-!
# Transitions between positive tubes

Two tubes of a Seifert fibration that are positive for one orientation differ over the space of
fibres and along the fibres by changes of one sign: both keep or both reverse orientation.  So
the multiplicity of the core and the winding of the circle coordinate of a section around it do
not depend on the tube.

* `Manifold3.SeifertFibration.IsTube.sign_transition`: the signs for tubes of type `(0, 1)`.
* `Manifold3.SeifertFibration.IsTubeChart.multiplicity_eq`,
  `Manifold3.SeifertFibration.IsTubeChart.winding_eq`: tubes over charts centred at one point.
* `Manifold3.SeifertFibration.HasIndex.unique`: the index of a section is unique.
-/

open Set Filter Topology Metric
open Function (Injective comp_apply comp_def)
open scoped Manifold ComplexConjugate

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M} {p p' : ℤ} {q q' : ℕ}
  {φ φ' : ℂ × Circle → M} {j j' : ℂ → Quotient S.fibres}

/-- Two tubes over charts centred at one point differ, near the centre, by a change `G` of the
plane and a change `T` of the solid torus over it. -/
theorem SeifertFibration.IsTubeChart.exists_change (h : S.IsTubeChart p q φ j)
    (h' : S.IsTubeChart p' q' φ' j') (h0 : j 0 = j' 0) :
    ∃ (W : Set ℂ) (G : ℂ → ℂ) (T : ℂ × Circle → ℂ × Circle), IsOpen W ∧ (0 : ℂ) ∈ W ∧
      ContinuousOn G W ∧ InjOn G W ∧ G 0 = 0 ∧ (∀ v ∈ W, j' (G v) = j v) ∧
      ContinuousOn T (tubeProj p q ⁻¹' W) ∧ InjOn T (tubeProj p q ⁻¹' W) ∧
      ∀ a ∈ tubeProj p q ⁻¹' W, φ' (T a) = φ a ∧ tubeProj p' q' (T a) = G (tubeProj p q a) := by
  let e := h'.isOpenEmbedding.toOpenPartialHomeomorph j'
  let e' := h'.isTube.isOpenEmbedding.toOpenPartialHomeomorph φ'
  set W : Set ℂ := j ⁻¹' range j' with hW
  have hWo : IsOpen W := h'.isOpenEmbedding.isOpen_range.preimage h.isOpenEmbedding.continuous
  have hW0 : (0 : ℂ) ∈ W := ⟨0, h0.symm⟩
  let G : ℂ → ℂ := fun v => e.symm (j v)
  have hG : ∀ v ∈ W, j' (G v) = j v := fun v hv => by
    obtain ⟨w, hw⟩ := hv
    simp only [G, ← hw, e, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  have hGc : ContinuousOn G W :=
    e.continuousOn_symm.comp h.isOpenEmbedding.continuous.continuousOn fun v hv => by
      simpa [e, W] using hv
  have hGi : InjOn G W := fun v hv v' hv' hvv => h.isOpenEmbedding.injective (by
    rw [← hG v hv, hvv, hG v' hv'])
  have hG0 : G 0 = 0 := h'.isOpenEmbedding.injective (by rw [hG 0 hW0, h0])
  let T : ℂ × Circle → ℂ × Circle := fun a => e'.symm (φ a)
  set A : Set (ℂ × Circle) := tubeProj p q ⁻¹' W with hA
  have hT : ∀ a ∈ A, φ' (T a) = φ a ∧ tubeProj p' q' (T a) = G (tubeProj p q a) := fun a ha => by
    obtain ⟨b, hb, hb'⟩ := h'.exists_eq (x := φ a) (v := G (tubeProj p q a))
      (by rw [hG _ ha, h.fibreMk_eq])
    have : T a = b := by
      simp only [T, ← hb, e', IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    rw [this]
    exact ⟨hb, hb'⟩
  have hTc : ContinuousOn T A :=
    e'.continuousOn_symm.comp h.isTube.isOpenEmbedding.continuous.continuousOn fun a ha => by
      simpa [e'] using (⟨T a, (hT a ha).1⟩ : φ a ∈ range φ')
  have hTi : InjOn T A := fun a ha a' ha' haa => h.isTube.isOpenEmbedding.injective (by
    rw [← (hT a ha).1, haa, (hT a' ha').1])
  exact ⟨W, G, T, hWo, hW0, hGc, hGi, hG0, hG, hTc, hTi, hT⟩

/-- A change of tubes carries the core and a neighbouring fibre by circle maps `g₀` and `g` of one
degree, and the multiplicities agree. -/
theorem SeifertFibration.IsTubeChart.exists_fibre_change (h : S.IsTubeChart p q φ j)
    (h' : S.IsTubeChart p' q' φ' j') {W : Set ℂ} {G : ℂ → ℂ} {T : ℂ × Circle → ℂ × Circle}
    (hW0 : (0 : ℂ) ∈ W) (hGi : InjOn G W) (hG0 : G 0 = 0)
    (hTc : ContinuousOn T (tubeProj p q ⁻¹' W)) (hTi : InjOn T (tubeProj p q ⁻¹' W))
    (hT : ∀ a ∈ tubeProj p q ⁻¹' W, φ' (T a) = φ a ∧ tubeProj p' q' (T a) = G (tubeProj p q a))
    {ρ : ℝ} (hρ : 0 < ρ) (hAρ : ∀ a : ℂ × Circle, ‖a.1‖ ≤ ρ → a ∈ tubeProj p q ⁻¹' W) :
    ∃ g g₀ : C(Circle, Circle), (∀ u, T (0, u) = (0, g₀ u)) ∧
      (∀ θ, T (tubeAct p q θ ((ρ : ℂ), 1)) = tubeAct p' q' (g θ) (T ((ρ : ℂ), 1))) ∧
      (T ((ρ : ℂ), 1)).1 ≠ 0 ∧ q = q' ∧ Circle.degree g₀ = Circle.degree g := by
  set A : Set (ℂ × Circle) := tubeProj p q ⁻¹' W with hA
  -- the change along the core
  have hcore : ∀ u : Circle, (T (0, u)).1 = 0 := fun u => by
    have h1 := (hT _ (hAρ (0, u) (by simp [hρ.le]))).2
    rw [(tubeProj_eq_zero_iff h.isTube.ne_zero).2 rfl, hG0] at h1
    exact (tubeProj_eq_zero_iff h'.isTube.ne_zero).1 h1
  let g₀ : C(Circle, Circle) := ⟨fun u => (T (0, u)).2,
    (hTc.comp_continuous (by fun_prop) fun u => (hAρ (0, u) (by simp [hρ.le]))).snd⟩
  have hg₀ : Injective g₀ := fun u u' huu => congrArg Prod.snd
    (hTi (hAρ (0, u) (by simp [hρ.le])) (hAρ (0, u') (by simp [hρ.le]))
      (Prod.ext ((hcore u).trans (hcore u').symm) huu))
  -- a neighbouring fibre
  let a₀ : ℂ × Circle := ((ρ : ℂ), 1)
  have ha₀ : a₀.1 ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have horbρ : ∀ θ, ‖(tubeAct p q θ a₀).1‖ ≤ ρ := fun θ => by
    rw [norm_fst_tubeAct, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hA₀ : a₀ ∈ A := hAρ a₀ (by simpa [tubeAct_one] using horbρ 1)
  set a₁ := T a₀ with ha₁def
  have ha₁ : a₁.1 ≠ 0 := fun h1 => ha₀ <| by
    refine (tubeProj_eq_zero_iff h.isTube.ne_zero (p := p)).1 (hGi hA₀ hW0 ?_)
    rw [hG0, ← (hT a₀ hA₀).2, ← ha₁def, (tubeProj_eq_zero_iff h'.isTube.ne_zero).2 h1]
  have horb : ∀ θ, ∃ η, T (tubeAct p q θ a₀) = tubeAct p' q' η a₁ := fun θ => by
    refine (tubeProj_eq_iff h'.isTube.isCoprime h'.isTube.ne_zero).1 ?_
    rw [(hT _ (hAρ _ (horbρ θ))).2, (hT a₀ hA₀).2, tubeProj_tubeAct]
  choose η hη using horb
  have hηc : Continuous η := by
    have hemb : IsClosedEmbedding fun u => tubeAct p' q' u a₁ :=
      (continuous_tubeAct.comp (continuous_id.prodMk continuous_const)).isClosedEmbedding
        (tubeAct_injective h'.isTube.isCoprime ha₁)
    rw [hemb.isEmbedding.continuous_iff]
    simp only [comp_def, ← hη]
    exact hTc.comp_continuous (continuous_tubeAct.comp (continuous_id.prodMk continuous_const))
      fun θ => (hAρ _ (horbρ θ))
  let g : C(Circle, Circle) := ⟨η, hηc⟩
  have hgi : Injective g := fun θ θ' hθ => by
    refine tubeAct_injective h.isTube.isCoprime ha₀ (hTi (hAρ _ (horbρ θ))
      (hAρ _ (horbρ θ')) ?_)
    rw [hη, hη]
    exact congrArg (fun u => tubeAct p' q' u a₁) hθ
  -- both multiplicities are read in the degree of the circle coordinate along the fibre
  have hdeg : (q' : ℤ) * Circle.degree g = Circle.degree g₀ * q := by
    have h1 := Circle.degree_zpow_mul_zpow g (ContinuousMap.const Circle a₁.2) q' 1
    rw [Circle.degree_const, mul_zero, add_zero] at h1
    rw [← h1, ← Circle.degree_zpow (q : ℤ), ← Circle.degree_comp]
    refine Circle.degree_eq_of_homotopic ⟨{
      toFun := fun x => (T (((1 - (x.1 : ℝ) : ℝ) : ℂ) * (tubeAct p q x.2 a₀).1,
        (tubeAct p q x.2 a₀).2)).2
      continuous_toFun := ?_
      map_zero_left := fun θ => ?_
      map_one_left := fun θ => by simp [g₀, tubeAct, a₀] }⟩
    · have hc := (continuous_tubeAct (p := p) (q := q)).comp
        (continuous_snd.prodMk continuous_const : Continuous fun x : unitInterval × Circle =>
          (x.2, a₀))
      refine (hTc.comp_continuous
        (((Complex.continuous_ofReal.comp (by fun_prop)).mul hc.fst).prodMk hc.snd)
        fun x => hAρ _ ?_).snd
      simp only [comp_apply, Pi.mul_apply]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 x.1.2.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ x.1.2.1)).trans (horbρ _)
    · simp only [ContinuousMap.coe_mk, ContinuousMap.const_apply, g, zpow_natCast, zpow_one,
        Set.Icc.coe_zero, sub_zero, Complex.ofReal_one, one_mul]
      rw [hη]
      rfl
  have hD := Circle.degree_eq_one_or_neg_one_of_injective g hgi
  have hE := Circle.degree_eq_one_or_neg_one_of_injective g₀ hg₀
  have hqq : q = q' ∧ Circle.degree g₀ = Circle.degree g := by
    have := Nat.pos_of_ne_zero h.isTube.ne_zero
    have := Nat.pos_of_ne_zero h'.isTube.ne_zero
    rcases hD with hD | hD <;> rcases hE with hE | hE <;> rw [hD, hE] at hdeg ⊢ <;>
      constructor <;> omega
  exact ⟨g, g₀, fun u => Prod.ext (hcore u) rfl, hη, ha₁, hqq⟩

/-- Two tubes over charts centred at one point have one multiplicity. -/
theorem SeifertFibration.IsTubeChart.multiplicity_eq (h : S.IsTubeChart p q φ j)
    (h' : S.IsTubeChart p' q' φ' j') (h0 : j 0 = j' 0) : q = q' := by
  obtain ⟨W, G, T, hWo, hW0, -, hGi, hG0, -, hTc, hTi, hT⟩ := h.exists_change h' h0
  obtain ⟨ρ, hρ, hball⟩ := nhds_basis_closedBall.mem_iff.1 (hWo.mem_nhds hW0)
  have hAρ : ∀ a : ℂ × Circle, ‖a.1‖ ≤ min 1 ρ → a ∈ tubeProj p q ⁻¹' W := fun a ha => hball <| by
    rw [mem_closedBall_zero_iff, norm_tubeProj]
    exact (pow_le_of_le_one (norm_nonneg _) (ha.trans (min_le_left _ _)) h.isTube.ne_zero).trans
      (ha.trans (min_le_right _ _))
  obtain ⟨-, -, -, -, -, hq, -⟩ :=
    h.exists_fibre_change h' hW0 hGi hG0 hTc hTi hT (lt_min one_pos hρ) hAρ
  exact hq

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- A tube positive at one point is positive at every point. -/
theorem SeifertFibration.IsTube.isPositiveAt_of_isPositiveAt (h : S.IsTube p q φ) {a : ℂ × Circle}
    (ha : IsPositiveAt o φ a) (b : ℂ × Circle) : IsPositiveAt o φ b :=
  ha.forall_of_isOpenEmbedding h.isOpenEmbedding b

/-- The change between two positive open parametrisations has local degree one. -/
theorem IsPositiveAt.isOrientationPreservingAt_change {ψ ψ' : ℂ × Circle → M} {a b : ℂ × Circle}
    {f : ℂ × ℝ → ℂ × ℝ} (hψc : ContinuousAt ψ a) (hψ' : IsOpenEmbedding ψ')
    (hpos : IsPositiveAt o ψ a) (hpos' : IsPositiveAt o ψ' b) (hf0 : f 0 = 0)
    (hf : ContinuousAt f 0)
    (he : ∀ᶠ x in 𝓝 0, ψ (coverMap a x) = ψ' (coverMap b (f x))) :
    IsOrientationPreservingAt f 0 := by
  let e := hψ'.toOpenPartialHomeomorph ψ'
  let Z : ℂ × Circle → ℂ × Circle := fun x => e.symm (ψ x)
  have hab : ψ a = ψ' b := by simpa [hf0, coverMap_zero] using he.self_of_nhds
  have hZ : Z a = b := by
    simp only [Z, hab, e, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  have hψZ : ψ =ᶠ[𝓝 a] ψ' ∘ Z := by
    filter_upwards [hψc.preimage_mem_nhds (hψ'.isOpen_range.mem_nhds ⟨b, hab.symm⟩)] with x hx
    obtain ⟨y, hy⟩ := hx
    simp only [comp_apply, Z, ← hy, e, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  refine IsPositiveAt.of_comp_cover (hZ.symm ▸ hpos') (hpos.congr hψZ) isOpen_univ
    hψ'.continuous.continuousOn hψ'.injective.injOn (mem_univ _) hf0 hf ?_
  filter_upwards [he] with x hx
  simp only [hZ, Z, hx, e, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]


/-- **Signs of a transition.**  If two positive tubes of type `(0, 1)` have over `v` and `G v`
the same fibres, the map `G` of the base and the change `g` of the fibre over `v₀` have one
sign. -/
theorem SeifertFibration.IsTube.sign_transition (hφ : S.IsTube 0 1 φ) (hφ' : S.IsTube 0 1 φ')
    {a a' : ℂ × Circle} (hpos : IsPositiveAt o φ a) (hpos' : IsPositiveAt o φ' a')
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {v₀ : ℂ} (hv₀ : v₀ ∈ U) (hGc : ContinuousOn G U)
    (hG : ∀ v ∈ U, S.fibreMk (φ' (G v, 1)) = S.fibreMk (φ (v, 1))) {g : C(Circle, Circle)}
    (hg : ∀ u, φ' (G v₀, g u) = φ (v₀, u)) :
    (Circle.degree g = 1 ∧ IsOrientationPreservingAt G v₀) ∨
      (Circle.degree g = -1 ∧ IsOrientationPreservingAt (fun z => conj (G z)) v₀) := by
  have hi : InjOn G U := fun v hv v' hv' h => by
    have h1 : S.fibreMk (φ (v, 1)) = S.fibreMk (φ (v', 1)) := by rw [← hG v hv, h, hG v' hv']
    obtain ⟨u, hu⟩ := (hφ.rel_iff_exists_eq _ _).1 (S.fibreMk_eq_iff.1 h1)
    exact (congrArg Prod.fst (hφ.isOpenEmbedding.injective hu)).symm
  obtain ⟨ρ, hρ, hρU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hv₀)
  let e : ℂ → ℂ := fun z => v₀ + ((ρ / max ρ ‖z‖ : ℝ) : ℂ) * z
  have hec : Continuous e := by
    have : Continuous fun z : ℂ => ρ / max ρ ‖z‖ :=
      continuous_const.div (by fun_prop) fun z => (lt_max_of_lt_left hρ).ne'
    fun_prop
  have heU : ∀ z, e z ∈ U := fun z => hρU <| by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hρ.le (le_max_of_le_left hρ.le)), div_mul_eq_mul_div,
      div_le_iff₀ (lt_max_of_lt_left hρ)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hρ.le
  have heq : ∀ z, ‖z‖ ≤ ρ → e z = v₀ + z := fun z hz => by
    simp [e, max_eq_left hz, hρ.ne']
  have hmem : ∀ z, φ (e z, 1) ∈ range φ' := fun z =>
    hφ'.mem_range (G (e z), 1) (S.fibreMk_eq_iff.1 (hG _ (heU z)))
  obtain ⟨d, w, l, hd, hlc, hle, hlp, hlm⟩ := hφ'.exists_transition hφ hec hmem
  have hw : ∀ z, w z = G (e z) := fun z => by
    have h1 : S.fibres.r (φ' (G (e z), 1)) (φ' (w z, Circle.exp (l (z, 0)))) := by
      rw [hle, Circle.exp_zero]
      exact S.fibreMk_eq_iff.1 (hG _ (heU z))
    obtain ⟨u, hu⟩ := (hφ'.rel_iff_exists_eq _ _).1 h1
    exact congrArg Prod.fst (hφ'.isOpenEmbedding.injective hu)
  simp only [hw] at hle
  have he0 : e 0 = v₀ := by simp [e]
  have hdeg : Circle.degree g = d := by
    refine Circle.degree_eq_of_lift (F := fun t => l (0, t)) (hlc.comp (Continuous.prodMk_right 0))
      (fun t => ?_) (t := 0) (hlp 0 0)
    have h1 := (hle 0 t).trans (he0.symm ▸ (hg (Circle.exp t)).symm)
    rw [he0] at h1
    exact congrArg Prod.snd (hφ'.isOpenEmbedding.injective h1)
  let f : ℂ × ℝ → ℂ × ℝ := fun x => (G (v₀ + x.1) - G v₀, l x - l 0)
  have hshift : ContinuousAt (fun z => G (v₀ + z) - G v₀) 0 :=
    (ContinuousAt.comp (g := G) (by simpa using hGc.continuousAt (hU.mem_nhds hv₀))
      (continuousAt_const.add continuousAt_id)).sub continuousAt_const
  have hf : IsOrientationPreservingAt f 0 := by
    refine IsPositiveAt.isOrientationPreservingAt_change hφ.isOpenEmbedding.continuous.continuousAt
      hφ'.isOpenEmbedding
      (hpos.forall_of_isOpenEmbedding hφ.isOpenEmbedding (v₀, 1))
      (hpos'.forall_of_isOpenEmbedding hφ'.isOpenEmbedding (G v₀, Circle.exp (l 0))) ?_ ?_ ?_
    · simp [f]
    · exact ((hshift.comp (f := Prod.fst) (x := (0 : ℂ × ℝ)) continuousAt_fst).prodMk
        ((hlc.continuousAt).sub continuousAt_const))
    · filter_upwards [(isOpen_lt (continuous_fst.norm) continuous_const).mem_nhds
        (show (0 : ℂ × ℝ) ∈ {x : ℂ × ℝ | ‖x.1‖ < ρ} by simpa using hρ)] with x hx
      have h1 := hle x.1 x.2
      rw [heq x.1 hx.le] at h1
      simp only [coverMap, f, one_mul, add_sub_cancel, ← Circle.exp_add]
      exact h1.symm
  have hfib : ∀ᶠ x in 𝓝 (0 : ℂ × ℝ), (f x).1 = (f 0).1 → x.1 = (0 : ℂ × ℝ).1 := by
    filter_upwards [((continuous_const.add continuous_fst).isOpen_preimage U hU).mem_nhds
      (show (0 : ℂ × ℝ) ∈ (fun x : ℂ × ℝ => v₀ + x.1) ⁻¹' U by simpa using hv₀)] with x hx h
    simpa [f] using hi hx hv₀ (by simpa [f, sub_eq_zero] using h)
  have hmaps : MapsTo (fun z => v₀ + z) (ball 0 ρ) U := fun z hz => hρU <| by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (mem_ball_zero_iff.1 hz).le
  have key := hf.signs_of_fibred hfib hd isOpen_ball (mem_ball_self hρ)
    ((hGc.comp (by fun_prop) hmaps).sub continuousOn_const)
    (fun z hz z' hz' h => add_left_cancel (hi (hmaps hz) (hmaps hz') (sub_left_inj.1 h)))
    (univ_mem : univ ∈ 𝓝 (0 : ℝ))
    ((hlc.comp (Continuous.prodMk_right (0 : ℂ))).sub continuous_const).continuousOn
    (fun t _ t' _ htt => by
      have := hlm 0 htt
      simp only [f, mul_sub, Prod.fst_zero]
      linarith)
  rw [hdeg]
  refine key.imp (And.imp id isOrientationPreservingAt_iff_zero.2) (And.imp id fun h => ?_)
  exact isOrientationPreservingAt_iff_zero.2 (by simpa [f, map_sub] using h)

/-- Around a fibre off the core, a positive tube of type `(p, q)` contains one of type `(0, 1)`,
over a chart of local degree one. -/
theorem SeifertFibration.IsTube.exists_offCore (h : S.IsTube p q φ) {a : ℂ × Circle}
    (hpos : IsPositiveAt o φ a) {a₀ : ℂ × Circle} (ha₀ : a₀.1 ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧
      S.IsTube 0 1 (fun b => φ (tubeAct p q b.2 (discMap a₀.1 ρ b.1, a₀.2))) ∧
      IsPositiveAt o (fun b => φ (tubeAct p q b.2 (discMap a₀.1 ρ b.1, a₀.2))) (0, 1) ∧
      Continuous (fun v => tubeProj p q (discMap a₀.1 ρ v, a₀.2)) ∧
      Injective (fun v => tubeProj p q (discMap a₀.1 ρ v, a₀.2)) ∧
      IsOrientationPreservingAt (fun v => tubeProj p q (discMap a₀.1 ρ v, a₀.2)) 0 := by
  set c : ℂ := ((a₀.2 ^ (-p) : Circle) : ℂ) with hcdef
  have hder : HasStrictDerivAt (fun z : ℂ => z ^ q * c) (q * a₀.1 ^ (q - 1) * c) a₀.1 :=
    (hasStrictDerivAt_pow q a₀.1).mul_const c
  have hne : (q : ℂ) * a₀.1 ^ (q - 1) * c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 h.ne_zero) (pow_ne_zero _ ha₀))
      (Circle.coe_ne_zero _)
  obtain ⟨δ, hδ, hinv⟩ := Metric.eventually_nhds_iff.1 (hder.eventually_left_inverse hne)
  obtain ⟨ρ, hρ, hρδ, hρa⟩ : ∃ ρ, 0 < ρ ∧ ρ ≤ δ ∧ ρ ≤ ‖a₀.1‖ :=
    ⟨min δ ‖a₀.1‖, lt_min hδ (norm_pos_iff.2 ha₀), min_le_left _ _, min_le_right _ _⟩
  have hD : ∀ v, discMap a₀.1 ρ v ∈ ball a₀.1 ρ := discMap_mem_ball _ hρ
  have hDe : IsOpenEmbedding (discMap a₀.1 ρ) := isOpenEmbedding_discMap _ hρ
  have hD0 : ∀ v, discMap a₀.1 ρ v ≠ 0 := fun v h0 => by
    have h1 := mem_ball'.1 (hD v)
    rw [h0, dist_zero_right] at h1
    linarith
  have hPi : Injective fun v => tubeProj p q (discMap a₀.1 ρ v, a₀.2) := fun v v' hvv => by
    refine hDe.injective ?_
    have h1 := hinv (lt_of_lt_of_le (mem_ball.1 (hD v)) hρδ)
    have h2 := hinv (lt_of_lt_of_le (mem_ball.1 (hD v')) hρδ)
    rw [show discMap a₀.1 ρ v ^ q * c = discMap a₀.1 ρ v' ^ q * c from hvv] at h1
    exact h1.symm.trans h2
  let Sg : ℂ × Circle → ℂ × Circle := fun b => tubeAct p q b.2 (discMap a₀.1 ρ b.1, a₀.2)
  have hSgc : Continuous Sg := continuous_tubeAct.comp (continuous_snd.prodMk
    ((hDe.continuous.comp continuous_fst).prodMk continuous_const))
  have hSgi : Injective Sg := by
    rintro ⟨v, η⟩ ⟨v', η'⟩ hb
    have h1 := congrArg (tubeProj p q) hb
    simp only [Sg, tubeProj_tubeAct] at h1
    obtain rfl := hPi h1
    exact Prod.ext rfl (tubeAct_injective h.isCoprime (a := (discMap a₀.1 ρ v, a₀.2)) (hD0 v) hb)
  have hSg : IsOpenEmbedding Sg := .of_continuous_injective_isOpenMap hSgc hSgi
    ((isOpenMap_tubeAct_slice h.ne_zero a₀.2).comp (hDe.isOpenMap.prodMap IsOpenMap.id))
  have hk : ∀ z, discMap a₀.1 ρ z = a₀.1 + ((ρ * (√(1 + ‖z‖ ^ 2))⁻¹ : ℝ) : ℂ) * z := fun z => rfl
  have hkpos : ∀ z : ℂ, 0 < ρ * (√(1 + ‖z‖ ^ 2))⁻¹ := fun z =>
    mul_pos hρ (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))
  have hDor : IsOrientationPreservingAt (discMap a₀.1 ρ) 0 := by
    refine isOrientationPreservingAt_of_segment one_pos hDe.continuous.continuousOn
      fun t ht y hy => ?_
    rw [discMap_zero, hk, add_sub_cancel_left, sub_zero, Complex.real_smul, Complex.real_smul,
      ← mul_assoc, ← add_mul]
    refine mul_ne_zero ?_ hy.2
    norm_cast
    have := hkpos y
    rcases eq_or_lt_of_le ht.1 with h1 | h1
    · subst h1; simpa using this.ne'
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) this.le) h1).ne'
  refine ⟨ρ, hρ, ⟨h.isOpenEmbedding.comp hSg, isCoprime_zero_left.mpr (by simp), one_ne_zero,
    fun b x => ?_⟩, ?_, continuous_tubeProj.comp (hDe.continuous.prodMk continuous_const), hPi, ?_⟩
  · show S.fibres.r (φ (Sg b)) x ↔ ∃ θ, x = φ (Sg (tubeAct 0 1 θ b))
    rw [h.rel_iff]
    refine exists_congr fun θ => ?_
    rw [show Sg (tubeAct 0 1 θ b) = tubeAct p q θ (Sg b) by
      simp only [Sg, ← tubeAct_mul]
      simp [tubeAct]]
  · -- the coordinates of `Sg` around `(0, 1)`
    refine IsPositiveAt.comp_cover (Z := Sg) (f := fun x : ℂ × ℝ =>
        (((Circle.exp x.2) ^ p : Circle) * discMap a₀.1 ρ x.1 - a₀.1, (q : ℝ) * x.2))
      (hpos.forall_of_isOpenEmbedding h.isOpenEmbedding _) (by simp [discMap_zero]) ?_ ?_
    rotate_left
    · let H : ℝ → ℂ × ℝ → ℂ × ℝ := fun s x => ((Circle.exp ((1 - s) * (p * x.2)) : ℂ) *
        (a₀.1 + (((1 - s) * (ρ * (√(1 + ‖x.1‖ ^ 2))⁻¹) + s : ℝ) : ℂ) * x.1) - a₀.1,
          ((1 - s) * q + s) * x.2)
      refine isOrientationPreservingAt_of_homotopy ?_ one_pos H ?_ ?_ ?_ ?_
      · exact (Continuous.prodMk
          (((continuous_circleCoe.comp ((continuous_zpow p).comp
            (Circle.exp.continuous.comp continuous_snd))).mul
              (hDe.continuous.comp continuous_fst)).sub continuous_const)
          (continuous_const.mul continuous_snd)).continuousAt
      · refine Continuous.continuousOn ?_
        have h2 : Continuous fun y : ℝ × ℂ × ℝ => (√(1 + ‖y.2.1‖ ^ 2))⁻¹ :=
          (by fun_prop : Continuous fun y : ℝ × ℂ × ℝ => √(1 + ‖y.2.1‖ ^ 2)).inv₀
            fun y => (Real.sqrt_pos.2 (by positivity)).ne'
        simp only [H]
        fun_prop
      · intro x _
        simp [H, hk, ← Circle.exp_intCast_mul]
      · intro x _
        simp [H]
      · intro s hs x hx h0
        simp only [H, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
        have hq : 0 < (1 - s) * (q : ℝ) + s := by
          rcases eq_or_lt_of_le hs.1 with h1 | h1
          · simp [← h1, Nat.pos_of_ne_zero h.ne_zero]
          · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) (Nat.cast_nonneg _)) h1
        have ht : x.2 = 0 := (mul_eq_zero.1 h0.2).resolve_left hq.ne'
        have h1 := h0.1
        rw [ht, mul_zero, mul_zero, Circle.exp_zero, Circle.coe_one, one_mul, add_sub_cancel_left,
          mul_eq_zero, Complex.ofReal_eq_zero] at h1
        have hk' : 0 < (1 - s) * (ρ * (√(1 + ‖x.1‖ ^ 2))⁻¹) + s := by
          rcases eq_or_lt_of_le hs.1 with h2 | h2
          · simp [← h2, hkpos x.1]
          · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) (hkpos _).le) h2
        exact hx.2 (Prod.ext (h1.resolve_left hk'.ne') ht)
    · filter_upwards with x
      simp [Sg, coverMap, tubeAct, discMap_zero, ← Circle.exp_natCast_mul, mul_comm]
  · have h1 : IsOrientationPreservingAt (fun z : ℂ => z ^ q * c) (discMap a₀.1 ρ 0) := by
      rw [discMap_zero]
      exact Complex.isOrientationPreservingAt_of_hasDerivAt hder.hasDerivAt hne
        (Eventually.of_forall fun z => ((continuous_pow q).mul continuous_const).continuousAt)
    exact h1.comp hDor

/-- In two positive tubes over charts centred at one point, curves over the identity of the charts
that describe one section have one winding of the circle coordinate. -/
theorem SeifertFibration.IsTubeChart.winding_eq (h : S.IsTubeChart p q φ j)
    (h' : S.IsTubeChart p' q' φ' j') (h0 : j 0 = j' 0) (hpos : IsPositiveAt o φ (0, 1))
    (hpos' : IsPositiveAt o φ' (0, 1)) {δ δ' : ℝ} {c c' : ℂ → ℂ × Circle} (hδ : 0 < δ)
    (hδ' : 0 < δ') (hc : ContinuousOn c (closedBall 0 δ \ {0}))
    (hc' : ContinuousOn c' (closedBall 0 δ' \ {0}))
    (hcv : ∀ v ∈ closedBall 0 δ \ {0}, tubeProj p q (c v) = v)
    (hcc' : ∀ v ∈ closedBall 0 δ \ {0}, ∀ v' ∈ closedBall 0 δ' \ {0}, j v = j' v' →
      φ (c v) = φ' (c' v')) :
    Circle.winding (fun v => (c v).2) 0 δ = Circle.winding (fun v => (c' v).2) 0 δ' := by
  obtain ⟨W, G, T, hWo, hW0, hGc, hGi, hG0, hG, hTc, hTi, hT⟩ := h.exists_change h' h0
  set A : Set (ℂ × Circle) := tubeProj p q ⁻¹' W with hA
  -- the sign of the change of charts at the centre
  obtain ⟨d, hd, hdev⟩ : ∃ d : ℤ, ((d = 1 ∧ IsOrientationPreservingAt G 0) ∨
      (d = -1 ∧ IsOrientationPreservingAt (fun z => conj (G z)) 0)) ∧
      ∀ᶠ v in 𝓝 0, ((d = 1 ∧ IsOrientationPreservingAt G v) ∨
        (d = -1 ∧ IsOrientationPreservingAt (fun z => conj (G z)) v)) := by
    rcases Complex.isOrientationPreservingAt_or_conj hWo hGc hGi hW0 with h1 | h1
    · exact ⟨1, Or.inl ⟨rfl, h1⟩, (Complex.eventually_isOrientationPreservingAt hWo hGc hGi hW0
        h1).mono fun v hv => Or.inl ⟨rfl, hv⟩⟩
    · exact ⟨-1, Or.inr ⟨rfl, h1⟩, (Complex.eventually_isOrientationPreservingAt hWo
        (Complex.continuous_conj.comp_continuousOn hGc)
        (fun v hv v' hv' hvv => hGi hv hv' ((starRingEnd ℂ).injective hvv)) hW0
        h1).mono fun v hv => Or.inr ⟨rfl, hv⟩⟩
  obtain ⟨ρ₀, hρ₀, hball⟩ := nhds_basis_closedBall.eventually_iff.1
    (hdev.and (hWo.mem_nhds hW0))
  obtain ⟨ρ, hρ, hρ1, hρρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ ≤ ρ₀ :=
    ⟨min 1 ρ₀, lt_min one_pos hρ₀, min_le_left _ _, min_le_right _ _⟩
  have hAρ : ∀ a : ℂ × Circle, ‖a.1‖ ≤ ρ → tubeProj p q a ∈ closedBall 0 ρ₀ ∧ a ∈ A := fun
      a ha => by
    have h1 : tubeProj p q a ∈ closedBall 0 ρ₀ := by
      rw [mem_closedBall_zero_iff, norm_tubeProj]
      exact (pow_le_of_le_one (norm_nonneg _) (ha.trans hρ1) h.isTube.ne_zero).trans
        (ha.trans hρρ)
    exact ⟨h1, (hball h1).2⟩
  obtain ⟨g, g₀, hcore, hη, ha₁, -, hqq⟩ :=
    h.exists_fibre_change h' hW0 hGi hG0 hTc hTi hT hρ fun a ha => (hAρ a ha).2
  let a₀ : ℂ × Circle := ((ρ : ℂ), 1)
  set a₁ := T a₀ with ha₁def
  have ha₀ : a₀.1 ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have horbρ : ∀ θ, ‖(tubeAct p q θ a₀).1‖ ≤ ρ := fun θ => by
    rw [norm_fst_tubeAct, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hA₀ : a₀ ∈ A := (hAρ a₀ (by simpa [tubeAct_one] using horbρ 1)).2
  -- the same sign is read off two tubes of type `(0, 1)` around the neighbouring fibres
  have hgd : Circle.degree g = d := by
    obtain ⟨r, hr, hχ, hχp, hPc, hPi, hP⟩ := h.isTube.exists_offCore hpos ha₀
    obtain ⟨r', hr', hχ', hχp', hPc', hPi', hP'⟩ := h'.isTube.exists_offCore hpos' ha₁
    set P : ℂ → ℂ := fun v => tubeProj p q (discMap a₀.1 r v, a₀.2) with hPdef
    set P' : ℂ → ℂ := fun v => tubeProj p' q' (discMap a₁.1 r' v, a₁.2) with hP'def
    have hP0 : P 0 = tubeProj p q a₀ := by simp [P, discMap_zero]
    have hP'0 : P' 0 = G (P 0) := by
      rw [hP0, ← (hT a₀ hA₀).2]; simp [P', discMap_zero, a₁]
    have hb : P 0 ∈ closedBall 0 ρ₀ := by
      rw [hP0]; exact (hAρ a₀ (by simpa [tubeAct_one] using horbρ 1)).1
    obtain ⟨k, hk0, hkc, hPk, -⟩ := Complex.exists_local_inverse_of_continuousOn_of_injOn
      isOpen_univ hPc'.continuousOn hPi'.injOn (mem_univ (0 : ℂ))
    obtain ⟨N, hN, hNo, hbN⟩ := _root_.eventually_nhds_iff.1 (hkc.and hPk)
    set U : Set ℂ := P ⁻¹' (W ∩ G ⁻¹' N) with hU
    have hUo : IsOpen U := (hGc.isOpen_inter_preimage hWo hNo).preimage hPc
    have hU0 : (0 : ℂ) ∈ U := ⟨(hball hb).2, by show G (P 0) ∈ N; rwa [← hP'0]⟩
    have hGU : ContinuousOn (fun v => k (G (P v))) U := fun v hv =>
      (ContinuousAt.comp (g := k) (f := fun v => G (P v)) (hN _ hv.2).1
        (ContinuousAt.comp (g := G) (hGc.continuousAt (hWo.mem_nhds hv.1))
          hPc.continuousAt)).continuousWithinAt
    have hkG0 : k (G (P 0)) = 0 := by rw [← hP'0, hk0]
    have key := hχ.sign_transition hχ' hχp hχp' hUo hU0 hGU (g := g)
      (fun v hv => by
        simp only [tubeAct_one]
        rw [← h'.fibreMk_eq, ← h.fibreMk_eq]
        show j' (P' (k (G (P v)))) = j (P v)
        rw [(hN _ hv.2).2, hG _ hv.1])
      (fun θ => by
        simp only [hkG0, discMap_zero]
        show φ' (tubeAct p' q' (g θ) a₁) = φ (tubeAct p q θ a₀)
        rw [← hη, (hT _ (hAρ _ (horbρ θ)).2).1])
    have hev : (fun v => P' (k (G (P v)))) =ᶠ[𝓝 0] G ∘ P :=
      eventually_of_mem (hUo.mem_nhds hU0) fun v hv => (hN _ hv.2).2
    have hiff : IsOrientationPreservingAt (fun v => k (G (P v))) 0 ↔
        IsOrientationPreservingAt G (P 0) := by
      constructor <;> intro h1
      · refine Complex.isOrientationPreservingAt_of_comp_right isOpen_univ hPc.continuousOn
          hPi.injOn (mem_univ _) ((IsOrientationPreservingAt.comp (k := P') ?_ h1).congr hev) hP
        rwa [hkG0]
      · refine Complex.isOrientationPreservingAt_of_comp_left
          (hGU.continuousAt (hUo.mem_nhds hU0)) isOpen_univ hPc'.continuousOn hPi'.injOn
          (mem_univ _) ((h1.comp hP).congr hev.symm) ?_
        rwa [hkG0]
    rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases (hball hb).1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h1, h3]
    · exact absurd h4 (Complex.not_isOrientationPreservingAt_conj (hiff.1 h2))
    · exact absurd h2 (Complex.not_isOrientationPreservingAt_conj (hiff.2 h4))
    · rw [h1, h3]
  obtain ⟨r₀, hr₀, hcomp⟩ := Circle.exists_winding_comp_eq (g := fun v => (c' v).2) (x := 0)
    (d := d) hδ' (by simpa [hG0] using hc'.snd)
    (eventually_of_mem (hWo.mem_nhds hW0) fun v hv => hGc.continuousAt (hWo.mem_nhds hv)) hd
  obtain ⟨r, hr, hrδ, hrr, hrρ, hrρ₀⟩ : ∃ r, 0 < r ∧ r ≤ δ ∧ r ≤ r₀ ∧ r ≤ ρ ^ q ∧ r ≤ ρ₀ :=
    ⟨min (min δ r₀) (min (ρ ^ q) ρ₀), lt_min (lt_min hδ hr₀) (lt_min (pow_pos hρ q) hρ₀),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hsph : sphere (0 : ℂ) r ⊆ closedBall 0 δ \ {0} := fun v hv =>
    ⟨closedBall_subset_closedBall hrδ (sphere_subset_closedBall hv), ne_of_mem_sphere hv hr.ne'⟩
  have hcρ : ∀ v ∈ sphere (0 : ℂ) r, ‖(c v).1‖ ≤ ρ := fun v hv => by
    refine le_of_pow_le_pow_left₀ h.isTube.ne_zero hρ.le ?_
    rw [← norm_tubeProj, hcv v (hsph hv), mem_sphere_zero_iff_norm.1 hv]
    exact hrρ
  obtain ⟨hmaps, hwind⟩ := hcomp r ⟨hr, hrr⟩
  have hTc' : EqOn (fun v => (T (c v)).2) (fun v => (c' (G v)).2) (sphere 0 r) := fun v hv => by
    have hvW : v ∈ W :=
      (hball (closedBall_subset_closedBall hrρ₀ (sphere_subset_closedBall hv))).2
    have h1 := hcc' v (hsph hv) (G v) (by simpa [hG0] using hmaps v hv) (hG v hvW).symm
    rw [← (hT _ (hAρ _ (hcρ v hv)).2).1] at h1
    exact congrArg Prod.snd (h'.isTube.isOpenEmbedding.injective h1)
  have hTcc : ContinuousOn (fun v => (T (c v)).2) (sphere 0 r) :=
    (hTc.comp (hc.mono hsph) fun v hv => (hAρ _ (hcρ v hv)).2).snd
  have hL : Circle.winding (fun v => (T (c v)).2) 0 r =
      Circle.degree g₀ * Circle.winding (fun v => (c v).2) 0 r := by
    rw [Circle.winding_eq_degree hr.le hTcc,
      Circle.winding_eq_degree hr.le (g := fun v => (c v).2) (hc.mono hsph).snd,
      ← Circle.degree_comp]
    have hmem : ∀ u : Circle, (0 : ℂ) + r * u ∈ sphere (0 : ℂ) r :=
      Circle.add_mul_mem_sphere hr.le
    refine Circle.degree_eq_of_homotopic ⟨{
      toFun := fun x => (T (((1 - (x.1 : ℝ) : ℝ) : ℂ) * (c (0 + r * x.2)).1,
        (c (0 + r * x.2)).2)).2
      continuous_toFun := ?_
      map_zero_left := fun θ => by simp
      map_one_left := fun θ => by simp [hcore] }⟩
    have hcc := (hc.mono hsph).comp_continuous (by fun_prop)
      fun x : unitInterval × Circle => hmem x.2
    refine (hTc.comp_continuous
      (((Complex.continuous_ofReal.comp (by fun_prop)).mul hcc.fst).prodMk hcc.snd)
      fun x => (hAρ _ ?_).2).snd
    simp only [comp_apply, Pi.mul_apply]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 x.1.2.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ x.1.2.1)).trans
      (hcρ _ (hmem x.2))
  rw [Circle.winding_congr hr.le hTc', hwind, hG0, hqq, hgd, winding_snd_eq hr hrδ hc] at hL
  refine (mul_left_cancel₀ ?_ hL).symm
  rcases hd with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num

/-- The index of a section at a point is unique. -/
theorem SeifertFibration.HasIndex.unique {s : Quotient S.fibres → M} {b : Quotient S.fibres}
    {d d' : ℤ} (h : S.HasIndex o s b d) (h' : S.HasIndex o s b d') : d = d' := by
  obtain ⟨p, q, φ, j, δ, c, hφ, hpos, hj, hδ, hc, hcs, hd⟩ := h
  obtain ⟨p', q', φ', j', δ', c', hφ', hpos', hj', hδ', hc', hcs', hd'⟩ := h'
  rw [← hd, ← hd']
  refine hφ.winding_eq hφ' (hj.trans hj'.symm) hpos hpos' hδ hδ' hc hc'
    (fun v hv => (hcs v hv).1) fun v hv v' hv' hvv => ?_
  rw [(hcs v hv).2, (hcs' v' hv').2, hvv]

end Manifold3
