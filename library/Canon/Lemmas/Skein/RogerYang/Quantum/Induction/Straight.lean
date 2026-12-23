/-
A puncture triple in the straight balls of a chart.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Chart
import Canon.Lemmas.Skein.RogerYang.Quantum.Induction.Setup
import Canon.Lemmas.Skein.RogerYang.Quantum.StrandPair

/-!
# Triples in straight chart balls

A chart ball with one scale and one angle is a product, so a puncture ball.  Every puncture
triple is isotopic to a triple in all small such balls with the heights unchanged, by a motion
which keeps the order of the heights over the puncture.

## Main definitions and statements

* `Skein.RogerYang.Quantum.straightBall`: the chart balls of one scale, direct or half turned.
* `Skein.RogerYang.Quantum.IsBaseBall.isPunctureBall_straightBall`: they are puncture balls.
* `Skein.RogerYang.Quantum.exists_straightTriple`: a triple in the small straight balls.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Skein.RogerYang.Quantum

open Straighten Merge

/-- The chart ball of the scale `k` with the heights `h`. -/
def straightBall {M : Type*} (φ₀ : EuclideanSpace ℝ (Fin 3) → M × ℝ) (k : ℝ) (h : ℝ → ℝ) :
    EuclideanSpace ℝ (Fin 3) → M × ℝ :=
  chartBall φ₀ (fun _ => k) (fun _ => 0) h

theorem isTurnData_const {k θ : ℝ} (hk : k ∈ Ioc 0 (3 / 8)) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd : ∀ z, 0 < deriv h z) : IsTurnData (fun _ => k) (fun _ => θ) h :=
  ⟨contDiff_const, contDiff_const, hh, fun _ => hk.1, fun _ => hk.2, hd, fun _ _ => ⟨rfl, rfl⟩⟩

theorem axisTurn_axisSquash_halfTurn (k : ℝ) (h : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    axisTurn (fun _ => k) (fun _ => 0) h (axisSquash (halfTurnAxis p)) =
      axisTurn (fun _ => k) (fun _ => Real.pi) h (axisSquash p) := by
  ext i
  fin_cases i <;> simp [axisTurn, axisSquash]

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {V : Set Sbar} {v : Sbar}
  {o : Manifold.Orientation (𝓡 2) Sbar} {χ : OpenPartialHomeomorph Sbar ℂ} {σ r k θ : ℝ}
  {φ₀ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ} {h : ℝ → ℝ}

/-- The values of a straight ball. -/
theorem IsBaseBall.straightBall_apply (hb : IsBaseBall o χ σ r φ₀) (hk : k ∈ Ioc 0 (3 / 8))
    {p : EuclideanSpace ℝ (Fin 3)} (h0 : |p 0| ≤ 3) (h1 : |p 1| ≤ 3) :
    (⟨k * r * (σ * p 0), k * r * p 1⟩ : ℂ) ∈ χ.target ∧
      straightBall φ₀ k h p = (χ.symm ⟨k * r * (σ * p 0), k * r * p 1⟩, h (p 2)) := by
  have hle : ∀ {x : ℝ}, |x| ≤ 3 → |k * x| ≤ 3 := fun {x} hx => by
    rw [abs_mul, abs_of_pos hk.1]
    nlinarith [hk.2, abs_nonneg x]
  have e : axisTurn (fun _ => k) (fun _ => 0) h (axisSquash p) =
      !₂[k * p 0, k * p 1, h (p 2)] := by
    rw [axisSquash_of_le (by nlinarith [abs_le.1 h0, abs_le.1 h1])]
    ext i
    fin_cases i <;> simp [axisTurn]
  obtain ⟨ht, he⟩ := hb.apply_eq (!₂[k * p 0, k * p 1, h (p 2)]) (by simpa using hle h0)
    (by simpa using hle h1)
  have ez : (⟨r * σ * (k * p 0), r * (k * p 1)⟩ : ℂ) = ⟨k * r * (σ * p 0), k * r * p 1⟩ := by
    apply Complex.ext <;> simp <;> ring
  simp only [Matrix.cons_val] at ht he
  rw [ez] at ht he
  exact ⟨ht, by rw [straightBall, chartBall, e]; simpa using he⟩

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] in
/-- A half turn of a straight ball is the turn by `π`. -/
theorem straightBall_comp_halfTurn (φ₀ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (k : ℝ)
    (h : ℝ → ℝ) :
    straightBall φ₀ k h ∘ halfTurnAxis = chartBall φ₀ (fun _ => k) (fun _ => Real.pi) h := by
  funext p
  simp only [comp_apply, straightBall, chartBall, axisTurn_axisSquash_halfTurn]

/-- A chart ball of one scale and one angle is a puncture ball. -/
theorem IsBaseBall.isPunctureBall_constBall (hb : IsBaseBall o χ σ r φ₀) (hχ : IsEndChart V χ v)
    (hv : v ∈ V) (hd : IsTurnData (fun _ => k) (fun _ => θ) h) :
    IsPunctureBall o V v (chartBall φ₀ (fun _ => k) (fun _ => θ) h) := by
  have hA := hb.isAxisBall_chartBall hd hχ hv
  refine ⟨hA.isOrientedBall, fun q => (chartBall φ₀ (fun _ => k) (fun _ => θ) h !₂[q.1, q.2, 0]).1,
    h, strictMono_of_deriv_pos hd.deriv_height_pos, hA.fst_axis 0, fun p => ?_,
    fun p _ => hA.mem_iff p⟩
  refine Prod.ext ?_ (hb.snd_chartBall hd p)
  obtain ⟨h0, h1⟩ := hd.abs_apply_le p
  obtain ⟨h0', h1'⟩ := hd.abs_apply_le !₂[p 0, p 1, 0]
  simp only [chartBall]
  rw [(hb.apply_eq _ h0 h1).2, (hb.apply_eq _ h0' h1').2]
  simp [axisTurn, axisSquash]

/-- A straight ball and its half turn are puncture balls and balls with an axis. -/
theorem IsBaseBall.isPunctureBall_straightBall (hb : IsBaseBall o χ σ r φ₀)
    (hχ : IsEndChart V χ v) (hv : v ∈ V) (hk : k ∈ Ioc 0 (3 / 8)) (hh : ContDiff ℝ ∞ h)
    (hd : ∀ z, 0 < deriv h z) :
    (IsPunctureBall o V v (straightBall φ₀ k h) ∧ IsAxisBall o V v (straightBall φ₀ k h)) ∧
      IsPunctureBall o V v (straightBall φ₀ k h ∘ halfTurnAxis) ∧
      IsAxisBall o V v (straightBall φ₀ k h ∘ halfTurnAxis) := by
  rw [straightBall_comp_halfTurn]
  exact ⟨⟨hb.isPunctureBall_constBall hχ hv (isTurnData_const hk hh hd),
    hb.isAxisBall_chartBall (isTurnData_const hk hh hd) hχ hv⟩,
    hb.isPunctureBall_constBall hχ hv (isTurnData_const hk hh hd),
    hb.isAxisBall_chartBall (isTurnData_const hk hh hd) hχ hv⟩

variable [T2Space Sbar]

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- The top of a ball of two strands is no point of the link. -/
theorem top_notMem_of_strands {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}
    (hφ : InjOn φ standardBall) {X : Set (Sbar × ℝ)}
    (hX : X ∩ φ '' standardBall = φ '' (punctureStrands ∩ standardBall)) :
    φ !₂[0, 0, 3] ∉ X := by
  intro h
  have h3 : (!₂[0, 0, 3] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := fun i => by
    fin_cases i <;> simp
  obtain ⟨q, ⟨hq, hqb⟩, e⟩ := hX.subset ⟨h, mem_image_of_mem φ h3⟩
  rw [hφ hqb h3 e] at hq
  rcases hq with ⟨-, -, hq⟩ | ⟨-, -, hq⟩ <;> simp [abs_le] at hq <;> norm_num at hq

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- The link cut along the image of a set, and put back. -/
theorem union_image_inter {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ} {X : Set (Sbar × ℝ)}
    {P : Set (EuclideanSpace ℝ (Fin 3))} :
    (X \ φ '' standardBall ∪ φ '' (P ∩ standardBall)) ∩ φ '' standardBall =
        φ '' (P ∩ standardBall) ∧
      (X \ φ '' standardBall ∪ φ '' (P ∩ standardBall)) \ φ '' standardBall =
        X \ φ '' standardBall := by
  have hsub : φ '' (P ∩ standardBall) ⊆ φ '' standardBall := image_mono inter_subset_right
  exact ⟨by rw [union_inter_distrib_right, disjoint_sdiff_left.inter_eq, empty_union,
      inter_eq_left.2 hsub],
    by rw [union_sdiff_distrib, sdiff_idem, sdiff_eq_empty.2 hsub, union_empty]⟩

/-- **A triple in straight balls.**  A puncture triple is isotopic to one in all small straight
balls of a chart, by a change of parameters which keeps the ends and sends exactly the ends above
the ball above `3`. -/
theorem exists_straightTriple (H : Holes V) (v : V) {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}
    (hb : IsBaseBall o (H.chart v) σ r φ₀) {Lp Ll Lr : Link V}
    (hT : IsBallTriple o v.1 φ Lp Ll Lr) {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : Fin m → ℝ × ℝ → Sbar × ℝ} (hP : IsLinkParam V c a) (hL : Lp.1 = bandSystemSet c a) :
    ∃ (L : Link V) (c' : Fin n → ℝ × ℝ → Sbar × ℝ) (a' : Fin m → ℝ × ℝ → Sbar × ℝ),
      IsLinkParam V c' a' ∧ L.1 = bandSystemSet c' a' ∧ LinkClass.mk L = LinkClass.mk Lp ∧
      (∀ q : Fin m × Bool, endPoint (a' q.1) q.2 = endPoint (a q.1) q.2 ∧
        (3 < (a' q.1 (endFlip q.2 (0, 0))).2 ↔
          (φ !₂[0, 0, 3]).2 < (a q.1 (endFlip q.2 (0, 0))).2)) ∧
      ((v : Sbar), (3 : ℝ)) ∉ L.1 ∧
      ∀ᶠ k in 𝓝[>] (0 : ℝ), k ≤ 3 / 8 ∧ ∃ Xl Xr : Link V,
        IsBallTriple o v.1 (straightBall φ₀ k id) L Xl Xr ∧
          LinkClass.mk Xl = LinkClass.mk Ll ∧ LinkClass.mk Xr = LinkClass.mk Lr := by
  obtain ⟨hB, hLp, hl, hr, hl', hr'⟩ := hT
  -- the heights
  obtain ⟨g, hg, hB₁, hsnd⟩ := exists_push_isPunctureBall hB
  set φ₁ := Prod.map id g ∘ φ with hφ₁
  have hgi : Injective (Prod.map (id : Sbar → Sbar) g) :=
    injective_id.prodMap hg.strictMono.injective
  have himg : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), φ₁ '' S = Prod.map id g '' (φ '' S) :=
    fun S => image_comp _ _ S
  obtain ⟨L₁, hL₁, eL⟩ := exists_link_push hg Lp
  obtain ⟨Kl₁, hKl₁, eKl⟩ := exists_link_push hg Ll
  obtain ⟨Kr₁, hKr₁, eKr⟩ := exists_link_push hg Lr
  have hset₁ : L₁.1 ∩ φ₁ '' standardBall = φ₁ '' (punctureStrands ∩ standardBall) := by
    rw [hL₁, himg, himg, ← image_inter hgi, hLp]
  -- the resolutions in the squeezed balls
  obtain ⟨n₀, m₀, c₀, a₀, hP₀, e₀⟩ := L₁.2
  obtain ⟨a₁, j₁, j₂, η₁, η₂, lam, hlam, hne, hP₁, hset, hs₁, hs₂⟩ :=
    exists_isStrandEnd hB₁ hP₀ (e₀ ▸ hset₁)
  have hres : ∀ {e : ℝ}, |e| = 1 → ∀ K K₁ : Link V, K₁.1 = Prod.map id g '' K.1 →
      K.1 ∩ φ '' standardBall = φ '' (punctureResolution e ∩ standardBall) →
      Lp.1 \ φ '' standardBall = K.1 \ φ '' standardBall →
      ResolvesTo (fun s p => φ₁ (squeeze id s p)) L₁.1 e (LinkClass.mk K₁) := by
    intro e he K K₁ hK₁ hin hout
    refine resolvesTo_squeeze hB₁ hP₁ (e₀.trans hset.symm) hset₁ hne hlam hs₁ hs₂ he ?_ ?_
    · rw [hK₁, himg, himg, ← image_inter hgi, hin]
    · rw [hL₁, hK₁, himg, ← image_sdiff hgi, ← image_sdiff hgi, hout]
  -- the chart
  obtain ⟨Θ, ε, hΘ, hΘ0, hε, hlin⟩ := exists_linearise H v hb hB₁ hsnd
  set Φ : Sbar × ℝ → Sbar × ℝ := Prod.map (H.spread Θ 1) id with hΦ
  have hΦi : Injective Φ := (H.injective_spread hΘ 1).prodMap injective_id
  obtain ⟨L, hLs, eL'⟩ := exists_link_spread H hΘ hΘ0 L₁
  have hP₂ := H.isLinkParam_spread hΘ hΘ0 (hP.prodMap_id hg.1 hg.2.1) 1
  have hLset : L.1 = bandSystemSet (fun i => Φ ∘ (Prod.map id g ∘ c i))
      fun j => Φ ∘ (Prod.map id g ∘ a j) := by
    rw [hLs, hL₁, hL, TangleStack.bandSystemSet_comp, TangleStack.bandSystemSet_comp]
  have hfix : ∀ y, Φ ((v : Sbar), y) = ((v : Sbar), y) := fun y =>
    Prod.ext (H.spread_of_mem_set hΘ0 v.2 1) rfl
  have h3 : Prod.map id g (φ !₂[0, 0, 3]) = ((v : Sbar), (3 : ℝ)) := by
    refine Prod.ext ?_ ((hsnd _ (by simp)).trans (by simp))
    obtain ⟨ψ, hψh, -, hψ, hval, -⟩ := hB₁.2
    change (φ₁ !₂[0, 0, 3]).1 = _
    simpa [hval] using hψ
  refine ⟨L, _, _, hP₂, hLset, eL'.trans eL, fun q => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact H.spread_of_mem_set hΘ0 (fst_end hP q (s := 0) ⟨by norm_num, zero_le_one⟩).2 1
  · simp only [comp_apply, Prod.map_snd, id]
    conv_lhs => rw [show (3 : ℝ) = g (φ !₂[0, 0, 3]).2 from (congrArg Prod.snd h3).symm]
    exact hg.strictMono.lt_iff_lt
  · rw [hLs, ← hfix, hΦi.mem_set_image, ← h3]
    exact top_notMem_of_strands hB₁.1.2.2 hset₁
  -- the small straight balls
  set R := H.radius v with hR
  have hR0 : 0 < R := H.radius_pos v
  have hr0 := hb.radius_pos
  have hc : Tendsto (fun k : ℝ => k * r / R) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun k hk =>
      div_pos (mul_pos (mem_Ioi.1 hk) hr0) hR0⟩
    have : Tendsto (fun k : ℝ => k * r / R) (𝓝 0) (𝓝 (0 * r / R)) :=
      ((continuous_id.mul continuous_const).div_const R).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ k in 𝓝[>] (0 : ℝ), k ∈ Ioc (0 : ℝ) (3 / 8) ∧
      k * r / R ∈ Ioc (0 : ℝ) (min 1 (ε / 3)) :=
    Filter.Eventually.and (Ioc_mem_nhdsGT (by norm_num))
      (hc (Ioc_mem_nhdsGT (lt_min one_pos (by positivity))))
  filter_upwards [hsmall, hc.eventually (hres (e := 1) abs_one Ll Kl₁ hKl₁ hl hl'),
    hc.eventually (hres (e := -1) (by simp) Lr Kr₁ hKr₁ hr hr')] with k ⟨hk, hγ⟩
      ⟨X, hX, hXK⟩ ⟨Y, hY, hYK⟩
  set γ := k * r / R with hγdef
  have hid : TangleB.IsIncrDiffeo (id : ℝ → ℝ) :=
    ⟨contDiff_id, fun x => by simp, fun y => ⟨y, rfl⟩⟩
  have heq : EqOn (straightBall φ₀ k id) (Φ ∘ fun p => φ₁ (squeeze id γ p)) standardBall := by
    intro p hp
    have hq : ∀ i : Fin 3, |γ * p i| ≤ ε := fun i => by
      rw [abs_mul, abs_of_pos hγ.1]
      refine (mul_le_mul_of_nonneg_left (hp i) hγ.1.le).trans ?_
      linarith [hγ.2.trans (min_le_right (1 : ℝ) (ε / 3))]
    obtain ⟨-, hval⟩ := hlin (squeeze id γ p) (by simpa [squeeze] using hq 0)
      (by simpa [squeeze] using hq 1)
    rw [(hb.straightBall_apply hk (hp 0) (hp 1)).2]
    refine Prod.ext ?_ ?_
    · refine Eq.trans (congrArg (H.chart v).symm ?_) hval.symm
      have hγR : R * γ = k * r := by
        rw [hγdef]
        field_simp
      apply Complex.ext <;> simp [squeeze]
      · linear_combination -(σ * p 0) * hγR
      · linear_combination -(p 1) * hγR
    · refine Eq.trans ?_ (hsnd (squeeze id γ p) (by simpa [squeeze] using hp 2)).symm
      simp [squeeze]
  have hsq : ∀ p ∈ standardBall, squeeze id γ p ∈ standardBall := fun p hp i => by
    have hle : ∀ j, |γ * p j| ≤ 3 := fun j => by
      rw [abs_mul, abs_of_pos hγ.1]
      nlinarith [hp j, abs_nonneg (p j), hγ.2.trans (min_le_left (1 : ℝ) (ε / 3))]
    fin_cases i
    · simpa [squeeze] using hle 0
    · simpa [squeeze] using hle 1
    · simpa [squeeze] using hp 2
  have hstr := squeeze_mem_punctureStrands_iff hid (fun _ _ => rfl) hγ.1
  have hsqset : L₁.1 ∩ (fun p => φ₁ (squeeze id γ p)) '' standardBall =
      (fun p => φ₁ (squeeze id γ p)) '' (punctureStrands ∩ standardBall) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hx, p, hp, rfl⟩
      obtain ⟨q, ⟨hq, hqb⟩, e⟩ := hset₁.subset ⟨hx, mem_image_of_mem φ₁ (hsq p hp)⟩
      rw [hB₁.1.2.2 hqb (hsq p hp) e] at hq
      exact ⟨p, ⟨(hstr p).1 hq, hp⟩, rfl⟩
    · rintro _ ⟨p, ⟨hp, hpb⟩, rfl⟩
      exact ⟨(hset₁.symm.subset (mem_image_of_mem φ₁ ⟨(hstr p).2 hp, hsq p hpb⟩)).1,
        p, hpb, rfl⟩
  have hball : ∀ P : Set (EuclideanSpace ℝ (Fin 3)), straightBall φ₀ k id '' (P ∩ standardBall) =
      Φ '' ((fun p => φ₁ (squeeze id γ p)) '' (P ∩ standardBall)) := fun P => by
    rw [← image_comp]
    exact (heq.mono inter_subset_right).image_eq
  have hball' : straightBall φ₀ k id '' standardBall =
      Φ '' ((fun p => φ₁ (squeeze id γ p)) '' standardBall) := by
    rw [← image_comp]
    exact heq.image_eq
  obtain ⟨X', hX', eX⟩ := exists_link_spread H hΘ hΘ0 X
  obtain ⟨Y', hY', eY⟩ := exists_link_spread H hΘ hΘ0 Y
  refine ⟨hk.2, X', Y', ⟨((hb.isPunctureBall_straightBall (H.isEndChart v) v.2 hk contDiff_id
    fun z => by simp).1.1), ?_, ?_, ?_, ?_, ?_⟩, eX.trans (hXK.trans eKl),
    eY.trans (hYK.trans eKr)⟩
  · rw [hLs, hball', hball, ← image_inter hΦi, hsqset]
  · rw [hX', hball', hball, ← image_inter hΦi, hX, union_image_inter.1]
  · rw [hY', hball', hball, ← image_inter hΦi, hY, union_image_inter.1]
  · rw [hLs, hX', hball', ← image_sdiff hΦi, ← image_sdiff hΦi, hX, union_image_inter.2]
  · rw [hLs, hY', hball', ← image_sdiff hΦi, ← image_sdiff hΦi, hY, union_image_inter.2]

end Skein.RogerYang.Quantum
