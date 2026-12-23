import Canon.Bridge.Proofs.Skein.Marked.TrivialLoop
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Beside
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.CrossingTriples
import Canon.Lemmas.Skein.DiagramLoop
import Canon.Lemmas.Skein.Wall.Ambient
import Canon.Lemmas.Skein.Wall.Spectator
import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.Relations

/-!
# Trivial loops of framed tangles and of tangles of bands

A framed tangle with a trivial loop in a column is thickened to a tangle of bands with a trivial
loop in an oriented ball, and every union of a tangle of bands with a trivial loop arises in this
way, up to isotopy.

## Main results

* `Published3.Links.Tangles.exists_isTrivialLoopUnion`
* `Published3.Links.Tangles.exists_isStatedTrivialLoop`
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon hiding planePoint
open Canon.Skein Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- An isotopy of the thickened surface with support in the interior. -/
theorem isInteriorDiffeotopy_of_isCompact {Ψ : ℝ → F × ℝ → F × ℝ}
    (hs : ContMDiff (𝓘(ℝ).prod thickeningModel) thickeningModel ∞ fun q : ℝ × F × ℝ => Ψ q.1 q.2)
    (hb : ∀ u, Bijective (Ψ u) ∧ ∀ x, Bijective (mfderiv thickeningModel thickeningModel (Ψ u) x))
    (h0 : ∀ x, Ψ 0 x = x) {C : Set (F × ℝ)} (hC : ∀ x ∈ C, (𝓡∂ 2).IsInteriorPoint x.1)
    (hfix : ∀ u, ∀ x ∉ C, Ψ u x = x) : Skein.IsInteriorDiffeotopy thickeningModel Ψ where
  contMDiff := hs
  zero := funext h0
  injective u _ := (hb u).1.1
  injective_mfderiv u _ x := ((hb u).2 x).1
  isInteriorPoint u _ x hx := by
    have h1 : x ∈ C := by_contra fun h => hx (hfix u x h)
    have h2 : Ψ u x ∈ C := by_contra fun h => hx ((hb u).1.1 (hfix u _ h))
    exact ⟨Skein.Height.mem_interior_prod_real_iff.2 (hC x h1),
      Skein.Height.mem_interior_prod_real_iff.2 (hC _ h2)⟩

/-- A tangle of bands with a tilted annulus in a ball which misses it. -/
theorem exists_union_tiltedBand {o : Manifold.Orientation (𝓡∂ 2) F} {X : Set F} {L : Type*}
    (T : Skein.StatedTangle (𝓡∂ 2) X L) {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ}
    (hφ : Skein.IsOrientedBall (Skein.thickenedOrientation o) φ)
    (hd : Disjoint (φ '' Skein.standardBall) T.1.1) (θ : ℝ) :
    ∃ U : Skein.StatedTangle (𝓡∂ 2) X L,
      U.1 = (T.1.1 ∪ φ '' Skein.bandSet (fun _ : Fin 1 => Skein.tiltedBand θ), T.1.2) := by
  obtain ⟨n, m, c, a, σ, hca, hB, he⟩ := T.2
  have hset : Skein.bandSet (fun _ : Fin 1 => φ ∘ Skein.tiltedBand θ) =
      φ '' Skein.bandSet fun _ : Fin 1 => Skein.tiltedBand θ :=
    Skein.bandSet_comp φ fun _ : Fin 1 => Skein.tiltedBand θ
  refine ⟨⟨(T.1.1 ∪ φ '' Skein.bandSet fun _ : Fin 1 => Skein.tiltedBand θ, T.1.2), _, _, _, a, σ,
    hca.append_closed (Skein.SkeinModule.isBandFamily_comp_tiltedBand hφ θ) ?_, ?_, he⟩, rfl⟩
  · rw [← hB]
    exact (hd.mono_left (hset.subset.trans
      (image_mono (Skein.bandSet_tiltedBand_subset_standardBall θ)))).symm
  · rw [Skein.bandSystemSet_append_closed, ← hB]
    exact congrArg (T.1.1 ∪ ·) hset.symm

variable [T2Space F]

/-- **A trivial loop thickens to a trivial loop.** -/
theorem exists_isTrivialLoopUnion (o : Manifold.Orientation (𝓡∂ 2) F)
    {β α : Canon.Skein.StatedTangle F} (h : IsStatedTrivialLoop o.toOther β α) :
    ∃ T T' : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ,
      Represents β T ∧ Represents α T' ∧ Skein.StatedTangle.IsTrivialLoopUnion o T T' := by
  obtain ⟨ψ, c, ρ, hψ, hK, hα⟩ := h
  have hρ := hK.1
  have hm := hψ.isPlaneChartMap
  have hc : c ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hK.2.1], by linarith [hK.2.2.1]⟩
  -- the loop is made smaller
  set ψ₁ : EuclideanSpace ℝ (Fin 2) → F := fun v => ψ (0 + (1 / 2 : ℝ) • v) with hψ₁def
  have hψ₁ : IsPositivePlaneChart o.toOther ψ₁ := isPositivePlaneChart_subChart hψ 0 one_half_pos
  set γ := unknotLoop ψ₁ c ρ
  have hγ := range_unknotLoop ψ₁ c ρ
  have hoff : ∀ t, (γ t).proj ∉ β.image := fun t ht => by
    obtain ⟨p, ⟨-, hp⟩, e⟩ := hγ.le ⟨t, rfl⟩
    refine hK.2.2.2.notMem_of_mem_left ht ⟨!₂[p 0 / 2, p 1 / 2, p 2], fun i => ?_, ?_⟩
    · have hp' : ∀ j, |p j / 2| < 1 := fun j => by
        rw [abs_div, abs_two]
        linarith [hp j]
      fin_cases i
      exacts [hp' 0, hp' 1, hp 2]
    · refine Eq.trans ?_ (congrArg Bundle.TotalSpace.proj e)
      refine Prod.ext (congrArg ψ ?_) rfl
      ext i
      fin_cases i <;> simp [planePoint, div_eq_inv_mul]
  have hT := β.isTangle_withLoop (isFramedLinkBand_unknotLoop hψ₁.isPlaneChartMap c hρ.ne')
    (fun _ => hc) (fun _ => hm.isInteriorPoint _) hoff
  set δ := Canon.Skein.StatedTangle.ofStrands (β.withLoop γ) hT β.state
  obtain ⟨hsupp, hends⟩ := β.support_withLoop hT
  have hsupp' : δ.support = β.support ∪
      columnPiece (ψ₁ ∘ planePoint) c ρ (unknotModel ∩ modelBox) := hsupp.trans (congrArg _ hγ)
  have hiso : α.IsIsotopic δ := isIsotopic_subColumn hψ hK (w := 0) (z := 0) (η := 1 / 2) (k := 1)
    (by norm_num) one_pos (fun i => by norm_num) (by norm_num) hα.1
    (by simpa [columnEnds] using hα.2)
    (by rwa [mul_zero, add_zero, mul_one]) hends
  -- ribbons
  obtain ⟨C₀, hC₀, s₀⟩ := exists_isCompact_support β
  obtain ⟨C₁, hC₁, s₁⟩ := exists_isCompact_support δ
  obtain ⟨w, E, hE, hw⟩ := exists_isFlowOut (hC₀.union hC₁)
  have w₀ : ∀ p ∈ β.support, w p.proj.1 = 1 := fun p hp => hw _ (.inl (s₀ p hp))
  obtain ⟨hemb, -⟩ := isOpenEmbedding_columnChart (c := c) hm hρ.ne'
  have hQ : IsClosed (column (ψ ∘ planePoint) c ρ '' midCube) :=
    (isCompact_midCube.image hemb.continuous).isClosed
  have hU : IsOpen (column (ψ ∘ planePoint) c ρ '' modelBox) := hemb.isOpenMap _ (by
    have : modelBox = ⋂ i : Fin 3, {p : EuclideanSpace ℝ (Fin 3) | |p i| < 1} := by
      ext; simp [modelBox]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const)
  obtain ⟨r, ⟨T, hT, eT⟩, ⟨T', hT', eT'⟩, hdisj, hr⟩ :=
    ((hE.eventually_isThickening β w₀).and ((hE.eventually_isThickening δ
      fun p hp => hw _ (.inr (s₁ p hp))).and
      ((hE.eventually_disjoint_ribbon β w₀ hU hQ (image_mono midCube_subset_modelBox)).and
        (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num))))).exists
  have hr0 : 0 < r := hr.1
  -- the ball in the column
  set χ := column ((fun v => ψ (0 + (1 / 6 : ℝ) • v)) ∘ planePoint) c (2 * r * ρ) with hχ
  have hball : Skein.IsOrientedBall (Skein.thickenedOrientation o) χ :=
    isOrientedBall_column o (isPositivePlaneChart_subChart hψ 0 (by norm_num)) c (by positivity)
  have hmiss : Disjoint (χ '' Skein.standardBall) T.1.1 := by
    have hβ : β.support ⊆ {p ∈ β.support | p.proj ∉ column (ψ ∘ planePoint) c ρ '' modelBox} :=
      fun p hp => ⟨hp, hK.2.2.2.notMem_of_mem_left (mem_image_of_mem _ hp)⟩
    rw [eT]
    refine (hdisj.mono (ribbon_mono E r hβ) ?_).symm
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨!₂[q 0 / 6, q 1 / 6, 2 * r * q 2], fun i => ?_, ?_⟩
    · have h6 : ∀ j, |q j / 6| ≤ 3 / 4 := fun j => by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        linarith [hq j]
      have h2 : |2 * r * q 2| ≤ 3 / 4 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * r)]
        nlinarith [hq 2, hr.2, abs_nonneg (q 2)]
      fin_cases i
      exacts [h6 0, h6 1, h2]
    · refine Prod.ext (congrArg ψ ?_) ?_
      · ext i
        fin_cases i <;> simp [planePoint, div_eq_inv_mul]
      · simp [column, hχ]
        ring
  have hannulus : T'.1 = (T.1.1 ∪ χ '' Skein.bandSet fun _ : Fin 1 =>
      Skein.tiltedBand (Real.pi / 2), T.1.2) := by
    rw [eT', eT]
    refine Prod.ext ?_ (funext fun l => ?_)
    · show ribbon E r δ.support = _
      rw [hsupp', ribbon_union, hE.ribbon_columnPiece, Skein.bandSet_tiltedBand_pi_div_two]
      refine congrArg _ (Subset.antisymm ?_ ?_)
      · rintro _ ⟨_, ⟨p, ⟨⟨hp, hp2⟩, -⟩, s, hs, rfl⟩, rfl⟩
        refine ⟨!₂[3 * p 0, 3 * p 1, s / 2], ⟨?_, ?_⟩, Prod.ext (congrArg ψ ?_) ?_⟩
        · show 3 * p 0 * (3 * p 0) + 3 * p 1 * (3 * p 1) = 9 / 4
          linear_combination 9 * hp
        · show |s / 2| ≤ 1 / 2
          rw [abs_div, abs_two]
          linarith [abs_le.2 hs]
        · ext i
          fin_cases i <;> simp [planePoint, vertical] <;> ring
        · simp [column, hχ, vertical, hp2]
          ring
      · rintro _ ⟨p, ⟨hp, hp2⟩, rfl⟩
        have hp2' := abs_le.1 hp2
        have h3 : ∀ x y : ℝ, x * x + y * y = 9 / 4 → |x / 3| < 1 := fun x y h => by
          rw [abs_lt]
          constructor <;> nlinarith [mul_self_nonneg y]
        refine ⟨!₂[p 0 / 3, p 1 / 3, 0] + (r * (2 * p 2)) • vertical, ⟨_, ⟨⟨?_, rfl⟩, fun i => ?_⟩,
          2 * p 2, ⟨by linarith [hp2'.1], by linarith [hp2'.2]⟩, rfl⟩, Prod.ext (congrArg ψ ?_) ?_⟩
        · show (p 0 / 3) ^ 2 + (p 1 / 3) ^ 2 = 1 / 4
          linear_combination hp / 9
        · fin_cases i
          · exact h3 _ _ hp
          · exact h3 _ _ (by rwa [add_comm] at hp)
          · simp
        · ext i
          fin_cases i <;> simp [planePoint, vertical] <;> ring
        · simp [column, hχ, vertical]
          ring
    · exact ribbonEnds_of_agrees (M := unknotModel) hψ₁.isPlaneChartMap
        ⟨hsupp', by simpa [columnEnds] using hends⟩ l
  obtain ⟨U, hU⟩ := exists_union_tiltedBand T hball hmiss 0
  refine ⟨T, U, hT.represents, .of_isIsotopic hiso (hT'.represents.congr (Quot.sound
    (Skein.StatedTangle.isotopicB_of_union_tiltedBand hball hmiss hannulus hU))), χ, hball, hmiss,
    ?_, ?_⟩
  · rw [hU, Skein.bandSet_tiltedBand_zero]
  · rw [hU]

/-- **A union with a trivial loop comes from a trivial loop of framed tangles.** -/
theorem exists_isStatedTrivialLoop (o : Manifold.Orientation (𝓡∂ 2) F)
    {T T' : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ}
    (h : Skein.StatedTangle.IsTrivialLoopUnion o T T') :
    ∃ β α : Canon.Skein.StatedTangle F, Represents β T ∧ Represents α T' ∧
      IsStatedTrivialLoop o.toOther β α := by
  obtain ⟨φ, hφ, hdis, hT', hends⟩ := h
  -- the ball is moved into a column
  obtain ⟨ψ₀, c₀, ρ, Ψ, hψ₀, hρ, h0, h1, hchart, hΨs, hΨb, hΨ0, ⟨C, -, hCi, hfix⟩, hΨ⟩ :=
    exists_isotopy_ball_column o ⊤ (subset_univ _) (isOrientedBall_comp_cubeMap hφ)
  have hΨ' : EqOn (Ψ 1 ∘ φ) (trivialBall ψ₀ c₀ ρ) Skein.standardBall := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := exists_mem_smul_cubeMap hq
    rw [comp_apply, hΨ p hp, trivialBall, smul_smul]
    norm_num
  have hI := isInteriorDiffeotopy_of_isCompact hΨs hΨb hΨ0 hCi hfix
  obtain ⟨T₁, hcl, hT₁, hE₁⟩ := T.exists_isotopicB_image hI
  obtain ⟨T₁', hcl', hT₁', hE₁'⟩ := T'.exists_isotopicB_image hI
  set χ := trivialBall ψ₀ c₀ ρ with hχ
  have hball := isOrientedBall_trivialBall o hchart
  have hdis₁ : Disjoint (χ '' Skein.standardBall) T₁.1.1 := by
    rw [← hΨ'.image_eq, image_comp, hT₁]
    exact (disjoint_image_iff (hΨb 1).1.1).2 hdis
  have hset : T₁'.1 = (T₁.1.1 ∪ χ '' Skein.bandSet fun _ : Fin 1 => Skein.tiltedBand 0, T₁.1.2) :=
    Prod.ext (by
      rw [hT₁', hT', image_union, hT₁, Skein.bandSet_tiltedBand_zero,
        ← (hΨ'.mono Skein.standardAnnulus_subset_standardBall).image_eq, image_comp])
      (hE₁'.trans (hends.trans hE₁.symm))
  -- the annulus is turned upright, the ends are pushed
  obtain ⟨U, hU⟩ := exists_union_tiltedBand T₁ hball hdis₁ (Real.pi / 2)
  obtain ⟨n, m, c, a, σ, hca, hB, he⟩ := T₁.2
  obtain ⟨A, hA, hAp, hA0, -, hAg⟩ := exists_push_disjoint hca
    (Skein.isCompact_standardBall.image hball.1.continuous).isClosed (hB ▸ hdis₁.symm)
  set g : Fin 1 → ℝ × ℝ → F × ℝ := fun _ q => χ (Skein.tiltedBand (Real.pi / 2) q) with hg
  have hgb := Skein.SkeinModule.isBandFamily_comp_tiltedBand hball (Real.pi / 2)
  have hgset : Skein.bandSet g =
      χ '' Skein.bandSet fun _ : Fin 1 => Skein.tiltedBand (Real.pi / 2) :=
    Skein.bandSet_comp χ fun _ : Fin 1 => Skein.tiltedBand (Real.pi / 2)
  have hp : ∀ u ∈ Icc (0 : ℝ) 1, Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F)
      (Fin.append c g) (A u) := fun u hu => (hAp u hu).1.append_closed hgb
    ((hAp u hu).2.mono_right (hgset.subset.trans
      (image_mono (Skein.bandSet_tiltedBand_subset_standardBall _))))
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have iso₁ : T₁.IsotopicB (Skein.StatedTangle.ofParam (hAp 1 i1).1 σ) :=
    ⟨n, m, fun _ => c, A, σ, hA, fun u hu => (hAp u hu).1, by
      rw [hA0]
      exact Prod.ext hB he, rfl⟩
  have iso₂ : U.IsotopicB (Skein.StatedTangle.ofParam (hp 1 i1) σ) :=
    ⟨n + 1, m, fun _ => Fin.append c g, A, σ, hA.append_closed fun i =>
      (hgb.1 i).comp contDiff_snd.contMDiff, hp, by
      rw [hA0, hU, Skein.bandSystemSet_append_closed, hgset, hB, he], rfl⟩
  refine ⟨squashedCore (hAp 1 i1).1 hAg σ, squashedCore (hp 1 i1) hAg σ,
    (represents_squashedCore _ _ _).congr (Quot.sound (hcl.trans iso₁)).symm,
    (represents_squashedCore _ _ _).congr (Quot.sound (hcl'.trans
      ((Skein.StatedTangle.isotopicB_of_union_tiltedBand hball hdis₁ hset hU).trans
        iso₂))).symm, ?_⟩
  -- the column
  have hψ := hψ₀.pushOpens
  set ψ : EuclideanSpace ℝ (Fin 2) → F := Subtype.val ∘ ψ₀ with hψdef
  have hχv : ∀ q : EuclideanSpace ℝ (Fin 3), |q 2| < 3 / 4 → χ q =
      (ψ ((1 / 3 : ℝ) • planePoint q),
        Real.log ((c₀ + ρ * (q 2 / 3)) / (1 - (c₀ + ρ * (q 2 / 3))))) := by
    intro q hq
    have h3 : |(1 / 3 : ℝ) * q 2| < 1 / 4 := by
      rw [abs_mul]
      norm_num
      linarith
    refine Prod.ext (congrArg ψ ?_) ?_
    · ext i
      fin_cases i <;> simp [planePoint]
    · simp only [hχ, trivialBall, columnChart, PiLp.smul_apply, smul_eq_mul,
        StatedClosed.squeeze_eq_self h3]
      simp [div_eq_inv_mul]
  have hc₀ : c₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨ψ, c₀, ρ / 6, hψ, ⟨by positivity, by linarith, by linarith, disjoint_left.2 ?_⟩, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, ez⟩
    obtain ⟨y, hy, ey⟩ := exists_of_mem_support_squashedCore _ _ _ hz
    have hp2 := abs_lt.1 (hp 2)
    set q : EuclideanSpace ℝ (Fin 3) := !₂[3 * p 0, 3 * p 1, p 2 / 2] with hq
    have hq2 : |q 2| < 3 / 4 := by
      show |p 2 / 2| < 3 / 4
      rw [abs_lt]
      constructor <;> linarith
    refine (hAp 1 i1).2.notMem_of_mem_left hy ⟨q, fun i => ?_, ?_⟩
    · have h3 : ∀ j, |3 * p j| ≤ 3 := fun j => by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        linarith [hp j]
      fin_cases i
      exacts [h3 0, h3 1, hq2.le.trans (by norm_num)]
    · have h1 : Prod.map id (squash 1) (χ q) = Prod.map id (squash 1) y := by
        rw [ey, ← ez, hχv q hq2]
        refine Prod.ext (congrArg ψ ?_) ?_
        · ext i
          fin_cases i <;> simp [planePoint, hq]
        · refine (squash_one_log_div ?_).trans ?_
          · show c₀ + ρ * (p 2 / 2 / 3) ∈ Ioo (0 : ℝ) 1
            constructor <;> nlinarith
          · show c₀ + ρ * (p 2 / 2 / 3) = c₀ + ρ / 6 * p 2
            ring
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h1
      exact Prod.ext e1 ((strictMono_of_deriv_pos (deriv_squash_pos 1)).injective e2)
  · rw [← range_unknotLoop]
    have hl : ∀ t, crossFrame 1 (fun s => (Prod.map id (squash 1) ∘ g 0) (t, s)) =
        unknotLoop ψ c₀ (ρ / 6) t := fun t => by
      have hf : ∀ s : ℝ, |s| < 3 / 2 → (Prod.map id (squash 1) ∘ g 0) (t, s) =
          (ψ (DiscCircle.planeCircle t), c₀ + ρ / 6 * s) := fun s hs => by
        have hs2 : |s / 2| < 3 / 4 := by
          rw [abs_div, abs_two]
          linarith
        obtain ⟨s1, s2⟩ := abs_lt.1 hs
        have e := hχv (Skein.tiltedBand (Real.pi / 2) (t, s)) (by
          rw [Skein.tiltedBand_pi_div_two]
          exact hs2)
        rw [Skein.tiltedBand_pi_div_two] at e
        show Prod.map id (squash 1) (χ (Skein.tiltedBand (Real.pi / 2) (t, s))) = _
        rw [Skein.tiltedBand_pi_div_two, e]
        refine Prod.ext (congrArg ψ ?_) ?_
        · ext i
          fin_cases i <;> simp [planePoint, DiscCircle.planeCircle, Canon.planePoint] <;> ring
        · refine (squash_one_log_div ?_).trans ?_
          · show c₀ + ρ * (s / 2 / 3) ∈ Ioo (0 : ℝ) 1
            constructor <;> nlinarith
          · show c₀ + ρ * (s / 2 / 3) = c₀ + ρ / 6 * s
            ring
      refine Skein.MarkedBridge.framedPoint_ext ?_ ?_
      · exact (hf 0 (by norm_num)).trans (by simp [unknotLoop, vertPoint])
      · refine (vector_crossFrame_of_vertical (h := fun s => c₀ + ρ / 6 * s) (d := ρ / 6)
          (eventually_of_mem (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos)
            fun s hs => hf s (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)) ?_ 1).trans ?_
        · simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (ρ / 6)).const_add c₀
        · rw [one_mul]
          rfl
    ext z
    constructor
    · rintro (hz | hz)
      · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
        induction i using Fin.addCases with
        | left i =>
          refine .inl (.inl (mem_iUnion.2 ⟨i, t, ?_⟩))
          exact congrArg (fun f => crossFrame 1 fun s => (Prod.map id (squash 1) ∘ f) (t, s))
            (Fin.append_left c g i).symm
        | right i =>
          refine .inr ⟨t, (hl t).symm.trans ?_⟩
          rw [Subsingleton.elim i 0]
          exact congrArg (fun f => crossFrame 1 fun s => (Prod.map id (squash 1) ∘ f) (t, s))
            (Fin.append_right c g 0).symm
      · exact .inl (.inr hz)
    · rintro ((hz | hz) | ⟨t, rfl⟩)
      · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
        exact .inl (mem_iUnion.2 ⟨Fin.castAdd 1 i, t,
          congrArg (fun f => crossFrame 1 fun s => (Prod.map id (squash 1) ∘ f) (t, s))
            (Fin.append_left c g i)⟩)
      · exact .inr hz
      · exact .inl (mem_iUnion.2 ⟨Fin.natAdd n 0, t, (congrArg (fun f => crossFrame 1 fun s =>
          (Prod.map id (squash 1) ∘ f) (t, s)) (Fin.append_right c g 0)).trans (hl t)⟩)
  · simp only [columnEnds, image_empty, union_empty]
    rfl

end Published3.Links.Tangles
