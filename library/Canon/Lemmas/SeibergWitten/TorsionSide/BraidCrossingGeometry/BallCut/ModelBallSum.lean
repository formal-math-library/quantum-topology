/-
The smoothed link at a box as a link whose sum at two balls is the filled link.
-/
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.BallSum
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.GermTube
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.ModelBalls
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.ModelConnected
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.ModelGraft

/-!
# The sum at a box

Let `L₁` run in a squeezed window along the turns of the model, through the two poles at unit
speed, and agree outside it with a link `L` that crosses the window in the straight strands, and
let `G` fill the crossing circle along its parallel.  Then the graft of the model shows the
filled manifold as the sum at two balls of the manifold, `L₁` going to the image of `L`.

## Main results

* `SeibergWitten.TorsionSide.BallCut.SqueezedBox.exists_ballSum`: that sum.
-/

open Set Filter Knot Kirby.CrossingCircle
open scoped ContDiff Topology Manifold

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The sign of the pole `j`. -/
def poleSign : Fin 2 → ℝ :=
  ![1, -1]

theorem poleSign_mem (j : Fin 2) : poleSign j = 1 ∨ poleSign j = -1 := by
  fin_cases j <;> simp [poleSign]

theorem poleChart_neg_sign (τ s : ℝ) (X : ℝ × ℂ) :
    poleChart τ (-s) X = poleChart τ s (Tube.discConj X) := by
  simp [poleChart, polePoint, Tube.discConj, sizeSq]

namespace SqueezedBox

variable {Φ : ℝ × ℂ → M} {k k' : ℝ × ℂ → ℝ × ℂ} (S : SqueezedBox Φ k k')
include S

omit [T2Space M] in
/-- One of the two orientations of the charts at the poles agrees with a given one at both. -/
theorem exists_preservesAt_poleChart (o : Manifold.Orientation (𝓡 3) M) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ j, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o
        (fun X => Φ (k (poleChart (poleSign j) s X))) 0 := by
  set std := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex
  have hloc : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun p => Φ (k p)) p := fun p =>
    (S.isLocalDiffeomorphAt_squeeze p).comp (𝓡 3) M (S.isLocalDiffeomorphAt_box (S.mem_window p))
  have hle : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hclopen : ∀ o' : Manifold.Orientation (𝓡 3) M,
      IsClopen {p | std.PreservesAt o' (fun p => Φ (k p)) p} := fun o' =>
    ⟨isClosed_of_closure_subset fun p hp =>
      Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt hle (hloc p) hp,
      isOpen_iff_mem_nhds.2 fun p hp => hp.eventually ((hloc p).contMDiffAt.of_le hle)⟩
  have hbij := ((hloc 0).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hstep : ∀ o' : Manifold.Orientation (𝓡 3) M, std.PreservesAt o' (fun p => Φ (k p)) 0 →
      ∀ j, std.PreservesAt o' (fun X => Φ (k (poleChart (poleSign j) (-1) X))) 0 := by
    intro o' h0 j
    have huniv := (hclopen o').eq_univ ⟨0, h0⟩
    have hpole : std.PreservesAt std (poleChart (poleSign j) (-1)) 0 :=
      Manifold.Orientation.preservesAt_ofModel_of_det_pos _
        (by have := det_fderiv_poleChart_mul_neg (poleSign_mem j) (Or.inr rfl) 0; linarith)
    have hgp : poleChart (poleSign j) (-1) 0 ∈ {p | std.PreservesAt o' (fun p => Φ (k p)) p} :=
      huniv ▸ mem_univ _
    exact Manifold.Orientation.PreservesAt.comp (g := fun p => Φ (k p)) hgp hpole
      ((hloc _).contMDiffAt.mdifferentiableAt (by simp))
      ((contDiff_poleChart (Or.inr rfl)).differentiable (by simp) _).mdifferentiableAt
  rcases Manifold.Orientation.preservesAt_or_neg std o hbij with h | h
  · exact ⟨-1, Or.inr rfl, hstep o h⟩
  · refine ⟨1, Or.inl rfl, fun j => ?_⟩
    have hneg := hstep (-o) h j
    have hconj := Manifold.Orientation.preserves_ofModel_continuousLinearEquiv Tube.discConj
      Manifold3.stdOrientationRealComplex (0 : ℝ × ℂ)
    rw [Tube.map_discConj_stdOrientationRealComplex, ← Manifold.Orientation.neg_ofModel] at hconj
    have hg : (-std).PreservesAt o (fun X => Φ (k (poleChart (poleSign j) (-1) X)))
        (Tube.discConj 0) := by
      rw [map_zero]
      exact Manifold.Orientation.preservesAt_neg_left_iff.2 hneg
    have := Manifold.Orientation.PreservesAt.comp
      (g := fun X => Φ (k (poleChart (poleSign j) (-1) X))) hg hconj
      (((hloc _).contMDiffAt.comp _ (contDiff_poleChart (Or.inr rfl)).contDiffAt.contMDiffAt
        ).mdifferentiableAt (by simp))
      Tube.discConj.differentiableAt.mdifferentiableAt
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun X => ?_)
    show Φ (k (poleChart _ (-1) (Tube.discConj X))) = _
    rw [← poleChart_neg_sign, neg_neg]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- **The filled manifold is the sum at two balls.**  Outside a compact part of the window the
map is the given one, and that outside lies outside the balls. -/
theorem exists_ballSum {n n₁ n' : ℕ} {L : Link (𝓡 3) M n} {L₁ : Link (𝓡 3) M n₁}
    {o : Manifold.Orientation (𝓡 3) M} (T₀ : Tube L₁) (hT₀ : T₀.PreservesOrientation o)
    (hline : ∀ p, Φ (k p) ∈ L.carrier ↔ p.2 = 1 ∨ p.2 = -1)
    {e : ℝ} (he : 0 < e) (he5 : e ≤ 1 / 5)
    (hdec : ∀ W, 0 ≤ W → deriv (turnHeightSq e) W < 0)
    (hturn : ∀ p, Φ (k p) ∈ L₁.carrier ↔ p ∈ modelTurns e)
    (hout : L₁.carrier \ Φ '' window = L.carrier \ Φ '' window)
    (comp : Fin 2 → Fin n₁) (base : Fin 2 → ℝ)
    (hapart : comp 0 = comp 1 → ∀ z : ℤ, 1 < |base 1 - base 0 + z * (2 * Real.pi)|)
    (haxis : ∀ j s, (s = 1 ∨ s = -1) → ∀ᶠ x : ℝ in 𝓝 0,
      L₁ (comp j) (base j + x) = Φ (k (poleChart (poleSign j) s (x, 0))))
    {oY : Manifold.Orientation (𝓡 3) Y} {G : M → Y} {K : Link (𝓡 3) Y 1} (τ : Tube K)
    {s₁ s₂ : ℤˣ} (hinj : InjOn G (Φ '' crossingCircle)ᶜ)
    (hloc : ∀ x ∉ Φ '' crossingCircle, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x)
    (hor : ∀ x ∉ Φ '' crossingCircle, o.PreservesAt oY G x)
    (hGC : G '' (Φ '' crossingCircle)ᶜ = (K.complement : Set Y))
    (hformula : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → G (Φ (tubeCoord (t, w))) =
      τ 0 (((s₁ : ℤ) : ℝ) * Complex.arg w,
        ‖w‖ • Complex.exp ((((s₂ : ℤ) : ℝ) * t : ℝ) * Complex.I)))
    {L' : Link (𝓡 3) Y n'} (hL' : L'.carrier = G '' L.carrier) :
    ∃ (T : Tube L₁) (Sum : BallSum T o L' oY), T.PreservesOrientation o ∧ Sum.comp = comp ∧
      ∃ Kc : Set M, IsCompact Kc ∧ Kc ⊆ Φ '' window ∧
        ∀ x ∉ Kc, x ∈ Sum.outside ∧ Sum.toFun x = G x := by
  obtain ⟨B, hB⟩ := exists_modelRatio_of_ge he he5 hdec
  obtain ⟨s, hs, hor'⟩ := S.exists_preservesAt_poleChart o
  obtain ⟨T, hT, δ₀, hδ₀, hgerm⟩ := exists_germTube T₀ hT₀
    (fun j X => Φ (k (poleChart (poleSign j) s X))) comp base (fun _ => 1) (fun _ => one_pos)
    (fun j => (isLocalDiffeomorphAt_poleChart (poleSign_mem j) hs 0).comp (𝓡 3) M
      ((S.isLocalDiffeomorphAt_squeeze _).comp (𝓡 3) M (S.isLocalDiffeomorphAt_box (S.mem_window _))))
    hor' (fun i j hij => by
      refine or_iff_not_imp_left.2 fun h z hz => ?_
      rw [not_ne_iff] at h
      fin_cases i <;> fin_cases j <;> first | exact hij rfl | skip
      · have := hapart h z
        simp only [Fin.zero_eta, Fin.mk_one] at hz
        rw [show base 1 - base 0 + z * (2 * Real.pi) = 0 by linarith, abs_zero] at this
        linarith
      · have := hapart h.symm (-z)
        simp only [Fin.zero_eta, Fin.mk_one] at hz
        rw [show base 1 - base 0 + ((-z : ℤ) : ℝ) * (2 * Real.pi) = 0 by push_cast; linarith,
          abs_zero] at this
        linarith)
    fun j => (haxis j s hs).mono fun x hx => by simpa using hx.symm
  simp only [one_mul] at hgerm
  set R := max (max 8 B) (1 / (2 * δ₀))
  have hR8 : 8 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hRB : B ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR0 : 0 < R := by linarith
  set d := ballScale R with hdR
  have hd0 : 0 < d := ballScale_pos hR0
  have hd : d ≤ δ₀ := by
    have h := (div_le_iff₀ (by positivity)).1 (le_max_right (max 8 B) (1 / (2 * δ₀)))
    rw [hdR, ballScale, div_le_iff₀ (shellRadius_pos hR0)]
    nlinarith [four_mul_le_shellRadius hR0]
  have hchart : ∀ j X, sizeSq X ≤ 4 →
      ballChart T (comp j) (base j) d X = Φ (k (poleChart (poleSign j) s (d • X))) := by
    intro j X hX
    refine (hgerm d ⟨hd0, hd⟩ j X ?_).symm
    have h : X.1 ^ 2 + ‖X.2‖ ^ 2 ≤ 4 := hX
    rw [Prod.norm_def, Real.norm_eq_abs]
    refine max_le (abs_le.2 ⟨?_, ?_⟩) ?_ <;>
      nlinarith [norm_nonneg X.2, sq_nonneg X.1, sq_nonneg ‖X.2‖]
  have hchartim : ∀ j (A : Set (ℝ × ℂ)), (∀ X ∈ A, sizeSq X ≤ 4) →
      ballChart T (comp j) (base j) d '' A =
        (fun p => Φ (k p)) '' ((fun X => poleChart (poleSign j) s (d • X)) '' A) := fun j A hA => by
    rw [image_image]
    exact image_congr fun X hX => hchart j X (hA X hX)
  have hM : ∀ f, |turnAngle R f| < 2 * Real.pi →
      0 < modelRatio e R f ∧ ContDiffAt ℝ ∞ (modelRatio e R) f := fun f hf =>
    ⟨modelRatio_pos he he5 hdec (by linarith) hf, contDiffAt_modelRatio he he5 hdec (by linarith) hf⟩
  have hcore : ∀ x ∉ Φ '' crossingCircle, ∀ t, G x ≠ τ 0 (t, 0) := fun x hx t he => by
    have hmem : G x ∈ (K.complement : Set Y) := hGC ▸ mem_image_of_mem G hx
    exact (Link.mem_complement K (G x)).1 hmem 0 t ((τ.core 0 t).symm.trans he.symm)
  have hE : IsFilling (fun p => G (Φ (k p))) (τ 0) s₁ s₂ :=
    S.isFilling hinj hloc (τ.isLocalDiffeomorphAt_self 0)
      (τ.periodic 0) hformula hcore fun t t' h => τ.exists_int_of_apply_eq h
  set g := modelGraft Φ k k' G (τ 0) e R ((s₁ : ℤ) : ℝ)
  obtain ⟨K₀, hK₀, hK₀w, hfar⟩ := S.exists_compact_eq (Y := Y)
  obtain ⟨heq, -, hper⟩ := hfar e R (by linarith) G (τ 0) ((s₁ : ℤ) : ℝ)
  have hhalf : ∀ x, x ∉ ⋃ j, ballChart T (comp j) (base j) d '' {X | sizeSq X ≤ 1 / 4} →
      ∀ p, p ∉ sumDomain R → x ≠ Φ (k p) := by
    rintro x hx p hp rfl
    obtain ⟨τ', hτ', X, hX, rfl⟩ := exists_poleChart_of_notMem_sumDomain (by linarith) hs hp
    have hX' : X ∈ {X | sizeSq X ≤ 1 / 4} := hX
    rcases hτ' with rfl | rfl
    · exact hx (mem_iUnion.2 ⟨0, X, hX', hchart 0 X (by linarith)⟩)
    · exact hx (mem_iUnion.2 ⟨1, X, hX', hchart 1 X (by linarith)⟩)
  have hperiod : ((fun p => Φ (k p)) '' (onePeriod R)ᶜ) =
      ballChart T (comp 0) (base 0) d '' {X | sizeSq X ≤ 1} ∪
        ballChart T (comp 1) (base 1) d '' {X | sizeSq X < 1} := by
    rw [compl_onePeriod hR8 hs, image_union, hchartim 0 _ fun X hX => hX.trans (by norm_num),
      hchartim 1 {X | sizeSq X < 1} fun X (hX : sizeSq X < 1) => by linarith]
    rfl
  have hsurj : ∀ y, y ∈ G '' (Φ '' crossingCircle)ᶜ ∨ ∃ t, τ 0 (t, 0) = y := fun y => by
    by_cases hy : y ∈ (K.complement : Set Y)
    · exact Or.inl (hGC.ge hy)
    · rw [SetLike.mem_coe, Link.mem_complement] at hy
      push Not at hy
      obtain ⟨i, t, ht⟩ := hy
      exact Or.inr ⟨t, by rw [τ.core, ← ht, Subsingleton.elim i 0]⟩
  have hcirc : L.carrier ⊆ (Φ '' crossingCircle)ᶜ := by
    rintro x hx ⟨q, hq, rfl⟩
    rw [← S.apply_crossingCircle hq, hline] at hx
    have h3 := hq.2
    rcases hx with h | h <;> rw [h] at h3 <;> norm_num at h3
  have hcarrier : ∀ x, x ∉ ⋃ j, ballChart T (comp j) (base j) d '' {X | sizeSq X ≤ 1 / 4} →
      (g x ∈ L'.carrier ↔ x ∈ L₁.carrier) := by
    intro x hx
    have hG : ∀ y ∉ Φ '' crossingCircle, (G y ∈ L'.carrier ↔ y ∈ L.carrier) := fun y hy => by
      rw [hL']
      exact hinj.mem_image_iff hcirc hy
    by_cases hw : x ∈ Φ '' window
    · obtain ⟨p, rfl⟩ := S.exists_eq hw
      have hp : p ∈ sumDomain R := by_contra fun h => hhalf _ hx p h rfl
      rw [hturn, show g (Φ (k p)) = _ from S.modelGraft_apply p _]
      refine sumMap_mem_iff he he5 hdec (by linarith) (fun q hq => ?_) (fun t ht => ?_)
        (fun f hf => (hM f hf).1.ne') hp
      · rw [hG _ fun h => hq ((S.mem_circle_iff q).1 h), hline]
      · rw [hL'] at ht
        obtain ⟨y, hy, he⟩ := ht
        exact hcore y (hcirc hy) t he
    · rw [show g x = G x from if_neg hw,
        hG x fun h => hw (image_mono (crossingCircle_subset_core.trans core_subset_window) h)]
      have h1 : x ∈ L.carrier \ Φ '' window ↔ x ∈ L₁.carrier \ Φ '' window := by rw [hout]
      simpa [hw] using h1
  have hballw : ∀ j X, sizeSq X ≤ 4 → ballChart T (comp j) (base j) d X ∈ Φ '' window :=
    fun j X hX => hchart j X hX ▸ S.image_mem _
  refine ⟨T, ⟨comp, base, d, hd0, (ballScale_le hR8).trans (by norm_num), hapart, g,
    fun x hx => S.isLocalDiffeomorphAt_modelGraft (by linarith) hE hM hloc (hhalf x hx),
    fun x hx => S.preservesAt_modelGraft (by linarith) hE hM (isPreconnected_sumDomain hR0) hloc
      hor (hhalf x hx), fun X h1 h4 => ?_, ?_, ?_, hcarrier⟩, hT, rfl, ?_⟩
  · rw [hchart 0 X h4.le, hchart 1 (invertBall X) ?_]
    · simp only [g, S.modelGraft_apply]
      exact sumMap_invertBall (τ.periodic 0) (hB R · (by linarith)) hRB hR8 hs h1 h4
    · have hX : (√(sizeSq (invertBall X))) ^ 2 = (√(sizeSq X))⁻¹ ^ 2 := by
        rw [sqrt_sizeSq_invertBall]
      rw [Real.sq_sqrt (by simp only [sizeSq]; positivity), inv_pow,
        Real.sq_sqrt (by simp only [sizeSq]; positivity)] at hX
      rw [hX, inv_le_comm₀ (by linarith) four_pos]
      linarith
  · rw [← hperiod]
    exact S.injOn_modelGraft (by linarith) hE hM hinj hcore
  · rw [← hperiod]
    exact S.surjOn_modelGraft (by linarith) hE hM hsurj
  -- the compact part of the window
  refine ⟨K₀ ∪ ⋃ j, ballChart T (comp j) (base j) d '' {X | sizeSq X ≤ 1}, ?_,
    union_subset hK₀w (iUnion_subset fun j => image_subset_iff.2 fun X hX =>
      hballw j X (le_trans hX (by norm_num))), fun x hx => ⟨fun h => hx (Or.inr h),
      heq x fun h => hx (Or.inl h)⟩⟩
  refine hK₀.union (isCompact_iUnion fun j => IsCompact.image ?_ ?_)
  · refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le continuous_sizeSq continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℂ)) (r := 1)).subset fun X hX => ?_
    have h : X.1 ^ 2 + ‖X.2‖ ^ 2 ≤ 1 := hX
    rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs]
    refine max_le (abs_le_one_iff_mul_self_le_one.2 ?_) ?_ <;>
      nlinarith [norm_nonneg X.2, sq_nonneg X.1, sq_nonneg ‖X.2‖]
  · exact (T.contMDiff_self _).continuous.comp
      ((continuous_const.add (continuous_const.mul continuous_fst)).prodMk
        (continuous_snd.const_smul d))

end SqueezedBox

end SeibergWitten.TorsionSide.BallCut

end
