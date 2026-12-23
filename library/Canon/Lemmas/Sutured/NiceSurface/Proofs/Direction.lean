/-
The direction of a closed curve in `R(γ)` as the boundary of a piece of `R(γ)`.
-/
import Canon.Lemmas.Sutured.NiceSurface.Proofs.Sides

/-!
# Curves with the orientation of a boundary

The surface `R(γ)` is oriented by the normal that points out of `M` on `R₊` and into `M` on `R₋`.  A
boundary curve of a decomposing surface in `R(γ)` has the orientation of the boundary of a piece
that it cuts off exactly when the positive normal of the surface points into this piece on `R₊` and
out of it on `R₋`.

## Main definitions

* `Sutured.SuturedManifold.IsPositiveBasis`: the orientation of `R(γ)`.
* `Sutured.SuturedManifold.IsOrientedAsBoundary`: a curve has the orientation of a boundary.

## Main results

* `Sutured.NiceSurface.pointsInto_iff_isOrientedAsBoundary`
-/

open Set Function Filter Topology FloerAnalysis
open scoped Manifold ContDiff Real

noncomputable section

namespace Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- The tangent vectors `x`, `y` of `R(γ)` at the point `p` are a positive basis.  The surface
`R(γ)` is oriented by its normal that points out of `M` on `R₊` and into `M` on `R₋`: followed by
`x` and `y` it is a positive basis of `M`. -/
def SuturedManifold.IsPositiveBasis (γ : SuturedManifold o) (p : M)
    (x y : TangentSpace (𝓡∂ 3) p) : Prop :=
  ∀ ν, Manifold.IsOutwardPointing (𝓡∂ 3) p ν → open Classical in
    IsPositiveFrame o p ![if p ∈ γ.rPlus then ν else -ν, x, y]

/-- The closed curve `l` has the orientation of the boundary of the piece `U` of `R(γ)`: at each of
its points a path in `R(γ)` leaves `U` with a velocity that, followed by the velocity of `l`, is a
positive basis. -/
def SuturedManifold.IsOrientedAsBoundary (γ : SuturedManifold o) (U : Set M) (l : Circle → M) :
    Prop :=
  ∀ z, ∃ δ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ δ ∧ (∀ t, δ t ∈ γ.surfaceR) ∧ δ 0 = l z ∧
    (∀ᶠ t in 𝓝[<] (0 : ℝ), δ t ∈ U) ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), δ t ∉ U) ∧
    γ.IsPositiveBasis (l z) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) δ 0 (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => l (z * Circle.exp s)) 0 (1 : ℝ))

namespace NiceSurface

open TraceClass GoodSurface Checks.CurveSides

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {γ : SuturedManifold o} (S : DecomposingSurface γ) {v : M} {b : Circle → S.Surface}

/-- The plane over a boundary loop. -/
theorem isPositivePlane_tube (hb : IsBoundaryLoop o S.tube b) :
    IsPositivePlane o fun w : ℂ => S.tube (b (Circle.exp w.re), w.im) := by
  have hc := isTube S
  have h := isPositivePlane_of_forall (o := o)
    (g := fun u : ℝ × ℝ => S.tube (b (Circle.exp u.1), u.2)) (ε := 1)
    (contMDiff_band hc.contMDiff (hb.contMDiff.comp contMDiff_circleExp))
    (fun u => hc.mem_boundary (hb.mem_boundary _) _)
    fun u ν hν => hb.positive_band hc.contMDiff (fun p => (hc.bijective p).1)
      (fun x hx t => hc.mem_boundary hx t) u ν hν
  simpa only [one_mul] using h

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- The opposite normal changes the sign of a frame. -/
theorem frameDet_neg {p : M} (ν x y : TangentSpace (𝓡∂ 3) p) :
    frameDet ![-ν, x, y] = -frameDet ![ν, x, y] := by
  have key : ∀ u v w : E3, spaceDet ![-u, v, w] = -spaceDet ![u, v, w] := fun u v w => by
    simp [spaceDet, Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply]
    ring
  exact key ν x y

/-- The positive bases of `R(γ)` in the coordinates of a positive plane. -/
theorem isPositiveBasis_iff {q : ℂ → M} (hq : IsPositivePlane o q) (z a : ℂ) :
    γ.IsPositiveBasis (q z) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) q z a)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) q z (1 : ℂ)) ↔
        open Classical in if q z ∈ γ.rPlus then a.im < 0 else 0 < a.im := by
  have hsa : signedArea a 1 = -a.im := by simp [signedArea]
  have hD : ∀ ν, Manifold.IsOutwardPointing (𝓡∂ 3) (q z) ν → ∀ s : ℝ,
      (0 < o.sign spaceBasis.orientation (q z) * (s * frameDet ![ν,
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) q z a, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) q z (1 : ℂ)]) ↔ s * a.im < 0) := by
    intro ν hν s
    have h := (isPositiveFrame_iff_det _ _).1 (hq.positive z ν hν)
    rw [hq.frameDet_eq, hsa, ← mul_assoc s, mul_left_comm]
    rw [mul_pos_iff_of_pos_right h]
    constructor <;> intro h' <;> linarith
  obtain ⟨ν₀, hν₀⟩ := Manifold.exists_isOutwardPointing (hq.mem_boundary z)
  by_cases hz : q z ∈ γ.rPlus
  · simp only [SuturedManifold.IsPositiveBasis, if_pos hz]
    have h1 : ∀ ν, Manifold.IsOutwardPointing (𝓡∂ 3) (q z) ν → (IsPositiveFrame o (q z) ![ν,
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) q z a, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) q z (1 : ℂ)] ↔ a.im < 0) :=
      fun ν hν => by
        rw [isPositiveFrame_iff_det]
        simpa only [one_mul] using hD ν hν 1
    exact ⟨fun h => (h1 ν₀ hν₀).1 (h ν₀ hν₀), fun h ν hν => (h1 ν hν).2 h⟩
  · simp only [SuturedManifold.IsPositiveBasis, if_neg hz]
    have h1 : ∀ ν, Manifold.IsOutwardPointing (𝓡∂ 3) (q z) ν → (IsPositiveFrame o (q z) ![-ν,
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) q z a, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) q z (1 : ℂ)] ↔ 0 < a.im) :=
      fun ν hν => by
        rw [isPositiveFrame_iff_det, frameDet_neg]
        simpa only [neg_one_mul, neg_neg_iff_pos] using hD ν hν (-1)
    exact ⟨fun h => (h1 ν₀ hν₀).1 (h ν₀ hν₀), fun h ν hν => (h1 ν hν).2 h⟩

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- The velocity of a path in the coordinates of a plane. -/
theorem mfderiv_comp_line {q : ℂ → M} (hq : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ q) {g : ℝ → ℂ} {a : ℂ}
    {t : ℝ} (hg : HasDerivAt g a t) : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s => q (g s)) t (1 : ℝ) : E3) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) q (g t) a := by
  have h1 := (((hq (g t)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    hg.hasFDerivAt.hasMFDerivAt).mfderiv
  have h2 := congrArg (fun L : ℝ →L[ℝ] E3 => L 1) h1
  refine h2.trans (congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) q (g t)) ?_)
  show (1 : ℝ) • a = a
  rw [one_smul]

/-- Positive bases at equal points. -/
theorem isPositiveBasis_congr {p p' : M} (h : p = p') {x y x' y' : E3} (hx : x = x') (hy : y = y') :
    γ.IsPositiveBasis p x y ↔ γ.IsPositiveBasis p' x' y' := by
  subst h hx hy
  rfl

/-- **The direction of a closed curve.**  The positive normal of a decomposing surface points into a
piece that is cut off by a boundary curve, on `R₊`, or out of it, on `R₋`, exactly when the curve
has the orientation of the boundary of this piece. -/
theorem pointsInto_iff_isOrientedAsBoundary (hv : v ∈ γ.surfaceR) (hb : IsBoundaryLoop o S.tube b)
    (hbV : ∀ z, S.tube (b z, 0) ∈ connectedComponentIn γ.surfaceR v)
    (hA : (connectedComponentIn γ.surfaceR v ∩ γ.annuli).Nonempty) {w : M}
    (hw : w ∈ connectedComponentIn γ.surfaceR v \ range fun z => S.tube (b z, 0))
    (h : Disjoint (connectedComponentIn (connectedComponentIn γ.surfaceR v \
      range fun z => S.tube (b z, 0)) w) γ.annuli) :
    PointsInto S.tube (range fun z => S.tube (b z, 0)) (connectedComponentIn
        (connectedComponentIn γ.surfaceR v \ range fun z => S.tube (b z, 0)) w) (open Classical in
          if w ∈ γ.rPlus then 1 else -1) ↔
      γ.IsOrientedAsBoundary (connectedComponentIn (connectedComponentIn γ.surfaceR v \
        range fun z => S.tube (b z, 0)) w) fun z => S.tube (b z, 0) := by
  have hc := isTube S
  have hq := isPositivePlane_tube S hb
  obtain ⟨σ, hσ⟩ := exists_side S hv hb hbV hA hw h
  have hwV : w ∈ connectedComponentIn γ.surfaceR v := hw.1
  set V := connectedComponentIn γ.surfaceR v with hV
  set C := range fun z => S.tube (b z, 0)
  set U := connectedComponentIn (V \ C) w
  set q : ℂ → M := fun w => S.tube (b (Circle.exp w.re), w.im) with hqdef
  -- the sign of the component
  obtain ⟨τ, hτ⟩ : ∃ τ : ℤˣ, V ⊆ signedPart γ τ := by
    obtain ⟨τ, hτ⟩ := exists_mem_signedPart hv
    exact ⟨τ, connectedComponentIn_surfaceR_subset hτ⟩
  have hplus : ∀ p ∈ V, p ∈ γ.rPlus ↔ τ = 1 := fun p hp => by
    have h1 := hτ hp
    rcases Int.units_eq_one_or τ with rfl | rfl
    · simpa using h1
    · rw [signedPart_neg_one] at h1
      exact ⟨fun h2 => absurd h1 (disjoint_left.1 γ.disjoint_rPlus_rMinus h2),
        fun h2 => by simp at h2⟩
  have hsign : (open Classical in if w ∈ γ.rPlus then (1 : ℤˣ) else -1) = τ := by
    simp only [hplus w hwV]
    rcases Int.units_eq_one_or τ with rfl | rfl <;> simp
  rw [hsign]
  have hin : PointsInto S.tube C U τ ↔ τ = σ := by
    constructor
    · intro h1
      by_contra hne
      obtain rfl : σ = -τ := by
        rcases Int.units_eq_one_or τ with rfl | rfl <;>
          rcases Int.units_eq_one_or σ with rfl | rfl <;> simp_all
      obtain ⟨ε, hε, h2⟩ := h1 (b 1) (mem_range_self 1)
      have h3 : min ε 1 / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith [min_le_right ε 1]⟩
      refine (hσ 1 _ h3).2 ?_
      simpa using h2 _ ⟨h3.1, by linarith [min_le_left ε 1, lt_min hε one_pos]⟩
    · rintro rfl x ⟨z, hz⟩
      obtain rfl : b z = x := congrArg Prod.fst (hc.isOpenEmbedding.injective hz)
      exact ⟨1, one_pos, fun t ht => (hσ z t ht).1⟩
  rw [hin]
  have hexp : ∀ θ : ℝ, (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun s : ℝ => S.tube (b (Circle.exp θ * Circle.exp s), 0)) 0 (1 : ℝ) : E3) =
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) q θ (1 : ℂ) := fun θ => by
    have hg : HasDerivAt (fun s : ℝ => (θ : ℂ) + s) 1 0 :=
      (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add (θ : ℂ)
    have e : (fun s : ℝ => S.tube (b (Circle.exp θ * Circle.exp s), 0)) =
        fun s : ℝ => q ((θ : ℂ) + s) := funext fun s => by simp [hqdef, Circle.exp_add]
    refine (congrArg (fun f : ℝ → M => (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) f 0 (1 : ℝ) : E3)) e).trans
      ((mfderiv_comp_line hq.contMDiff hg).trans ?_)
    exact congrArg (fun z => (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) q z (1 : ℂ) : E3)) (by simp)
  have hqr : ∀ x y : ℝ, q ((x : ℂ) + (y : ℂ) * Complex.I) = S.tube (b (Circle.exp x), y) :=
    fun x y => by simp [hqdef]
  constructor
  · rintro rfl z
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    have hg : HasDerivAt
        (fun t : ℝ => (θ : ℂ) + ((-((τ : ℤ) : ℝ) * Real.sin t : ℝ) : ℂ) * Complex.I)
        ((-((τ : ℤ) : ℝ) : ℝ) * Complex.I) 0 := by
      have h1 :=
        ((Real.hasDerivAt_sin 0).const_mul (-((τ : ℤ) : ℝ))).ofReal_comp.mul_const Complex.I
      simpa using h1.const_add (θ : ℂ)
    have hqg : (fun t : ℝ => S.tube (b (Circle.exp θ), -((τ : ℤ) : ℝ) * Real.sin t)) =
        fun t : ℝ => q ((θ : ℂ) + ((-((τ : ℤ) : ℝ) * Real.sin t : ℝ) : ℂ) * Complex.I) :=
      funext fun t => (hqr θ (-((τ : ℤ) : ℝ) * Real.sin t)).symm
    have hτ1 : |((τ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or τ with rfl | rfl <;> simp
    refine ⟨fun t => S.tube (b (Circle.exp θ), -((τ : ℤ) : ℝ) * Real.sin t),
      hc.contMDiff.comp (contMDiff_const.prodMk
        (contDiff_const.mul Real.contDiff_sin).contMDiff), fun t => ?_, ?_, ?_, ?_, ?_⟩
    · refine connectedComponentIn_subset _ _ (tube_mem_component S hv hb hbV _ (abs_le.1 ?_))
      rw [abs_mul, abs_neg, hτ1, one_mul]
      exact Real.abs_sin_le_one t
    · simp
    · have h1 : Ioo (-1 : ℝ) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
      filter_upwards [h1] with t ht
      have h2 : -Real.sin t ∈ Ioo (0 : ℝ) 1 := by
        rw [← Real.sin_neg]
        exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.2])
            (by linarith [ht.1, Real.pi_gt_three]),
          (Real.sin_lt (by linarith [ht.2])).trans (by linarith [ht.1])⟩
      simpa using (hσ (Circle.exp θ) _ h2).1
    · have h1 : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
      filter_upwards [h1] with t ht
      exact (hσ (Circle.exp θ) _ ⟨Real.sin_pos_of_pos_of_lt_pi ht.1
        (by linarith [ht.2, Real.pi_gt_three]), (Real.sin_lt ht.1).trans ht.2⟩).2
    · have h1 : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3)
          (fun t : ℝ => S.tube (b (Circle.exp θ), -((τ : ℤ) : ℝ) * Real.sin t)) 0 (1 : ℝ) : E3) =
            mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) q θ ((-((τ : ℤ) : ℝ) : ℝ) * Complex.I : ℂ) :=
        (congrArg (fun f : ℝ → M => (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) f 0 (1 : ℝ) : E3)) hqg).trans
          ((mfderiv_comp_line hq.contMDiff hg).trans
            (congrArg (fun z => (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) q z
              ((-((τ : ℤ) : ℝ) : ℝ) * Complex.I : ℂ) : E3)) (by simp)))
      refine (isPositiveBasis_congr (γ := γ) (p' := q θ) rfl h1 (hexp θ)).2
        ((isPositiveBasis_iff hq θ _).2 ?_)
      have h2 : q θ ∈ V := hbV (Circle.exp θ)
      simp only [hplus _ h2]
      rcases Int.units_eq_one_or τ with rfl | rfl <;> simp
  · intro hl
    obtain ⟨δ, hδ, hδR, hδ0, -, hout, hpos⟩ := hl 1
    have hδV : ∀ t, δ t ∈ V := fun t => by
      have h0 : δ 0 ∈ V := hδ0 ▸ hbV 1
      rw [hV, connectedComponentIn_eq h0]
      exact (isPreconnected_range hδ.continuous).subset_connectedComponentIn (mem_range_self 0)
        (range_subset_iff.2 hδR) (mem_range_self t)
    obtain ⟨u, hu, hub⟩ := exists_sideBand S hv hb hbV
    let δV : ℝ → V := fun t => ⟨δ t, hδV t⟩
    have hδVc : Continuous δV := hδ.continuous.subtype_mk _
    have h10 : u (1, 0) = δV 0 := Subtype.ext (by rw [hub, squeeze_zero]; exact hδ0.symm)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hu.isOpen_range.preimage hδVc) 0 ⟨_, h10⟩
    have hρ : ∀ t, δV (r / 2 * Real.sin t) ∈ range u := fun t => hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hr)]
      nlinarith [Real.abs_sin_le_one t])
    have hρs : ContDiff ℝ ∞ fun t => r / 2 * Real.sin t := contDiff_const.mul Real.contDiff_sin
    choose K hK using hρ
    have hKc : Continuous K := by
      rw [hu.isInducing.continuous_iff]
      exact (hδVc.comp hρs.continuous).congr fun t => (hK t).symm
    obtain ⟨F, hF, hFe⟩ := exists_angle (f := fun p : ℝ × ℝ => (K p.1).1)
      (continuous_fst.comp (hKc.comp continuous_fst))
    let k : ℝ → ℂ := fun t => (F (t, 0) : ℂ) + (squeeze (K t).2 : ℂ) * Complex.I
    have hqk : ∀ t, q (k t) = δ (r / 2 * Real.sin t) := fun t => by
      rw [hqr, hFe, ← hub, hK]
    have hkc : Continuous k := by
      have h1 : Continuous fun t => squeeze (K t).2 :=
        isOpenEmbedding_squeeze.continuous.comp (continuous_snd.comp hKc)
      fun_prop
    have hks : ContDiff ℝ ∞ k := by
      refine (Manifold.contMDiff_of_comp_immersion hq.contMDiff hq.injective_mfderiv hkc
        ?_).contDiff
      rw [show q ∘ k = δ ∘ fun t => r / 2 * Real.sin t from funext hqk]
      exact hδ.comp hρs.contMDiff
    have hkd : HasDerivAt k (deriv k 0) 0 := (hks.differentiable (by simp) 0).hasDerivAt
    have hkim : ∀ t, (k t).im = squeeze (K t).2 := fun t => by simp [k]
    have hK0 : K 0 = (1, 0) := hu.injective (by rw [hK, h10, Real.sin_zero, mul_zero])
    have hk0 : (k 0).im = 0 := by rw [hkim, hK0, squeeze_zero]
    have hθ : Circle.exp (F (0, 0)) = 1 := by rw [hFe, hK0]
    have hk0' : k 0 = F (0, 0) := Complex.ext (by simp [k]) (by rw [hk0, Complex.ofReal_im])
    -- the path leaves the side in the piece
    have hσ2 : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by exact_mod_cast Int.units_coe_mul_self σ
    have hle : ((σ : ℤ) : ℝ) * (deriv k 0).im ≤ 0 := by
      have h1 : HasDerivAt (fun t => ((σ : ℤ) : ℝ) * (k t).im) (((σ : ℤ) : ℝ) * (deriv k 0).im) 0 :=
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hkd).const_mul _
      have hlim : Tendsto (fun t => r / 2 * Real.sin t) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · simpa using (hρs.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
          exact mul_pos (half_pos hr) (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)
      refine le_of_tendsto h1.tendsto_slope_zero_right ?_
      filter_upwards [hlim.eventually hout, self_mem_nhdsWithin] with t ht ht0
      rw [zero_add, hk0, mul_zero, sub_zero, smul_eq_mul]
      refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (le_of_lt ht0))
        (not_lt.1 fun hlt => ht ?_)
      have h2 := (hσ (K t).1 (((σ : ℤ) : ℝ) * (k t).im) ⟨hlt, ?_⟩).1
      · rw [← mul_assoc, hσ2, one_mul, hkim, ← hub, hK] at h2
        exact h2
      · rw [hkim]
        have h3 := squeeze_mem (K t).2
        rcases Int.units_eq_one_or σ with rfl | rfl
        · simpa using h3.2
        · simpa [neg_lt] using h3.1
    have hvel : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) δ 0 (1 : ℝ) : E3) =
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) q (k 0) ((2 / r : ℝ) • deriv k 0) := by
      have hρd : HasDerivAt (fun t => r / 2 * Real.sin t) (r / 2) 0 := by
        simpa using (Real.hasDerivAt_sin 0).const_mul (r / 2)
      have hδd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) δ (r / 2 * Real.sin 0) :=
        (hδ _).mdifferentiableAt (by simp)
      have e1 := congrArg (fun L : ℝ →L[ℝ] E3 => L 1)
        (hδd.hasMFDerivAt.comp 0 hρd.hasFDerivAt.hasMFDerivAt).mfderiv
      have e2 := (congrArg (fun f : ℝ → M => (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) f 0 (1 : ℝ) : E3))
        (funext hqk)).symm.trans (mfderiv_comp_line hq.contMDiff hkd)
      have e3 : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) δ (r / 2 * Real.sin 0) ((1 : ℝ) • (r / 2)) : E3) =
          mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) q (k 0) (deriv k 0) := e1.symm.trans e2
      rw [Real.sin_zero, mul_zero] at e3
      let A : ℝ →L[ℝ] E3 := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) δ 0
      let B : ℂ →L[ℝ] E3 := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) q (k 0)
      have e4 : A ((1 : ℝ) • (r / 2)) = B (deriv k 0) := e3
      show A 1 = B ((2 / r : ℝ) • deriv k 0)
      rw [map_smul, ← e4, ← map_smul]
      congr 1
      rw [one_smul, smul_eq_mul]
      field_simp
    have h1 := (isPositiveBasis_iff hq (k 0) _).1 ((isPositiveBasis_congr (γ := γ)
      (p := S.tube (b 1, 0)) (p' := q (k 0)) (by rw [hqk, Real.sin_zero, mul_zero, hδ0]) hvel (by
        rw [hk0', ← hexp, hθ])).1 hpos)
    have h2 : q (k 0) ∈ V := by
      rw [hqk, Real.sin_zero, mul_zero]
      exact hδV 0
    simp only [hplus _ h2, Complex.smul_im, smul_eq_mul] at h1
    have h3 : 0 < 2 / r := by positivity
    rcases Int.units_eq_one_or τ with rfl | rfl <;> rcases Int.units_eq_one_or σ with rfl | rfl
    · rfl
    · rw [if_pos rfl] at h1
      norm_num at hle
      nlinarith
    · rw [if_neg (by decide)] at h1
      norm_num at hle
      nlinarith
    · rfl

end NiceSurface

end Sutured
