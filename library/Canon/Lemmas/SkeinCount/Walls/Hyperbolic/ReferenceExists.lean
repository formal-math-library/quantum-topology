/-
Lemmas only: reference bands exist at a hyperbolic crossing.
-/
import Canon.Lemmas.SkeinCount.Bands.Boundary
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.Loops

/-!
# Reference bands exist

Along adapted loops the vector field of the brane gives an immersed band whose centre lines meet
only at the double point, where in the chart of the crossing it is left vertically.  So there are
exact bands, and reference bands exist.

## Main results

* `SkeinsOnBranes.HyperbolicData.vectorField_coords`: the vector field is vertical in the chart.
* `SkeinsOnBranes.HyperbolicData.nonempty_reference`: reference bands.
-/

open Set Filter Topology Skein SkeinStructure.CrossingWindow Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

open Hyperbolic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

namespace HyperbolicData

section General

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {B : BraneFamily σ IM M} {S : WeightedScheme B}
  {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point} {d : HyperbolicData S γ t₀ c}

/-- **The vector field is vertical in the charts.** -/
theorem vectorField_coords {t : ℝ} (ht : t ∈ d.times) {m : M}
    (hm : B.map (S.time (γ t)) m ∈ d.dom t) :
    ∃ a : ℝ, a ≠ 0 ∧ (show EuclideanSpace ℝ (Fin 3) from
      mfderiv IM 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (d.coords t) m (B.vectorField (S.time (γ t)) m)) =
      point 0 0 a := by
  have hch := d.isAdaptedChart t ht
  obtain ⟨r, hr, hξ⟩ := hch.2.2.2.2.2.1 m hm
  refine ⟨-r, neg_ne_zero.2 hr, ?_⟩
  set Φ' : M → Fin 3 → ℂ := fun m' => d.coord t (B.map (S.time (γ t)) m') with hΦ'
  have hd : MDifferentiableAt IM 𝓘(ℝ, Fin 3 → ℂ) Φ' m :=
    (hch.isPointChart.mdifferentiableAt hm).comp m
      ((B.contMDiff_map_time _).mdifferentiableAt (by simp))
  let L : (Fin 3 → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (modelEquiv.symm : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp realCoord
  let D : F →L[ℝ] (Fin 3 → ℂ) := mfderiv IM 𝓘(ℝ, Fin 3 → ℂ) Φ' m
  have h := (L.hasFDerivAt.hasMFDerivAt.comp m hd.hasMFDerivAt).mfderiv
  have e : mfderiv IM 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (d.coords t) m = L.comp D := h
  refine (congrArg (fun T : F →L[ℝ] EuclideanSpace ℝ (Fin 3) => T (B.vectorField (S.time (γ t)) m))
    e).trans ?_
  show L (D _) = _
  rw [show D (B.vectorField (S.time (γ t)) m) = Pi.single 2 (r : ℂ) from hξ]
  show modelEquiv.symm (realCoord (Pi.single 2 (r : ℂ))) = _
  rw [ContinuousLinearEquiv.symm_apply_eq]
  funext k
  fin_cases k <;> simp [realCoord, modelEquiv_apply, point]

end General

variable {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
  {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}

/-- **Reference bands exist.** -/
theorem nonempty_reference [T2Space X] (d : HyperbolicData S γ t₀ c) : Nonempty d.Reference := by
  set u := S.curve c
  set s := S.time (γ t₀)
  obtain ⟨n, loop, Wn, hloop, hwin⟩ := d.exists_loops
  obtain ⟨hmaps, hind, -⟩ := d.isTransverse
  choose m hm using fun k θ => hmaps ((hloop.1 k).2 θ).2.1
  have hms : ∀ k, ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (m k) := fun k => by
    have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (u.toFun ∘ loop k) :=
      u.contMDiff_toFun.comp (hloop.1 k).1
    have he : B.map s ∘ m k = u.toFun ∘ loop k := funext (hm k)
    refine Manifold.contMDiff_of_comp_immersion (B.isLagrangian s).1.contMDiff
      (B.isLagrangian s).1.injective_mfderiv ?_ (he ▸ hs)
    exact (B.isLagrangian s).1.isEmbedding.continuous_iff.2 (he ▸ hs.continuous)
  choose g hg hgc using fun k => SolidTorus.exists_lift ((hms k).comp contDiff_fst.contMDiff)
  let a : Fin n → ℝ → ℝ × ℂ := fun k θ => g k (θ, 0)
  have ha : ∀ k, ContDiff ℝ ∞ (a k) := fun k => (hg k).comp (contDiff_id.prodMk contDiff_const)
  have hac : ∀ k θ, SolidTorus.cover (a k θ) = m k θ := fun k θ => hgc k (θ, 0)
  choose v hv hvξ using fun k => SolidTorus.exists_lift_field (ha k)
    (fun θ => (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField s (m k θ))) (by
      have h := B.contMDiff_vectorField.comp
        ((contMDiff_const (c := s)).prodMk (hms k) :
          ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ∞ fun θ => (s, m k θ))
      exact h.congr fun θ => Bundle.TotalSpace.ext (hac k θ) (heq_of_eq rfl))
  have hπ := SolidTorus.isLatticeCover_cover
  have hmper : ∀ k θ, m k (θ + 1) = m k θ := fun k θ => B.injective_map s (by
    rw [hm, hm, ((hloop.1 k).2 θ).1])
  have hshift : ∀ k θ, a k (θ + 1) - a k θ ∈ SolidTorus.deck := fun k θ =>
    (hπ.2.2.2 _ _).1 (by rw [hac, hac, hmper])
  have hvper : ∀ k θ, v k (θ + 1) = v k θ := fun k θ => by
    refine (SolidTorus.bijective_mfderiv_cover (a k θ)).1 ?_
    have h1 := SolidTorus.mfderiv_cover_eq_of_sub_mem (hshift k θ)
    have h2 := congrArg (fun x => (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField s x))
      (hmper k θ)
    exact ((congrArg (fun D : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ => D (v k (θ + 1)))
      h1).symm.trans (hvξ k (θ + 1))).trans (h2.trans (hvξ k θ).symm)
  let b : Fin n → ℝ × ℝ → Circle × ℂ := fun k p =>
    SolidTorus.cover (SolidTorus.fieldLift (a k) (v k) p)
  have hb0 : ∀ k θ, b k (θ, 0) = m k θ := fun k θ => by
    simp only [b, SolidTorus.fieldLift_core, hac]
  have hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (b k) := fun k =>
    SolidTorus.contMDiff_cover.comp (SolidTorus.contDiff_fieldLift (ha k) (hv k)).contMDiff
  -- the differential along the core
  have hD : ∀ k θ (x : ℝ × ℝ), (show EuclideanSpace ℝ (Fin 1) × ℂ from
      mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b k) (θ, 0) x) =
      x.1 • (show EuclideanSpace ℝ (Fin 1) × ℂ from
        mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b k) (θ, 0) (1, 0)) +
      x.2 • (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField s (b k (θ, 0))) := by
    intro k θ x
    let D : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b k) (θ, 0)
    have h01 :
      D (0, 1) = (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField s (b k (θ, 0))) := by
      refine (SolidTorus.mfderiv_cover_comp
        ((SolidTorus.contDiff_fieldLift (ha k) (hv k)).differentiable (by simp) _) _).trans ?_
      rw [SolidTorus.fderiv_fieldLift (ha k) (hv k), zero_smul, zero_add, one_smul, hb0,
        SolidTorus.fieldLift_core]
      exact hvξ k θ
    show D x = x.1 • D (1, 0) + x.2 • _
    rw [← h01, ← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  have himm : ∀ k θ,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b k) (θ, 0)) := fun k θ => by
    refine (injective_iff_map_eq_zero _).2 fun (x : ℝ × ℝ) hx => ?_
    have h0 := (hD k θ x).symm.trans
      (show (show EuclideanSpace ℝ (Fin 1) × ℂ from
        mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b k) (θ, 0) x) = 0 from hx)
    let DB : EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] E :=
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map s) (b k (θ, 0))
    have h1 := (congrArg DB h0).trans (map_zero DB)
    rw [map_add, map_smul, map_smul,
      show DB (show EuclideanSpace ℝ (Fin 1) × ℂ from
        mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b k) (θ, 0) (1, 0)) =
          BorderedRiemannSurface.boundarySpeed (loop k) univ θ • u.partialDeriv (loop k θ) 1 from
        u.mfderiv_map_core B (hbs k) (hloop.1 k).1 (fun y => ((hloop.1 k).2 y).2.1)
          (fun y => by rw [hb0, hm]) θ, smul_smul] at h1
    obtain ⟨e1, e2⟩ := LinearIndependent.pair_iff.1
      ((hind _ ⟨((hloop.1 k).2 θ).2.1, notMem_empty _⟩).2 (b k (θ, 0)) (by rw [hb0, hm]))
      _ _ h1
    exact Prod.ext ((mul_eq_zero.1 e1).resolve_right ((hloop.1 k).2 θ).2.2.ne') e2
  -- the chart at the double point
  have hmem : ∀ w θ, |θ| ≤ Wn.half →
      b (Wn.idx w) (Wn.pos w + Wn.speed w * θ, 0) =
        d.chart t₀ (point (strandSign w * θ) θ 0) := fun w θ hθ => by
    have hl := hwin w 0 θ hθ
    rw [Int.cast_zero, add_zero] at hl
    rw [hb0]
    refine eq_chart d.mem_times
      (by rw [hm, hl]; exact d.isModelParam.toFun_mem (ofReal_mem_upperPlane _).1) ?_
    rw [hm, hl, d.isModelParam.eq_model _ _ (ofReal_mem_upperPlane _).1, realIncl_modelEquiv_line]
    fin_cases w <;> simp [point]
  have hpair : ∀ {i : Fin n} {x : ℝ}, b i (x, 0) = d.chart t₀ 0 →
      ∃ w, Wn.idx w = i ∧ Wn.coord w x = 0 := by
    intro i x hx
    have h0 : |(0 : ℝ)| ≤ Wn.half := by simpa using Wn.half_pos.le
    have hC : ∀ w, u.toFun (d.branch (branchOf w) 0) = B.map s (d.chart t₀ 0) := fun w => by
      have hl := hwin w 0 0 h0
      rw [mul_zero, mul_zero, Complex.ofReal_zero, add_zero, Int.cast_zero, add_zero] at hl
      have h := congrArg (B.map s) (hmem w 0 h0)
      rw [hb0, hm, mul_zero, add_zero, hl, mul_zero, point_zero] at h
      exact h
    have hu : u.toFun (loop i x) = u.toFun (d.branch (branchOf 0) 0) := by
      rw [hC, ← hm, ← hb0, hx]
    have hor : loop i x = d.branch (branchOf 0) 0 ∨ loop i x = d.branch (branchOf 1) 0 := by
      rcases (d.eq_iff _ _).1 hu with h | h
      · exact Or.inl h
      · rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
        · exact Or.inl h
        · exact Or.inr h
    have key : ∀ w, loop i x = d.branch (branchOf w) 0 → Wn.idx w = i ∧ Wn.coord w x = 0 := by
      intro w h
      have hl := hwin w 0 0 h0
      rw [mul_zero, mul_zero, Complex.ofReal_zero, add_zero, Int.cast_zero, add_zero] at hl
      obtain ⟨hk, j, hj⟩ := hloop.eq_iff (h.trans hl.symm)
      refine ⟨hk.symm, ?_⟩
      have hcd := Wn.coord_apply w j h0
      rw [mul_zero, add_zero] at hcd
      rw [hj]
      exact hcd
    exact hor.elim (fun h => ⟨0, key 0 h⟩) fun h => ⟨1, key 1 h⟩
  have hnodal : IsNodalCore ((𝓡 1).prod 𝓘(ℝ, ℂ)) (d.chart t₀) Wn b :=
    { contMDiff := hbs
      periodic := fun k θ t => by
        refine (hπ.2.2.2 _ _).2 ?_
        simpa [SolidTorus.fieldLift, hvper k θ, add_sub_add_right_eq_sub] using hshift k θ
      immersed := himm
      centre := hmem
      normal := fun w θ hθ => by
        set p : ℝ := Wn.pos w + Wn.speed w * θ
        set i := Wn.idx w
        have hin : B.map s (b i (p, 0)) ∈ d.dom t₀ := by
          rw [hmem w θ hθ]; exact map_chart_mem d.mem_times _
        obtain ⟨r, hr, hrξ⟩ := vectorField_coords d.mem_times hin
        refine ⟨r, hr, ?_⟩
        have hcomp : HasDerivAt (fun t => d.coords t₀ (b i (p, t))) (point 0 0 r) 0 := by
          have hl : HasFDerivAt (fun t : ℝ => ((p, t) : ℝ × ℝ)) (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
            (hasFDerivAt_const p 0).prodMk (hasFDerivAt_id 0)
          have h := ((contMDiffAt_coords d.mem_times hin).mdifferentiableAt (by simp)
            ).hasMFDerivAt.comp 0 (((hbs i).mdifferentiableAt (by simp) (x := (p, 0))
              ).hasMFDerivAt.comp 0 hl.hasMFDerivAt)
          let T : EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
            mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (d.coords t₀) (b i (p, 0))
          let D : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
            mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b i) (p, 0)
          have hF : HasFDerivAt (fun t => d.coords t₀ (b i (p, t)))
              (T.comp (D.comp (ContinuousLinearMap.inr ℝ ℝ ℝ))) 0 :=
            hasMFDerivAt_iff_hasFDerivAt.1 h
          refine hF.hasDerivAt.congr_deriv (Eq.trans ?_ hrξ)
          have h01 : ∀ x y : EuclideanSpace ℝ (Fin 1) × ℂ, (0 : ℝ) • x + (1 : ℝ) • y = y :=
            fun x y => by simp
          exact congrArg T ((hD i p (0, 1)).trans (h01 _ _))
        refine hcomp.congr_of_eventuallyEq ?_
        have hc : ContinuousAt (fun t => B.map s (b i (p, t))) 0 :=
          ((B.isLagrangian s).1.contMDiff.continuous.comp
            ((hbs i).continuous.comp (continuous_const.prodMk continuous_id))).continuousAt
        filter_upwards [hc.preimage_mem_nhds ((d.isAdaptedChart t₀ d.mem_times).1.mem_nhds hin)]
          with t ht
        conv_lhs => rw [← chart_coords d.mem_times ht]
        exact (injective_chart d.mem_times).injOn.leftInvOn_invFunOn (mem_univ _)
      eq_centre := fun i x h => hpair h
      injective := fun i j x y h hne => by
        have hu : u.toFun (loop i x) = u.toFun (loop j y) := by rw [← hm, ← hm, ← hb0, ← hb0, h]
        rcases (d.eq_iff _ _).1 hu with he | he
        · obtain ⟨hij, l, hl⟩ := hloop.eq_iff he
          exact ⟨hij, -l, by push_cast; linarith⟩
        · refine absurd ?_ hne
          have h0 : |(0 : ℝ)| ≤ Wn.half := by simpa using Wn.half_pos.le
          have key : ∀ w, loop i x = d.branch (branchOf w) 0 → b i (x, 0) = d.chart t₀ 0 := by
            intro w hw
            have hl := hwin w 0 0 h0
            rw [mul_zero, mul_zero, Complex.ofReal_zero, add_zero, Int.cast_zero, add_zero] at hl
            have h' := hmem w 0 h0
            rw [mul_zero, add_zero, mul_zero, point_zero] at h'
            rw [← h', hb0, hb0]
            exact B.injective_map s (by rw [hm, hm, hw, hl])
          rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact key 0 h1
          · exact key 1 h1 }
  obtain ⟨r, hr, hrle, W, strip, hex, hsc, hhom⟩ :=
    hnodal.exists_isExactBand (isOrientedBall_chart d.mem_times) (injective_chart d.mem_times)
  exact ⟨{
    count := n
    loop := loop
    wins := Wn.restrict r hr hrle
    core := a
    field := v
    strip := strip
    width := W
    isBoundaryLoops := hloop
    loop_window := fun w j θ hθ => hwin w j θ (hθ.trans hrle)
    contDiff_core := ha
    contDiff_field := hv
    map_core := fun k θ => by rw [hac, hm]
    mfderiv_field := fun k θ => by rw [hac]; exact hvξ k θ
    isExactBand := hex
    strip_core := fun k θ => by rw [hsc, hb0, hac]
    injective_homotopy := hhom }⟩

end HyperbolicData

end SkeinsOnBranes

end
