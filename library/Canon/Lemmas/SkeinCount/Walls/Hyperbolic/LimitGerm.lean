/-
Lemmas only: the vector field frames the crossing bands.
-/
import Canon.Lemmas.Skein.GermLinkClass
import Canon.Lemmas.SkeinCount.Bands.Near
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.ReferenceExists

/-!
# The crossing bands framed by the vector field

Along a core of the bands with hills the vector field and the field of the bands are joined by a
segment off the core direction: in a window the one is vertical and the other horizontal across
the strand, elsewhere they are joined by the homotopy of the reference bands.  So the straight
bands in the direction of the vector field have the class of the bands with hills.

## Main results

* `SkeinsOnBranes.Hyperbolic.linkClass_eq_mk_of_transverse`: bands framed by a transverse field.
* `SkeinsOnBranes.HyperbolicData.Reference.eq_zero_of_crossingBand`: the segment is transverse.
* `SkeinsOnBranes.HyperbolicData.Reference.linkClass_crossingBand`: the class.
-/

open Set Filter Topology Skein SkeinStructure.CrossingWindow Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

namespace Hyperbolic

/-- **Bands framed by a field.**  If no combination with non-negative coefficients, but the trivial
one, of the field of a family of bands and of a field `Ξ` along their cores is along the core, the
straight bands along lifts of the cores in the direction of `Ξ` have the class of the family. -/
theorem linkClass_eq_mk_of_transverse {n : ℕ} {b : Fin n → ℝ × ℝ → Circle × ℂ}
    (hb : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) b)
    {Ξ : Circle × ℂ → EuclideanSpace ℝ (Fin 1) × ℂ}
    {f v : Fin n → ℝ → ℝ × ℂ} (hf : ∀ k, ContDiff ℝ ∞ (f k))
    (hv : ∀ k, ContDiff ℝ ∞ (v k))
    (hcore : ∀ k θ, SolidTorus.cover (f k θ) = b k (θ, 0))
    (hfield : ∀ k θ, (show EuclideanSpace ℝ (Fin 1) × ℂ from
        mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover (f k θ) (v k θ)) =
      Ξ (SolidTorus.cover (f k θ)))
    (htrans : ∀ k θ, ∀ x y q : ℝ, 0 ≤ x → 0 ≤ y →
      x • (show EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b k) (θ, 0) (0, 1)) + y • Ξ (b k (θ, 0)) =
        q • (show EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b k) (θ, 0) (1, 0)) → x = 0 ∧ y = 0) :
    ∃ (_ : IsBandGermMod SolidTorus.deck fun k => SolidTorus.fieldLift (f k) (v k))
      (hg : IsBandGerm ((𝓡 1).prod 𝓘(ℝ, ℂ))
        fun k p => SolidTorus.cover (SolidTorus.fieldLift (f k) (v k) p)),
      hg.linkClass = OrientedLinkClass.mk _ hb := by
  have hπ := SolidTorus.isLatticeCover_cover
  have hshift : ∀ k θ, f k (θ + 1) - f k θ ∈ SolidTorus.deck := fun k θ =>
    (hπ.2.2.2 _ _).1 (by rw [hcore, hcore, hb.2.1])
  have hvper : ∀ k θ, v k (θ + 1) = v k θ := fun k θ => by
    refine (SolidTorus.bijective_mfderiv_cover (f k θ)).1 ?_
    exact ((congrArg (fun D : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ => D (v k (θ + 1)))
      (SolidTorus.mfderiv_cover_eq_of_sub_mem (hshift k θ))).symm.trans (hfield k (θ + 1))).trans
        ((congrArg (fun m => Ξ m) ((hπ.2.2.2 _ _).2 (hshift k θ))).trans
          (hfield k θ).symm)
  let D : Fin n → ℝ → (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ := fun k θ =>
    mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b k) (θ, 0)
  let Dc : Fin n → ℝ → (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ := fun k θ =>
    mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover (f k θ)
  have hξ : ∀ k θ, Ξ (b k (θ, 0)) = Dc k θ (v k θ) := fun k θ =>
    ((congrArg (fun m => Ξ m) (hcore k θ)).symm.trans (hfield k θ).symm)
  have hvel : ∀ k θ, D k θ (1, 0) = Dc k θ (deriv (f k) θ) := fun k θ => by
    have hd := SolidTorus.contDiff_fieldLift (hf k) (hv k)
    have e1 := mfderiv_apply_fst (I := (𝓡 1).prod 𝓘(ℝ, ℂ)) (u := θ)
      ((hb.1 k).mdifferentiableAt (by simp))
    have e2 := mfderiv_apply_fst (I := (𝓡 1).prod 𝓘(ℝ, ℂ)) (u := θ)
      (f := fun p => SolidTorus.cover (SolidTorus.fieldLift (f k) (v k) p))
      ((SolidTorus.contMDiff_cover.comp hd.contMDiff).mdifferentiableAt (by simp))
    rw [show (fun x => SolidTorus.cover (SolidTorus.fieldLift (f k) (v k) (x, 0))) =
      fun x => b k (x, 0) from
        funext fun x => by rw [SolidTorus.fieldLift_core, hcore]] at e2
    refine (e1.trans e2.symm).trans
      ((SolidTorus.mfderiv_cover_comp (hd.differentiable (by simp) _) _).trans ?_)
    rw [SolidTorus.fderiv_fieldLift (hf k) (hv k), SolidTorus.fieldLift_core, zero_smul, add_zero,
      one_smul]
    rfl
  have hgm : IsBandGermMod SolidTorus.deck fun k => SolidTorus.fieldLift (f k) (v k) := by
    refine ⟨fun k => SolidTorus.contDiff_fieldLift (hf k) (hv k), fun k θ t => ?_, fun k θ => ?_,
      fun i j s s' h => ?_⟩
    · simp only [SolidTorus.fieldLift, hvper k θ, add_sub_add_right_eq_sub]
      exact hshift k θ
    · refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
      rw [SolidTorus.fderiv_fieldLift (hf k) (hv k)] at hz
      have h1 : z.1 • D k θ (1, 0) + z.2 • Ξ (b k (θ, 0)) = 0 := by
        rw [hvel, hξ, ← map_smul, ← map_smul, ← map_add, hz, map_zero]
      have hz2 : z.2 = 0 := by
        by_contra hne
        refine one_ne_zero (htrans k θ 0 1 (-(z.1 / z.2)) le_rfl zero_le_one ?_).2
        refine smul_right_injective (EuclideanSpace ℝ (Fin 1) × ℂ) hne ?_
        show z.2 • ((0 : ℝ) • D k θ (0, 1) + (1 : ℝ) • _) = z.2 • (-(z.1 / z.2)) • D k θ (1, 0)
        rw [smul_smul, mul_neg, mul_div_cancel₀ _ hne]
        linear_combination (norm := module) h1
      refine Prod.ext ?_ hz2
      rw [hz2, zero_smul, add_zero] at h1
      have h2 : D k θ (z.1, 0) = D k θ 0 := by
        rw [show ((z.1, 0) : ℝ × ℝ) = z.1 • ((1 : ℝ), (0 : ℝ)) by simp, map_smul, h1, map_zero]
      have h3 := hb.2.2.1 k θ 0 (by simp) (a₁ := ((z.1, 0) : ℝ × ℝ)) (a₂ := 0) h2
      exact (Prod.ext_iff.1 h3).1
    · simp only [SolidTorus.fieldLift_core] at h
      obtain ⟨hij, -, hk⟩ := hb.2.2.2.1 i j s 0 s' 0 (by simp) (by simp)
        (by rw [← hcore, ← hcore]; exact (hπ.2.2.2 _ _).2 h)
      exact ⟨hij, hk⟩
  have hg := hπ.isBandGerm hgm
  refine ⟨hgm, hg, ?_⟩
  obtain ⟨w, hw, hfam⟩ := hg.exists_pos_isBandFamily_thinBand
  rw [hg.linkClass_eq_mk_thinBand hw (hfam w hw le_rfl)]
  refine (Quotient.sound (SolidTorus.isotopic_of_core_eq hb (hfam w hw le_rfl)
    (fun k θ => ?_) fun k θ l hl q heq => ?_)).symm
  · rw [thinBand_apply, mul_zero, SolidTorus.fieldLift_core, hcore]
  · have e := mfderiv_thinBand_fieldLift_snd (hf k) (hv k) w θ
    have he : (1 - l) • D k θ (0, 1) + (l * w) • Ξ (b k (θ, 0)) = q • D k θ (1, 0) := by
      rw [hξ, mul_smul]
      exact (congrArg (fun z => (1 - l) • D k θ (0, 1) + l • z) e.symm).trans heq
    obtain ⟨h1, h2⟩ := htrans k θ _ _ q (sub_nonneg.2 hl.2) (mul_nonneg hl.1 hw.le) he
    rw [show l = 1 by linarith, one_mul] at h2
    exact hw.ne' h2

end Hyperbolic

open Hyperbolic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
  {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}

namespace HyperbolicData.Reference

variable {d : HyperbolicData S γ t₀ c} (R : d.Reference)

/-- **The fields are joined transversely.**  No combination with non-negative coefficients of the
field of the bands with hills and of the vector field is along the core, but the trivial one. -/
theorem eq_zero_of_crossingBand {ζ μ : ℝ} (hμ : 0 < μ) (hμh : μ < R.wins.half) (k : Fin R.count)
    (u : ℝ) {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x • (show EuclideanSpace ℝ (Fin 1) × ℂ from mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ))
          (crossingBand (d.chart t₀) R.wins R.width R.strip ζ μ k) (u, 0) (0, 1)) +
        y • (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField (S.time (γ t₀))
          (crossingBand (d.chart t₀) R.wins R.width R.strip ζ μ k (u, 0))) =
      q • (show EuclideanSpace ℝ (Fin 1) × ℂ from mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ))
        (crossingBand (d.chart t₀) R.wins R.width R.strip ζ μ k) (u, 0) (1, 0))) :
    x = 0 ∧ y = 0 := by
  set Wn := R.wins
  set cb := crossingBand (d.chart t₀) Wn R.width R.strip ζ μ k with hcb
  by_cases hwin : ∃ w, Wn.Mem Wn.half w k u
  · -- in a window everything is read in the chart
    obtain ⟨w, hw⟩ := hwin
    obtain ⟨m, hm⟩ := Wn.coord_eventually_eq hw.2.le
    set A : ℝ → ℝ := fun u' => (u' - Wn.pos w - m) / Wn.speed w with hA
    set g : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
      point (strandSign w * A p.1 + μ * -1 * p.2 / 2) (A p.1)
        (μ * (ζ * strandSign w * hill (A p.1 / μ))) with hg
    have hev : ∀ᶠ p in 𝓝 ((u, 0) : ℝ × ℝ), cb p = d.chart t₀ (g p) := by
      have htend : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝 (u, 0)) (𝓝 u) := continuous_fst.tendsto _
      filter_upwards [htend.eventually hm, htend.eventually
        ((Wn.continuous_abs_coord w).continuousAt.eventually_lt continuousAt_const hw.2)]
        with p hp hlt
      rw [hcb, show p = (p.1, p.2) from rfl, crossingBand, Wn.glue_of_mem ⟨hw.1, hlt⟩,
        smul_crossingPoint hμ.ne', hp]
    have hin : B.map (S.time (γ t₀)) (cb (u, 0)) ∈ d.dom t₀ := by
      rw [hev.self_of_nhds]; exact map_chart_mem d.mem_times _
    obtain ⟨a, ha, hξ⟩ := vectorField_coords d.mem_times hin
    have hgs : ContDiff ℝ ∞ g := by
      have hAs : ContDiff ℝ ∞ fun p : ℝ × ℝ => A p.1 :=
        (((contDiff_fst.sub contDiff_const).sub contDiff_const).div_const _)
      exact contDiff_point.comp (((contDiff_const.mul hAs).add
        ((contDiff_const.mul contDiff_snd).div_const _)).prodMk
          (hAs.prodMk (contDiff_const.mul (contDiff_const.mul
            (contDiff_hill.comp (hAs.div_const _))))))
    have hgd : DifferentiableAt ℝ g (u, 0) := hgs.differentiable (by simp) _
    have hcd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cb (u, 0) :=
      ((contMDiff_chart d.mem_times).mdifferentiableAt (by simp)).comp _
        hgd.mdifferentiableAt |>.congr_of_eventuallyEq hev
    let T : EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (d.coords t₀) (cb (u, 0))
    let D : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cb (u, 0)
    have hL : HasFDerivAt g (T.comp D) (u, 0) := by
      have h1 : HasFDerivAt (d.coords t₀ ∘ cb) (T.comp D) (u, 0) := hasMFDerivAt_iff_hasFDerivAt.1
        (((contMDiffAt_coords d.mem_times hin).mdifferentiableAt (by simp)).hasMFDerivAt.comp _
          hcd.hasMFDerivAt)
      refine h1.congr_of_eventuallyEq (hev.mono fun p hp => ?_)
      show g p = d.coords t₀ (cb p)
      rw [hp, coords_chart d.mem_times]
    have h01 : T (D (0, 1)) = point (-(μ / 2)) 0 0 := by
      have h1 : HasDerivAt (fun s => g (u, s)) (T (D (0, 1))) 0 :=
        hL.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) u).prodMk (hasDerivAt_id 0))
      refine h1.unique ?_
      have e : (fun s => g (u, s)) = fun s => g (u, 0) + s • point (-(μ / 2)) 0 0 := by
        funext s
        simp only [hg, smul_point, point_add, point_inj]
        refine ⟨?_, ?_, ?_⟩ <;> ring
      rw [e]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (point (-(μ / 2)) 0 0)).const_add (g (u, 0))
    have h10 : T (D (1, 0)) 1 = (Wn.speed w)⁻¹ := by
      have h0 : HasDerivAt (fun x => g (x, 0)) (T (D (1, 0))) u :=
        hL.comp_hasDerivAt (f := fun x : ℝ => (x, (0 : ℝ))) u
          ((hasDerivAt_id' u).prodMk (hasDerivAt_const u (0 : ℝ)))
      have h1 : HasDerivAt (fun x => g (x, 0) 1) (T (D (1, 0)) 1) u :=
        (EuclideanSpace.proj (1 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u h0
      refine h1.unique ?_
      have e : (fun x => g (x, 0) 1) = A := by
        funext x
        simp [hg, point]
      rw [e, hA]
      simpa [div_eq_inv_mul] using
        (((hasDerivAt_id u).sub_const (Wn.pos w)).sub_const (m : ℝ)).div_const (Wn.speed w)
    have hT := congrArg T h
    rw [map_add, map_smul, map_smul, map_smul] at hT
    have hT' : x • point (-(μ / 2)) 0 0 + y • point 0 0 a = q • T (D (1, 0)) := by
      rw [← h01, ← hξ]
      exact hT
    have hq : q = 0 := by
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hT'
      simp [point, h10] at h1
      exact h1.resolve_right (Wn.speed_pos w).ne'
    rw [hq, zero_smul, smul_point, smul_point, point_add] at hT'
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hT'
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hT'
    simp [point, hμ.ne', ha] at h0 h2
    exact ⟨h0, h2⟩
  · -- elsewhere the bands are the exact ones, made thinner
    set c' := μ / (2 * R.width) with hc'
    have hc : 0 < c' := div_pos hμ (mul_pos two_pos R.isExactBand.width_pos)
    have hev : cb =ᶠ[𝓝 (u, 0)] fun p => R.strip k (p.1, c' * p.2) := by
      have hfar : ∀ᶠ u' in 𝓝 u, ∀ w, Wn.idx w = k → μ ≤ |Wn.coord w u'| := by
        refine eventually_all.2 fun w => ?_
        by_cases hwk : Wn.idx w = k
        · have hlt : μ < |Wn.coord w u| :=
            hμh.trans_le (not_lt.1 fun hlt => hwin ⟨w, hwk, hlt⟩)
          exact (continuousAt_const.eventually_lt
            (Wn.continuous_abs_coord w).continuousAt hlt).mono fun _ h' _ => h'.le
        · exact Eventually.of_forall fun _ h' => absurd h' hwk
      filter_upwards [(continuous_fst.tendsto ((u, 0) : ℝ × ℝ)).eventually hfar] with p hp
      exact R.isExactBand.crossingBand_eq_of_le hμ (fun w hw => hp w hw.1) p.2
    let Ds : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (R.strip k) (u, 0)
    let Dg : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ))
        (fun p => SolidTorus.cover (SolidTorus.fieldLift (R.core k) (R.field k) p)) (u, 0)
    have hscale : ∀ v : ℝ × ℝ, (show EuclideanSpace ℝ (Fin 1) × ℂ from
        mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cb (u, 0) v) = Ds (v.1, c' * v.2) := by
      intro v
      have hs := mfderiv_comp_scale (f := R.strip k) (u := u) (W := c') (s := 0)
        ((R.isExactBand.contMDiff k).mdifferentiableAt (by simp)) v
      rw [mul_zero] at hs
      rw [hev.mfderiv_eq]
      exact hs
    have hgcd := SolidTorus.contDiff_fieldLift (R.contDiff_core k) (R.contDiff_field k)
    have hξ : (show EuclideanSpace ℝ (Fin 1) × ℂ from
        B.vectorField (S.time (γ t₀)) (cb (u, 0))) = Dg (0, 1) := by
      have e : cb (u, 0) = SolidTorus.cover (R.core k u) := by
        rw [hev.self_of_nhds]
        simp only [mul_zero, R.strip_core]
      refine ((congrArg (fun m' => (show EuclideanSpace ℝ (Fin 1) × ℂ from
        B.vectorField (S.time (γ t₀)) m')) e).trans (R.mfderiv_field k u).symm).trans ?_
      refine Eq.trans ?_ (SolidTorus.mfderiv_cover_comp (hgcd.differentiable (by simp) _) _).symm
      rw [SolidTorus.fderiv_fieldLift (R.contDiff_core k) (R.contDiff_field k),
        SolidTorus.fieldLift_core, zero_smul, zero_add, one_smul]
    have hhor : Dg (1, 0) = Ds (1, 0) := by
      have e1 := mfderiv_apply_fst (I := (𝓡 1).prod 𝓘(ℝ, ℂ)) (u := u)
        ((R.isExactBand.contMDiff k).mdifferentiableAt (by simp))
      have e2 := mfderiv_apply_fst (I := (𝓡 1).prod 𝓘(ℝ, ℂ)) (u := u)
        (f := fun p => SolidTorus.cover (SolidTorus.fieldLift (R.core k) (R.field k) p))
        ((SolidTorus.contMDiff_cover.comp hgcd.contMDiff).mdifferentiableAt (by simp))
      rw [show (fun x => SolidTorus.cover (SolidTorus.fieldLift (R.core k) (R.field k) (x, 0))) =
        fun x => R.strip k (x, 0) from
          funext fun x => by rw [SolidTorus.fieldLift_core, R.strip_core]] at e2
      exact e2.trans e1.symm
    rw [hξ, hscale, hscale] at h
    simp only [mul_one, mul_zero] at h
    rw [show ((0 : ℝ), c') = c' • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, smul_smul] at h
    by_contra hne
    have ht : 0 < x * c' + y := by
      rcases hx.eq_or_lt with hx0 | hx0
      · refine lt_of_lt_of_le (hy.lt_of_ne fun h0 => hne ⟨hx0.symm, h0.symm⟩) ?_
        rw [← hx0, zero_mul, zero_add]
      · exact add_pos_of_pos_of_nonneg (mul_pos hx0 hc) hy
    set t := x * c' + y with htd
    have hl : x * c' / t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (mul_nonneg hx hc.le) ht.le, by rw [div_le_one ht]; linarith⟩
    have hsplit : ∀ L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ,
        L (-q / t, 1) = (-q / t) • L (1, 0) + L (0, 1) := fun L => by
      rw [← map_smul, ← map_add]
      congr 1
      simp
    have hv : (1 - x * c' / t) • Dg (-q / t, 1) + (x * c' / t) • Ds (-q / t, 1) = 0 := by
      have e : (1 - x * c' / t) • Dg (-q / t, 1) + (x * c' / t) • Ds (-q / t, 1) =
          t⁻¹ • ((x * c') • Ds (0, 1) + y • Dg (0, 1) - q • Ds (1, 0)) := by
        rw [hsplit, hsplit, hhor]
        match_scalars <;> field_simp <;> (rw [htd]; ring)
      rw [e, h, sub_self, smul_zero]
    have h0 := R.injective_homotopy k u _ hl (a₁ := ((-q / t, 1) : ℝ × ℝ)) (a₂ := 0)
      (hv.trans (by
        show (0 : EuclideanSpace ℝ (Fin 1) × ℂ) = (1 - x * c' / t) • Dg 0 + (x * c' / t) • Ds 0
        rw [map_zero, map_zero, smul_zero, smul_zero, add_zero]))
    exact one_ne_zero (congrArg Prod.snd h0)

/-- **The class of the crossing bands framed by the vector field.**  The straight bands along the
cores of the bands with hills, in the direction of the vector field, have the class of these
bands. -/
theorem linkClass_crossingBand {ζ μ : ℝ} (hμ : 0 < μ) (hμh : μ < R.wins.half)
    (hb : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ))
      (crossingBand (d.chart t₀) R.wins R.width R.strip ζ μ))
    {f v : Fin R.count → ℝ → ℝ × ℂ} (hf : ∀ k, ContDiff ℝ ∞ (f k))
    (hv : ∀ k, ContDiff ℝ ∞ (v k))
    (hcore : ∀ k θ, SolidTorus.cover (f k θ) =
      crossingBand (d.chart t₀) R.wins R.width R.strip ζ μ k (θ, 0))
    (hfield : ∀ k θ, (show EuclideanSpace ℝ (Fin 1) × ℂ from
        mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover (f k θ) (v k θ)) =
      B.vectorField (S.time (γ t₀)) (SolidTorus.cover (f k θ))) :
    ∃ (_ : IsBandGermMod SolidTorus.deck fun k => SolidTorus.fieldLift (f k) (v k))
      (hg : IsBandGerm ((𝓡 1).prod 𝓘(ℝ, ℂ))
        fun k p => SolidTorus.cover (SolidTorus.fieldLift (f k) (v k) p)),
      hg.linkClass = OrientedLinkClass.mk _ hb := by
  exact linkClass_eq_mk_of_transverse hb
    (Ξ := fun m => (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField (S.time (γ t₀)) m))
    hf hv hcore hfield fun k θ _ _ _ hx hy h => R.eq_zero_of_crossingBand hμ hμh k θ hx hy h

end HyperbolicData.Reference

end SkeinsOnBranes

end
