/-
Lemmas only: the variations of a disc in a lens.
-/
import Canon.Lemmas.FloerAnalysis.HS.TriangleProduct
import Canon.Lemmas.RefinedNotions.OpenBookClass.LensDisc
import Canon.Lemmas.RefinedNotions.OpenBookClass.MovingVariation

/-!
# Variations of a disc in a lens

A disc of the symmetric product that moves one point along an injective lens disc and keeps the
others is a Whitney disc from the generator on the falling longitude to the one on the returning
longitude, and has a family of variations.

## Main results

* `RefinedNotions.OpenBookClass.injective_lensTuple`: the tuples have distinct points.
* `RefinedNotions.OpenBookClass.IsLensDisc.band_mem_lower`, `band_mem_wound`: the boundary.
* `RefinedNotions.OpenBookClass.IsLensDisc.exists_disc`, `isWhitneyDisk`: the disc.
* `RefinedNotions.OpenBookClass.IsLensDisc.exists_isVariationFamily`: the variations.
-/

open Set Metric Function FloerAnalysis FloerAnalysis.Surgery HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {F : WindingFrame S d}
  {n k : ℕ} {σ : Fin d → Circle} {w : ℂ → ℝ × ℝ}

/-- The moving point is in another band than the others. -/
theorem injective_lensTuple (σ : Fin d → Circle) {q : ℝ × ℝ} (hq : |q.2| < 1) :
    Injective (update (fun j => F.wound (bumpShift n) j (σ j)) F.μ (F.band F.μ q)) := by
  have hb : ∀ j, j ≠ F.μ → ∃ p : ℝ × ℝ, |p.2| < 1 ∧ F.wound (bumpShift n) j (σ j) = F.band j p :=
    fun j hj => by
      obtain ⟨s, hs⟩ := Circle.exp_surjective (σ j)
      exact ⟨_, (translateHeight_spec.2.2 s).trans_lt (by norm_num), hs ▸ F.wound_exp _ hj s⟩
  have key : ∀ j, ∃ p : ℝ × ℝ, |p.2| < 1 ∧
      update (fun j => F.wound (bumpShift n) j (σ j)) F.μ (F.band F.μ q) j = F.band j p := by
    intro j
    rcases eq_or_ne j F.μ with rfl | hj
    · exact ⟨q, hq, update_self _ _ _⟩
    · rw [update_of_ne hj]
      exact hb j hj
  intro i j hij
  obtain ⟨p, hp, hi⟩ := key i
  obtain ⟨p', hp', hj⟩ := key j
  exact F.band_disjoint i j p p' hp hp' (hi.symm.trans (hij.trans hj))

/-- A lens disc is in the open strip. -/
theorem IsLensDisc.abs_lt {v : ℝ} (hw : IsLensDisc F n v w) (hv : v ∈ Ioo (0 : ℝ) n) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : |(w z).2| < 1 := by
  have hm := (hw.mem hv hz).1
  exact _root_.abs_lt.2 ⟨by linarith [hm.1, (fallHeight_spec hv).1.1],
    by linarith [hm.2, (returnHeight_spec hv).1.2]⟩

/-- On the right the moving point is on a lower circle. -/
theorem IsLensDisc.band_mem_lower (hw : IsLensDisc F n (F.turnsAt (σ F.μ) k) w) (hk : k < n)
    {i : Fin d} (hi : F.core F.μ (σ F.μ) ∈ range (F.lower i)) {z : ℂ} (hz : ‖z‖ = 1)
    (h0 : 0 ≤ z.re) : F.band F.μ (w z) ∈ range (F.lower i) := by
  have hz' : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hz
  rw [(F.isRadial F.μ).mem_iff _ _ (hw.abs_lt (F.turnsAt_mem_Ioo hi hk)
    (sphere_subset_closedBall hz')), hw.right z hz' h0, F.sub_turnsAt]
  have := (F.level_add_mul (-k)).2 (F.core_self_mem_iff.1 hi)
  push_cast at this
  simpa [sub_eq_add_neg] using this

/-- On the left it is on the longitude. -/
theorem IsLensDisc.band_mem_wound {v : ℝ} (hw : IsLensDisc F n v w) (hv : v ∈ Ioo (0 : ℝ) n)
    {z : ℂ} (hz : ‖z‖ = 1) (h0 : z.re ≤ 0) :
    F.band F.μ (w z) = F.wound (bumpShift n) F.μ (Circle.exp (w z).2) := by
  have hz' : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hz
  rw [F.wound_self_exp _ (hw.abs_lt hv (sphere_subset_closedBall hz')), ← hw.left z hz' h0]

/-- The moving point at a corner. -/
theorem mk_update_exp (σ : Fin d → Circle) {t : ℝ} :
    (SymmetricProductSpace.mk (update (fun j => F.wound (bumpShift n) j (σ j)) F.μ
      (F.wound (bumpShift n) F.μ (Circle.exp t))) : SymmetricProductSpace S d) =
        SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (update σ F.μ (Circle.exp t) j) :=
  congrArg _ (funext fun j => by
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [update_self, update_self]
    · rw [update_of_ne hj, update_of_ne hj])

/-- **The disc of a lens** is a Whitney disc from the falling to the returning longitude. -/
theorem IsLensDisc.isWhitneyDisk (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k < n)
    (hw : IsLensDisc F n (F.turnsAt (σ F.μ) k) w)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : ∀ z, u z = SymmetricProductSpace.mk
      (update (fun j => F.wound (bumpShift n) j (σ j)) F.μ (F.band F.μ (w z)))) :
    IsWhitneyDisk (torus (range ∘ F.lower)) (torus (range ∘ F.wound (bumpShift n)))
      (SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.fallTuple n σ k j))
      (SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.returnTuple n σ k j)) u := by
  obtain ⟨e, he⟩ := hσ
  have hv := F.turnsAt_mem_Ioo (he F.μ) hk
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz h0 => ?_, fun z hz h0 => ?_⟩
  · rw [hu, hz, hw.band_mem_wound hv (by simp) (by simp), hw.bot, mk_update_exp]
    rfl
  · rw [hu, hz, hw.band_mem_wound hv (by simp) (by simp), hw.top, mk_update_exp]
    rfl
  · rw [hu]
    refine (mk_mem_torus_iff (c := fun j _ => update (fun j => F.wound (bumpShift n) j (σ j)) F.μ
      (F.band F.μ (w z)) j) (σ := σ)).2 ⟨e, fun j => ?_⟩
    beta_reduce
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [update_self]
      exact hw.band_mem_lower hk (he F.μ) hz h0
    · rw [update_of_ne hj]
      exact (F.wound_mem_iff _ hj).2 (he j)
  · rw [hu, hw.band_mem_wound hv hz h0, mk_update_exp]
    exact mk_mem_torus _ _

variable [RiemannSurface S] [Nonempty S]

/-- A lens disc moves one point of a tuple along a holomorphic disc. -/
theorem IsLensDisc.exists_disc {v : ℝ} (hw : IsLensDisc F n v w) (σ : Fin d → Circle) :
    ∃ u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      (∀ z, u z = SymmetricProductSpace.mk
        (update (fun j => F.wound (bumpShift n) j (σ j)) F.μ (F.band F.μ (w z)))) ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u := by
  refine exists_productDisc (Ψ := fun j z => update (fun j => F.wound (bumpShift n) j (σ j)) F.μ
    (F.band F.μ (w z)) j) (fun j => ?_) fun j z hz => ?_ <;> rcases eq_or_ne j F.μ with rfl | hj
  · simp only [update_self]
    exact (F.isBand F.μ).contMDiff.continuous.comp_continuousOn hw.continuousOn
  · simp only [update_of_ne hj]
    exact continuousOn_const
  · simp only [update_self]
    exact hw.mdifferentiableAt z hz
  · simp only [update_of_ne hj]
    exact mdifferentiableAt_const

/-- **The variations of a disc in a lens.** -/
theorem IsLensDisc.exists_isVariationFamily {x y : SymmetricProductSpace S d}
    (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k < n)
    (hw : IsLensDisc F n (F.turnsAt (σ F.μ) k) w) (hwi : InjOn w (ball 0 1))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : ∀ z, u z = SymmetricProductSpace.mk
      (update (fun j => F.wound (bumpShift n) j (σ j)) F.μ (F.band F.μ (w z))))
    (hx : u ⟨-Complex.I, by simp⟩ = x) (hy : u ⟨Complex.I, by simp⟩ = y)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) :
    ∃ W : ℂ → (Fin d → ℂ) → SymmetricProductSpace S d, NICE.IsVariationFamily
      (torus (range ∘ F.lower)) (torus (range ∘ F.wound (bumpShift n))) x y u W := by
  obtain ⟨e, he⟩ := hσ
  have hv := F.turnsAt_mem_Ioo (he F.μ) hk
  set P : Fin d → S := fun j => F.wound (bumpShift n) j (σ j)
  have hre : ∀ q, update P F.μ (F.band F.μ q) ∘ e.symm =
      update (P ∘ e.symm) (e F.μ) (F.band F.μ q) := fun q => by
    rw [update_comp_equiv, Equiv.symm_symm]
  have hmk : ∀ q, SymmetricProductSpace.mk (update P F.μ (F.band F.μ q)) =
      SymmetricProductSpace.mk (update (P ∘ e.symm) (e F.μ) (F.band F.μ q)) := fun q =>
    (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨e.symm, (hre q).symm⟩
  refine exists_isVariationFamily_moving F.isCurveFamily_lower
    (F.isCurveFamily_wound (isShift_bumpShift n)) (i := e F.μ) (c := P ∘ e.symm) (σ := e.symm)
    (v := fun z => F.band F.μ (w z)) (fun j hj => ⟨?_, mem_range_self _⟩)
    ((F.isBand F.μ).contMDiff.continuous.comp_continuousOn hw.continuousOn) hw.mdifferentiableAt
    (fun z hz => ?_) (fun z hz h0 => hw.band_mem_lower hk (he F.μ) hz h0) (fun z hz h0 => ?_)
    (fun z hz => ?_) (fun z => (hu z).trans (hmk _))
    ((hmk _).symm.trans ((hu ⟨_, _⟩).symm.trans hx))
    ((hmk _).symm.trans ((hu ⟨_, _⟩).symm.trans hy)) hsm hends
  · have hj' : e.symm j ≠ F.μ := fun h => hj (by simp [← h])
    have := (F.wound_mem_iff (bumpShift n) hj').2 (he (e.symm j))
    rwa [e.apply_symm_apply] at this
  · have hc : ContinuousAt (fun z => (w z).1) z :=
      (continuous_fst.comp_continuousOn hw.continuousOn).continuousAt (Filter.mem_of_superset
        (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
    refine ⟨_, Filter.inter_mem (isOpen_ball.mem_nhds hz)
      (hc.preimage_mem_nhds (ball_mem_nhds _ Real.pi_pos)), fun a ha b hb h => hwi ha.1 hb.1
        ((F.isBand F.μ).eq_of_abs_lt (hw.mapsTo ha.1).1 (hw.mapsTo hb.1).1 h ?_)⟩
    have h1 := dist_triangle_right (w a).1 (w b).1 (w z).1
    rw [← Real.dist_eq]
    linarith [mem_ball.1 ha.2, mem_ball.1 hb.2]
  · rw [e.symm_apply_apply, hw.band_mem_wound hv hz h0]
    exact mem_range_self _
  · rw [← hre]
    exact (injective_lensTuple σ (hw.abs_lt hv hz)).comp e.symm.injective

end RefinedNotions.OpenBookClass

end
