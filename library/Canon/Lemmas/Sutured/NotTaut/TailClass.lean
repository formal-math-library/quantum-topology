/-
The class of the bigon at the end of a finger beyond a level.
-/
import Canon.Lemmas.FloerAnalysis.CLS.LensIndex
import Canon.Lemmas.Sutured.NotTaut.FingerAcyclic
import Canon.Lemmas.Sutured.NotTaut.TailDisc

/-!
# The class of a tail

The bigon beyond a level of a finger moves the point of a generator on the pushed circle from the
upper end of the segment to the lower one; the other points lie outside the rectangle.  Its
moving velocity is vertical on one side and tangent to the graph on the other, which with the two
corners makes one half turn, so the class has index one.  Its domain is the indicator of the
tail, a set whose closure misses the boundary.

## Main results

* `Sutured.FingerPush.notMem_outerRegions_of_mem_tail`: tails are inner.
* `Sutured.FingerPush.isClassDomain_tail`: the class of a tail.
-/

open Set Metric Filter Topology Function
open Complex (I)
open Manifold3 (circleSet)
open HeegaardFloer FloerAnalysis FloerAnalysis.MovingPoint
open scoped Manifold ContDiff Real

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {E : BalancedDiagram γ} {Pl Pu : Finset (Fin E.size)}

namespace FingerPush

variable (F : FingerPush E Pl Pu)

/-- In the rectangle the pushed circle holds the graph. -/
theorem graph_mem_upper (C : Fin F.count) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    F.chart C ⟨fingerProfile y, y⟩ ∈ range (E.upper (F.arc C)) :=
  (F.mem_upper C _ ⟨⟨by dsimp only; linarith [fingerProfile_nonneg y],
    by dsimp only; linarith [fingerProfile_le y]⟩, hy⟩ _).2 ⟨rfl, rfl⟩

/-- The points of a closed tail off the circles are in the tail. -/
theorem chart_tailMap_cases (C : Fin F.count) {t : ℝ} (ht : t ∈ F.levels C) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖z‖ < 1 ∧ F.chart C (tailMap t z) ∈ F.tail C t ∨
      F.chart C (tailMap t z) ∈ circleSet E.lower ∪ circleSet E.upper := by
  obtain ⟨h0, h1⟩ := F.levels_subset C ht
  have hc : t ∈ Ioo (0 : ℝ) (3 / 2) := ⟨h0, by linarith⟩
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
  · exact Or.inl ⟨h, mem_image_of_mem _ ((tailMap_mem_tail_iff hc hz).2 h)⟩
  · obtain ⟨⟨hh0, hh1⟩, -⟩ := fingerHeight_spec hc
    have he : z = Complex.exp (z.arg * I) := by
      simpa [h] using (Complex.norm_mul_exp_arg_mul_I z).symm
    have hy : -(fingerHeight t * Real.sin z.arg) ∈ Ioo (-1 : ℝ) 1 := by
      have := Real.abs_sin_le_one z.arg
      obtain ⟨h2, h3⟩ := abs_le.1 this
      constructor <;> nlinarith
    rw [he]
    rcases le_total 0 (Real.cos z.arg) with hs | hs
    · rw [tailMap_exp_of_cos_nonneg hc hs]
      obtain ⟨i, hi⟩ := F.exists_vertical_mem_lower C ht
      exact Or.inr (Or.inl (mem_iUnion.2 ⟨i, hi _ hy⟩))
    · rw [tailMap_exp_of_cos_nonpos hc hs]
      exact Or.inr (Or.inr (mem_iUnion.2 ⟨_, F.graph_mem_upper C hy⟩))

/-- **Tails are inner**: the region of a point of a tail does not reach the boundary. -/
theorem notMem_outerRegions_of_mem_tail (C : Fin F.count) {t : ℝ} (ht : t ∈ F.levels C)
    {p : E.Surface} (hp : p ∈ F.tail C t) : p ∉ E.outerRegions := by
  rintro ⟨hpo, q, hq, hqb⟩
  obtain ⟨h0, h1⟩ := F.levels_subset C ht
  have hc : t ∈ Ioo (0 : ℝ) (3 / 2) := ⟨h0, by linarith⟩
  set K := F.chart C '' (tailMap t '' closedBall (0 : ℂ) 1)
  have hK : IsCompact K :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (continuousOn_tailMap hc)).image_of_continuousOn ((F.isDisc C).contMDiffOn.continuousOn.mono
        (by rintro _ ⟨z, hz, rfl⟩; exact tailMap_mem_fingerBox hc hz))
  have hTK : F.tail C t ⊆ K := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ := exists_tailMap_eq hc hw
    exact mem_image_of_mem _ (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hz.le))
  have hopen : IsOpen (F.tail C t) := (F.isDisc C).isOpen_image
    ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re
      (contDiff_fingerProfile.continuous.comp Complex.continuous_im)))
    ((fingerTail_subset h0.le).trans (fingerStrip_subset.trans closedStrip_subset_fingerBox))
  have hsub : connectedComponentIn (circleSet E.lower ∪ circleSet E.upper)ᶜ p ⊆ F.tail C t := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hopen
      hK.isClosed.isOpen_compl (disjoint_compl_right.mono_left hTK) (fun r hr => ?_)
      ⟨p, mem_connectedComponentIn hpo, hp⟩
    by_cases hrK : r ∈ K
    · obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hrK
      exact Or.inl ((F.chart_tailMap_cases C ht hz).resolve_right
        (connectedComponentIn_subset _ _ hr)).2
    · exact Or.inr hrK
  have hcl : closure (E.inclusion ''
      connectedComponentIn (circleSet E.lower ∪ circleSet E.upper)ᶜ p) ⊆ range E.inclusion :=
    (closure_minimal (image_mono (hsub.trans hTK))
      (hK.image E.isEmbedding.continuous).isClosed).trans (image_subset_range _ _)
  exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1
    (E.range_inclusion.subset (hcl hq)).1 hqb

variable [Nonempty E.Surface]

open Classical in
/-- **The class of a tail.**  From a generator with the upper end of a segment to the one with the
lower end instead there is a class of index one whose domain is the tail beyond the segment. -/
theorem isClassDomain_tail (x y : E.Generator) (C : Fin F.count) {t : ℝ} (ht : t ∈ F.levels C)
    (hx : F.edge C t false ∈ SymmetricProductSpace.points (x : E.SymProduct))
    (hy : SymmetricProductSpace.points (y : E.SymProduct) =
      (SymmetricProductSpace.points (x : E.SymProduct)).erase (F.edge C t false) +
        {F.edge C t true}) :
    E.IsClassDomain x y ((F.tail C t).indicator 1) 1 := by
  obtain ⟨h0, h1⟩ := F.levels_subset C ht
  have hc : t ∈ Ioo (0 : ℝ) (3 / 2) := ⟨h0, by linarith⟩
  obtain ⟨⟨hh0, hh1⟩, -⟩ := fingerHeight_spec hc
  set H := fingerHeight t with hH
  set ψ := F.chart C
  have hψ : BP.IsDisc ψ fingerBox := F.isDisc C
  obtain ⟨i, hi⟩ := F.exists_vertical_mem_lower C ht
  obtain ⟨P, hP, hPx⟩ := x.2.1
  obtain ⟨Q, hQ, hQx⟩ := x.2.2
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff P Q).1 (hPx.trans hQx.symm)
  have hPu : ∀ k, P k ∈ range (E.upper (σ.symm k)) := fun k => by
    simpa [hσ] using hQ (σ.symm k)
  rw [← hPx] at hx hy
  obtain ⟨k₀, hk₀⟩ := SymmetricProductSpace.mem_points_mk.1 hx
  have hH1 : H ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain rfl : k₀ = i := by
    by_contra hne
    exact disjoint_left.1 (E.isCurveFamily_lower.disjoint hne) (hP k₀)
      (hk₀ ▸ (show F.edge C t false ∈ range (E.lower i) by simpa [edge] using hi H hH1))
  have hj : σ.symm k₀ = F.arc C := by
    by_contra hne
    exact disjoint_left.1 (E.isCurveFamily_upper.disjoint hne) (hPu k₀)
      (hk₀ ▸ (F.edge_mem_crossing C ht false).2)
  have hout : ∀ k, k ≠ k₀ → P k ∉ ψ '' fingerBox := by
    rintro k hk ⟨w, hw, hwk⟩
    have := ((F.mem_upper C w hw _).1 (hwk ▸ hPu k)).1
    exact hk (σ.symm.injective (this.trans hj.symm))
  have hPinj : Injective P := fun k l h => by
    by_contra hne
    exact disjoint_left.1 (E.isCurveFamily_lower.disjoint hne) (hP k) (h ▸ hP l)
  have hhO : MapsTo (tailMap t) (closedBall 0 1) fingerBox := fun z hz =>
    tailMap_mem_fingerBox hc hz
  have hcont : Continuous fun z : closedBall (0 : ℂ) 1 =>
      SymmetricProductSpace.mk (update P k₀ (ψ (tailMap t z))) :=
    SymmetricProductSpace.mk.continuous.comp (continuous_const.update k₀
      (hψ.contMDiffOn.continuousOn.comp_continuous
        ((continuousOn_tailMap hc).comp_continuous continuous_subtype_val fun z => z.2)
        fun z => hhO z.2))
  set u : C(closedBall (0 : ℂ) 1, E.SymProduct) := ⟨_, hcont⟩
  have hM : IsMovingPoint ψ fingerBox (tailMap t) P k₀ u := by
    refine ⟨hψ.isImmersedDisc, continuousOn_tailMap hc, hhO, fun z hz => ?_, fun z hz k l hkl => ?_⟩
    · rw [diskExtension, dif_pos hz]; rfl
    · rcases eq_or_ne k k₀ with hk | hk <;> rcases eq_or_ne l k₀ with hl | hl
      · rw [hk, hl]
      · subst hk
        exact absurd ⟨_, hhO hz, by simpa [hl] using hkl⟩ (hout l hl)
      · subst hl
        exact absurd ⟨_, hhO hz, by simpa [hk] using hkl.symm⟩ (hout k hk)
      · exact hPinj (by simpa [hk, hl] using hkl)
  -- the boundary
  have hexp : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → z = Complex.exp (z.arg * I) := fun {z} hz => by
    simpa [mem_sphere_zero_iff_norm.1 hz] using (Complex.norm_mul_exp_arg_mul_I z).symm
  have hcos : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → z.re = Real.cos z.arg := fun {z} hz => by
    conv_lhs => rw [hexp hz, Complex.exp_ofReal_mul_I_re]
  have hsin : ∀ s : ℝ, |H * Real.sin s| < 1 / 2 := fun s => by
    rw [abs_mul, abs_of_pos hh0]
    exact (mul_le_of_le_one_right hh0.le (Real.abs_sin_le_one s)).trans_lt hh1
  have hright : ∀ {s : ℝ}, 0 ≤ Real.cos s →
      tailMap t (Complex.exp (s * I)) = ⟨t, -(H * Real.sin s)⟩ :=
    fun hs => tailMap_exp_of_cos_nonneg hc hs
  have hleft : ∀ {s : ℝ}, Real.cos s ≤ 0 →
      tailMap t (Complex.exp (s * I)) = ⟨fingerProfile (-(H * Real.sin s)), -(H * Real.sin s)⟩ :=
    fun hs => tailMap_exp_of_cos_nonpos hc hs
  have hIcc : ∀ {s : ℝ}, -(H * Real.sin s) ∈ Ioo (-1 : ℝ) 1 := fun {s} => by
    obtain ⟨h2, h3⟩ := abs_lt.1 (hsin s)
    constructor <;> linarith
  have hmI : tailMap t (-I) = ⟨t, H⟩ := by
    have h := hright (s := -(π / 2)) (by simp)
    rw [show Complex.exp (((-(π / 2) : ℝ) : ℂ) * I) = -I by
      rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg]
      push_cast
      rw [Complex.exp_pi_div_two_mul_I, Complex.inv_I]] at h
    simpa using h
  have hpI : tailMap t I = ⟨t, -H⟩ := by
    have h := hright (s := π / 2) (by simp)
    rw [show Complex.exp (((π / 2 : ℝ) : ℂ) * I) = I by
      push_cast; exact Complex.exp_pi_div_two_mul_I] at h
    simpa using h
  have hxu : SymmetricProductSpace.mk (update P k₀ (ψ (tailMap t (-I)))) = (x : E.SymProduct) := by
    rw [hmI, show ψ ⟨t, H⟩ = P k₀ from hk₀.symm, update_eq_self, hPx]
  have hyu : SymmetricProductSpace.mk (update P k₀ (ψ (tailMap t I))) = (y : E.SymProduct) := by
    refine SymmetricProductSpace.ext ?_
    rw [hpI, FingerSystem.points_mk_update, hk₀, hy]
    rfl
  have hW : IsWhitneyDisk (torus (range ∘ E.lower)) (torus (range ∘ E.upper))
      (x : E.SymProduct) y u := by
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hre => ?_, fun z hz hre => ?_⟩
    · show SymmetricProductSpace.mk _ = _
      rw [hz, hxu]
    · show SymmetricProductSpace.mk _ = _
      rw [hz, hyu]
    · refine ⟨_, fun k => ?_, rfl⟩
      rcases eq_or_ne k k₀ with rfl | hk
      · have hz' := mem_sphere_zero_iff_norm.2 hz
        rw [update_self, hexp hz', hright (hcos hz' ▸ hre)]
        exact hi _ hIcc
      · rw [update_of_ne hk]; exact hP k
    · refine ⟨update P k₀ (ψ (tailMap t z)) ∘ σ, fun k => ?_,
        ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, rfl⟩).symm⟩
      show update P k₀ (ψ (tailMap t z)) (σ k) ∈ range (E.upper k)
      rcases eq_or_ne (σ k) k₀ with hk | hk
      · have hz' := mem_sphere_zero_iff_norm.2 hz
        rw [hk, update_self, hexp hz', hleft (hcos hz' ▸ hre),
          show k = F.arc C by rw [← hj, ← hk, σ.symm_apply_apply]]
        exact F.graph_mem_upper C hIcc
      · rw [update_of_ne hk]
        simpa using hPu (σ k)
  -- the domain
  have hdom : FloerAnalysis.IsDomain (range ∘ E.lower) (range ∘ E.upper)
      (Quot.mk _ ⟨u, hW⟩ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper))
        (x : E.SymProduct) y) ((F.tail C t).indicator 1) := by
    intro p hp n
    have hpl : ∀ k, p ∉ range (E.lower k) := fun k h => hp (Or.inl (mem_iUnion.2 ⟨k, h⟩))
    have hpu : ∀ k, p ∉ range (E.upper k) := fun k h => hp (Or.inr (mem_iUnion.2 ⟨k, h⟩))
    have hne : ∀ k, k ≠ k₀ → P k ≠ p := fun k _ h => hpl k (h ▸ hP k)
    have hm : HasMultiplicity SymmetricProductSpace.mk p u ((F.tail C t).indicator 1 p) := by
      by_cases hpt : p ∈ F.tail C t
      · obtain ⟨w, hw, rfl⟩ := hpt
        obtain ⟨z₀, hz₀, rfl⟩ := exists_tailMap_eq hc hw
        obtain ⟨L, hL, hdet⟩ := exists_hasFDerivAt_tailMap hc hz₀
        rw [indicator_of_mem (show ψ (tailMap t z₀) ∈ F.tail C t from mem_image_of_mem _ hw)]
        exact MovingPoint.hasMultiplicity_one hM hz₀ (fun z hz h => eq_of_tailMap_eq hc hz hz₀
          (hψ.injOn (hhO hz) (hhO (mem_closedBall_zero_iff.2 hz₀.le)) h)) hne hL hdet
      · rw [indicator_of_notMem hpt]
        refine MovingPoint.hasMultiplicity_zero hM.eq hne fun z hz h => ?_
        rcases F.chart_tailMap_cases C ht hz with h' | h'
        · exact hpt (h ▸ h'.2)
        · change ψ (tailMap t z) ∈ circleSet E.lower ∪ circleSet E.upper at h'
          rw [h] at h'
          exact hp (h'.imp id id)
    exact ⟨fun h => DiagramClasses.hasClassMultiplicity_unique hpl hpu h ⟨u, hW, rfl, hm⟩,
      fun h => h ▸ ⟨u, hW, rfl, hm⟩⟩
  refine ⟨Quot.mk _ ⟨u, hW⟩, hdom, ?_, fun p hp => indicator_of_notMem
    (fun h => F.notMem_outerRegions_of_mem_tail C ht h hp) _⟩
  -- the index
  have hder : ∀ y, |y| < 1 / 2 → fingerProfile y = t →
      deriv fingerProfile y = t * (-(8 * y) / (1 - 4 * y ^ 2) ^ 2) := fun y hy h =>
    h ▸ (hasDerivAt_fingerProfile hy).deriv
  have hden : 0 < (1 - 4 * H ^ 2) ^ 2 := by
    have : H ^ 2 < (1 / 2) ^ 2 := by gcongr
    exact pow_pos (by linarith) 2
  have habs : |H| < 1 / 2 := by rwa [abs_of_pos hh0]
  have hμ := hasMaslovIndex_lens E.isCurveFamily_lower E.isCurveFamily_upper hM σ
    (fun k _ => ⟨hP k, hPu k⟩) (contDiff_fingerProfile.of_le (by simp))
    (fun y hy => hi y (abs_lt.1 hy)) (fun y hy => hj ▸ F.graph_mem_upper C (abs_lt.1 hy))
    (fun z hz => by
      rw [tailMap_im, abs_neg, hexp hz, Complex.exp_ofReal_mul_I_im]
      exact (hsin _).trans (by norm_num))
    (fun z hz hre => by rw [hexp hz, hright (hcos hz ▸ hre)])
    (fun z hz hre => by rw [hexp hz, hleft (hcos hz ▸ hre)])
    (by
      rw [hmI, hder H habs ((fingerProfile_eq_iff hc).2 (Or.inl rfl))]
      exact mul_neg_of_pos_of_neg h0 (div_neg_of_neg_of_pos (by linarith) hden))
    (by
      rw [hpI, hder (-H) (by rwa [abs_neg]) ((fingerProfile_eq_iff hc).2 (Or.inr rfl)), neg_sq]
      exact mul_pos h0 (div_pos (by linarith) hden))
  rw [hxu, hyu] at hμ
  exact ⟨u, hW, rfl, hμ⟩

end FingerPush

end Sutured

end
