/-
The push of the thickened surface which brings the ends over the marked points to the middle level.
-/
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Skein.Relative.Rails.SubArc
import Canon.Lemmas.Skein.Relative.Transport
import Canon.Lemmas.MixedLemmas.Skein.EndArc
import Canon.Lemmas.MixedLemmas.Skein.EndFlow
import Canon.Lemmas.MixedLemmas.Skein.Squeeze

/-!
# The level push

The thickened surface `F × ℝ` is pushed along a flow that moves the marked points along the
boundary, the higher points further, and the heights are then changed by a function of the point
reached, so that the framed points over the marked points come to the middle level of
`F × [0, 1]`, one after the other along the boundary.  This induces an isomorphism of relative
skein modules.

## Main definitions

* `MixedLemmas.Skein.levelPush φ η`: the push along the flow `φ` for the heights `η`.

## Main results

* `MixedLemmas.Skein.IsEndCharts.exists_levelPush`: there are a flow and heights for which the
  level push carries `fibreEnds κ β` to `levelEnds κ β`.
* `MixedLemmas.Skein.IsForwardFlow.exists_linearEquiv_levelPush`: the isomorphism of relative skein
  modules which the level push induces.
* `MixedLemmas.Skein.IsEndCharts.exists_linearEquiv_levelEnds`: the same, with the links followed
  down to the surface.
-/

open scoped Manifold ContDiff
open Function Metric Set Skein Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

variable {k : ℕ}

/-- An orientation-preserving diffeomorphism which carries the framed points `ξ` to the framed
points `ξ'` induces an isomorphism of relative skein modules. -/
theorem exists_linearEquiv_image_diffeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] {ξ ξ' : Fin k → ℝ → W}
    (o : Manifold.Orientation I W) (Ψ : W ≃ₘ⟮I, I⟯ W) (hΨ : o.Preserves o Ψ)
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Ψ (ξ i t) = ξ' i t) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : Directed.RelSkeinModule o univ ξ R A ≃ₗ[R] Directed.RelSkeinModule o univ ξ' R A,
      ∀ L, Directed.IsRelLink I univ ξ L →
        e (Directed.RelSkeinModule.mk o univ ξ R A L) =
          Directed.RelSkeinModule.mk o univ ξ' R A (Ψ '' L) := by
  have hξ' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Ψ.symm (ξ' i t) = ξ i t := fun i t ht => by
    rw [← hξ i t ht, Ψ.symm_apply_apply]
  obtain ⟨f, hf⟩ := Directed.RelSkeinModule.exists_linearMap_image_diffeomorph o Ψ hΨ hξ R A
  obtain ⟨g, hg⟩ := Directed.RelSkeinModule.exists_linearMap_image_diffeomorph o Ψ.symm
    hΨ.diffeomorph_symm hξ' R A
  refine ⟨LinearEquiv.ofLinearMap f g (Directed.RelSkeinModule.hom_ext fun L hL => ?_)
    (Directed.RelSkeinModule.hom_ext fun L hL => ?_), hf⟩
  · rw [LinearMap.comp_apply, hg L hL, hf _ (hL.image_diffeomorph Ψ.symm hξ'), image_image]
    simp
  · rw [LinearMap.comp_apply, hf L hL, hg _ (hL.image_diffeomorph Ψ hξ), image_image]
    simp

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The **level push** of the thickened surface `F × ℝ` into `F × [0, 1]`: the points move along the
flow `φ` as in `MixedLemmas.Skein.push`, and the points at the height that `η` has where they arrive
go to the middle level. -/
def levelPush (φ : ℝ → F → F) (η : F → ℝ) (p : F × ℝ) : F × unitInterval :=
  (push φ p, unitInterval.sigmoid (p.2 - η (push φ p)))

/-- The sigmoid function sends `0` to the middle of the unit interval. -/
theorem sigmoid_zero_eq_half : unitInterval.sigmoid 0 = unitInterval.half :=
  Subtype.ext (Real.sigmoid_zero.trans (one_div 2).symm)

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The level push follows the push along the flow, and the points of the middle level come from
points at the height that `η` has where they arrive. -/
theorem push_eq_of_levelPush_eq {φ : ℝ → F → F} {η : F → ℝ} {p : F × ℝ} {q : F × unitInterval}
    (h : levelPush φ η p = q) : push φ p = q.1 ∧ (q.2 = unitInterval.half → p.2 = η q.1) := by
  subst h
  exact ⟨rfl, fun h => sub_eq_zero.1 (unitInterval.sigmoid_injective
    (h.trans sigmoid_zero_eq_half.symm))⟩

variable [IsManifold (𝓡∂ 2) ∞ F] {r : ℕ} {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F}
  {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {φ : ℝ → F → F} {η : F → ℝ}
  {β : Fin k → Fin r}

/-- The push along a flow, with the heights lowered by a function of the point reached, is a
diffeomorphism of the thickened surface which preserves the orientation. -/
theorem IsForwardFlow.exists_diffeomorph (hφ : IsForwardFlow o B φ)
    (hη : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η) :
    ∃ Ψ : (F × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (F × ℝ),
      (∀ p, Ψ p = (push φ p, p.2 - η (push φ p))) ∧
        (thickenedOrientation o).Preserves (thickenedOrientation o) Ψ := by
  obtain ⟨hφ, h0, hadd, -⟩ := hφ
  have hu : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × F × ℝ => p.1 := contMDiff_fst
  have hx : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) (𝓡∂ 2) ∞
      fun p : ℝ × F × ℝ => p.2.1 := contMDiff_fst.comp contMDiff_snd
  have hh : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × F × ℝ => p.2.2 := contMDiff_snd.comp contMDiff_snd
  -- the same map with the times and the heights multiplied by `u`
  have hT : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × F × ℝ => (φ (p.1 * Real.exp p.2.2) p.2.1,
        p.2.2 - p.1 * η (φ (p.1 * Real.exp p.2.2) p.2.1)) := by
    have h := hφ.comp ((hu.mul (Real.contDiff_exp.contMDiff.comp hh)).prodMk hx)
    exact h.prodMk (hh.sub (hu.mul (hη.comp h)))
  have hS : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × F × ℝ => (φ (-(p.1 * Real.exp (p.2.2 + p.1 * η p.2.1))) p.2.1,
        p.2.2 + p.1 * η p.2.1) := by
    have h := hh.add (hu.mul (hη.comp hx))
    exact (hφ.comp ((hu.mul (Real.contDiff_exp.contMDiff.comp h)).neg.prodMk hx)).prodMk h
  let Ψ : ℝ → (F × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (F × ℝ) := fun u =>
    { toFun := fun p => (φ (u * Real.exp p.2) p.1, p.2 - u * η (φ (u * Real.exp p.2) p.1))
      invFun := fun p => (φ (-(u * Real.exp (p.2 + u * η p.1))) p.1, p.2 + u * η p.1)
      left_inv := fun p => by
        beta_reduce
        simp only [sub_add_cancel]
        rw [← hadd, neg_add_cancel, h0]
      right_inv := fun p => by
        beta_reduce
        simp only
        rw [← hadd, add_neg_cancel, h0, add_sub_cancel_right]
      contMDiff_toFun := hT.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hS.comp (contMDiff_const.prodMk contMDiff_id) }
  refine ⟨Ψ 1, fun p => ?_, Manifold.Orientation.preserves_of_diffeomorph_family _ Ψ hT ?_ 1⟩
  · change (φ (1 * Real.exp p.2) p.1, p.2 - 1 * η (φ (1 * Real.exp p.2) p.1)) = _
    rw [one_mul, one_mul]
    rfl
  · ext p
    · change φ (0 * Real.exp p.2) p.1 = p.1
      rw [zero_mul, h0]
    · change p.2 - 0 * η (φ (0 * Real.exp p.2) p.1) = p.2
      rw [zero_mul, sub_zero]

variable [T2Space F]

/-- There is a smooth function on the surface whose value on the segment of length `2` about the
point `exp (i + 1)` of the boundary, in every end chart, is `i + 1`. -/
theorem IsEndCharts.exists_levels (hκ : IsEndCharts o B κ) (k : ℕ) :
    ∃ η : F → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η ∧ ∀ j, ∀ i : Fin k, ∀ t ∈ Icc (-1 : ℝ) 1,
      η ((κ j).symm (halfPoint 0 (t + Real.exp (i + 1)))) = i + 1 := by
  let χ : (i : Fin k) → ContDiffBump ((0, Real.exp (i + 1)) : ℝ × ℝ) := fun i =>
    ⟨1, 2, one_pos, one_lt_two⟩
  let g : EuclideanHalfSpace 2 → ℝ := fun z => ∑ i : Fin k, ((i : ℝ) + 1) * χ i (z.1 0, z.1 1)
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => ∑ i : Fin k, ((i : ℝ) + 1) * χ i p :=
    ContDiff.sum fun i _ => contDiff_const.mul (χ i).contDiff
  have hc : ∀ i : Fin 2, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × EuclideanHalfSpace 2 => p.2.1 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp ((𝓡∂ 2).contMDiff.comp contMDiff_snd)
  have hη := hκ.contMDiff_chartGlue (J := 𝓘(ℝ, ℝ)) (d := fun _ => 0) (g := fun _ _ => g)
    (fun _ => hsm.contMDiff.comp ((hc 0).prodMk_space (hc 1))) contMDiff_const
    ((isCompact_iUnion fun i : Fin k =>
      isCompact_closedBall ((0, Real.exp (i + 1)) : ℝ × ℝ) 2).image continuous_halfPoint)
    fun _ _ z hz => Finset.sum_eq_zero fun i _ => by
      rw [(χ i).zero_of_le_dist, mul_zero]
      by_contra hlt
      exact hz ⟨_, mem_iUnion.2 ⟨i, (not_le.1 hlt).le⟩, halfPoint_eta z⟩
  refine ⟨chartGlue κ (fun _ => g) fun _ => 0,
    hη.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id), fun j i t ht => ?_⟩
  have he : ∀ a b : Fin k, a < b → Real.exp (a + 1) + 3 ≤ Real.exp (b + 1) := fun a b hab => by
    have h1 : (a : ℝ) + 1 + 1 ≤ b + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.succ_le_of_lt hab)
    have h2 := Real.exp_le_exp.2 h1
    have h3 := Real.add_one_le_exp ((a : ℝ) + 1)
    have h4 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    rw [Real.exp_add _ 1] at h2
    nlinarith [Real.exp_one_gt_d9]
  rw [hκ.chartGlue_symm]
  change ∑ l : Fin k, ((l : ℝ) + 1) * χ l (max 0 0, t + Real.exp (i + 1)) = i + 1
  have hd : ∀ l : Fin k, dist ((max 0 0, t + Real.exp (i + 1)) : ℝ × ℝ) (0, Real.exp (l + 1)) =
      |t + Real.exp (i + 1) - Real.exp (l + 1)| := fun l => by
    rw [max_self, Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
  rw [Finset.sum_eq_single i]
  · rw [(χ i).one_of_mem_closedBall, mul_one]
    rw [mem_closedBall, hd, add_sub_cancel_right]
    exact abs_le.2 ht
  · intro l _ hl
    rw [(χ l).zero_of_le_dist, mul_zero]
    rw [hd, le_abs]
    rcases hl.lt_or_gt with h | h
    · exact Or.inl (by linarith [he _ _ h, ht.1])
    · exact Or.inr (by linarith [he _ _ h, ht.2])
  · exact fun h => absurd (Finset.mem_univ i) h

/-- **The level push.**  There are a flow, which moves the marked points forward along the boundary
and near them, up to the time `exp k`, with speed one in the end charts, and heights for which the
level push carries the framed points over the marked points to those after the marked points. -/
theorem IsEndCharts.exists_levelPush (hκ : IsEndCharts o B κ) (k : ℕ) :
    ∃ (φ : ℝ → F → F) (η : F → ℝ), IsForwardFlow o B φ ∧ ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η ∧
      (∀ i t x y, t ∈ Icc 0 (Real.exp k) → x ∈ Icc (0 : ℝ) 2 → |y| ≤ 2 →
        φ t ((κ i).symm (halfPoint x y)) = (κ i).symm (halfPoint x (y + t))) ∧
      ∀ (β : Fin k → Fin r) (i : Fin k), ∀ t ∈ Icc (-1 : ℝ) 1,
        levelPush φ η (fibreEnds κ β i t) = levelEnds κ β i t := by
  obtain ⟨φ, hφ, htr⟩ := hκ.exists_isForwardFlow (Real.exp_pos k)
  obtain ⟨η, hη, hηv⟩ := hκ.exists_levels k
  refine ⟨φ, η, hφ, hη, htr, fun β i t ht => ?_⟩
  have h : push φ (fibreEnds κ β i t) = (κ (β i)).symm (halfPoint 0 (t + Real.exp (i + 1))) :=
    htr _ _ _ _ ⟨(Real.exp_pos _).le,
      Real.exp_le_exp.2 (by exact_mod_cast i.2 : (i : ℝ) + 1 ≤ k)⟩ ⟨le_rfl, two_pos.le⟩
      ((abs_le.2 ht).trans one_le_two)
  refine Prod.ext h ?_
  change unitInterval.sigmoid ((i : ℝ) + 1 - η (push φ (fibreEnds κ β i t))) = _
  rw [h, hηv _ _ t ht, sub_self, sigmoid_zero_eq_half]
  rfl

variable {ξ : Fin k → ℝ → F × ℝ} {ζ : Fin k → ℝ → F × unitInterval}

/-- The level push is a diffeomorphism of the thickened surface, which carries framed points that go
to the middle level to framed points at the height `0`, followed by a squeeze of the heights. -/
theorem IsForwardFlow.exists_levelPush_eq (hφ : IsForwardFlow o B φ)
    (hη : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η) (hξ : IsFramedPoints ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ)
    (hζ : ∀ i t, (ζ i t).2 = unitInterval.half)
    (hξζ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, levelPush φ η (ξ i t) = ζ i t) :
    ∃ (Ψ : (F × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (F × ℝ)) (ξ' : Fin k → ℝ → F × ℝ),
      (thickenedOrientation o).Preserves (thickenedOrientation o) Ψ ∧
      IsFramedPoints ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ' ∧ (∀ i t, (ξ' i t).2 = 0) ∧
      (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Ψ (ξ i t) = ξ' i t) ∧
      (ζ = fun i t => Prod.map id unitInterval.sigmoid (ξ' i t)) ∧
      levelPush φ η = fun p => Prod.map id unitInterval.sigmoid (Ψ p) := by
  obtain ⟨Ψ, hΨ, hΨo⟩ := hφ.exists_diffeomorph hη
  have hsq : levelPush φ η = fun p => Prod.map id unitInterval.sigmoid (Ψ p) := funext fun p => by
    rw [hΨ]
    rfl
  have hlev : ζ = fun i t => Prod.map id unitInterval.sigmoid ((ζ i t).1, 0) :=
    funext fun i => funext fun t => Prod.ext rfl ((hζ i t).trans sigmoid_zero_eq_half.symm)
  have hξ' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Ψ (ξ i t) = ((ζ i t).1, 0) := fun i t ht =>
    (injective_id.prodMap unitInterval.sigmoid_injective)
      ((congrFun hsq _).symm.trans ((hξζ i t ht).trans (congrFun (congrFun hlev i) t)))
  exact ⟨Ψ, _, hΨo, (isFramedPoints_comp hξ Ψ.contMDiff Ψ.injective
    (injective_mfderiv_of_preserves hΨo) fun x hx =>
      (mem_regionBoundary_univ_diffeomorph_iff Ψ x).2 hx).congr_univ fun i t ht =>
        (hξ' i t ht).symm, fun _ _ => rfl, hξ', hlev, hsq⟩

/-- Every relative link of `F × [0, 1]` whose framed points are level pushes of framed points of
`F × ℝ` is the level push of a relative link of `F × ℝ`, with the same parameters on the bands. -/
theorem IsForwardFlow.exists_isRelLinkParam_levelPush (hφ : IsForwardFlow o B φ)
    (hη : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η) (hξ : IsFramedPoints ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ)
    (hζ : ∀ i t, (ζ i t).2 = unitInterval.half)
    (hξζ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, levelPush φ η (ξ i t) = ζ i t) {n m : ℕ}
    {b : Fin n → ℝ × ℝ → F × unitInterval} {a : Fin m → ℝ × ℝ → F × unitInterval}
    (h : IsRelLinkParam ((𝓡∂ 2).prod (𝓡∂ 1)) univ ζ b a) :
    ∃ g : F × unitInterval → F × ℝ,
      IsRelLinkParam ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ (fun i p => g (b i p)) (fun j p => g (a j p)) ∧
      ∀ q ∈ bandSet b ∪ arcSet a, levelPush φ η (g q) = q := by
  obtain ⟨Ψ, ξ', -, hξf, -, hξ', hlev, hsq⟩ := hφ.exists_levelPush_eq hη hξ hζ hξζ
  rw [hlev] at h
  obtain ⟨g, hg, hgs⟩ := exists_isRelLinkParam_squeeze hξf h
  refine ⟨fun q => Ψ.symm (g q), hg.image_diffeomorph Ψ.symm fun i t ht => by
    rw [← hξ' i t ht, Ψ.symm_apply_apply], fun q hq => ?_⟩
  rw [hsq]
  beta_reduce
  rw [Ψ.apply_symm_apply, hgs q hq]

/-- **The level push induces an isomorphism of relative skein modules**, for framed points that it
carries to the middle level. -/
theorem IsForwardFlow.exists_linearEquiv_levelPush (hφ : IsForwardFlow o B φ)
    (hη : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η) (hξ : IsFramedPoints ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ)
    (hζ : ∀ i t, (ζ i t).2 = unitInterval.half)
    (hξζ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, levelPush φ η (ξ i t) = ζ i t) (R : Type*) [CommRing R]
    (A : Rˣ) :
    ∃ e : Directed.RelSkeinModule (thickenedOrientation o) univ ξ R A ≃ₗ[R]
        Directed.RelSkeinModule (o.prod (Manifold.Orientation.icc 0 1)) univ ζ R A,
      ∀ L, Directed.IsRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ L →
        e (Directed.RelSkeinModule.mk _ univ _ R A L) =
          Directed.RelSkeinModule.mk _ univ _ R A (levelPush φ η '' L) := by
  obtain ⟨Ψ, ξ', hΨo, hξf, h0, hξ', hlev, hsq⟩ := hφ.exists_levelPush_eq hη hξ hζ hξζ
  rw [hlev]
  obtain ⟨e, he⟩ := exists_linearEquiv_squeeze o hξf h0 R A
  obtain ⟨f, hf⟩ := exists_linearEquiv_image_diffeomorph _ Ψ hΨo hξ' R A
  refine ⟨f.trans e, fun L hL => ?_⟩
  rw [LinearEquiv.trans_apply, hf L hL, he _ (hL.image_diffeomorph Ψ hξ'), image_image, hsq]

/-- **Links with ends over the marked points are links with ends after them.**  There are a flow `φ`
which moves the marked points forward along the boundary, and heights `η`, for which the relative
skein modules of the framed points over the marked points and after them are isomorphic: the push
along `φ` projects each link of the former kind to the surface as its counterpart of the latter
kind, and the points of the middle level come from points at the height `η`. -/
theorem IsEndCharts.exists_linearEquiv_levelEnds (hκ : IsEndCharts o B κ) (k : ℕ) :
    ∃ (φ : ℝ → F → F) (η : F → ℝ), IsForwardFlow o B φ ∧ ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η ∧
      ∀ (β : Fin k → Fin r) (R : Type*) [CommRing R] (A : Rˣ),
        ∃ e : Directed.RelSkeinModule (thickenedOrientation o) univ (fibreEnds κ β) R A ≃ₗ[R]
            Directed.RelSkeinModule (o.prod (Manifold.Orientation.icc 0 1)) univ
              (levelEnds κ β) R A,
          ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → F × unitInterval) (a : Fin m → ℝ × ℝ → F × unitInterval),
            IsRelLinkParam ((𝓡∂ 2).prod (𝓡∂ 1)) univ (levelEnds κ β) b a →
            ∃ g : F × unitInterval → F × ℝ,
              IsRelLinkParam ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ (fibreEnds κ β) (fun i p => g (b i p))
                (fun j p => g (a j p)) ∧
              e (Directed.RelSkeinModule.mk _ univ _ R A (g '' (bandSet b ∪ arcSet a))) =
                Directed.RelSkeinModule.mk _ univ _ R A (bandSet b ∪ arcSet a) ∧
              ∀ q ∈ bandSet b ∪ arcSet a, push φ (g q) = q.1 ∧
                (q.2 = unitInterval.half → (g q).2 = η q.1) := by
  obtain ⟨φ, η, hφ, hη, -, hβ⟩ := hκ.exists_levelPush k
  refine ⟨φ, η, hφ, hη, fun β R _ A => ?_⟩
  have hξ := isFramedPoints_fibreEnds hκ β
  obtain ⟨e, he⟩ := hφ.exists_linearEquiv_levelPush hη hξ (fun _ _ => rfl) (hβ β) R A
  refine ⟨e, fun n m b a h => ?_⟩
  obtain ⟨g, hg, hgs⟩ := hφ.exists_isRelLinkParam_levelPush hη hξ (fun _ _ => rfl) (hβ β) h
  refine ⟨g, hg, ?_, fun q hq => push_eq_of_levelPush_eq (hgs q hq)⟩
  rw [he _ ⟨n, m, _, _, hg, by rw [image_union, bandSet_comp, arcSet_map]⟩, image_image,
    image_congr hgs, image_id']

end MixedLemmas.Skein
