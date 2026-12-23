/-
The positions of the legs along a smooth family of ribbon diagrams.
-/
import Canon.Lemmas.RibbonGraph.Tail.Follow
import Canon.Lemmas.RibbonGraph.TailExists.Legs
import Canon.Lemmas.Reidemeister.Smooth.MovingCurve
import Canon.RibbonGraph.Family

/-!
# The legs of a smooth family of ribbon diagrams

In a smooth family of ribbon diagrams the ribbons may slide along the bases of the coupons to
which they are attached.  The position of a leg along its base is the solution of the equation
that says that the square of the coupon passes through the end of the ribbon; the square is an
immersion, so by the implicit function theorem the position is a smooth function of the time.

## Main results

* `RibbonGraphB.Diagram.Family.exists_contDiffOn_legX`: the positions of the legs depend smoothly
  on the time.
* `RibbonGraphB.Diagram.Family.tendsto_tailColumn`: so the columns from which the tails of the
  coupons hang depend continuously on the time.
-/

open CategoryTheory MonoidalCategory Set Filter Function
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- A real equation in a parameter and a real variable that is smooth near a zero at which its
derivative in the variable does not vanish has near that zero a solution, smooth at the
parameter of the zero, and no other. -/
theorem exists_implicit_real {f : ℝ × ℝ → ℝ} {t₁ x₁ : ℝ} (hf : ContDiffAt ℝ ∞ f (t₁, x₁))
    (h0 : f (t₁, x₁) = 0) (hd : fderiv ℝ f (t₁, x₁) (0, 1) ≠ 0) :
    ∃ ψ : ℝ → ℝ, ContDiffAt ℝ ∞ ψ t₁ ∧ ∀ᶠ z in 𝓝 (t₁, x₁), f z = 0 → z.2 = ψ z.1 := by
  have hinv : (fderiv ℝ f (t₁, x₁) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd),
      ContinuousLinearMap.ext_ring (by simp)⟩
  obtain ⟨ψ, -, hψ, -, huniq⟩ := Reidemeister.Smooth.exists_implicit hf (by simp) hinv
  obtain ⟨δ, hδ, -, ε, hε, hsol⟩ := huniq 1 one_pos
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds t₁ hε) (Metric.ball_mem_nhds x₁ hδ)]
    with z hz hz0
  exact (hsol z.1 (Metric.mem_ball.1 hz.1)).2.2 z.2 (Metric.mem_ball.1 hz.2)
    (hz0.trans h0.symm)

/-- A vector of space that is not zero has a positive scalar product with itself. -/
theorem sum_sq_pos {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    0 < v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2 := by
  by_contra h
  have h1 := mul_self_nonneg v.1
  have h2 := mul_self_nonneg v.2.1
  have h3 := mul_self_nonneg v.2.2
  refine hv (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> exact mul_self_eq_zero.1 (by linarith)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {I : Set ℝ}

/-- The column of the tail of a coupon lies half way from the last leg below it to the side. -/
theorem tailColumn_eq_legX (D : Diagram A B) (c : Fin D.graph.coupons)
    (h : 0 < (D.graph.legs c false).length) :
    D.tailColumn c = (1 + D.legX ⟨c, false, ⟨(D.graph.legs c false).length - 1,
      Nat.sub_lt h one_pos⟩⟩) / 2 := by
  have hlen := D.length_legPos c false
  have hne : D.legPos c false ≠ [] := fun h' => h.ne' (by rw [← hlen, h', List.length_nil])
  unfold tailColumn
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some,
    List.getLast_eq_getElem hne, legX_eq_get, List.get_eq_getElem]
  simp only [hlen]

namespace Family

variable (F : Family A B I)

/-- **The positions of the legs depend continuously on the time.** -/
theorem eventually_legX_mem (hI : IsOpen I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {U : Set (F.graph.Leg → ℝ)} (hU : U ∈ 𝓝 (F.diagram t₀ ht₀).legX) :
    ∀ᶠ t in 𝓝 t₀, ∀ ht : t ∈ I, (F.diagram t ht).legX ∈ U := by
  have h := eventually_forall_mem_of_legX (D := F.diagram t₀ ht₀)
    (γ := fun r p s => F.strand r (p, s)) (κ := fun c p q => F.plaque c (p, q)) (p₀ := t₀)
    (fun r s _ => ((F.strand_contDiffOn r).contDiffAt
      ((hI.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ s⟩)).continuousAt)
    (fun c q => ((F.plaque_contDiffOn c).contDiffAt
      ((hI.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ q⟩)).continuousAt)
    (fun _ _ _ => rfl) (fun _ => rfl) hU
  filter_upwards [h] with t ht hI'
  exact ht _ fun ℓ =>
    ⟨Ioo_subset_Icc_self ((F.diagram t hI').legX_mem_Ioo ℓ),
      ((F.diagram t hI').strand_legEnd ℓ).symm⟩

open Classical in
/-- **The positions of the legs depend smoothly on the time.** -/
theorem exists_contDiffOn_legX (hI : IsOpen I) :
    ∃ x : F.graph.Leg → ℝ → ℝ, (∀ ℓ, ContDiffOn ℝ ∞ (x ℓ) I) ∧
      ∀ t (ht : t ∈ I) (ℓ : F.graph.Leg), (F.diagram t ht).legX ℓ = x ℓ t := by
  obtain ⟨x, hx⟩ : ∃ x : F.graph.Leg → ℝ → ℝ,
      ∀ t (ht : t ∈ I) (ℓ : F.graph.Leg), (F.diagram t ht).legX ℓ = x ℓ t :=
    (fun f => ⟨fun ℓ t => if ht : t ∈ I then f t ht ℓ else 0, fun t ht ℓ => by simp [ht]⟩ :
      ∀ f : ∀ t, t ∈ I → F.graph.Leg → ℝ, ∃ x : F.graph.Leg → ℝ → ℝ,
        ∀ t (ht : t ∈ I) (ℓ : F.graph.Leg), f t ht ℓ = x ℓ t)
      fun t ht ℓ => (F.diagram t ht).legX ℓ
  refine ⟨x, fun ℓ t₁ ht₁ => ContDiffAt.contDiffWithinAt ?_, hx⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ × ℝ × ℝ, v = fderiv ℝ (fun q => F.plaque ℓ.coupon (t₁, q))
      (x ℓ t₁, level ℓ.top) (1, 0) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ,
      ∀ w, L w = v.1 * w.1 + v.2.1 * w.2.1 + v.2.2 * w.2.2 :=
    ⟨v.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      v.2.1 • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
      v.2.2 • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))),
      fun w => by simp⟩
  have hbase : (F.diagram t₁ ht₁).legBase ℓ = (x ℓ t₁, level ℓ.top) := by
    unfold legBase
    rw [hx t₁ ht₁ ℓ]
  have hvpos : 0 < L v := by
    rw [hL]
    refine sum_sq_pos fun h0 => ?_
    have hinj := (F.diagram t₁ ht₁).plaque_immersion ℓ.coupon _
      ((F.diagram t₁ ht₁).legBase_mem_unitSquare ℓ)
    rw [hbase] at hinj
    have h := @hinj (1, 0) 0 (by
      rw [map_zero, ← h0, hv]
      rfl)
    exact one_ne_zero (congrArg Prod.fst h)
  obtain ⟨g, hg⟩ : ∃ g : ℝ × ℝ → ℝ, g = fun z =>
      L (F.plaque ℓ.coupon (z.1, z.2, level ℓ.top) -
        F.strand (F.graph.legEnd ℓ).1 (z.1, level (F.graph.legEnd ℓ).2)) := ⟨_, rfl⟩
  have hzero : ∀ t (ht : t ∈ I), g (t, x ℓ t) = 0 := by
    intro t ht
    have h := (F.diagram t ht).strand_legEnd ℓ
    have h' : (F.diagram t ht).legBase ℓ = (x ℓ t, level ℓ.top) := by
      unfold legBase
      rw [hx t ht ℓ]
    rw [h'] at h
    have hps : F.plaque ℓ.coupon (t, x ℓ t, level ℓ.top) =
        F.strand (F.graph.legEnd ℓ).1 (t, level (F.graph.legEnd ℓ).2) := h.symm
    rw [hg]
    simp only
    rw [hps, sub_self, map_zero]
  have hκ : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => F.plaque ℓ.coupon (z.1, z.2, level ℓ.top))
      (t₁, x ℓ t₁) :=
    ((F.plaque_contDiffOn ℓ.coupon).contDiffAt
      ((hI.prod isOpen_univ).mem_nhds ⟨ht₁, mem_univ (x ℓ t₁, level ℓ.top)⟩)).comp (t₁, x ℓ t₁)
        (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))
  have hγ : ContDiffAt ℝ ∞
      (fun z : ℝ × ℝ => F.strand (F.graph.legEnd ℓ).1 (z.1, level (F.graph.legEnd ℓ).2))
      (t₁, x ℓ t₁) :=
    ((F.strand_contDiffOn (F.graph.legEnd ℓ).1).contDiffAt
      ((hI.prod isOpen_univ).mem_nhds ⟨ht₁, mem_univ (level (F.graph.legEnd ℓ).2)⟩)).comp
        (t₁, x ℓ t₁) (contDiffAt_fst.prodMk contDiffAt_const)
  have hgc : ContDiffAt ℝ ∞ g (t₁, x ℓ t₁) := by
    rw [hg]
    exact L.contDiff.contDiffAt.comp _ (hκ.sub hγ)
  have hd : fderiv ℝ g (t₁, x ℓ t₁) (0, 1) = L v := by
    have hline : HasDerivAt (fun y : ℝ => (t₁, y)) ((0 : ℝ), (1 : ℝ)) (x ℓ t₁) :=
      (hasDerivAt_const _ t₁).prodMk (hasDerivAt_id _)
    have h1 := (hgc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (x ℓ t₁) hline
    have hq : HasDerivAt (fun y : ℝ => (y, level ℓ.top)) ((1 : ℝ), (0 : ℝ)) (x ℓ t₁) :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have hP : DifferentiableAt ℝ (fun q => F.plaque ℓ.coupon (t₁, q))
        (x ℓ t₁, level ℓ.top) :=
      ((F.diagram t₁ ht₁).plaque_contDiff ℓ.coupon).differentiable (by simp) _
    have h2 : HasDerivAt (fun y : ℝ => F.plaque ℓ.coupon (t₁, (y, level ℓ.top))) v (x ℓ t₁) := by
      rw [hv]
      exact hP.hasFDerivAt.comp_hasDerivAt (x ℓ t₁) hq
    have h4 := L.hasFDerivAt.comp_hasDerivAt (x ℓ t₁) (h2.sub_const
      (F.strand (F.graph.legEnd ℓ).1 (t₁, level (F.graph.legEnd ℓ).2)))
    have h3 : HasDerivAt (g ∘ fun y : ℝ => (t₁, y)) (L v) (x ℓ t₁) := by
      rw [hg]
      exact h4
    exact h1.unique h3
  obtain ⟨ψ, hψ, huniq⟩ := exists_implicit_real hgc (hzero t₁ ht₁) (by rw [hd]; exact hvpos.ne')
  rw [nhds_prod_eq] at huniq
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 huniq
  have hnear : ∀ᶠ t in 𝓝 t₁, ∀ ht : t ∈ I, pb (x ℓ t) := by
    have hU : {z : F.graph.Leg → ℝ | pb (z ℓ)} ∈ 𝓝 (F.diagram t₁ ht₁).legX := by
      have hpb' : {y | pb y} ∈ 𝓝 ((F.diagram t₁ ht₁).legX ℓ) := by
        rw [hx t₁ ht₁ ℓ]
        exact hpb
      exact (continuous_apply ℓ).continuousAt.preimage_mem_nhds hpb'
    filter_upwards [F.eventually_legX_mem hI ht₁ hU] with t ht hI'
    rw [← hx t hI' ℓ]
    exact ht hI'
  refine hψ.congr_of_eventuallyEq ?_
  filter_upwards [hI.mem_nhds ht₁, hpa, hnear] with t ht h1 h2
  exact hab h1 (h2 ht) (hzero t ht)

/-- **The columns of the tails depend continuously on the time.** -/
theorem tendsto_tailColumn (hI : IsOpen I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (c : Fin F.graph.coupons)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, ∀ ht : t ∈ I,
      |(F.diagram t ht).tailColumn c - (F.diagram t₀ ht₀).tailColumn c| < ε := by
  rcases Nat.eq_zero_or_pos (F.graph.legs c false).length with h0 | hpos
  · refine Eventually.of_forall fun t ht => ?_
    have hnil : ∀ (u : ℝ) (hu : u ∈ I), (F.diagram u hu).legPos c false = [] := fun u hu =>
      List.length_eq_zero_iff.1 (((F.diagram u hu).length_legPos c false).trans h0)
    unfold tailColumn
    rw [hnil t ht, hnil t₀ ht₀, sub_self, abs_zero]
    exact hε
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : F.graph.Leg, ∀ (u : ℝ) (hu : u ∈ I),
      (F.diagram u hu).tailColumn c = (1 + (F.diagram u hu).legX ℓ) / 2 :=
    ⟨⟨c, false, ⟨(F.graph.legs c false).length - 1, Nat.sub_lt hpos one_pos⟩⟩,
      fun u hu => (F.diagram u hu).tailColumn_eq_legX c hpos⟩
  have hU : {z : F.graph.Leg → ℝ | |z ℓ - (F.diagram t₀ ht₀).legX ℓ| < ε} ∈
      𝓝 (F.diagram t₀ ht₀).legX :=
    (isOpen_lt (((continuous_apply ℓ).sub continuous_const).abs) continuous_const).mem_nhds
      (show |_ - _| < ε by rwa [sub_self, abs_zero])
  filter_upwards [F.eventually_legX_mem hI ht₀ hU] with t ht hI'
  have h : |(F.diagram t hI').legX ℓ - (F.diagram t₀ ht₀).legX ℓ| < ε := ht hI'
  rw [hℓ t hI', hℓ t₀ ht₀]
  rw [abs_lt] at h ⊢
  exact ⟨by linarith, by linarith⟩

end Family

end Diagram

end RibbonGraphB

end
