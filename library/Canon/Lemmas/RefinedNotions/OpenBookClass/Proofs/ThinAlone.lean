/-
The middle generator of thin circles that are wound below the page is alone.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.LeastDisc
import Canon.Lemmas.RefinedNotions.OpenBookClass.MovedExits
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.CountedSurface
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThinFamily
import Canon.Lemmas.RefinedNotions.OpenBookClass.UpperAlone

/-!
# Thin circles that are wound below the page

On the surface of a book the circles of a thin family are moved by an isotopy below the page, so
that they have tips of fingers at a point.  The middles of their arcs over the page are the points
of a generator.  No other generator with its points over the page leads to it by a disc whose domain
is not negative and zero at the point.  So it occurs in the boundary of none of them, at every
vertex of the Floer groups on these circles.

## Main results

* `RefinedNotions.OpenBookClass.IsThinFamily.eq_of_isDomain`: no disc from other generators.
* `RefinedNotions.OpenBookClass.IsThinFamily.orientedCount_eq_zero`: no disc counts.
-/

open Set Filter Function Topology Manifold3 FloerAnalysis FloerAnalysis.Surgery HeegaardFloer
open HeegaardFloer.CurveFamily
open FurtherProofs.ContactClass FurtherProofs.ContactClass.BookFrame
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace RefinedNotions.OpenBookClass

section Band

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {F : WindingFrame S d}
  {i₀ : Fin d} {A : C(S, Circle)} {σ : ℝ × ℝ → ℝ}

/-- Where a lower circle crosses the band of the meridian the angle is not negative. -/
theorem coreLevel_band_nonneg (h : IsBandAngle F A σ) (hA : IsFrameAngle F i₀ A) {s t : ℝ}
    (ht : |t| < 1) {i : Fin d} (hi : F.band F.μ (s, t) ∈ range (F.lower i)) :
    0 ≤ coreLevel F.s₀ (A (F.band F.μ (s, t))) := by
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos s (F.s₀ - 2 * π)
  simp only [zsmul_eq_mul, sub_add_cancel] at hk
  have hl : s - k * (2 * π) ∈ F.level F.μ i := by
    rw [← (F.isRadial F.μ).mem_iff i (s - k * (2 * π), t) ht]
    have := (F.isBand F.μ).periodic_int k (s - k * (2 * π)) t
    rw [sub_add_cancel] at this
    rwa [← this]
  have h0 : 0 ≤ s - k * (2 * π) := by
    by_contra! hneg
    refine hA.notMem_level i _ ⟨lt_of_le_of_ne hk.1 fun e => ?_, hneg⟩ hl
    exact F.level_ne i hl (-2) (by rw [← e]; push_cast; ring)
  rw [h.coreLevel_band h.eq_long_iff_band ht hk, ← h.coreLevel_band hA.eq_one_iff_band ht
    (k := k) ⟨by linarith, by linarith [hk.2, hA.s₀_mem.2]⟩]
  linarith [(coreLevel_mem (2 * π) (A (F.band F.μ (s, t)))).1]

end Band

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  {A : C(B.Surface, Circle)}

/-- The angle of the frame is opposite to the angle of the pages. -/
theorem frameAngle_eq_exp (hA : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p))) (p : B.Surface) :
    A p = Circle.exp (-pageAngle ρ (B.inclusion p)) :=
  Circle.ext (by
    rw [hA, B.angle_eq, map_neg, neg_neg, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg])

/-- So is its value in the period below the longitude, between the page and the longitude. -/
theorem coreLevel_eq_neg (hF : B.IsFrame F)
    (hA : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p))) {p : B.Surface}
    (hp : -B.angle < pageAngle ρ (B.inclusion p)) :
    coreLevel F.s₀ (A p) = -pageAngle ρ (B.inclusion p) := by
  have hs := B.isUpperBands.angle_mem
  have h1 := (Complex.arg_mem_Ioc (-ρ (B.inclusion p))).2
  rw [frameAngle_eq_exp hA, hF.s₀_eq]
  exact coreLevel_exp ⟨by rw [pageAngle]; linarith [hs.2], by linarith⟩

/-- The angle of the pages where this value is not below `-π`. -/
theorem pageAngle_eq_neg (hF : B.IsFrame F)
    (hA : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p))) {p : B.Surface}
    (hp : -π ≤ coreLevel F.s₀ (A p)) :
    pageAngle ρ (B.inclusion p) = -coreLevel F.s₀ (A p) := by
  have hs := B.isUpperBands.angle_mem
  have h1 := (coreLevel_mem F.s₀ (A p)).2.trans_eq hF.s₀_eq
  have h2 : -ρ (B.inclusion p) = (Circle.exp (-coreLevel F.s₀ (A p)) : ℂ) := by
    rw [Circle.exp_neg, exp_coreLevel, Circle.coe_inv_eq_conj, hA, map_neg, Complex.conj_conj]
  rw [pageAngle, h2, Circle.arg_exp (by linarith [hs.2]) (by linarith)]

variable {T : Fin B.number → ℝ × ℝ → B.Surface} {h x : Fin B.number → ℝ}
  {V : Fin (B.number + 1) → Circle → B.Surface} {w : B.Surface} {t τ : Fin (B.number + 1) → ℝ}
  {P : Fin (B.number + 1) → Set ℝ} {r : Fin (B.number + 1) → SignType → ℝ}

/-- The angle along a circle of a thin family is continuous. -/
theorem IsThinFamily.continuous_coreLevel (hV : IsThinFamily F V T h x w t τ P r)
    (hE : ∀ p, A p = Circle.exp F.s₀ → p ∈ range F.long) (j : Fin B.number) :
    Continuous fun θ => coreLevel F.s₀ (A (V j.castSucc (Circle.exp θ))) :=
  continuous_iff_continuousAt.2 fun _ =>
    ((continuousOn_coreLevel_compl F.s₀).continuousAt (isOpen_compl_singleton.mem_nhds fun e =>
      disjoint_left.1 (hV.disjoint_long j) (mem_range_self _) (hE _ e))).comp
        (f := fun θ => A (V j.castSucc (Circle.exp θ)))
        (A.continuous.comp ((hV.isSmoothEmbedding _).isEmbedding.continuous.comp
          Circle.exp.continuous)).continuousAt

/-- It is positive where the circle is cut. -/
theorem IsThinFamily.coreLevel_pos (hV : IsThinFamily F V T h x w t τ P r) (hF : B.IsFrame F)
    (hA : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p))) (j : Fin B.number) :
    0 < coreLevel F.s₀ (A (V j.castSucc (Circle.exp (τ j.castSucc)))) := by
  rw [coreLevel_eq_neg hF hA (hV.angle_bottom j).1]
  linarith [(hV.angle_bottom j).2]

/-- **The top arc** of a circle of a thin family is its part at negative angles. -/
theorem IsThinFamily.mem_iff_coreLevel (hV : IsThinFamily F V T h x w t τ P r) (hF : B.IsFrame F)
    (hA : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p)))
    (hE : ∀ p, A p = Circle.exp F.s₀ → p ∈ range F.long) {j : Fin B.number} {θ : ℝ}
    (hθ : θ ∈ Ico (τ j.castSucc) (τ j.castSucc + 2 * π)) :
    θ ∈ P j.castSucc ↔ coreLevel F.s₀ (A (V j.castSucc (Circle.exp θ))) < 0 := by
  have hπ := Real.pi_pos
  have hs := B.isUpperBands.angle_mem
  refine ⟨fun hP => ?_, fun hneg => ?_⟩
  · have h1 := (hV.mem_iff_angle j θ hθ).1 hP
    rw [coreLevel_eq_neg hF hA (by linarith [h1.1, hs.1])]
    linarith [h1.1]
  set L := fun θ => coreLevel F.s₀ (A (V j.castSucc (Circle.exp θ))) with hL
  have hc : Continuous L := hV.continuous_coreLevel hE j
  have hτ : 0 < L (τ j.castSucc) := hV.coreLevel_pos hF hA j
  have hτ' : 0 < L (τ j.castSucc + 2 * π) := by
    simp only [hL, Circle.exp_add_two_pi]
    exact hτ
  have key : ∀ a ∈ Icc (τ j.castSucc) (τ j.castSucc + 2 * π), 0 < L a →
      ∃ q ∈ uIcc a θ, q ∈ P j.castSucc := fun a ha h0 => by
    obtain ⟨q, hq, e⟩ := intermediate_value_uIcc hc.continuousOn
      (show max (L θ) (-(π / 2)) ∈ uIcc (L a) (L θ) from
        mem_uIcc.2 (.inr ⟨le_max_left _ _, max_le (hneg.le.trans h0.le) (by linarith)⟩))
    have h1 : L q < 0 := e ▸ max_lt hneg (by linarith)
    have h2 : -(π / 2) ≤ L q := e ▸ le_max_right _ _
    have hq' : q ∈ Ico (τ j.castSucc) (τ j.castSucc + 2 * π) := by
      have h3 := ordConnected_Icc.uIcc_subset ha (Ico_subset_Icc_self hθ) hq
      exact ⟨h3.1, lt_of_le_of_ne h3.2 fun e' => h1.not_gt (e' ▸ hτ')⟩
    refine ⟨q, hq, (hV.mem_iff_angle j q hq').2 ?_⟩
    rw [pageAngle_eq_neg hF hA (by linarith : -π ≤ L q)]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨a, ha, haP⟩ := key _ (left_mem_Icc.2 (by linarith)) hτ
  obtain ⟨b, hb, hbP⟩ := key _ (right_mem_Icc.2 (by linarith)) hτ'
  rw [uIcc_of_le hθ.1] at ha
  rw [uIcc_of_ge hθ.2.le] at hb
  exact (hV.ordConnected _).out haP hbP ⟨ha.2, hb.1⟩

/-- The middle of the top arc is on the lower circle of the tunnel. -/
theorem IsThinFamily.middle_mem (hV : IsThinFamily F V T h x w t τ P r) (j : Fin B.number) :
    V j.castSucc (Circle.exp (t j.castSucc)) ∈ range (F.lower j.castSucc) := by
  rw [hV.apply_middle]
  refine (hV.mem_lower_iff j j _ (x j) (Ioo_subset_Icc_self (hV.angle_mem j)) ?_).2 ⟨rfl, rfl⟩
  rw [hV.strip_middle, add_zero]

/-- Maps that fix all points off the part below the page keep the points at negative angles. -/
theorem coreLevel_map_neg_iff (hF : B.IsFrame F)
    (hA : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p))) {Φ : B.Surface → B.Surface}
    (hΦ : Injective Φ) (hfix : ∀ p, pageAngle ρ (B.inclusion p) ∉ Ioo (-B.angle) 0 → Φ p = p)
    (p : B.Surface) : coreLevel F.s₀ (A (Φ p)) < 0 ↔ coreLevel F.s₀ (A p) < 0 := by
  by_cases hp : pageAngle ρ (B.inclusion p) ∈ Ioo (-B.angle) 0
  · have hp' : pageAngle ρ (B.inclusion (Φ p)) ∈ Ioo (-B.angle) 0 :=
      by_contra fun h' => h' ((hΦ (hfix _ h')).symm ▸ hp)
    rw [coreLevel_eq_neg hF hA hp.1, coreLevel_eq_neg hF hA hp'.1]
    exact iff_of_false (by linarith [hp'.2]) (by linarith [hp.2])
  · rw [hfix p hp]

/-- Isotopies below the page that fix the circle of the meridian fix the top arcs. -/
theorem IsThinFamily.map_apply (hV : IsThinFamily F V T h x w t τ P r) (hF : B.IsFrame F)
    (D : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ)
      ({p | pageAngle ρ (B.inclusion p) ∈ Ioo (-B.angle) 0}ᶜ ∪ range (V F.μ)))
    {l : Fin (B.number + 1)} {θ : ℝ} (hθ : θ ∈ P l) :
    D.map 1 (V l (Circle.exp θ)) = V l (Circle.exp θ) := by
  obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
  refine D.map_eq_self 1 _ ?_
  cases l using Fin.lastCases with
  | last => exact .inr (hT.index_eq ▸ mem_range_self _)
  | cast j =>
    exact .inl fun h' => ((hV.mem_iff_angle j θ
      (Ioo_subset_Ico_self (hV.subset_Ioo _ hθ))).1 hθ).1.not_gt h'.2

/-- **The middle generator of a wound thin family is alone**: no positive disc leads to it from
another generator over the page. -/
theorem IsThinFamily.eq_of_isDomain (hV : IsThinFamily F V T h x w t τ P r) (hF : B.IsFrame F)
    (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ)
    (hA : IsFrameAngle F (Fin.last B.number) A)
    (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p)))
    (D : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ)
      ({p | pageAngle ρ (B.inclusion p) ∈ Ioo (-B.angle) 0}ᶜ ∪ range (V F.μ)))
    (hcross : Crosses F.lower fun i => D.map 1 ∘ V i) (hw : w ∈ range F.long)
    (hwL : ∀ i, w ∉ range (F.lower i)) (hwV : ∀ i, w ∉ range (V i)) {N : ℕ} (hN : 0 < N)
    (htip : HasTips (fun i => D.map 1 ∘ V i) F.μ
      {p | 0 < (A p : ℂ).im ∧ ∀ i, p ∉ range (F.lower i)} w N)
    {y z : SymmetricProductSpace B.Surface (B.number + 1)}
    (hz : z = SymmetricProductSpace.mk fun j => V j (Circle.exp (t j)))
    (hyL : y ∈ torus (range ∘ F.lower)) (hyV : y ∈ torus (range ∘ fun i => D.map 1 ∘ V i))
    (hy : ∀ i : {i // i ≠ Fin.last B.number}, ∃ p ∈ SymmetricProductSpace.points y,
      p ∈ range (F.lower i) ∩ {q | coreLevel F.s₀ (A q) < 0})
    {ψ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ fun i => D.map 1 ∘ V i)) y z}
    {g : B.Surface → ℤ}
    (hg : IsDomain (range ∘ F.lower) (range ∘ fun i => D.map 1 ∘ V i) ψ g)
    (hpos : ∀ p ∈ offCurves (range ∘ F.lower) (range ∘ fun i => D.map 1 ∘ V i), 0 ≤ g p)
    (hw0 : g w = 0) : y = z := by
  subst hz
  have hπ := Real.pi_pos
  have hs := B.isUpperBands.angle_mem
  obtain ⟨σ, hσ⟩ := hF.exists_isBandAngle hρ hAρ
  have hE : ∀ p, A p = Circle.exp F.s₀ → p ∈ range F.long := fun p => (hσ.eq_long_iff p).1
  obtain ⟨δ, σ', hT⟩ := hF.exists_isTubeFrame
  have hμ : F.μ = Fin.last B.number := hT.index_eq
  set W : Fin (B.number + 1) → Circle → B.Surface := fun i => D.map 1 ∘ V i with hW
  have hfix : ∀ p, pageAngle ρ (B.inclusion p) ∉ Ioo (-B.angle) 0 → D.map 1 p = p :=
    fun p hp => D.map_eq_self 1 p (.inl hp)
  have hWμ : W F.μ = V F.μ := funext fun u => D.map_eq_self 1 _ (.inr (mem_range_self u))
  have hlong : ∀ p ∈ range F.long, pageAngle ρ (B.inclusion p) ∉ Ioo (-B.angle) 0 :=
    fun p hp hp' => by
      have h1 := coreLevel_eq_neg hF hAρ hp'.1
      have h2 := (hσ.eq_long_iff p).2 hp
      rw [h2, ← Circle.exp_sub_two_pi, coreLevel_exp ⟨le_rfl, by linarith⟩, hF.s₀_eq] at h1
      linarith [hp'.2, hs.2]
  have hWneg := fun l u => coreLevel_map_neg_iff hF hAρ (D.map 1).injective hfix (V l u)
  have hband : ∀ s, V F.μ (Circle.exp s) = F.band F.μ (s, 1 / 64) := fun s => by
    rw [hμ, hV.last_eq, ← hμ]
    exact Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph fun _ => rfl) s
  have h64 : |(1 / 64 : ℝ)| < 1 := by norm_num
  -- the circles are level
  have hlev : IsLevelFamily F A (fun _ => 1 / 64) W :=
    (hA.isLevelFamily_of_graph hV.isSmoothEmbedding hV.disjoint (fun j hj u hu => by
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hμ ▸ hj)
      exact disjoint_left.1 (hV.disjoint_long i) ⟨u, rfl⟩ hu) (hμ ▸ hV.last_eq) contDiff_const
        (fun _ => rfl) fun _ => h64).moved hV.isSmoothEmbedding D
          (fun p hp => .inl (hlong p hp)) (.of_forall fun s => .inr (mem_range_self _))
  -- angles at which the moved circles are off the lower ones
  have hcut : ∀ j : Fin B.number, ∃ a, (∀ i, W j.castSucc (Circle.exp a) ∉ range (F.lower i)) ∧
      P j.castSucc ⊆ Ioo a (a + 2 * π) := fun j => by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      ((hV.continuous_coreLevel hE j).continuousAt.eventually
        (lt_mem_nhds (hV.coreLevel_pos hF hAρ j)))
    have hfin : {u | W j.castSucc u ∈ circleSet F.lower}.Finite :=
      ((finite_curves_inter F.isCurveFamily_lower hlev.isCurveFamily hcross).preimage
        (hlev.isCurveFamily.injective j.castSucc).injOn).subset fun u hu =>
          ⟨hu, mem_iUnion.2 ⟨_, mem_range_self u⟩⟩
    have hinj : InjOn Circle.exp (Ioo (τ j.castSucc) (τ j.castSucc + min ε π)) :=
      fun a ha b hb e => by
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
        have h1 := min_le_right ε π
        have h2 : (-1 : ℝ) < m := by nlinarith [ha.1, hb.2]
        have h3 : (m : ℝ) < 1 := by nlinarith [ha.2, hb.1]
        obtain rfl : m = 0 := by
          have h2' : -1 < m := by exact_mod_cast h2
          have h3' : m < 1 := by exact_mod_cast h3
          omega
        simpa using hm
    obtain ⟨_, ⟨a, ha, rfl⟩, hau⟩ := ((Ioo_infinite (lt_add_of_pos_right _
      (lt_min hε hπ))).image hinj).exists_notMem_finite hfin
    refine ⟨a, fun i hi => hau (mem_iUnion.2 ⟨i, hi⟩), fun θ hθ => ?_⟩
    have h2 := hV.subset_Ioo _ hθ
    refine ⟨lt_of_not_ge fun h3 => ?_, by linarith [h2.2, ha.1]⟩
    refine ((hV.mem_iff_coreLevel hF hAρ hE (Ioo_subset_Ico_self h2)).1 hθ).not_gt (hball ?_)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [h2.1], by linarith [ha.2, min_le_left ε π]⟩
  choose a ha haP using hcut
  have htop : ∀ j : Fin B.number, ∀ θ ∈ P j.castSucc,
      pageAngle ρ (B.inclusion (V j.castSucc (Circle.exp θ))) ∈ Ioo 0 π := fun j θ hθ =>
    (hV.mem_iff_angle j θ (Ioo_subset_Ico_self (hV.subset_Ioo _ hθ))).1 hθ
  have hWV : ∀ l, ∀ θ ∈ P l, W l (Circle.exp θ) = V l (Circle.exp θ) :=
    fun l θ hθ => hV.map_apply hF D hθ
  obtain ⟨hτl, htl, hPl⟩ := hV.last
  have hlast : V F.μ (Circle.exp (2 * π)) ∈ range (F.lower (Fin.last B.number)) := by
    rw [hband, ← hA.eq_one_iff, ← Circle.exp_two_pi, hA.eq_one_iff_band _ _ h64]
  have hoffμ : ∀ u i, W F.μ u ∈ range (F.lower i) → ¬coreLevel F.s₀ (A (W F.μ u)) < 0 :=
    fun u i hi => by
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [hWμ, hband] at hi ⊢
      exact (coreLevel_band_nonneg hσ hA h64 hi).not_gt
  have hμt : ∀ u, W F.μ u ∈ range (F.lower (Fin.last B.number)) →
      u = Circle.exp (t F.μ) := fun u hu => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [hWμ, hband, ← hA.eq_one_iff, ← Circle.exp_two_pi, hA.eq_one_iff_band _ _ h64] at hu
    rw [hu, hμ, htl]
  have hPA : ∀ l, l ≠ F.μ → ∀ u, coreLevel F.s₀ (A (W l u)) < 0 →
      ∃ θ ∈ P l, Circle.exp θ = u := fun l hl u hu => by
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (hμ ▸ hl)
    obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective u
    obtain ⟨θ, hθ, e⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos θ₀ (τ j.castSucc)
    rw [e] at hu ⊢
    exact ⟨θ, (hV.mem_iff_coreLevel hF hAρ hE hθ).2 ((hWneg _ _).1 hu), rfl⟩
  refine eq_of_isDomain_of_upper hA hE hlev hoffμ hμt hV.ordConnected
    (τ := Fin.lastCases F.s₀ a) (r := r) (fun l => ?_) hV.mem (fun l i => ?_) ?_ hPA
    (fun j θ hθ hne _ => ?_) ?_ (fun p hp => hp.2) (fun l θ hθ hθU => ?_) hN htip ?_
    (congrArg _ (funext fun l => hWV l _ (hV.mem l))) ⟨_, fun l => ?_, rfl⟩ (fun ⟨i, hi⟩ => ?_)
    hyL hyV hy hg hpos hw0
  · cases l using Fin.lastCases with
    | last =>
      rw [hPl, singleton_subset_iff, Fin.lastCases_last]
      exact ⟨hA.s₀_mem.2, by linarith [hA.s₀_mem.1]⟩
    | cast j => rw [Fin.lastCases_castSucc]; exact haP j
  · cases l using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last, ← hμ, hWμ, hband]
      exact fun hi => F.notMem_lower h64 (mem_iUnion.2 ⟨i, hi⟩)
    | cast j => rw [Fin.lastCases_castSucc]; exact ha j i
  · rw [hμ, Fin.lastCases_last]
  · cases j using Fin.lastCases with
    | last => exact absurd ((hPl ▸ hθ : θ ∈ ({2 * π} : Set ℝ)).trans htl.symm) hne
    | cast j =>
      obtain ⟨C, hC⟩ := hV.exists_exit _ θ hθ hne
      exact ⟨C, hC.of_eqOn hWV (hV.mem _) (hV.isOpen j) fun q hq hq' => ⟨_, hV.mem_last j q hq hq'⟩⟩
  · rw [ofPred_and, ofPred_forall]
    exact (isOpen_lt continuous_const (Complex.continuous_im.comp
      (continuous_subtype_val.comp A.continuous))).inter (isOpen_iInter_of_finite fun i =>
        (isCompact_range (F.lower_isSmoothEmbedding i).contMDiff.continuous).isClosed.isOpen_compl)
  · cases l using Fin.lastCases with
    | last =>
      obtain rfl : θ = 2 * π := (hPl ▸ hθ : θ ∈ ({2 * π} : Set ℝ))
      exact hθU.2 _ (congrFun (hμ ▸ hWμ) _ ▸ hμ ▸ hlast)
    | cast j =>
      have h1 := htop j θ hθ
      have h2 := hθU.1
      rw [hWV _ θ hθ, frameAngle_eq_exp hAρ, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
        Real.sin_neg, neg_pos] at h2
      exact h2.not_gt (Real.sin_pos_of_pos_of_lt_pi h1.1 h1.2)
  · rw [offCurves_eq, mem_compl_iff, mem_iUnion]
    rintro ⟨i, hi | ⟨u, hu⟩⟩
    · exact hwL i hi
    · exact hwV i ⟨u, (D.map 1).injective (hu.trans (hfix w (hlong w hw)).symm)⟩
  · cases l using Fin.lastCases with
    | last => rw [htl, ← hμ]; exact hμ ▸ hlast
    | cast j => exact hV.middle_mem j
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    exact ⟨_, SymmetricProductSpace.mem_points_mk.2 ⟨j.castSucc, rfl⟩, hV.middle_mem j,
      (hV.mem_iff_coreLevel hF hAρ hE (Ioo_subset_Ico_self (hV.subset_Ioo _ (hV.mem _)))).1
        (hV.mem _)⟩

/-- **The middle generator occurs in no boundary** of a generator over the page. -/
theorem IsThinFamily.orientedCount_eq_zero (hV : IsThinFamily F V T h x w t τ P r)
    (hF : B.IsFrame F) (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ)
    (hA : IsFrameAngle F (Fin.last B.number) A)
    (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p)))
    (D : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ)
      ({p | pageAngle ρ (B.inclusion p) ∈ Ioo (-B.angle) 0}ᶜ ∪ range (V F.μ)))
    (hcross : Crosses F.lower fun i => D.map 1 ∘ V i) (hw : w ∈ range F.long)
    (hwL : ∀ i, w ∉ range (F.lower i)) (hwV : ∀ i, w ∉ range (V i)) {N : ℕ} (hN : 0 < N)
    (htip : HasTips (fun i => D.map 1 ∘ V i) F.μ
      {p | 0 < (A p : ℂ).im ∧ ∀ i, p ∉ range (F.lower i)} w N) {Y : BasedThreeManifold}
    {s : Y.SpinClass} {n : FloerVertex Y Flavour.hat s} {ι : B.Surface → Y.carrier}
    {H : Set Y.carrier} (hD : IsComplexHeegaardDiagram Y.orientation (B.number + 1) 1
      n.diagram.lowerBody H (fun i => ι ∘ F.lower i) (fun i => ι ∘ D.map 1 ∘ V i) (fun _ => ι w) ι)
    (hι : ι w = Y.basepoint)
    (ha : (range fun i => range (n.diagram.inclusion ∘ n.diagram.lower i)) =
      range fun i => range (ι ∘ F.lower i))
    (hb : (range fun i => range (n.diagram.inclusion ∘ n.diagram.upper i)) =
      range fun i => range (ι ∘ D.map 1 ∘ V i)) {Z : Set n.diagram.Generator} {y z : Z}
    (hz : ∀ j, ∃ p ∈ SymmetricProductSpace.points z.1.1,
      n.diagram.inclusion p = ι (V j (Circle.exp (t j))))
    (hy : ∀ i ≠ Fin.last B.number, ∃ p ∈ SymmetricProductSpace.points y.1.1,
      ∃ q ∈ range (F.lower i), n.diagram.inclusion p = ι q ∧ coreLevel F.s₀ (A q) < 0)
    (o : n.diagram.Orientations) : orientedCount o n.path y z 0 = 0 := by
  by_contra hne
  have hinj : Injective ι := hD.complexStructure.isEmbedding.injective
  have hmem : ∀ {v : SymmetricProductSpace B.Surface (B.number + 1)} {v' : n.diagram.SymProduct},
      (SymmetricProductSpace.points v).map ι =
        (SymmetricProductSpace.points v').map n.diagram.inclusion → ∀ {q},
      (∃ p ∈ SymmetricProductSpace.points v', n.diagram.inclusion p = ι q) →
        q ∈ SymmetricProductSpace.points v := fun {v v'} e {q} ⟨p, hp, hpq⟩ => by
    have h1 := Multiset.mem_map_of_mem n.diagram.inclusion hp
    rw [← e, hpq] at h1
    obtain ⟨q', hq, e'⟩ := Multiset.mem_map.1 h1
    exact hinj e' ▸ hq
  obtain ⟨y', hy', z', hz', hyp, hzp, hyz, φ, f, hf, hpos, hw0⟩ :=
    exists_isDomain_of_surface (D := n.diagram) (g := B.number + 1) B.number.succ_pos
      (ι := ι) (α := F.lower) (β := fun i => D.map 1 ∘ V i) (w := w) hD ha hb
      (n.inclusion_basepoint.trans hι.symm) n.mem_generic.1 hne
  have hz₀ := eq_mk_of_forall_mem_points (γ := fun i => D.map 1 ∘ V i) (fun i j hij => by
      simp only [range_comp]
      exact disjoint_image_of_injective (D.map 1).injective (hV.disjoint hij)) hz'.2
    (c := fun j => Circle.exp (t j)) fun j => by
      rw [comp_apply, hV.map_apply hF D (hV.mem j)]
      exact hmem hzp (hz j)
  refine hyz (hV.eq_of_isDomain hF hρ hA hAρ D hcross hw hwL hwV hN htip
    (hz₀.trans (congrArg _ (funext fun j => hV.map_apply hF D (hV.mem j)))) hy'.1 hy'.2
      (fun i => ?_) hf hpos hw0)
  obtain ⟨p, hp, q, hq, hpq, hneg⟩ := hy i i.2
  exact ⟨q, hmem hyp ⟨p, hp, hpq⟩, hq, hneg⟩

end RefinedNotions.OpenBookClass

end
