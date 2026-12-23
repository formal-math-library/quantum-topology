/-
The sewn series along a path of adapted curves: horizontal in the parameter, almost along the path.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.Forms
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.PathData
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.PathNodalData
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.PlumbedMotions
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.SewnDeformation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.SewnHorizontal
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Equiv
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.Exists
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.MotionDifference
import Canon.Lemmas.FurtherNotions.Ghost.Horizontal

/-!
# The sewn series near a time of a path

On one interval of times and one interval of parameters the sums of the sewn series are vacua of
the plumbed curves, times the factor of the horizontal sums they are horizontal in the parameter,
and along the path they are horizontal up to the defect of the scalars along the lift of zero,
which is `O(t)`.

## Main results

* `FarTopology.ConformalBlocks.exists_sewnForm_germ`: the germ along a path.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Topology
open BordismB CFT ModularFunctor Metric Set Filter

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ}

/-- Coefficients of horizontal vacua are bounded on compact intervals of time. -/
theorem exists_norm_sewnCoeff_le (G : S.Glueing p q g S') (γ : SewingFamily hN K)
    {c : ℝ → PointedCurve S m} (hc : PointedCurve.IsSmoothPath c)
    {l : S'.points → LevelLabel hN K} {μ : LevelLabel hN K}
    {Ψ : ℝ → Module.Dual ℂ
      (StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) m)}
    (hΨ : IsHorizontal hN c (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) Ψ)
    (a b : ℝ) (D : ℤ)
    (w : StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S' l)) m) :
    ∃ B, ∀ s ∈ Icc a b, ‖sewnCoeff G γ l μ D (Ψ s) w‖ ≤ B := by
  obtain ⟨v, hv⟩ := exists_sewnCoeff_eq_apply G γ l μ D w
  simp only [hv]
  refine isCompact_Icc.exists_bound_of_continuousOn fun s _ => ?_
  obtain ⟨V, ℓ, hV⟩ := PointedCurve.exists_isMotion hc s
  obtain ⟨σ, hσ⟩ := exists_isNormalisedConnectionAt (c s)
  exact ((isHorizontal_iff hc S.isIntegralLagrangian).1 hΨ s V ℓ σ hV hσ
    v).continuousAt.continuousWithinAt

/-- **The sewn series along a path near a time.**  Along a path of adapted curves with fixed
points and a further point on each component, near each time the series with factor one are vacua
of plumbed curves, times a factor they are horizontal in the parameter, and along the path they
are horizontal up to a multiple of the parameter. -/
theorem exists_sewnForm_germ (G : S.Glueing p q g S') {γ : SewingFamily hN K}
    (hγ : ∀ a, IsSewingElements hN a.weight (LabelSet.dual a).weight (γ a))
    {c : ℝ → PointedCurve S m} (hc : PointedCurve.IsSmoothPath c)
    (ha : ∀ s, (c s).IsAdapted g) (hpt : ∀ s, (c s).point = (c 0).point)
    (hp : ∀ s, HasFurtherPoints (c s)) (s₀ : ℝ) : IsGermPath G γ c s₀ := by
  classical
  have hpq : p ≠ q := G.isGlueingMap.1
  have : Fintype (LevelLabel hN K) := Fintype.ofFinite _
  -- the data of the lanes
  obtain ⟨ρ, n, M, R, hM, hR, hρ1, hρ2, hdata⟩ := eventually_exists_fieldKernels hc hpt hpq hp s₀
  obtain ⟨n', M', R', hM', hR', hD⟩ := exists_plumbedMotions G hc ha hp s₀ hM hR hρ1 hρ2 hdata
  obtain ⟨M₂, R₂, δ₀, hM₂, hR₂, hδ₀, hσev⟩ := eventually_exists_connectionSeries G hc hpt s₀
  obtain ⟨δ, ε₁, t₁, c', L, hδ, hε₁, ht₁, htδ, -, hL, hpath⟩ := hD δ₀ hδ₀
  obtain ⟨ρn, nn, Mn, Rn, hρn, hMn, hRn, hnb⟩ := eventually_hasNodalBounds hc hpt hpq hp s₀
  obtain ⟨ε₂, hε₂, hev⟩ := Metric.eventually_nhds_iff.1 (hσev.and hnb)
  set ε := min ε₁ ε₂
  set J := Ioo (s₀ - ε) (s₀ + ε)
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hJ₁ : ∀ s ∈ J, s ∈ Ioo (s₀ - ε₁) (s₀ + ε₁) := fun s hs =>
    ⟨by linarith [hs.1, min_le_left ε₁ ε₂], by linarith [hs.2, min_le_left ε₁ ε₂]⟩
  have hJ₂ : ∀ s ∈ J, dist s s₀ < ε₂ := fun s hs => by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1, min_le_right ε₁ ε₂], by linarith [hs.2, min_le_right ε₁ ε₂]⟩
  choose! σ σs hσn hσb hσ0 hσsr hσsb hσeq using fun s (hs : s ∈ J) => (hev (hJ₂ s hs)).1
  -- common constants
  set M₁ := max M' M₂
  set R₁ := max R' R₂
  have hR₁ : 1 ≤ R₁ := hR'.trans (le_max_left _ _)
  have hL₁ : ∀ s ∈ J, ∀ b, IsSewingLift p q (cond b 1 0) (L s b) n' M₁ R₁ := fun s hs b =>
    ((hL s (hJ₁ s hs)).1 b).mono (le_max_left _ _) (le_max_left _ _)
  have hσr : ∀ s ∈ J, ∀ i, ∀ j < (0 : ℤ), (σ s i).coeff j = 0 := fun s hs i j hj =>
    (hσn s hs).coeff_eq_zero i hj
  have hR₂0 : 0 ≤ R₂ := zero_le_one.trans hR₂
  have hmono : ∀ {x : ℝ} {k : ℕ}, x ≤ M₂ * R₂ ^ k → x ≤ M₁ * R₁ ^ k := fun h =>
    h.trans (mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ hR₂0 (le_max_right _ _) _)
      (pow_nonneg hR₂0 _) (hM'.trans (le_max_left _ _)))
  obtain ⟨r, B, hr, hB, hdef⟩ := exists_scalarDefect G N K m n' (M := M₁) hR₁
  let d : ℝ → ℂ → ℂ := fun s z => connectionScalar N K
    (fun i => liftSum (L s false) n' z (glueingPointIndex G i)) (liftSum (σs s) 0 z) -
      ∑' k, connectionScalar N K (L s false k) (σ s) * z ^ k
  have hd := fun s (hs : s ∈ J) => hdef _ _ _ _ (hL₁ s hs false) (hσr s hs)
    (fun i j => hmono (hσb s hs i j)) (hσ0 s hs) (hσsr s hs)
    (fun k i j => hmono (hσsb s hs k i j)) (d s) fun _ => rfl
  obtain ⟨tB, htB, hsums⟩ := exists_sewnSums G γ hγ (fun x : J => c x) hMn hRn hρn
    (fun x => (hev (hJ₂ _ x.2)).2) (L := fun x : J => L x true) (σ := fun x : J => σ x)
    (fun x => hL₁ _ x.2 true) (fun x k => (hL _ (hJ₁ _ x.2)).2.2.1 true k (Or.inl rfl))
    (fun x => hσn _ x.2) (fun x => hσr _ x.2) (fun x i j => hmono (hσb _ x.2 i j))
  have htH : 0 < min t₁ R₂⁻¹ := lt_min ht₁ (inv_pos.2 (zero_lt_one.trans_le hR₂))
  obtain ⟨tH, BH, htH₀, htH₁, hhor, -⟩ := exists_horizontalSums G γ hγ (fun x : J => c x) hMn hRn
    hρn (fun x => (hev (hJ₂ _ x.2)).2) (fun x : J => L x true) (fun x => σ x) (fun x => σs x)
    (fun x => hL₁ _ x.2 true) (fun x k => (hL _ (hJ₁ _ x.2)).2.2.1 true k (Or.inl rfl))
    (fun x => hσn _ x.2) (fun x => hσr _ x.2) (fun x i j => hmono (hσb _ x.2 i j))
    (fun x => hσ0 _ x.2) (fun x => hσsr _ x.2) (fun x k i j => hmono (hσsb _ x.2 k i j))
    (fun x t => c' x t) htH
    (fun x t ht => by
      obtain ⟨ht', htR⟩ := lt_min_iff.1 ht.2
      obtain ⟨hpl, w, hw⟩ := (hL _ (hJ₁ _ x.2)).2.2.2 t ⟨ht.1, ht'⟩
      exact ⟨hpl, hσeq _ x.2 t δ w _ hw hδ.2 (ht'.trans htδ)
        ((lt_div_iff₀ (zero_lt_one.trans_le hR₂)).1 (by rwa [one_div]))⟩)
    (fun x τ hτ hτI => by
      obtain ⟨hs, hm⟩ := hpath (fun _ => (x : ℝ)) τ contDiff_const hτ
        fun u => ⟨hJ₁ _ x.2, (hτI u).1, (hτI u).2.trans_le (min_le_left _ _)⟩
      refine ⟨hs, fun u => (hm u).imp fun W hW => ?_⟩
      convert hW using 1
      funext i
      refine HahnSeries.ext (funext fun j => ?_)
      simp)
  choose! h hfac hhb hhh using fun s (hs : s ∈ J) => hhor ⟨s, hs⟩
  set R₄ := max R₁ (max r⁻¹ tB⁻¹)
  have hR₄ : 1 ≤ R₄ := hR₁.trans (le_max_left _ _)
  set M₄ := max M₁ B
  set t₀ := min (min (min t₁ tH) tB) (min r (4 * R₄)⁻¹)
  have ht₀ : 0 < t₀ := lt_min (lt_min (lt_min ht₁ htH₀) htB) (lt_min hr (by positivity))
  have htmem : ∀ t ∈ Ioo 0 t₀, t ∈ Ioo 0 t₁ ∧ t ∈ Ioo 0 tB ∧ (t : ℂ) ∈ ball (0 : ℂ) r ∧
      ‖(t : ℂ)‖ * (2 * R₄) < 1 ∧ t * R₂ < 1 ∧ t ∈ Ioo 0 tH := fun t ht => by
    obtain ⟨h₁, h₂⟩ := lt_min_iff.1 ht.2
    obtain ⟨h₁, h₁'⟩ := lt_min_iff.1 h₁
    obtain ⟨h₁, hH⟩ := lt_min_iff.1 h₁
    obtain ⟨h₂, h₂'⟩ := lt_min_iff.1 h₂
    have hn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    rw [← one_div, lt_div_iff₀ (by linarith)] at h₂'
    have hle : t * R₂ ≤ t * R₄ := mul_le_mul_of_nonneg_left
      ((le_max_right R' R₂).trans (le_max_left _ _)) ht.1.le
    refine ⟨⟨ht.1, h₁⟩, ⟨ht.1, h₁'⟩, mem_ball_zero_iff.2 (hn.trans_lt h₂), ?_, ?_, ht.1, hH⟩ <;>
      nlinarith [ht.1]
  have hσ' : ∀ s ∈ J, ∀ t ∈ Ioo 0 t₀, ∀ σ', IsNormalisedConnectionAt (c' s t) σ' →
      σ' = liftSum (σs s) 0 (t : ℂ) := fun s hs t ht σ' hσ' => by
    obtain ⟨-, w, hw⟩ := (hL s (hJ₁ s hs)).2.2.2 t (htmem t ht).1
    exact hσ'.unique (hσeq s hs t δ w _ hw hδ.2 ((htmem t ht).1.2.trans htδ) (htmem t ht).2.2.2.2.1)
  refine ⟨ε, t₀, max BH (B / r), c', h, hε, ht₀, fun s hs => ⟨hfac s hs, fun t ht => ?_⟩,
    fun σp τ hσp hτ hI => (hpath σp τ hσp hτ
      fun u => ⟨hJ₁ _ (hI u).1, (htmem _ (hI u).2).1⟩).1,
    fun s hs t ht l Ψ => ?_, fun s hs τ hτ hτI l Ψ F hF => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hhb s hs t (htmem t ht).2.2.2.2.2
    exact ⟨((hL s (hJ₁ s hs)).2.2.2 t (htmem t ht).1).1, h1,
      h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.1.le)⟩
  · -- the series with factor one
    have hmem : ∀ μ (x : J), (if (x : ℝ) = s then (Ψ μ).1 else 0) ∈
        vacua hN (c x) (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) := fun μ x => by
      split_ifs with e
      · rw [e]
        exact (Ψ μ).2
      · exact Submodule.zero_mem _
    choose Φ hΦs hΦv _ using fun μ => (hsums l μ _ (hmem μ)).2
    refine ⟨_, ?_, isSewnForm_of_hasSum G γ _ ht.1 Ψ
      (Φ := fun μ => Φ μ ⟨s, hs⟩ t) fun μ w => ?_⟩
    · exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _
        (hΦv μ ⟨s, hs⟩ t (htmem t ht).2.1 _ ((hL s (hJ₁ s hs)).2.2.2 t (htmem t ht).1).1))
    · simpa using hΦs μ ⟨s, hs⟩ (t : ℂ) (mem_ball_zero_iff.2 <| by
        rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        exact (htmem t ht).2.1.2) w
  · -- horizontal in the parameter
    obtain ⟨F', -, hF', hFs⟩ := hhh s hs τ hτ (fun u => (htmem _ (hτI u)).2.2.2.2.2) l Ψ
    rwa [funext fun u => (hF u).eq (hFs u)]
  · -- along the path
    intro σp hσp hσI t ht l Ψ hΨ E hE u V ℓ σ' hV hσ''
    have hbd : ∀ μ w (D : ℕ), ∃ C, ∀ x : J, ‖sewnCoeff G γ l μ D (Ψ x μ).1 w‖ ≤ C :=
      fun μ w D => (exists_norm_sewnCoeff_le G γ hc (hΨ μ) (s₀ - ε) (s₀ + ε) D w).imp
        fun C hC x => hC x (Ioo_subset_Icc_self x.2)
    choose hgrow Φ hΦs hΦv hΦd using fun μ =>
      hsums l μ (fun x : J => (Ψ x μ).1) fun x => (Ψ x μ).2
    let Φt : LevelLabel hN K → ℝ → Module.Dual ℂ
        (StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S' l)) m) :=
      fun μ s => if hs : s ∈ J then Φ μ ⟨s, hs⟩ t else 0
    have hz : (t : ℂ) ∈ ball (0 : ℂ) tB := mem_ball_zero_iff.2 <| by
      rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      exact (htmem t ht).2.1.2
    have hΦt : ∀ μ, ∀ s ∈ J, ∀ w, HasSum
        (fun D : ℕ => sewnCoeff G γ l μ D (Ψ s μ).1 w * (t : ℂ) ^ D) (Φt μ s w) :=
      fun μ s hs w => by
        simp only [Φt, dif_pos hs]
        exact hΦs μ ⟨s, hs⟩ t hz w
    have hEeq : ∀ x, E x = ∑ μ, ((t ^ conformalWeight μ.weight : ℝ) : ℂ) • Φt μ (σp x) :=
      fun x => ((hE x).eq (isSewnForm_of_hasSum G γ (fun _ => 1) ht.1 _
        fun μ w => hΦt μ _ (hσI x) w)).trans (one_smul ℂ _)
    have hEw : ∀ x v, E x v = ∑ μ, ((t ^ conformalWeight μ.weight : ℝ) : ℂ) * Φt μ (σp x) v :=
      fun x v => (LinearMap.congr_fun ((hE x).eq (isSewnForm_of_hasSum G γ (fun _ => 1) ht.1 _
        fun μ w => hΦt μ _ (hσI x) w)) v).trans
          ((smul_sum_smul_apply _ _ _ _).trans (one_mul _))
    have hEv : E u ∈ vacua hN (c' (σp u) t) (labelWeight (MarkedSurface.Labeled.mk S' l)) :=
      hEeq u ▸ Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (by
        rw [show Φt μ (σp u) = Φ μ ⟨σp u, hσI u⟩ t from dif_pos _]
        exact hΦv μ ⟨_, hσI u⟩ t (htmem t ht).2.1 _
          ((hL _ (hJ₁ _ (hσI u))).2.2.2 t (htmem t ht).1).1)
    refine ⟨-((deriv σp u : ℝ) : ℂ) * d (σp u) t, ?_, fun w => ?_⟩
    · have hle := Complex.norm_dslope_le_div_of_mapsTo_ball (hd _ (hσI u)).1
        (R₂ := B) (fun z hz => by
          rw [(hd _ (hσI u)).2.1]
          exact mem_closedBall_zero_iff.2 ((hd _ (hσI u)).2.2.1 z hz))
        (htmem t ht).2.2.1
      have he := sub_smul_dslope (d (σp u)) 0 (t : ℂ)
      rw [(hd _ (hσI u)).2.1, sub_zero, sub_zero, smul_eq_mul] at he
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, ← he, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      nlinarith [mul_nonneg (abs_nonneg (deriv σp u)) ht.1.le, hle, le_max_right BH (B / r)]
    obtain ⟨W, hW⟩ := (hpath σp (fun _ => t) hσp contDiff_const
      fun x => ⟨hJ₁ _ (hσI x), (htmem t ht).1⟩).2 u
    have hconn := (apply_connectionOperator_eq hV hW hσ'' hEv w).trans
      (apply_connectionOperator_smul_add (E u) _ _ _ _ σ' w)
    have hder := fun μ => hasDerivAt_sewnSum hγ (J := J) isOpen_Ioo isPreconnected_Ioo
      (L := fun s => L s false) hR₄
      (fun s hs => (hL₁ s hs false).mono (le_max_left M₁ B) (le_max_left _ _))
      (fun s hs => (hL s (hJ₁ s hs)).2.1)
      (fun s hs k hk => (hL s (hJ₁ s hs)).2.2.1 false k (Or.inr hk)) hσn
      (fun s hs k => ((hd s hs).2.2.2 k).trans (mul_le_mul (le_max_right M₁ B)
        (pow_le_pow_left₀ (inv_nonneg.2 hr.le) ((le_max_left _ _).trans (le_max_right _ _)) k)
        (pow_nonneg (inv_nonneg.2 hr.le) _) (hB.trans (le_max_right _ _))))
      (fun s _ => (Ψ s μ).2) hc (hΨ μ)
      (fun v => by
        obtain ⟨C, hC⟩ := hgrow μ (hbd μ) v
        refine ⟨max C 0, fun s hs D => (hC ⟨s, hs⟩ D).trans (mul_le_mul (le_max_left _ _)
          (pow_le_pow_left₀ (inv_nonneg.2 htB.le) ((le_max_right _ _).trans (le_max_right _ _)) D)
          (pow_nonneg (inv_nonneg.2 htB.le) _) (le_max_right _ _))⟩)
      (htmem t ht).2.2.2.1 (hΦt μ) (hσI u) w
    have hdE : HasDerivAt (fun x => E x w) _ u :=
      ((HasDerivAt.fun_sum (u := Finset.univ) fun μ _ => (hder μ).const_mul
        ((t ^ conformalWeight μ.weight : ℝ) : ℂ)).scomp u
          (hσp.differentiable (by simp) u).hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun x => hEw x w)
    refine hdE.congr_deriv (Eq.trans ?_ (congrArg (· + _) hconn.symm))
    rw [hEw u, hEw u, hEw u, hσ' _ (hσI u) t ht σ' hσ'', deriv_const, zero_div,
      Complex.ofReal_zero, zero_mul, add_zero, Complex.real_smul, sum_mul_apply_add_smul]
    simp only [d]
    have key : ∀ {a A B S₀ g : ℂ},
        a * (B + S₀ * A) = a * (B + g * A) + -a * (g - S₀) * A := by intros; ring
    exact key

end FarTopology.ConformalBlocks

end
