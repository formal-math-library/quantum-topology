/-
The critical points of functionals with small hills.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.FlatPerturbation
import Canon.Lemmas.MonopoleFloer.Degrees.GaugeIndex
import Canon.Lemmas.MonopoleFloer.Push.GaugeLimits
import Canon.Lemmas.MonopoleFloer.Push.Gradient

/-!
# Critical points of functionals with hills

A hill keeps the critical points on the boundary of the blow-up and those outside of it.  When the
hills are small, finitely many sequences contain the other critical points up to gauge, and all of
them are non-degenerate.

## Main results

* `MonopoleFloer.IsPush.isCriticalPoint_iff`: the critical points on the boundary and outside.
* `MonopoleFloer.exists_forall_le_radius`: a hill may avoid the irreducible critical points.
* `MonopoleFloer.exists_finite_isNondegenerate`: the critical points inside of the hills.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace MonopoleFloer.IsHillProfile

variable {k : ℝ → ℝ} {C K : ℝ} (h : IsHillProfile k C K)
include h

/-- The inner slope. -/
theorem strictMonoOn : StrictMonoOn k (Iic (1 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Iic _) h.contDiff.continuous.continuousOn fun x hx =>
    h.deriv_pos x (by simpa using hx)

/-- The outer slope. -/
theorem strictAntiOn : StrictAntiOn k (Icc (1 / 2) 1) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) h.contDiff.continuous.continuousOn fun x hx =>
    h.deriv_neg x (by simpa using hx)

/-- The end of the outer slope. -/
theorem deriv_eq_zero {x : ℝ} (hx : 1 ≤ x) : deriv k x = 0 := by
  have h1 : derivWithin k (Ici x) x = derivWithin (fun _ => 0) (Ici x) x :=
    derivWithin_congr (fun y hy => h.eq_zero y (hx.trans hy)) (h.eq_zero x hx)
  rwa [(h.contDiff.differentiable (by simp) x).derivWithin (uniqueDiffWithinAt_Ici x),
    derivWithin_fun_const] at h1

end MonopoleFloer.IsHillProfile

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  {k : ℝ → ℝ} {C K : ℝ} {δ : ℕ → ℝ} {q' : ℕ → Field Y → Field Y}

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
include hu hu0 hq

/-- Hills keep the critical points on the boundary and outside of them. -/
theorem IsPush.isCriticalPoint_iff (hk : IsHillProfile k C K) (hq' : IsPush e k q δ q') {n : ℕ}
    {c : BlownUp Y} (h : c.radius = 0 ∨ δ n ≤ c.radius) :
    IsCriticalPoint he u (q' n) c ↔ IsCriticalPoint he u q c := by
  refine and_congr_right fun hc => ?_
  have h1 := (blownGradient_add_radialTerm hu hu0 hq
    (hk.contDiff.comp (contDiff_id.div_const (δ n ^ 2))) hc).2
  have h2 : k (c.radius ^ 2 / δ n ^ 2) * c.radius = 0 := by
    rcases h with h | h
    · rw [h, mul_zero]
    · rw [hk.eq_zero _ ((one_le_div (pow_pos (hq'.pos n) 2)).2
        (pow_le_pow_left₀ (hq'.pos n).le h 2)), zero_mul]
  rw [hq'.eq_add]
  refine Eq.congr_left (h1.trans ?_)
  simp only [Function.comp_apply, id, h2]
  exact add_zero _

variable [ConnectedSpace Y]

/-- **Hills keep the non-degenerate critical points** outside of them, and those on the boundary
unless the rate becomes zero. -/
theorem IsPush.isNondegenerate (hk : IsHillProfile k C K) (hq' : IsPush e k q δ q') {n : ℕ}
    {c : BlownUp Y} (hc : IsNondegenerate he u q c)
    (h : c.radius = 0 ∧ rate he u q c ≠ -k 0 ∨ δ n ≤ c.radius) : IsNondegenerate he u (q' n) c := by
  have hn := contMDiff_direction he u hu hu0
  have hδ := pow_pos (hq'.pos n) 2
  have hκ : ContDiff ℝ ∞ fun x => k (x / δ n ^ 2) := hk.contDiff.comp (contDiff_id.div_const _)
  have hq'' := hq'.isTame hu hu0 hq hk n
  have hc' : IsCriticalPoint he u (q' n) c :=
    (hq'.isCriticalPoint_iff hu hu0 hq hk (h.imp_left And.left)).2 hc.1
  have hx := (isStationary_blowDown hu hu0 hq'' hc').1
  have hD {h : Field Y} (hh : IsSmoothField h) :
      fieldDerivative (gradient he u (q' n)) ![h] c.blowDown =
        fieldDerivative (gradient he u q) ![h] c.blowDown +
          (0, radialDerivative e (fun x => k (x / δ n ^ 2)) c.blowDown.2 h.2) := by
    rw [hq'.eq_add, fieldDerivative_gradient_add_radialTerm hn hq.smooth hκ hx hh]
  rcases h with ⟨hr, h0⟩ | h
  · obtain ⟨a, r, φ⟩ := c
    obtain rfl : r = 0 := hr
    have ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a := hc.1.1.1.1
    have h1 : BlownUp.blowDown ⟨a, 0, φ⟩ = (a, 0) := Prod.ext rfl (zero_smul ℝ φ)
    simp only [h1, radialDerivative] at hD
    have hK {η : Y → ℍ[ℝ]} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η) :
        reducibleDirac he u (q' n) a η = reducibleDirac he u q a η + k 0 • η := by
      have h2 := hD (h := (0, η)) ⟨contMDiff_const, hη⟩
      rw [fieldDerivative_reducible_spinor hu hu0 hq ha hη,
        fieldDerivative_reducible_spinor hu hu0 hq'' ha hη] at h2
      simpa using congrArg Prod.snd h2
    obtain ⟨h2, h3, h4⟩ := (isNondegenerate_reducible_iff hu hu0 hq hc.1).1 hc
    have h5 : rate he u (q' n) ⟨a, 0, φ⟩ = rate he u q ⟨a, 0, φ⟩ + k 0 := by
      rw [hq'.eq_add, (blownGradient_add_radialTerm hu hu0 hq hκ hc.1.1).1]
      simp
    refine (isNondegenerate_reducible_iff hu hu0 hq'' hc').2 ⟨fun b hb h6 => h2 b hb ?_,
      fun h6 => h0 ?_, fun η hη h6 => h4 η hη ?_⟩
    · rw [hD ⟨hb, contMDiff_const⟩] at h6
      simpa using h6
    · linarith
    · rwa [hK hη, h5, add_smul, add_left_inj] at h6
  · have h1 : ∫ y, ‖c.blowDown.2 y‖ ^ 2 ∂frameVolume e = c.radius ^ 2 := by
      simp only [BlownUp.blowDown, integral_norm_sq_smul, hc.1.1.2.2, mul_one]
    have h2 : 1 ≤ c.radius ^ 2 / δ n ^ 2 :=
      (one_le_div hδ).2 (pow_le_pow_left₀ (hq'.pos n).le h 2)
    have h3 : deriv (fun x => k (x / δ n ^ 2)) (c.radius ^ 2) = 0 := by
      have h4 := HasDerivAt.comp (h₂ := k) (c.radius ^ 2)
        (hk.contDiff.differentiable (by simp) _).hasDerivAt ((hasDerivAt_id _).div_const (δ n ^ 2))
      rw [id, hk.deriv_eq_zero h2, zero_mul] at h4
      exact h4.deriv
    refine (hc.1.of_eq hu hu0 hq hq'' (isStationary_blowDown hu hu0 hq'' hc').2 fun h hh => ?_).2 hc
    rw [hD hh, radialDerivative, h1, hk.eq_zero _ h2, h3]
    simp

variable (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)
include hc

/-- **Irreducible critical points are away from the boundary**, so hills may avoid them. -/
theorem exists_forall_le_radius :
    ∃ ρ > 0, ∀ c, IsCriticalPoint he u q c → 0 < c.radius → ρ ≤ c.radius := by
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ a ∈ {a : CriticalClass he u q | ∃ c : BlownUp Y,
      a.IsRepresentedBy he u q c ∧ |rate he u q c| ≤ 0}, ∀ c, a.IsRepresentedBy he u q c →
        0 < c.radius → ρ ≤ c.radius := by
    refine (finite_criticalClass hu hu0 hq hc 0).eventually_all.2 fun a _ => ?_
    obtain ⟨⟨c₀, h₀⟩, rfl⟩ := Quot.exists_rep a
    have h₁ : CriticalClass.IsRepresentedBy he u q (Quot.mk _ ⟨c₀, h₀⟩) c₀ := ⟨h₀, rfl⟩
    rcases h₀.1.2.1.eq_or_lt with h0 | h0
    · refine .of_forall fun ρ c hc hr => absurd hr ?_
      rw [(h₁.rate_eq hu hu0 hq hc).1, ← h0]
      exact lt_irrefl 0
    · filter_upwards [Ioc_mem_nhdsGT h0] with ρ hρ c hc _
      exact hρ.2.trans_eq (h₁.rate_eq hu hu0 hq hc).1.symm
  obtain ⟨ρ, hρ, hρ0⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨ρ, hρ0, fun c h hr => hρ (Quot.mk _ ⟨c, h⟩) ⟨c, ⟨h, rfl⟩, ?_⟩ c ⟨h, rfl⟩ hr⟩
  have h5 : rate he u q c * c.radius = 0 := congrArg (fun v => v.2.1) h.2
  rw [(mul_eq_zero.1 h5).resolve_right hr.ne', abs_zero]

/-- **The critical points inside of small hills**: finitely many sequences contain them all up to
gauge, and they are non-degenerate. -/
theorem exists_finite_isNondegenerate (hk : IsHillProfile k C K) (hq' : IsPush e k q δ q')
    (hr : ∀ c, IsCriticalPoint he u q c → c.radius = 0 → rate he u q c ≠ -k 0 ∧
      rate he u q c ≠ -k (1 / 2)) : ∃ (ι : Type) (_ : Finite ι) (d : ι → ℕ → BlownUp Y),
      (∀ᶠ n in atTop, ∀ i, IsNondegenerate he u (q' n) (d i n) ∧ 0 < (d i n).radius) ∧
        ∀ᶠ n in atTop, ∀ c, IsCriticalPoint he u (q' n) c → 0 < c.radius → c.radius < δ n →
          ∃ i, AreGaugeEquivalent (e := e) he u (d i n) c := by
  -- the classes which have lifts, with the places of these lifts
  set S : Set (CriticalClass he u q × ℝ) := {i | (∃ c, i.1.IsRepresentedBy he u q c ∧
    c.radius = 0 ∧ k i.2 = -rate he u q c) ∧ i.2 ∈ Ioo 0 1 ∧ i.2 ≠ 1 / 2}
  have hS : S.Finite := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
      hk.contDiff.continuous.continuousOn
    refine .of_injOn (f := fun i => (i.1, i.2 < 1 / 2)) ?_ ?_
      ((finite_criticalClass hu hu0 hq hc M).prod (t := univ) finite_univ)
    · rintro ⟨a, s⟩ ⟨⟨c, h, -, hks⟩, hs, -⟩
      refine ⟨⟨c, h, ?_⟩, trivial⟩
      rw [← abs_neg, ← hks]
      exact hM s (Ioo_subset_Icc_self hs)
    · rintro ⟨a, s⟩ ⟨⟨c, h, -, hks⟩, hs, -⟩ ⟨b, t⟩ ⟨⟨c', h', -, hkt⟩, ht, -⟩ hst
      obtain ⟨rfl, hst⟩ := Prod.ext_iff.1 hst
      have h1 : k s = k t := by rw [hks, hkt, (h.rate_eq hu hu0 hq h').2]
      refine Prod.ext rfl ?_
      by_cases h2 : s < 1 / 2
      · exact hk.strictMonoOn.injOn h2.le (hst.mp h2).le h1
      · exact hk.strictAntiOn.injOn ⟨not_lt.1 h2, hs.2.le⟩
          ⟨not_lt.1 fun h3 => h2 (hst.mpr h3), ht.2.le⟩ h1
  have := hS.to_subtype
  choose c₀ h₀ hr₀ hk₀ using fun i : S => i.2.1
  choose d hd hd' _ using fun i : S => exists_isLift hu hu0 hq hc hk hq' (h₀ i).1 (hr₀ i) i.2.2.1
    i.2.2.2 (hk₀ i)
  refine ⟨S, this, d, eventually_all.2 fun i => (hd' i).and ?_, ?_⟩
  · filter_upwards [(hd i).tendsto_div.eventually_const_lt i.2.2.1.1,
      (hd i).eventually_isCriticalPoint] with n hn hn'
    refine hn'.1.2.1.lt_of_ne fun h => ?_
    simp [← h] at hn
  by_contra hf
  simp only [not_eventually, not_forall] at hf
  obtain ⟨φ, hφ, hf⟩ := extraction_of_frequently_atTop hf
  choose c h h1 h2 h3 using hf
  obtain ⟨ψ, hψ, g, hg, c₁, h₁, hlim, hs⟩ := exists_tendsToPair_of_isCriticalPoint hu hu0 hq hc hk
    (hq'.comp hφ) h h1
  have hp := hq'.comp (hφ.comp hψ)
  have hr₁ : c₁.radius = 0 := tendsto_nhds_unique hlim.tendsto_radius
    (squeeze_zero (fun n => (h1 (ψ n)).le) (fun n => (h2 (ψ n)).le) hp.tendsto)
  obtain ⟨s, hs, hks, hlim'⟩ := hs.resolve_left hr₁.not_gt
  have hs0 : s ≠ 0 := fun h => (hr c₁ h₁ hr₁).1 (by rw [← h, hks, neg_neg])
  have hs1 : s ≠ 1 / 2 := fun h => (hr c₁ h₁ hr₁).2 (by rw [← h, hks, neg_neg])
  have hs2 : s ∈ Ioo 0 1 := ⟨hs.1.lt_of_ne' hs0, hs.2⟩
  set i : S := ⟨(Quot.mk _ ⟨c₁, h₁⟩, s), ⟨c₁, ⟨h₁, rfl⟩, hr₁, hks⟩, hs2, hs1⟩
  obtain ⟨γ, hγ, h4⟩ := (h₀ i).areGaugeEquivalent hu0 ⟨h₁, rfl⟩
  have h5 := ((hd i).comp (hφ.comp hψ)).gauge hu hu0 hq hk hp (h₀ i).1.1.1 hγ
  rw [← h4] at h5
  obtain ⟨n, hn⟩ := (h5.eventually_areGaugeEquivalent hu hu0 hq hc hk hp h₁ hr₁ hs2 hs1 hks
    ⟨.of_forall fun n => (CriticalClass.IsRepresentedBy.gauge hu hu0 (hp.isTame hu hu0 hq hk n)
      (hg n) ⟨h (ψ n), rfl⟩).1, hlim, hlim'⟩).exists
  have h6 := equivalence_areGaugeEquivalent (he := he) hu0
  exact h3 (ψ n) ⟨i, h6.trans (h6.trans ⟨γ, hγ, rfl⟩ hn) (h6.symm ⟨g n, hg n, rfl⟩)⟩

variable (hk : IsHillProfile k C K) (hq' : IsPush e k q δ q')
  (hr : ∀ c, IsCriticalPoint he u q c → c.radius = 0 → rate he u q c ≠ -k 0 ∧
    rate he u q c ≠ -k (1 / 2))
include hk hq' hr

/-- **Small hills keep the regularity**. -/
theorem IsPush.eventually_isNondegenerate : ∀ᶠ n in atTop, ∀ c, IsCriticalPoint he u (q' n) c →
    IsNondegenerate he u (q' n) c := by
  obtain ⟨ι, _, d, h1, h2⟩ := exists_finite_isNondegenerate hu hu0 hq hc hk hq' hr
  filter_upwards [h1, h2] with n h1 h2 c h
  by_cases h3 : c.radius = 0 ∨ δ n ≤ c.radius
  · have h4 := (hq'.isCriticalPoint_iff hu hu0 hq hk h3).1 h
    exact hq'.isNondegenerate hu hu0 hq hk (hc c h4) (h3.imp_left fun h5 => ⟨h5, (hr c h4 h5).1⟩)
  · rw [not_or, not_le] at h3
    obtain ⟨i, g, hg, rfl⟩ := h2 c h (h.1.2.1.lt_of_ne' h3.1) h3.2
    exact (h1 i).1.gauge hu hu0 (hq'.isTame hu hu0 hq hk n) hg

end MonopoleFloer
