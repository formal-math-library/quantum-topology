/-
Two caps in one region of large curvature.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Riemannian.Elliptisation.NecksCaps.Punctured
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Chart
import Canon.Lemmas.Riemannian.Surgery.Existence.CanonicalNeighbourhood
import Canon.Lemmas.Riemannian.Surgery.Necks.CappedComponent
import Canon.Lemmas.Riemannian.Surgery.Necks.ScalarCurvature

/-!
# Two caps in one region of large curvature

Where the scalar curvature is large every point is the centre of a neck, or lies in a cap, or in a
component of positive curvature. A cap point and a separated cap in one connected set of large
curvature force the whole component to have large curvature: a horn has no second cap.

* `NecksCaps.IsBallWith.topology`: a ball is compact, connected and open off its rim.
* `Riemannian.Surgery.isCap_topology`: the cap is compact, connected and bounded by
  the middle sphere of its neck.
* `Riemannian.Surgery.exists_connectedComponent_high_of_two_caps`: the statement.

Route: necks in their charts on `S² × ℝ` are a system of necks (`exists_neckChart_graphs`,
`exists_scal_near_neck`), so
`NecksCaps.connectedComponent_subset_of_two_caps` applies.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Metric

noncomputable section

set_option maxSynthPendingDepth 4

namespace Riemannian.Surgery

open Coord (Space)

universe u

private abbrev Sph : Set (Space 3) := sphere 0 1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A ball in a three-manifold is compact and connected, and open and non-empty off its rim. -/
theorem _root_.NecksCaps.IsBallWith.topology [T2Space M] {K A : Set M}
    (h : NecksCaps.IsBallWith (Space 3) K A) :
    IsCompact K ∧ IsPreconnected K ∧ IsOpen (K \ A) ∧ (K \ A).Nonempty := by
  obtain ⟨b, hb, rfl, hA⟩ := h
  have : PreconnectedSpace (closedBall (0 : Space 3) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  have hM : ∀ q : M, ∃ ψ : OpenPartialHomeomorph M (Space 3), q ∈ ψ.source := fun q =>
    ⟨chartAt _ q, mem_chart_source _ q⟩
  refine ⟨isCompact_range hb.continuous, isPreconnected_range hb.continuous, ?_⟩
  have e : range b \ A = b '' {x | ‖(x : Space 3)‖ < 1} := by
    rw [← hA]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨x, rfl⟩, hx⟩
      refine ⟨x, lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2) fun h => hx
        ⟨⟨x, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨mem_range_self x, fun ⟨v, hv⟩ => ?_⟩
      have := congrArg (fun z : closedBall (0 : Space 3) 1 => ‖(z : Space 3)‖) (hb.injective hv)
      simp only [mem_sphere_zero_iff_norm.1 v.2] at this
      exact (ne_of_lt hx) this.symm
  rw [e]
  exact ⟨Brouwer.isOpen_image_ball_of_continuous_of_injective rfl continuous_id
    Function.injective_id hM hb.continuous hb.injective,
    b ⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩, by simp, rfl⟩

/-- The cap of a cap point is compact, connected and bounded by the middle sphere of the neck. -/
theorem isCap_topology [T2Space M] {ε Q : ℝ} {φ : Space 3 → M} {K : Set M}
    (hφ : IsNeck g ε Q φ)
    (htop : NecksCaps.IsBallWith (Space 3) K (φ '' sphere 0 1) ∨
      NecksCaps.IsPuncturedWith (FinRealProjectiveSpace 3) (Space 3) K (φ '' sphere 0 1))
    (hin : φ '' {y ∈ shell 3 ε⁻¹ | ‖y‖ ≤ 1} ⊆ K) :
    IsCompact K ∧ IsPreconnected K ∧ frontier K ⊆ φ '' sphere 0 1 := by
  have hM : ∀ q : M, ∃ ψ : OpenPartialHomeomorph M (Space 3), q ∈ ψ.source := fun q =>
    ⟨chartAt _ q, mem_chart_source _ q⟩
  suffices h : IsCompact K ∧ IsPreconnected K ∧ IsOpen (K \ φ '' sphere 0 1) from
    ⟨h.1, h.2.1, fun y hy => by_contra fun hyA =>
      hy.2 (interior_maximal sdiff_subset h.2.2 ⟨h.1.isClosed.frontier_subset hy, hyA⟩)⟩
  rcases htop with htop | htop
  · exact ⟨htop.topology.1, htop.topology.2.1, htop.topology.2.2.1⟩
  · have hsurj : Function.Surjective (FinRealProjectiveSpace.proj 3) := by
      intro z
      induction z using Projectivization.ind with
      | _ v hv =>
        have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
        refine ⟨⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
        · exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨‖v‖⁻¹, rfl⟩
    have hcont : Continuous (FinRealProjectiveSpace.proj 3) :=
      continuous_quotient_mk'.comp (continuous_subtype_val.subtype_mk _)
    have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :=
      Subtype.preconnectedSpace (isPreconnected_sphere
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
    have : PreconnectedSpace (FinRealProjectiveSpace 3) :=
      ⟨by rw [← hsurj.range_eq]; exact isPreconnected_range hcont⟩
    have hpre : IsPreconnected (K \ φ '' sphere 0 1) :=
      htop.isPuncturedAt.isPreconnected_sdiff
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) (mem_singleton _)
    refine ⟨htop.isCompact, hpre.subset_closure sdiff_subset fun y hy => ?_, ?_⟩
    · by_cases hyA : y ∈ φ '' sphere 0 1
      swap
      · exact subset_closure ⟨hy, hyA⟩
      obtain ⟨v, hv, rfl⟩ := hyA
      have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
      have hL : 0 < ε⁻¹ := inv_pos.2 hφ.quality_pos
      have hvs : v ∈ shell 3 ε⁻¹ := mem_shell_of_norm_eq_one hL hv1
      have hc : Filter.Tendsto (fun t : ℝ => φ (Real.exp t • v)) (𝓝[<] 0) (𝓝 (φ v)) := by
        have h1 : ContinuousAt φ v :=
          (hφ.contMDiffOn.continuousOn v hvs).continuousAt ((isOpen_shell 3 _).mem_nhds hvs)
        have h2 : Filter.Tendsto (fun t : ℝ => Real.exp t • v) (𝓝 0) (𝓝 v) := by
          simpa using ((show Continuous fun t : ℝ => Real.exp t • v by fun_prop).tendsto 0)
        exact (h1.tendsto.comp h2).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto hc ?_
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 hL)] with t ht
      have hn : ‖Real.exp t • v‖ = Real.exp t := by
        rw [norm_smul, hv1, mul_one, Real.norm_of_nonneg (Real.exp_pos t).le]
      have hts : Real.exp t • v ∈ shell 3 ε⁻¹ := by
        rw [shell, mem_ofPred_eq, hn, Real.exp_lt_exp, Real.exp_lt_exp]
        exact ⟨ht.1, by linarith [ht.2]⟩
      refine ⟨hin ⟨_, ⟨hts, hn.trans_le (Real.exp_le_one_iff.2 ht.2.le)⟩, rfl⟩, ?_⟩
      rintro ⟨w, hw, hwe⟩
      have hw1 := mem_sphere_zero_iff_norm.1 hw
      have := congrArg norm (hφ.injOn (mem_shell_of_norm_eq_one hL hw1) hts hwe)
      rw [hw1, hn] at this
      exact (ne_of_lt (Real.exp_lt_one_iff.2 ht.2)) this.symm
    · obtain ⟨i, f, hi, hf, rfl, hA⟩ := htop
      rw [← hA]
      set W : Set (FinRealProjectiveSpace 3) := (i '' closedBall 0 1)ᶜ
      have hWo : IsOpen W := ((isCompact_closedBall _ _).image hi.continuous).isClosed.isOpen_compl
      have hW : ∀ q ∈ W, q ∈ (i '' Metric.ball 0 1)ᶜ := fun q hq h =>
        hq (image_mono ball_subset_closedBall h)
      let G : W → M := fun q => f ⟨q, hW q q.2⟩
      have e : range f \ f '' {q | (q : FinRealProjectiveSpace 3) ∈ i '' sphere 0 1} = range G := by
        refine subset_antisymm ?_ ?_
        · rintro _ ⟨⟨q, rfl⟩, hq⟩
          refine ⟨⟨q, fun ⟨w, hw, hwq⟩ => hq ⟨q, ⟨w, ?_, hwq⟩, rfl⟩⟩, rfl⟩
          exact mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hw)
            (not_lt.1 fun h => q.2 ⟨w, mem_ball_zero_iff.2 h, hwq⟩))
        · rintro _ ⟨q, rfl⟩
          refine ⟨mem_range_self _, fun ⟨r, hr, hrq⟩ => ?_⟩
          rw [hf.injective hrq] at hr
          exact q.2 (image_mono sphere_subset_closedBall hr)
      rw [e]
      let := (⟨W, hWo⟩ : TopologicalSpace.Opens (FinRealProjectiveSpace 3)).instChartedSpace
        (H := Space 3)
      exact (Brouwer.isOpenMap_of_continuous_of_injective (E := Space 3) (F := Space 3) rfl
        continuous_id Function.injective_id
        (fun q => ⟨chartAt _ (show (⟨W, hWo⟩ :
          TopologicalSpace.Opens (FinRealProjectiveSpace 3)) from q), mem_chart_source _ _⟩) hM
        (hf.continuous.comp (by fun_prop))
        (fun a b h => Subtype.ext (congrArg
          (fun q : ↥(i '' Metric.ball 0 1)ᶜ => (q : FinRealProjectiveSpace 3)) (hf.injective h)))).isOpen_range

/-- **A horn has no second cap.** For small `ε`: if every point with `R > Λ` is the centre of an
`ε`-neck, in a cap or in a positive component, and a connected set with `R > 4 C³ Λ` contains a
cap point `x` and an interior point of a cap `K₁` outside which `x` lies and which misses every
cap around `x`, then `R > Λ` on the whole component. -/
theorem exists_connectedComponent_high_of_two_caps :
    ∃ ε₀ > 0, ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      {ε C Λ : ℝ}, ε ≤ ε₀ → 1 ≤ C → 0 < Λ →
      (∀ y, Λ < Global.scal g y →
        IsNeckCentre g ε y ∨ IsCapPoint g ε C y ∨ IsPositiveComponentPoint g C y) →
      ∀ {U : Set M}, IsPreconnected U → (∀ y ∈ U, 4 * C ^ 3 * Λ < Global.scal g y) →
      ∀ {x z : M}, x ∈ U → z ∈ U → IsCapPoint g ε C x →
      ∀ {K₁ : Set M} {Q₁ : ℝ} {φ₁ : Space 3 → M}, IsNeck g ε Q₁ φ₁ → IsCompact K₁ →
        IsPreconnected K₁ → frontier K₁ ⊆ φ₁ '' sphere 0 1 →
        (∀ w ∈ K₁, Q₁ ≤ C * Global.scal g w ∧ Global.scal g w ≤ C * Q₁) → z ∈ interior K₁ →
        x ∉ K₁ →
        (∀ (y : M) (K : Set M) (Q : ℝ), 0 < Q → IsPreconnected K → x ∈ K →
          (∀ w ∈ K, Q ≤ C * Global.scal g w ∧ Global.scal g w ≤ C * Q ∧
            w ∈ ball g y (C / √Q)) → Disjoint K K₁) →
        connectedComponent x ⊆ {y | Λ < Global.scal g y} := by
  obtain ⟨ε₁, hε₁, hov⟩ := exists_neckChart_graphs.{u} (show (0 : ℝ) ≤ 7 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨ε₂, hε₂, hsc⟩ := exists_scal_near_neck (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨min 1 (min ε₁ ε₂), by positivity, ?_⟩
  intro M _ _ _ _ g ε C Λ hε hC hΛ hcover U hU hUf x z hxU hzU hx K₁ Q₁ φ₁ hφ₁ hK₁k hK₁c hK₁f
    hK₁R hzK₁ hxK₁ hsep
  have hε2 : ε < 2 := by linarith [hε.trans (min_le_left _ _)]
  have hεε₁ : ε ≤ ε₁ := (hε.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hεε₂ : ε ≤ ε₂ := (hε.trans (min_le_right _ _)).trans (min_le_right _ _)
  let J := {p : ℝ × (Space 3 → M) // IsNeck g ε p.1 p.2}
  let c : J → Sph × ℝ → M := fun j => neckChart ε 0 j.1.2
  have hslice : ∀ j : J, (range fun v => c j (v, 0)) = j.1.2 '' sphere 0 1 := fun j => by
    ext y
    simp [c, neckChart, neckHeight]
  have hsys : NecksCaps.IsNeckSystem c (Global.scal g) fun j => j.1.1 := by
    refine ⟨fun j => j.2.isOpenEmbedding_neckChart hε2 0, fun j p => ?_, fun j k p hp hpk => ?_⟩
    · have h := abs_le.1 (hsc g j.2 hεε₂ _
        (exp_neckHeight_smul_mem_shell j.2.quality_pos 0 p.2 p.1))
      show j.1.1 / 2 ≤ Global.scal g (j.1.2 _) ∧ Global.scal g (j.1.2 _) ≤ 2 * j.1.1
      have hQ : (0 : ℝ) < j.1.1 := j.2.scale_pos
      constructor <;> linarith [h.1, h.2]
    obtain ⟨v, hv⟩ := hpk
    obtain ⟨-, hgr⟩ := hov g ε j.1.1 k.1.1 j.1.2 k.1.2 0 0 hεε₁ j.2 k.2 (by norm_num) (by norm_num)
      p (v, 0) hp (by norm_num) hv.symm
    obtain ⟨u, hu, hosc, hS⟩ := hgr 0 (by norm_num)
    refine ⟨u, hu, fun a => ?_, hS⟩
    obtain ⟨b, hb⟩ := hS.subset (mem_range_self v)
    obtain ⟨rfl, hb'⟩ := Prod.mk.inj
      ((j.2.isOpenEmbedding_neckChart hε2 0).injective (hb.trans hv))
    rw [← hb']
    linarith [hosc a p.1]
  let I₀ := {p : (Set M × J) × M //
    (NecksCaps.IsBallWith (Space 3) p.1.1 (p.1.2.1.2 '' sphere 0 1) ∨
      NecksCaps.IsPuncturedWith (FinRealProjectiveSpace 3) (Space 3) p.1.1
        (p.1.2.1.2 '' sphere 0 1)) ∧
    p.1.2.1.2 '' {y ∈ shell 3 ε⁻¹ | ‖y‖ ≤ 1} ⊆ p.1.1 ∧
    ∀ w ∈ p.1.1, p.1.2.1.1 ≤ C * Global.scal g w ∧ Global.scal g w ≤ C * p.1.2.1.1 ∧
      w ∈ ball g p.2 (C / √p.1.2.1.1)}
  let body : Option I₀ → Set M := fun i => i.elim K₁ fun i => i.1.1.1
  let rim : Option I₀ → J := fun i => i.elim ⟨(Q₁, φ₁), hφ₁⟩ fun i => i.1.1.2
  have hcap : ∀ {y}, IsCapPoint g ε C y → ∃ i : I₀, y ∈ interior i.1.1.1 := fun {y}
      ⟨K, Q, φ, hφ, hyK, htop, hin, _, hK⟩ =>
    ⟨⟨((K, ⟨(Q, φ), hφ⟩), y), htop, hin, hK⟩, hyK⟩
  obtain ⟨i₀, hi₀⟩ := hcap hx
  refine NecksCaps.connectedComponent_subset_of_two_caps (body := body) (rim := rim) hsys hC hΛ
    (fun i => ?_) (fun y hy => ?_) (i₁ := none) (interior_subset hzK₁) (fun i hi => ?_) hU hUf
    (i₀ := some i₀) hi₀ hxU hzU hzK₁
  · rcases i with _ | i
    · refine ⟨hK₁k, hK₁c, (hslice _).symm ▸ hK₁f, fun w hw => ⟨?_, (hK₁R w hw).2⟩⟩
      rw [div_le_iff₀ (by linarith)]
      show Q₁ ≤ _
      linarith [(hK₁R w hw).1]
    · obtain ⟨h1, h2, h3⟩ := isCap_topology i.1.1.2.2 i.2.1 i.2.2.1
      refine ⟨h1, h2, (hslice i.1.1.2).symm ▸ h3, fun w hw => ⟨?_, (i.2.2.2 w hw).2.1⟩⟩
      rw [div_le_iff₀ (by linarith)]
      show i.1.1.2.1.1 ≤ _
      linarith [(i.2.2.2 w hw).1]
  · rcases hcover y hy with ⟨Q, φ, hφ, v, hv, hvy⟩ | h | h
    · exact Or.inl ⟨⟨(Q, φ), hφ⟩, (hslice _).symm.subset ⟨v, mem_sphere_zero_iff_norm.2 hv, hvy⟩⟩
    · exact Or.inr (Or.inl ((hcap h).imp' some fun _ h => h))
    · exact Or.inr (Or.inr fun w hw => (h w hw).2.1)
  · rcases i with _ | i
    · exact absurd hi hxK₁
    · exact hsep i.1.2 _ _ i.1.1.2.2.scale_pos (isCap_topology i.1.1.2.2 i.2.1 i.2.2.1).2.1 hi
        i.2.2.2

end Riemannian.Surgery

end
