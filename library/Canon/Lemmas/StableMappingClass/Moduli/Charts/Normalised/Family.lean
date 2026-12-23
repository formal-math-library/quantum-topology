/-
The normalised family exists near the origin.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.LimitMap
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Normalised.Bounds
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Normalised.Limit

/-!
# The normalised family

For a cover with enough poles on every component there are test points in the core and an open
set of parameters round the origin on which the normalised family is defined: exactly one
function with simple poles at the moved poles has any given values at the test points.  The
member at an unmoved parameter is the cover of the model curve, and the family is locally bounded
on compact subsets of the core off the poles.

## Main definitions

* `CoverDiscs.IsFamilyDomain`.

## Main results

* `CoverDiscs.Normalises.exists_familyDomain`.
-/

open Set Filter Topology Metric Function Module
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C} {f : C.carrier → ℂ}
  {P : Finset C.carrier} {r : ℂ} {M : ℕ}

/-- An open set round the origin on which the normalised family with test points `y` is defined
by existence and uniqueness, with the poles apart and off the discs and the test points, is the
cover of the model curve at unmoved parameters and is locally bounded on the core off the
poles. -/
structure IsFamilyDomain (F : CoverDiscs C) (f : C.carrier → ℂ) (P : Finset C.carrier) (r : ℂ)
    (y : Fin M → C.carrier) (O : Set (FamilyParam F P M)) : Prop where
  isOpen : IsOpen O
  zero_mem : (0 : FamilyParam F P M) ∈ O
  norm_lt : ∀ q ∈ O, ‖q.1‖ < 1 / 8
  testPoint_mem : ∀ i, y i ∈ F.testSet (3 / 2)
  pole_target : ∀ q ∈ O, ∀ p : P,
    chartAt ℂ (p : C.carrier) p + q.2.1 p ∈ (chartAt ℂ (p : C.carrier)).target
  pole_mem : ∀ q ∈ O, ∀ p, movedPole P p q.2 ∈ F.testSet 2
  pole_injective : ∀ q ∈ O, Injective fun p => movedPole P p q.2
  pole_ne : ∀ q ∈ O, ∀ p i, movedPole P p q.2 ≠ y i
  mem_polar : ∀ q ∈ O, ∀ hq : ‖q.1‖ < 1 / 8,
    F.IsNormalisedMember f P y q hq (F.normalisedFamily f P y q hq)
  existsUnique : ∀ q ∈ O, ∀ (hq : ‖q.1‖ < 1 / 8) (c : Fin M → ℂ),
    ∃! G : polarFunctions (F.node q.1 hq) (F.polePoint P q hq),
      ∀ i, (G : F.Carrier q.1 hq → ℂ) (F.corePoint q.1 hq (y i)) = c i
  eq_of_member : ∀ q ∈ O, ∀ (hq : ‖q.1‖ < 1 / 8) G,
    F.IsNormalisedMember f P y q hq G → G = F.normalisedFamily f P y q hq
  apply_zero : ∀ w, ((w, 0) : FamilyParam F P M) ∈ O → ∀ hw,
    F.normalisedFamily f P y ((w, 0) : FamilyParam F P M) hw = F.coverFun f r w hw
  bounded : ∀ q₀ ∈ O, ∀ K : Set C.carrier, IsCompact K → K ⊆ F.core →
    (∀ p, movedPole P p q₀.2 ∉ K) → ∃ B, ∀ᶠ q : FamilyParam F P M in 𝓝 q₀,
      ∀ hq : ‖q.1‖ < 1 / 8, ∀ x ∈ K,
        ‖F.normalisedFamily f P y q hq (F.corePoint q.1 hq x)‖ ≤ B

/-- **The normalised family exists.** -/
theorem Normalises.exists_familyDomain (hF : F.Normalises f P r) (hf0 : ∀ p ∈ P, f p = 0)
    (hmany : ∀ x, 2 * finrank ℂ (RiemannSurface.holomorphicOneForms C.carrier) + 1 +
      2 * C.nodes ≤ ((P : Set C.carrier) ∩ connectedComponent x).ncard) :
    ∃ (M : ℕ) (y : Fin M → C.carrier) (O : Set (FamilyParam F P M)),
      M = finrank ℂ (polarFunctions C.node fun p : P => (p : C.carrier)) ∧
        IsFamilyDomain F f P r y O := by
  classical
  have := C.compactSpace
  obtain ⟨G₀, hnear, heq, -, hzero⟩ := F.exists_limitMap_testSet
  set M := finrank ℂ (polarFunctions C.node fun p : P => (p : C.carrier)) with hM
  obtain ⟨y, -, hy, hev⟩ := F.exists_testPoints_testSet
    (node := C.node) (p := fun p : P => (p : C.carrier))
  have hy' : ∀ i, y i ∈ F.testSet (3 / 2) ∧ y i ∉ P := fun i =>
    ⟨(hy i).1, fun hP => (hy i).2 ⟨⟨_, hP⟩, rfl⟩⟩
  have hB : ∀ b ∈ C.branchSet ∪ range C.mark, ∃ s, b = F.center s := by
    rintro b ((⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨i, rfl⟩)
    · exact ⟨.inl (.inr (k, false)), (F.coord_branch k false).symm⟩
    · exact ⟨.inl (.inr (k, true)), (F.coord_branch k true).symm⟩
    · exact ⟨.inr i, (F.coord_mark i).symm⟩
  have H : IsCurveLimit (smallFilter F P M) C.node (fun a => F.node a.1.1 a.2)
      (fun a => G₀ a.1.1 a.2) (C.branchSet ∪ range C.mark) := by
    refine F.isCurveLimit_limitMap ⟨f, P, r, hF⟩ (H := G₀) ?_ ?_
      (wf := fun a : SmallParam F P M => ⟨a.1.1, a.2⟩) ?_
    · exact hnear
    · exact hzero
    · rw [tendsto_subtype_rng]
      exact (continuous_fst.tendsto' (0 : FamilyParam F P M) 0 rfl).comp tendsto_comap
  have hmem := hF.eventually_isNormalisedMember hmany heq hB H hy' hev
  have hex := hF.eventually_existsUnique hmany heq hB H hy' hev
  obtain ⟨hne, -⟩ := hF.exists_poleCoordinates hmany heq hB H
  obtain ⟨δ, hδ⟩ := exists_poleRadius hF
  have hδ' := hδ
  obtain ⟨hδ0, hdisc, hdis⟩ := hδ'
  -- the circles round the poles
  set K₀ : Set C.carrier := ⋃ p : P,
    (chartAt ℂ (p : C.carrier)).symm '' sphere (chartAt ℂ (p : C.carrier) p) δ with hK₀
  have hsph : ∀ p : P, sphere (chartAt ℂ (p : C.carrier) p) δ ⊆
      closedBall (chartAt ℂ (p : C.carrier) p) (2 * δ) := fun p =>
    sphere_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hK₀c : K₀ ⊆ F.core := iUnion_subset fun p =>
    (image_mono (hsph p)).trans ((hdisc p).2.trans (F.testSet_subset_core one_le_two))
  have hK₀k : IsCompact K₀ := isCompact_iUnion fun p =>
    (isCompact_sphere _ _).image_of_continuousOn
      ((chartAt ℂ (p : C.carrier)).continuousOn_symm.mono ((hsph p).trans (hdisc p).1))
  have hK₀P : Disjoint K₀ (P : Set C.carrier) := Set.disjoint_left.2 fun x hx hxP => by
    obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hx
    set x' : P := ⟨_, hxP⟩ with hx'
    by_cases he : x' = p
    · have h1 : (chartAt ℂ (p : C.carrier)).symm z = p := congrArg Subtype.val he
      have h2 : z = chartAt ℂ (p : C.carrier) p := by
        rw [← congrArg (chartAt ℂ (p : C.carrier)) h1,
          (chartAt ℂ (p : C.carrier)).right_inv ((hdisc p).1 (hsph p hz))]
      rw [h2, mem_sphere, dist_self] at hz
      linarith
    · exact Set.disjoint_left.1 (hdis (Ne.symm he)) ⟨z, hsph p hz, rfl⟩
        ⟨_, mem_closedBall_self (by linarith),
          (chartAt ℂ (x' : C.carrier)).left_inv (mem_chart_source ℂ _)⟩
  have htend : ∀ K : Set C.carrier, IsCompact K → K ⊆ F.core → Disjoint K P →
      TendstoUniformlyOn (fun q x => F.coreValue (F.normalisedFamily f P y) q x) f
        (𝓝 (0 : FamilyParam F P M)) K := fun K hK hKc hKP =>
    hF.tendstoUniformlyOn_normalisedFamily hf0 hmany heq hB H hy' hev hK hKc hKP
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, ∀ x ∈ K₀, ‖f x‖ ≤ B₀ :=
    hK₀k.exists_bound_of_continuousOn fun x hx =>
      (hF.mdifferentiableAt x (Set.disjoint_left.1 hK₀P hx)).continuousAt.continuousWithinAt
  have hyfar : ∀ᶠ q : FamilyParam F P M in 𝓝 0, ∀ p i, movedPole P p q.2 ≠ y i :=
    eventually_all.2 fun p => eventually_all.2 fun i =>
      ((tendsto_movedPole P p).comp (continuous_snd.tendsto' (0 : FamilyParam F P M) 0 rfl))
        |>.eventually_ne fun he => (hy' i).2 (he ▸ p.2)
  have hsmall : ∀ᶠ q : FamilyParam F P M in 𝓝 0, ‖q.1‖ < 1 / 8 :=
    (continuous_fst.norm.tendsto' 0 0 (by simp)).eventually (Iio_mem_nhds (by norm_num))
  have hclose : ∀ᶠ q : FamilyParam F P M in 𝓝 0, ∀ p, ‖q.2.1 p‖ < δ :=
    eventually_all.2 fun p => by
      have hc : Continuous fun q : FamilyParam F P M => ‖q.2.1 p‖ := by fun_prop
      exact (hc.tendsto' 0 0 (by simp)).eventually (Iio_mem_nhds hδ0)
  have hbound : ∀ᶠ q : FamilyParam F P M in 𝓝 0, ∀ hq : ‖q.1‖ < 1 / 8,
      ∀ x ∈ K₀, ‖F.normalisedFamily f P y q hq (F.corePoint q.1 hq x)‖ ≤ max B₀ 0 + 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (htend K₀ hK₀k hK₀c hK₀P) 1 one_pos]
      with q hq hq' x hx
    have h1 := hq x hx
    rw [coreValue, dif_pos ⟨hq', hK₀c hx⟩, ← F.corePoint_eq hq' (hK₀c hx), dist_comm,
      dist_eq_norm] at h1
    linarith [norm_le_norm_add_norm_sub' (F.normalisedFamily f P y q hq'
      (F.corePoint q.1 hq' x)) (f x), hB₀ x hx, le_max_left B₀ 0]
  have hconn := eventually_of_smallFilter H.eventually_connected
  obtain ⟨O, hO, hOo, hO0⟩ := _root_.eventually_nhds_iff.1
    (hsmall.and (hF.eventually_movedPole.and (hyfar.and
      (hmem.and (hex.and (hclose.and (hconn.and hbound)))))))
  refine ⟨M, y, O, rfl, ⟨hOo, hO0, fun q hq => (hO q hq).1, fun i => (hy' i).1,
    fun q hq => (hO q hq).2.1.2.1, fun q hq => (hO q hq).2.1.1,
    fun q hq => (hO q hq).2.1.2.2, fun q hq => (hO q hq).2.2.1,
    fun q hq hq' => ((hO q hq).2.2.2.1 hq').1, fun q hq => (hO q hq).2.2.2.2.1,
    fun q hq hq' => ((hO q hq).2.2.2.1 hq').2, fun w hw hw' => ?_,
    fun q₀ hq₀ K hK hKc hKp => ?_⟩⟩
  · refine (((hO _ hw).2.2.2.1 hw').2 _ ⟨?_, fun i => ?_⟩).symm
    · have e : F.polePoint P ((w, 0) : FamilyParam F P M) hw' =
          fun p : P => F.corePoint w hw' p :=
        funext fun p => by simp only [polePoint, movedPole_zero]
      rw [e]
      exact hF.coverFun_mem_polarFunctions hf0 hw'
    · rw [F.corePoint_eq hw' (F.testSet_subset_core (by norm_num) (hy' i).1), coverFun_ofCore]
      simp
  · refine exists_locallyBounded hδ (B := max B₀ 0 + 1) (by positivity) ?_ hK hKc hKp
    filter_upwards [hOo.mem_nhds hq₀] with q hq hq'
    obtain ⟨-, -, -, hm, -, hc, hcn, hb⟩ := hO q hq
    exact ⟨hcn hq', (hm hq').1.1, hc, fun p z hz =>
      hb hq' _ (mem_iUnion.2 ⟨p, z, hz, rfl⟩)⟩

end StableMappingClass.Moduli.CoverDiscs
