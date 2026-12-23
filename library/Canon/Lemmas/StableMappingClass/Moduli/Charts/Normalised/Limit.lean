/-
Existence, uniqueness and convergence of the normalised members.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.CoverFamily
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Dimension
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Normalised.Member
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Normalised.TestPoints
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Perturbation.Normalised

/-!
# Existence and convergence of normalised members

Let the model curves converge to `C` by maps `h` that are the inclusion of the core off the discs
of radius `3 / 2`.  Then for parameters near `0` there is exactly one function with simple poles
at the moved poles with any values at the test points, and the normalised family converges to `f`
uniformly on compact subsets of the core off the poles: on the discs by the maximum principle for
its difference with the cover of the model curve.

## Main results

* `CoverDiscs.Normalises.eventually_existsUnique`.
* `CoverDiscs.Normalises.tendstoUniformlyOn_normalisedFamily`.
-/

open Set Filter Topology Metric Function Module
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

/-- The parameters of the normalised family: those of a model curve and displacements of the poles
and of the values at the test points. -/
abbrev FamilyParam {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C) (P : Finset C.carrier)
    (M : ℕ) : Type :=
  Param F.crit C.nodes n × ((P → ℂ) × (Fin M → ℂ))

/-- The parameters small enough for a model curve. -/
abbrev SmallParam {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C) (P : Finset C.carrier)
    (M : ℕ) : Type :=
  {q : FamilyParam F P M // ‖q.1‖ < 1 / 8}

/-- The small parameters near `0`. -/
def smallFilter {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C) (P : Finset C.carrier)
    (M : ℕ) : Filter (SmallParam F P M) :=
  comap Subtype.val (𝓝 0)

/-- What holds at all parameters near `0` holds eventually at the small ones. -/
theorem eventually_smallFilter {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C}
    {P : Finset C.carrier} {M : ℕ} {p : FamilyParam F P M → Prop}
    (h : ∀ᶠ q in 𝓝 0, p q) : ∀ᶠ a in smallFilter F P M, p a.1 :=
  h.comap Subtype.val

/-- What holds eventually at the small parameters holds at all parameters near `0`. -/
theorem eventually_of_smallFilter {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C}
    {P : Finset C.carrier} {M : ℕ} {p : SmallParam F P M → Prop}
    (h : ∀ᶠ a in smallFilter F P M, p a) : ∀ᶠ q in 𝓝 0, ∀ hq, p ⟨q, hq⟩ :=
  (eventually_comap.1 h).mono fun q hq hq' => hq ⟨q, hq'⟩ rfl

variable {g n : ℕ} {C : StableNodalCurve g n} {M : ℕ} {F : CoverDiscs C} {f : C.carrier → ℂ}
  {P : Finset C.carrier} {r : ℂ}

/-- Between points of the core the corresponding points of a model curve differ. -/
theorem corePoint_injOn {w : Param F.crit C.nodes n} (hw : ‖w‖ < 1 / 8) :
    InjOn (F.corePoint w hw) F.core := fun x hx y hy h => by
  rw [F.corePoint_eq hw hx, F.corePoint_eq hw hy] at h
  exact congrArg Subtype.val ((F.model w hw).inl_injective h)

/-- Special points are not corresponding points of the core. -/
theorem corePoint_ne_specialPoint {w : Param F.crit C.nodes n} (hw : ‖w‖ < 1 / 8) {x : C.carrier}
    (hx : x ∈ F.core) (s : Cut F.crit C.nodes) : F.corePoint w hw x ≠ F.specialPoint w hw s := by
  rw [F.corePoint_eq hw hx]
  exact F.specialPoint_ne_ofCore w hw s _

/-- The outer part of the core is open in a model curve. -/
theorem isOpen_image_testSet {w : Param F.crit C.nodes n} (hw : ‖w‖ < 1 / 8) {ρ : ℝ} (h1 : 1 ≤ ρ)
    (h2 : ρ ≤ 2) : IsOpen (F.corePoint w hw '' F.testSet ρ) := by
  have e : F.corePoint w hw '' F.testSet ρ =
      F.ofCore w hw '' (Subtype.val ⁻¹' F.testSet ρ) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, F.testSet_subset_core h1 hx⟩, hx, (F.corePoint_eq hw _).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, F.corePoint_eq hw x.2⟩
  rw [e]
  exact (F.isLocalDiffeomorph_ofCore_ofPiece w hw).1.isLocalHomeomorph.isOpenMap _
    ((F.isOpen_testSet h2).preimage continuous_subtype_val)

/-- The moved poles are eventually off all discs of radius `2`, in their charts and apart. -/
theorem Normalises.eventually_movedPole (hF : F.Normalises f P r) :
    ∀ᶠ q : FamilyParam F P M in 𝓝 0,
      (∀ p, movedPole P p q.2 ∈ F.testSet 2) ∧
        (∀ p : P, chartAt ℂ (p : C.carrier) p + q.2.1 p ∈ (chartAt ℂ (p : C.carrier)).target) ∧
        Injective fun p => movedPole P p q.2 := by
  have ht : ∀ p : P, Tendsto (fun q : FamilyParam F P M =>
      movedPole P p q.2) (𝓝 0) (𝓝 (p : C.carrier)) := fun p =>
    (tendsto_movedPole P p).comp (continuous_snd.tendsto' 0 0 rfl)
  have h1 : ∀ᶠ q : FamilyParam F P M in 𝓝 0,
      ∀ p, movedPole P p q.2 ∈ F.testSet 2 :=
    eventually_all.2 fun p => (ht p).eventually
      ((F.isOpen_testSet le_rfl).mem_nhds fun s => hF.pole_notMem p p.2 s)
  have h2 : ∀ᶠ q : FamilyParam F P M in 𝓝 0,
      ∀ p : P, chartAt ℂ (p : C.carrier) p + q.2.1 p ∈ (chartAt ℂ (p : C.carrier)).target :=
    eventually_all.2 fun p => by
      have hc : Continuous fun q : FamilyParam F P M =>
          chartAt ℂ (p : C.carrier) p + q.2.1 p := by fun_prop
      refine hc.continuousAt.eventually ((chartAt ℂ (p : C.carrier)).open_target.mem_nhds ?_)
      simp
  obtain ⟨U, hU, hd⟩ := P.finite_toSet.t2_separation
  have h3 : ∀ᶠ q : FamilyParam F P M in 𝓝 0,
      ∀ p : P, movedPole P p q.2 ∈ U p :=
    eventually_all.2 fun p => (ht p).eventually ((hU p).2.mem_nhds (hU p).1)
  filter_upwards [h1, h2, h3] with q hq1 hq2 hq3
  refine ⟨hq1, hq2, fun p p' he => by_contra fun hne => ?_⟩
  have he' : movedPole P p q.2 = movedPole P p' q.2 := he
  refine Set.disjoint_left.1 (hd p.2 p'.2 fun hv => hne (Subtype.ext hv)) (hq3 p) ?_
  rw [he']
  exact hq3 p'

variable (hF : F.Normalises f P r) (hf0 : ∀ p ∈ P, f p = 0)
  (hmany : ∀ x, 2 * finrank ℂ (RiemannSurface.holomorphicOneForms C.carrier) + 1 + 2 * C.nodes ≤
    ((P : Set C.carrier) ∩ connectedComponent x).ncard)
  {h : ∀ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8), C.carrier → F.Carrier w hw}
  (heq : ∀ w hw x, x ∈ F.testSet (3 / 2) → h w hw x = F.corePoint w hw x)
  {B : Set C.carrier} (hB : ∀ b ∈ B, ∃ s, b = F.center s)
  (H : IsCurveLimit
    (smallFilter F P M)
    C.node (fun a => F.node a.1.1 a.2) (fun a => h a.1.1 a.2) B)
  {y : Fin M → C.carrier} (hy : ∀ i, y i ∈ F.testSet (3 / 2) ∧ y i ∉ P)
  (hev : Bijective fun (G : polarFunctions C.node fun p : P => (p : C.carrier)) i =>
    (G : C.carrier → ℂ) (y i))

omit hf0 hmany in
include hB in
/-- The special points of the limit are off the outer parts. -/
theorem notMem_special_of_mem_testSet {ρ : ℝ} (hρ : 0 ≤ ρ) {x : C.carrier} (hx : x ∈ F.testSet ρ) :
    x ∉ B := fun hb => by
  obtain ⟨s, rfl⟩ := hB x hb
  exact hx s ⟨0, mem_closedBall_self hρ, rfl⟩

include hF hmany heq hB H in
/-- The hypotheses of the perturbation theorem at the model curves. -/
theorem Normalises.exists_poleCoordinates :
    Nonempty P ∧ Nonempty (PoleCoordinates (smallFilter F P M)
      (fun a => h a.1.1 a.2) (fun p : P => (p : C.carrier)) B) ∧
      IsPoleFamily (smallFilter F P M) (fun a => h a.1.1 a.2) (fun p : P => (p : C.carrier))
        (fun a => F.polePoint P a.1 a.2) ∧
      ∀ᶠ a : SmallParam F P M in smallFilter F P M,
        finrank ℂ (polarFunctions C.node fun p : P => (p : C.carrier)) ≤
          finrank ℂ (polarFunctions (F.node a.1.1 a.2) (F.polePoint P a.1 a.2)) := by
  have hpB : ∀ p : P, (p : C.carrier) ∉ B := fun p =>
    notMem_special_of_mem_testSet hB (by norm_num : (0 : ℝ) ≤ 2) fun s => hF.pole_notMem p p.2 s
  have hne : Nonempty P := by
    have h0 := hmany (F.center (.inl (.inl ⟨0, F.crit_pos⟩)))
    obtain ⟨p, hp, -⟩ := nonempty_of_ncard_ne_zero (s := (P : Set C.carrier) ∩
      connectedComponent (F.center (.inl (.inl ⟨0, F.crit_pos⟩)))) (by omega)
    exact ⟨⟨p, hp⟩⟩
  have hgood := eventually_smallFilter (hF.eventually_movedPole (M := M))
  refine ⟨hne, H.nonempty_poleCoordinates Subtype.val_injective hpB, fun p V hV => ?_, ?_⟩
  · have ht := ((tendsto_movedPole (M := M) P p).comp
      ((continuous_snd.tendsto' (0 : FamilyParam F P M) 0 rfl))).comp
      (tendsto_comap : Tendsto Subtype.val (smallFilter F P M) (𝓝 0))
    filter_upwards [hgood, ht.eventually hV] with a ha haV
    exact ⟨_, haV, heq _ a.2 _ (F.testSet_anti (by norm_num) (ha.1 p))⟩
  · filter_upwards [hgood] with a ha
    have h1 := hF.le_finrank_polarFunctions_node a.2 (q := F.polePoint P a.1 a.2)
      fun p p' he => ha.2.2 (corePoint_injOn a.2 (F.testSet_subset_core one_le_two (ha.1 p))
        (F.testSet_subset_core one_le_two (ha.1 p')) he)
    have h2 := hF.finrank_polarFunctions_add_genus hmany
    omega

include hF hmany heq hB H hy hev in
/-- **Existence and uniqueness.**  Near `0` there is exactly one function with simple poles at the
moved poles with any given values at the test points. -/
theorem Normalises.eventually_existsUnique :
    ∀ᶠ q : FamilyParam F P M in 𝓝 0, ∀ (hq : ‖q.1‖ < 1 / 8)
      (c : Fin M → ℂ), ∃! G : polarFunctions (F.node q.1 hq) (F.polePoint P q hq),
        ∀ i, (G : F.Carrier q.1 hq → ℂ) (F.corePoint q.1 hq (y i)) = c i := by
  obtain ⟨hne, ⟨Q⟩, hqf, hdim⟩ := hF.exists_poleCoordinates hmany heq hB H
  let _ := fun a : SmallParam F P M =>
    F.riemannSurface_carrier a.1.1 a.2
  have := fun a : SmallParam F P M =>
    F.compactSpace_carrier a.1.1 a.2
  have h1 := Q.eventually_existsUnique H hqf
    (fun i => by
      rintro (hb | ⟨p, hp⟩)
      · exact notMem_special_of_mem_testSet hB (by norm_num) (hy i).1 hb
      · exact (hy i).2 (hp ▸ p.2)) hev hdim
  filter_upwards [eventually_of_smallFilter h1] with q hq hq' c
  have h2 := hq hq' c
  simp only [heq _ hq' _ (hy _).1] at h2
  exact h2

include hF hmany heq hB H hy hev in
/-- Near `0` the member exists, is unique and is the value of the family. -/
theorem Normalises.eventually_isNormalisedMember :
    ∀ᶠ q : FamilyParam F P M in 𝓝 0, ∀ hq : ‖q.1‖ < 1 / 8,
      F.IsNormalisedMember f P y q hq (F.normalisedFamily f P y q hq) ∧
        ∀ G, F.IsNormalisedMember f P y q hq G → G = F.normalisedFamily f P y q hq := by
  filter_upwards [hF.eventually_existsUnique hmany heq hB H hy hev] with q hq hq'
  obtain ⟨G, hG, huniq⟩ := hq hq' fun i => f (y i) + q.2.2 i
  exact normalisedFamily_spec ⟨G, ⟨G.2, hG⟩, fun G' hG' =>
    congrArg Subtype.val (huniq ⟨G', hG'.1⟩ hG'.2)⟩

include hF hf0 hmany heq hB H hy hev in
/-- **Convergence.**  On compact sets of the core off the poles the normalised family converges
uniformly to `f`. -/
theorem Normalises.tendstoUniformlyOn_normalisedFamily {K : Set C.carrier} (hK : IsCompact K)
    (hKc : K ⊆ F.core) (hKP : Disjoint K P) :
    TendstoUniformlyOn (fun q x => F.coreValue (F.normalisedFamily f P y) q x) f
      (𝓝 (0 : FamilyParam F P M)) K := by
  have := C.compactSpace
  obtain ⟨hne, ⟨Q⟩, hqf, hdim⟩ := hF.exists_poleCoordinates hmany heq hB H
  let _ := fun a : SmallParam F P M =>
    F.riemannSurface_carrier a.1.1 a.2
  have := fun a : SmallParam F P M =>
    F.compactSpace_carrier a.1.1 a.2
  have hmem := hF.eventually_isNormalisedMember hmany heq hB H hy hev
  -- the circles of radius 7 / 4 and what lies outside
  set E : Set C.carrier := {x | ∀ s, x ∉ (F.coord s).symm '' ball 0 (7 / 4)} with hE
  set circles : Set C.carrier := ⋃ s, (F.coord s).symm '' sphere 0 (7 / 4) with hcircles
  have hEc : IsCompact E := IsClosed.isCompact <| by
    simp only [E, ofPred_forall]
    exact isClosed_iInter fun s => (F.isOpen_image_symm s isOpen_ball
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))).isClosed_compl
  have hEo : E ⊆ F.testSet (3 / 2) := fun x hx s hs =>
    hx s (image_mono (closedBall_subset_ball (by norm_num)) hs)
  have hcE : circles ⊆ E := iUnion_subset fun s => by
    rintro _ ⟨z, hz, rfl⟩ t ⟨v, hv, hvz⟩
    have hz' : ‖z‖ = 7 / 4 := mem_sphere_zero_iff_norm.1 hz
    have hv' := mem_ball_zero_iff.1 hv
    obtain ⟨-, rfl⟩ := F.eq_of_symm_eq (by linarith) (by linarith) hvz
    linarith
  have hcP : Disjoint circles (P : Set C.carrier) := Set.disjoint_left.2 fun x hx hxP => by
    obtain ⟨s, hs⟩ := mem_iUnion.1 hx
    exact hF.pole_notMem x hxP s
      (image_mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))) hs)
  have hcc : IsCompact circles := isCompact_iUnion fun s =>
    (isCompact_sphere _ _).image_of_continuousOn ((F.coord s).continuousOn_symm.mono
      ((sphere_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))).trans
        (F.closedBall_subset s)))
  set L : Set C.carrier := K ∩ E ∪ circles with hL
  have hLd : Disjoint L (B ∪ range fun p : P => (p : C.carrier)) := by
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have hxE : x ∈ E := hx.elim (fun h => h.2) fun h => hcE h
    rcases hx' with hb | ⟨p, rfl⟩
    · exact notMem_special_of_mem_testSet hB (by norm_num) (hEo hxE) hb
    · exact hx.elim (fun h => Set.disjoint_left.1 hKP h.1 p.2)
        fun h => Set.disjoint_left.1 hcP h p.2
  obtain ⟨hconv, -⟩ := Q.tendsto_of_values H hqf
    (fun i => by
      rintro (hb | ⟨p, hp⟩)
      · exact notMem_special_of_mem_testSet hB (by norm_num) (hy i).1 hb
      · exact (hy i).2 (hp ▸ p.2)) hev hdim
    (F := fun a => F.normalisedFamily f P y a.1 a.2)
    ((eventually_smallFilter hmem).mono fun a ha => (ha a.2).1.1)
    (hF.mem_polarFunctions hf0) fun i => by
      refine Tendsto.congr' ((eventually_smallFilter hmem).mono fun a ha => ?_)
        (f₁ := fun a : SmallParam F P M =>
          f (y i) + a.1.2.2 i) ?_
      · show f (y i) + a.1.2.2 i =
          F.normalisedFamily f P y a.1 a.2 (h a.1.1 a.2 (y i))
        rw [heq _ a.2 _ (hy i).1]
        exact ((ha a.2).1.2 i).symm
      · have hc : Continuous fun q : FamilyParam F P M =>
            f (y i) + q.2.2 i := by fun_prop
        exact (hc.tendsto' 0 (f (y i)) (by simp)).comp
          (tendsto_comap : Tendsto Subtype.val (smallFilter F P M) (𝓝 0))
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  have hconvL := eventually_of_smallFilter ((Metric.tendstoUniformlyOn_iff.1
    (hconv L ((hK.inter_right hEc.isClosed).union hcc) hLd) (ε / 2) (by linarith)).and
      H.eventually_connected)
  have hsmall : ∀ᶠ q : FamilyParam F P M in 𝓝 0,
      ‖q.1‖ < 1 / 8 :=
    (continuous_fst.norm.tendsto' 0 0 (by simp)).eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hmem, hsmall, hconvL, hF.eventually_movedPole] with q hqm hq hqc hqp x hx
  obtain ⟨hqL, hconn⟩ := hqc hq
  obtain ⟨hG, -⟩ := hqm hq
  let _ := F.riemannSurface_carrier q.1 hq
  have := F.compactSpace_carrier q.1 hq
  have hcover := hF.coverFun_mem_polarFunctions hf0 hq
  set G := F.normalisedFamily f P y q hq
  have hout : ∀ z ∈ L, dist (f z) (G (F.corePoint q.1 hq z)) < ε / 2 := fun z hz => by
    have h1 := hqL z hz
    rwa [heq _ hq z (hEo (hz.elim (fun h => h.2) fun h => hcE h))] at h1
  have hval : F.coreValue (F.normalisedFamily f P y) q x = G (F.corePoint q.1 hq x) := by
    rw [coreValue, dif_pos ⟨hq, hKc hx⟩, F.corePoint_eq hq (hKc hx)]
  rw [hval]
  by_cases hxE : x ∈ E
  · exact (hout x (Or.inl ⟨hx, hxE⟩)).trans (by linarith)
  -- inside the circles: the maximum principle
  set W : Set (F.Carrier q.1 hq) := F.corePoint q.1 hq '' F.testSet (7 / 4) with hW
  have hWo : IsOpen W := isOpen_image_testSet hq (by norm_num) (by norm_num)
  have hpW : ∀ p, F.polePoint P q hq p ∈ W ∧ F.corePoint q.1 hq (p : C.carrier) ∈ W := fun p =>
    ⟨⟨_, F.testSet_anti (by norm_num) (hqp.1 p), rfl⟩,
      ⟨_, F.testSet_anti (by norm_num) fun s => hF.pole_notMem p p.2 s, rfl⟩⟩
  have hWE : W ⊆ F.corePoint q.1 hq '' E := image_mono fun z hz s hs =>
    hz s (image_mono ball_subset_closedBall hs)
  have hcont : ContinuousOn (F.corePoint q.1 hq) F.core := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (F.model q.1 hq).continuous_inl.congr fun z => (F.corePoint_eq hq z.2).symm
  have hEcore : E ⊆ F.core := hEo.trans (F.testSet_subset_core (by norm_num))
  have hle := norm_le_of_glued (node := F.node q.1 hq) hconn
    (S := Wᶜ) hWo.isClosed_compl
    (fun hu => (hu.symm.subset (mem_univ (F.polePoint P q hq hne.some))) (hpW _).1)
    (fun l => ⟨fun ⟨z, hz, he⟩ => corePoint_ne_specialPoint hq
        (F.testSet_subset_core (by norm_num) hz) _ he,
      fun ⟨z, hz, he⟩ => corePoint_ne_specialPoint hq
        (F.testSet_subset_core (by norm_num) hz) _ he⟩)
    (F := fun z => G z - F.coverFun f r q.1 hq z)
    ((hG.1.1.mono fun z (hz : z ∈ interior Wᶜ) ⟨p, hp⟩ =>
        interior_subset hz (hp ▸ (hpW p).1)).sub
      (hcover.1.mono fun z (hz : z ∈ interior Wᶜ) ⟨p, hp⟩ =>
        interior_subset hz (hp ▸ (hpW p).2)))
    ((hG.1.1.continuousOn.mono fun z (hz : z ∈ Wᶜ) ⟨p, hp⟩ => hz (hp ▸ (hpW p).1)).sub
      (hcover.1.continuousOn.mono fun z (hz : z ∈ Wᶜ) ⟨p, hp⟩ => hz (hp ▸ (hpW p).2)))
    (fun l => by rw [hG.1.2.2.2 l, hcover.2.2.2 l]) (C := ε / 2) fun z hz => ?_
  · have hxS : F.corePoint q.1 hq x ∈ Wᶜ := fun ⟨z, hz, he⟩ => hxE <| by
      rw [← corePoint_injOn hq (F.testSet_subset_core (by norm_num) hz) (hKc hx) he]
      exact fun s hs => hz s (image_mono ball_subset_closedBall hs)
    have h1 := hle _ hxS
    rw [F.corePoint_eq hq (hKc hx), coverFun_ofCore] at h1
    rw [dist_comm, dist_eq_norm, F.corePoint_eq hq (hKc hx)]
    exact h1.trans_lt (by linarith)
  · rw [frontier_compl, hWo.frontier_eq] at hz
    obtain ⟨e, he, rfl⟩ :=
      ((hEc.image_of_continuousOn (hcont.mono hEcore)).isClosed.closure_subset_iff.2 hWE) hz.1
    have hec : e ∈ circles := by
      obtain ⟨s, v, hv, hve⟩ : ∃ s, e ∈ (F.coord s).symm '' closedBall 0 (7 / 4) :=
        not_forall_not.1 fun h => hz.2 ⟨e, h, rfl⟩
      refine mem_iUnion.2 ⟨s, v, ?_, hve⟩
      exact mem_sphere.2 ((mem_closedBall.1 hv).eq_or_lt.resolve_right fun hlt =>
        he s ⟨v, hlt, hve⟩)
    have h1 := hout e (Or.inr hec)
    rw [dist_comm, dist_eq_norm] at h1
    rw [F.corePoint_eq hq (hEcore he)] at h1 ⊢
    rw [coverFun_ofCore]
    exact h1.le

end StableMappingClass.Moduli.CoverDiscs
