/-
The structures between two nearly symmetric structures.
-/
import Canon.Lemmas.FloerAnalysis.TRI.FamilyInterpolation
import Canon.Lemmas.HeegaardFloer.NearlySymmetricContractible

/-!
# The structures between two nearly symmetric structures

Two nearly symmetric almost complex structures are joined by the structures whose deviations from
`i` are the convex combinations of theirs.  These depend continuously, in the `C^∞` topology, on
the weight and on one of the ends.  So each structure has a neighbourhood in any given open set
whose points are joined with it within the open set.

## Main definitions and results

* `Supplements.StructureJoinings.between`: the structure of a given weight.
* `Supplements.StructureJoinings.between_mem`: it is nearly symmetric for the same data.
* `Supplements.StructureJoinings.continuous_between`: continuity in the weight and one end.
* `Supplements.StructureJoinings.eventually_between_mem`: nearby structures are joined nearby.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FloerAnalysis FloerAnalysis.Scaling HeegaardFloer
  HeegaardFloer.PathCoefficients HeegaardFloer.NearlySymmetricContractible

noncomputable section

namespace Supplements.StructureJoinings

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- The structure between `F` and `G` of the weight `t`: its deviation from `i` is the combination
of those of `F` and `G` with the weights `1 - t` and `t`. -/
def between (t : ℝ) (F G : EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d)) :
    EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d) :=
  interpolatedFamily (fun (b : Bool) (r : ℝ) => cond b r (1 - r)) (fun b _ => cond b G F) t

/-- The combination of two endomorphisms by their deviations from `i`. -/
def betweenMap (w : ℝ × ((Coord d →L[ℝ] Coord d) × (Coord d →L[ℝ] Coord d))) :
    Coord d →L[ℝ] Coord d :=
  ofDeviation (w.1 • deviation w.2.2 + (1 - w.1) • deviation w.2.1)

/-- The weights and endomorphisms at which the combination is smooth. -/
def betweenDomain (d : ℕ) : Set (ℝ × ((Coord d →L[ℝ] Coord d) × (Coord d →L[ℝ] Coord d))) :=
  {w | IsUnit (w.2.1 + mulI (Coord d)) ∧ IsUnit (w.2.2 + mulI (Coord d))} ∩
    (fun w => 1 + (w.1 • deviation w.2.2 + (1 - w.1) • deviation w.2.1)) ⁻¹' {A | IsUnit A}

/-- The weighted sum of the deviations is smooth where they are defined. -/
theorem contDiffOn_deviations {n : ℕ∞ω} : ContDiffOn ℝ n
    (fun w : ℝ × ((Coord d →L[ℝ] Coord d) × (Coord d →L[ℝ] Coord d)) =>
      w.1 • deviation w.2.2 + (1 - w.1) • deviation w.2.1)
    {w | IsUnit (w.2.1 + mulI (Coord d)) ∧ IsUnit (w.2.2 + mulI (Coord d))} := by
  intro w hw
  have h1 : ContDiffAt ℝ n (fun w : ℝ × ((Coord d →L[ℝ] Coord d) × (Coord d →L[ℝ] Coord d)) =>
      deviation w.2.1) w :=
    (contDiffAt_deviation hw.1).comp w (contDiffAt_fst.comp w contDiffAt_snd)
  have h2 : ContDiffAt ℝ n (fun w : ℝ × ((Coord d →L[ℝ] Coord d) × (Coord d →L[ℝ] Coord d)) =>
      deviation w.2.2) w :=
    (contDiffAt_deviation hw.2).comp w (contDiffAt_snd.comp w contDiffAt_snd)
  exact ((contDiffAt_fst.smul h2).add
    ((contDiffAt_const.sub contDiffAt_fst).smul h1)).contDiffWithinAt

/-- This domain is open. -/
theorem isOpen_betweenDomain : IsOpen (betweenDomain d) := by
  have ho : IsOpen {A : Coord d →L[ℝ] Coord d | IsUnit A} := Units.isOpen
  refine ContinuousOn.isOpen_inter_preimage
    (continuousOn_const.add (contDiffOn_deviations (n := 0)).continuousOn) ?_ ho
  exact (ho.preimage ((continuous_fst.comp continuous_snd).add continuous_const)).inter
    (ho.preimage ((continuous_snd.comp continuous_snd).add continuous_const))

/-- The combination is smooth on its domain. -/
theorem contDiffOn_betweenMap : ContDiffOn ℝ ∞ (betweenMap (d := d)) (betweenDomain d) :=
  fun w hw => (contDiffAt_ofDeviation hw.2).comp_contDiffWithinAt w
    ((contDiffOn_deviations w hw.1).mono inter_subset_left)

/-- When the derivatives of endomorphisms converge at a point and weights converge, those of the
combinations with a fixed endomorphism converge there. -/
theorem tendsto_iteratedFDerivWithin_betweenMap {ι : Type*} {l : Filter ι}
    {s : Set (ℝ × Coord d)} (hs : UniqueDiffOn ℝ s) {t : ι → ℝ} {t₀ : ℝ} (ht : Tendsto t l (𝓝 t₀))
    {B : ℝ × Coord d → Coord d →L[ℝ] Coord d} (hB : ContDiffOn ℝ ∞ B s)
    {C : ι → ℝ × Coord d → Coord d →L[ℝ] Coord d} {C₀ : ℝ × Coord d → Coord d →L[ℝ] Coord d}
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) s) (hC₀ : ContDiffOn ℝ ∞ C₀ s)
    (hm : ∀ i, ∀ x ∈ s, (t i, B x, C i x) ∈ betweenDomain d)
    (hm₀ : ∀ x ∈ s, (t₀, B x, C₀ x) ∈ betweenDomain d) {q : ℝ × Coord d} (hq : q ∈ s)
    (hl : ∀ j, Tendsto (fun p : ι × (ℝ × Coord d) => iteratedFDerivWithin ℝ j (C p.1) s p.2)
      (l ×ˢ 𝓝[s] q) (𝓝 (iteratedFDerivWithin ℝ j C₀ s q))) (k : ℕ) :
    Tendsto (fun p : ι × (ℝ × Coord d) =>
        iteratedFDerivWithin ℝ k (fun x => betweenMap (t p.1, B x, C p.1 x)) s p.2)
      (l ×ˢ 𝓝[s] q) (𝓝 (iteratedFDerivWithin ℝ k (fun x => betweenMap (t₀, B x, C₀ x)) s q)) := by
  have htl : ∀ j, Tendsto (fun p : ι × (ℝ × Coord d) =>
      iteratedFDerivWithin ℝ j (fun _ : ℝ × Coord d => t p.1) s p.2) (l ×ˢ 𝓝[s] q)
      (𝓝 (iteratedFDerivWithin ℝ j (fun _ : ℝ × Coord d => t₀) s q)) := by
    rintro (_ | j)
    · simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply]
      exact ((continuousMultilinearCurryFin0 ℝ (ℝ × Coord d) ℝ).symm.continuous.tendsto t₀).comp
        (ht.comp tendsto_fst)
    · simp only [iteratedFDerivWithin_succ_const, Pi.zero_apply]
      exact tendsto_const_nhds
  exact tendsto_iteratedFDerivWithin_comp hs isOpen_betweenDomain.uniqueDiffOn
    (f := fun i x => (t i, B x, C i x)) (g := fun _ => betweenMap)
    (f₀ := fun x => (t₀, B x, C₀ x)) (g₀ := betweenMap)
    (fun i => contDiffOn_const.prodMk (hB.prodMk (hC i)))
    (contDiffOn_const.prodMk (hB.prodMk hC₀))
    (fun _ => contDiffOn_betweenMap) contDiffOn_betweenMap hm hm₀ hq
    (fun j => tendsto_iteratedFDerivWithin_prodMk hs (fun _ => contDiffOn_const) contDiffOn_const
      (fun i => hB.prodMk (hC i)) (hB.prodMk hC₀) hq (htl j)
      (tendsto_iteratedFDerivWithin_prodMk hs (fun _ => hB) hB hC hC₀ hq
        (tendsto_iteratedFDerivWithin_self hs hB hq j) (hl j)))
    (fun j => tendsto_iteratedFDerivWithin_self isOpen_betweenDomain.uniqueDiffOn
      contDiffOn_betweenMap (hm₀ q hq) j) k

variable (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
  (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)

include hV hg

/-- The coefficients of the structure between two others are the combinations of theirs. -/
theorem coefficients_between
    {F G : EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d)}
    (hF : F ∈ structures V g) (hG : G ∈ structures V g) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (x₀ : SymmetricProductSpace S d) {q : ℝ × Coord d}
    (hq : q.2 ∈ (extChartAt 𝓘(ℝ, Coord d) x₀).target) :
    (t, coefficients (fun _ => F) x₀ q, coefficients (fun _ => G) x₀ q) ∈ betweenDomain d ∧
      coefficients (fun _ => between t F G) x₀ q =
        betweenMap (t, coefficients (fun _ => F) x₀ q, coefficients (fun _ => G) x₀ q) := by
  obtain ⟨h1, h2, h3⟩ := coefficients_interpolatedFamily (D := Icc (0 : ℝ) 1) hV hg
    (c := fun (b : Bool) (r : ℝ) => cond b r (1 - r)) (F := fun b _ => cond b G F)
    (fun b _ _ => by cases b; exacts [hF, hG])
    (fun b r hr => by cases b; exacts [sub_nonneg.2 hr.2, hr.1])
    (fun r _ => by rw [Fintype.sum_bool]; exact (add_sub_cancel r 1).le) x₀
    (q := (t, q.2)) ⟨ht, hq⟩
  rw [Fintype.sum_bool] at h2 h3
  exact ⟨⟨⟨h1 false, h1 true⟩, h2⟩, h3⟩

/-- The structures between two nearly symmetric structures are nearly symmetric. -/
theorem between_mem {F G : EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d)}
    (hF : F ∈ structures V g) (hG : G ∈ structures V g) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    between t F G ∈ structures V g := by
  have hc : ∀ H ∈ structures V g, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord d).tangent)
      𝓘(ℝ, Coord d).tangent ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, Coord d) (SymmetricProductSpace S d) =>
        (⟨a.2.1, H a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, Coord d) (SymmetricProductSpace S d)))
      (Icc (0 : ℝ) 1 ×ˢ univ) := fun H hH => hH.1.2
  exact isNearlySymmetricPathFor_interpolatedFamily (D := Icc (0 : ℝ) 1) hV hg
    (c := fun (b : Bool) (r : ℝ) => cond b r (1 - r)) (F := fun b _ => cond b G F)
    (fun b => by cases b; exacts [hc F hF, hc G hG])
    (fun b _ _ => by cases b; exacts [hF, hG])
    (fun b => by cases b; exacts [contDiffOn_const.sub contDiffOn_id, contDiffOn_id])
    (fun b r hr => by cases b; exacts [sub_nonneg.2 hr.2, hr.1])
    (fun r _ => by rw [Fintype.sum_bool]; exact (add_sub_cancel r 1).le) ht

/-- At the weight zero one has the first structure. -/
theorem between_zero {F G : EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d)}
    (hF : F ∈ structures V g) : between 0 F G = F :=
  interpolatedFamily_eq (k := false) hV hg hF (sub_zero 1) fun b hb => by
    cases b
    exacts [absurd rfl hb, rfl]

/-- At the weight one one has the second structure. -/
theorem between_one {F G : EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d)}
    (hG : G ∈ structures V g) : between 1 F G = G :=
  interpolatedFamily_eq (k := true) hV hg hG rfl fun b hb => by
    cases b
    exacts [sub_self 1, absurd rfl hb]

/-- Between a structure and itself there is no other. -/
theorem between_self {F : EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d)}
    (hF : F ∈ structures V g) (t : ℝ) : between t F F = F := by
  funext x
  obtain ⟨hsq, hu⟩ := isUnit_add_mulI_of_nearlySymmetric hV hg hF x
  show ofDeviation (∑ b, cond b t (1 - t) • deviation (modelMap ((cond b F F : _) x))) = _
  rw [Fintype.sum_bool]
  show ofDeviation (t • deviation (modelMap (F x)) + (1 - t) • deviation (modelMap (F x))) = _
  rw [← add_smul, add_sub_cancel, one_smul, ofDeviation_deviation hsq hu]

/-- The structure between a fixed one and another depends continuously on the weight and the
other. -/
theorem continuous_between {F : EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d)}
    (hF : F ∈ structures V g) :
    Continuous fun p : ↥(Icc (0 : ℝ) 1) × ↥(structures V g) => between p.1.1 F p.2.1 := by
  suffices h : Continuous fun p : ↥(Icc (0 : ℝ) 1) × ↥(structures V g) =>
      constPath (between p.1.1 F p.2.1) from continuous_induced_rng.2 h
  refine continuous_iff_continuousAt.2 fun a₀ => ?_
  refine PathSpace.tendsto_nhds_iff.2 fun x₀ k K hK hKs => ?_
  set s : Set (ℝ × Coord d) := Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Coord d) x₀).target
  have hs : UniqueDiffOn ℝ s :=
    (uniqueDiffOn_Icc zero_lt_one).prod (isOpen_extChartAt_target x₀).uniqueDiffOn
  have hk : ∀ j : ℕ, ((j : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := fun j => by exact_mod_cast le_top
  let c : EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d) → ℝ × Coord d →
      Coord d →L[ℝ] Coord d := fun F => coefficients (fun _ => F) x₀
  have hc : ∀ F ∈ structures V g, ContDiffOn ℝ ∞ (c F) s := fun F hF =>
    contDiffOn_coefficients hF.1.2 x₀
  have hval : ∀ p : ↥(Icc (0 : ℝ) 1) × ↥(structures V g),
      EqOn (c (between p.1.1 F p.2.1)) (fun x => betweenMap (p.1.1, c F x, c p.2.1 x)) s :=
    fun p x hx => (coefficients_between hV hg hF p.2.2 p.1.2 x₀ hx.2).2
  refine tendstoUniformlyOn_of_tendsto_prod_nhdsWithin hK hKs
    ((hc _ (between_mem hV hg hF a₀.2.2 a₀.1.2)).continuousOn_iteratedFDerivWithin (hk k) hs)
    fun q hq => ?_
  have hqs : q ∈ s := hKs hq
  have hfl : ∀ j, Tendsto (fun p : (↥(Icc (0 : ℝ) 1) × ↥(structures V g)) × (ℝ × Coord d) =>
      iteratedFDerivWithin ℝ j (c p.1.2.1) s p.2) (𝓝 a₀ ×ˢ 𝓝[s] q)
      (𝓝 (iteratedFDerivWithin ℝ j (c a₀.2.1) s q)) := by
    intro j
    obtain ⟨ε, hε, hεT⟩ := nhds_basis_closedBall.mem_iff.1
      ((isOpen_extChartAt_target x₀).mem_nhds hqs.2)
    have hK' : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall q.2 ε) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    have hK's : Icc (0 : ℝ) 1 ×ˢ closedBall q.2 ε ⊆ s := prod_mono_right hεT
    have hmem : Icc (0 : ℝ) 1 ×ˢ closedBall q.2 ε ∈ 𝓝[s] q :=
      mem_of_superset (inter_mem_nhdsWithin s
        ((continuous_snd.tendsto q).eventually (closedBall_mem_nhds q.2 hε)))
        fun r hr => ⟨hr.1.1, hr.2⟩
    have hcont : Tendsto (fun p : ↥(Icc (0 : ℝ) 1) × ↥(structures V g) => constPath p.2.1) (𝓝 a₀)
        (𝓝 (constPath a₀.2.1)) :=
      ((continuous_constPath.comp continuous_subtype_val).comp continuous_snd).tendsto a₀
    exact tendsto_prod_nhdsWithin_of_tendstoUniformlyOn hmem
      ((hc _ a₀.2.2).continuousOn_iteratedFDerivWithin (hk j) hs q hqs)
      (PathSpace.tendsto_nhds_iff.1 hcont x₀ j _ hK' hK's)
  have h := tendsto_iteratedFDerivWithin_betweenMap hs
    (t := fun p : ↥(Icc (0 : ℝ) 1) × ↥(structures V g) => (p.1 : ℝ))
    ((continuous_subtype_val.comp continuous_fst).tendsto a₀) (hc F hF) (fun p => hc _ p.2.2)
    (hc _ a₀.2.2) (fun p x hx => (coefficients_between hV hg hF p.2.2 p.1.2 x₀ hx.2).1)
    (fun x hx => (coefficients_between hV hg hF a₀.2.2 a₀.1.2 x₀ hx.2).1) hqs hfl k
  simp only [Function.comp_apply] at h
  rw [← iteratedFDerivWithin_congr (hval a₀) hqs k] at h
  refine h.congr' ?_
  filter_upwards [tendsto_snd.eventually eventually_mem_nhdsWithin] with p hp
  exact (iteratedFDerivWithin_congr (hval p.1) hp k).symm

/-- The structures between one in an open set and a nearby one lie in the open set. -/
theorem eventually_between_mem
    {F : EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d)} (hF : F ∈ structures V g)
    {W : Set (EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d))} (hW : IsOpen W)
    (hFW : F ∈ W) :
    ∀ᶠ G : ↥(structures V g) in 𝓝 ⟨F, hF⟩, ∀ t ∈ Icc (0 : ℝ) 1, between t F G.1 ∈ W := by
  have h := (isCompact_univ (X := ↥(Icc (0 : ℝ) 1))).eventually_forall_of_forall_eventually
    (x₀ := (⟨F, hF⟩ : ↥(structures V g))) (P := fun G t => between t.1 F G.1 ∈ W) fun t _ => by
      refine (((continuous_between hV hg hF).comp (continuous_snd.prodMk continuous_fst)).tendsto
        ((⟨F, hF⟩ : ↥(structures V g)), t)).eventually (hW.mem_nhds ?_)
      show between t.1 F F ∈ W
      rwa [between_self hV hg hF]
  exact h.mono fun G hG t ht => hG ⟨t, ht⟩ (mem_univ _)

end Supplements.StructureJoinings
