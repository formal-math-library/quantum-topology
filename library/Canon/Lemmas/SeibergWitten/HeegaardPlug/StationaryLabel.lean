/-
Stationary solutions on a manifold with a Heegaard plug are near generators.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSlices
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugCurrent
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StationaryCurrent
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StationaryNorm

/-!
# Stationary solutions near generators

Let `G` be a field that is equal to the field of a plug off the handles, and whose lines through the
plug are known. For a large perturbation along `G` the stationary solutions of bounded energy are
near the generators of the Floer complex of the Heegaard diagram: their zeros lie near the lines of
the points of a tuple of crossings and near the short orbit. The energy of a solution is nearly the
action of the generator.

## Main results

* `SeibergWitten.HeegaardPlug.PathSequence.HasMultiplicities.exists_hasLabel`: the generator of a
  limit.
* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.eq_of_hasLabel`: there is only one.
* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.exists_isNearLabel`
-/

open Complex EmbeddedContact Filter FloerAnalysis.GenericCurves HeegaardFloer Manifold MeasureTheory
open Metric Set SymmetricProductSpace Topology
open SeibergWitten.LargeField (IsPath IsVacuumData alphaPath)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L E μ ε δ : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {G : ExactField o} {W : M → Fin 3 → ℝ}
  {τ : M → Fin 3 → Fin 3 → ℝ}

section Sequences

variable {P : PathSequence o} {V : Set M} {x : ℕ → MonopoleFloer.Field M} {N : ℂ → S → ℕ∞}
  {B K : ℂ → ℂ → ℕ∞} {y : SymmetricProductSpace S g} {k : ℕ} {Λ : (M → Fin 3 → ℝ) → ℝ}

open Classical in
/-- If the limit of a sequence of stationary solutions consists of the lines of the points of a
tuple and of a multiple of the short orbit, late solutions are near the generator, and off the lines
the part `α` has nearly length one. -/
private theorem eventually_near (hD : IsPlugDiagram a b c T) (h : F.IsVariant A G E μ)
    (hP : P.IsStationaryOn G V x) (hV : F.middle ⊆ V) (hε : F.IsFine ε)
    (hL : P.HasScreenLimit F 0 N B K)
    (hy : ∀ p ∈ points y, p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b)
    (hN : ∀ q ∈ F.page.source, q.2 ∈ Ioo (5 / 4) (7 / 4) → ∀ s : ℝ,
      N (2 - q.2 + s * I) q.1 = if q.1 ∈ points y then 1 else 0)
    (hB : ∀ q ∈ F.back.source, q.2 ∈ Ioo (5 / 2) (T + 1 / 2) → ∀ s : ℝ,
      B (2 - q.2 + s * I) q.1 = 0)
    (hK : ∀ Z w : ℂ, ‖w‖ ≤ F.short.radius / 2 → K (I * Z) w = if w = 0 then (k : ℕ∞) else 0) :
    ∀ᶠ n in atTop, IsNearLabel P F ε y k n 0 ∧ ∀ z ∈ F.screen, ε ≤ ‖F.winding z‖ →
      (∀ p ∈ points y, ∀ q ∈ chartDisc p ε, ∀ t ∈ Ioo 1 2, z ≠ F.page (q, t)) →
        7 / 8 ≤ ‖alphaPath G.isFrame (fun y => G.vector (P.direction y) y) G.field
          (fun _ => x n) 0 z‖ ^ 2 := by
  have hT := hD.lt
  have hdisc (p : S) {r : ℝ} (hr : 0 < r) : p ∈ chartDisc p r :=
    ⟨_, mem_ball_self hr, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)⟩
  have hN0 (t : ℝ) (q : S × ℝ) (hq : q ∈ F.page.source) (ht : q.2 ∈ Icc (11 / 8) (13 / 8))
      (hqy : ∀ p ∈ points y, q.1 ∉ chartDisc p ε) :
      N (2 - q.2 + (t + F.height q.1) * I) q.1 = 0 := by
    have h1 := hN q hq ⟨by linarith [ht.1], by linarith [ht.2]⟩ (t + F.height q.1)
    rw [if_neg fun h2 => hqy _ h2 (hdisc _ hε.pos)] at h1
    exact_mod_cast h1
  have hB0 (t : ℝ) (q : ℂ × ℝ) (hq : q ∈ F.back.source) (ht : q.2 ∈ Icc (11 / 4) (13 / 4)) :
      B (2 - q.2 + (t + F.backHeight q.1) * I) q.1 = 0 := by
    exact_mod_cast hB q hq ⟨by linarith [ht.1], by linarith [ht.2]⟩ (t + F.backHeight q.1)
  have h1 := hL.eventually_isNearLabel (s := 0) hT hε hy (fun t _ => hN0 t) (fun p hp =>
    ⟨p, hdisc p hε.pos, fun p' hp' => ?_⟩) (fun t _ q hq ht _ => hB0 t q hq ht)
    fun Z w _ hw => hK Z w hw
  · have h2 : ∀ᶠ n in atTop, ∀ z ∈ F.screen ∩ {x | ε ≤ ‖F.winding x‖ ∧
        ∀ p ∈ points y, ∀ q ∈ chartDisc p ε, ∀ t ∈ Ioo 1 2, x ≠ F.page (q, t)},
        7 / 8 ≤ ‖alphaPath G.isFrame (fun y => G.vector (P.direction y) y) G.field
          (fun _ => x n) 0 z‖ ^ 2 := by
      have h3 := (hε.isCompact_screen_inter hy).mem_prod_nhdsSet_of_forall (l := atTop)
        (s := {z : ℕ × M | 7 / 8 ≤ ‖alphaPath G.isFrame (fun y => G.vector (P.direction y) y)
          G.field (fun _ => x z.1) 0 z.2‖ ^ 2}) fun z hz => hP.eventually_le_norm_sq
            (hV (F.screen_subset_middle hT hz.1)) ((h.eventually_eq
              (F.screen_subset_middle hT hz.1)).mono fun w hw => hw.2.2.2) ?_ (by norm_num)
      · exact (Filter.Eventually.curry h3).mono fun n hn => hn.self_of_nhdsSet
      · have h4 := hL.eventually_notMem (s := 0) hT hz.1
          (fun h5 => hε.pos.not_ge (hz.2.1.trans_eq (by rw [h5, norm_zero])))
          (fun q hq ht hqz => hN0 0 q hq ht fun p hp hpq => hz.2.2 p hp q.1 hpq q.2
            ⟨by linarith [ht.1], by linarith [ht.2]⟩ hqz.symm)
          (fun q hq ht _ => hB0 0 q hq ht) fun Z w _ hw0 hw => (hK Z w hw).trans (if_neg hw0)
        exact (tendsto_fst.prodMk ((Continuous.prodMk_right (0 : ℝ)).tendsto z |>.comp
          tendsto_snd)).eventually h4
    filter_upwards [h1.curry, h2] with n h3 h4
    exact ⟨h3.self_of_nhds, fun z hz h0 hzy => h4 z ⟨hz, h0, hzy⟩⟩
  · have h2 := hN (p', 3 / 2) (hε.mem_page_source (hy p hp) hp' (by norm_num)) (by norm_num) 0
    have h3 : 2 - ((3 / 2 : ℝ) : ℂ) = 1 / 2 := by
      push_cast
      norm_num
    rw [h3] at h2
    refine ⟨fun h4 => h2.trans (if_pos (h4 ▸ hp)), fun h4 => h2.trans (if_neg fun h5 => ?_)⟩
    exact disjoint_left.1 (hε.disjoint p p' (hy p hp) (hy p' h5) (Ne.symm h4)) hp'
      (hdisc p' (by linarith [hε.pos]))

open Classical in
/-- **The generator of a limit**: if the limit current of stationary solutions vanishes outside the
plug, it consists of the lines of the points of a tuple and of a multiple of the short orbit, and
late solutions are near this generator. -/
theorem PathSequence.HasMultiplicities.exists_hasLabel_of_outside
    (hΛ : P.HasMultiplicities F G V x N B K Λ) (hD : IsPlugDiagram a b c T)
    (h : F.IsVariant A G E μ) (hb : ∀ z ∈ F.outside, G.HasMultiplicity Λ 0 z) :
    ∃ y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j), ∃ k : ℕ,
      (∀ q ∈ F.page.source, q.2 ∈ Ioo (5 / 4) (7 / 4) →
        G.HasMultiplicity Λ (if q.1 ∈ points y then 1 else 0) (F.page q)) ∧
      (∀ p : ℝ × ℂ, ‖p.2‖ ≤ F.short.radius / 2 →
        G.HasMultiplicity Λ (if p.2 = 0 then k else 0) (F.short p)) ∧
      |Λ (fun x k => G.form x fun _ => G.frame k x) - (F.action y + k)| ≤ g * μ ∧
      ∀ ε, F.IsFine ε → ∀ᶠ n in atTop, F.HasLabel P.direction ε y k (x n) := by
  obtain ⟨y, hy, k, h1, h2, h3⟩ := h.exists_torus hD hΛ.isCurrent hΛ.exists_hasMultiplicity hb
  refine ⟨y, hy, k, h1, h2, h3, fun ε hε => ?_⟩
  have hyc (p : S) (hp : p ∈ points y) : p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b :=
    ⟨mem_circleSet_of_mem_torus hy.1 hp, mem_circleSet_of_mem_torus hy.2 hp⟩
  have he (t : ℝ) (w : ℂ) : ‖exp (-(t * F.short.rotation 0) * I) * w‖ = ‖w‖ := by
    have h4 := norm_exp_ofReal_mul_I (-(t * F.short.rotation 0))
    push_cast at h4
    rw [norm_mul, h4, one_mul]
  refine (eventually_near (k := k) hD h hΛ.isStationaryOn hΛ.middle_subset hε hΛ.hasScreenLimit hyc
    (fun q hq ht s => ?_) (fun q hq ht s => ?_) fun Z w hw => ?_).mono
      fun n hn Q m s hQ hQn hQs hQx => ?_
  · rw [hΛ.page_eq q hq ht _ (h1 q hq ht)]
    split_ifs <;> rfl
  · exact mod_cast hΛ.back_eq q hq ht 0 (hb _ ⟨q, ⟨trivial, ht⟩, rfl⟩) s
  · have h7 : exp (-((I * Z).re * F.short.rotation 0) * I) * w = 0 ↔ w = 0 := by
      simp [Complex.exp_ne_zero]
    rw [hΛ.short_eq (I * Z, w) hw _ (h2 _ ((he _ w).trans_le hw))]
    simp only [h7]
    split_ifs <;> rfl
  · have h4 := hΛ.isStationaryOn.field_eq n
    have h5 := hΛ.isStationaryOn.path_eq n
    refine hn.1.of_norm_sub_le hD hε hyc (eventually_nhdsSet_iff_forall.2 fun z hz => ?_) hQn
      (h5 ▸ (hΛ.isStationaryOn.isPathAt n 0 (F.short (0, 0)) (hΛ.middle_subset (.inr ⟨_, by
        simpa using (half_pos F.short.radius_pos).le, rfl⟩))).smooth) hQs
      (fun t _ z hz h0 hzy => ?_) fun t ht z _ => ?_
    · filter_upwards [h.eventually_eq (F.screen_subset_middle hD.lt hz)] with w hw
      rw [hQ, h4]
      exact ⟨fun j => (hw.1 j).symm, hw.2.2.1.symm, hw.2.2.2⟩
    · rw [h4, h5]
      exact hn.2 z hz h0 hzy
    · rw [h5]
      exact hQx (s + t) (by simpa using ht) z

open Classical in
/-- **The generator of a limit** of stationary solutions of small energy. -/
theorem PathSequence.HasMultiplicities.exists_hasLabel (hΛ : P.HasMultiplicities F G V x N B K Λ)
    (hD : IsPlugDiagram a b c T) (h : F.IsVariant A G E μ)
    (hE : Λ (fun x k => G.form x fun _ => G.frame k x) ≤ E) :
    ∃ y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j), ∃ k : ℕ,
      (∀ q ∈ F.page.source, q.2 ∈ Ioo (5 / 4) (7 / 4) →
        G.HasMultiplicity Λ (if q.1 ∈ points y then 1 else 0) (F.page q)) ∧
      (∀ p : ℝ × ℂ, ‖p.2‖ ≤ F.short.radius / 2 →
        G.HasMultiplicity Λ (if p.2 = 0 then k else 0) (F.short p)) ∧
      |Λ (fun x k => G.form x fun _ => G.frame k x) - (F.action y + k)| ≤ g * μ ∧
      ∀ ε, F.IsFine ε → ∀ᶠ n in atTop, F.HasLabel P.direction ε y k (x n) :=
  hΛ.exists_hasLabel_of_outside hD h fun z hz => by
    obtain ⟨γ, hγ, rfl⟩ := G.exists_isTrajectory z
    exact (h.vanishesAt hΛ.isCurrent hΛ.exists_hasMultiplicity hE hγ hz 0).hasMultiplicity_zero

end Sequences

omit [MeasurableSpace M] [BorelSpace M] [RiemannSurface S] in
/-- **The generator of a pair is unique.** -/
theorem PlugField.IsVariant.eq_of_hasLabel (hD : IsPlugDiagram a b c T) (h : F.IsVariant A G E μ)
    {n : M → Fin 3 → ℝ} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ z, n z ⬝ᵥ n z = 1)
    (hε : F.IsFine ε) {x : MonopoleFloer.Field M}
    (hx : MonopoleFloer.IsSmoothFamily fun _ : ℝ => x) {y y' : SymmetricProductSpace S g}
    (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hy' : y' ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {k k' : ℕ}
    (hxy : F.HasLabel n ε y k x) (hxy' : F.HasLabel n ε y' k' x) : y = y' ∧ k = k' := by
  refine hxy.eq hD hε (fun p hp => ?_) hn hn1 hx hy hy' hxy' (by simp)
  filter_upwards [h.eventually_eq (F.page_mem_middle (F.mk_mem_source hp (by norm_num))
    (by norm_num))] with z hz
  rw [← hz.2.2.1, hz.2.2.2]

/-- **Stationary solutions** for large perturbations are near generators, and their energies are
near the actions. -/
theorem PlugField.IsVariant.exists_isNearLabel [CompactSpace S] (hD : IsPlugDiagram a b c T)
    (h : F.IsVariant A G E μ) {n : M → Fin 3 → ℝ} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hn1 : ∀ x, n x ⬝ᵥ n x = 1)
    (hW : IsVacuumData G.isFrame (fun x => G.vector (n x) x) G.field W τ)
    (hWi : Integrable W (frameVolume G.frame)) (hε : F.IsFine ε) (hδ : 0 < δ) :
    ∃ R, ∀ r ≥ R, ∀ x, IsPath G.isFrame (fun y => G.vector (n y) y) G.field 0 r (fun _ => x) →
      VortexLine.energy G.isFrame (fun y => G.vector (n y) y)
        (fun y k => G.form y fun _ => G.frame k y) W x ≤ E →
      ∃ y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j), ∃ k : ℕ,
        |VortexLine.energy G.isFrame (fun y => G.vector (n y) y)
          (fun y k => G.form y fun _ => G.frame k y) W x - (F.action y + k)| ≤ g * μ + δ ∧
        F.HasLabel n ε y k x := by
  by_contra! h0
  choose r hr x hx hE hxy using fun i : ℕ => h0 (i + 1)
  obtain ⟨P, φ, hφ, rfl, N, B, K, Λ, hΛ⟩ := h.exists_hasCurrent hn hn1 hW hWi hr hx hE
    Nat.hyperfilter_le_atTop
  have hΛt := hΛ.tendsto_energy _ G.contMDiff_form
  obtain ⟨y, hy, k, -, -, h1, h2⟩ := hΛ.exists_hasLabel hD h
    (le_of_tendsto hΛt (.of_forall fun i => hE (φ i)))
  obtain ⟨i, h3, h4⟩ := (((hΛt.sub_const (F.action y + k)).abs.eventually_lt_const
    (h1.trans_lt (lt_add_of_pos_right _ hδ))).and
      (Nat.hyperfilter_le_atTop (h2 ε hε))).exists
  exact hxy (φ i) y hy k h3.le h4

end SeibergWitten.HeegaardPlug
