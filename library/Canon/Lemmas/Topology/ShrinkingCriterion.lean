import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The shrinking criterion of Bing

A continuous surjection `f : X → Y` between compact metric spaces can be approximated uniformly
by homeomorphisms if and only if, for each `ε > 0`, some homeomorphism `h` of `X` moves `f` by
less than `ε` and makes every point preimage smaller than `ε`.

The direction from homeomorphisms is a direct estimate. For the converse the maps `f ∘ h` have a
complete closure in `C(X, Y)`, in which maps with point preimages smaller than a given number form
an open dense set; by Baire's theorem a member near `f` is injective, hence a homeomorphism.
-/

open Set Metric Filter Topology

namespace ShrinkingCriterion

variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]

omit [CompactSpace X] [CompactSpace Y] in
/-- A distance bound over a bounded set obtained from a bound on its diameter. -/
private theorem dist_lt_of_diam_lt {s : Set X} (hs : Bornology.IsBounded s) {ε : ℝ}
    (h : diam s < ε) {a b : X} (ha : a ∈ s) (hb : b ∈ s) : dist a b < ε :=
  (dist_le_diam_of_mem hs ha hb).trans_lt h

omit [CompactSpace Y] in
/-- Maps whose point preimages have all distances below `c` form an open set of `C(X, Y)`. -/
theorem isOpen_small_fibers (c : ℝ) :
    IsOpen {g : C(X, Y) | ∀ x x', g x = g x' → dist x x' < c} := by
  rw [Metric.isOpen_iff]
  intro g hg
  have hK : IsCompact {p : X × X | c ≤ dist p.1 p.2} :=
    (isClosed_le continuous_const continuous_dist).isCompact
  have hcont : Continuous fun p : X × X => dist (g p.1) (g p.2) :=
    (g.continuous.comp continuous_fst).dist (g.continuous.comp continuous_snd)
  rcases Set.eq_empty_or_nonempty {p : X × X | c ≤ dist p.1 p.2} with he | hne
  · refine ⟨1, one_pos, fun g' _ x x' _ => ?_⟩
    by_contra! hx
    exact (Set.eq_empty_iff_forall_notMem.1 he) (x, x') hx
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  have hpos : 0 < dist (g p.1) (g p.2) :=
    dist_pos.2 fun h => (not_lt.2 hp) (hg _ _ h)
  refine ⟨dist (g p.1) (g p.2) / 2, half_pos hpos, fun g' hg' x x' hxx' => ?_⟩
  by_contra! hx
  have hm : dist (g p.1) (g p.2) ≤ dist (g x) (g x') := hmin (show (x, x') ∈ _ from hx)
  have hd : dist g' g < dist (g p.1) (g p.2) / 2 := hg'
  have h₁ := g'.dist_apply_le_dist (g := g) x
  have h₂ := g'.dist_apply_le_dist (g := g) x'
  have h₃ := dist_triangle_left (g x) (g x') (g' x)
  rw [← hxx'] at h₂
  linarith

omit [CompactSpace Y] in
/-- Uniform limits of surjections from a compact space are surjective. -/
theorem isClosed_surjective :
    IsClosed {g : C(X, Y) | Function.Surjective g} := by
  rw [isClosed_iff_clusterPt]
  intro g hg y
  have hmem : g ∈ closure {g : C(X, Y) | Function.Surjective g} :=
    mem_closure_iff_clusterPt.2 hg
  have hy : y ∈ closure (range g) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨g', hg', hd⟩ := Metric.mem_closure_iff.1 hmem ε hε
    obtain ⟨x, rfl⟩ := hg' y
    exact ⟨g x, mem_range_self x,
      ((dist_comm _ _).trans_le (g.dist_apply_le_dist x)).trans_lt hd⟩
  rwa [(isCompact_range g.continuous).isClosed.closure_eq] at hy

omit [CompactSpace X] in
/-- If the homeomorphisms are dense at `f`, then `f` has shrinking homeomorphisms. -/
theorem exists_shrink {f : X → Y}
    (H : ∀ ε > 0, ∃ g : X ≃ₜ Y, ∀ x, dist (f x) (g x) < ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X ≃ₜ X, (∀ x, dist (f (h x)) (f x) < ε) ∧
      ∀ y, diam (h '' (f ⁻¹' {y})) < ε := by
  obtain ⟨g₂, hg₂⟩ := H (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous g₂.symm.continuous) (ε / 2) (half_pos hε)
  obtain ⟨g₁, hg₁⟩ := H (min (ε / 2) (δ / 2)) (lt_min (half_pos hε) (half_pos hδ))
  refine ⟨g₁.trans g₂.symm, fun x => ?_, fun y => ?_⟩
  · have h₁ := hg₂ (g₂.symm (g₁ x))
    rw [g₂.apply_symm_apply] at h₁
    have h₂ := (hg₁ x).trans_le (min_le_left _ _)
    have h₃ := dist_triangle (f (g₂.symm (g₁ x))) (g₁ x) (f x)
    rw [dist_comm (g₁ x) (f x)] at h₃
    simp only [Homeomorph.trans_apply]
    linarith
  · refine lt_of_le_of_lt (diam_le_of_forall_dist_le (half_pos hε).le ?_) (half_lt_self hε)
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    refine (huc ?_).le
    have h₁ := (hg₁ a).trans_le (min_le_right _ _)
    have h₂ := (hg₁ b).trans_le (min_le_right _ _)
    rw [show f a = y from ha] at h₁
    rw [show f b = y from hb] at h₂
    exact ((dist_triangle_left _ _ y).trans_lt (add_lt_add h₁ h₂)).trans_eq (add_halves δ)

/-- If `f` can be shrunk by homeomorphisms fixed pointwise on `A`, then arbitrarily near `f`
lie homeomorphisms agreeing with `f` on `A`. -/
theorem exists_homeomorph_near_eqOn {f : X → Y} (hf : Continuous f) (hs : Function.Surjective f)
    {A : Set X} (H : ∀ ε > 0, ∃ h : X ≃ₜ X, (∀ x, dist (f (h x)) (f x) < ε) ∧
      (∀ y, diam (h '' (f ⁻¹' {y})) < ε) ∧ EqOn h id A) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X ≃ₜ Y, (∀ x, dist (f x) (g x) < ε) ∧ EqOn g f A := by
  let F : C(X, Y) := ⟨f, hf⟩
  let S : Set C(X, Y) :=
    range fun h : {h : X ≃ₜ X // EqOn h id A} => F.comp ((h : X ≃ₜ X) : C(X, X))
  let U : ℕ → Set (closure S) := fun n =>
    Subtype.val ⁻¹' {g : C(X, Y) | ∀ x x', g x = g x' → dist x x' < 1 / (n + 1 : ℝ)}
  have : CompleteSpace (closure S) := isClosed_closure.isComplete.completeSpace_coe
  have hUo : ∀ n, IsOpen (U n) := fun n =>
    (isOpen_small_fibers _).preimage continuous_subtype_val
  have hUd : ∀ n, Dense (U n) := by
    intro n
    rw [Metric.dense_iff]
    intro g r hr
    obtain ⟨_, ⟨⟨h₀, hA₀⟩, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 g.2 (r / 2) (half_pos hr)
    have hc : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous h₀.symm.continuous) _ hc
    obtain ⟨h, hclose, hsmall, hA⟩ := H (min δ (r / 2)) (lt_min hδ (half_pos hr))
    have hA' : EqOn (h₀.trans h.symm) id A := fun a ha => by
      rw [Homeomorph.trans_apply, hA₀ ha, id_eq]
      exact h.symm_apply_eq.2 (hA ha).symm
    have hmem : F.comp ((h₀.trans h.symm : X ≃ₜ X) : C(X, X)) ∈ closure S :=
      subset_closure ⟨⟨h₀.trans h.symm, hA'⟩, rfl⟩
    refine ⟨⟨_, hmem⟩, ?_, ?_⟩
    · rw [Metric.mem_ball, Subtype.dist_eq]
      refine (dist_triangle _ (F.comp (h₀ : C(X, X))) _).trans_lt ?_
      rw [dist_comm (F.comp (h₀ : C(X, X))) g.1]
      refine (add_lt_add ?_ hd).trans_eq (add_halves r)
      rw [ContinuousMap.dist_lt_iff (half_pos hr)]
      intro x
      have hx := (hclose (h.symm (h₀ x))).trans_le (min_le_right _ _)
      rw [h.apply_symm_apply, dist_comm] at hx
      exact hx
    · intro x x' hxx'
      have hlt : dist (h₀ x) (h₀ x') < δ := by
        refine (dist_lt_of_diam_lt (isBounded_of_compactSpace) (hsmall (f (h.symm (h₀ x))))
          ?_ ?_).trans_le (min_le_left _ _)
        · exact ⟨h.symm (h₀ x), rfl, h.apply_symm_apply _⟩
        · exact ⟨h.symm (h₀ x'), (Eq.symm hxx' :), h.apply_symm_apply _⟩
      simpa using huc hlt
  have hF : F ∈ closure S :=
    subset_closure ⟨⟨Homeomorph.refl X, fun _ _ => rfl⟩, ContinuousMap.ext fun _ => rfl⟩
  obtain ⟨g, hgε, hgU⟩ := Metric.dense_iff.1 (dense_iInter_of_isOpen hUo hUd) ⟨F, hF⟩ ε hε
  have hinj : Function.Injective g.1 := by
    intro x x' hxx'
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
    exact (lt_asymm hn) (Set.mem_iInter.1 hgU n x x' hxx')
  have hsurj : Function.Surjective g.1 := by
    refine closure_minimal ?_ isClosed_surjective g.2
    rintro _ ⟨h, rfl⟩
    exact hs.comp h.1.surjective
  have hA : EqOn g.1 f A := by
    refine closure_minimal (t := {k : C(X, Y) | EqOn k f A}) ?_ ?_ g.2
    · rintro _ ⟨⟨h, hh⟩, rfl⟩ a ha
      exact congrArg f (hh ha)
    · simp only [EqOn, Set.ofPred_forall]
      exact isClosed_biInter fun a _ =>
        isClosed_eq (continuous_eval_const a) continuous_const
  let e : X ≃ₜ Y :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g.1 ⟨hinj, hsurj⟩) g.1.continuous
  refine ⟨e, fun x => ?_, hA⟩
  exact ((dist_comm (f x) _).trans_le (g.1.dist_apply_le_dist (g := F) x)).trans_lt hgε

/-- If `f` can be shrunk, homeomorphisms lie arbitrarily near `f`. -/
theorem exists_homeomorph_near {f : X → Y} (hf : Continuous f) (hs : Function.Surjective f)
    (H : ∀ ε > 0, ∃ h : X ≃ₜ X, (∀ x, dist (f (h x)) (f x) < ε) ∧
      ∀ y, diam (h '' (f ⁻¹' {y})) < ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X ≃ₜ Y, ∀ x, dist (f x) (g x) < ε := by
  have H' : ∀ δ > 0, ∃ h : X ≃ₜ X, (∀ x, dist (f (h x)) (f x) < δ) ∧
      (∀ y, diam (h '' (f ⁻¹' {y})) < δ) ∧ EqOn h id ∅ := fun δ hδ =>
    (H δ hδ).imp fun h hh => ⟨hh.1, hh.2, eqOn_empty _ _⟩
  exact (exists_homeomorph_near_eqOn hf hs H' hε).imp fun g hg => hg.1

/-- **Bing's shrinking criterion**, with approximation measured pointwise by distances. -/
theorem forall_exists_homeomorph_iff {f : X → Y} (hf : Continuous f)
    (hs : Function.Surjective f) :
    (∀ ε > 0, ∃ g : X ≃ₜ Y, ∀ x, dist (f x) (g x) < ε) ↔
      ∀ ε > 0, ∃ h : X ≃ₜ X, (∀ x, dist (f (h x)) (f x) < ε) ∧
        ∀ y, diam (h '' (f ⁻¹' {y})) < ε :=
  ⟨fun H _ hε => exists_shrink H hε, fun H _ hε => exists_homeomorph_near hf hs H hε⟩

omit [CompactSpace X] [CompactSpace Y] in
/-- Being a uniform limit of a sequence of homeomorphisms means having homeomorphisms
arbitrarily near. -/
theorem exists_tendstoUniformly_iff {f : X → Y} :
    (∃ g : ℕ → X ≃ₜ Y, TendstoUniformly (fun n => ⇑(g n)) f atTop) ↔
      ∀ ε > 0, ∃ g : X ≃ₜ Y, ∀ x, dist (f x) (g x) < ε := by
  constructor
  · rintro ⟨g, hg⟩ ε hε
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.1 hg ε hε).exists
    exact ⟨g n, hn⟩
  · intro H
    choose g hg using fun n : ℕ => H (1 / (n + 1 : ℝ)) (by positivity)
    refine ⟨g, Metric.tendstoUniformly_iff.2 fun ε hε => ?_⟩
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
      with n hn x
    exact (hg n x).trans hn

/-- **Bing's shrinking criterion**, with approximation by a uniformly convergent sequence. -/
theorem exists_tendstoUniformly_iff_shrink {f : X → Y} (hf : Continuous f)
    (hs : Function.Surjective f) :
    (∃ g : ℕ → X ≃ₜ Y, TendstoUniformly (fun n => ⇑(g n)) f atTop) ↔
      ∀ ε > 0, ∃ h : X ≃ₜ X, (∀ x, dist (f (h x)) (f x) < ε) ∧
        ∀ y, diam (h '' (f ⁻¹' {y})) < ε :=
  exists_tendstoUniformly_iff.trans (forall_exists_homeomorph_iff hf hs)

end ShrinkingCriterion
