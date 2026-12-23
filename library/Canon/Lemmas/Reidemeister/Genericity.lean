/-
Genericity of slides: a chain of slides between two regular polygonal configurations can be
replaced by a chain of nice slides.
-/
import Canon.Lemmas.Reidemeister.SlideTarget
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Genericity of slides

Polygonal configurations in a real normed space `E` are looked at through a surjective linear
projection `π` onto the plane.  The main result is
`Reidemeister.niceChain_within_of_slideChain`: two embedded configurations with projections free
of incidences that are joined by slides inside an open set are joined inside this set by nice
slides (`Reidemeister.NiceSlide`), that is, slides whose projected pictures have no incidences
except at finitely many times, where they have exactly one elementary incidence.

The given chain is shadowed by a chain through nearby configurations.  Before each slide the two
neighbours of the moving vertex are put in general position by two small moves without
exceptional times (`Reidemeister.exists_pivots`), and the target of the slide is replaced by a
nearby point in general position (`Reidemeister.niceSlide_of_target`).  The points to avoid lie
on finitely many lines each time (`Reidemeister.exists_near_forall_not_onLine`), and a slide
through an open set of configurations has a margin (`Reidemeister.exists_margin`).

A chain of steps `R` inside a set `U` of configurations, every step of it running along a
segment that lies in `U`, is a `Reidemeister.ChainWithin R U`.
-/

open Set Diagram

namespace Reidemeister

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The complement of a line is open. -/
theorem isOpen_setOf_not_onLine (p q : EuclideanSpace ℝ (Fin 2)) :
    IsOpen {z : EuclideanSpace ℝ (Fin 2) | ¬ OnLine p q z} := by
  have hc : Continuous fun z : EuclideanSpace ℝ (Fin 2) => planeDet (q - p) (z - p) := by
    unfold planeDet
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0 := PiLp.continuous_apply 2 _ 0
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 1 := PiLp.continuous_apply 2 _ 1
    simp only [PiLp.sub_apply]
    fun_prop
  exact isOpen_ne_fun hc continuous_const

/-- The complement of a line through two different points is dense. -/
theorem dense_setOf_not_onLine {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    Dense {z : EuclideanSpace ℝ (Fin 2) | ¬ OnLine p q z} := by
  rw [Metric.dense_iff]
  intro z r hr
  let n : EuclideanSpace ℝ (Fin 2) := !₂[-(q 1 - p 1), q 0 - p 0]
  have hn : 0 < planeDet (q - p) n := by
    have h0 : q 0 - p 0 ≠ 0 ∨ q 1 - p 1 ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      exact hpq (plane_ext (by linarith [h.1]) (by linarith [h.2]))
    simp only [planeDet, n]
    simp
    rcases h0 with h | h
    · nlinarith [sq_nonneg (q 1 - p 1), sq_pos_of_ne_zero h]
    · nlinarith [sq_nonneg (q 0 - p 0), sq_pos_of_ne_zero h]
  have hcont : ContinuousAt (fun t : ℝ => z + t • n) 0 := by fun_prop
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hδr⟩ := hcont r hr
  have key : ∀ t : ℝ, OnLine p q (z + t • n) ↔
      planeDet (q - p) (z - p) + t * planeDet (q - p) n = 0 := by
    intro t
    unfold OnLine
    have e : z + t • n - p = (z - p) + t • n := by abel
    rw [e, planeDet_add_right, planeDet_smul_right]
  have hmem : ∀ t : ℝ, |t| < δ → z + t • n ∈ Metric.ball z r := by
    intro t ht
    have := hδr (x := t) (by rwa [Real.dist_eq, sub_zero])
    simpa using this
  by_cases h2 : OnLine p q (z + (δ / 2) • n)
  · refine ⟨z + (δ / 3) • n, hmem _ (by rw [abs_of_pos (by positivity)]; linarith), ?_⟩
    intro h3
    rw [key] at h2 h3
    have : (δ / 2 - δ / 3) * planeDet (q - p) n = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  · exact ⟨z + (δ / 2) • n, hmem _ (by rw [abs_of_pos (by positivity)]; linarith), h2⟩

/-- The points that lie on no line through two different points of a finite set are dense. -/
theorem dense_setOf_forall_not_onLine {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S.Finite) :
    Dense {z : EuclideanSpace ℝ (Fin 2) | ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ OnLine p q z} := by
  have h := dense_biInter_of_isOpen (S := {pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      pq ∈ S ×ˢ S ∧ pq.1 ≠ pq.2})
    (f := fun pq => {z : EuclideanSpace ℝ (Fin 2) | ¬ OnLine pq.1 pq.2 z})
    (fun pq _ => isOpen_setOf_not_onLine pq.1 pq.2)
    ((hS.prod hS).subset fun pq h => h.1).countable
    (fun pq h => dense_setOf_not_onLine h.2)
  refine h.mono ?_
  intro z hz p hp q hq hpq
  exact mem_iInter₂.1 hz (p, q) ⟨⟨hp, hq⟩, hpq⟩

/-- Near every point of space there is a point whose projection lies on no line through two
different points of a given finite set of the plane. -/
theorem exists_near_forall_not_onLine {π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hπ : Function.Surjective π) {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S.Finite) (v₀ : E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : E, ‖p - v₀‖ < ε ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ OnLine a b (π p) := by
  have hopen : IsOpenMap π := LinearMap.isOpenMap_of_finiteDimensional π.toLinearMap hπ
  have hd := (dense_setOf_forall_not_onLine hS).preimage hopen
  obtain ⟨p, hp, hp'⟩ := Metric.dense_iff.1 hd v₀ ε hε
  exact ⟨p, by rwa [Metric.mem_ball, dist_eq_norm] at hp, hp'⟩

section Chains

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The configurations of a slide depend continuously on the time. -/
theorem continuous_slideAt_pi [DecidableEq ι] (v : ι → E) (m : ι) (p : E) :
    Continuous fun τ : ℝ => slideAt v m p τ := by
  unfold slideAt
  exact continuous_const.update m (by fun_prop)

/-- The distance between the configurations at the same time of two slides of the same vertex is
at most the largest distance between the data of the slides. -/
theorem norm_slideAt_sub_le [DecidableEq ι] {v v' : ι → E} {m : ι} {p p' : E} {ε : ℝ}
    (hv : ∀ a, ‖v' a - v a‖ ≤ ε) (hp : ‖p' - p‖ ≤ ε) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (a : ι) :
    ‖slideAt v' m p' τ a - slideAt v m p τ a‖ ≤ ε := by
  by_cases ha : a = m
  · subst ha
    rw [slideAt_self, slideAt_self]
    have e : (1 - τ) • v' a + τ • p' - ((1 - τ) • v a + τ • p) =
        (1 - τ) • (v' a - v a) + τ • (p' - p) := by
      simp only [smul_sub]
      abel
    rw [e]
    calc ‖(1 - τ) • (v' a - v a) + τ • (p' - p)‖
        ≤ ‖(1 - τ) • (v' a - v a)‖ + ‖τ • (p' - p)‖ := norm_add_le _ _
      _ = (1 - τ) * ‖v' a - v a‖ + τ * ‖p' - p‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hτ.2]),
            Real.norm_of_nonneg hτ.1]
      _ ≤ (1 - τ) * ε + τ * ε := by
          gcongr
          · linarith [hτ.2]
          · exact hv a
          · exact hτ.1
      _ = ε := by ring
  · rw [slideAt_of_ne _ ha, slideAt_of_ne _ ha]
    exact hv a

/-- The configurations met by a slide form the segment between its two ends. -/
theorem image_slideAt [DecidableEq ι] (v : ι → E) (m : ι) (p : E) :
    slideAt v m p '' Icc (0 : ℝ) 1 = segment ℝ v (Function.update v m p) := by
  rw [segment_eq_image]
  refine image_congr' fun τ => ?_
  funext a
  by_cases ha : a = m
  · subst ha
    simp [slideAt]
  · simp [slideAt, ha, ← add_smul]

/-- The configurations of a slide lie in a set exactly when the segment between its two ends
does. -/
theorem segment_update_subset_iff [DecidableEq ι] {U : Set (ι → E)} {v : ι → E} {m : ι} {p : E} :
    segment ℝ v (Function.update v m p) ⊆ U ↔ ∀ τ ∈ Icc (0 : ℝ) 1, slideAt v m p τ ∈ U := by
  rw [← image_slideAt, image_subset_iff]
  rfl

omit [NormedSpace ℝ E] in
/-- Around a point of an open set of configurations there is a closed ball inside the set. -/
theorem exists_forall_norm_sub_le_mem [Finite ι] {U : Set (ι → E)} (hU : IsOpen U) {v : ι → E}
    (hv : v ∈ U) : ∃ ρ > 0, ∀ w : ι → E, (∀ a, ‖w a - v a‖ ≤ ρ) → w ∈ U := by
  have := Fintype.ofFinite ι
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.1 hU v hv
  refine ⟨ρ₀ / 2, by positivity, fun w hw => hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hρ₀]
  intro a
  rw [dist_eq_norm]
  linarith [hw a]

/-- **Margin of a slide.**  A slide through configurations of an open set stays a slide through
configurations of this set when its initial configuration and its target are moved a little. -/
theorem exists_margin [Finite ι] [DecidableEq ι] {V : Set (ι → E)} (hV : IsOpen V)
    {v : ι → E} {m : ι} {p : E} (h : ∀ τ ∈ Icc (0 : ℝ) 1, slideAt v m p τ ∈ V) :
    ∃ ε > 0, ∀ (v' : ι → E) (p' : E), (∀ a, ‖v' a - v a‖ < ε) → ‖p' - p‖ < ε →
      ∀ τ ∈ Icc (0 : ℝ) 1, slideAt v' m p' τ ∈ V := by
  have := Fintype.ofFinite ι
  have hK : IsCompact ((fun τ : ℝ => slideAt v m p τ) '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image (continuous_slideAt_pi v m p)
  obtain ⟨δ, hδ, hδsub⟩ := hK.exists_thickening_subset_open hV (image_subset_iff.2 h)
  refine ⟨δ / 2, by positivity, fun v' p' hv' hp' τ hτ => hδsub ?_⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨slideAt v m p τ, mem_image_of_mem _ hτ, ?_⟩
  rw [dist_pi_lt_iff hδ]
  intro a
  rw [dist_eq_norm]
  have := norm_slideAt_sub_le (m := m) (fun a => (hv' a).le) hp'.le hτ a
  linarith

/-- A chain of steps `R` inside the set `U`: every step runs along a segment that lies in `U`. -/
def ChainWithin (R : (ι → E) → (ι → E) → Prop) (U : Set (ι → E)) (v w : ι → E) : Prop :=
  Relation.ReflTransGen (fun x y => R x y ∧ segment ℝ x y ⊆ U) v w

/-- Chains of steps inside a set can be concatenated. -/
theorem ChainWithin.trans {R : (ι → E) → (ι → E) → Prop} {U : Set (ι → E)} {u v w : ι → E}
    (h : ChainWithin R U u v) (h' : ChainWithin R U v w) : ChainWithin R U u w :=
  Relation.ReflTransGen.trans h h'

/-- Chains of symmetric steps inside a set can be reversed. -/
theorem ChainWithin.symm {R : (ι → E) → (ι → E) → Prop} {U : Set (ι → E)}
    (hR : ∀ {x y}, R x y → R y x) {v w : ι → E} (h : ChainWithin R U v w) :
    ChainWithin R U w v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact Relation.ReflTransGen.head ⟨hR hbc.1, by rw [segment_symm]; exact hbc.2⟩ ih

/-- Two configurations of a ball are joined by steps inside the ball, if moving one vertex is
such a step: move the vertices one after the other along straight segments. -/
theorem chainWithin_of_ball [Finite ι] [DecidableEq ι] {R : (ι → E) → (ι → E) → Prop}
    {U : Set (ι → E)} {c : ι → E} {ε : ℝ}
    (hU : ∀ v : ι → E, (∀ a, ‖v a - c a‖ ≤ ε) → v ∈ U)
    (hR : ∀ (v : ι → E) (m : ι) (p : E),
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ a, ‖slideAt v m p τ a - c a‖ ≤ ε) →
      R v (Function.update v m p))
    {v w : ι → E} (hv : ∀ a, ‖v a - c a‖ ≤ ε) (hw : ∀ a, ‖w a - c a‖ ≤ ε) :
    ChainWithin R U v w := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ S : Finset ι, ChainWithin R U v (fun a => if a ∈ S then w a else v a) ∧
      ∀ a, ‖(if a ∈ S then w a else v a) - c a‖ ≤ ε := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, if_false]
      exact ⟨Relation.ReflTransGen.refl, hv⟩
    | insert a S ha ih =>
      have hin : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ b,
          ‖slideAt (fun a => if a ∈ S then w a else v a) a (w a) τ b - c b‖ ≤ ε := by
        intro τ hτ b
        have h0 := norm_slideAt_sub_le (v := c) (v' := fun a => if a ∈ S then w a else v a)
          (m := a) (p := c a) (p' := w a) ih.2 (hw a) hτ b
        have h1 : slideAt c a (c a) τ = c := by
          unfold slideAt
          rw [← add_smul, sub_add_cancel, one_smul, Function.update_eq_self]
        rwa [h1] at h0
      have hupd : (fun b => if b ∈ insert a S then w b else v b) =
          Function.update (fun a => if a ∈ S then w a else v a) a (w a) := by
        funext b
        by_cases hb : b = a
        · subst hb
          simp
        · simp [Finset.mem_insert, hb]
      refine ⟨Relation.ReflTransGen.tail ih.1 ⟨hupd ▸ hR _ a (w a) hin, ?_⟩, ?_⟩
      · rw [hupd, segment_update_subset_iff]
        exact fun τ hτ => hU _ (hin τ hτ)
      · intro b
        have := hin 1 (right_mem_Icc.2 zero_le_one) b
        rwa [slideAt_one, ← hupd] at this
  have h := (key Finset.univ).1
  simpa using h

/-- If every configuration whose vertices lie within `ε` of those of `c` is embedded with a
projection free of incidences and lies in `U`, any two such configurations are joined inside `U`
by a chain of nice slides without exceptional times. -/
theorem niceChain_of_ball [Finite ι] [DecidableEq ι] {π : E →L[ℝ] P} {next : ι → ι}
    {U : Set (ι → E)} {c : ι → E} {ε : ℝ} (hball : ∀ v : ι → E, (∀ a, ‖v a - c a‖ ≤ ε) →
      IsEmbedded next v ∧ IncidenceFree next fun a => π (v a))
    (hU : ∀ v : ι → E, (∀ a, ‖v a - c a‖ ≤ ε) → v ∈ U)
    {v w : ι → E} (hv : ∀ a, ‖v a - c a‖ ≤ ε) (hw : ∀ a, ‖w a - c a‖ ≤ ε) :
    ChainWithin (NiceSlide π next) U v w :=
  chainWithin_of_ball hU (fun _ m p hin => ⟨m, p, rfl, fun τ hτ => (hball _ (hin τ hτ)).1,
    ∅, fun τ hτ _ => (hball _ (hin τ hτ)).2, fun τ hτ => absurd hτ (Finset.notMem_empty τ)⟩) hv hw

/-- The two ends of a continuous path of embedded configurations in an open set are joined by a
chain of slides inside this set. -/
theorem slideChain_within_of_path [Finite ι] [DecidableEq ι] {next : ι → ι}
    (hnext : Function.Injective next) {U : Set (ι → E)} (hU : IsOpen U) {γ : ℝ → ι → E}
    (hγ : ContinuousOn γ (Icc 0 1))
    (hin : ∀ u ∈ Icc (0 : ℝ) 1, IsEmbedded next (γ u) ∧ γ u ∈ U) :
    ChainWithin (Slide next) U (γ 0) (γ 1) := by
  have := Fintype.ofFinite ι
  refine isPreconnected_Icc.induction₂ (fun u u' => ChainWithin (Slide next) U (γ u) (γ u'))
    ?_ (fun _ _ _ _ _ _ hxy hyz => hxy.trans hyz) (fun _ _ _ _ hxy => hxy.symm fun h => h.symm)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  intro u hu
  obtain ⟨ε, hε, hball⟩ := exists_forall_norm_sub_le_mem
    ((isOpen_setOf_isEmbedded hnext).inter hU) (show γ u ∈ _ ∩ U from hin u hu)
  have : ∀ᶠ u' in nhdsWithin u (Icc 0 1), γ u' ∈ Metric.ball (γ u) ε :=
    hγ u hu (Metric.ball_mem_nhds _ hε)
  filter_upwards [this] with u' hu'
  rw [Metric.mem_ball, dist_pi_lt_iff hε] at hu'
  refine chainWithin_of_ball (c := γ u) (fun x hx => (hball x hx).2)
    (fun x m p hx => ⟨m, p, rfl, fun τ hτ => (hball _ (hx τ hτ)).1⟩)
    (fun a => by simp [hε.le]) fun a => ?_
  rw [← dist_eq_norm]
  exact (hu' a).le

end Chains

/-- Around an embedded configuration with a projection free of incidences there is a ball of
such configurations. -/
theorem exists_regular_ball [Finite ι] (π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)) {next : ι → ι}
    (hinj : Function.Injective next) {v : ι → E} (hev : IsEmbedded next v)
    (hv : IncidenceFree next fun a => π (v a)) :
    ∃ ρ > 0, ∀ w : ι → E, (∀ a, ‖w a - v a‖ ≤ ρ) →
      IsEmbedded next w ∧ IncidenceFree next fun a => π (w a) := by
  have hcont : Continuous fun (w : ι → E) (a : ι) => π (w a) :=
    continuous_pi fun a => π.continuous.comp (continuous_apply a)
  have hU : IsOpen ({w : ι → E | IsEmbedded next w} ∩
      (fun (w : ι → E) (a : ι) => π (w a)) ⁻¹' {x | IncidenceFree next x}) :=
    (isOpen_setOf_isEmbedded hinj).inter ((isOpen_setOf_incidenceFree next).preimage hcont)
  exact exists_forall_norm_sub_le_mem hU ⟨hev, hv⟩

/-- The projection of a slide is the slide of the projection. -/
theorem map_slideAt_eq_update [DecidableEq ι] (π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)) (v : ι → E) (m : ι)
    (q : E) (τ : ℝ) :
    (fun a => π (slideAt v m q τ a)) =
      Function.update (fun a => π (v a)) m ((1 - τ) • π (v m) + τ • π q) := by
  funext a
  by_cases ha : a = m
  · subst ha
    rw [slideAt_self, Function.update_self, map_add, map_smul, map_smul]
  · rw [slideAt_of_ne _ ha, Function.update_of_ne ha]

/-- The projection of the initial configuration of a nice slide has no incidences. -/
theorem NiceSlide.incidenceFree_left [DecidableEq ι] {π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {next : ι → ι} {v w : ι → E} (h : NiceSlide π next v w) :
    IncidenceFree next fun a => π (v a) := by
  obtain ⟨m, p, -, -, T, hT, hT'⟩ := h
  have h0 := hT 0 (left_mem_Icc.2 zero_le_one) fun h' => lt_irrefl _ (hT' 0 h').1.1
  rwa [slideAt_zero] at h0

/-- The projection of the final configuration of a nice slide has no incidences. -/
theorem NiceSlide.incidenceFree_right [DecidableEq ι] {π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {next : ι → ι} {v w : ι → E} (h : NiceSlide π next v w) :
    IncidenceFree next fun a => π (w a) := by
  obtain ⟨m, p, rfl, -, T, hT, hT'⟩ := h
  have h1 := hT 1 (right_mem_Icc.2 zero_le_one) fun h' => lt_irrefl _ (hT' 1 h').1.2
  rwa [slideAt_one] at h1

/-- **Pivots in general position.**  Inside a ball of embedded configurations with projections
free of incidences, the two neighbours of a vertex `m` can be moved so that each of them is not
collinear with two different far points. -/
theorem exists_pivots [Finite ι] [DecidableEq ι] {π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hπ : Function.Surjective π) {next : ι → ι} (hinj : Function.Injective next) {v : ι → E}
    {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ∀ v' : ι → E, (∀ a, ‖v' a - v a‖ ≤ ρ) →
      IsEmbedded next v' ∧ IncidenceFree next fun a => π (v' a))
    {m u : ι} (hu : next u = m) :
    ∃ v₂ : ι → E, (∀ a, ‖v₂ a - v a‖ ≤ ρ) ∧
      ∀ k, next k = m ∨ next m = k → ∀ p q, FarPoint next (fun a => π (v₂ a)) m k p →
        FarPoint next (fun a => π (v₂ a)) m k q → p ≠ q → ¬ OnLine p q (π (v₂ k)) := by
  have hv := hball v fun a => by simp [hρ.le]
  have h1 := hv.1.next_ne
  have h2 := hv.1.next_next_ne
  have huw : u ≠ next m := fun h => h2 u (by rw [hu]; exact h.symm)
  -- the first neighbour
  have hfin := hv.2.finite_fixedPoint hinj h1 h2 m
  have hfinu : {p | FarPoint next (fun a => π (v a)) m u p}.Finite :=
    hfin.subset fun p hp => FarPoint.fixedPoint hp
  obtain ⟨pu, hpu, hpu'⟩ := exists_near_forall_not_onLine hπ hfinu (v u) hρ
  have hball₁ : ∀ a, ‖Function.update v u pu a - v a‖ ≤ ρ := by
    intro a
    by_cases ha : a = u
    · subst ha
      rw [Function.update_self]
      exact hpu.le
    · rw [Function.update_of_ne ha, sub_self, norm_zero]
      exact hρ.le
  have hv₁ := hball _ hball₁
  have hx₁ : (fun a => π (Function.update v u pu a)) =
      Function.update (fun a => π (v a)) u (π pu) := by
    funext a
    by_cases ha : a = u
    · subst ha
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne ha, Function.update_of_ne ha]
  have hNu : ∀ p q, FarPoint next (fun a => π (Function.update v u pu a)) m u p →
      FarPoint next (fun a => π (Function.update v u pu a)) m u q → p ≠ q →
      ¬ OnLine p q (π (Function.update v u pu u)) := by
    intro p q fp fq hpq
    rw [Function.update_self]
    have hc : ∀ a, a ≠ m → a ≠ u → π (v a) = π (Function.update v u pu a) :=
      fun a _ ha => by rw [Function.update_of_ne ha]
    exact hpu' p (fp.congr hc) q (fq.congr hc) hpq
  -- the second neighbour
  have hfin₁ := hv₁.2.finite_fixedPoint hinj h1 h2 m
  have hfinw := finite_pivotPoint (w := next m) h1 h2 hv₁.2 hfin₁ hNu
  obtain ⟨pw, hpw, hpw'⟩ := exists_near_forall_not_onLine hπ hfinw (v (next m)) hρ
  have hball₂ : ∀ a, ‖Function.update (Function.update v u pu) (next m) pw a - v a‖ ≤ ρ := by
    intro a
    by_cases ha : a = next m
    · subst ha
      rw [Function.update_self]
      exact hpw.le
    · rw [Function.update_of_ne ha]
      exact hball₁ a
  have hx₂ : (fun a => π (Function.update (Function.update v u pu) (next m) pw a)) =
      Function.update (fun a => π (Function.update v u pu a)) (next m) (π pw) := by
    funext a
    by_cases ha : a = next m
    · subst ha
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne ha, Function.update_of_ne ha]
  refine ⟨_, hball₂, ?_⟩
  have key := anchors_update hinj h1 h2 hv₁.2 hu rfl hNu (z := π pw)
    (fun p q hp hq hpq => hpw' p hp q hq hpq)
  intro k hk p q fp fq hpq
  rw [hx₂] at fp fq
  have := key k hk p q fp fq hpq
  rwa [← hx₂] at this

/-- **A slide with a target in general position is nice.**  Let the configuration `v` be embedded
with a projection free of incidences, let the two neighbours of the vertex `m` be not collinear
with two different far points, and let the projection of the target `q` lie on no line through
two different points that the target has to avoid.  If the slide of `m` to `q` runs through
embedded configurations, it is a nice slide. -/
theorem niceSlide_of_target [Finite ι] [DecidableEq ι] {π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {next : ι → ι} (hinj : Function.Injective next) {v : ι → E} {m u : ι} (hu : next u = m)
    {q : E} (hemb : ∀ τ ∈ Icc (0 : ℝ) 1, IsEmbedded next (slideAt v m q τ))
    (hx : IncidenceFree next fun a => π (v a))
    (hanchor : ∀ k, next k = m ∨ next m = k → ∀ p p', FarPoint next (fun a => π (v a)) m k p →
      FarPoint next (fun a => π (v a)) m k p' → p ≠ p' → ¬ OnLine p p' (π (v k)))
    (hq : ∀ p p', TargetPoint next (fun a => π (v a)) m p →
      TargetPoint next (fun a => π (v a)) m p' → p ≠ p' → ¬ OnLine p p' (π q)) :
    NiceSlide π next v (Function.update v m q) := by
  have hev : IsEmbedded next v := by
    have := hemb 0 (left_mem_Icc.2 zero_le_one)
    rwa [slideAt_zero] at this
  obtain ⟨T, hT, hT'⟩ := exists_finset_events hinj hev.next_ne hev.next_next_ne hx hu hanchor hq
  refine ⟨m, q, rfl, hemb, T, fun τ hτ hτT => ?_, fun τ hτT => ?_⟩
  · rw [map_slideAt_eq_update]
    exact hT τ hτ hτT
  · rw [map_slideAt_eq_update]
    exact hT' τ hτT

/-- **Shadowing one slide.**  Given a slide through embedded configurations of an open set `U`
and a tolerance `δ₁`, every embedded configuration with a projection free of incidences that is
close enough to the initial configuration of the slide is joined inside `U` by a chain of nice
slides to such a configuration within `δ₁` of the final configuration of the slide. -/
theorem exists_niceChain_near_slide [Finite ι] [DecidableEq ι]
    {π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hπ : Function.Surjective π) {next : ι → ι}
    (hinj : Function.Injective next) {U : Set (ι → E)} (hU : IsOpen U) {v : ι → E} {m : ι} {q : E}
    (hemb : ∀ τ ∈ Icc (0 : ℝ) 1, IsEmbedded next (slideAt v m q τ))
    (hin : ∀ τ ∈ Icc (0 : ℝ) 1, slideAt v m q τ ∈ U) {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    ∃ δ > 0, ∀ v' : ι → E, IsEmbedded next v' → IncidenceFree next (fun a => π (v' a)) →
      (∀ a, ‖v' a - v a‖ < δ) →
      ∃ v'' : ι → E, IsEmbedded next v'' ∧ IncidenceFree next (fun a => π (v'' a)) ∧
        (∀ a, ‖v'' a - Function.update v m q a‖ < δ₁) ∧
        ChainWithin (NiceSlide π next) U v' v'' := by
  obtain ⟨ε, hε, hmargin⟩ := exists_margin ((isOpen_setOf_isEmbedded hinj).inter hU)
    fun τ hτ => show slideAt v m q τ ∈ _ ∩ U from ⟨hemb τ hτ, hin τ hτ⟩
  have hμ : 0 < min δ₁ ε := lt_min hδ₁ hε
  refine ⟨min δ₁ ε / 2, by positivity, fun v' hev' hv' hclose => ?_⟩
  have hv'U : v' ∈ U := by
    have h := (hmargin v' q (fun a => (hclose a).trans_le (by linarith [min_le_right δ₁ ε]))
      (by simpa using hε) 0 (left_mem_Icc.2 zero_le_one)).2
    rwa [slideAt_zero] at h
  obtain ⟨u, hu⟩ := Finite.injective_iff_surjective.1 hinj m
  obtain ⟨ρ₀, hρ₀, hball₀⟩ := exists_regular_ball π hinj hev' hv'
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := exists_forall_norm_sub_le_mem hU hv'U
  have hρ : 0 < min (min ρ₀ ρ₁) (min δ₁ ε / 4) := lt_min (lt_min hρ₀ hρ₁) (by positivity)
  have hball : ∀ w : ι → E, (∀ a, ‖w a - v' a‖ ≤ min (min ρ₀ ρ₁) (min δ₁ ε / 4)) →
      IsEmbedded next w ∧ IncidenceFree next fun a => π (w a) :=
    fun w hw => hball₀ w fun a => (hw a).trans ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨v₂, hv₂ball, hanchor⟩ := exists_pivots hπ hinj hρ hball hu
  have hchain : ChainWithin (NiceSlide π next) U v' v₂ :=
    niceChain_of_ball hball
      (fun w hw => hball₁ w fun a => (hw a).trans ((min_le_left _ _).trans (min_le_right _ _)))
      (fun a => by simp [hρ.le]) hv₂ball
  have hv₂ := hball v₂ hv₂ball
  have hv₂close : ∀ a, ‖v₂ a - v a‖ < min δ₁ ε := by
    intro a
    have e : v₂ a - v a = (v₂ a - v' a) + (v' a - v a) := by abel
    rw [e]
    have h1 := hv₂ball a
    have h2 := hclose a
    have h3 : min (min ρ₀ ρ₁) (min δ₁ ε / 4) ≤ min δ₁ ε / 4 := min_le_right _ _
    calc ‖v₂ a - v' a + (v' a - v a)‖ ≤ ‖v₂ a - v' a‖ + ‖v' a - v a‖ := norm_add_le _ _
      _ < min δ₁ ε := by linarith
  have hfinT := finite_targetPoint
    (hv₂.2.finite_fixedPoint hinj hv₂.1.next_ne hv₂.1.next_next_ne m)
  obtain ⟨q', hq', hq''⟩ := exists_near_forall_not_onLine hπ hfinT q hμ
  have hemb' := hmargin v₂ q' (fun a => (hv₂close a).trans_le (min_le_right _ _))
    (hq'.trans_le (min_le_right _ _))
  have hslide : NiceSlide π next v₂ (Function.update v₂ m q') :=
    niceSlide_of_target hinj hu (fun τ hτ => (hemb' τ hτ).1) hv₂.2 hanchor
      fun p p' hp hp' hpp => hq'' p hp p' hp' hpp
  refine ⟨Function.update v₂ m q', ?_, hslide.incidenceFree_right, ?_,
    Relation.ReflTransGen.tail hchain
      ⟨hslide, segment_update_subset_iff.2 fun τ hτ => (hemb' τ hτ).2⟩⟩
  · have := (hemb' 1 (right_mem_Icc.2 zero_le_one)).1
    rwa [slideAt_one] at this
  · intro a
    by_cases ha : a = m
    · subst ha
      rw [Function.update_self, Function.update_self]
      exact hq'.trans_le (min_le_left _ _)
    · rw [Function.update_of_ne ha, Function.update_of_ne ha]
      exact (hv₂close a).trans_le (min_le_left _ _)

/-- **Genericity of slides inside an open set.**  Let `v` and `w` be polygonal configurations
in an open set `U` whose projections to the plane have no incidences, `v` being embedded.  If they
are joined by a chain of slides inside `U`, they are joined by a chain of nice slides inside
`U`. -/
theorem niceChain_within_of_slideChain [Finite ι] [DecidableEq ι]
    {π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hπ : Function.Surjective π) {next : ι → ι}
    (hinj : Function.Injective next) {U : Set (ι → E)} (hU : IsOpen U) {v w : ι → E}
    (hev : IsEmbedded next v) (hvU : v ∈ U)
    (hv : IncidenceFree next fun a => π (v a)) (hw : IncidenceFree next fun a => π (w a))
    (h : ChainWithin (Slide next) U v w) : ChainWithin (NiceSlide π next) U v w := by
  have key : IsEmbedded next v → v ∈ U → ∃ δ > 0, ∀ v' : ι → E, IsEmbedded next v' →
      IncidenceFree next (fun a => π (v' a)) → (∀ a, ‖v' a - v a‖ < δ) →
      ChainWithin (NiceSlide π next) U v' w := by
    refine Relation.ReflTransGen.head_induction_on
      (motive := fun v _ => IsEmbedded next v → v ∈ U → ∃ δ > 0, ∀ v' : ι → E,
        IsEmbedded next v' → IncidenceFree next (fun a => π (v' a)) →
        (∀ a, ‖v' a - v a‖ < δ) → ChainWithin (NiceSlide π next) U v' w) h ?_ ?_
    · intro hew hwU
      obtain ⟨ρ₀, hρ₀, hball₀⟩ := exists_regular_ball π hinj hew hw
      obtain ⟨ρ₁, hρ₁, hball₁⟩ := exists_forall_norm_sub_le_mem hU hwU
      exact ⟨min ρ₀ ρ₁, lt_min hρ₀ hρ₁, fun v' _ _ hclose =>
        niceChain_of_ball (fun x hx => hball₀ x fun a => (hx a).trans (min_le_left _ _))
          (fun x hx => hball₁ x fun a => (hx a).trans (min_le_right _ _))
          (fun a => (hclose a).le) fun a => by simp [hρ₀.le, hρ₁.le]⟩
    · intro a c hac _ ih hea _
      obtain ⟨⟨m, q, rfl, hemb⟩, hseg⟩ := hac
      have hec : IsEmbedded next (Function.update a m q) := by
        have := hemb 1 (right_mem_Icc.2 zero_le_one)
        simpa using this
      obtain ⟨δ₁, hδ₁, ih'⟩ := ih hec (hseg (right_mem_segment ℝ _ _))
      have hemb' : ∀ τ ∈ Icc (0 : ℝ) 1, IsEmbedded next (slideAt a m q τ) := hemb
      obtain ⟨δ, hδ, hstep⟩ := exists_niceChain_near_slide hπ hinj hU hemb'
        (segment_update_subset_iff.1 hseg) hδ₁
      refine ⟨δ, hδ, fun v' hev' hv' hclose => ?_⟩
      obtain ⟨v'', hev'', hv'', hclose'', hchain⟩ := hstep v' hev' hv' hclose
      exact hchain.trans (ih' v'' hev'' hv'' hclose'')
  obtain ⟨δ, hδ, hkey⟩ := key hev hvU
  exact hkey v hev hv fun a => by simp [hδ]

end Reidemeister
