import Canon.Other.Proofs.Lemmas.Analysis.PartialDeriv
import Canon.Other.Proofs.Lemmas.Analysis.TransversalMeeting
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Labels
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Moving links and their crossings

A smooth family of links is given by the plane part and the height of each component. Near a
time at which listed crossings are transversal they move continuously, and if nothing else
happens nearby they are all the crossings.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

/-- A smooth family of links over the times in `[0, 1]`, each component split into its projection
and its height, as functions of time and parameter. -/
structure CurveFamily where
  /-- The number of components. -/
  numComponents : ℕ
  /-- The projection of each component. -/
  plane : Fin numComponents → ℝ × ℝ → ℝ × ℝ
  /-- The height of each component. -/
  height : Fin numComponents → ℝ × ℝ → ℝ
  contDiff_plane : ∀ i, ContDiff ℝ ∞ (plane i)
  contDiff_height : ∀ i, ContDiff ℝ ∞ (height i)
  periodic_plane : ∀ i τ t, plane i (τ, t + 1) = plane i (τ, t)
  periodic_height : ∀ i τ t, height i (τ, t + 1) = height i (τ, t)
  injective : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i j s t, plane i (τ, s) = plane j (τ, t) →
    height i (τ, s) = height j (τ, t) → i = j ∧ ∃ k : ℤ, t = s + k
  immersed : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i t,
    partialParam (plane i) (τ, t) ≠ 0 ∨ partialParam (height i) (τ, t) ≠ 0

namespace CurveFamily

variable (F : CurveFamily)

lemma plane_add_int (i : Fin F.numComponents) (τ t : ℝ) (k : ℤ) :
    F.plane i (τ, t + k) = F.plane i (τ, t) := by
  simpa using Function.Periodic.int_mul (f := fun u => F.plane i (τ, u))
    (F.periodic_plane i τ) k t

lemma height_add_int (i : Fin F.numComponents) (τ t : ℝ) (k : ℤ) :
    F.height i (τ, t + k) = F.height i (τ, t) := by
  simpa using Function.Periodic.int_mul (f := fun u => F.height i (τ, u))
    (F.periodic_height i τ) k t

lemma fderiv_eq_of_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E}
    {v : ℝ × ℝ} (h : ∀ q, f (q + v) = f q) (q : ℝ × ℝ) : fderiv ℝ f (q + v) = fderiv ℝ f q := by
  rw [← fderiv_comp_add_right, funext h]

lemma partialParam_add_int (i : Fin F.numComponents) (τ t : ℝ) (k : ℤ) :
    partialParam (F.plane i) (τ, t + k) = partialParam (F.plane i) (τ, t) := by
  have h := fderiv_eq_of_translate (f := F.plane i) (v := (0, (k : ℝ)))
    (fun q => by
      rw [show q + (0, (k : ℝ)) = (q.1, q.2 + k) by ext <;> simp]
      exact F.plane_add_int i q.1 q.2 k) (τ, t)
  simp only [Prod.mk_add_mk, add_zero] at h
  rw [partialParam, h]
  rfl

variable {F}

lemma plane_eq_of_sameParam {p q : Fin F.numComponents × ℝ} (h : SameParam p q) (τ : ℝ) :
    F.plane q.1 (τ, q.2) = F.plane p.1 (τ, p.2) := by
  obtain ⟨h₁, k, hk⟩ := h
  rw [← h₁, hk, plane_add_int]

lemma height_eq_of_sameParam {p q : Fin F.numComponents × ℝ} (h : SameParam p q) (τ : ℝ) :
    F.height q.1 (τ, q.2) = F.height p.1 (τ, p.2) := by
  obtain ⟨h₁, k, hk⟩ := h
  rw [← h₁, hk, height_add_int]

lemma partialParam_eq_of_sameParam {p q : Fin F.numComponents × ℝ} (h : SameParam p q) (τ : ℝ) :
    partialParam (F.plane q.1) (τ, q.2) = partialParam (F.plane p.1) (τ, p.2) := by
  obtain ⟨h₁, k, hk⟩ := h
  rw [← h₁, hk, partialParam_add_int]

variable (F)

/-- Two distinct parameters lie over one point of the plane at time `τ`. -/
def IsMeeting (τ : ℝ) (p q : Fin F.numComponents × ℝ) : Prop :=
  F.plane p.1 (τ, p.2) = F.plane q.1 (τ, q.2) ∧ ¬ SameParam p q

/-- The cross product of the velocities of two projected parameters at time `τ`. -/
def cross (τ : ℝ) (p q : Fin F.numComponents × ℝ) : ℝ :=
  Link.planeCross (partialParam (F.plane p.1) (τ, p.2)) (partialParam (F.plane q.1) (τ, q.2))

lemma hasDerivAt_plane (i : Fin F.numComponents) (τ t : ℝ) :
    HasDerivAt (fun s => F.plane i (τ, s)) (partialParam (F.plane i) (τ, t)) t :=
  hasDerivAt_param ((F.contDiff_plane i).differentiable (by simp) _)

/-- The link at a time in `[0, 1]`. -/
def link {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : Link where
  numComponents := F.numComponents
  curve i t := !₂[(F.plane i (τ, t)).1, (F.plane i (τ, t)).2, F.height i (τ, t)]
  smooth i := by
    have hc : ContDiff ℝ ∞ fun t : ℝ => (τ, t) := contDiff_const.prodMk contDiff_id
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    · simpa [Function.comp_def] using ((F.contDiff_plane i).comp hc).fst
    · simpa [Function.comp_def] using ((F.contDiff_plane i).comp hc).snd
    · simpa [Function.comp_def] using (F.contDiff_height i).comp hc
  periodic i t := by simp [F.periodic_plane, F.periodic_height]
  deriv_ne_zero i t h0 := by
    have hc : ContDiff ℝ ∞ fun t : ℝ => (τ, t) := contDiff_const.prodMk contDiff_id
    have hdiff : DifferentiableAt ℝ
        (fun t => !₂[(F.plane i (τ, t)).1, (F.plane i (τ, t)).2, F.height i (τ, t)]) t := by
      refine (contDiff_euclidean.2 fun j => ?_ : ContDiff ℝ 1 _).differentiable one_ne_zero t
      fin_cases j
      · simpa [Function.comp_def] using (((F.contDiff_plane i).comp hc).fst).of_le
          (show (1 : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
      · simpa [Function.comp_def] using (((F.contDiff_plane i).comp hc).snd).of_le
          (show (1 : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
      · simpa [Function.comp_def] using ((F.contDiff_height i).comp hc).of_le
          (show (1 : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
    have hd : ∀ j : Fin 3, HasDerivAt
        (fun t => !₂[(F.plane i (τ, t)).1, (F.plane i (τ, t)).2, F.height i (τ, t)] j) 0 t :=
      fun j => by
        have := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
        rw [h0, map_zero] at this
        exact this
    have hp := F.hasDerivAt_plane i τ t
    rcases F.immersed τ hτ i t with h | h
    · refine h (Prod.ext ?_ ?_)
      · have h₁ : HasDerivAt (fun t => (F.plane i (τ, t)).1) (partialParam (F.plane i) (τ, t)).1 t :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hp
        simpa using h₁.unique (by simpa using hd 0)
      · have h₁ : HasDerivAt (fun t => (F.plane i (τ, t)).2) (partialParam (F.plane i) (τ, t)).2 t :=
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hp
        simpa using h₁.unique (by simpa using hd 1)
    · exact h ((hasDerivAt_param ((F.contDiff_height i).differentiable (by simp) _)).unique
        (by simpa using hd 2))
  eq_imp i j s t h := F.injective τ hτ i j s t
    (Prod.ext (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h)
      (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h))
    (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h)

variable {F} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)

lemma link_shadow (i : Fin F.numComponents) :
    (F.link hτ).shadow i = fun t => F.plane i (τ, t) := by
  funext t
  simp [Link.shadow, link]

lemma link_height (i : Fin F.numComponents) (t : ℝ) :
    (F.link hτ).curve i t 2 = F.height i (τ, t) := by simp [link]

lemma deriv_link_shadow (i : Fin F.numComponents) (t : ℝ) :
    deriv ((F.link hτ).shadow i) t = partialParam (F.plane i) (τ, t) := by
  rw [link_shadow]
  exact (F.hasDerivAt_plane i τ t).deriv

lemma link_shadow_eq_iff (p q : Fin F.numComponents × ℝ) :
    (F.link hτ).shadow p.1 p.2 = (F.link hτ).shadow q.1 q.2 ↔
      F.plane p.1 (τ, p.2) = F.plane q.1 (τ, q.2) := by
  rw [link_shadow, link_shadow]

lemma link_height_lt_iff (p q : Fin F.numComponents × ℝ) :
    (F.link hτ).curve p.1 p.2 2 < (F.link hτ).curve q.1 q.2 2 ↔
      F.height p.1 (τ, p.2) < F.height q.1 (τ, q.2) := by
  rw [link_height, link_height]

lemma height_ne_of_isMeeting {p q : Fin F.numComponents × ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (h : F.IsMeeting τ p q) : F.height p.1 (τ, p.2) ≠ F.height q.1 (τ, q.2) := fun hz =>
  h.2 (F.injective τ hτ _ _ _ _ h.1 hz)

variable (F)

/-- The parameters `P τ` follow transversal crossings from time `τ₀`: they lie over one point,
depend differentiably on the time and are the only such parameters near those at `τ₀`. -/
structure IsTracking {C : Type*} (τ₀ : ℝ) (P : ℝ → C × Bool → Fin F.numComponents × ℝ) : Prop where
  comp : ∀ τ x, (P τ x).1 = (P τ₀ x).1
  differentiableAt : ∀ x, DifferentiableAt ℝ (fun τ => (P τ x).2) τ₀
  meet : ∀ c, ∀ᶠ τ in 𝓝 τ₀, F.plane (P τ (c, true)).1 (τ, (P τ (c, true)).2) =
    F.plane (P τ (c, false)).1 (τ, (P τ (c, false)).2)
  unique : ∀ c, ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (τ₀, (P τ₀ (c, true)).2, (P τ₀ (c, false)).2),
    F.plane (P τ₀ (c, true)).1 (z.1, z.2.1) = F.plane (P τ₀ (c, false)).1 (z.1, z.2.2) →
      z.2.1 = (P z.1 (c, true)).2 ∧ z.2.2 = (P z.1 (c, false)).2
  height_lt : ∀ c, F.height (P τ₀ (c, false)).1 (τ₀, (P τ₀ (c, false)).2) <
    F.height (P τ₀ (c, true)).1 (τ₀, (P τ₀ (c, true)).2)
  cross_ne : ∀ c, F.cross τ₀ (P τ₀ (c, true)) (P τ₀ (c, false)) ≠ 0

/-- Transversal crossings can be followed. -/
theorem exists_isTracking {C : Type*} (τ₀ : ℝ) (P₀ : C × Bool → Fin F.numComponents × ℝ)
    (heq : ∀ c, F.plane (P₀ (c, true)).1 (τ₀, (P₀ (c, true)).2) =
      F.plane (P₀ (c, false)).1 (τ₀, (P₀ (c, false)).2))
    (hlt : ∀ c, F.height (P₀ (c, false)).1 (τ₀, (P₀ (c, false)).2) <
      F.height (P₀ (c, true)).1 (τ₀, (P₀ (c, true)).2))
    (hne : ∀ c, F.cross τ₀ (P₀ (c, true)) (P₀ (c, false)) ≠ 0) :
    ∃ P, P τ₀ = P₀ ∧ F.IsTracking τ₀ P := by
  choose S T hS hT hSd hTd hmeet huniq using fun c =>
    exists_meeting_continuation (F.contDiff_plane (P₀ (c, true)).1)
      (F.contDiff_plane (P₀ (c, false)).1) (heq c) (hne c)
  let P : ℝ → C × Bool → Fin F.numComponents × ℝ := fun τ x =>
    ((P₀ x).1, if x.2 then S x.1 τ else T x.1 τ)
  have hP : P τ₀ = P₀ := funext fun ⟨c, b⟩ => by cases b <;> simp [P, hS, hT]
  refine ⟨P, hP, fun τ x => rfl, ?_, fun c => hmeet c, fun c => ?_, ?_, ?_⟩
  · rintro ⟨c, _ | _⟩
    exacts [hTd c, hSd c]
  · simp only [hP]
    exact huniq c
  · simpa only [hP] using hlt
  · simpa only [hP] using hne

variable {F} {C : Type*} {τ₀ : ℝ} {P : ℝ → C × Bool → Fin F.numComponents × ℝ}

lemma IsTracking.continuousAt (h : F.IsTracking τ₀ P) (x : C × Bool) :
    ContinuousAt (fun τ => (τ, (P τ x).2)) τ₀ :=
  continuousAt_id.prodMk (h.differentiableAt x).continuousAt

lemma IsTracking.continuousAt_comp {E : Type*} [TopologicalSpace E] (h : F.IsTracking τ₀ P)
    (f : Fin F.numComponents → ℝ × ℝ → E) (hf : ∀ i, Continuous (f i)) (x : C × Bool) :
    ContinuousAt (fun τ => f (P τ x).1 (τ, (P τ x).2)) τ₀ := by
  simp only [h.comp _ x]
  exact (hf _).continuousAt.comp (f := fun τ => (τ, (P τ x).2)) (h.continuousAt x)

/-- The followed crossings keep their heights apart and their signs. -/
theorem IsTracking.eventually_crossing [Finite C] (h : F.IsTracking τ₀ P) :
    ∀ᶠ τ in 𝓝 τ₀, ∀ c, F.plane (P τ (c, true)).1 (τ, (P τ (c, true)).2) =
        F.plane (P τ (c, false)).1 (τ, (P τ (c, false)).2) ∧
      F.height (P τ (c, false)).1 (τ, (P τ (c, false)).2) <
        F.height (P τ (c, true)).1 (τ, (P τ (c, true)).2) ∧
      0 < F.cross τ (P τ (c, true)) (P τ (c, false)) *
        F.cross τ₀ (P τ₀ (c, true)) (P τ₀ (c, false)) := by
  refine eventually_all.2 fun c => (h.meet c).and (Eventually.and ?_ ?_)
  · exact (h.continuousAt_comp F.height (fun i => (F.contDiff_height i).continuous) _).tendsto
      |>.eventually_lt (h.continuousAt_comp F.height (fun i => (F.contDiff_height i).continuous)
        _).tendsto (h.height_lt c)
  · have hv := fun x => h.continuousAt_comp (fun i => partialParam (F.plane i))
      (fun i => (contDiff_partialParam (F.contDiff_plane i)).continuous) x
    have hc : ContinuousAt (fun τ => F.cross τ (P τ (c, true)) (P τ (c, false)) *
        F.cross τ₀ (P τ₀ (c, true)) (P τ₀ (c, false))) τ₀ :=
      (((hv (c, true)).fst.mul (hv (c, false)).snd).sub
        ((hv (c, true)).snd.mul (hv (c, false)).fst)).mul continuousAt_const
    exact hc.eventually (lt_mem_nhds (mul_self_pos.2 (h.cross_ne c)))

/-- Followed parameters that are apart at `τ₀` stay apart and keep the whole part of their
difference. -/
theorem IsTracking.eventually_floor_eq [Finite C] (h : F.IsTracking τ₀ P) :
    ∀ᶠ τ in 𝓝 τ₀, ∀ x y, (¬ ∃ k : ℤ, (P τ₀ y).2 - (P τ₀ x).2 = k) →
      (¬ ∃ k : ℤ, (P τ y).2 - (P τ x).2 = k) ∧
        ⌊(P τ y).2 - (P τ x).2⌋ = ⌊(P τ₀ y).2 - (P τ₀ x).2⌋ := by
  refine eventually_all.2 fun x => eventually_all.2 fun y => ?_
  by_cases hk : ∃ k : ℤ, (P τ₀ y).2 - (P τ₀ x).2 = k
  · exact Eventually.of_forall fun τ hn => absurd hk hn
  · set a := (P τ₀ y).2 - (P τ₀ x).2 with ha
    have hlt : (⌊a⌋ : ℝ) < a := (Int.floor_le a).lt_of_ne fun e => hk ⟨⌊a⌋, e.symm⟩
    have hc : ContinuousAt (fun τ => (P τ y).2 - (P τ x).2) τ₀ :=
      (h.differentiableAt y).continuousAt.sub (h.differentiableAt x).continuousAt
    filter_upwards [hc.eventually (Ioo_mem_nhds hlt (Int.lt_floor_add_one a))] with τ hτ _
    refine ⟨fun ⟨m, hm⟩ => ?_, Int.floor_eq_iff.2 ⟨hτ.1.le, hτ.2⟩⟩
    rw [hm] at hτ
    have h₁ : ⌊a⌋ < m := by exact_mod_cast hτ.1
    have h₂ : m < ⌊a⌋ + 1 := by exact_mod_cast hτ.2
    omega

/-- Near a parameter where the projection is immersed, it is injective at nearby times. -/
theorem eventually_eq_of_plane_eq (i : Fin F.numComponents) (s : ℝ) (k : ℤ)
    (h : partialParam (F.plane i) (τ₀, s) ≠ 0) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (τ₀, s, s + k),
      F.plane i (z.1, z.2.1) = F.plane i (z.1, z.2.2) → z.2.2 = z.2.1 + k := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ × ℝ →L[ℝ] ℝ, L (partialParam (F.plane i) (τ₀, s)) ≠ 0 := by
    by_cases h1 : (partialParam (F.plane i) (τ₀, s)).1 = 0
    · exact ⟨.snd ℝ ℝ ℝ, fun h2 => h (Prod.ext h1 h2)⟩
    · exact ⟨.fst ℝ ℝ ℝ, h1⟩
  have hc : Continuous fun q => L (partialParam (F.plane i) q) :=
    L.continuous.comp (contDiff_partialParam (F.contDiff_plane i)).continuous
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hc.continuousAt.eventually_ne hL)
  have hmap : Tendsto (fun z : ℝ × ℝ × ℝ => ((z.1, z.2.1), (z.1, z.2.2 - k))) (𝓝 (τ₀, s, s + k))
      (𝓝 ((τ₀, s), (τ₀, s))) := by
    have : Continuous fun z : ℝ × ℝ × ℝ => ((z.1, z.2.1), (z.1, z.2.2 - (k : ℝ))) := by fun_prop
    simpa using this.tendsto (τ₀, s, s + k)
  filter_upwards [hmap.eventually (prod_mem_nhds (Metric.ball_mem_nhds _ hr)
    (Metric.ball_mem_nhds _ hr))] with z hz heq
  obtain ⟨h₁, h₂⟩ := hz
  have he : F.plane i (z.1, z.2.2 - k) = F.plane i (z.1, z.2.1) := by
    rw [heq, ← F.plane_add_int i z.1 (z.2.2 - k) k, sub_add_cancel]
  have key : ∀ a b, (z.1, a) ∈ Metric.ball (τ₀, s) r → (z.1, b) ∈ Metric.ball (τ₀, s) r →
      a < b → F.plane i (z.1, a) ≠ F.plane i (z.1, b) := by
    intro a b ha hb hab hne
    have hd : ∀ u, HasDerivAt (fun v => L (F.plane i (z.1, v)))
        (L (partialParam (F.plane i) (z.1, u))) u := fun u =>
      L.hasFDerivAt.comp_hasDerivAt u (F.hasDerivAt_plane i z.1 u)
    obtain ⟨u, hu, hu0⟩ := exists_hasDerivAt_eq_zero hab
      (fun u _ => (hd u).continuousAt.continuousWithinAt) (congrArg L hne) fun u _ => hd u
    refine hball (z.1, u) ?_ hu0
    rw [← ball_prod_same] at ha hb ⊢
    exact ⟨ha.1, (convex_ball s r).ordConnected.out ha.2 hb.2 (Ioo_subset_Icc_self hu)⟩
  rcases lt_trichotomy z.2.1 (z.2.2 - k) with hlt | heq' | hlt
  · exact absurd he.symm (key _ _ h₁ h₂ hlt)
  · linarith
  · exact absurd he (key _ _ h₂ h₁ hlt)

/-- If every meeting at `τ₀` is a followed crossing, a point of immersion or of the exceptional
kind `E`, then at nearby times every crossing is followed or exceptional. -/
theorem IsTracking.eventually_covered [Finite C] (h : F.IsTracking τ₀ P)
    (E : ℝ → Fin F.numComponents × ℝ → Fin F.numComponents × ℝ → Prop)
    (hE : ∀ τ p p' q q', SameParam p p' → SameParam q q' → E τ p q → E τ p' q')
    (hlocal : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      F.plane i (τ₀, s) = F.plane j (τ₀, t) →
      (SameParam (i, s) (j, t) ∧ partialParam (F.plane i) (τ₀, s) ≠ 0) ∨
      (∃ c b, SameParam (P τ₀ (c, b)) (i, s) ∧ SameParam (P τ₀ (c, !b)) (j, t)) ∨
      ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (τ₀, s, t),
        F.IsMeeting z.1 (i, z.2.1) (j, z.2.2) → E z.1 (i, z.2.1) (j, z.2.2)) :
    ∀ᶠ τ in 𝓝 τ₀, ∀ p q, F.IsMeeting τ p q → F.height q.1 (τ, q.2) < F.height p.1 (τ, p.2) →
      (∃ c, SameParam (P τ (c, true)) p ∧ SameParam (P τ (c, false)) q) ∨ E τ p q := by
  let Q : ℝ → Fin F.numComponents × ℝ → Fin F.numComponents × ℝ → Prop := fun τ p q =>
    (∃ c b, SameParam (P τ (c, b)) p ∧ SameParam (P τ (c, !b)) q) ∨ E τ p q
  suffices key : ∀ᶠ τ in 𝓝 τ₀, ∀ i j, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      F.IsMeeting τ (i, w.1) (j, w.2) → Q τ (i, w.1) (j, w.2) by
    filter_upwards [key, h.eventually_crossing] with τ hkey hcr p q hm hz
    have hs : ∀ r : Fin F.numComponents × ℝ, SameParam (r.1, Int.fract r.2) r := fun r =>
      ⟨rfl, ⌊r.2⌋, (Int.fract_add_floor r.2).symm⟩
    have hI : ∀ t : ℝ, Int.fract t ∈ Icc (0 : ℝ) 1 := fun t =>
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    rcases hkey p.1 q.1 (Int.fract p.2, Int.fract q.2) ⟨hI _, hI _⟩
        ⟨(plane_eq_of_sameParam (hs p) τ).symm.trans (hm.1.trans (plane_eq_of_sameParam (hs q) τ)),
          fun h' => hm.2 ((hs p).symm.trans (h'.trans (hs q)))⟩ with ⟨c, b, h₁, h₂⟩ | hE'
    · left
      cases b
      · simp only [Bool.not_false] at h₂
        have := (hcr c).2.1
        rw [← height_eq_of_sameParam (h₁.trans (hs p)) τ,
          ← height_eq_of_sameParam (h₂.trans (hs q)) τ] at this
        exact absurd hz (lt_asymm this)
      · exact ⟨c, h₁.trans (hs p), h₂.trans (hs q)⟩
    · exact Or.inr (hE _ _ _ _ _ (hs p) (hs q) hE')
  refine eventually_all.2 fun i => eventually_all.2 fun j =>
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun ⟨s, t⟩ ⟨hs, ht⟩ => ?_
  by_cases heq : F.plane i (τ₀, s) = F.plane j (τ₀, t)
  · rcases hlocal i j s hs t ht heq with ⟨⟨hij, k, hk⟩, hne⟩ | ⟨c, b, h₁, h₂⟩ | hev
    · simp only at hij hk
      subst hij hk
      filter_upwards [eventually_eq_of_plane_eq i s k hne] with z hz hm
      exact absurd (⟨rfl, k, hz hm.1⟩ : SameParam (i, z.2.1) (i, z.2.2)) hm.2
    · obtain ⟨h₁i, k, hk⟩ := h₁
      obtain ⟨h₂i, l, hl⟩ := h₂
      simp only at h₁i hk h₂i hl
      subst hk hl
      cases b <;> simp only [Bool.not_false, Bool.not_true] at h₂i ⊢
      · have hmap : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.2 - (l : ℝ), z.2.1 - (k : ℝ)))
            (𝓝 (τ₀, (P τ₀ (c, false)).2 + k, (P τ₀ (c, true)).2 + l))
            (𝓝 (τ₀, (P τ₀ (c, true)).2, (P τ₀ (c, false)).2)) := by
          have : Continuous fun z : ℝ × ℝ × ℝ => (z.1, z.2.2 - (l : ℝ), z.2.1 - (k : ℝ)) := by
            fun_prop
          simpa using this.tendsto (τ₀, (P τ₀ (c, false)).2 + k, (P τ₀ (c, true)).2 + l)
        filter_upwards [hmap.eventually (h.unique c)] with z hz hm
        obtain ⟨e₁, e₂⟩ := hz (by
          rw [h₂i, show (P τ₀ (c, false)).1 = i from h₁i,
            ← F.plane_add_int j z.1 (z.2.2 - l) l, ← F.plane_add_int i z.1 (z.2.1 - k) k,
            sub_add_cancel, sub_add_cancel]
          exact hm.1.symm)
        refine Or.inl ⟨c, false, ⟨(h.comp _ _).trans h₁i, k, ?_⟩, ⟨(h.comp _ _).trans h₂i, l, ?_⟩⟩
        · show z.2.1 = (P z.1 (c, false)).2 + k
          rw [← e₂]; ring
        · show z.2.2 = (P z.1 (c, true)).2 + l
          rw [← e₁]; ring
      · have hmap : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1 - (k : ℝ), z.2.2 - (l : ℝ)))
            (𝓝 (τ₀, (P τ₀ (c, true)).2 + k, (P τ₀ (c, false)).2 + l))
            (𝓝 (τ₀, (P τ₀ (c, true)).2, (P τ₀ (c, false)).2)) := by
          have : Continuous fun z : ℝ × ℝ × ℝ => (z.1, z.2.1 - (k : ℝ), z.2.2 - (l : ℝ)) := by
            fun_prop
          simpa using this.tendsto (τ₀, (P τ₀ (c, true)).2 + k, (P τ₀ (c, false)).2 + l)
        filter_upwards [hmap.eventually (h.unique c)] with z hz hm
        obtain ⟨e₁, e₂⟩ := hz (by
          rw [h₁i, show (P τ₀ (c, false)).1 = j from h₂i,
            ← F.plane_add_int j z.1 (z.2.2 - l) l, ← F.plane_add_int i z.1 (z.2.1 - k) k,
            sub_add_cancel, sub_add_cancel]
          exact hm.1)
        refine Or.inl ⟨c, true, ⟨(h.comp _ _).trans h₁i, k, ?_⟩, ⟨(h.comp _ _).trans h₂i, l, ?_⟩⟩
        · show z.2.1 = (P z.1 (c, true)).2 + k
          rw [← e₁]; ring
        · show z.2.2 = (P z.1 (c, false)).2 + l
          rw [← e₂]; ring
    · exact hev.mono fun z hz hm => Or.inr (hz hm)
  · have hc : Continuous fun z : ℝ × ℝ × ℝ =>
        F.plane i (z.1, z.2.1) - F.plane j (z.1, z.2.2) := by
      have := (F.contDiff_plane i).continuous
      have := (F.contDiff_plane j).continuous
      fun_prop
    filter_upwards [hc.continuousAt.eventually_ne (sub_ne_zero.2 heq)] with z hz hm
    exact absurd (sub_eq_zero.2 hm.1) hz

/-- Immersion persists where it holds, and elsewhere as far as `Q` provides it. -/
theorem eventually_immersed {Q : ℝ → Prop} (h : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ᶠ z : ℝ × ℝ in 𝓝 (τ₀, t), Q z.1 → partialParam (F.plane i) z ≠ 0) :
    ∀ᶠ τ in 𝓝 τ₀, Q τ → ∀ i t, partialParam (F.plane i) (τ, t) ≠ 0 := by
  have hev : ∀ᶠ τ in 𝓝 τ₀, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      Q τ → partialParam (F.plane i) (τ, t) ≠ 0 :=
    eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually (h i)
  filter_upwards [hev] with τ hτ hQ i t
  rw [partialParam_eq_of_sameParam (p := (i, Int.fract t)) (q := (i, t))
    ⟨rfl, ⌊t⌋, (Int.fract_add_floor t).symm⟩ τ]
  exact hτ i _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ hQ

end CurveFamily

end Canon
