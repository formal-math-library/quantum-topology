import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.Points
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Curves close to those of a tangle

Curves that are close to those of a tangle together with their velocities, and have the same ends,
form a tangle. Their projection is generic wherever that of the tangle is.
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff
open Canon.Link (planeCross)

namespace Canon

/-- What holds near every point of a compact set, for members far enough along a filter, holds on
the whole set. -/
lemma eventually_forall_of_prod_nhdsWithin {X Y : Type*} [TopologicalSpace Y] {l : Filter X}
    {K : Set Y} (hK : IsCompact K) {P : X → Y → Prop}
    (h : ∀ y ∈ K, ∀ᶠ z : X × Y in l ×ˢ 𝓝[K] y, P z.1 z.2) : ∀ᶠ x in l, ∀ y ∈ K, P x y := by
  have h' : {z : X × Y | z.2 ∈ K → P z.1 z.2} ∈ l ×ˢ 𝓝ˢ K := hK.mem_prod_nhdsSet_of_forall
    fun y hy => by
      obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 (h y hy)
      obtain ⟨U, hU, hU'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hpb
      exact mem_of_superset (prod_mem_prod hpa hU) fun z hz hzK => hab hz.1 (hU' ⟨hz.2, hzK⟩)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 h'
  exact mem_of_superset hA fun x hx y hy =>
    hAB (show (x, y) ∈ A ×ˢ B from ⟨hx, subset_of_mem_nhdsSet hB hy⟩) hy

/-- Curves whose velocities tend to a nonzero one are injective near the parameter. -/
lemma eventually_injective_near {Z E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter Z} {f : Z → ℝ → E} {v : E} {I : Set ℝ} {t₀ : ℝ} (hI : I.OrdConnected)
    (hd : ∀ᶠ z in l, Differentiable ℝ (f z))
    (hlim : Tendsto (fun p : Z × ℝ => deriv (f p.1) p.2) (l ×ˢ 𝓝[I] t₀) (𝓝 v)) (hv : v ≠ 0) :
    ∀ᶠ p : Z × ℝ × ℝ in l ×ˢ (𝓝[I] t₀ ×ˢ 𝓝[I] t₀),
      f p.1 p.2.1 = f p.1 p.2.2 → p.2.1 = p.2.2 := by
  obtain ⟨L, hL⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hv
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1
    (((L.continuous.tendsto _).comp hlim).eventually_ne hL)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hpb
  have hB : Metric.ball t₀ δ ∩ I ∈ 𝓝[I] t₀ :=
    inter_comm I _ ▸ inter_mem_nhdsWithin I (Metric.ball_mem_nhds t₀ hδ)
  filter_upwards [(hd.and hpa).prod_mk (eventually_prod_iff
    (p := fun w : ℝ × ℝ => w.1 ∈ Metric.ball t₀ δ ∩ I ∧ w.2 ∈ Metric.ball t₀ δ ∩ I)
      |>.2 ⟨_, hB, _, hB, fun ha _ hb => ⟨ha, hb⟩⟩)] with p hp he
  obtain ⟨⟨hd, hp₁⟩, ha, hb⟩ := hp
  have hconn : (Metric.ball t₀ δ ∩ I).OrdConnected :=
    (convex_ball t₀ δ).ordConnected.inter hI
  have key : ∀ a b, a ∈ Metric.ball t₀ δ ∩ I → b ∈ Metric.ball t₀ δ ∩ I → a < b →
      f p.1 a ≠ f p.1 b := fun a b ha hb hlt he => by
    have hg : ∀ u, HasDerivAt (fun w => L (f p.1 w)) (L (deriv (f p.1) u)) u := fun u =>
      L.hasFDerivAt.comp_hasDerivAt u (hd u).hasDerivAt
    obtain ⟨u, hu, hu₀⟩ := exists_hasDerivAt_eq_zero hlt
      (fun u _ => (hg u).continuousAt.continuousWithinAt) (congrArg L he) fun u _ => hg u
    exact hab hp₁ (hball (hconn.out ha hb (Ioo_subset_Icc_self hu))) hu₀
  rcases lt_trichotomy p.2.1 p.2.2 with hlt | heq | hlt
  exacts [absurd he (key _ _ ha hb hlt), heq, absurd he.symm (key _ _ hb ha hlt)]

namespace Tangle

variable {n m : ℕ} (T : Tangle n m)

/-- The parameters considered for a component: those of an arc and all for a circle. -/
def paramSet : T.Component → Set ℝ := Sum.elim (fun _ => Icc 0 1) fun _ => univ

lemma Icc_subset_paramSet (c : T.Component) : Icc (0 : ℝ) 1 ⊆ T.paramSet c := by
  cases c
  exacts [subset_rfl, subset_univ _]

lemma ordConnected_paramSet (c : T.Component) : (T.paramSet c).OrdConnected := by
  cases c
  exacts [ordConnected_Icc, ordConnected_univ]

/-- Along `l` the curves tend to `γ₀` together with their velocities. -/
def TendsToCurves {Z : Type*} (f : Z → T.Component → ℝ → EuclideanSpace ℝ (Fin 3)) (l : Filter Z)
    (γ₀ : T.Component → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ c, ∀ t ∈ T.paramSet c,
    Tendsto (fun p : Z × ℝ => (f p.1 c p.2, deriv (f p.1 c) p.2)) (l ×ˢ 𝓝[T.paramSet c] t)
      (𝓝 (γ₀ c t, deriv (γ₀ c) t))

/-- Off `W` the curves project generically: the parameters outside `W` are immersed, and no
meeting is tangent or triple unless all its parameters lie in `W`. -/
structure IsGenericOff (γ : T.Component → ℝ → EuclideanSpace ℝ (Fin 3))
    (W : T.Component → Set ℝ) : Prop where
  immersed : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ W c → frontProjection (deriv (γ c) t) ≠ 0
  transverse : ∀ p q : T.Component × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → q.2 ∈ Icc (0 : ℝ) 1 →
    ¬ (p.2 ∈ W p.1 ∧ q.2 ∈ W q.1) →
    frontProjection (γ p.1 p.2) = frontProjection (γ q.1 q.2) → γ p.1 p.2 ≠ γ q.1 q.2 →
    planeCross (frontProjection (deriv (γ p.1) p.2)) (frontProjection (deriv (γ q.1) q.2)) ≠ 0
  double : ∀ p q r : T.Component × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → q.2 ∈ Icc (0 : ℝ) 1 →
    r.2 ∈ Icc (0 : ℝ) 1 → ¬ (p.2 ∈ W p.1 ∧ q.2 ∈ W q.1 ∧ r.2 ∈ W r.1) →
    frontProjection (γ p.1 p.2) = frontProjection (γ q.1 q.2) →
    frontProjection (γ p.1 p.2) = frontProjection (γ r.1 r.2) →
    γ p.1 p.2 = γ q.1 q.2 ∨ γ p.1 p.2 = γ r.1 r.2 ∨ γ q.1 q.2 = γ r.1 r.2

variable {T}

lemma IsGenericOff.mono {γ : T.Component → ℝ → EuclideanSpace ℝ (Fin 3)}
    {W W' : T.Component → Set ℝ} (h : T.IsGenericOff γ W) (hW : ∀ c, W c ⊆ W' c) :
    T.IsGenericOff γ W' where
  immersed c t ht hn := h.immersed c t ht fun hm => hn (hW c hm)
  transverse p q hp hq hn := h.transverse p q hp hq fun hm => hn ⟨hW _ hm.1, hW _ hm.2⟩
  double p q r hp hq hr hn :=
    h.double p q r hp hq hr fun hm => hn ⟨hW _ hm.1, hW _ hm.2.1, hW _ hm.2.2⟩

/-- Curves generic off an open set that equal generic curves on it are generic. -/
lemma IsGenericOff.of_eqOn {γ δ : T.Component → ℝ → EuclideanSpace ℝ (Fin 3)}
    {W : T.Component → Set ℝ} (hW : ∀ c, IsOpen (W c)) (h : T.IsGenericOff γ W)
    (hδ : T.IsGenericOff δ fun _ => ∅) (he : ∀ c, EqOn (γ c) (δ c) (W c)) :
    T.IsGenericOff γ fun _ => ∅ := by
  have hd : ∀ c, ∀ t ∈ W c, deriv (γ c) t = deriv (δ c) t := fun c t ht =>
    ((he c).eventuallyEq_of_mem ((hW c).mem_nhds ht)).deriv_eq
  refine ⟨fun c t ht _ => ?_, fun p q hp hq _ hm hne => ?_,
    fun p q r hp hq hr _ h₁ h₂ => ?_⟩
  · by_cases hw : t ∈ W c
    · rw [hd c t hw]
      exact hδ.immersed c t ht (Set.notMem_empty t)
    · exact h.immersed c t ht hw
  · by_cases hw : p.2 ∈ W p.1 ∧ q.2 ∈ W q.1
    · rw [hd _ _ hw.1, hd _ _ hw.2]
      rw [he _ hw.1, he _ hw.2] at hm hne
      exact hδ.transverse p q hp hq (fun h => h.1.elim) hm hne
    · exact h.transverse p q hp hq hw hm hne
  · by_cases hw : p.2 ∈ W p.1 ∧ q.2 ∈ W q.1 ∧ r.2 ∈ W r.1
    · rw [he _ hw.1, he _ hw.2.1, he _ hw.2.2] at *
      exact hδ.double p q r hp hq hr (fun h => h.1.elim) h₁ h₂
    · exact h.double p q r hp hq hr hw h₁ h₂

/-- A tangle is generic exactly if its curves are generic off the empty set. -/
theorem isGeneric_iff_isGenericOff : T.IsGeneric ↔ T.IsGenericOff T.curve fun _ => ∅ := by
  have hsame : ∀ p q : T.Component × ℝ, p.2 ∈ T.domain p.1 → q.2 ∈ T.domain q.1 →
      T.curve p.1 p.2 = T.curve q.1 q.2 → p = q := fun p q hp hq he =>
    T.injOn hp hq he
  have hI : ∀ (c : T.Component), T.domain c ⊆ Icc (0 : ℝ) 1 := fun c => by
    cases c
    exacts [subset_rfl, Ico_subset_Icc_self]
  have hrep : ∀ p : T.Component × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → ∃ q : T.Component × ℝ,
      q.2 ∈ T.domain q.1 ∧ T.curve q.1 q.2 = T.curve p.1 p.2 ∧
        deriv (T.curve q.1) q.2 = deriv (T.curve p.1) p.2 := by
    rintro ⟨i | i, t⟩ ht
    · exact ⟨(.inl i, t), ht, rfl, rfl⟩
    · refine ⟨(.inr i, t + ((-⌊t⌋ : ℤ) : ℝ)), ?_, T.curve_inr_add_int i t _, ?_⟩
      · show t + _ ∈ Ico (0 : ℝ) 1
        rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
        exact ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
      · rw [← deriv_comp_add_const]
        simp only [T.curve_inr_add_int]
  constructor
  · intro h
    refine ⟨fun c t ht _ => ?_, fun p q hp hq _ hm hne => ?_,
      fun p q r hp hq hr _ h₁ h₂ => ?_⟩
    · obtain ⟨⟨c', t'⟩, ht', -, hd⟩ := hrep (c, t) ht
      rw [← hd]
      exact T.deriv_shadow_eq c' t' ▸ h.immersed c' t' ht'
    · obtain ⟨p', hp', ep, dp⟩ := hrep p hp
      obtain ⟨q', hq', eq', dq⟩ := hrep q hq
      have := h.transverse p' q' hp' hq' (fun e => hne (by rw [← ep, ← eq', e]))
        (show frontProjection (T.curve p'.1 p'.2) = frontProjection (T.curve q'.1 q'.2) by
          rw [ep, eq', hm])
      rw [T.deriv_shadow_eq, T.deriv_shadow_eq, dp, dq] at this
      exact this
    · obtain ⟨p', hp', ep, -⟩ := hrep p hp
      obtain ⟨q', hq', eq', -⟩ := hrep q hq
      obtain ⟨r', hr', er, -⟩ := hrep r hr
      rw [← ep, ← eq'] at h₁
      rw [← ep, ← er] at h₂
      rw [← ep, ← eq', ← er]
      exact (h.double p' q' r' hp' hq' hr' h₁ h₂).imp (fun e => by rw [e])
        fun e => e.imp (fun e => by rw [e]) fun e => by rw [e]
  · intro h
    refine ⟨fun c t ht => ?_, fun p q r hp hq hr h₁ h₂ => ?_, fun p q hp hq hne hm => ?_⟩
    · exact (T.deriv_shadow_eq c t).symm ▸ h.immersed c t (hI c ht) (Set.notMem_empty t)
    · exact (h.double p q r (hI _ hp) (hI _ hq) (hI _ hr) (fun h => h.1.elim) h₁ h₂).imp
        (hsame p q hp hq) fun e => e.imp (hsame p r hp hr) (hsame q r hq hr)
    · have := h.transverse p q (hI _ hp) (hI _ hq) (fun h => h.1.elim) hm
        fun e => hne (hsame p q hp hq e)
      rw [← T.deriv_shadow_eq, ← T.deriv_shadow_eq] at this
      exact this

variable {Z : Type*} {l : Filter Z} {f : Z → T.Component → ℝ → EuclideanSpace ℝ (Fin 3)}
  {γ₀ : T.Component → ℝ → EuclideanSpace ℝ (Fin 3)}

lemma TendsToCurves.tendsto_val (hl : T.TendsToCurves f l γ₀) {c : T.Component} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {X : Type*} {g : Filter X} {π : X → Z × ℝ}
    (hπ : Tendsto π g (l ×ˢ 𝓝[Icc 0 1] t)) :
    Tendsto (fun x => (f (π x).1 c (π x).2, deriv (f (π x).1 c) (π x).2)) g
      (𝓝 (γ₀ c t, deriv (γ₀ c) t)) :=
  (hl c t (T.Icc_subset_paramSet c ht)).comp
    (hπ.mono_right (prod_mono le_rfl (nhdsWithin_mono t (T.Icc_subset_paramSet c))))

lemma tendsto_pair_fst {Y : Type*} [TopologicalSpace Y] (K : Set ℝ) (K' : Set Y) (w : ℝ × Y) :
    Tendsto (fun x : Z × ℝ × Y => (x.1, x.2.1)) (l ×ˢ 𝓝[K ×ˢ K'] w) (l ×ˢ 𝓝[K] w.1) :=
  tendsto_fst.prodMk ((tendsto_fst (g := 𝓝[K'] w.2)).comp
    (by rw [← nhdsWithin_prod_eq]; exact tendsto_snd))

lemma tendsto_pair_snd {Y : Type*} [TopologicalSpace Y] (K : Set ℝ) (K' : Set Y) (w : ℝ × Y) :
    Tendsto (fun x : Z × ℝ × Y => (x.1, x.2.2)) (l ×ˢ 𝓝[K ×ˢ K'] w) (l ×ˢ 𝓝[K'] w.2) :=
  tendsto_fst.prodMk ((tendsto_snd (f := 𝓝[K] w.1)).comp
    (by rw [← nhdsWithin_prod_eq]; exact tendsto_snd))

variable (hl : T.TendsToCurves f l γ₀) (h₀ : T.Admits γ₀)
  (hd : ∀ᶠ z in l, ∀ c, Differentiable ℝ (f z c))
  (hper : ∀ᶠ z in l, ∀ i, Periodic (f z (.inr i)) 1)
include hl h₀ hd hper

/-- Near two parameters with one point, the curves are injective if an image of the velocity
there is not zero. -/
lemma TendsToCurves.eventually_eq_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : EuclideanSpace ℝ (Fin 3) →L[ℝ] E) {c d : T.Component} {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (he : γ₀ c s = γ₀ d t)
    (hv : P (deriv (γ₀ c) s) ≠ 0) :
    ∀ᶠ x : Z × ℝ × ℝ in l ×ˢ 𝓝[Icc 0 1 ×ˢ Icc 0 1] (s, t),
      P (f x.1 c x.2.1) = P (f x.1 d x.2.2) →
        f x.1 c x.2.1 = f x.1 d x.2.2 ∧ c = d ∧ ∃ k, T.IsPeriod c k ∧ x.2.2 = x.2.1 + k := by
  obtain ⟨rfl, k, hk, rfl⟩ := h₀.eq_imp c d s hs t ht he
  have hd' : ∀ᶠ z in l, Differentiable ℝ fun u => P (f z c u) :=
    hd.mono fun z hz => P.differentiable.comp (hz c)
  have hlim : Tendsto (fun p : Z × ℝ => deriv (fun u => P (f p.1 c u)) p.2)
      (l ×ˢ 𝓝[T.paramSet c] s) (𝓝 (P (deriv (γ₀ c) s))) := by
    refine ((P.continuous.tendsto _).comp
      ((hl c s (T.Icc_subset_paramSet c hs)).snd_nhds)).congr' ?_
    filter_upwards [hd.prod_inl _] with p hp
    exact ((P.hasFDerivAt.comp_hasDerivAt p.2 (hp c p.2).hasDerivAt).deriv).symm
  have hinj := eventually_injective_near (f := fun z u => P (f z c u))
    (T.ordConnected_paramSet c) hd' hlim hv
  have hI := T.Icc_subset_paramSet c
  have hmap : Tendsto (fun x : Z × ℝ × ℝ => (x.1, x.2.1, x.2.2 - (k : ℝ)))
      (l ×ˢ 𝓝[Icc 0 1 ×ˢ Icc 0 1] (s, s + (k : ℝ)))
      (l ×ˢ (𝓝[T.paramSet c] s ×ˢ 𝓝[T.paramSet c] s)) := by
    have hsh : Tendsto (fun u : ℝ => u - (k : ℝ)) (𝓝[Icc 0 1] (s + (k : ℝ)))
        (𝓝[T.paramSet c] s) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using ((continuous_sub_right (k : ℝ)).tendsto
          (s + (k : ℝ))).mono_left nhdsWithin_le_nhds
      · refine eventually_nhdsWithin_of_forall fun u hu => ?_
        rcases c with i | i
        · simp [paramSet, show k = 0 from hk] at hu ⊢
          exact hu
        · trivial
    have h₁ : Tendsto (fun x : Z × ℝ × ℝ => x.2.1) (l ×ˢ 𝓝[Icc 0 1 ×ˢ Icc 0 1] (s, s + (k : ℝ)))
        (𝓝[T.paramSet c] s) :=
      ((tendsto_pair_fst (Icc 0 1) (Icc 0 1) _).snd).mono_right (nhdsWithin_mono s hI)
    exact tendsto_fst.prodMk (h₁.prodMk
      (hsh.comp (tendsto_pair_snd (Icc 0 1) (Icc 0 1) _).snd))
  filter_upwards [hmap.eventually hinj, hper.prod_inl _] with x hx hp he
  have hback : f x.1 c (x.2.2 - (k : ℝ)) = f x.1 c x.2.2 := by
    rcases c with i | i
    · simp [show k = 0 from hk]
    · simpa using (hp i).sub_int_mul_eq k (x := x.2.2)
  have heq := hx (by simp only [hback, he])
  exact ⟨by rw [heq, hback], rfl, k, hk, by rw [heq]; ring⟩

/-- Close curves with the same ends are admitted. -/
theorem TendsToCurves.eventually_admits (hs : ∀ᶠ z in l, ∀ c, ContDiff ℝ ∞ (f z c))
    (hend : ∀ᶠ z in l, ∀ i (b : Fin 2),
      f z (.inl i) ((b : ℕ) : ℝ) = tangleBoundaryPoint (T.endpoint (i, b)))
    (hvert : ∀ᶠ z in l, ∀ i (b : Fin 2), ∃ ε > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      |t - ((b : ℕ) : ℝ)| < ε → f z (.inl i) t 0 = f z (.inl i) ((b : ℕ) : ℝ) 0 ∧
        f z (.inl i) t 1 = f z (.inl i) ((b : ℕ) : ℝ) 1) :
    ∀ᶠ z in l, T.Admits (f z) := by
  -- velocities
  have hvel : ∀ᶠ z in l, ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, deriv (f z c) t ≠ 0 :=
    eventually_all.2 fun c => eventually_forall_of_prod_nhdsWithin isCompact_Icc fun t ht =>
      (hl.tendsto_val ht tendsto_id).snd_nhds.eventually_ne (h₀.deriv_ne_zero c t ht)
  -- injectivity
  have hinj : ∀ᶠ z in l, ∀ c d, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      f z c w.1 = f z d w.2 → c = d ∧ ∃ k, T.IsPeriod c k ∧ w.2 = w.1 + k := by
    refine eventually_all.2 fun c => eventually_all.2 fun d =>
      eventually_forall_of_prod_nhdsWithin (isCompact_Icc.prod isCompact_Icc) ?_
    rintro ⟨s, t⟩ ⟨hs', ht'⟩
    by_cases he : γ₀ c s = γ₀ d t
    · filter_upwards [hl.eventually_eq_add h₀ hd hper (.id ℝ _) hs' ht' he
        (h₀.deriv_ne_zero c s hs')] with x hx he'
      exact (hx he').2
    · filter_upwards [((hl.tendsto_val hs' (tendsto_pair_fst _ _ _)).fst_nhds.sub
        (hl.tendsto_val ht' (tendsto_pair_snd _ _ _)).fst_nhds).eventually_ne
          (sub_ne_zero.2 he)] with x hx he'
      exact absurd (sub_eq_zero.2 he') hx
  -- heights of the arcs
  have harc : ∀ᶠ z in l, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      t ∈ Ioo (0 : ℝ) 1 → f z (.inl i) t 2 ∈ Ioo (0 : ℝ) 1 := by
    refine eventually_all.2 fun i =>
      eventually_forall_of_prod_nhdsWithin isCompact_Icc fun t ht => ?_
    have hz : Tendsto (fun x : Z × ℝ => f x.1 (.inl i) x.2 2) (l ×ˢ 𝓝[Icc 0 1] t)
        (𝓝 (γ₀ (.inl i) t 2)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.tendsto _).comp
        (hl.tendsto_val ht tendsto_id).fst_nhds
    by_cases hto : t ∈ Ioo (0 : ℝ) 1
    · exact (hz.eventually (Ioo_mem_nhds (h₀.arc_mem_slab i t hto).1
        (h₀.arc_mem_slab i t hto).2)).mono fun x hx _ => hx
    obtain ⟨b, rfl⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
      rcases ht.1.eq_or_lt with h | h
      · exact ⟨0, by simp [← h]⟩
      · exact ⟨1, by simp [le_antisymm ht.2 (not_lt.1 fun h' => hto ⟨h, h'⟩)]⟩
    set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
    have hv : L (deriv (γ₀ (.inl i)) ((b : ℕ) : ℝ)) ≠ 0 := by
      intro h2
      refine h₀.deriv_ne_zero (.inl i) _ ht ?_
      obtain ⟨ε, hε, hvt⟩ := h₀.vertical i b
      have hg := ((h₀.contDiff (.inl i)).differentiable (by simp) ((b : ℕ) : ℝ)).hasDerivAt
      have hcoord : ∀ j : Fin 3, j ≠ 2 → deriv (γ₀ (.inl i)) ((b : ℕ) : ℝ) j = 0 := by
        intro j hj
        refine (uniqueDiffOn_Icc_zero_one _ ht).eq_deriv _
          (((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt _ hg).hasDerivWithinAt) ?_
        refine (hasDerivWithinAt_const _ _ (γ₀ (.inl i) ((b : ℕ) : ℝ) j)).congr_of_eventuallyEq
          ?_ rfl
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hε)] with u hu hu'
        have := hvt u hu (by simpa [Real.dist_eq] using hu')
        fin_cases j
        exacts [this.1, this.2, absurd rfl hj]
      ext j
      by_cases hj : j = 2
      · subst hj; simpa [L] using h2
      · simpa using hcoord j hj
    have hlim : Tendsto (fun p : Z × ℝ => deriv (fun u => L (f p.1 (.inl i) u)) p.2)
        (l ×ˢ 𝓝[Icc 0 1] ((b : ℕ) : ℝ)) (𝓝 (L (deriv (γ₀ (.inl i)) ((b : ℕ) : ℝ)))) := by
      refine ((L.continuous.tendsto _).comp (hl.tendsto_val ht tendsto_id).snd_nhds).congr' ?_
      filter_upwards [hd.prod_inl _] with p hp
      exact ((L.hasFDerivAt.comp_hasDerivAt p.2 (hp (.inl i) p.2).hasDerivAt).deriv).symm
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 (eventually_injective_near
      (f := fun z u => L (f z (.inl i) u)) ordConnected_Icc
      (hd.mono fun z hz => L.differentiable.comp (hz _)) hlim hv)
    obtain ⟨q₁, hq₁, q₂, hq₂, hq⟩ := eventually_prod_iff.1 hpb
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hq₁.and hq₂)
    set η := min (δ / 2) (1 / 2) with hη
    have hη₀ : 0 < η := lt_min (by linarith) (by norm_num)
    have hηδ : η < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hη₁ : η ≤ 1 / 2 := min_le_right _ _
    obtain ⟨r, hr, hrI⟩ : ∃ r : ℝ, |r - ((b : ℕ) : ℝ)| = η ∧ r ∈ Ioo (0 : ℝ) 1 := by
      fin_cases b
      · exact ⟨η, by simp [hη₀.le], hη₀, by linarith⟩
      · exact ⟨1 - η, by simp [hη₀.le], by constructor <;> linarith⟩
    have hrz : Tendsto (fun z => f z (.inl i) r 2) l (𝓝 (γ₀ (.inl i) r 2)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.tendsto _).comp
        ((hl.tendsto_val (c := .inl i) (Ioo_subset_Icc_self hrI) (π := fun z : Z => (z, r))
          (tendsto_id.prodMk (tendsto_const_pure.mono_right
            (pure_le_nhdsWithin (Ioo_subset_Icc_self hrI))))).fst_nhds)
    have hgood := (hrz.eventually (Ioo_mem_nhds (h₀.arc_mem_slab i r hrI).1
      (h₀.arc_mem_slab i r hrI).2)).and ((hend.and (hd.and hpa)))
    filter_upwards [prod_mem_prod hgood (inter_mem_nhdsWithin (Icc (0 : ℝ) 1)
      (Metric.ball_mem_nhds _ hη₀))] with x hgx hxo
    obtain ⟨⟨hzr, hze, hzd, hza⟩, -, hx⟩ := hgx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    set g := fun u => f x.1 (.inl i) u 2
    have hgc : Continuous g :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (hzd _).continuous
    have hsub : uIcc ((b : ℕ) : ℝ) r ⊆ Metric.ball ((b : ℕ) : ℝ) δ ∩ Icc 0 1 := fun u hu => by
      refine ⟨?_, (ordConnected_Icc.uIcc_subset ht (Ioo_subset_Icc_self hrI)) hu⟩
      rw [Metric.mem_ball, Real.dist_eq]
      rcases le_total ((b : ℕ) : ℝ) r with h | h
      · rw [uIcc_of_le h] at hu
        rw [abs_of_nonneg (by linarith : 0 ≤ r - ((b : ℕ) : ℝ))] at hr
        rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
      · rw [uIcc_of_ge h] at hu
        rw [abs_of_nonpos (by linarith : r - ((b : ℕ) : ℝ) ≤ 0)] at hr
        rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
    have hgi : InjOn g (uIcc ((b : ℕ) : ℝ) r) := fun u hu v hv he =>
      hab hza (hq (hball (hsub hu)).1 (hball (hsub hv)).2) he
    have hmem : x.2 ∈ uIcc ((b : ℕ) : ℝ) r ∧ x.2 ≠ ((b : ℕ) : ℝ) ∧ x.2 ≠ r := by
      fin_cases b
      · simp at hr hx hxo ⊢
        rw [abs_of_pos hrI.1] at hr
        rw [abs_of_pos hxo.1] at hx
        refine ⟨by rw [uIcc_of_le hrI.1.le]; constructor <;> linarith [hxo.1], hxo.1.ne', ?_⟩
        intro h; linarith
      · simp at hr hx hxo ⊢
        rw [abs_of_neg (by linarith [hrI.2] : r - 1 < 0)] at hr
        rw [abs_of_neg (by linarith [hxo.2] : x.2 - 1 < 0)] at hx
        refine ⟨by rw [uIcc_of_ge hrI.2.le]; constructor <;> linarith [hxo.2], hxo.2.ne, ?_⟩
        intro h; linarith
    have hends : g ((b : ℕ) : ℝ) = 0 ∨ g ((b : ℕ) : ℝ) = 1 := by
      simp only [g, hze i b]
      cases T.endpoint (i, b) <;> simp [tangleBoundaryPoint]
    obtain ⟨hmI, hm₁, hm₂⟩ := hmem
    have hi' : x.2 ∈ Ioo (min ((b : ℕ) : ℝ) r) (max ((b : ℕ) : ℝ) r) :=
      ⟨(hmI.1).lt_of_ne fun h => by
          rcases min_choice ((b : ℕ) : ℝ) r with e | e
          exacts [hm₁ (h.symm.trans e), hm₂ (h.symm.trans e)],
        (hmI.2).lt_of_ne fun h => by
          rcases max_choice ((b : ℕ) : ℝ) r with e | e
          exacts [hm₁ (h.trans e), hm₂ (h.trans e)]⟩
    have hg : g x.2 ∈ uIcc (g ((b : ℕ) : ℝ)) (g r) := by
      rcases hgc.continuousOn.strictMonoOn_of_injOn_Icc' min_le_max hgi with h | h
      · have := h.monotoneOn.image_uIcc_subset (a := ((b : ℕ) : ℝ)) (b := r)
        exact this ⟨_, hmI, rfl⟩
      · have := h.antitoneOn.image_uIcc_subset (a := ((b : ℕ) : ℝ)) (b := r)
        exact this ⟨_, hmI, rfl⟩
    have hne : g x.2 ≠ g ((b : ℕ) : ℝ) := fun e => hm₁ (hgi hmI left_mem_uIcc e)
    have hzr' : g r ∈ Ioo (0 : ℝ) 1 := hzr
    rcases hends with e | e <;> rw [e] at hg hne
    · rw [uIcc_of_le hzr'.1.le] at hg
      exact ⟨hg.1.lt_of_ne fun e' => hne e'.symm, lt_of_le_of_lt hg.2 hzr'.2⟩
    · rw [uIcc_of_ge hzr'.2.le] at hg
      exact ⟨lt_of_lt_of_le hzr'.1 hg.1, hg.2.lt_of_ne hne⟩
  -- heights of the circles
  have hcirc : ∀ᶠ z in l, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, f z (.inr i) t 2 ∈ Ioo (0 : ℝ) 1 :=
    eventually_all.2 fun i => eventually_forall_of_prod_nhdsWithin isCompact_Icc fun t ht =>
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.tendsto _).comp
        (hl.tendsto_val (c := .inr i) ht tendsto_id).fst_nhds).eventually
        (Ioo_mem_nhds (h₀.circle_mem_slab i t).1 (h₀.circle_mem_slab i t).2)
  filter_upwards [hs, hper, hvel, hinj, harc, hcirc, hend, hvert] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  refine ⟨h₁, h₂, h₃, fun c d s hs' t ht' => h₄ c d (s, t) ⟨hs', ht'⟩,
    fun i t ht => h₅ i t (Ioo_subset_Icc_self ht) ht, fun i t => ?_, h₇, h₈⟩
  have e : f z (.inr i) (t - ⌊t⌋) = f z (.inr i) t := by
    simpa using (h₂ i).sub_int_mul_eq ⌊t⌋ (x := t)
  rw [Int.self_sub_floor] at e
  exact e ▸ h₆ i _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

/-- Close curves are generic off an open set off which the limit is. -/
theorem TendsToCurves.eventually_isGenericOff {W : T.Component → Set ℝ}
    (hW : ∀ c, IsOpen (W c)) (hg : T.IsGenericOff γ₀ W) :
    ∀ᶠ z in l, T.IsGenericOff (f z) W := by
  have hP := frontProjection.continuous
  -- an immersed parameter and one over the same point cannot be two
  have hnear : ∀ c d, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ₀ c s = γ₀ d t →
      frontProjection (deriv (γ₀ c) s) ≠ 0 →
      ∀ᶠ x : Z × ℝ × ℝ in l ×ˢ 𝓝[Icc 0 1 ×ˢ Icc 0 1] (s, t),
        frontProjection (f x.1 c x.2.1) = frontProjection (f x.1 d x.2.2) →
          f x.1 c x.2.1 = f x.1 d x.2.2 := fun c d s hs t ht he hv =>
    (hl.eventually_eq_add h₀ hd hper frontProjection hs ht he hv).mono fun x hx h => (hx h).1
  have hperiod : ∀ c d, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ₀ c s = γ₀ d t →
      deriv (γ₀ c) s = deriv (γ₀ d) t := fun c d s hs t ht he => by
    obtain ⟨rfl, k, hk, rfl⟩ := h₀.eq_imp c d s hs t ht he
    rw [← deriv_comp_add_const]
    simp only [h₀.add_period hk]
  have hout : ∀ {c d : T.Component} {s t : ℝ}, (s ∉ W c ∨ t ∉ W d) → s ∈ Icc (0 : ℝ) 1 →
      t ∈ Icc (0 : ℝ) 1 → γ₀ c s = γ₀ d t → frontProjection (deriv (γ₀ c) s) ≠ 0 :=
    fun {c d s t} h hs ht he => h.elim (hg.immersed c s hs)
      fun h' => hperiod c d s hs t ht he ▸ hg.immersed d t ht h'
  have himm : ∀ᶠ z in l, ∀ c, ∀ t ∈ Icc (0 : ℝ) 1 ∩ (W c)ᶜ,
      frontProjection (deriv (f z c) t) ≠ 0 :=
    eventually_all.2 fun c => eventually_forall_of_prod_nhdsWithin
      (isCompact_Icc.inter_right (hW c).isClosed_compl) fun t ht =>
      (((hP.tendsto _).comp (hl.tendsto_val ht.1
        (tendsto_id.mono_right (prod_mono le_rfl
          (nhdsWithin_mono t inter_subset_left)))).snd_nhds)).eventually_ne
        (hg.immersed c t ht.1 ht.2)
  have htr : ∀ᶠ z in l, ∀ c d, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ¬ (w.1 ∈ W c ∧ w.2 ∈ W d) → frontProjection (f z c w.1) = frontProjection (f z d w.2) →
      f z c w.1 ≠ f z d w.2 →
      planeCross (frontProjection (deriv (f z c) w.1))
        (frontProjection (deriv (f z d) w.2)) ≠ 0 := by
    refine eventually_all.2 fun c => eventually_all.2 fun d =>
      eventually_forall_of_prod_nhdsWithin (isCompact_Icc.prod isCompact_Icc) ?_
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have v₁ := hl.tendsto_val (c := c) hs (tendsto_pair_fst (l := l) (Icc 0 1) (Icc 0 1) (s, t))
    have v₂ := hl.tendsto_val (c := d) ht (tendsto_pair_snd (l := l) (Icc 0 1) (Icc 0 1) (s, t))
    by_cases hin : s ∈ W c ∧ t ∈ W d
    · have : W c ×ˢ W d ∈ 𝓝[Icc 0 1 ×ˢ Icc 0 1] (s, t) :=
        nhdsWithin_le_nhds (((hW c).prod (hW d)).mem_nhds hin)
      filter_upwards [tendsto_snd.eventually_mem this] with x hx hn
      exact absurd ⟨hx.1, hx.2⟩ hn
    by_cases hm : frontProjection (γ₀ c s) = frontProjection (γ₀ d t)
    swap
    · filter_upwards [(((hP.tendsto _).comp v₁.fst_nhds).sub
        ((hP.tendsto _).comp v₂.fst_nhds)).eventually_ne (sub_ne_zero.2 hm)] with x hx _ he
      exact absurd (sub_eq_zero.2 he) hx
    by_cases he : γ₀ c s = γ₀ d t
    · filter_upwards [hnear c d s hs t ht he (hout (not_and_or.1 hin) hs ht he)] with x hx _ h hn
      exact absurd (hx h) hn
    · have hc : Continuous fun v : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
          planeCross (frontProjection v.1) (frontProjection v.2) := by
        simp only [Link.planeCross]; fun_prop
      filter_upwards [((hc.tendsto _).comp (v₁.snd_nhds.prodMk_nhds v₂.snd_nhds)).eventually_ne
        (hg.transverse (c, s) (d, t) hs ht hin hm he)] with x hx _ _ _
      exact hx
  have hdb : ∀ᶠ z in l, ∀ c d e, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1),
      ¬ (w.1 ∈ W c ∧ w.2.1 ∈ W d ∧ w.2.2 ∈ W e) →
      frontProjection (f z c w.1) = frontProjection (f z d w.2.1) →
      frontProjection (f z c w.1) = frontProjection (f z e w.2.2) →
      f z c w.1 = f z d w.2.1 ∨ f z c w.1 = f z e w.2.2 ∨ f z d w.2.1 = f z e w.2.2 := by
    refine eventually_all.2 fun c => eventually_all.2 fun d => eventually_all.2 fun e =>
      eventually_forall_of_prod_nhdsWithin
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) ?_
    rintro ⟨s, t, u⟩ ⟨hs, ht, hu⟩
    set I := Icc (0 : ℝ) 1
    have hrest := tendsto_pair_snd (l := l) (Y := ℝ × ℝ) I (I ×ˢ I) (s, t, u)
    have π₁ := tendsto_pair_fst (l := l) (Y := ℝ × ℝ) I (I ×ˢ I) (s, t, u)
    have π₂ := (tendsto_pair_fst (l := l) (Y := ℝ) I I (t, u)).comp hrest
    have π₃ := (tendsto_pair_snd (l := l) (Y := ℝ) I I (t, u)).comp hrest
    have hI : ∀ {a b : ℝ}, 𝓝[I ×ˢ I] (a, b) = 𝓝[I] a ×ˢ 𝓝[I] b := nhdsWithin_prod_eq ..
    have π₁₂ : Tendsto (fun x : Z × ℝ × ℝ × ℝ => (x.1, x.2.1, x.2.2.1))
        (l ×ˢ 𝓝[I ×ˢ (I ×ˢ I)] (s, t, u)) (l ×ˢ 𝓝[I ×ˢ I] (s, t)) := by
      rw [hI]
      exact tendsto_fst.prodMk (π₁.snd.prodMk π₂.snd)
    have π₁₃ : Tendsto (fun x : Z × ℝ × ℝ × ℝ => (x.1, x.2.1, x.2.2.2))
        (l ×ˢ 𝓝[I ×ˢ (I ×ˢ I)] (s, t, u)) (l ×ˢ 𝓝[I ×ˢ I] (s, u)) := by
      rw [hI]
      exact tendsto_fst.prodMk (π₁.snd.prodMk π₃.snd)
    have π₂₃ : Tendsto (fun x : Z × ℝ × ℝ × ℝ => (x.1, x.2.2.1, x.2.2.2))
        (l ×ˢ 𝓝[I ×ˢ (I ×ˢ I)] (s, t, u)) (l ×ˢ 𝓝[I ×ˢ I] (t, u)) := by
      rw [hI]
      exact tendsto_fst.prodMk (π₂.snd.prodMk π₃.snd)
    have v₁ := hl.tendsto_val (c := c) hs π₁
    have v₂ := hl.tendsto_val (c := d) ht π₂
    have v₃ := hl.tendsto_val (c := e) hu π₃
    by_cases hin : s ∈ W c ∧ t ∈ W d ∧ u ∈ W e
    · have : W c ×ˢ (W d ×ˢ W e) ∈ 𝓝[I ×ˢ (I ×ˢ I)] (s, t, u) :=
        nhdsWithin_le_nhds (((hW c).prod ((hW d).prod (hW e))).mem_nhds hin)
      filter_upwards [tendsto_snd.eventually_mem this] with x hx hn
      exact absurd ⟨hx.1, hx.2.1, hx.2.2⟩ hn
    by_cases hm₁ : frontProjection (γ₀ c s) = frontProjection (γ₀ d t)
    swap
    · filter_upwards [(((hP.tendsto _).comp v₁.fst_nhds).sub
        ((hP.tendsto _).comp v₂.fst_nhds)).eventually_ne (sub_ne_zero.2 hm₁)] with x hx _ he _
      exact absurd (sub_eq_zero.2 he) hx
    by_cases hm₂ : frontProjection (γ₀ c s) = frontProjection (γ₀ e u)
    swap
    · filter_upwards [(((hP.tendsto _).comp v₁.fst_nhds).sub
        ((hP.tendsto _).comp v₃.fst_nhds)).eventually_ne (sub_ne_zero.2 hm₂)] with x hx _ _ he
      exact absurd (sub_eq_zero.2 he) hx
    -- of two branches over the point one is immersed there
    have hpair : ∀ {a b : T.Component} {p q r : ℝ} {g : T.Component}, p ∈ I → q ∈ I → r ∈ I →
        frontProjection (γ₀ a p) = frontProjection (γ₀ g r) → γ₀ a p = γ₀ b q →
        ¬ (p ∈ W a ∧ q ∈ W b ∧ r ∈ W g) → frontProjection (deriv (γ₀ a) p) ≠ 0 := by
      intro a b p q r g hp hq hr hm he hin h0
      by_cases hpq : p ∈ W a ∧ q ∈ W b
      · have hrW : r ∉ W g := fun h => hin ⟨hpq.1, hpq.2, h⟩
        by_cases her : γ₀ a p = γ₀ g r
        · exact hout (Or.inr hrW) hp hr her h0
        · exact hg.transverse (a, p) (g, r) hp hr (fun h => hrW h.2) hm her
            (by simp [h0, Link.planeCross])
      · exact hout (not_and_or.1 hpq) hp hq he h0
    rcases hg.double (c, s) (d, t) (e, u) hs ht hu hin hm₁ hm₂ with he | he | he
    · filter_upwards [π₁₂.eventually (hnear c d s hs t ht he
        (hpair hs ht hu hm₂ he hin))] with x hx _ h _
      exact Or.inl (hx h)
    · filter_upwards [π₁₃.eventually (hnear c e s hs u hu he
        (hpair hs hu ht hm₁ he fun h => hin ⟨h.1, h.2.2, h.2.1⟩))] with x hx _ _ h
      exact Or.inr (Or.inl (hx h))
    · filter_upwards [π₂₃.eventually (hnear d e t ht u hu he
        (hpair ht hu hs hm₁.symm he fun h => hin ⟨h.2.2, h.1, h.2.1⟩))] with x hx _ h h'
      exact Or.inr (Or.inr (hx (h.symm.trans h')))
  filter_upwards [himm, htr, hdb] with z h₁ h₂ h₃
  exact ⟨fun c t ht hn => h₁ c t ⟨ht, hn⟩, fun p q hp hq => h₂ p.1 q.1 (p.2, q.2) ⟨hp, hq⟩,
    fun p q r hp hq hr => h₃ p.1 q.1 r.1 (p.2, q.2, r.2) ⟨hp, hq, hr⟩⟩

end Tangle

end Canon
