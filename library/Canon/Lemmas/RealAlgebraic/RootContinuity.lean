/-
Continuity of the roots of monic polynomials with continuous coefficients.
-/
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.Separation.Regular

/-!
# Continuity of roots

Let a family of monic real polynomials of one degree depend continuously on a parameter.  Near a
parameter every root of the polynomial stays close to a root, and on a connected set on which the
number of distinct complex roots is constant the distinct real roots are continuous functions
`ξ₀ < ξ₁ < ⋯` of the parameter.  These functions extend continuously to the points of the closure
near which the set is connected.

## Main results

* `RealAlgebraic.exists_root_near`: a root persists under small changes of the coefficients.
* `RealAlgebraic.exists_root_dist_lt`: a small value means a nearby root.
* `RealAlgebraic.exists_continuous_roots`: the ordered real roots over a connected set.
* `RealAlgebraic.exists_tendsto_of_isRoot`: the limit of a root function at a point of the
  closure.
-/

open Polynomial Topology Filter Set

namespace RealAlgebraic

variable {X : Type*} [TopologicalSpace X]

/-- A monic complex polynomial of degree `d ≥ 1` whose absolute value at `u` is below `ε ^ d` has
a root within `ε` of `u`. -/
theorem exists_root_dist_lt {p : ℂ[X]} (hp : p.Monic) {u : ℂ} {ε : ℝ}
    (hε : 0 < ε) (hu : ‖p.eval u‖ < ε ^ p.natDegree) : ∃ w, p.IsRoot w ∧ dist u w < ε := by
  by_contra hcon
  push Not at hcon
  have hs : p.Splits := IsAlgClosed.splits p
  have hcard : Multiset.card p.roots = p.natDegree := hs.natDegree_eq_card_roots.symm
  rw [hs.eval_eq_prod_roots_of_monic hp] at hu
  have hprod : ∀ m : Multiset ℂ, (∀ w ∈ m, ε ≤ ‖u - w‖) →
      ε ^ Multiset.card m ≤ ‖(m.map (u - ·)).prod‖ := fun m => by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      intro hle
      rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact mul_le_mul (hle a (Multiset.mem_cons_self a s))
        (ih fun w hw => hle w (Multiset.mem_cons_of_mem hw)) (by positivity) (norm_nonneg _)
  have h := hprod p.roots fun w hw => by
    rw [← dist_eq_norm]
    exact hcon w (isRoot_of_mem_roots hw)
  rw [hcard] at h
  exact (lt_irrefl _) (lt_of_le_of_lt h hu)

/-- Evaluation of a family of polynomials of degree at most `d` with continuous coefficients is
continuous jointly in the parameter and the variable. -/
theorem continuous_eval_prod {K : Type*} [NormedField K] {F : X → K[X]} {d : ℕ}
    (hd : ∀ s, (F s).natDegree ≤ d) (hF : ∀ k, Continuous fun s => (F s).coeff k) :
    Continuous fun p : X × K => (F p.1).eval p.2 := by
  simp only [fun p : X × K => Polynomial.eval_eq_sum_range' (n := d + 1) (p := F p.1)
    (lt_of_le_of_lt (hd p.1) d.lt_succ_self) p.2]
  exact continuous_finsetSum _ fun k _ =>
    ((hF k).comp continuous_fst).mul (continuous_snd.pow k)

/-- A root of a member of a continuous family of monic polynomials of one degree persists: the
members nearby have a root nearby. -/
theorem exists_root_near {F : X → ℂ[X]} {d : ℕ} (hm : ∀ s, (F s).Monic)
    (hd : ∀ s, (F s).natDegree = d) (hF : ∀ k, Continuous fun s => (F s).coeff k) {s₀ : X}
    {z : ℂ} (hz : (F s₀).IsRoot z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 s₀, ∃ w, (F s).IsRoot w ∧ dist z w < ε := by
  have hc : Continuous fun s => (F s).eval z :=
    (continuous_eval_prod (fun s => (hd s).le) hF).comp (continuous_id.prodMk continuous_const)
  have ht := (hc.norm.tendsto s₀)
  rw [hz.eq_zero, norm_zero] at ht
  filter_upwards [ht.eventually_lt_const (show (0 : ℝ) < ε ^ d by positivity)] with s hs
  exact exists_root_dist_lt (hm s) hε (by rw [hd s]; exact hs)

/-- The number of distinct complex roots of a real polynomial. -/
noncomputable def rootCount (p : ℝ[X]) : ℕ :=
  (p.map (algebraMap ℝ ℂ)).roots.toFinset.card

variable {Q : X → ℝ[X]} {d : ℕ}

/-- The complexification of a continuous family of monic real polynomials is one. -/
theorem map_family (hm : ∀ s, (Q s).Monic) (hd : ∀ s, (Q s).natDegree = d)
    (hQ : ∀ k, Continuous fun s => (Q s).coeff k) :
    (∀ s, ((Q s).map (algebraMap ℝ ℂ)).Monic) ∧
      (∀ s, ((Q s).map (algebraMap ℝ ℂ)).natDegree = d) ∧
        ∀ k, Continuous fun s => ((Q s).map (algebraMap ℝ ℂ)).coeff k := by
  refine ⟨fun s => (hm s).map _, fun s => ?_, fun k => ?_⟩
  · rw [(hm s).natDegree_map, hd s]
  · simp only [coeff_map]
    exact Complex.continuous_ofReal.comp (hQ k)

theorem isRoot_map_ofReal_iff {p : ℝ[X]} {u : ℝ} :
    (p.map (algebraMap ℝ ℂ)).IsRoot (u : ℂ) ↔ p.IsRoot u := by
  rw [IsRoot.def, IsRoot.def, ← Complex.coe_algebraMap, Polynomial.eval_map,
    Polynomial.eval₂_at_apply]
  simp

theorem isRoot_map_conj {p : ℝ[X]} {w : ℂ} (hw : (p.map (algebraMap ℝ ℂ)).IsRoot w) :
    (p.map (algebraMap ℝ ℂ)).IsRoot ((starRingEnd ℂ) w) := by
  rw [IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hw ⊢
  rw [Polynomial.aeval_conj, hw, map_zero]

/-- Finitely many points have a common separation radius. -/
theorem exists_separation {M : Type*} [MetricSpace M] (S : Finset M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → δ ≤ dist a b := by
  classical
  rcases ((S ×ˢ S).filter fun p => p.1 ≠ p.2).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun a ha b hb hab => ?_⟩
    have : (a, b) ∈ (S ×ˢ S).filter fun p => p.1 ≠ p.2 := by simp [ha, hb, hab]
    simp [h] at this
  · obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _ (fun p => dist p.1 p.2) h
    exact ⟨dist p.1 p.2, dist_pos.2 (Finset.mem_filter.1 hp).2,
      fun a ha b hb hab => hmin (a, b) (by simp [ha, hb, hab])⟩

/-- Near a parameter at which the number of distinct complex roots is the same, every small disc
around a root holds exactly one root, and there is no other. -/
theorem eventually_root_unique (hm : ∀ s, (Q s).Monic) (hd : ∀ s, (Q s).natDegree = d)
    (hQ : ∀ k, Continuous fun s => (Q s).coeff k) {C : Set X} {r : ℕ}
    (hr : ∀ s ∈ C, rootCount (Q s) = r) {s₀ : X} (hs₀ : s₀ ∈ C) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ δ → ∀ᶠ s in 𝓝[C] s₀,
      (∀ z, ((Q s₀).map (algebraMap ℝ ℂ)).IsRoot z →
        ∃! w, ((Q s).map (algebraMap ℝ ℂ)).IsRoot w ∧ dist z w < ε) ∧
      ∀ w, ((Q s).map (algebraMap ℝ ℂ)).IsRoot w →
        ∃ z, ((Q s₀).map (algebraMap ℝ ℂ)).IsRoot z ∧ dist z w < ε := by
  classical
  obtain ⟨hm', hd', hQ'⟩ := map_family hm hd hQ
  set Z := ((Q s₀).map (algebraMap ℝ ℂ)).roots.toFinset with hZ
  have hZmem : ∀ z, z ∈ Z ↔ ((Q s₀).map (algebraMap ℝ ℂ)).IsRoot z := fun z => by
    rw [hZ, Multiset.mem_toFinset, mem_roots (hm' s₀).ne_zero]
  obtain ⟨δ, hδ, hsep⟩ := exists_separation Z
  refine ⟨δ / 2, by positivity, fun ε hε hεδ => ?_⟩
  have hev : ∀ᶠ s in 𝓝[C] s₀, ∀ z ∈ Z, ∃ w,
      ((Q s).map (algebraMap ℝ ℂ)).IsRoot w ∧ dist z w < ε :=
    (eventually_all_finset Z).2 fun z hz =>
      (exists_root_near hm' hd' hQ' ((hZmem z).1 hz) hε).filter_mono inf_le_left
  filter_upwards [hev, self_mem_nhdsWithin] with s hs hsC
  choose! f hf using hs
  have hinj : Set.InjOn f Z := fun a ha b hb hab => by
    by_contra hne
    have h1 := (hf a ha).2
    have h2 := (hf b hb).2
    rw [← hab] at h2
    have := hsep a ha b hb hne
    linarith [dist_triangle_right a b (f a)]
  have himage : Z.image f = ((Q s).map (algebraMap ℝ ℂ)).roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
      rw [Multiset.mem_toFinset, mem_roots (hm' s).ne_zero]
      exact (hf z hz).1
    · rw [Finset.card_image_of_injOn hinj]
      exact ((hr s hsC).trans (hr s₀ hs₀).symm).le
  have hall : ∀ w, ((Q s).map (algebraMap ℝ ℂ)).IsRoot w → ∃ z ∈ Z, f z = w := fun w hw => by
    rw [← Finset.mem_image, himage, Multiset.mem_toFinset, mem_roots (hm' s).ne_zero]
    exact hw
  refine ⟨fun z hz => ⟨f z, hf z ((hZmem z).2 hz), fun w hw => ?_⟩, fun w hw => ?_⟩
  · obtain ⟨z', hz', rfl⟩ := hall w hw.1
    by_cases hzz : z' = z
    · rw [hzz]
    · have := hsep z' hz' z ((hZmem z).2 hz) hzz
      linarith [dist_triangle_right z' z (f z'), (hf z' hz').2, hw.2]
  · obtain ⟨z, hz, rfl⟩ := hall w hw
    exact ⟨z, (hZmem z).1 hz, (hf z hz).2⟩

/-- The finite set of real roots of a real polynomial. -/
noncomputable def realRoots (p : ℝ[X]) : Finset ℝ :=
  p.roots.toFinset

theorem mem_realRoots {p : ℝ[X]} (hp : p.Monic) {u : ℝ} : u ∈ realRoots p ↔ p.IsRoot u := by
  rw [realRoots, Multiset.mem_toFinset, mem_roots hp.ne_zero]

/-- Near a parameter at which the number of distinct complex roots is the same, the distinct real
roots are as many, and their increasing enumerations are close. -/
theorem eventually_realRoots (hm : ∀ s, (Q s).Monic) (hd : ∀ s, (Q s).natDegree = d)
    (hQ : ∀ k, Continuous fun s => (Q s).coeff k) {C : Set X} {r : ℕ}
    (hr : ∀ s ∈ C, rootCount (Q s) = r) {s₀ : X} (hs₀ : s₀ ∈ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[C] s₀, ∃ h : (realRoots (Q s)).card = (realRoots (Q s₀)).card,
      ∀ i, dist ((realRoots (Q s)).orderEmbOfFin h i)
        ((realRoots (Q s₀)).orderEmbOfFin rfl i) < ε := by
  classical
  obtain ⟨δ, hδ, hev⟩ := eventually_root_unique hm hd hQ hr hs₀
  obtain ⟨hm', -, -⟩ := map_family hm hd hQ
  obtain ⟨δ₁, hδ₁, hsep₁⟩ := exists_separation (realRoots (Q s₀))
  obtain ⟨δ₂, hδ₂, hsep₂⟩ : ∃ δ₂ > 0, ∀ z, ((Q s₀).map (algebraMap ℝ ℂ)).IsRoot z →
      z.im ≠ 0 → δ₂ ≤ |z.im| := by
    set T := ((Q s₀).map (algebraMap ℝ ℂ)).roots.toFinset.filter fun z => z.im ≠ 0 with hT
    have hTmem : ∀ z, ((Q s₀).map (algebraMap ℝ ℂ)).IsRoot z → z.im ≠ 0 → z ∈ T :=
      fun z hz hne => by
        rw [hT, Finset.mem_filter, Multiset.mem_toFinset, mem_roots (hm' s₀).ne_zero]
        exact ⟨hz, hne⟩
    rcases T.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun z hz hne => ?_⟩
      have : z ∈ T := hTmem z hz hne
      simp [h] at this
    · obtain ⟨p, hp, hmin⟩ := T.exists_min_image (fun z => |z.im|) h
      exact ⟨|p.im|, abs_pos.2 (Finset.mem_filter.1 hp).2,
        fun z hz hne => hmin z (hTmem z hz hne)⟩
  set η := min (min ε δ) (min (δ₁ / 2) δ₂) with hη
  have hηpos : 0 < η := by positivity
  have hη1 : η ≤ ε := le_trans (min_le_left _ _) (min_le_left _ _)
  have hη2 : η ≤ δ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hη3 : η ≤ δ₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη4 : η ≤ δ₂ := le_trans (min_le_right _ _) (min_le_right _ _)
  filter_upwards [hev η hηpos hη2] with s hs
  obtain ⟨huniq, hcov⟩ := hs
  set e := (realRoots (Q s₀)).orderEmbOfFin rfl with he
  have heroot : ∀ i, (Q s₀).IsRoot (e i) := fun i =>
    (mem_realRoots (hm s₀)).1 (Finset.orderEmbOfFin_mem _ rfl i)
  have hex : ∀ i, ∃ u : ℝ, (Q s).IsRoot u ∧ dist (e i) u < η := fun i => by
    obtain ⟨w, ⟨hw, hwd⟩, hu⟩ := huniq (e i : ℂ) (isRoot_map_ofReal_iff.2 (heroot i))
    have hwre : (starRingEnd ℂ) w = w := hu _ ⟨isRoot_map_conj hw, by
      rwa [show ((e i : ℝ) : ℂ) = (starRingEnd ℂ) (e i : ℂ) from (Complex.conj_ofReal _).symm,
        Complex.dist_conj_conj]⟩
    obtain ⟨u, rfl⟩ := Complex.conj_eq_iff_real.1 hwre
    refine ⟨u, isRoot_map_ofReal_iff.1 hw, ?_⟩
    rwa [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm] at hwd
  choose g hg using hex
  have hmono : StrictMono g := fun i j hij => by
    have h1 : e i < e j := e.strictMono hij
    have h2 := hsep₁ _ (Finset.orderEmbOfFin_mem _ rfl i) _ (Finset.orderEmbOfFin_mem _ rfl j) h1.ne
    have h3 := (hg i).2
    have h4 := (hg j).2
    rw [← he, Real.dist_eq, abs_of_neg (sub_neg.2 h1)] at h2
    rw [Real.dist_eq, abs_lt] at h3 h4
    linarith
  have himg : Finset.univ.image g = realRoots (Q s) := by
    refine Finset.Subset.antisymm (fun u hu => ?_) fun u hu => ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      exact (mem_realRoots (hm s)).2 (hg i).1
    · have hu' := isRoot_map_ofReal_iff.2 ((mem_realRoots (hm s)).1 hu)
      obtain ⟨z, hz, hzd⟩ := hcov _ hu'
      have him : z.im = 0 := by
        by_contra hne
        have h := hsep₂ z hz hne
        have h' : |z.im| ≤ dist z (u : ℂ) := by
          rw [dist_eq_norm]
          simpa using Complex.abs_im_le_norm (z - u)
        linarith
      obtain ⟨v, rfl⟩ : ∃ v : ℝ, z = v := ⟨z.re, Complex.ext rfl (by simp [him])⟩
      obtain ⟨i, hi⟩ : ∃ i, e i = v := by
        have : v ∈ Set.range e := by
          rw [he, Finset.range_orderEmbOfFin]
          exact (mem_realRoots (hm s₀)).2 (isRoot_map_ofReal_iff.1 hz)
        exact this
      refine Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩
      have h5 := (huniq _ hz).unique (y₁ := (g i : ℂ)) (y₂ := (u : ℂ))
        ⟨isRoot_map_ofReal_iff.2 (hg i).1, by
          rw [← hi, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
          exact (hg i).2⟩ ⟨hu', hzd⟩
      exact Complex.ofReal_injective h5
  have hcard : (realRoots (Q s)).card = (realRoots (Q s₀)).card := by
    rw [← himg, Finset.card_image_of_injective _ hmono.injective, Finset.card_univ,
      Fintype.card_fin]
  refine ⟨hcard, fun i => ?_⟩
  rw [← Finset.orderEmbOfFin_unique hcard (fun j => himg ▸ Finset.mem_image_of_mem g
    (Finset.mem_univ j)) hmono, dist_comm]
  exact lt_of_lt_of_le (hg i).2 hη1

/-- **The real roots over a connected set.**  If the number of distinct complex roots is constant
on a connected set, the distinct real roots form continuous functions there, listed increasingly. -/
theorem exists_continuous_roots (hm : ∀ s, (Q s).Monic) (hd : ∀ s, (Q s).natDegree = d)
    (hQ : ∀ k, Continuous fun s => (Q s).coeff k) {C : Set X} (hC : IsPreconnected C) {r : ℕ}
    (hr : ∀ s ∈ C, rootCount (Q s) = r) :
    ∃ (k : ℕ) (ξ : Fin k → X → ℝ), (∀ i, ContinuousOn (ξ i) C) ∧
      ∀ s ∈ C, StrictMono (fun i => ξ i s) ∧ ∀ u, (Q s).IsRoot u ↔ ∃ i, ξ i s = u := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | ⟨s₁, hs₁⟩
  · exact ⟨0, fun i => i.elim0, fun i => i.elim0, fun s hs => hs.elim⟩
  set k := (realRoots (Q s₁)).card with hk
  have hcard : ∀ s ∈ C, (realRoots (Q s)).card = k := by
    have hloc : ContinuousOn (fun s => (realRoots (Q s)).card) C := fun s₀ hs₀ => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_realRoots hm hd hQ hr hs₀ one_pos] with s hs
      exact hs.1.symm
    exact fun s hs => hC.constant hloc hs hs₁
  refine ⟨k, fun i s => if h : (realRoots (Q s)).card = k then
    (realRoots (Q s)).orderEmbOfFin h i else 0, fun i s₀ hs₀ => ?_, fun s hs => ⟨?_, fun u => ?_⟩⟩
  · rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_realRoots hm hd hQ hr hs₀ hε, self_mem_nhdsWithin] with s hs hsC
    obtain ⟨h, hh⟩ := hs
    rw [dif_pos (hcard s hsC), dif_pos (hcard s₀ hs₀)]
    have := hh (Fin.cast (hcard s₀ hs₀).symm i)
    convert this using 2 <;> (apply Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.2; simp)
  · simp only [dif_pos (hcard s hs)]
    exact OrderEmbedding.strictMono _
  · simp only [dif_pos (hcard s hs)]
    rw [← mem_realRoots (hm s), ← Finset.mem_coe, ← Finset.range_orderEmbOfFin _ (hcard s hs),
      Set.mem_range]

/-- **The limit of a root.**  At a point near which the set is connected and in its closure, a
continuous root function tends to a root. -/
theorem exists_tendsto_of_isRoot (hm : ∀ s, (Q s).Monic) (hd : ∀ s, (Q s).natDegree = d)
    (hQ : ∀ k, Continuous fun s => (Q s).coeff k) {C : Set X} {f : X → ℝ}
    (hf : ContinuousOn f C) (hroot : ∀ s ∈ C, (Q s).IsRoot (f s)) {x : X} (hx : x ∈ closure C)
    (hconn : ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ C)) :
    ∃ y, (Q x).IsRoot y ∧ Tendsto f (𝓝[C] x) (𝓝 y) := by
  classical
  obtain ⟨hm', hd', hQ'⟩ := map_family hm hd hQ
  have hne : (𝓝[C] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  obtain ⟨s₁, hs₁⟩ := closure_nonempty_iff.1 ⟨x, hx⟩
  have hd0 : 0 < d := by
    by_contra h
    have h1 : Q s₁ = 1 := (hm s₁).natDegree_eq_zero.1 (by rw [hd s₁]; omega)
    have h2 := hroot s₁ hs₁
    simp [h1] at h2
  set R := ((Q x).map (algebraMap ℝ ℂ)).roots.toFinset with hR
  obtain ⟨δ, hδ, hsep⟩ := exists_separation R
  have hbound : ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ s in 𝓝[C] x, |f s| ≤ B := by
    refine ⟨(∑ k ∈ Finset.range d, |(Q x).coeff k|) + 2, ?_, ?_⟩
    · linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range d) => abs_nonneg ((Q x).coeff k)]
    · have hc : Continuous fun s => ∑ k ∈ Finset.range d, |(Q s).coeff k| :=
        continuous_finsetSum _ fun k _ => (hQ k).abs
      filter_upwards [((hc.tendsto x).mono_left nhdsWithin_le_nhds).eventually_lt_const
        (lt_add_one _), self_mem_nhdsWithin] with s hs hsC
      set A := ∑ k ∈ Finset.range d, |(Q s).coeff k| with hA
      by_contra hlarge
      rw [not_le] at hlarge
      have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => abs_nonneg _
      have hu1 : 1 ≤ |f s| := by linarith
      have hz := (hroot s hsC).eq_zero
      rw [Polynomial.eval_eq_sum_range, hd s, Finset.sum_range_succ,
        show (Q s).coeff d = 1 from hd s ▸ (hm s).coeff_natDegree, one_mul] at hz
      obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
      have hle : |f s| ^ (m + 1) ≤ A * |f s| ^ m := by
        calc |f s| ^ (m + 1)
            = |∑ k ∈ Finset.range (m + 1), (Q s).coeff k * f s ^ k| := by
              rw [← abs_pow, eq_neg_of_add_eq_zero_right hz, abs_neg]
          _ ≤ ∑ k ∈ Finset.range (m + 1), |(Q s).coeff k * f s ^ k| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range (m + 1), |(Q s).coeff k| * |f s| ^ m := by
              refine Finset.sum_le_sum fun k hk => ?_
              rw [abs_mul, abs_pow]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1
                (Nat.le_of_lt_succ (Finset.mem_range.1 hk))) (abs_nonneg _)
          _ = A * |f s| ^ m := by rw [hA, Finset.sum_mul]
      rw [pow_succ'] at hle
      have := le_of_mul_le_mul_right hle (pow_pos (by linarith : (0 : ℝ) < |f s|) m)
      linarith
  obtain ⟨B, hB1, hB⟩ := hbound
  have hnear : ∀ ε, 0 < ε → ∀ᶠ s in 𝓝[C] x, ∃ z ∈ R, dist (f s : ℂ) z < ε := by
    intro ε hε
    obtain ⟨η, hη, hηε⟩ : ∃ η > 0, η = ε ^ d := ⟨ε ^ d, by positivity, rfl⟩
    set g : X → ℝ := fun s => ∑ k ∈ Finset.range (d + 1), |(Q x).coeff k - (Q s).coeff k| * B ^ k
      with hg
    have hgc : Continuous g := continuous_finsetSum _ fun k _ =>
      (continuous_const.sub (hQ k)).abs.mul continuous_const
    have hg0 : g x = 0 := by simp [hg]
    have ht := (hgc.tendsto x).mono_left (nhdsWithin_le_nhds (s := C))
    rw [hg0] at ht
    filter_upwards [hB, ht.eventually_lt_const hη, self_mem_nhdsWithin] with s hsB hsg hsC
    have hev : |(Q x).eval (f s)| ≤ g s := by
      have e : (Q x).eval (f s) = (Q x).eval (f s) - (Q s).eval (f s) := by
        rw [(hroot s hsC).eq_zero, sub_zero]
      rw [e, Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, hd x, hd s,
        ← Finset.sum_sub_distrib, hg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [← sub_mul, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hsB k) (abs_nonneg _)
    have hn : ‖((Q x).map (algebraMap ℝ ℂ)).eval (f s : ℂ)‖ < ε ^ d := by
      rw [← Complex.coe_algebraMap, Polynomial.eval_map, Polynomial.eval₂_at_apply,
        Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs, ← hηε]
      exact lt_of_le_of_lt hev hsg
    obtain ⟨w, hw, hwd⟩ := exists_root_dist_lt (hm' x) hε
      (by rw [hd' x]; exact hn)
    exact ⟨w, by rw [hR, Multiset.mem_toFinset, mem_roots (hm' x).ne_zero]; exact hw, hwd⟩
  have hsame : ∃ z ∈ R, ∀ᶠ s in 𝓝[C] x, dist (f s : ℂ) z < δ / 2 := by
    obtain ⟨U, hU, hUs⟩ :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hnear (δ / 2) (by positivity))
    obtain ⟨V, hV, hVU, hVc⟩ := hconn U hU
    obtain ⟨s, hsV, hsC⟩ := mem_closure_iff_nhds.1 hx V hV
    obtain ⟨z, hz, hzd⟩ := hUs ⟨hVU hsV, hsC⟩
    refine ⟨z, hz, mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨V, hV, fun t ht => ?_⟩⟩
    have himg : IsPreconnected ((fun t => (f t : ℂ)) '' (V ∩ C)) :=
      hVc.image _ (Complex.continuous_ofReal.comp_continuousOn (hf.mono inter_subset_right))
    by_contra hfar
    obtain ⟨z', hz', hzd'⟩ := hUs ⟨hVU ht.1, ht.2⟩
    have hzz : z' ≠ z := fun h => hfar (h ▸ hzd')
    obtain ⟨p, hp, hp1, hp2⟩ := himg (Metric.ball z (δ / 2))
      (⋃ a ∈ R.erase z, Metric.ball a (δ / 2)) Metric.isOpen_ball
      (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
      (by
        rintro _ ⟨t, ht, rfl⟩
        obtain ⟨a, ha, had⟩ := hUs ⟨hVU ht.1, ht.2⟩
        by_cases h : a = z
        · exact Or.inl (h ▸ had)
        · exact Or.inr (mem_iUnion₂.2 ⟨a, Finset.mem_erase.2 ⟨h, ha⟩, had⟩))
      ⟨_, mem_image_of_mem _ ⟨hsV, hsC⟩, hzd⟩
      ⟨_, mem_image_of_mem _ ht, mem_iUnion₂.2 ⟨z', Finset.mem_erase.2 ⟨hzz, hz'⟩, hzd'⟩⟩
    obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.1 hp2
    obtain ⟨haz, haR⟩ := Finset.mem_erase.1 ha
    rw [Metric.mem_ball] at hp1 hpa
    linarith [hsep a haR z hz haz, dist_triangle_left a z p]
  obtain ⟨z, hz, hzev⟩ := hsame
  have htend : Tendsto (fun s => (f s : ℂ)) (𝓝[C] x) (𝓝 z) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hnear (min ε (δ / 2)) (by positivity), hzev] with s hs hs'
    obtain ⟨a, ha, had⟩ := hs
    have : a = z := by
      by_contra hne
      linarith [hsep a ha z hz hne, dist_triangle_left a z (f s : ℂ), min_le_right ε (δ / 2)]
    subst this
    exact lt_of_lt_of_le had (min_le_left _ _)
  have him : z.im = 0 := by
    refine tendsto_nhds_unique ((Complex.continuous_im.tendsto z).comp htend) ?_
    simp [Function.comp_def]
  have hzreal : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
  refine ⟨z.re, isRoot_map_ofReal_iff.1 ?_, ?_⟩
  · rw [← hzreal]
    rwa [hR, Multiset.mem_toFinset, mem_roots (hm' x).ne_zero] at hz
  · simpa [Function.comp_def] using (Complex.continuous_re.tendsto z).comp htend

end RealAlgebraic
