import Canon.Other.Proofs.Lemmas.Knot.Tangle.ProjectionCode
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.Endpoints

/-!
# Codes of reparametrised tangles

Renumbering the components of a tangle, running through them with other parameters and changing
the heights by an increasing map keep the code of its projection.
-/

noncomputable section

open Set Function
open scoped ContDiff
open Canon.Link (planeCross)

namespace Canon

namespace Tangle

variable {n m : ℕ} {T T' : Tangle n m}

lemma domain_subset_paramSet (T : Tangle n m) (c : T.Component) :
    T.domain c ⊆ T.paramSet c := by
  cases c
  exacts [subset_rfl, subset_univ _]

lemma uniqueDiffOn_paramSet (T : Tangle n m) (c : T.Component) :
    UniqueDiffOn ℝ (T.paramSet c) := by
  cases c
  exacts [uniqueDiffOn_Icc zero_lt_one, uniqueDiffOn_univ]

lemma shadow_add_period {c : T.Component} {k : ℤ} (hk : T.IsPeriod c k) (t : ℝ) :
    T.shadow c (t + k) = T.shadow c t := by
  simp only [shadow, T.curve_add_period hk]

lemma deriv_shadow_add_period {c : T.Component} {k : ℤ} (hk : T.IsPeriod c k) (t : ℝ) :
    deriv (T.shadow c) (t + k) = deriv (T.shadow c) t := by
  rw [← deriv_comp_add_const]
  simp only [shadow_add_period hk]

/-- The parameter in the domain of the point of a parameter. -/
def reduce (c : T.Component) (t : ℝ) : ℝ := c.elim (fun _ => t) fun _ => Int.fract t

lemma exists_reduce_eq_add (c : T.Component) (t : ℝ) :
    ∃ j : ℤ, T.IsPeriod c j ∧ reduce c t = t + j := by
  rcases c with i | i
  · exact ⟨0, rfl, by simp [reduce]⟩
  · exact ⟨-⌊t⌋, trivial, by simp [reduce, Int.fract, sub_eq_add_neg]⟩

lemma reduce_mem_domain {c : T.Component} {t : ℝ} (ht : t ∈ T.paramSet c) :
    reduce c t ∈ T.domain c := by
  rcases c with i | i
  exacts [ht, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩]

end Tangle

open Tangle in
/-- A code of a projection is also one of every tangle with the same components, in other
parameters running the same way, at heights changed by an increasing map that keeps `0` and
`1`. -/
theorem VirtualTangleDiagram.IsProjectionOf.of_reparam {n m : ℕ} {D : VirtualTangleDiagram (n + m)}
    {T T' : Tangle n m} (h : D.IsProjectionOf T) {γ : ℝ → ℝ} (hγ : Differentiable ℝ γ)
    (hγ' : ∀ x, 0 < deriv γ x) (hγ₀ : γ 0 = 0) (hγ₁ : γ 1 = 1)
    (e : Fin T.numArcs ≃ Fin T'.numArcs) (f : Fin T.numCircles ≃ Fin T'.numCircles)
    (g : Fin T.numArcs → IntervalReparam) (k : Fin T.numCircles → CircleReparam)
    (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T'.arc (e i) ((g i).toFun t) = Canon.mapHeight γ (T.arc i t))
    (hc : ∀ i t, T'.circle (f i) ((k i).toFun t) = Canon.mapHeight γ (T.circle i t)) :
    D.IsProjectionOf T' := by
  let σ : T.Component ≃ T'.Component := e.sumCongr f
  let φ : T.Component → ℝ → ℝ := Sum.elim (fun i => (g i).toFun) fun i => (k i).toFun
  let P : ℝ × ℝ → ℝ × ℝ := fun z => (z.1, γ z.2)
  have hP : Injective P := fun z w h => Prod.ext (congrArg Prod.fst h :)
    ((strictMono_of_deriv_pos hγ').injective (congrArg Prod.snd h :))
  have hφd : ∀ c, Differentiable ℝ (φ c) ∧ (∀ t, 0 < deriv (φ c) t) ∧ Surjective (φ c) := by
    rintro (i | i)
    exacts [⟨(g i).differentiable, (g i).deriv_pos, (g i).surjective⟩,
      ⟨(k i).smooth.differentiable (by simp), (k i).deriv_pos, (k i).surjective⟩]
  have hmono : ∀ c, StrictMono (φ c) := fun c => strictMono_of_deriv_pos (hφd c).2.1
  have hperiod : ∀ c j, T'.IsPeriod (σ c) j ↔ T.IsPeriod c j := by
    rintro (i | i) j <;> simp [σ, IsPeriod]
  have hshift : ∀ c j, T.IsPeriod c j → ∀ t, φ c (t + (j : ℝ)) = φ c t + j := by
    rintro (i | i) j hj t
    · simp [show j = 0 from hj]
    · exact (k i).map_add_int t j
  have hfix : ∀ i, (g i).toFun 0 = 0 ∧ (g i).toFun 1 = 1 := fun i =>
    ⟨(g i).map_zero, (g i).map_one⟩
  have hmem : ∀ c, ∀ t ∈ T.paramSet c, φ c t ∈ T'.paramSet (σ c) := by
    rintro (i | i) t ht
    exacts [(g i).mem_Icc ht, trivial]
  have hval : ∀ c, ∀ t ∈ T.paramSet c,
      T'.curve (σ c) (φ c t) = Canon.mapHeight γ (T.curve c t) := by
    rintro (i | i) t ht
    exacts [ha i t ht, hc i t]
  have hsh : ∀ c, ∀ t ∈ T.paramSet c, T'.shadow (σ c) (φ c t) = P (T.shadow c t) :=
    fun c t ht => by simp [Tangle.shadow, P, hval c t ht]
  have hder : ∀ c, ∀ t ∈ T.paramSet c, deriv (φ c) t • deriv (T'.shadow (σ c)) (φ c t) =
      ((deriv (T.shadow c) t).1, deriv γ (T.shadow c t).2 * (deriv (T.shadow c) t).2) := by
    intro c t ht
    have d₁ : Differentiable ℝ (T.shadow c) := T.shadow_eq c ▸
      frontProjection.differentiable.comp ((T.contDiff_curve c).differentiable (by simp))
    have d₂ : Differentiable ℝ (T'.shadow (σ c)) := T'.shadow_eq (σ c) ▸
      frontProjection.differentiable.comp ((T'.contDiff_curve _).differentiable (by simp))
    have h₁ : HasDerivWithinAt (fun s => T'.shadow (σ c) (φ c s))
        (deriv (φ c) t • deriv (T'.shadow (σ c)) (φ c t)) (T.paramSet c) t :=
      ((d₂ _).hasDerivAt.scomp t ((hφd c).1 t).hasDerivAt).hasDerivWithinAt
    have h₂ : HasDerivWithinAt (fun s => P (T.shadow c s))
        ((deriv (T.shadow c) t).1, deriv γ (T.shadow c t).2 * (deriv (T.shadow c) t).2)
        (T.paramSet c) t :=
      (HasDerivAt.prodMk (hasFDerivAt_fst.comp_hasDerivAt t (d₁ t).hasDerivAt)
        ((hγ _).hasDerivAt.comp t
          (hasFDerivAt_snd.comp_hasDerivAt t (d₁ t).hasDerivAt))).hasDerivWithinAt
    exact (T.uniqueDiffOn_paramSet c t ht).eq_deriv _ h₁
      (h₂.congr (fun s hs => hsh c s hs) (hsh c t ht))
  have hne : ∀ c, ∀ t ∈ T.paramSet c, deriv (φ c) t ≠ 0 := fun c t _ => ((hφd c).2.1 t).ne'
  have hcross : ∀ c d, ∀ s ∈ T.paramSet c, ∀ t ∈ T.paramSet d,
      T.shadow c s = T.shadow d t →
      deriv (φ c) s * deriv (φ d) t * planeCross (deriv (T'.shadow (σ c)) (φ c s))
        (deriv (T'.shadow (σ d)) (φ d t)) =
      deriv γ (T.shadow c s).2 * planeCross (deriv (T.shadow c) s) (deriv (T.shadow d) t) := by
    intro c d s hs t ht hm
    have e₁ := Prod.ext_iff.1 (hder c s hs)
    have e₂ := Prod.ext_iff.1 (hder d t ht)
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← hm] at e₁ e₂
    simp only [Link.planeCross]
    linear_combination (deriv γ (T.shadow c s).2 * (deriv (T.shadow d) t).2) * e₁.1 +
      (deriv (φ c) s * (deriv (T'.shadow (σ c)) (φ c s)).1) * e₂.2 -
      (deriv (T.shadow d) t).1 * e₁.2 -
      (deriv (φ c) s * (deriv (T'.shadow (σ c)) (φ c s)).2) * e₂.1
  -- the move of parameters
  let N : T.Component × ℝ → T'.Component × ℝ := fun p => (σ p.1, reduce (σ p.1) (φ p.1 p.2))
  have hN : ∀ p : T.Component × ℝ, p.2 ∈ T.paramSet p.1 → (N p).2 ∈ T'.domain (N p).1 ∧
      ∃ j, T'.IsPeriod (σ p.1) j ∧ (N p).2 = φ p.1 p.2 + j := fun p hp =>
    ⟨reduce_mem_domain (hmem _ _ hp), exists_reduce_eq_add _ _⟩
  have hNsh : ∀ p : T.Component × ℝ, p.2 ∈ T.paramSet p.1 →
      T'.shadow (N p).1 (N p).2 = P (T.shadow p.1 p.2) ∧
      deriv (T'.shadow (N p).1) (N p).2 = deriv (T'.shadow (σ p.1)) (φ p.1 p.2) ∧
      T'.curve (N p).1 (N p).2 1 = T.curve p.1 p.2 1 := fun p hp => by
    obtain ⟨-, j, hj, e⟩ := hN p hp
    rw [e]
    refine ⟨(shadow_add_period hj _).trans (hsh _ _ hp), deriv_shadow_add_period hj _, ?_⟩
    rw [T'.curve_add_period hj, hval _ _ hp, mapHeight_one]
  have hNmeets : ∀ p q : T.Component × ℝ, p.2 ∈ T.paramSet p.1 → q.2 ∈ T.paramSet q.1 →
      (T'.Meets (N p) (N q) ↔ T.Meets p q) := fun p q hp hq => by
    show T'.shadow _ _ = T'.shadow _ _ ↔ _
    rw [(hNsh p hp).1, (hNsh q hq).1, hP.eq_iff]
    rfl
  have hNinj : ∀ p q : T.Component × ℝ, p.2 ∈ T.domain p.1 → q.2 ∈ T.domain q.1 →
      N p = N q → p = q := by
    intro p q hp hq he
    obtain ⟨hσ, he₂⟩ := Prod.ext_iff.1 he
    obtain ⟨-, j, hj, ej⟩ := hN p (T.domain_subset_paramSet _ hp)
    obtain ⟨-, l, hl, el⟩ := hN q (T.domain_subset_paramSet _ hq)
    obtain ⟨c, s⟩ := p
    obtain ⟨d, t⟩ := q
    obtain rfl : c = d := σ.injective hσ
    have hper := ((hperiod c l).1 hl).add ((hperiod c j).1 hj).neg
    have : φ c s = φ c (t + ((l + -j : ℤ) : ℝ)) := by
      rw [hshift c _ hper]
      push_cast
      linarith [show reduce (σ c) (φ c s) = reduce (σ c) (φ c t) from he₂]
    refine Prod.ext rfl (eq_of_mem_domain hp hq ((hmono c).injective this) fun a ha => ?_)
    subst ha
    exact hper
  have hNsurj : ∀ q : T'.Component × ℝ, q.2 ∈ T'.domain q.1 →
      ∃ p : T.Component × ℝ, p.2 ∈ T.domain p.1 ∧ N p = q := by
    rintro ⟨d, u⟩ hu
    obtain ⟨c, rfl⟩ := σ.surjective d
    obtain ⟨t, rfl⟩ := (hφd c).2.2 u
    refine ⟨(c, reduce c t), reduce_mem_domain ?_, Prod.ext rfl ?_⟩
    · rcases c with i | i
      · have hu' : (g i).toFun t ∈ Icc (0 : ℝ) 1 := hu
        rw [← (hfix i).1, ← (hfix i).2] at hu'
        exact ⟨(hmono (.inl i)).le_iff_le.1 hu'.1, (hmono (.inl i)).le_iff_le.1 hu'.2⟩
      · trivial
    · rcases c with i | i
      · rfl
      · obtain ⟨j, hj, ej⟩ := exists_reduce_eq_add (T := T) (.inr i) t
        show Int.fract ((k i).toFun (reduce (Sum.inr i : T.Component) t)) = (k i).toFun t
        rw [ej, (k i).map_add_int, Int.fract_add_intCast]
        exact Int.fract_eq_self.2 hu
  -- whole differences are kept
  have hwhole : ∀ c, ∀ s ∈ T.paramSet c, ∀ t ∈ T.paramSet c,
      (∃ j : ℤ, φ c t = φ c s + j) ↔ ∃ j : ℤ, t = s + j := by
    intro c s hs t ht
    rcases c with i | i
    · have hend : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ j : ℤ, b = a + j →
          a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
        intro a ha b hb j e
        have h₁ : ((-1 : ℤ) : ℝ) ≤ j := by push_cast; linarith [ha.2, hb.1]
        have h₂ : (j : ℝ) ≤ ((1 : ℤ) : ℝ) := by push_cast; linarith [ha.1, hb.2]
        obtain rfl | rfl | rfl : j = -1 ∨ j = 0 ∨ j = 1 := by
          have a₁ := Int.cast_le.1 h₁
          have a₂ := Int.cast_le.1 h₂
          omega
        all_goals push_cast at e
        exacts [Or.inr (Or.inr ⟨by linarith [ha.2, hb.1], by linarith [ha.2, hb.1]⟩),
          Or.inl (by linarith),
          Or.inr (Or.inl ⟨by linarith [ha.1, hb.2], by linarith [ha.1, hb.2]⟩)]
      constructor <;> rintro ⟨j, hj⟩
      · rcases hend _ ((g i).mem_Icc hs) _ ((g i).mem_Icc ht) j hj with h | ⟨h, h'⟩ | ⟨h, h'⟩
        · exact ⟨0, by simp [(hmono (.inl i)).injective h]⟩
        · refine ⟨1, ?_⟩
          rw [(g i).strictMono.injective (h.trans (hfix i).1.symm),
            (g i).strictMono.injective (h'.trans (hfix i).2.symm)]
          simp
        · refine ⟨-1, ?_⟩
          rw [(g i).strictMono.injective (h.trans (hfix i).2.symm),
            (g i).strictMono.injective (h'.trans (hfix i).1.symm)]
          simp
      · rcases hend _ hs _ ht j hj with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨0, by simp⟩, ⟨1, by simp [φ, hfix]⟩, ⟨-1, by simp [φ, hfix]⟩]
    · constructor <;> rintro ⟨j, hj⟩
      · exact ⟨j, (hmono (.inr i)).injective (hj.trans (hshift (.inr i) j trivial s).symm)⟩
      · exact ⟨j, hj ▸ hshift (.inr i) j trivial s⟩
  have hdp : ∀ c, ∀ t ∈ T.paramSet c, ∀ j, T'.IsPeriod (σ c) j →
      (T'.IsDoublePoint (σ c, φ c t + (j : ℝ)) ↔ T.IsDoublePoint (c, t)) := by
    intro c t ht j hj
    have hback : ∀ q : T.Component × ℝ, q.2 ∈ T.domain q.1 →
        ((¬((N q).1 = σ c ∧ ∃ l : ℤ, φ c t + (j : ℝ) = (N q).2 + l) ∧
          T'.Meets (N q) (σ c, φ c t + (j : ℝ))) ↔
        ¬(q.1 = c ∧ ∃ l : ℤ, t = q.2 + l) ∧ T.Meets q (c, t)) := by
      rintro ⟨d, s⟩ hq
      have hq' := T.domain_subset_paramSet _ hq
      obtain ⟨-, l, -, el⟩ := hN (d, s) hq'
      refine and_congr (not_congr ⟨fun ⟨e₁, a, ea⟩ => ?_, fun ⟨e₁, a, ea⟩ => ?_⟩) ?_
      · obtain rfl : d = c := σ.injective e₁
        refine ⟨rfl, (hwhole d s hq' t ht).1 ⟨l + a - j, ?_⟩⟩
        rw [el] at ea
        push_cast
        linarith
      · obtain rfl : d = c := e₁
        obtain ⟨a', ha'⟩ := (hwhole d s hq' t ht).2 ⟨a, ea⟩
        refine ⟨rfl, a' + j - l, ?_⟩
        rw [el]
        push_cast
        linarith
      · show T'.shadow _ _ = T'.shadow _ _ ↔ _
        rw [(hNsh _ hq').1, shadow_add_period hj, hsh c t ht, hP.eq_iff]
        rfl
    constructor
    · rintro ⟨q', hq', hn, hm⟩
      obtain ⟨q, hq, rfl⟩ := hNsurj q' hq'
      exact ⟨q, hq, (hback q hq).1 ⟨hn, hm⟩⟩
    · rintro ⟨q, hq, hn, hm⟩
      exact ⟨N q, (hN q (T.domain_subset_paramSet _ hq)).1, (hback q hq).2 ⟨hn, hm⟩⟩
  have hdpN : ∀ p : T.Component × ℝ, p.2 ∈ T.domain p.1 →
      (T'.IsDoublePoint (N p) ↔ T.IsDoublePoint p) := fun p hp => by
    obtain ⟨-, j, hj, e⟩ := hN p (T.domain_subset_paramSet _ hp)
    rw [show N p = (σ p.1, φ p.1 p.2 + j) from Prod.ext rfl e]
    exact hdp _ _ (T.domain_subset_paramSet _ hp) j hj
  have hbound : ∀ i, T'.boundaryParam i = N (T.boundaryParam i) ∧
      (T'.boundaryParam i).2 = (T.boundaryParam i).2 := by
    have hends : ∀ i b, T'.endpoint (e i, b) = T.endpoint (i, b) := fun i b => by
      have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
      have h := ha i _ hb
      rw [show (g i).toFun ((b : ℕ) : ℝ) = ((b : ℕ) : ℝ) by fin_cases b <;> simp [hfix],
        T'.arc_endpoint, T.arc_endpoint, Canon.mapHeight_eq_self _ (by
          rcases T.endpoint (i, b) with a | a <;> simp [tangleBoundaryPoint, hγ₀, hγ₁])] at h
      exact tangleBoundaryPoint_shadow_injective
        (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h)
        (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h)
    intro i
    have he : T'.endpoint.symm ((stripBoundaryEquiv n m).symm i) =
        (e (T.endpoint.symm ((stripBoundaryEquiv n m).symm i)).1,
          (T.endpoint.symm ((stripBoundaryEquiv n m).symm i)).2) := by
      rw [Equiv.symm_apply_eq, hends, Prod.mk.eta, Equiv.apply_symm_apply]
    simp only [Tangle.boundaryParam, he, N, σ, φ, reduce, Equiv.sumCongr_apply, Sum.map_inl,
      Sum.elim_inl, and_true, Prod.mk.injEq, true_and]
    generalize (T.endpoint.symm ((stripBoundaryEquiv n m).symm i)).2 = b
    fin_cases b <;> simp [hfix]
  obtain ⟨hg, strand, hinj, hrange, hcr, hin, hedge, hfree⟩ := h
  have hs : ∀ x, (strand x).2 ∈ T.domain (strand x).1 ∧ T.IsDoublePoint (strand x) := fun x =>
    (hrange _).1 ⟨x, rfl⟩
  have hsp := fun x => T.domain_subset_paramSet _ (hs x).1
  refine ⟨⟨?_, ?_, ?_⟩, N ∘ strand, fun x y e => hinj (hNinj _ _ (hs x).1 (hs y).1 e),
    fun p => ⟨?_, ?_⟩, fun c => ?_, fun i => by rw [hin, (hbound i).2], fun x hx => ?_, ?_⟩
  · intro d u hu
    obtain ⟨⟨c, t⟩, ht, e⟩ := hNsurj (d, u) hu
    rw [show d = (N (c, t)).1 by rw [e], show u = (N (c, t)).2 by rw [e],
      (hNsh _ (T.domain_subset_paramSet _ ht)).2.1]
    intro h0
    refine hg.immersed c t ht ?_
    have := hder c t (T.domain_subset_paramSet _ ht)
    rw [h0, smul_zero] at this
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 this
    exact Prod.ext e₁.symm ((mul_eq_zero.1 e₂.symm).resolve_left (hγ' _).ne')
  · intro p' q' r' hp' hq' hr' h₁ h₂
    obtain ⟨p, hp, rfl⟩ := hNsurj p' hp'
    obtain ⟨q, hq, rfl⟩ := hNsurj q' hq'
    obtain ⟨r, hr, rfl⟩ := hNsurj r' hr'
    have hps := T.domain_subset_paramSet _ hp
    exact (hg.double p q r hp hq hr ((hNmeets p q hps (T.domain_subset_paramSet _ hq)).1 h₁)
      ((hNmeets p r hps (T.domain_subset_paramSet _ hr)).1 h₂)).imp (congrArg N)
      (Or.imp (congrArg N) (congrArg N))
  · intro p' q' hp' hq' hne' hm
    obtain ⟨p, hp, rfl⟩ := hNsurj p' hp'
    obtain ⟨q, hq, rfl⟩ := hNsurj q' hq'
    have hps := T.domain_subset_paramSet _ hp
    have hqs := T.domain_subset_paramSet _ hq
    have hm' := (hNmeets p q hps hqs).1 hm
    have key := hcross _ _ _ hps _ hqs hm'
    rw [(hNsh p hps).2.1, (hNsh q hqs).2.1]
    intro h0
    simp only [Link.planeCross] at key
    rw [h0, mul_zero] at key
    exact hg.transverse p q hp hq (fun e => hne' (congrArg N e)) hm'
      ((mul_eq_zero.1 key.symm).resolve_left (hγ' _).ne')
  · rintro ⟨x, rfl⟩
    exact ⟨(hN _ (hsp x)).1, (hdpN _ (hs x).1).2 (hs x).2⟩
  · rintro ⟨hpd, hp⟩
    obtain ⟨q, hq, rfl⟩ := hNsurj p hpd
    obtain ⟨x, rfl⟩ := (hrange q).2 ⟨hq, (hdpN q hq).1 hp⟩
    exact ⟨x, rfl⟩
  · obtain ⟨hm, hover, hsign⟩ := hcr c
    refine ⟨(hNmeets _ _ (hsp _) (hsp _)).2 hm, ?_, ?_⟩
    · show T'.curve _ _ 1 < T'.curve _ _ 1
      simp only [comp_apply, (hNsh _ (hsp _)).2.2]
      exact hover
    · simp only [comp_apply, (hNsh _ (hsp _)).2.1]
      have key := hcross _ _ _ (hsp (c, true)) _ (hsp (c, false)) hm
      have hpos : 0 < deriv (φ (strand (c, true)).1) (strand (c, true)).2 *
          deriv (φ (strand (c, false)).1) (strand (c, false)).2 :=
        mul_pos ((hφd _).2.1 _) ((hφd _).2.1 _)
      rw [hsign, ← mul_pos_iff_of_pos_left (hγ' (T.shadow (strand (c, true)).1
        (strand (c, true)).2).2), ← key, mul_pos_iff_of_pos_left hpos]
  · let pos := Sum.elim (fun y : Fin D.numCrossings × Fin 4 =>
      strand (y.1, decide ((y.2 : ℕ) % 2 = 1))) T.boundaryParam
    have hpos : ∀ z, Sum.elim (fun y : Fin D.numCrossings × Fin 4 =>
        (N ∘ strand) (y.1, decide ((y.2 : ℕ) % 2 = 1))) T'.boundaryParam z = N (pos z) := by
      rintro (z | i)
      exacts [rfl, (hbound i).1]
    have hposd : ∀ z, (pos z).2 ∈ T.domain (pos z).1 := by
      rintro (z | i)
      exacts [(hs _).1, T.boundaryParam_mem_domain i]
    obtain ⟨h₁, δ, l, hδ, hδ₁, hl, hl₀, hno⟩ := hedge x hx
    change (pos (D.edge x)).1 = (pos x).1 at h₁
    change (pos x).2 + δ = (pos (D.edge x)).2 + l at hl
    simp only [hpos]
    have hxd := hposd x
    have hyd := hposd (D.edge x)
    obtain ⟨jx, hjx, ex⟩ := (hN _ (T.domain_subset_paramSet _ hxd)).2
    obtain ⟨jy, hjy, ey⟩ := (hN _ (T.domain_subset_paramSet _ hyd)).2
    change ∀ u ∈ Ioo (pos x).2 _, ¬ T.IsDoublePoint ((pos x).1, u) at hno
    change ∀ a, (pos x).1 = Sum.inl a → l = 0 at hl₀
    set c := (pos x).1
    set t := (pos x).2
    set s := (pos (D.edge x)).2
    rw [h₁] at hjy ey hyd
    have hl' : T.IsPeriod c l := by
      rcases hcc : c with a | a
      exacts [hl₀ a hcc, trivial]
    refine ⟨congrArg σ h₁, φ c (t + δ) - φ c t, l + jx - jy, sub_pos.2 (hmono c (by linarith)),
      ?_, ?_, fun a haa => ?_, fun u hu => ?_⟩
    · rcases hcc : c with a | a
      · rw [hcc] at hxd hyd hl'
        have hl0 : l = 0 := hl'
        have h' := (g a).mem_Icc hyd
        have h'' := (g a).mem_Icc hxd
        simp only [hl, hl0, Int.cast_zero, add_zero]
        show (g a).toFun _ - (g a).toFun _ ≤ 1
        linarith [h'.2, h''.1]
      · have := (hmono (Sum.inr a)).monotone (show t + δ ≤ t + ((1 : ℤ) : ℝ) by push_cast; linarith)
        rw [hshift (Sum.inr a) 1 trivial] at this
        push_cast at this
        linarith
    · rw [ex, ey, hl, hshift c l hl']
      push_cast
      ring
    · have hp' : ∀ j, T'.IsPeriod (σ c) j → j = 0 := fun j hj => by
        rw [show σ c = Sum.inl a from haa] at hj
        exact hj
      rw [hp' jx hjx, hp' jy hjy, hp' l ((hperiod c l).2 hl')]
      simp
    · rw [ex] at hu
      obtain ⟨v, hv⟩ := (hφd c).2.2 (u - jx)
      have hv' : v ∈ Ioo t (t + δ) :=
        ⟨(hmono c).lt_iff_lt.1 (by linarith [hu.1]), (hmono c).lt_iff_lt.1 (by linarith [hu.2])⟩
      have hvp : v ∈ T.paramSet c := by
        rcases hcc : c with a | a
        · rw [hcc] at hxd hyd hl'
          exact ⟨hxd.1.trans hv'.1.le, hv'.2.le.trans (by
            rw [hl, show l = 0 from hl']; simpa using hyd.2)⟩
        · trivial
      show ¬ T'.IsDoublePoint (σ c, u)
      rw [show u = φ c v + jx by linarith, hdp c v hvp jx hjx]
      exact hno v hv'
  · rw [hfree]
    refine Nat.card_congr (f.subtypeEquiv fun i => forall_congr' fun x => not_congr ?_)
    show _ ↔ σ (strand x).1 = Sum.inr (f i)
    rw [show (Sum.inr (f i) : T'.Component) = σ (Sum.inr i) from rfl, σ.apply_eq_iff_eq]

end Canon
