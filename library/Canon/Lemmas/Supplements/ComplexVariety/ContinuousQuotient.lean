/-
Continuous functions that are regular at a dense set of points.
-/
import Canon.Lemmas.Supplements.ComplexVariety.RingChart

/-!
# Continuous functions that are regular at a dense set of points

A continuous function that is regular at a dense set of points need not be regular.  The functions
of this kind are still the regular functions of a variety.

## Main results

* `Supplements.exists_isRegularChart_continuousOn`: the functions that are continuous near a point
  and regular at a dense set of points there have affine charts.
-/

open Filter MvPolynomial FurtherNotions Set Topology

namespace Supplements

variable {M : Type} {t : TopologicalSpace M}
  {s : @TopCat.LocalPredicate (@TopCat.of M t) fun _ => ℂ} {R : (M → ℂ) → M → Prop}
  [TopologicalSpace M] {U : Set M} {n : ℕ} {f : M → Fin n → ℂ}

/-- The continuous functions that are quotients of two polynomials on every component form a
function ring. -/
theorem isFunctionRing_continuousOn (hf : ContinuousOn f U) : IsFunctionRing f U
    {b | ContinuousOn b U ∧ ∀ P ∈ (vanishing f U).minimalPrimes, ∃ N Q : MvPolynomial (Fin n) ℂ,
      Q ∉ P ∧ ∀ y ∈ component f U P, eval (f y) Q * b y = eval (f y) N} where
  continuousOn b hb := hb.1
  exists_quotient b hb := hb.2
  eval_mem p := ⟨(MvPolynomial.continuous_eval p).comp_continuousOn hf, fun P hP =>
    ⟨p, 1, fun h => hP.1.1.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩⟩
  add_mem b hb b' hb' := ⟨hb.1.add hb'.1, fun P hP => by
    obtain ⟨N, Q, hQ, hN⟩ := hb.2 P hP
    obtain ⟨N', Q', hQ', hN'⟩ := hb'.2 P hP
    refine ⟨Q' * N + Q * N', Q * Q', fun h => (hP.1.1.mem_or_mem h).elim hQ hQ', fun y hy => ?_⟩
    simp only [map_add, map_mul, ← hN y hy, ← hN' y hy]
    ring⟩
  mul_mem b hb b' hb' := ⟨hb.1.mul hb'.1, fun P hP => by
    obtain ⟨N, Q, hQ, hN⟩ := hb.2 P hP
    obtain ⟨N', Q', hQ', hN'⟩ := hb'.2 P hP
    refine ⟨N * N', Q * Q', fun h => (hP.1.1.mem_or_mem h).elim hQ hQ', fun y hy => ?_⟩
    simp only [map_mul, ← hN y hy, ← hN' y hy]
    ring⟩

/-- A quotient of polynomials that is continuous where the polynomial `s` is not zero becomes
continuous when it is multiplied by a power of `s`. -/
theorem exists_continuousOn_pow_mul (hf : IsEmbedding (U.domRestrict f))
    (ha : AffineVariety.IsAlgebraicSet (f '' U)) {s : MvPolynomial (Fin n) ℂ} {z : M → ℂ}
    (hz : ContinuousOn z {y ∈ U | eval (f y) s ≠ 0})
    (h : ∀ P ∈ (vanishing f U).minimalPrimes, s ∉ P → ∃ N Q : MvPolynomial (Fin n) ℂ,
      Q ∉ P ∧ ∀ y ∈ component f U P, eval (f y) Q * z y = eval (f y) N) :
    ∃ e : ℕ, ContinuousOn (fun y => eval (f y) s ^ (e + 1) * z y) U := by
  have hs : ContinuousOn (fun y => eval (f y) s) U :=
    (MvPolynomial.continuous_eval s).comp_continuousOn
      (continuousOn_iff_continuous_domRestrict.2 hf.continuous)
  have hf' := hf.comp (IsEmbedding.inclusion (sep_subset U fun y => eval (f y) s ≠ 0))
  obtain ⟨z', hz', hzz'⟩ := exists_continuousOn_image hf' hz
  have := (vanishing f U).finite_minimalPrimes_of_isNoetherianRing.fintype
  have hm (P : (vanishing f U).minimalPrimes) : ∃ (e : ℕ) (m : Polynomial (MvPolynomial (Fin n) ℂ)),
      m.Monic ∧ ∀ y ∈ component f U P, eval (f y) s ≠ 0 →
        (m.map (eval (f y))).IsRoot (eval (f y) s ^ e * z y) := by
    by_cases hsP : s ∈ P.1
    · exact ⟨0, 1, Polynomial.monic_one, fun y hy hys => (hys (hy.2 s hsP)).elim⟩
    have := P.2.1.1
    obtain ⟨N, Q, hQ, hN⟩ := h P P.2 hsP
    have key {x : Fin n → ℂ} (hx : ∀ p ∈ P.1, eval x p = 0) (hxs : eval x s ≠ 0) :
        ∃ y ∈ component f U P, y ∈ {y ∈ U | eval (f y) s ≠ 0} ∧ f y = x := by
      obtain ⟨y, hy, rfl⟩ := exists_mem_component_eq ha P.2.1.2 hx
      exact ⟨y, hy, ⟨hy.1, hxs⟩, rfl⟩
    obtain ⟨e, m, hm, h⟩ := exists_monic_of_continuousOn (P := P.1) hsP (hz'.mono fun x hx => by
      obtain ⟨y, -, hy, rfl⟩ := key hx.1 hx.2
      exact mem_image_of_mem f hy) hQ (N := N) fun x hx hxs => by
        obtain ⟨y, hy, hys, rfl⟩ := key hx hxs
        rw [hzz' y hys, hN y hy]
    exact ⟨e, m, hm, fun y hy hys => hzz' y ⟨hy.1, hys⟩ ▸ h _ hy.2 hys⟩
  choose e m hm hroot using hm
  refine ⟨∑ P, e P, fun y hy => ?_⟩
  by_cases hys : eval (f y) s = 0
  · choose r hr using fun P => FurtherTheory.exists_eventually_norm_le (hm P) (f y)
    have hfy : Tendsto f (𝓝[U] y) (𝓝 (f y)) :=
      continuousOn_iff_continuous_domRestrict.2 hf.continuous y hy
    have h0 : Tendsto (fun y => ‖eval (f y) s‖) (𝓝[U] y) (𝓝 0) := by
      simpa [hys] using (hs y hy).norm.tendsto
    rw [ContinuousWithinAt, hys, zero_pow (Nat.succ_ne_zero _), zero_mul]
    refine squeeze_zero_norm' (a := fun y => ‖eval (f y) s‖ * ∑ P, |r P|) ?_ (by
      simpa using h0.mul_const (∑ P, |r P|))
    filter_upwards [self_mem_nhdsWithin, h0.eventually_le_const one_pos,
      eventually_all.2 fun P => hfy.eventually (hr P)] with x hx hx1 hxr
    obtain ⟨P, hP, hxP⟩ := exists_mem_component (f := f) hx
    by_cases hxs : eval (f x) s = 0
    · simp [hxs]
    rw [pow_succ', mul_assoc, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hP' := Finset.mem_univ (⟨P, hP⟩ : (vanishing f U).minimalPrimes)
    rw [← pow_sub_mul_pow _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hP'), mul_assoc,
      norm_mul, norm_pow]
    refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx1)).trans ?_
    exact (hxr _ _ (hroot _ x hxP hxs)).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun P => |r P|) (fun _ _ => abs_nonneg _) hP'))
  · exact ((hs y hy).pow _).mul ((hz y ⟨hy, hys⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin ((hs y hy).eventually_ne hys)))

/-- A function of a function ring that is not zero at a point is not zero where some polynomial is
not zero. -/
theorem IsFunctionRing.exists_eval_ne_zero {B : Set (M → ℂ)} (hB : IsFunctionRing f U B)
    (hf : IsEmbedding (U.domRestrict f)) (ha : AffineVariety.IsAlgebraicSet (f '' U)) {q : M → ℂ}
    (hq : q ∈ B) {x : M} (hx : x ∈ U) (hqx : q x ≠ 0) :
    ∃ p : MvPolynomial (Fin n) ℂ, eval (f x) p ≠ 0 ∧ ∀ y ∈ U, q y = 0 → eval (f y) p = 0 := by
  let v (y : M) : Fin n ⊕ Fin 1 → ℂ := Sum.elim (f y) fun _ => 0
  obtain ⟨P, hP, h⟩ := exists_eval_ne_zero_of_notMem (x := v x)
    (hB.isAlgebraicSet_elim (g := fun _ : Fin 1 => q) (fun _ => hq) hf ha) (by
      rintro ⟨y, hy, hyx⟩
      have hxy : y = x := congrArg Subtype.val (hf.injective (a₁ := ⟨y, hy⟩) (a₂ := ⟨x, hx⟩)
        (funext fun i => congrFun hyx (.inl i)))
      exact hqx (hxy ▸ congrFun hyx (.inr 0)))
  have hv (y : M) : eval (f y) (bind₁ (Sum.elim X fun _ => 0) P) = eval (v y) P := by
    rw [← aeval_eq_eval, aeval_bind₁, aeval_eq_eval]
    refine congrArg (eval · P) (funext fun i => ?_)
    rcases i with i | i <;> simp [v]
  refine ⟨_, (hv x).trans_ne hP, fun y hy hqy => (hv y).trans (h _ ⟨y, hy, funext fun i => ?_⟩)⟩
  rcases i with i | i
  · rfl
  · exact hqy

/-- The functions that are continuous near a point and regular at a dense set of points there have
affine charts. -/
theorem exists_isRegularChart_continuousOn (hR : IsGerms t s R) (h : IsRegularChart R U f) :
    ∃ (m : ℕ) (f' : M → Fin m → ℂ), IsRegularChart (fun z x => ∃ T, IsOpen[t] T ∧ x ∈ T ∧
      ContinuousOn z T ∧ T ⊆ closure {y | R z y}) U f' := by
  obtain ⟨hU, hf, ha, hRU⟩ := id h
  have hfc : ContinuousOn f U := continuousOn_iff_continuous_domRestrict.2 hf.continuous
  have hB := isFunctionRing_continuousOn hfc
  refine hB.exists_isRegularChart hU hf ha fun x hx z => ⟨?_, ?_⟩
  · rintro ⟨T, hT, hxT, hzT, hTR⟩
    obtain ⟨p, q, hq, hp⟩ := (hRU x hx _).1 ((hR.isOpen_iff T).1 hT x hxT)
    have hpT {y : M} (hy : y ∈ U) (hyp : eval (f y) p ≠ 0) : y ∈ T := by
      by_contra hyT
      exact hyp (by rw [← hp y hy, indicator_of_notMem hyT, mul_zero])
    have hN (P) (hP : P ∈ (vanishing f U).minimalPrimes) (hpP : p ∉ P) :
        ∃ N Q : MvPolynomial (Fin n) ℂ, Q ∉ P ∧
          ∀ y ∈ component f U P, eval (f y) Q * z y = eval (f y) N := by
      obtain ⟨G, hG, hGP⟩ := exists_mem_minimalPrimes hP
      obtain ⟨y₀, hy₀, hy₀'⟩ : ∃ y ∈ component f U P, eval (f y) (p * G) ≠ 0 := by
        by_contra! h0
        exact (hP.1.1.mem_or_mem (mem_of_forall_component hP h0)).elim hpP hG
      obtain ⟨y, ⟨hy, hyG⟩, hzy⟩ := mem_closure_iff.1 (hTR (hpT hy₀.1 (left_ne_zero_of_mul
        ((map_mul _ _ _).symm.trans_ne hy₀')))) _ (((MvPolynomial.continuous_eval
          (p * G)).comp_continuousOn hfc).isOpen_inter_preimage hU isOpen_compl_singleton)
          ⟨hy₀.1, hy₀'⟩
      obtain ⟨N, Q, hQ, hN⟩ := (hRU y hy z).1 hzy
      obtain ⟨P', hP', hyP'⟩ := exists_mem_component (f := f) hy
      have hPP' : P' = P := by
        by_contra hne
        exact right_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne hyG) (hyP'.2 G (hGP P' hP' hne))
      exact ⟨N, Q, fun h0 => hQ ((hPP' ▸ hyP').2 Q h0), fun y hy => hN y hy.1⟩
    obtain ⟨e, he⟩ := exists_continuousOn_pow_mul hf ha (hzT.mono fun y hy => hpT hy.1 hy.2) hN
    refine ⟨_, ⟨he, fun P hP => ?_⟩, _, hB.eval_mem (p ^ (e + 1)), ?_, fun y _ => by rw [map_pow]⟩
    · by_cases hpP : p ∈ P
      · exact ⟨0, 1, fun h => hP.1.1.ne_top ((Ideal.eq_top_iff_one _).2 h), fun y hy => by
          simp [hy.2 p hpP]⟩
      · obtain ⟨N, Q, hQ, hN⟩ := hN P hP hpP
        exact ⟨p ^ (e + 1) * N, Q, hQ, fun y hy => by
          rw [mul_left_comm, hN y hy, map_mul, map_pow]⟩
    · rw [map_pow]
      refine pow_ne_zero _ ?_
      rw [← hp x hx, indicator_of_mem hxT, Pi.one_apply, mul_one]
      exact hq
  · rintro ⟨b, hb, q, hq, hqx, hz⟩
    obtain ⟨p, hpx, hp⟩ := hB.exists_eval_ne_zero hf ha hq hx hqx
    have hpq {y : M} (hy : y ∈ U ∧ eval (f y) p ≠ 0) : q y ≠ 0 := fun h0 => hy.2 (hp y hy.1 h0)
    refine ⟨{y ∈ U | eval (f y) p ≠ 0}, (hR.isOpen_iff _).2 fun y hy => (hRU y hy.1 _).2
      ⟨p, p, hy.2, fun y hy => ?_⟩, ⟨hx, hpx⟩, ?_, fun y hy => ?_⟩
    · by_cases hyp : eval (f y) p = 0
      · rw [hyp, zero_mul]
      · rw [indicator_of_mem (show y ∈ {y ∈ U | eval (f y) p ≠ 0} from ⟨hy, hyp⟩), Pi.one_apply,
          mul_one]
    · exact ((hb.1.mono (sep_subset _ _)).div (hq.1.mono (sep_subset _ _)) fun y => hpq).congr
        fun y hy => by rw [Pi.div_apply, ← hz y hy.1, mul_div_cancel_left₀ _ (hpq hy)]
    obtain ⟨P, hP, hyP⟩ := exists_mem_component (f := f) hy.1
    have := hP.1.1
    obtain ⟨G, hG, hGP⟩ := exists_mem_minimalPrimes hP
    obtain ⟨N, Q, hQ, hN⟩ := hb.2 P hP
    obtain ⟨N', Q', hQ', hN'⟩ := hq.2 P hP
    have hN0 : N' ∉ P := fun h0 => hpq hy (eq_zero_of_forall_eval_ne_zero hf ha hP hq.1 hQ'
      (fun y hy hyQ => (mul_eq_zero.1 ((hN' y hy).trans (hy.2 N' h0))).resolve_left hyQ) hyP)
    have hH : G * (Q * N') ∉ P := fun h0 => (hP.1.1.mem_or_mem h0).elim hG fun h0 =>
      (hP.1.1.mem_or_mem h0).elim hQ hN0
    refine closure_mono (fun y hy => (hRU y hy.1.1 z).2 ⟨G * (Q' * N), _, hy.2, fun y hy => ?_⟩)
      (mem_closure_component hf ha hP hH hyP)
    by_cases hyP : y ∈ component f U P
    · simp only [map_mul, ← hN y hyP, ← hN' y hyP, ← hz y hy]
      ring
    · obtain ⟨P', hP', hyP'⟩ := exists_mem_component (f := f) hy
      have := hyP'.2 G (hGP P' hP' fun h0 => hyP (h0 ▸ hyP'))
      simp [this]

end Supplements
