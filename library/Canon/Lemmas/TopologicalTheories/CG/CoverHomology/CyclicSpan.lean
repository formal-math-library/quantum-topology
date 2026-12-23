/-
The homology of a cyclic covering of prime power degree of an infinite cyclic covering, up to a
polynomial in the shift.
-/
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.CyclicBound
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.FiltrationSpan

/-!
# Coverings of prime power degree of an infinite cyclic covering

Let `E` be the connected infinite cyclic covering of a space `Y` with `H₁(Y) = ℤ` and `n`
generators of `H₂(Y)`, and `π : E' → E` a cyclic covering of degree `p ^ a` on which a lift of
the `q`-th deck transformation generates an infinite cyclic action.  Then a polynomial in that
shift, not zero modulo `p`, kills `H₁(E')` and moves `H₂(E')` into the span of the translates of
`n q` classes, and every cycle of degree two of `E` lifts, up to such a factor and multiples of
`p`.  So the twisted homology has, at all but finitely many values of the shift, at most the rank
of that of the base.

## Main results

* `FarTopology.CG.exists_cycle_lift_of_cyclic_tower`: lifting of cycles.
* `FarTopology.CG.exists_span_of_cyclic_tower`: the bound.
-/

open CategoryTheory AlgebraicTopology Polynomial CassonGordon CyclicCovering
open scoped Polynomial

noncomputable section

namespace FarTopology.CG

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [AddAction ℤ E] {r : E → Y}
  (hr : IsAddQuotientCoveringMap r ℤ)

/-- Powers of the shift on chains are shifts. -/
theorem chainShift_deck_pow (m k : ℕ) :
    chainShift (deck hr 1) k ^ m = chainShift (deck hr m) k := by
  induction m with
  | zero =>
    refine AddMonoidHom.ext fun x => ?_
    show x = chainPush (deck hr (0 : ℕ)) k x
    rw [show deck hr (0 : ℕ) = ContinuousMap.id E from
      ContinuousMap.ext fun y => zero_vadd ℤ y, chainPush_id]
  | succ m ih =>
    rw [pow_succ', ih]
    refine AddMonoidHom.ext fun x => ?_
    show chainPush (deck hr 1) k (chainPush (deck hr m) k x) = _
    rw [chainPush_deck_deck, add_comm]
    rfl

/-- A polynomial in the shift keeps the span of all translates. -/
theorem aeval_mem_closure_translates {ι : Type*} (c : ι → (singularChainComplexB ℤ E).X 2)
    (h : ℤ[X]) {z : (singularChainComplexB ℤ E).X 2}
    (hz : z ∈ AddSubgroup.closure (Set.range fun v : ι × ℤ => chainPush (deck hr v.2) 2 (c v.1))) :
    aeval (chainShift (deck hr 1) 2) h z ∈
      AddSubgroup.closure (Set.range fun v : ι × ℤ => chainPush (deck hr v.2) 2 (c v.1)) := by
  induction h using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | monomial m a =>
    rw [aeval_monomial, eq_intCast, ← zsmul_eq_mul, chainShift_deck_pow]
    refine zsmul_mem (?_ : chainPush (deck hr (m : ℤ)) 2 z ∈ _) a
    induction hz using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨⟨l, j⟩, rfl⟩ := hx
      exact AddSubgroup.subset_closure ⟨(l, (m : ℤ) + j), (chainPush_deck_deck hr _ j 2 _).symm⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | neg x _ hx => rw [map_neg]; exact neg_mem hx

/-- An equivariant map for the generators is equivariant for all integers. -/
theorem apply_vadd_of_equivariant {A B : Type*} [AddAction ℤ A] [AddAction ℤ B] {f : A → B} {q : ℤ}
    (h : ∀ x, f ((1 : ℤ) +ᵥ x) = q +ᵥ f x) (j : ℤ) (x : A) : f (j +ᵥ x) = q * j +ᵥ f x := by
  induction j generalizing x with
  | zero => rw [mul_zero, zero_vadd, zero_vadd]
  | succ j ih => rw [add_vadd, ih, h, ← add_vadd, mul_add, mul_one]
  | pred j ih =>
    have h' := h ((-1 : ℤ) +ᵥ x)
    rw [← add_vadd, add_neg_cancel, zero_vadd] at h'
    rw [sub_eq_add_neg, add_vadd, ih, h', ← add_vadd]
    congr 1
    ring

variable (p : ℕ) [Fact p.Prime] [PathConnectedSpace E]
  (h₁ : Nonempty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y)) ≃+ ℤ))
  {n : ℕ} (g : Fin n → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y))
  (hg : ∀ x, ∃ a : Fin n → ℤ, x = ∑ i, a i • g i)
  (hfg : ∀ k, (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))).IsShiftFG (shiftHom (deck hr 1) k))

include h₁ hg hfg in
/-- The bound in a power of the shift. -/
theorem exists_bound_of_power (q : ℕ) (hq : q ≠ 0) :
    ∃ (f : ℤ[X]) (c : Fin n × Fin q → (singularChainComplexB ℤ E).X 2),
      f.map (Int.castRingHom (ZMod p)) ≠ 0 ∧ (∀ l, chainD E 1 (c l) = 0) ∧
      (∀ x b, chainD E 0 x = p • b → ∃ e v,
        aeval (chainShift (deck hr q) 1) f x = chainD E 1 e + p • v) ∧
      ∀ x b, chainD E 1 x = p • b → ∃ z ∈ AddSubgroup.closure (Set.range fun v :
          (Fin n × Fin q) × ℤ => chainPush (deck hr (q * v.2)) 2 (c v.1)), ∃ e v,
        aeval (chainShift (deck hr q) 2) f x = z + chainD E 2 e + p • v := by
  obtain ⟨P, c, hP, hc, hB₁, hB₂⟩ := exists_bound_of_cyclic_covering hr p h₁ g hg hfg
  obtain ⟨f, h, w, hf, hfP⟩ := exists_expand_eq_mul_add p hP q
  have hev : ∀ k x, aeval (chainShift (deck hr q) k) f x =
      aeval (chainShift (deck hr 1) k) h (aeval (chainShift (deck hr 1) k) P x) +
        p • aeval (chainShift (deck hr 1) k) w x := fun k x => by
    rw [← chainShift_deck_pow, ← Polynomial.expand_aeval, hfP, mul_comm, map_add, map_mul,
      map_nsmul]
    rfl
  refine ⟨f, fun l => chainPush (deck hr (l.2 : ℕ)) 2 (c l.1), hf, fun l => ?_, fun x b hx => ?_,
    fun x b hx => ?_⟩
  · rw [← chainPush_chainD, hc, map_zero]
  · obtain ⟨e, v, he⟩ := hB₁ x b hx
    refine ⟨aeval (chainShift (deck hr 1) 2) h e, aeval (chainShift (deck hr 1) 1) h v +
      aeval (chainShift (deck hr 1) 1) w x, ?_⟩
    rw [hev, he, map_add, map_nsmul, ← chainD_aeval, nsmul_add]
    abel
  · obtain ⟨z, hz, e, v, he⟩ := hB₂ x b hx
    refine ⟨aeval (chainShift (deck hr 1) 2) h z, ?_, aeval (chainShift (deck hr 1) 3) h e,
      aeval (chainShift (deck hr 1) 2) h v + aeval (chainShift (deck hr 1) 2) w x, ?_⟩
    · refine AddSubgroup.closure_mono ?_ (aeval_mem_closure_translates hr c h hz)
      rintro _ ⟨⟨l, j⟩, rfl⟩
      have hq' : (0 : ℤ) < q := by omega
      refine ⟨((l, ⟨(j % q).toNat, by
        have := Int.emod_lt_of_pos j hq'
        have := Int.emod_nonneg j hq'.ne'
        omega⟩), j / q), ?_⟩
      show chainPush (deck hr _) 2 (chainPush (deck hr _) 2 (c l)) = _
      rw [chainPush_deck_deck, Int.toNat_of_nonneg (Int.emod_nonneg j hq'.ne'),
        Int.mul_ediv_add_emod]
    · rw [hev, he, map_add, map_add, map_nsmul, ← chainD_aeval, nsmul_add]
      abel

variable {E' Y' : Type} [TopologicalSpace E'] [TopologicalSpace Y'] [AddAction ℤ E'] {r' : E' → Y'}
  (hr' : IsAddQuotientCoveringMap r' ℤ) {π : C(E', E)} (G : E' ≃ₜ E') {a q : ℕ} (hq : q ≠ 0)
  (hπ : IsCoveringMap π) (hsurj : Function.Surjective π) (hπG : ∀ x, π (G x) = π x)
  (hfib : ∀ x y, π x = π y → ∃ i : ℕ, y = (G ^ i) x) (hG : G ^ p ^ a = 1)
  (hfree : ∀ x i, 0 < i → i < p ^ a → (G ^ i) x ≠ x)
  (hπq : ∀ x, π ((1 : ℤ) +ᵥ x) = (q : ℤ) +ᵥ π x)
  (hGq : ∀ x, G ((1 : ℤ) +ᵥ x) = (1 : ℤ) +ᵥ G x)
  (hfg' : ∀ k, (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E'))).IsShiftFG (shiftHom (deck hr' 1) k))

include hπq in
omit [Fact p.Prime] [PathConnectedSpace E] in
/-- The projection carries the shift to the power of the shift, on chains. -/
theorem chainPush_shift (k : ℕ) (x : (singularChainComplexB ℤ E').X k) :
    chainPush π k (chainShift (deck hr' 1) k x) = chainShift (deck hr q) k (chainPush π k x) := by
  show chainPush π k (chainPush (deck hr' 1) k x) = chainPush (deck hr q) k (chainPush π k x)
  rw [← chainPush_comp, ← chainPush_comp]
  congr 2
  ext y
  exact hπq y

include hGq in
omit [Fact p.Prime] [PathConnectedSpace E] in
/-- The shift commutes with the deck transformation of the cover, on chains. -/
theorem chainAct_shift (k : ℕ) (x : (singularChainComplexB ℤ E').X k) :
    chainAct E' k G (chainShift (deck hr' 1) k x) = chainShift (deck hr' 1) k
        (chainAct E' k G x) := by
  show chainPush (G : C(E', E')) k (chainPush (deck hr' 1) k x) =
    chainPush (deck hr' 1) k (chainPush (G : C(E', E')) k x)
  rw [← chainPush_comp, ← chainPush_comp]
  congr 2
  ext y
  exact hGq y

include hπG in
omit [Fact p.Prime] [PathConnectedSpace E] [AddAction ℤ E] [AddAction ℤ E'] in
/-- The projection forgets the deck transformation of the cover. -/
theorem chainPush_deckCover (k : ℕ) (x : (singularChainComplexB ℤ E').X k) :
    chainPush π k (chainAct E' k G x) = chainPush π k x := by
  show chainPush π k (chainPush (G : C(E', E')) k x) = chainPush π k x
  rw [← chainPush_comp]
  congr 2
  ext y
  exact hπG y

include hπ hsurj hπG hfib hG hfree in
omit [PathConnectedSpace E] [AddAction ℤ E] [AddAction ℤ E'] in
/-- The kernel of a power of the deck transformation minus one, modulo `p`. -/
theorem exists_eq_deckCover_sub_of_pow_eq (k : ℕ) {i : ℕ} (hi : i < p ^ a)
    {x y : (singularChainComplexB ℤ E').X k} (h : ((chainAct E' k G - 1) ^ i) x = p • y) :
    ∃ u v, x = (chainAct E' k G - 1) u + p • v :=
  exists_eq_of_sub_one_pow_apply_eq_nsmul _ (chainAct_pow_eq_one hG k)
    (fun z => eq_zero_of_nsmul_chain_eq_zero (Fact.out : p.Prime).ne_zero z)
    (exists_eq_chainAct_sub_of_norm_eq_zero G hπ hsurj hπG hfib
      (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) k)
    (fun z hz => exists_eq_norm_of_chainAct_eq G (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) hG
      hfree k z (sub_eq_zero.1 hz)) hi h

include h₁ hg hfg hq hπ hsurj hπG hfib hG hfree hπq hGq hfg' in
/-- **Degree one.**  A polynomial in the shift that is not zero modulo `p` kills `H₁` of the
cover. -/
theorem exists_kill_of_cyclic_tower :
    ∃ F : ℤ[X], F.map (Int.castRingHom (ZMod p)) ≠ 0 ∧ ∀ x, chainD E' 0 x = 0 →
      ∃ w, chainD E' 1 w = aeval (chainShift (deck hr' 1) 1) F x := by
  obtain ⟨f, c, hf, -, hB₁, -⟩ := exists_bound_of_power hr p h₁ g hg hfg q hq
  obtain ⟨F, hF, hF'⟩ := exists_aeval_mem_of_nsmul p (bijective_shiftHom_deck hr' 1) (hfg' 1)
    (N := ⊥) (fun x => by
      rw [AddSubgroup.mem_bot, AddSubgroup.mem_bot]
      exact map_eq_zero_iff _ (bijective_shiftHom_deck hr' 1).1)
    (G := f ^ p ^ a) (by rw [Polynomial.map_pow]; exact pow_ne_zero _ hf) fun x => by
      obtain ⟨z, rfl⟩ := classHom_surjective 0 x
      obtain ⟨s, hs, e, v, he⟩ := exists_pow_eq_add_boundary_add_nsmul (p := p) (a := a)
        (chainD E' 1) (chainD E' 0) (chainD_chainD 0) (chainD E 1) (chainD E 0) (chainPush π 2)
        (chainPush π 1) (chainPush π 0) (chainPush_chainD π 1) (chainPush_chainD π 0)
        (chainAct E' 2 G) (chainAct E' 1 G) (chainAct E' 0 G) (chainD_chainAct G 1)
        (chainD_chainAct G 0) (chainPush_deckCover G hπG 0) (chainAct_pow_eq_one hG _)
        (chainPush_surjective_of_isCoveringMap hπ hsurj _)
        (chainPush_surjective_of_isCoveringMap hπ hsurj _)
        (exists_eq_chainAct_sub_of_chainPush_eq_zero G hπ hsurj hπG hfib 1)
        (fun {_} hi {_ _} h => exists_eq_deckCover_sub_of_pow_eq p G hπ hsurj hπG hfib hG hfree 0
          hi h)
        (aeval (chainShift (deck hr' 1) 2) f) (aeval (chainShift (deck hr' 1) 1) f)
        (aeval (chainShift (deck hr' 1) 0) f) (aeval (chainShift (deck hr q) 1) f)
        (chainD_aeval _ f 1) (chainD_aeval _ f 0)
        (map_aeval_apply _ (chainPush_shift hr hr' hπq 1) f)
        (fun x => (map_aeval_apply (chainAct E' 1 G) (chainAct_shift hr' G hGq 1) f x).symm)
        ⊥ (fun s hs => by rw [AddSubgroup.mem_bot.1 hs, map_zero]; exact zero_mem _)
        (fun s hs => by rw [AddSubgroup.mem_bot.1 hs, map_zero]; exact zero_mem _)
        (fun s hs => ⟨0, by rw [AddSubgroup.mem_bot.1 hs, map_zero, smul_zero]⟩)
        (fun c b hc => by
          obtain ⟨e, v, he⟩ := hB₁ c b hc
          exact ⟨0, zero_mem _, e, v, by rw [he, map_zero, zero_add]⟩)
        z.1 0 (by rw [smul_zero]; exact z.2)
      rw [AddSubgroup.mem_bot.1 hs, zero_add (chainD E' 1 e), ← map_pow] at he
      have hz' : aeval (chainShift (deck hr' 1) 1) (f ^ p ^ a) z.1 ∈ (chainD E' 0).ker := by
        rw [AddMonoidHom.mem_ker, chainD_aeval, AddMonoidHom.mem_ker.1 z.2, map_zero]
      have hv : v ∈ (chainD E' 0).ker := by
        refine eq_zero_of_nsmul_chain_eq_zero (Fact.out : p.Prime).ne_zero _ ?_
        have h := congrArg (chainD E' 0) he
        rw [AddMonoidHom.mem_ker.1 hz', map_add, chainD_chainD, zero_add,
          map_nsmul] at h
        exact h.symm
      refine ⟨0, zero_mem _, classHom E' 0 ⟨v, hv⟩, ?_⟩
      rw [zero_add (p • classHom E' 0
          ⟨v, hv⟩), ← classHom_aeval _ _ _ z hz', ← map_nsmul, ← sub_eq_zero, ← map_sub]
      refine classHom_eq_zero_of_chainD_eq (w := e) ?_
      show chainD E' 1 e = aeval (chainShift (deck hr' 1) 1) (f ^ p ^ a) z.1 - p • v
      rw [he, add_sub_cancel_right]
  refine ⟨F, hF, fun x hx => ?_⟩
  have h : aeval (chainShift (deck hr' 1) 1) F x ∈ (chainD E' 0).ker := by
    rw [AddMonoidHom.mem_ker, chainD_aeval, hx, map_zero]
  exact exists_chainD_eq_of_classHom_eq_zero (c := ⟨_, h⟩)
    ((classHom_aeval _ F 0 ⟨x, hx⟩ h).trans (AddSubgroup.mem_bot.1 (hF' _)))

include h₁ hg hfg hq hπ hsurj hπG hfib hG hfree hπq hGq hfg' in
/-- **Lifting.**  Up to a polynomial in the shift that is not zero modulo `p`, and to multiples
of `p`, every cycle of degree two of `E` is the image of a cycle of the cover. -/
theorem exists_cycle_lift_of_cyclic_tower :
    ∃ F : ℤ[X], F.map (Int.castRingHom (ZMod p)) ≠ 0 ∧ ∀ d, chainD E 1 d = 0 →
      ∃ z y, chainD E' 1 z = 0 ∧
        chainPush π 2 z = aeval (chainShift (deck hr q) 2) F d + p • y := by
  obtain ⟨f, c, hf, -, hB₁, -⟩ := exists_bound_of_power hr p h₁ g hg hfg q hq
  obtain ⟨F₁, hF₁, hkill⟩ := exists_kill_of_cyclic_tower hr p h₁ g hg hfg hr' G hq hπ hsurj hπG
    hfib hG hfree hπq hGq hfg'
  refine ⟨F₁ * f ^ p ^ a, by
    rw [Polynomial.map_mul, Polynomial.map_pow]
    exact mul_ne_zero hF₁ (pow_ne_zero _ hf), fun d hd => ?_⟩
  obtain ⟨u, hu⟩ := chainPush_surjective_of_isCoveringMap hπ hsurj 2 d
  obtain ⟨u', w', hu', hπu'⟩ := exists_lift_cycle_mod (p := p) (a := a)
    (chainD E' 1) (chainD E' 0) (chainD_chainD 0) (chainD E 1) (chainD E 0) (chainPush π 2)
    (chainPush π 1) (chainPush π 0) (chainPush_chainD π 1) (chainPush_chainD π 0)
    (chainAct E' 2 G) (chainAct E' 1 G) (chainAct E' 0 G) (chainD_chainAct G 1)
    (chainD_chainAct G 0) (chainPush_deckCover G hπG 0) (chainAct_pow_eq_one hG _)
    (chainPush_surjective_of_isCoveringMap hπ hsurj _)
    (chainPush_surjective_of_isCoveringMap hπ hsurj _)
    (exists_eq_chainAct_sub_of_chainPush_eq_zero G hπ hsurj hπG hfib 1)
    (fun {_} hi {_ _} h => exists_eq_deckCover_sub_of_pow_eq p G hπ hsurj hπG hfib hG hfree 0 hi h)
    (aeval (chainShift (deck hr' 1) 2) f) (aeval (chainShift (deck hr' 1) 1) f)
    (aeval (chainShift (deck hr q) 1) f) (chainD_aeval _ f 1)
    (map_aeval_apply _ (chainPush_shift hr hr' hπq 1) f)
    (fun x => (map_aeval_apply (chainAct E' 1 G) (chainAct_shift hr' G hGq 1) f x).symm)
    (chainPush_deckCover G hπG 2)
    (fun x hx => by rw [map_aeval_apply _ (chainPush_shift hr hr' hπq 2), hx, map_zero])
    hB₁ u 0 (by rw [hu, hd, smul_zero])
  have hw' : chainD E' 0 w' = 0 := eq_zero_of_nsmul_chain_eq_zero (Fact.out : p.Prime).ne_zero _
    (by rw [← map_nsmul, ← hu', chainD_chainD])
  obtain ⟨v, hv⟩ := hkill w' hw'
  refine ⟨aeval (chainShift (deck hr' 1) 2) F₁ u' - p • v, -chainPush π 2 v, ?_, ?_⟩
  · rw [map_sub, map_nsmul, chainD_aeval, hu', map_nsmul, hv, sub_self]
  · rw [map_sub, map_nsmul, map_aeval_apply _ (chainPush_shift hr hr' hπq 2), hπu', ← map_pow,
      map_aeval_apply _ (chainPush_shift hr hr' hπq 2), hu, map_mul, smul_neg, sub_eq_add_neg]
    rfl

include h₁ hg hfg hq hπ hsurj hπG hfib hG hfree hπq hGq hfg' in
/-- **The bound.**  A polynomial in the shift that is not zero modulo `p` kills the first homology
of the cover and moves the second into the span of the translates of `n q` classes of cycles. -/
theorem exists_span_of_cyclic_tower :
    ∃ (F : ℤ[X]) (z : Fin n × Fin q → (chainD E' 1).ker), F.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      (∀ x, aeval (shiftHom (deck hr' 1) 1) F x = 0) ∧
      ∀ x, aeval (shiftHom (deck hr' 1) 2) F x ∈ AddSubgroup.closure
        (Set.range fun v : (Fin n × Fin q) × ℕ × ℤ => classHom E' 1
          ⟨_, chainPush_mem_ker (((G ^ v.2.1 : E' ≃ₜ E') : C(E', E')).comp (deck hr' v.2.2))
            (z v.1).2⟩) := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨f, c, hf, hc, -, hB₂⟩ := exists_bound_of_power hr p h₁ g hg hfg q hq
  obtain ⟨F₁, hF₁, hkill⟩ := exists_kill_of_cyclic_tower hr p h₁ g hg hfg hr' G hq hπ hsurj hπG
    hfib hG hfree hπq hGq hfg'
  obtain ⟨F₂, hF₂, hlift⟩ := exists_cycle_lift_of_cyclic_tower hr p h₁ g hg hfg hr' G hq hπ hsurj
    hπG hfib hG hfree hπq hGq hfg'
  choose z y hz hzy using fun l => hlift (c l) (hc l)
  let mv : ℕ × ℤ → C(E', E') := fun v =>
    ((G ^ v.1 : E' ≃ₜ E') : C(E', E')).comp (deck hr' v.2)
  let gen : (Fin n × Fin q) × ℕ × ℤ → (singularChainComplexB ℤ E').X 2 := fun v =>
    chainPush (mv v.2) 2 (z v.1)
  have hgen : ∀ v, gen v ∈ (chainD E' 1).ker := fun v => chainPush_mem_ker _ (hz v.1)
  let S := AddSubgroup.closure (Set.range gen)
  have hSker : S ≤ (chainD E' 1).ker :=
    (AddSubgroup.closure_le _).2 (Set.range_subset_iff.2 hgen)
  have hSshift : ∀ (j : ℤ), ∀ s ∈ S, chainPush (deck hr' j) 2 s ∈ S := fun j s hs => by
    induction hs using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨⟨l, i, j'⟩, rfl⟩ := hx
      refine AddSubgroup.subset_closure ⟨(l, i, j + j'), ?_⟩
      show chainPush (mv (i, j + j')) 2 (z l) = chainPush (deck hr' j) 2 (chainPush (mv (i, j')) 2
          (z l))
      rw [← chainPush_comp]
      congr 2
      ext x
      show (G ^ i) ((j + j') +ᵥ x) = j +ᵥ (G ^ i) (j' +ᵥ x)
      rw [add_vadd]
      have hG' : ∀ (i : ℕ) (x : E'), (G ^ i) ((1 : ℤ) +ᵥ x) = (1 : ℤ) +ᵥ (G ^ i) x := fun i => by
        induction i with
        | zero => exact fun _ => rfl
        | succ i ih => intro x; rw [pow_succ']; exact (congrArg G (ih x)).trans (hGq _)
      rw [apply_vadd_of_equivariant (f := G ^ i) (hG' i) j, one_mul]
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | neg x _ hx => rw [map_neg]; exact neg_mem hx
  have hSG : ∀ s ∈ S, chainAct E' 2 G s ∈ S := fun s hs => by
    induction hs using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨⟨l, i, j⟩, rfl⟩ := hx
      refine AddSubgroup.subset_closure ⟨(l, i + 1, j), ?_⟩
      show chainPush (mv (i + 1, j)) 2 (z l) =
        chainPush (G : C(E', E')) 2 (chainPush (mv (i, j)) 2 (z l))
      rw [← chainPush_comp]
      congr 2
      ext x
      show (G ^ (i + 1)) _ = G ((G ^ i) _)
      rw [pow_succ']
      rfl
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | neg x _ hx => rw [map_neg]; exact neg_mem hx
  have hSaeval : ∀ (P : ℤ[X]), ∀ s ∈ S, aeval (chainShift
      (deck hr' 1) 2) P s ∈ S := fun P s hs => by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
    | monomial m b =>
      rw [aeval_monomial, eq_intCast, ← zsmul_eq_mul, chainShift_deck_pow]
      exact zsmul_mem (hSshift m s hs) b
  -- the span of the base comes from the cycles upstairs
  have hlift' : ∀ x ∈ AddSubgroup.closure (Set.range fun v : (Fin n × Fin q) × ℤ =>
      chainPush (deck hr (q * v.2)) 2 (c v.1)), ∃ s ∈ S, ∃ w,
        aeval (chainShift (deck hr q) 2) F₂ x = chainPush π 2 s + p • w := fun x hx => by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨⟨l, j⟩, rfl⟩ := hx
      refine ⟨gen (l, 0, j), AddSubgroup.subset_closure ⟨_, rfl⟩,
        -chainPush (deck hr (q * j)) 2 (y l), ?_⟩
      show _ = chainPush π 2 (chainPush (mv (0, j)) 2 (z l)) + _
      rw [← chainPush_comp, show π.comp (mv (0, j)) = (deck hr (q * j)).comp π from
        ContinuousMap.ext fun x => apply_vadd_of_equivariant hπq j x, chainPush_comp, hzy,
        map_add, map_nsmul, smul_neg, add_neg_cancel_right]
      have hcomm : ∀ x, chainPush (deck hr (q * j)) 2 (chainShift (deck hr q) 2 x) =
          chainShift (deck hr q) 2 (chainPush (deck hr (q * j)) 2 x) := fun x => by
        show chainPush _ 2 (chainPush _ 2 x) = chainPush _ 2 (chainPush _ 2 x)
        rw [chainPush_deck_deck, chainPush_deck_deck, add_comm]
      exact (map_aeval_apply _ hcomm F₂ (c l)).symm
    | zero => exact ⟨0, zero_mem _, 0, by rw [map_zero, map_zero, smul_zero, add_zero]⟩
    | add x x' _ _ hx hx' =>
      obtain ⟨s, hs, w, hw⟩ := hx
      obtain ⟨s', hs', w', hw'⟩ := hx'
      exact ⟨s + s', add_mem hs hs', w + w', by rw [map_add, hw, hw', map_add, nsmul_add]; abel⟩
    | neg x _ hx =>
      obtain ⟨s, hs, w, hw⟩ := hx
      exact ⟨-s, neg_mem hs, -w, by rw [map_neg, hw, map_neg, smul_neg, neg_add]⟩
  let N := (S.addSubgroupOf (chainD E' 1).ker).map (classHom E' 1)
  have hN : N.IsShiftStable (shiftHom (deck hr' 1) 2) := fun x => by
    obtain ⟨w, rfl⟩ := classHom_surjective 1 x
    constructor
    · rintro ⟨s, hs, hsw⟩
      refine ⟨⟨_, chainPush_mem_ker (deck hr' (-1)) s.2⟩, hSshift (-1) s.1 hs, ?_⟩
      apply (bijective_shiftHom_deck hr' 2).1
      refine (classHom_chainPush (deck hr' 1) 1 _ (chainPush_mem_ker _
        (AddMonoidHom.mem_ker.1 (chainPush_mem_ker (deck hr' (-1)) s.2)))).trans (Eq.trans ?_ hsw)
      refine congrArg _ (Subtype.ext ((chainPush_deck_deck hr' 1 (-1) 2 s.1).trans ?_))
      rw [show deck hr' (1 + -1) = ContinuousMap.id E' from
        ContinuousMap.ext fun y => zero_vadd ℤ y, chainPush_id]
    · rintro ⟨s, hs, hsw⟩
      refine ⟨⟨_, chainPush_mem_ker (deck hr' 1) s.2⟩, hSshift 1 s.1 hs, ?_⟩
      rw [← hsw]
      exact (classHom_chainPush (deck hr' 1) 1 s _).symm
  obtain ⟨F₃, hF₃, hF₃'⟩ := exists_aeval_mem_of_nsmul p (bijective_shiftHom_deck hr' 2) (hfg' 2)
    hN (G := (F₂ * f) ^ p ^ a) (by
      rw [Polynomial.map_pow, Polynomial.map_mul]
      exact pow_ne_zero _ (mul_ne_zero hF₂ hf)) fun x => by
      obtain ⟨w, rfl⟩ := classHom_surjective 1 x
      obtain ⟨s, hs, e, v, he⟩ := exists_pow_eq_add_boundary_add_nsmul (p := p) (a := a)
        (chainD E' 2) (chainD E' 1) (chainD_chainD 1) (chainD E 2) (chainD E 1) (chainPush π 3)
        (chainPush π 2) (chainPush π 1) (chainPush_chainD π 2) (chainPush_chainD π 1)
        (chainAct E' 3 G) (chainAct E' 2 G) (chainAct E' 1 G) (chainD_chainAct G 2)
        (chainD_chainAct G 1) (chainPush_deckCover G hπG 1) (chainAct_pow_eq_one hG _)
        (chainPush_surjective_of_isCoveringMap hπ hsurj _)
        (chainPush_surjective_of_isCoveringMap hπ hsurj _)
        (exists_eq_chainAct_sub_of_chainPush_eq_zero G hπ hsurj hπG hfib 2)
        (fun {_} hi {_ _} h => exists_eq_deckCover_sub_of_pow_eq p G hπ hsurj hπG hfib hG hfree 1
          hi h)
        (aeval (chainShift (deck hr' 1) 3) (F₂ * f)) (aeval (chainShift (deck hr' 1) 2) (F₂ * f))
        (aeval (chainShift (deck hr' 1) 1) (F₂ * f)) (aeval (chainShift (deck hr q) 2) (F₂ * f))
        (chainD_aeval _ _ 2) (chainD_aeval _ _ 1)
        (map_aeval_apply _ (chainPush_shift hr hr' hπq 2) _)
        (fun x => (map_aeval_apply (chainAct E' 2 G) (chainAct_shift hr' G hGq 2) _ x).symm)
        S hSG (hSaeval _) (fun s hs => ⟨0, by rw [smul_zero]; exact hSker hs⟩)
        (fun x b hx => by
          obtain ⟨x', hx', e, v, hev⟩ := hB₂ x b hx
          obtain ⟨s, hs, u, hu⟩ := hlift' x' hx'
          refine ⟨s, hs, aeval (chainShift (deck hr q) 3) F₂ e,
            u + aeval (chainShift (deck hr q) 2) F₂ v, ?_⟩
          rw [map_mul, chainD_aeval, nsmul_add, ← map_nsmul (aeval (chainShift (deck hr q) 2) F₂)]
          show aeval (chainShift (deck hr q) 2) F₂ (aeval (chainShift (deck hr q) 2) f x) = _
          rw [hev, map_add, map_add, hu]
          abel)
        w.1 0 (by rw [smul_zero]; exact w.2)
      rw [← map_pow] at he
      have hw' : aeval (chainShift (deck hr' 1) 2) ((F₂ * f) ^ p ^ a) w.1 ∈ (chainD E' 1).ker := by
        rw [AddMonoidHom.mem_ker, chainD_aeval, AddMonoidHom.mem_ker.1 w.2, map_zero]
      have hv : v ∈ (chainD E' 1).ker := by
        refine eq_zero_of_nsmul_chain_eq_zero hp _ ?_
        have h := congrArg (chainD E' 1) he
        rw [AddMonoidHom.mem_ker.1 hw', map_add, map_add, chainD_chainD,
          AddMonoidHom.mem_ker.1 (hSker hs), add_zero, zero_add, map_nsmul] at h
        exact h.symm
      refine ⟨classHom E' 1 ⟨s, hSker hs⟩, ⟨_, hs, rfl⟩, classHom E' 1 ⟨v, hv⟩, ?_⟩
      rw [← classHom_aeval _ _ _ w hw', ← map_nsmul, ← map_add, ← sub_eq_zero, ← map_sub]
      refine classHom_eq_zero_of_chainD_eq (w := e) ?_
      show chainD E' 2 e =
        aeval (chainShift (deck hr' 1) 2) ((F₂ * f) ^ p ^ a) w.1 - (s + p • v)
      rw [he]
      abel
  refine ⟨F₃ * F₁, fun l => ⟨z l, hz l⟩, by
    rw [Polynomial.map_mul]
    exact mul_ne_zero hF₃ hF₁, fun x => ?_, fun x => ?_⟩
  · obtain ⟨w, rfl⟩ := classHom_surjective 0 x
    obtain ⟨e, he⟩ := hkill w.1 w.2
    rw [map_mul]
    show aeval (shiftHom (deck hr' 1) 1) F₃ (aeval (shiftHom (deck hr' 1) 1) F₁ _) = 0
    rw [← classHom_aeval _ _ _ w (by rw [AddMonoidHom.mem_ker, ← he, chainD_chainD]),
      classHom_eq_zero_of_chainD_eq he, map_zero]
  · rw [map_mul]
    show aeval (shiftHom (deck hr' 1) 2) F₃ (aeval (shiftHom (deck hr' 1) 2) F₁ x) ∈ _
    obtain ⟨s, hs, hsx⟩ := hF₃' (aeval (shiftHom (deck hr' 1) 2) F₁ x)
    rw [← hsx]
    have hcl : s ∈ AddSubgroup.closure (Set.range fun v => (⟨gen v, hgen v⟩ :
        (chainD E' 1).ker)) := by
      have hs' : s.1 ∈ S := hs
      rw [show S = (AddSubgroup.closure (Set.range fun v =>
          (⟨gen v, hgen v⟩ : (chainD E' 1).ker))).map (chainD E' 1).ker.subtype by
        rw [AddMonoidHom.map_closure, ← Set.range_comp]; rfl] at hs'
      obtain ⟨s', hs', h⟩ := hs'
      rwa [← show s' = s from Subtype.ext h]
    have := AddSubgroup.mem_map_of_mem (classHom E' 1) hcl
    rw [AddMonoidHom.map_closure, ← Set.range_comp] at this
    exact this

end FarTopology.CG

end
