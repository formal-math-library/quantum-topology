/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.ResidueRank.Symmetrisation
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.Ordering
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.Pairing

/-!
# The dimension of a truncation as the rank of a pairing

For variables listed in an order in which the projected currents may be moved, the piece of the
truncation with these nodes has the dimension of the rank of `pairingValue` on the projected
polynomials.

## Main statements

* `QuantumAffine.LoopAction.range_wordVector_mulLeft`.
* `QuantumAffine.LoopAction.finrank_truncSpace`.
-/

open Module
open scoped Polynomial

namespace QuantumAffine.LoopAction

variable {K I V σ : Type*} [Field K] [AddCommGroup V] [Module K V] [DecidableEq σ]
  {C : I → I → ℤ} {d : I → ℕ} {q : Kˣ} (A : LoopAction C d q V) (node : σ → I)

/-- The product of the projecting polynomials at the variables of a list. -/
noncomputable def listProjector (e : I → K[X]) (l : List σ) : MvPolynomial σ K :=
  (l.map fun b => Polynomial.aeval (MvPolynomial.X b : MvPolynomial σ K) (e (node b))).prod

omit [DecidableEq σ] in
/-- The projector of a longer list. -/
theorem listProjector_cons (e : I → K[X]) (a : σ) (l : List σ) :
    listProjector node e (a :: l) =
      Polynomial.aeval (MvPolynomial.X a : MvPolynomial σ K) (e (node a)) * listProjector node e l :=
  List.prod_cons

/-- A current on a word is a longer word. -/
theorem current_wordVector {a : σ} {l : List σ} (ha : a ∉ l) (v : V)
    (hown : ownDegree C d q (node a) * ownDegree C d q (node a) ≠ 1) (p : K[X])
    (g : MvPolynomial σ K) :
    A.current (node a) p (A.wordVector node v l g) = A.wordVector node v (a :: l)
      (Polynomial.aeval (MvPolynomial.X a : MvPolynomial σ K) p * forgetVariable a g) := by
  rw [A.current_apply hown, Polynomial.sum_def, LinearMap.sum_apply, Polynomial.aeval_eq_sum_range,
    Finset.sum_mul, map_sum,
    Finset.sum_subset (s₂ := Finset.range (p.natDegree + 1)) Polynomial.supp_subset_range_natDegree_succ
      fun k _ hk => by rw [Polynomial.notMem_support_iff.mp hk, zero_smul, LinearMap.zero_apply]]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.smul_apply, ← A.wordVector_cons node v ha, smul_mul_assoc, map_smul]

/-- **The span of the projected words of a list** is the image of the multiples of its
projector. -/
theorem range_wordVector_mulLeft
    (hown : ∀ i, ownDegree C d q i * ownDegree C d q i ≠ 1) (e : I → K[X]) (v : V) :
    ∀ {l : List σ}, l.Nodup →
      LinearMap.range (A.wordVector node v l ∘ₗ LinearMap.mulLeft K (listProjector node e l)) =
        A.wordSpan e v (l.map node)
  | [], _ => by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨1, ?_⟩)
    · rintro _ ⟨g, rfl⟩
      rw [LinearMap.comp_apply, wordVector_nil]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    · simp [wordVector_nil, listProjector]
  | a :: l, hl => by
    rw [List.nodup_cons] at hl
    obtain ⟨ha, hl⟩ := hl
    have hfix : forgetVariable a (listProjector (K := K) node e l) = listProjector node e l := by
      rw [listProjector, map_list_prod, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun b hb => ?_)
      rw [Function.comp_apply, ← Polynomial.aeval_algHom_apply,
        forgetVariable_X_of_ne fun h : b = a => ha (h ▸ hb)]
    rw [List.map_cons, wordSpan, ← range_wordVector_mulLeft hown e v hl]
    refine le_antisymm ?_ (iSup_le fun p => ?_)
    · rintro _ ⟨g, rfl⟩
      induction g using MvPolynomial.induction_on' with
      | add g g' hg hg' => rw [map_add]; exact add_mem hg hg'
      | monomial s r =>
        rw [show MvPolynomial.monomial s r = r • (MvPolynomial.X a ^ s a *
            forgetVariable a (MvPolynomial.monomial s (1 : K))) by
          rw [forgetVariable_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
            one_mul, Finsupp.single_add_erase, MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
          map_smul]
        refine Submodule.smul_mem _ _ ?_
        have h := A.current_mem_applied (M := LinearMap.range (A.wordVector node v l ∘ₗ
            LinearMap.mulLeft K (listProjector node e l))) ⟨MvPolynomial.monomial s 1, rfl⟩
          (node a) (e (node a)) (Polynomial.X ^ s a)
        rw [LinearMap.comp_apply, A.current_wordVector node ha v (hown _), LinearMap.mulLeft_apply,
          map_mul (forgetVariable a), map_mul (Polynomial.aeval _), hfix, map_pow,
          Polynomial.aeval_X] at h
        rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, listProjector_cons]
        convert h using 2
        ring
    · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      refine ⟨Polynomial.aeval (MvPolynomial.X a) p * forgetVariable a g, ?_⟩
      rw [LinearMap.comp_apply, LinearMap.comp_apply, A.current_wordVector node ha v (hown _),
        LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, map_mul (forgetVariable a),
        map_mul (Polynomial.aeval _), hfix, listProjector_cons]
      congr 1
      ring

variable [Fintype I] [DecidableEq I] [IsAlgClosed K] [FiniteDimensional K V]
  {m : I × Kˣ →₀ ℤ} {c : I → Kˣ} {v : V}

/-- **The dimension of a piece of the truncation** is the rank of the pairing of the projected
words. -/
theorem finrank_truncSpace (hdiag : ∀ i, C i i = 2) (hoff : ∀ i j, i ≠ j → C i j ≤ 0)
    (hd : ∀ i, 0 < d i) (hq : ¬ IsOfFinOrder q) (hsh : ShortStrings C d)
    (hv : ∀ x, A.cartan x v = monomialEigen d q m x • v) (hne : v ≠ 0)
    (hplus : ∀ i n, A.xPlus i n v = 0) (hs : A.IsSimple) (hfull : A.IsFull)
    {eM eP : I → K[X]} (heM : ∀ i, A.IsProjectorAt i (c i) (eM i))
    (heP : ∀ i, A.swap.IsProjectorAt i (c i) (eP i)) {l : List σ} (hl : l.Nodup)
    (hlM : (l.map node).Pairwise fun b a => a = b ∨ A.Movable eM a b)
    (hlP : (l.map node).Pairwise fun b a => a = b ∨ A.swap.Movable eP b a) :
    finrank K (A.truncSpace m c fun i => (l.map node).count i) =
      finrank K (LinearMap.range (LinearMap.pi fun Ps : σ → K[X] =>
        pairingValue node (exchangeDegree C d q)
            (fun i => PowerSeries.mk fun k => monomialEigen d q m (.inl (i, k)))
            (fun i => monomialEigen d q m (.inr (i, 0)))
            (fun i => ((q : K) ^ d i - ((q : K) ^ d i)⁻¹)⁻¹)
            (l.map fun b => (node b, eP (node b) * Ps b)) l ∘ₗ
          LinearMap.mulLeft K (listProjector node eM l))) := by
  have hdq : ∀ i, (q : K) ^ d i - ((q : K) ^ d i)⁻¹ ≠ 0 := by
    intro i he
    have h2 : q ^ (d i + d i) = q ^ 0 := by
      rw [pow_zero, pow_add]
      refine Units.ext ?_
      rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one]
      nth_rw 2 [sub_eq_zero.mp he]
      exact mul_inv_cancel₀ (pow_ne_zero _ q.ne_zero)
    have := injective_pow_iff_not_isOfFinOrder.mpr hq h2
    have := hd i
    omega
  have hq' : ¬ IsOfFinOrder q⁻¹ := fun h => hq (by simpa using h.inv)
  have hinj := rootSum_injective (C := C) hq hd hsh
  have htop := A.iSup_layer_eq_top hdq hv hplus hne hs
  have hown := fun i => ownDegree_mul_self_ne_one hdiag hd hq (C := C) i
  have hown' := fun i => ownDegree_mul_self_ne_one hdiag hd hq' (C := C) i
  set f := A.wordVector node v l ∘ₗ LinearMap.mulLeft K (listProjector node eM l)
  have hrange : LinearMap.range f = A.truncSpace m c fun i => (l.map node).count i := by
    rw [A.truncSpace_eq_wordSpan hdiag hoff hd hq hinj hv htop heM hlM]
    exact A.range_wordVector_mulLeft node hown eM v hl
  rw [← hrange]
  refine Cluster.ResidueRank.finrank_range_eq_of_ker_eq (Submodule.ext fun g => ?_)
  simp only [LinearMap.mem_ker]
  have hcomp : ∀ Ps : σ → K[X],
      (((l.map node).zip (l.map Ps)).foldl (fun w y => A.swap.current y.1 (eP y.1 * y.2) w) (f g)) =
        pairingValue node (exchangeDegree C d q)
            (fun i => PowerSeries.mk fun k => monomialEigen d q m (.inl (i, k)))
            (fun i => monomialEigen d q m (.inr (i, 0)))
            (fun i => ((q : K) ^ d i - ((q : K) ^ d i)⁻¹)⁻¹)
            (l.map fun b => (node b, eP (node b) * Ps b)) l (listProjector node eM l * g) • v := by
    intro Ps
    rw [← A.foldl_raising_wordVector node hv hne hplus hfull hdq hown'
      (l.map fun b => (node b, eP (node b) * Ps b)) hl (by simp), List.zip_map', List.foldl_map,
      List.foldl_map]
    rfl
  refine ⟨fun h0 => funext fun Ps => ?_, fun h0 => ?_⟩
  · have h := hcomp Ps
    rw [h0] at h
    have hz : ∀ L : List (I × K[X]),
        L.foldl (fun w y => A.swap.current y.1 (eP y.1 * y.2) w) (0 : V) = 0 := by
      intro L
      induction L with
      | nil => rfl
      | cons y L ih => simpa using ih
    rw [hz] at h
    exact (smul_eq_zero.mp h.symm).resolve_right hne
  · refine A.eq_zero_of_forall_foldl_eq_zero hdiag hoff hd hq hinj hv htop hsh hne hs heP hlP
      (hrange ▸ LinearMap.mem_range_self f g) fun ps hps => ?_
    rw [List.length_map] at hps
    have hps' : ps = l.map fun b => ps.getD (l.idxOf b) 0 := by
      refine List.ext_getElem (by simp [hps]) fun k h1 h2 => ?_
      rw [List.getElem_map, hl.idxOf_getElem]
      simp [List.getD, h1]
    rw [hps', hcomp]
    have hval := congrFun h0 fun b => ps.getD (l.idxOf b) 0
    simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      Pi.zero_apply] at hval
    rw [hval, zero_smul]

end QuantumAffine.LoopAction
