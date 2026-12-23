import Canon.Lemmas.QuantumGroup.Positivity.Operators.Basis
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Degree
import Canon.Lemmas.QuantumGroup.Positivity.Operators.LevelPerm
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Places
import Canon.Lemmas.QuantumGroup.Positivity.Operators.FormExpansion
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Sigma.Order

/-!
# The operators between two words

An operator from a word `w` to a word `w'` is the same as a map linear over the symmetric
polynomials that carries the multiples of the entry product of `w` at `h = 0` to multiples of that
of `w'`.  These operators are free over the polynomials, on homogeneous products of crossings, one
for each colour preserving permutation of the variables, of degree minus the pairings of the
pairs whose order the permutation reverses.

* `QuantumGroup.PositivityRoute.mem_operators_iff`: the operators by divisibility.
* `QuantumGroup.PositivityRoute.exists_operatorBasis`: the basis.
* `QuantumGroup.PositivityRoute.one_mem_operators`, `mul_mem_operators`, `smul_mem_operators`:
  identities, composites and multiples by polynomials.
-/

open MvPolynomial

noncomputable section

namespace QuantumGroup

namespace PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] (C : CartanDatum I) (ν : I → ℕ)

theorem sum_entries_eq_natDegree {σ J L : Type*} [Fintype σ] [DecidableEq σ] [LinearOrder J]
    [LinearOrder L] (c : σ → J) (a : J → J → ℕ) (p : σ → L) :
    (lineProduct (R := ℝ) c a (entries c p)).natDegree =
      ∑ z ∈ entries c p, a (c z.1) (c z.2) := by
  rw [lineProduct, Polynomial.natDegree_prod_of_monic _ _
    fun z _ => (Polynomial.monic_X_add_C _).pow _]
  exact Finset.sum_congr rfl fun z _ => by rw [Polynomial.natDegree_pow,
    Polynomial.natDegree_X_add_C, mul_one]

omit [Fintype I] in
theorem arrows_eq_zero {i k : I} (h : ¬i < k) : arrows C i k = 0 := by simp [arrows, h]

omit [Fintype I] in
/-- The pairing of two vertices `i < k` is minus the number of arrows. -/
theorem pairing_eq_neg_arrows {i k : I} (h : i < k) :
    C.pairing i k = -(arrows C i k : ℤ) := by
  have h' : C.pairing i k ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (C.cartan_nonpos i k h.ne)
  rw [arrows, if_pos h, Int.toNat_of_nonneg (by omega), neg_neg]

/-- The entry product of a word is the product of the entries of its places. -/
theorem entryProduct_eq_lineProduct (w : Word ν) :
    entryProduct C ν w Polynomial.X =
      lineProduct Sigma.fst (arrows C) (entries Sigma.fst (place w)) := by
  classical
  rw [lineProduct, entries, Finset.prod_filter, Fintype.prod_prod_type, Fintype.prod_sigma]
  simp only [entryProduct, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun s _ => ?_
  simp only [lt_stair_iff]
  by_cases hik : i < k
  · by_cases hp : place w ⟨k, s⟩ < place w ⟨i, r⟩ <;> simp [hik, hp]
  · simp [hik, arrows_eq_zero C hik]

/-- The entry product at `h = 0`. -/
def entryRoots (w : Word ν) : Pol ν := (entryProduct C ν w Polynomial.X).coeff 0

/-- A lift to polynomials in `h` gives an operator. -/
theorem mem_operators_of_lifts {w w' : Word ν} {f : Module.End ℝ (Pol ν)}
    (hf : Lifts (symmetricPart ν : Set (Pol ν)) (entryProduct C ν w Polynomial.X)
      (entryProduct C ν w' Polynomial.X) f) : f ∈ operators C ν w w' := by
  obtain ⟨G, h1, h2, h3, h4⟩ := hf
  let π : Polynomial (Pol ν) →ₗ[ℝ] Module' C ν w := (Ideal.Quotient.mkₐ ℝ _).toLinearMap
  let π' : Polynomial (Pol ν) →ₗ[ℝ] Module' C ν w' := (Ideal.Quotient.mkₐ ℝ _).toLinearMap
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 Ideal.Quotient.mk_surjective)
  have key : ∀ g, π' (G (s (π g))) = π' (G g) := by
    intro g
    have h : π (s (π g)) = π g := LinearMap.congr_fun hs (π g)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h)
    rw [← sub_eq_zero, ← map_sub, ← map_sub, hq, show relation C ν w =
      Polynomial.X * entryProduct C ν w Polynomial.X from rfl, mul_assoc, h1]
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mem_span_singleton.2 (mul_dvd_mul_left _ (h3 q)))
  refine ⟨(π'.comp G).comp s, ?_, ?_, fun g => ⟨G g, key g, h4 g⟩⟩
  · intro m
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective m
    have hk := key (Polynomial.X * g)
    rw [h1] at hk
    rw [← map_mul]
    exact hk.trans ((map_mul (Ideal.Quotient.mk _) _ _).trans
      (congrArg (_ * ·) (key g).symm))
  · intro t ht m
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective m
    have hk := key (Polynomial.C t * g)
    rw [h2 t ht] at hk
    rw [← map_mul]
    exact hk.trans ((map_mul (Ideal.Quotient.mk _) _ _).trans
      (congrArg (_ * ·) (key g).symm))

/-- An operator is linear over the symmetric polynomials. -/
theorem operators_linear {w w' : Word ν} {f : Module.End ℝ (Pol ν)} (hf : f ∈ operators C ν w w')
    {s : Pol ν} (hs : s ∈ symmetricPart ν) (g : Pol ν) : f (s * g) = s * f g := by
  obtain ⟨F, -, h2, h3⟩ := hf
  obtain ⟨a, ha, ha0⟩ := h3 (Polynomial.C g)
  obtain ⟨b, hb, hb0⟩ := h3 (Polynomial.C s * Polynomial.C g)
  rw [map_mul, h2 s hs, ha, ← map_mul] at hb
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 hb)
  have h0 := congrArg (Polynomial.coeff · 0) hq
  simp only [Polynomial.coeff_sub, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero, relation,
    Polynomial.coeff_X_zero, zero_mul, sub_eq_zero] at h0 ha0 hb0
  rw [← ha0, h0, hb0]

/-- An operator carries multiples of the roots of `w` to multiples of the roots of `w'`. -/
theorem operators_dvd {w w' : Word ν} {f : Module.End ℝ (Pol ν)} (hf : f ∈ operators C ν w w')
    (g : Pol ν) : entryRoots C ν w' ∣ f (entryRoots C ν w * g) := by
  obtain ⟨F, h1, -, h3⟩ := hf
  obtain ⟨a, ha, ha0⟩ := h3 (entryProduct C ν w Polynomial.X * Polynomial.C g)
  have h0 : Ideal.Quotient.mk (Ideal.span {relation C ν w'}) (Polynomial.X * a) = 0 := by
    rw [map_mul, ← ha, ← h1, ← map_mul]
    rw [show Ideal.Quotient.mk (Ideal.span {relation C ν w})
      (Polynomial.X * (entryProduct C ν w Polynomial.X * Polynomial.C g)) = 0 from
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨Polynomial.C g, by
          rw [relation]; ring⟩)]
    exact map_zero F
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  rw [relation, mul_assoc] at hq
  refine ⟨q.coeff 0, ?_⟩
  rw [entryRoots, entryRoots, ← Polynomial.mul_coeff_zero, ← mul_left_cancel₀ Polynomial.X_ne_zero
    hq, ha0, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero]

omit [Fintype I] [LinearOrder I] in
/-- A colour preserving permutation of the variables comes from permutations of the levels. -/
theorem exists_levelPerm {u : Equiv.Perm (Var ν)} (hu : ∀ v, (u v).1 = v.1) :
    ∃ σ : ∀ i, Equiv.Perm (Fin (ν i)), ⇑u = fun v : Var ν => (⟨v.1, σ v.1 v.2⟩ : Var ν) := by
  have h : ∀ (i : I) (r : Fin (ν i)), ∃ s : Fin (ν i), u ⟨i, r⟩ = ⟨i, s⟩ := fun i r => by
    rcases he : u ⟨i, r⟩ with ⟨k, s⟩
    obtain rfl : k = i := (congrArg Sigma.fst he).symm.trans (hu _)
    exact ⟨s, rfl⟩
  choose f hf using h
  have hinj : ∀ i, Function.Injective (f i) := fun i r r' e => by
    have := u.injective ((hf i r).trans ((congrArg (Sigma.mk i) e).trans (hf i r').symm))
    exact eq_of_heq (Sigma.mk.inj_iff.1 this).2
  refine ⟨fun i => Equiv.ofBijective (f i) (Finite.injective_iff_bijective.1 (hinj i)), ?_⟩
  funext v
  exact hf v.1 v.2

variable {ν}

/-- The operators between two words have a basis over the polynomials of homogeneous products of
crossings, indexed by the colour preserving permutations of the variables. -/
theorem exists_operatorBasis (hC : ∀ i, C.pairing i i = 2) (w w' : Word ν) :
    ∃ ψ : {u : Equiv.Perm (Var ν) // ∀ v, (u v).1 = v.1} → Module.End ℝ (Pol ν),
      (∀ u, ψ u ∈ operators C ν w w' ∧
        (Lifts (symmetricPart ν : Set (Pol ν)) (entryProduct C ν w Polynomial.X)
          (entryProduct C ν w' Polynomial.X) (ψ u)) ∧
        ∃ m : ℤ, ShiftsDegree (ψ u) m ∧
          operatorDegree C ν w w' m = permDegree C Sigma.fst (place w) (place w') u.1) ∧
      (∀ f : Module.End ℝ (Pol ν), (∀ s ∈ symmetricPart ν, ∀ g, f (s * g) = s * f g) →
        (∀ g, entryRoots C ν w' ∣ f (entryRoots C ν w * g)) →
          ∃ P : {u : Equiv.Perm (Var ν) // ∀ v, (u v).1 = v.1} → Pol ν, f = ∑ u, P u • ψ u) ∧
      ∀ P : {u : Equiv.Perm (Var ν) // ∀ v, (u v).1 = v.1} → Pol ν,
        ∑ u, P u • ψ u = 0 → P = 0 := by
  classical
  suffices h : ∃ ψ : {u : Equiv.Perm (Var ν) // ∀ v, (u v).1 = v.1} → Module.End ℝ (Pol ν),
      (∀ u, Lifts (symmetricPart ν : Set (Pol ν)) (entryProduct C ν w Polynomial.X)
          (entryProduct C ν w' Polynomial.X) (ψ u) ∧
        ∃ m : ℤ, ShiftsDegree (ψ u) m ∧
          operatorDegree C ν w w' m = permDegree C Sigma.fst (place w) (place w') u.1) ∧
      (∀ f : Module.End ℝ (Pol ν), (∀ s ∈ symmetricPart ν, ∀ g, f (s * g) = s * f g) →
        (∀ g, entryRoots C ν w' ∣ f (entryRoots C ν w * g)) →
          ∃ P : {u : Equiv.Perm (Var ν) // ∀ v, (u v).1 = v.1} → Pol ν, f = ∑ u, P u • ψ u) ∧
      ∀ P : {u : Equiv.Perm (Var ν) // ∀ v, (u v).1 = v.1} → Pol ν,
        ∑ u, P u • ψ u = 0 → P = 0 by
    obtain ⟨ψ, h1, h2, h3⟩ := h
    exact ⟨ψ, fun u => ⟨mem_operators_of_lifts C ν (h1 u).1, h1 u⟩, h2, h3⟩
  rcases Nat.eq_zero_or_eq_succ_pred (Fintype.card (Var ν)) with hN | hN
  · have : IsEmpty (Var ν) := Fintype.card_eq_zero_iff.1 hN
    have hsub : ∀ v : Word ν, entryProduct C ν v Polynomial.X = 1 := fun v => by
      rw [entryProduct_eq_lineProduct, lineProduct, Finset.prod_eq_one]
      exact fun z _ => isEmptyElim z.1
    refine ⟨fun _ => 1, fun u => ⟨by rw [hsub, hsub]; exact Lifts.one, 0, ShiftsDegree.one, ?_⟩,
      fun f hf _ => ⟨fun _ => f 1, ?_⟩, fun P hP => ?_⟩
    · simp [operatorDegree, hsub, permDegree]
    · refine LinearMap.ext fun g => ?_
      obtain ⟨r, rfl⟩ := C_surjective (R := ℝ) (Var ν) g
      rw [Fintype.sum_subsingleton _ ⟨1, fun v => rfl⟩]
      have hr := hf (MvPolynomial.C r) (fun σ => rename_C _ r) 1
      rw [mul_one] at hr
      simp [hr, mul_comm]
    · funext u
      have h := LinearMap.congr_fun hP 1
      rw [Fintype.sum_subsingleton _ u] at h
      simpa using h
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (Var ν) = n + 1 := ⟨_, hN⟩
  let o : Fin (n + 1) ≃o (Σₗ i, Fin (ν i)) :=
    monoEquivOfFin _ ((Fintype.card_congr toLex.symm).trans hn)
  let e : Var ν ≃ Fin (n + 1) := toLex.trans o.symm.toEquiv
  let c : Fin (n + 1) → I := fun x => (e.symm x).1
  have hc : Monotone c := fun x y h => by
    have h' := o.monotone h
    rw [Sigma.Lex.le_def] at h'
    rcases h' with h' | ⟨h', -⟩
    · exact h'.le
    · exact h'.le
  have hce : ∀ v, c (e v) = v.1 := fun v => congrArg Sigma.fst (e.symm_apply_apply v)
  have hN' : ∑ i, ν i = n + 1 := by simpa [Fintype.card_sigma] using hn
  let P : Word ν → Equiv.Perm (Fin (n + 1)) := fun v =>
    (e.symm.trans (Equiv.ofBijective _ (place_bijective v))).trans (finCongr hN')
  have hPe : ∀ (v : Word ν) x, (P v (e x) : ℕ) = place v x := fun v x => by simp [P]
  have hlay : ∀ v, Young.IsLayout c (P v) := by
    intro v x y hxy hlt
    obtain ⟨⟨i, r⟩, rfl⟩ := e.surjective x
    obtain ⟨⟨k, s⟩, rfl⟩ := e.surjective y
    rw [hce, hce] at hxy
    obtain rfl : i = k := hxy
    change (P v _ : ℕ) < P v _
    rw [hPe, hPe]
    refine place_lt_place v (lt_of_not_ge fun h => absurd hlt (not_lt.2 ?_))
    exact o.symm.monotone (Sigma.Lex.le_def.2 (Or.inr ⟨rfl, h⟩))
  let φ : Pol ν ≃ₐ[ℝ] MvPolynomial (Fin (n + 1)) ℝ := renameEquiv ℝ e
  have hφ : ∀ f, φ f = rename e f := fun f => rfl
  have hψ : ∀ f, φ.symm f = rename e.symm f := fun f => rfl
  have hsym₁ : ∀ s : MvPolynomial (Fin (n + 1)) ℝ, Young.IsColourSymmetric c s →
      φ.symm s ∈ symmetricPart ν := by
    intro s hs σ
    have h := congrArg (rename e.symm) (hs (e.permCongr (levelPerm ν σ)) fun x => by
      obtain ⟨v, rfl⟩ := e.surjective x
      simp [Equiv.permCongr_apply, hce, levelPerm])
    rw [rename_rename] at h
    rw [hψ, rename_rename]
    conv_rhs => rw [← h]
    congr 2
    funext x
    simp [levelPerm]
  have hsym₂ : ∀ s ∈ symmetricPart ν, Young.IsColourSymmetric c (φ s) := by
    intro s hs u hu
    obtain ⟨σ, hσ⟩ := exists_levelPerm ν (u := e.symm.permCongr u) fun v => by
      simpa [Equiv.permCongr_apply, c] using (hu (e v)).trans (hce v)
    rw [hφ, rename_rename]
    conv_rhs => rw [← hs σ, ← hσ, rename_rename]
    congr 2
    funext v
    simp [Equiv.permCongr_apply]
  have hE : ∀ v, (entryProduct C ν v Polynomial.X).map
      (φ : Pol ν →+* MvPolynomial (Fin (n + 1)) ℝ) =
        lineProduct c (arrows C) (entries c (P v)) := by
    intro v
    rw [entryProduct_eq_lineProduct, lineProduct, lineProduct, Polynomial.map_prod]
    refine Finset.prod_equiv (e.prodCongr e) (fun z => ?_) fun z _ => ?_
    · simp only [mem_entries, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, hce]
      refine and_congr_right fun _ => ?_
      rw [Fin.lt_def, Fin.lt_def, hPe, hPe]
    · simp [hce, hφ, Polynomial.map_pow]
  have hE' : ∀ v, (lineProduct c (arrows C) (entries c (P v))).map
      (φ.symm : MvPolynomial (Fin (n + 1)) ℝ →+* Pol ν) = entryProduct C ν v Polynomial.X := by
    intro v
    rw [← hE, Polynomial.map_map]
    refine (congrArg (Polynomial.map · _) ?_).trans Polynomial.map_id
    exact RingHom.ext fun f => φ.symm_apply_apply f
  have hroots : ∀ v, φ (entryRoots C ν v) = rootProduct c (arrows C) (entries c (P v)) := by
    intro v
    rw [← coeff_zero_lineProduct, ← hE, Polynomial.coeff_map]
    rfl
  obtain ⟨ψ, hψ₁, hψ₂, hψ₃⟩ :=
    Young.exists_crossingBasis (R := ℝ) (arrows C) hc (hlay w) (hlay w')
  let T : {u : Equiv.Perm (Var ν) // ∀ v, (u v).1 = v.1} ≃ Young.Preserving c :=
    e.permCongr.subtypeEquiv fun u => ⟨fun h x => by
      obtain ⟨v, rfl⟩ := e.surjective x
      simp [Equiv.permCongr_apply, hce, h v],
      fun h v => by
        have h' := h (e v)
        simpa [Equiv.permCongr_apply, hce] using h'⟩
  let conjugate (F : Module.End ℝ (MvPolynomial (Fin (n + 1)) ℝ)) : Module.End ℝ (Pol ν) :=
    (φ.symm.toLinearMap.comp F).comp φ.toLinearMap
  have hconj : ∀ (Q : Young.Preserving c → MvPolynomial (Fin (n + 1)) ℝ) f,
      φ.symm ((∑ u, Q u • ψ u) (φ f)) = (∑ u, φ.symm (Q (T u)) • conjugate (ψ (T u))) f := by
    intro Q f
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact (T.sum_comp _).symm
  refine ⟨fun u => conjugate (ψ (T u)),
    fun u => ⟨?_, Young.crossingShift c (arrows C) (P w) (P w') (T u).1, ?_, ?_⟩,
    fun f hf hdvd => ?_,
    fun Q hQ => ?_⟩
  · have h := (hψ₁ (T u)).1.map φ.symm (S' := (symmetricPart ν : Set (Pol ν))) hsym₂
    rwa [hE', hE', AlgEquiv.symm_symm] at h
  · exact (hψ₁ (T u)).2.map φ.symm
      (fun h => by rw [hψ]; exact h.rename_isHomogeneous)
      (fun h => by rw [AlgEquiv.symm_symm, hφ]; exact h.rename_isHomogeneous)
  · have hdeg : ∀ v, (entryProduct C ν v Polynomial.X).natDegree =
        ∑ z ∈ entries c (P v), arrows C (c z.1) (c z.2) := fun v => by
      rw [← sum_entries_eq_natDegree (c := c), ← hE]
      exact (Polynomial.natDegree_map_eq_of_injective
        (f := (φ : Pol ν →+* MvPolynomial (Fin (n + 1)) ℝ)) φ.injective _).symm
    rw [operatorDegree, hdeg, hdeg, Young.crossingShift_eq c (arrows C) hc C.pairing hC
      (fun i k => C.symm i k) (fun i k h => pairing_eq_neg_arrows C h) (hlay w) (hlay w')
      (T u).2, permDegree]
    refine congrArg Neg.neg ?_
    rw [← (e.trans (P w)).sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← (e.trans (P w)).sum_comp]
    refine Finset.sum_congr rfl fun y _ => if_congr ?_ (by simp [hce]) rfl
    have hT : ∀ z, (P w' * (T u).1 * (P w)⁻¹) ((e.trans (P w)) z) = P w' (e (u.1 z)) := fun z => by
      simp only [Equiv.Perm.mul_apply, Equiv.trans_apply, Equiv.Perm.coe_inv,
        Equiv.symm_apply_apply]
      refine congrArg _ ?_
      change e (u.1 (e.symm (e z))) = _
      rw [Equiv.symm_apply_apply]
    rw [hT, hT]
    refine and_congr ?_ ?_ <;>
      simp only [Equiv.trans_apply, Fin.lt_def, hPe]
  · have hlin : Young.IsSymmetricLinear c ((φ.toLinearMap.comp f).comp φ.symm.toLinearMap) :=
      fun s hs g => by simp [hf _ (hsym₁ s hs)]
    obtain ⟨Q, hQ⟩ := hψ₂ _ hlin fun g => by
      have h := map_dvd φ (hdvd (φ.symm g))
      rw [hroots] at h
      rw [← hroots w]
      simpa using h
    refine ⟨fun u => φ.symm (Q (T u)), LinearMap.ext fun g => ?_⟩
    rw [← hconj, ← hQ]
    simp
  · have h := hψ₃ (fun x => φ (Q (T.symm x))) (LinearMap.ext fun g => φ.symm.injective ?_)
    · funext u
      simpa using congrFun h (T u)
    · rw [← φ.apply_symm_apply g, hconj]
      simpa using LinearMap.congr_fun hQ (φ.symm g)

/-- The operators between two words are the maps linear over the symmetric polynomials that carry
multiples of the roots of the first to multiples of the roots of the second. -/
theorem mem_operators_iff (hC : ∀ i, C.pairing i i = 2) {w w' : Word ν}
    {f : Module.End ℝ (Pol ν)} :
    f ∈ operators C ν w w' ↔ (∀ s ∈ symmetricPart ν, ∀ g, f (s * g) = s * f g) ∧
      ∀ g, entryRoots C ν w' ∣ f (entryRoots C ν w * g) := by
  classical
  refine ⟨fun h => ⟨fun s hs => operators_linear C ν h hs, operators_dvd C ν h⟩, fun h => ?_⟩
  obtain ⟨ψ, hψ, hspan, -⟩ := exists_operatorBasis C hC w w'
  obtain ⟨P, rfl⟩ := hspan f h.1 h.2
  exact Submodule.sum_mem _ fun u _ => mem_operators_of_lifts C ν ((hψ u).2.1.smul (P u))

/-- The identity is an operator from a word to itself. -/
theorem one_mem_operators (w : Word ν) : (1 : Module.End ℝ (Pol ν)) ∈ operators C ν w w :=
  mem_operators_of_lifts C ν Lifts.one

/-- Composites of operators are operators. -/
theorem mul_mem_operators (hC : ∀ i, C.pairing i i = 2) {w w' w'' : Word ν}
    {f g : Module.End ℝ (Pol ν)} (hf : f ∈ operators C ν w w') (hg : g ∈ operators C ν w' w'') :
    g * f ∈ operators C ν w w'' := by
  rw [mem_operators_iff C hC] at hf hg ⊢
  refine ⟨fun s hs p => by simp [hf.1 s hs, hg.1 s hs], fun p => ?_⟩
  obtain ⟨q, hq⟩ := hf.2 p
  rw [Module.End.mul_apply, hq]
  exact hg.2 q

/-- Multiples of operators by polynomials are operators. -/
theorem smul_mem_operators (hC : ∀ i, C.pairing i i = 2) {w w' : Word ν}
    {f : Module.End ℝ (Pol ν)} (p : Pol ν) (hf : f ∈ operators C ν w w') :
    p • f ∈ operators C ν w w' := by
  rw [mem_operators_iff C hC] at hf ⊢
  refine ⟨fun s hs g => ?_, fun g => ?_⟩
  · simp [hf.1 s hs, mul_left_comm]
  · simpa using (hf.2 g).mul_left p

end PositivityRoute

end QuantumGroup

end
