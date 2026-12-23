/-
The dimensions of modules over the specialised De Concini-Kac form at regular points of the torus.
-/
import Canon.Lemmas.QuantumGroup.DCK.ExtremalVector
import Canon.Lemmas.QuantumGroup.DCK.LatticeMonomials
import Canon.Lemmas.QuantumGroup.DCK.VermaReduction
import Canon.Lemmas.SatakeTheory.Braiding.Homogeneous

/-!
# Modules over regular points of the torus

Let `ζ` be a primitive `l`-th root of unity, `l > 1` odd and prime to every `d_i`, and `V ≠ 0` a
finite-dimensional module over the specialised De Concini–Kac form on which the `E_β ^ l` and the
`F_β ^ l` are zero and the `K_μ ^ l` are scalars `t μ`.  If `t β ^ 2 ≠ 1` for all roots `β`, then
the dimension of `V` is at least `l ^ N`, where `N` is the number of positive roots.

The braid automorphisms of a longest word carry a highest vector `v` of `V` to a vector that is not
zero, so the product of all `F_β ^ (l - 1)` does not kill `v`.  Hence the `l ^ N` monomials in the
`F_β` with exponents below `l` map `v` to independent vectors.

## Main results

* `QuantumGroup.Uq.exists_isHighest`: highest vectors exist.
* `QuantumGroup.Uq.IsHighest.exists_apply_ne_zero`: the reflections of a highest vector.
* `QuantumGroup.Uq.IsHighest.prod_le_finrank`: a bound for the dimension of a module with a highest
  vector, from the monomials in the `F_β` that do not kill it.
* `QuantumGroup.Uq.pow_length_le_finrank`: the bound at a regular point.
-/

noncomputable section

open Finsupp

namespace QuantumGroup

namespace Uq

variable {I : Type*} {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ} {l : ℕ} {V : Type*}
  [AddCommGroup V] [Module k V] {ρ : deConciniKacSpecialization k C ζ →ₐ[k] Module.End k V}
  {P : (I →₀ ℤ) → Submodule k V} {γ : I →₀ ℤ} {v : V} {χ : (I →₀ ℤ) → k} {w : List I}

/-- Exponents of the monomials of a reduced word that lie below others of at most the same height
are the same. -/
theorem eq_of_le_of_height_le (hw : C.IsReducedWord w) {a b : Fin w.length → ℕ} (hab : a ≤ b)
    (h : height (C.wordWeight w b) ≤ height (C.wordWeight w a)) : a = b := by
  have hpos (r) : 0 < height (C.wordRoot w r) :=
    Finset.sum_pos (fun i hi => (hw.wordRoot_nonneg C r i).lt_of_ne' (mem_support_iff.1 hi))
      (support_nonempty_iff.2 (C.wordRoot_ne_zero w r))
  have e (c : Fin w.length → ℕ) :
      height (C.wordWeight w c) = ∑ r, (c r : ℤ) * height (C.wordRoot w r) := by
    simp [CartanDatum.wordWeight_apply]
  rw [e, e] at h
  have hle (r) (_ : r ∈ Finset.univ) : (a r : ℤ) * height (C.wordRoot w r) ≤
      b r * height (C.wordRoot w r) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hab r) (hpos r).le
  have := (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) h)
  funext r
  exact_mod_cast mul_right_cancel₀ (hpos r).ne' (this r (Finset.mem_univ r))

variable [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) (hg : IsGoodValue C ζ)

/-- A linear map kills a combination of monomials of two sets if it kills the monomials in both. -/
theorem map_eq_zero_of_mem_span_specMonomial {N : Type*} [AddCommGroup N] [Module k N]
    (hw : C.IsLongestWord w) {s t : Set ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))}
    {x : deConciniKacSpecialization k C ζ}
    (hs : x ∈ Submodule.span k (specMonomial hC hg hw '' s))
    (ht : x ∈ Submodule.span k (specMonomial hC hg hw '' t))
    (f : deConciniKacSpecialization k C ζ →ₗ[k] N)
    (h : ∀ p ∈ s, p ∈ t → f (specMonomial hC hg hw p) = 0) : f x = 0 := by
  obtain ⟨b, hb⟩ := exists_basis_specMonomial hC hg hw
  rw [← hb, b.mem_span_image] at hs ht
  rw [← b.linearCombination_repr x, linearCombination_apply, map_finsuppSum]
  exact Finset.sum_eq_zero fun p hp => (map_smul f _ _).trans (by
    rw [hb, h p (hs hp) (ht hp), smul_zero])

/-- The braid automorphism `T_i` reflects the degrees. -/
theorem braidSpec_mem_specPart (i : I) {γ : I →₀ ℤ}
    {x : deConciniKacSpecialization k C ζ} (hx : x ∈ specPart hg γ) :
    braidSpec hC hg i x ∈ specPart hg (C.rootLatticeReflection i γ) := by
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, h⟩ := exists_mem_gradedPart_of_generators
    (C.rootLatticeReflection i : (I →₀ ℤ) →+ (I →₀ ℤ))
    (T := (braidSpec hC hg i).toAlgHom.comp (specHom hg)) (θ := specHom hg)
    (fun j => ⟨_, braidE_mem_gradedPart i j, (specHom_braidE hg hC i j).symm⟩)
    (fun j => ⟨_, braidF_mem_gradedPart i j, (specHom_braidF hg hC i j).symm⟩)
    (fun μ => ⟨_, K_mem_gradedPart _ _ _ (C.rootLatticeReflection i μ),
      (specHom_K_rootLatticeReflection hg hC i μ).symm⟩) hx
  exact ⟨y, hy, h.symm⟩

include hC hg in
/-- **A highest vector** in a module over an algebraically closed field on which the `E_β ^ l` are
zero. -/
theorem exists_isHighest [IsAlgClosed k] [FiniteDimensional k V] [Nontrivial V]
    (hw : C.IsLongestWord w)
    (hE : ∀ r, ρ (deConciniKacSpecialization.posRootVector k C ζ w r ^ l) = 0) :
    ∃ v χ, IsHighest ρ (fun _ => ⊤) 0 v χ := by
  -- a monomial in the `E_β` of the largest height that does not act by zero
  have hlt : {c | ρ (specMonomial hC hg hw (0, 0, c)) ≠ 0} ⊆ {c | ∀ r, c r ∈ Set.Iio l} :=
      fun c hc r => by
    by_contra hr
    refine hc ?_
    rw [specMonomial_eq_mul hC hg hw, map_mul, map_list_prod ρ (List.ofFn _)]
    refine mul_eq_zero_of_right _ (List.prod_eq_zero ?_)
    rw [List.map_ofFn, List.mem_ofFn]
    exact ⟨r, by
      rw [Function.comp_apply, ← Nat.add_sub_of_le (not_lt.1 hr), pow_add, map_mul, hE, zero_mul]⟩
  obtain ⟨c, hc, hmax⟩ := Set.exists_max_image _ (fun c => height (C.wordWeight w c))
    ((Set.Finite.pi' fun _ => Set.finite_Iio l).subset hlt) ⟨0, by
      change ρ (specMonomial hC hg hw (0, 0, 0)) ≠ 0
      rw [specMonomial_torus hC hg hw, ← specHom_K hg, K_zero, map_one, map_one]
      exact one_ne_zero⟩
  have hkill (i) :
      ρ (deConciniKacSpecialization.E k C ζ i * specMonomial hC hg hw (0, 0, c)) = 0 := by
    have h1 : deConciniKacSpecialization.E k C ζ i * specMonomial hC hg hw (0, 0, c) ∈
        Submodule.span k (specMonomial hC hg hw '' {p | p.1 = 0 ∧ p.2.1 = 0}) := by
      refine Submodule.span_mono ?_ ((adjoin_E_eq_span_specMonomial hC hg hw).le
        (Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨i, rfl⟩)
          ((adjoin_E_eq_span_specMonomial hC hg hw).ge (Submodule.subset_span ⟨c, rfl⟩))))
      rintro _ ⟨c', rfl⟩
      exact ⟨(0, 0, c'), ⟨rfl, rfl⟩, rfl⟩
    refine map_eq_zero_of_mem_span_specMonomial hC hg hw h1
      (specPart_le_span_specMonomial hC hg hw _ (mul_mem_specPart hg (E_mem_specPart hg i)
        (specMonomial_mem_specPart hC hg hw (0, 0, c)))) ρ.toLinearMap ?_
    rintro ⟨_, _, c'⟩ ⟨rfl, rfl⟩ hc'
    by_contra h
    have h' := hmax c' h
    have e := congrArg height hc'
    simp only [map_zero, sub_zero, map_add] at e
    rw [e, height_single] at h'
    omega
  obtain ⟨x, hx⟩ : ∃ x, ρ (specMonomial hC hg hw (0, 0, c)) x ≠ 0 := by
    by_contra! h
    exact hc (LinearMap.ext h)
  -- the vectors that all `E_i` kill contain a common eigenvector of the `K_μ`
  let W : Submodule k V := ⨅ i, LinearMap.ker (ρ (deConciniKacSpecialization.E k C ζ i))
  have hW (y : V) : y ∈ W ↔ ∀ i, ρ (deConciniKacSpecialization.E k C ζ i) y = 0 := by
    simp [W, Submodule.mem_iInf]
  have hKW (μ) : ∀ y ∈ W, ρ (deConciniKacSpecialization.K k C ζ μ) y ∈ W := fun y hy =>
    (hW _).2 fun i => by
      have e := K_mul_E (k := k) (q := ζ) (R := RootDatum.rootLattice C) μ i
      have e' := congrArg (fun z => ρ (specHom hg z) y) e
      simp only [map_smul, map_mul, specHom_K, specHom_E, LinearMap.smul_apply,
        Module.End.mul_apply, (hW y).1 hy i, map_zero] at e'
      exact (smul_eq_zero.1 e'.symm).resolve_left (Units.ne_zero _)
  have : Nontrivial W := ⟨⟨_, (hW (ρ (specMonomial hC hg hw (0, 0, c)) x)).2 fun i => by
    rw [← Module.End.mul_apply, ← map_mul, hkill, LinearMap.zero_apply]⟩, 0,
    fun h => hx (congrArg Subtype.val h)⟩
  obtain ⟨v, hv, χ, hχ⟩ := SatakeTheory.exists_forall_apply_eq_smul
    (fun μ => (ρ (deConciniKacSpecialization.K k C ζ μ)).restrict (hKW μ)) fun μ ν =>
      LinearMap.ext fun y => Subtype.ext (by
        have e := congrArg (fun z => ρ (specHom hg z) y)
          (K_comm (k := k) (q := ζ) (R := RootDatum.rootLattice C) μ ν)
        simp only [map_mul, specHom_K] at e
        exact e)
  exact ⟨v, χ, Submodule.mem_top, fun h => hv (Subtype.ext h), (hW v).1 v.2,
    fun μ => congrArg Subtype.val (hχ μ)⟩

omit [Fintype I] in
/-- The left ideal of a baby Verma module kills a highest vector on which the `F_β ^ l` are zero. -/
theorem IsHighest.apply_eq_zero_of_mem_vermaIdeal (h : IsHighest ρ P γ v χ)
    (hF : ∀ r, ρ (deConciniKacSpecialization.negRootVector k C ζ w r ^ l) = 0)
    {x : deConciniKacSpecialization k C ζ} (hx : x ∈ vermaIdeal C ζ w l χ) : ρ x v = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain (⟨i, rfl⟩ | ⟨μ, rfl⟩) | ⟨r, rfl⟩ := hy
    · exact h.E_apply i
    · rw [map_sub, LinearMap.sub_apply, h.K_apply, AlgHom.commutes, Module.algebraMap_end_apply,
        sub_self]
    · rw [hF, LinearMap.zero_apply]
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | smul c a _ ha => rw [smul_eq_mul, map_mul, Module.End.mul_apply, ha, map_zero]

/-- A monomial that does not kill a highest vector is one in the `F_β` with exponents below `l`
times an element of the torus. -/
theorem IsHighest.specMonomial_apply (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
    (hζ : IsPrimitiveRoot (ζ : k) l) (hw : C.IsLongestWord w) (h : IsHighest ρ P γ v χ)
    (hF : ∀ r, ρ (deConciniKacSpecialization.negRootVector k C ζ w r ^ l) = 0)
    {p} (hp : ρ (specMonomial hC hg hw p) v ≠ 0) :
    p.2.2 = 0 ∧ (∀ r, p.1 r < l) ∧
      ρ (specMonomial hC hg hw p) v = χ p.2.1 • ρ (specMonomial hC hg hw (p.1, 0, 0)) v := by
  obtain h1 | ⟨h1, h2, h3⟩ := specMonomial_mem_or_sub_smul_mem_vermaIdeal hC hg hl hodd hd hζ hw χ p
  · exact absurd (h.apply_eq_zero_of_mem_vermaIdeal hF h1) hp
  · refine ⟨h1, h2, ?_⟩
    have e := h.apply_eq_zero_of_mem_vermaIdeal hF h3
    rwa [map_sub, map_smul, LinearMap.sub_apply, sub_eq_zero] at e

omit [Fintype I] [DecidableEq I] in
/-- The degree of a power of `F_i`. -/
theorem F_pow_mem_specPart (i : I) (n : ℕ) :
    deConciniKacSpecialization.F k C ζ i ^ n ∈ specPart hg (-(n • single i 1)) := by
  rw [← smul_neg]
  exact ⟨_, SetLike.pow_mem_graded n (F_mem_gradedPart k ζ (RootDatum.rootLattice C) i), by
    rw [AlgHom.toLinearMap_apply, map_pow, specHom_F]⟩

include hC in
/-- **The reflections of a highest vector** along a word on whose roots `χ ^ (2 l)` is not `1`: an
element of the degree of all `F_β ^ (l - 1)` does not kill it. -/
theorem IsHighest.exists_apply_ne_zero (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
    (hζ : IsPrimitiveRoot (ζ : k) l) (u : List I) (h : IsHighest ρ P γ v χ)
    (hF : ∀ r, ρ (deConciniKacSpecialization.negRootVector k C ζ u r ^ l) = 0)
    (hχ : ∀ r, χ (C.wordRoot u r) ^ (2 * l) ≠ 1) :
    ∃ y ∈ specPart hg (-C.wordWeight u fun _ => l - 1), ρ y v ≠ 0 := by
  induction u generalizing ρ P γ v χ with
  | nil =>
    refine ⟨1, ?_, by simpa using h.ne_zero⟩
    rw [show C.wordWeight [] (fun _ => l - 1) = 0 from rfl, neg_zero]
    exact one_mem_specPart hg
  | cons i u ih =>
    have hneg (r : Fin u.length) :
        deConciniKacSpecialization.negRootVector k C ζ (i :: u) r.succ =
          braidSpec hC hg i (deConciniKacSpecialization.negRootVector k C ζ u r) := by
      rw [(specRootVector_eq_foldr hg hC _ _).2, (specRootVector_eq_foldr hg hC _ _).2]
      rfl
    have hneg0 : deConciniKacSpecialization.negRootVector k C ζ (i :: u) (0 : Fin (u.length + 1)) =
        deConciniKacSpecialization.F k C ζ i := by
      rw [(specRootVector_eq_foldr hg hC _ _).2]
      rfl
    have hζ₁ (m : ℤ) : ((ζ ^ m : kˣ) : k) ^ l = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, zpow_comm, zpow_natCast,
        (IsPrimitiveRoot.coe_units_iff.1 hζ).pow_eq_one, one_zpow, Units.val_one]
    have h' := h.comp_braidSpec_of_F_pow hC hg (i := i) (n := l - 1)
      (h.F_pow_apply_ne_zero hg hodd hd hζ (by omega) fun m _ e => by
        refine hχ (0 : Fin (u.length + 1)) ?_
        rw [show C.wordRoot (i :: u) (0 : Fin (u.length + 1)) = single i 1 from C.wordRoot_zero i u,
          pow_mul, e, ← zpow_natCast ζ, hζ₁]) (by
        rw [Nat.sub_add_cancel hl.le, ← hneg0, hF, LinearMap.zero_apply])
    obtain ⟨y, hy, hy'⟩ := ih h' (fun r => by
      change ρ (braidSpec hC hg i _) = 0
      rw [map_pow, ← hneg, hF]) (fun r => by
      rw [mul_pow, mul_comm 2, pow_mul (Units.val _), hζ₁, one_pow, mul_one, ← C.wordRoot_cons_succ,
        mul_comm l]
      exact hχ (r.succ : Fin (u.length + 1)))
    refine ⟨braidSpec hC hg i y * deConciniKacSpecialization.F k C ζ i ^ (l - 1), ?_, by
      rw [map_mul]; exact hy'⟩
    have e := mul_mem_specPart hg (braidSpec_mem_specPart hC hg i hy)
      (F_pow_mem_specPart hg i (l - 1))
    rwa [map_neg, ← neg_add, add_comm, ← C.wordWeight_cons i u fun _ => l - 1] at e

/-- The order in which the monomials in the `F_β` are independent: by height, and in the same
height against the lexicographic order. -/
def regularOrd (C : CartanDatum I) (w : List I) (a : Fin w.length → ℕ) :
    ℤ ×ₗ (Lex (Fin w.length → ℕ))ᵒᵈ :=
  toLex (height (C.wordWeight w a), OrderDual.toDual (toLex a))

/-- The monomial of the complementary exponent carries a monomial to a multiple of one monomial, if
`T` bounds the exponents of the monomials in the `F_β` that do not kill the highest vector. -/
theorem IsHighest.specMonomial_mul_apply (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
    (hζ : IsPrimitiveRoot (ζ : k) l) (hw : C.IsLongestWord w) (h : IsHighest ρ P γ v χ)
    (hF : ∀ r, ρ (deConciniKacSpecialization.negRootVector k C ζ w r ^ l) = 0)
    {T a a' : Fin w.length → ℕ} (hT : ∀ c, ρ (specMonomial hC hg hw (c, 0, 0)) v ≠ 0 → c ≤ T)
    (ha : a ≤ T) (haa' : regularOrd C w a ≤ regularOrd C w a') :
    ∃ c : k, c ≠ 0 ∧ ρ (specMonomial hC hg hw (T - a, 0, 0) *
      specMonomial hC hg hw (a', 0, 0)) v =
        c • ρ (specMonomial hC hg hw (T - a + a', 0, 0)) v := by
  have hS : T - a + a = T := tsub_add_cancel_of_le ha
  generalize T - a = S at hS ⊢
  have h1 := specMonomial_mul_sub_mem hC hg hw (S, 0, 0) (a', 0, 0)
  have h2 : specMonomial hC hg hw (S, 0, 0) * specMonomial hC hg hw (a', 0, 0) -
      ((ζ ^ dckTwist C w (S, 0, 0) (a', 0, 0) : kˣ) : k) •
        specMonomial hC hg hw ((S, 0, 0) + (a', 0, 0)) ∈
      specPart hg (-C.wordWeight w (S + a')) := by
    refine sub_mem ?_ (Submodule.smul_mem _ _ ?_)
    · have e := mul_mem_specPart hg (specMonomial_mem_specPart hC hg hw (S, 0, 0))
        (specMonomial_mem_specPart hC hg hw (a', 0, 0))
      simpa only [map_zero, zero_sub, ← neg_add, ← map_add] using e
    · have e := specMonomial_mem_specPart hC hg hw ((S, 0, 0) + (a', 0, 0))
      simpa only [Prod.mk_add_mk, add_zero, map_zero, zero_sub] using e
  refine ⟨_, Units.ne_zero (ζ ^ dckTwist C w (S, 0, 0) (a', 0, 0)), ?_⟩
  have key := map_eq_zero_of_mem_span_specMonomial hC hg hw h1
    (specPart_le_span_specMonomial hC hg hw _ h2) (LinearMap.applyₗ v ∘ₗ ρ.toLinearMap) ?_
  · rw [Prod.mk_add_mk, Prod.mk_add_mk, add_zero, add_zero] at key
    simpa [sub_eq_zero] using key
  rintro ⟨c, μ, c'⟩ hc hc'
  by_contra hne
  obtain ⟨e1, -, e3⟩ := h.specMonomial_apply hC hg hl hodd hd hζ hw hF hne
  obtain rfl : c' = 0 := e1
  have hwt : C.wordWeight w c = C.wordWeight w (S + a') := by
    have : C.wordWeight w 0 - C.wordWeight w c = _ := hc'
    rwa [map_zero, zero_sub, neg_inj] at this
  have hle : height (C.wordWeight w a) ≤ height (C.wordWeight w a') :=
    Prod.Lex.monotone_fst_ofLex haa'
  have hcT : c = T := eq_of_le_of_height_le hw.1
    (hT c fun h0 => hne (e3.trans (by rw [h0, smul_zero])))
    (by rw [hwt, ← hS, map_add, map_add, map_add, map_add]; omega)
  subst hcT
  have heq : height (C.wordWeight w a) = height (C.wordWeight w a') := by
    have := congrArg height hwt
    rw [← hS, map_add, map_add, map_add, map_add] at this
    omega
  rcases hc with hc | ⟨-, hc | ⟨-, hc⟩⟩
  · refine hc.ne ?_
    change height (C.wordWeight w c) + _ = height (C.wordWeight w (S + a')) + _
    rw [hwt]
    simp
  · rcases Prod.Lex.toLex_le_toLex.1 haa' with h | ⟨-, h⟩
    · exact h.ne heq
    · change toLex c < toLex (S + a') at hc
      rw [← hS] at hc
      exact (lt_of_add_lt_add_left (a := toLex S) hc).not_ge h
  · exact hc.ne (by simp)

/-- **The dimension of a module with a highest vector** is at least the number of the exponents up
to `T`, if `T` bounds the exponents of the monomials in the `F_β` that do not kill the vector and
some element of the same degree as the monomial of `T` does not kill it. -/
theorem IsHighest.prod_le_finrank [FiniteDimensional k V] (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l) (hw : C.IsLongestWord w)
    (h : IsHighest ρ P γ v χ)
    (hF : ∀ r, ρ (deConciniKacSpecialization.negRootVector k C ζ w r ^ l) = 0)
    {T : Fin w.length → ℕ} (hT : ∀ c, ρ (specMonomial hC hg hw (c, 0, 0)) v ≠ 0 → c ≤ T)
    {y : deConciniKacSpecialization k C ζ} (hy : y ∈ specPart hg (-C.wordWeight w T))
    (hyv : ρ y v ≠ 0) : ∏ r, (T r + 1) ≤ Module.finrank k V := by
  have htop : ρ (specMonomial hC hg hw (T, 0, 0)) v ≠ 0 := fun h0 => by
    refine hyv ((Submodule.span_le (p := LinearMap.ker (LinearMap.applyₗ v ∘ₗ ρ.toLinearMap))).2 ?_
      (specPart_le_span_specMonomial hC hg hw _ hy))
    rintro _ ⟨⟨c, μ, c'⟩, hc, rfl⟩
    by_contra hne
    obtain ⟨e1, -, e3⟩ := h.specMonomial_apply hC hg hl hodd hd hζ hw hF hne
    obtain rfl : c' = 0 := e1
    have hwt : C.wordWeight w 0 - C.wordWeight w c = _ := hc
    rw [map_zero, zero_sub, neg_inj] at hwt
    obtain rfl : c = T := eq_of_le_of_height_le hw.1
      (hT c fun h0 => hne (e3.trans (by rw [h0, smul_zero]))) (by rw [hwt])
    exact hne (e3.trans (by rw [h0, smul_zero]))
  let f (a : ∀ r, Fin (T r + 1)) : V := ρ (specMonomial hC hg hw ((fun r => a r), 0, 0)) v
  have hle (a : ∀ r, Fin (T r + 1)) : (fun r => (a r : ℕ)) ≤ T := fun r => Nat.le_of_lt_succ (a r).2
  have hf : LinearIndependent k f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra! hne
    obtain ⟨a, ha, hmin⟩ := Set.exists_min_image {a | c a ≠ 0}
      (fun a => regularOrd C w fun r => a r) (Set.toFinite _) hne
    have key (a') (ha' : c a' ≠ 0) := h.specMonomial_mul_apply hC hg hl hodd hd hζ hw hF hT
      (hle a) (hmin a' ha')
    have e := congrArg (ρ (specMonomial hC hg hw (T - fun r => (a r : ℕ), 0, 0))) hc
    rw [map_sum, map_zero, Finset.sum_eq_single a (fun a' _ haa' => ?_)
      (fun h => absurd (Finset.mem_univ a) h), map_smul] at e
    · obtain ⟨d, hd0, hd'⟩ := key a ha
      rw [map_mul, Module.End.mul_apply, tsub_add_cancel_of_le (hle a)] at hd'
      exact smul_ne_zero ha (smul_ne_zero hd0 htop) ((congrArg _ hd').symm.trans e)
    · by_cases ha' : c a' = 0
      · rw [ha', zero_smul, map_zero]
      · obtain ⟨d, -, hd'⟩ := key a' ha'
        rw [map_mul, Module.End.mul_apply] at hd'
        refine (map_smul _ _ _).trans (smul_eq_zero_of_right _ (hd'.trans
          (smul_eq_zero_of_right _ ?_)))
        by_contra hne'
        refine haa' (funext fun r => Fin.ext (congrFun (eq_of_le_of_height_le hw.1
          (a := fun r => (a' r : ℕ)) (b := fun r => (a r : ℕ)) (fun r => ?_)
          (Prod.Lex.monotone_fst_ofLex (hmin a' ha'))) r))
        have h1 := hT _ hne' r
        have h2 := hle a r
        simp only [Pi.add_apply, Pi.sub_apply] at *
        omega
  simpa using hf.fintype_card_le_finrank

/-- **Modules at a regular point of the torus** have dimension at least `l ^ N`, where `N` is the
length of the longest word. -/
theorem pow_length_le_finrank [IsAlgClosed k] [FiniteDimensional k V] [Nontrivial V]
    (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
    (hζ : IsPrimitiveRoot (ζ : k) l) (hw : C.IsLongestWord w)
    (ρ : deConciniKacSpecialization k C ζ →ₐ[k] Module.End k V)
    (hE : ∀ r, ρ (deConciniKacSpecialization.posRootVector k C ζ w r ^ l) = 0)
    (hF : ∀ r, ρ (deConciniKacSpecialization.negRootVector k C ζ w r ^ l) = 0)
    (t : (I →₀ ℤ) → k)
    (hK : ∀ μ, ρ (deConciniKacSpecialization.K k C ζ μ ^ l) = algebraMap k _ (t μ))
    (ht : ∀ r, t (C.wordRoot w r) ^ 2 ≠ 1) : l ^ w.length ≤ Module.finrank k V := by
  have hg := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  obtain ⟨v, χ, h⟩ := exists_isHighest hC hg hw hE
  have hχ (μ) : χ μ ^ l = t μ := by
    have e := Module.End.HasEigenvector.pow_apply
      ⟨Module.End.mem_eigenspace_iff.2 (h.K_apply μ), h.ne_zero⟩ l
    rw [← map_pow, hK, Module.algebraMap_end_apply] at e
    exact (smul_left_injective k h.ne_zero e).symm
  obtain ⟨y, hy, hyv⟩ := h.exists_apply_ne_zero hC hg hl hodd hd hζ w hF fun r => by
    rw [mul_comm, pow_mul, hχ]
    exact ht r
  have := h.prod_le_finrank hC hg hl hodd hd hζ hw hF (fun c hc r =>
    Nat.le_sub_one_of_lt ((h.specMonomial_apply hC hg hl hodd hd hζ hw hF hc).2.1 r)) hy hyv
  rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.sub_add_cancel hl.le] at this

end Uq

end QuantumGroup

end
