import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Characters
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoGenerator
import Canon.Other.Proofs.CharacterVariety.Representation
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.RingTheory.Nakayama

/-!
# An equation of half the degree for a two-bridge knot group

The trace `y` of the product of the two generators of a two-bridge knot group with the fraction
`n / d` satisfies an equation of degree `(|d| + 1) / 2` over the polynomials in the trace `x` of a
meridian, with a leading coefficient that is not zero, in every representation over a
`ℂ`-algebra and so in the character ring. With `e` the meridians at the ends of the tangle and
`w` the product of the pair, the traces at `w ^ j * e 0 * e 3` and at `w ^ j` agree; for a
suitable `j` their difference has that degree at `x = 0`, and with the relation polynomial it
gives the equation.

## Main results

* `Canon.CharacterVariety.exists_halfRelation`
-/

noncomputable section

open Matrix
open scoped MatrixGroups Polynomial

namespace Canon.CharacterVariety

open UnorientedVirtualTangleDiagram

/-- The trace of a power of a matrix of determinant one is a Chebyshev polynomial of its trace. -/
theorem trace_zpow_sl {R : Type*} [CommRing R] (W : SL(2, R)) (k : ℤ) :
    (W ^ k).1.trace = (Polynomial.Chebyshev.C R k).eval W.1.trace := by
  induction k using Polynomial.Chebyshev.induct with
  | zero => simp [Matrix.trace_one]
  | one => simp
  | add_two n h1 h0 =>
    have h := trace_mul_inv_sl (W ^ ((n : ℤ) + 1)) W
    rw [← _root_.zpow_add_one, mul_inv_eq_iff_eq_mul.2 (_root_.zpow_add_one W (n : ℤ))] at h
    rw [Polynomial.Chebyshev.C_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, ← h1, ← h0, show (n : ℤ) + 2 = (n : ℤ) + 1 + 1 by ring]
    linear_combination h
  | neg_add_one n h0 h1 =>
    have h := trace_mul_inv_sl (W ^ (-(n : ℤ))) W
    rw [← _root_.zpow_add_one, ← _root_.zpow_sub_one] at h
    rw [Polynomial.Chebyshev.C_sub_one, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, ← h1, ← h0, h]
    ring

/-- A property stable under inverses and under conjugation by elements that have it holds of the
meridians at the ends of a rational tangle when it holds of the pair they come from. -/
theorem forall_pairEnds_of_pair {G : Type*} [Group G] {P : G → Prop} (hinv : ∀ g, P g → P g⁻¹)
    (hconj : ∀ d g, P d → P g → P (d * g * d⁻¹)) :
    ∀ (h : Bool) (l : List ℤ) (u v : G), P u → P v → ∀ i, P (pairEnds h l (u, v) i) := by
  have hband : ∀ (a : ℤ) (e : Fin 4 → G), (∀ i, P (e i)) → ∀ i, P (addBand a e i) := by
    intro a e he
    have key : ∀ (k : ℤ) (x : G × G), P x.1 → P x.2 →
        P ((halfTwist ^ k) x).1 ∧ P ((halfTwist ^ k) x).2 := by
      intro k
      induction k using Int.induction_on with
      | zero => exact fun x h₁ h₂ => ⟨h₁, h₂⟩
      | succ i ih =>
        intro x h₁ h₂
        rw [zpow_add_one, Equiv.Perm.mul_apply]
        exact ih _ h₂ (hconj _ _ h₂ h₁)
      | pred i ih =>
        intro x h₁ h₂
        rw [zpow_sub_one, Equiv.Perm.mul_apply]
        refine ih _ ?_ h₁
        simpa [halfTwist, Equiv.Perm.inv_def] using hconj _ _ (hinv _ h₁) h₂
    obtain ⟨h₁, h₂⟩ := key (-a) (e 1, e 2) (he 1) (he 2)
    intro i
    fin_cases i
    exacts [he 0, h₁, h₂, he 3]
  intro h l
  induction l generalizing h with
  | nil =>
    intro u v hu hv i
    cases h <;> fin_cases i
    exacts [hu, hinv _ hu, hv, hinv _ hv, hu, hv, hinv _ hv, hinv _ hu]
  | cons a l ih =>
    intro u v hu hv i
    cases h
    · exact hband (-a) _ (fun j => ih true u v hu hv (j + 1)) (i - 1)
    · exact hband a _ (fun j => ih false u v hu hv j) i

/-- The trace at a word in two matrices of equal trace is a polynomial in that trace and the trace
of their product. -/
theorem exists_tracePolynomial (g : FreeGroup (Fin 2)) :
    ∃ Q : ℂ[X][X], ∀ (R : Type) [CommRing R] [Algebra ℂ R] (u v : SL(2, R)),
      u.1.trace = v.1.trace →
        Polynomial.eval₂ (Polynomial.aeval u.1.trace).toRingHom ((u * v).1.trace) Q =
          (FreeGroup.lift ![u, v] g).1.trace := by
  let F := FreeGroup (Fin 2)
  let a : F := FreeGroup.of 0
  let b : F := FreeGroup.of 1
  let tr : F → representationRing F := fun z => (universalMatrix F z).trace
  let J : Ideal (representationRing F) := Ideal.span {tr a - tr b}
  let π : representationRing F →+* representationRing F ⧸ J := Ideal.Quotient.mk J
  let ρ : F →* SL(2, representationRing F ⧸ J) :=
    (Matrix.SpecialLinearGroup.map π).comp (universalRepresentation F)
  have hρ : ∀ z, (ρ z).1.trace = π (tr z) := fun z =>
    (AddMonoidHom.map_trace π.toAddMonoidHom _).symm
  have hab : π (tr a) = π (tr b) :=
    Ideal.Quotient.eq.2 (Ideal.subset_span rfl)
  have hgen : Subgroup.closure ({a, b} : Set F) = ⊤ := by
    rw [← FreeGroup.closure_range_of]
    congr 1
    ext z
    simp [Fin.exists_fin_two, eq_comm, a, b]
  set φ : ℂ[X][X] →+* representationRing F ⧸ J :=
    Polynomial.eval₂RingHom (Polynomial.aeval (π (tr a))).toRingHom (π (tr (a * b))) with hφ
  obtain ⟨Q, hQ⟩ := trace_mem_of_two_generators hgen ρ (T := φ.range)
    ⟨Polynomial.C Polynomial.X, by simp [hφ, hρ]⟩
    ⟨Polynomial.C Polynomial.X, by simp [hφ, hρ, hab]⟩
    ⟨Polynomial.X, by rw [hρ]; simp [hφ]⟩ g
  refine ⟨Q, fun R _ _ u v huv => ?_⟩
  let σ : F →* SL(2, R) := FreeGroup.lift ![u, v]
  have hσ : ∀ z, evalRepresentation σ (tr z) = (σ z).1.trace := fun z =>
    (AddMonoidHom.map_trace _ _).trans (congrArg (fun m : SL(2, R) => m.1.trace)
      (map_evalRepresentation σ z))
  have hσa : σ a = u := FreeGroup.lift_apply_of
  have hσb : σ b = v := FreeGroup.lift_apply_of
  have hker : ∀ z ∈ J, evalRepresentation σ z = 0 := fun z hz => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    rw [map_mul, map_sub, hσ, hσ]
    simp [hσa, hσb, huv]
  let ψ : representationRing F ⧸ J →ₐ[ℂ] R :=
    Ideal.Quotient.liftₐ J (evalRepresentation σ) hker
  have hψ : ∀ z, ψ (π (tr z)) = (σ z).1.trace := hσ
  rw [hρ] at hQ
  have h := congrArg ψ hQ
  rw [hψ, hφ, Polynomial.coe_eval₂RingHom, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h
  rw [← h]
  congr 1
  · refine RingHom.ext fun c => ?_
    show _ = ψ (Polynomial.aeval (π (tr a)) c)
    rw [← Polynomial.aeval_algHom_apply, hψ]
    simp [hσa]
  · show _ = ψ _
    rw [hψ, map_mul, hσa, hσb]

/-- The ideal of a monic polynomial and a second one whose value at `x = 0` has degree `n` has an
element of degree at most `n` whose coefficient in that degree is not zero. -/
theorem exists_mem_span_coeff_ne_zero {F Q : ℂ[X][X]} (hF : F.Monic) {n : ℕ}
    (hQ : Q.map (Polynomial.evalRingHom 0) ≠ 0)
    (hn : (Q.map (Polynomial.evalRingHom 0)).natDegree = n) :
    ∃ P ∈ Ideal.span ({F, Q} : Set ℂ[X][X]), P.natDegree ≤ n ∧ P.coeff n ≠ 0 := by
  set I : Submodule ℂ[X] ℂ[X][X] := (Ideal.span ({F, Q} : Set ℂ[X][X])).restrictScalars ℂ[X]
  set N : Submodule ℂ[X] ℂ[X][X] := I ⊔ Polynomial.degreeLT ℂ[X] n
  set q := N.mkQ
  have hmemI : ∀ f g, q (F * f + Q * g) = 0 := fun f g => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_left (Ideal.mem_span_pair.2 ⟨f, g, by ring⟩)
  -- finitely generated, as the remainders modulo the monic one suffice
  have hfg : (⊤ : Submodule ℂ[X] (ℂ[X][X] ⧸ N)).FG := by
    have h : ⊤ = (Polynomial.degreeLT ℂ[X] F.natDegree).map q := by
      refine (eq_top_iff.2 fun m _ => ?_).symm
      obtain ⟨f, rfl⟩ := N.mkQ_surjective m
      refine ⟨f %ₘ F, ?_, ?_⟩
      · rcases subsingleton_or_nontrivial ℂ[X] with _ | _
        · simp [Subsingleton.elim (f %ₘ F) 0]
        · exact Polynomial.mem_degreeLT.2
            ((Polynomial.degree_modByMonic_lt f hF).trans_le Polynomial.degree_le_natDegree)
      · conv_rhs => rw [← Polynomial.modByMonic_add_div f F, map_add]
        rw [show q (F * (f /ₘ F)) = 0 by simpa using hmemI (f /ₘ F) 0, add_zero]
    rw [h]
    exact (Module.Finite.iff_fg.1
      (Module.Finite.equiv (Polynomial.degreeLTEquiv ℂ[X] F.natDegree).symm)).map _
  set q₀ := Polynomial.evalRingHom (0 : ℂ)
  -- modulo `x` the powers below `n` suffice
  have htop : (⊤ : Submodule ℂ[X] (ℂ[X][X] ⧸ N)) ≤
      (Ideal.span {Polynomial.X} : Ideal ℂ[X]) • ⊤ := by
    intro m _
    obtain ⟨f, rfl⟩ := N.mkQ_surjective m
    set Q₀ := Q.map q₀ with hQ₀
    set G := Q₀ * Polynomial.C Q₀.leadingCoeff⁻¹
    have hG : G.Monic := Polynomial.monic_mul_leadingCoeff_inv hQ
    set f₀ := f.map q₀
    set r := (f₀ %ₘ G).map (Polynomial.C : ℂ →+* ℂ[X])
    set h := (Polynomial.C Q₀.leadingCoeff⁻¹ * (f₀ /ₘ G)).map (Polynomial.C : ℂ →+* ℂ[X])
    have hC : ∀ p : Polynomial ℂ, (p.map (Polynomial.C : ℂ →+* ℂ[X])).map q₀ = p := fun p => by
      rw [Polynomial.map_map, show q₀.comp (Polynomial.C : ℂ →+* ℂ[X]) = RingHom.id ℂ from
        RingHom.ext fun c => by simp [q₀], Polynomial.map_id]
    have h0 : (f - r - Q * h).map q₀ = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_mul, hC, hC, ← hQ₀, ← mul_assoc]
      linear_combination -(Polynomial.modByMonic_add_div f₀ G)
    obtain ⟨g, hg⟩ : Polynomial.C Polynomial.X ∣ f - r - Q * h :=
      (Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => Polynomial.X_dvd_iff.2 (by
        have := congrArg (Polynomial.coeff · i) h0
        rwa [Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coe_evalRingHom,
          ← Polynomial.coeff_zero_eq_eval_zero] at this)
    have hr : q r = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine Submodule.mem_sup_right (Polynomial.mem_degreeLT.2 ?_)
      refine Polynomial.degree_map_le.trans_lt ((Polynomial.degree_modByMonic_lt _ hG).trans_le ?_)
      rw [Polynomial.degree_mul_leadingCoeff_inv _ hQ, ← hn]
      exact Polynomial.degree_le_natDegree
    have he : q f = (Polynomial.X : ℂ[X]) • q g := by
      rw [show f = r + (F * 0 + Q * h) + (Polynomial.X : ℂ[X]) • g by
        rw [Polynomial.smul_eq_C_mul, ← hg]; ring, map_add, map_add, hr, hmemI, map_smul, zero_add,
        zero_add]
    rw [he]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
  obtain ⟨s, hs, hs0⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ ⊤ hfg htop
  have hmem : (s • Polynomial.X ^ n : ℂ[X][X]) ∈ N := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    exact hs0 _ trivial
  obtain ⟨P, hP, c, hc, hPc⟩ := Submodule.mem_sup.1 hmem
  refine ⟨P, hP, ?_, ?_⟩
  · rw [eq_sub_of_add_eq hPc, Polynomial.smul_eq_C_mul]
    refine (Polynomial.natDegree_sub_le _ _).trans
      (max_le (Polynomial.natDegree_C_mul_X_pow_le _ _) ?_)
    exact Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLT.1 hc).le
  · rw [eq_sub_of_add_eq hPc, Polynomial.coeff_sub,
      Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.mem_degreeLT.1 hc), sub_zero,
      Polynomial.coeff_smul, Polynomial.coeff_X_pow_self, smul_eq_mul, mul_one]
    intro h
    rw [h, zero_sub, Ideal.mem_span_singleton, Polynomial.X_dvd_iff] at hs
    simp at hs

/-- For a pair of trace zero whose product has trace `y` the meridians at the ends are, up to
sign, the first matrix times powers of the product, and the traces at two words differ by a
polynomial in `y` of half the degree. -/
theorem exists_halfWord {l : List ℤ} (hd : Odd (continuedFractionPair l).2.natAbs)
    {u v : SL(2, ℂ[X])} (hu : u.1.trace = 0) (hv : v.1.trace = 0)
    (huv : (u * v).1.trace = Polynomial.X) :
    ∃ j : ℤ, ∃ D : ℂ[X],
      (((u * v) ^ j * (pairEnds true l (u, v) 0 * pairEnds true l (u, v) 3)).1.trace -
          ((u * v) ^ j).1.trace) = D ∧
        D ≠ 0 ∧ D.natDegree = ((continuedFractionPair l).2.natAbs + 1) / 2 := by
  have hsq : ∀ g : SL(2, ℂ[X]), g.1.trace = 0 → (g * g).1 = -1 := fun g hg => by
    rw [SpecialLinearGroup.coe_mul, mul_self_eq_trace_smul_sub_one g.2, hg, zero_smul, zero_sub]
  obtain ⟨w, hw⟩ : ∃ w, w = u * v := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = u * u := ⟨_, rfl⟩
  rw [← hw] at huv ⊢
  have hz' : z.1 = -1 := hz ▸ hsq u hu
  have hvz : v * v = z := Subtype.ext ((hsq v hv).trans hz'.symm)
  have hzz : z * z = 1 := Subtype.ext (by
    rw [SpecialLinearGroup.coe_mul, hz', SpecialLinearGroup.coe_one]; simp)
  have hcent : ∀ g : SL(2, ℂ[X]), z * g = g * z := fun g => Subtype.ext (by
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, hz']; simp)
  have hflip : u * w * u⁻¹ = w⁻¹ := by
    refine (inv_eq_of_mul_eq_one_right ?_).symm
    rw [hw, show u * v * (u * (u * v) * u⁻¹) = u * (v * (u * u) * v) * u⁻¹ by group, ← hz,
      ← hcent v, mul_assoc z v v, hvz, hzz]
    group
  have hflip' : ∀ k : ℤ, u * w ^ k = w ^ (-k) * u := fun k => by
    rw [← mul_inv_eq_iff_eq_mul, ← conj_zpow, hflip, _root_.inv_zpow']
  let D : SL(2, ℂ[X]) → Prop := fun g => ∃ (k : ℤ) (m : ℕ), g = z ^ m * (u * w ^ k)
  have hinv : ∀ g, D g → D g⁻¹ := by
    rintro _ ⟨k, m, rfl⟩
    refine ⟨k, m + 1, inv_eq_of_mul_eq_one_right ?_⟩
    calc z ^ m * (u * w ^ k) * (z ^ (m + 1) * (u * w ^ k))
        = z ^ m * z ^ (m + 1) * ((u * w ^ k) * (u * w ^ k)) := by
          rw [mul_assoc, ← mul_assoc (u * w ^ k), ((Commute.pow_left (hcent _) _).symm.eq),
            mul_assoc, ← mul_assoc]
      _ = (z * z) ^ m * z * z := by
          conv_lhs => arg 2; arg 1; rw [hflip' k]
          rw [show w ^ (-k) * u * (u * w ^ k) = w ^ (-k) * z * w ^ k by rw [hz]; group,
            ← hcent, mul_assoc z, ← _root_.zpow_add, neg_add_cancel, zpow_zero, mul_one,
            (Commute.refl z).mul_pow, pow_succ, ← mul_assoc]
      _ = 1 := by rw [hzz, one_pow, one_mul, hzz]
  have hmul : ∀ g g', D g → D g' → ∃ (k : ℤ) (m : ℕ), g * g' = z ^ m * w ^ k := by
    rintro _ _ ⟨k, m, rfl⟩ ⟨k', m', rfl⟩
    refine ⟨k' - k, m + m' + 1, ?_⟩
    calc z ^ m * (u * w ^ k) * (z ^ m' * (u * w ^ k'))
        = z ^ m * z ^ m' * ((u * w ^ k) * (u * w ^ k')) := by
          rw [mul_assoc, ← mul_assoc (u * w ^ k), ((Commute.pow_left (hcent _) _).symm.eq),
            mul_assoc, ← mul_assoc]
      _ = z ^ m * z ^ m' * (z * w ^ (k' - k)) := by
          rw [hflip' k, show w ^ (-k) * u * (u * w ^ k') = w ^ (-k) * z * w ^ k' by rw [hz]; group,
            ← hcent, mul_assoc z, ← _root_.zpow_add, neg_add_eq_sub]
      _ = z ^ (m + m' + 1) * w ^ (k' - k) := by simp only [pow_succ, pow_add, mul_assoc]
  have hDu : D u := ⟨0, 0, by simp⟩
  have hDv : D v := ⟨1, 1, by
    rw [zpow_one, pow_one, hw, ← mul_assoc u u v, ← hz, ← mul_assoc, hzz, one_mul]⟩
  have hconj : ∀ d g, D d → D g → D (d * g * d⁻¹) := by
    rintro d g hd' hg
    obtain ⟨k, m, h⟩ := hmul d g hd' hg
    obtain ⟨k', m', h'⟩ := hinv d hd'
    refine ⟨k' - k, m + m', ?_⟩
    rw [h, h']
    calc z ^ m * w ^ k * (z ^ m' * (u * w ^ k'))
        = z ^ m * z ^ m' * (w ^ k * (u * w ^ k')) := by
          rw [mul_assoc, ← mul_assoc (w ^ k), ((Commute.pow_left (hcent _) _).symm.eq),
            mul_assoc, ← mul_assoc]
      _ = z ^ (m + m') * (u * w ^ (k' - k)) := by
          rw [pow_add, ← mul_assoc (w ^ k), show w ^ k * u = u * w ^ (-k) by
            rw [hflip', neg_neg], mul_assoc u, ← _root_.zpow_add, neg_add_eq_sub]
  have hends := forall_pairEnds_of_pair (P := D) hinv hconj true l u v hDu hDv
  obtain ⟨K, m, hK⟩ := hmul _ _ (hends 0) (hends 3)
  have hzm : ∀ (m : ℕ) (g : SL(2, ℂ[X])), (z ^ m * g).1.trace = (-1) ^ m * g.1.trace := by
    intro m g
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_assoc, SpecialLinearGroup.coe_mul, hz', neg_one_mul, Matrix.trace_neg, ih]
      ring
  set p := (continuedFractionPair l).2.natAbs with hp
  have hdegC : ∀ k : ℤ, (Polynomial.Chebyshev.C ℂ k).natDegree = k.natAbs := fun k => by
    rw [← Polynomial.Chebyshev.C_natAbs]
    rcases k.natAbs.eq_zero_or_pos with h | h
    · rw [h]; simp
    · exact (monic_natDegree_chebyshevC ℂ h).2
  have htr : ∀ k : ℤ, (w ^ k).1.trace = Polynomial.Chebyshev.C ℂ k := fun k => by
    rw [trace_zpow_sl, huv, ← Polynomial.Chebyshev.map_C (algebraMap ℂ ℂ[X]), Polynomial.eval_map]
    exact Polynomial.eval₂_C_X
  have hsigned : ∀ (k : ℕ) (f : ℂ[X]), ((-1) ^ k * f).natDegree = f.natDegree := fun k f => by
    rcases neg_one_pow_eq_or ℂ[X] k with h | h <;> simp [h]
  -- the exponent at the left ends is the denominator up to sign
  have hKp : K.natAbs = p := by
    have h := congrArg (fun g : SL(2, ℂ[X]) => g.1.trace) hK
    simp only [hzm, htr] at h
    have h' := (traces_pairEnds hu hv true l).2
    rw [← hw, huv, zero_mul] at h'
    obtain ⟨ε, -, -, h0⟩ := exists_closurePolynomial l (0 : ℂ)
    rw [Polynomial.C_0] at h0
    have h1 : ((-1) ^ m * Polynomial.Chebyshev.C ℂ K : ℂ[X]) =
        (ε : ℤ) • Polynomial.Chebyshev.C ℂ (continuedFractionPair l).2 := by
      rw [← h, ← h0 rfl, ← h']
      rfl
    have h2 := congrArg Polynomial.natDegree h1
    rwa [hsigned, Polynomial.natDegree_smul _ (Units.ne_zero ε), hdegC, hdegC] at h2
  obtain ⟨q, hq⟩ : Odd K := Int.natAbs_odd.1 (hKp ▸ hd)
  refine ⟨-(q + 1), (-1) ^ m * Polynomial.Chebyshev.C ℂ q - Polynomial.Chebyshev.C ℂ (q + 1),
    ?_, ?_⟩
  · rw [hK, ← mul_assoc, ((Commute.pow_left (hcent _) _).symm.eq), mul_assoc, hzm,
      ← _root_.zpow_add, htr, htr, Polynomial.Chebyshev.C_neg,
      show -(q + 1) + K = q by omega]
  · have hdeg : ((-1) ^ m * Polynomial.Chebyshev.C ℂ q -
        Polynomial.Chebyshev.C ℂ (q + 1)).natDegree = (p + 1) / 2 := by
      rcases le_or_gt 0 q with h | h
      · rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt (by rw [hsigned, hdegC, hdegC]; omega),
          hdegC]
        omega
      · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [hsigned, hdegC, hdegC]; omega),
          hsigned, hdegC]
        omega
    refine ⟨fun h => ?_, hdeg⟩
    rw [h, Polynomial.natDegree_zero] at hdeg
    omega

/-- In every representation over a `ℂ`-algebra of a two-bridge knot group the trace of the product
of the two generators satisfies one equation of degree `(|d| + 1) / 2` over the polynomials in
the trace of a meridian, whose leading coefficient is not zero. -/
theorem exists_halfRelation {l : List ℤ} (hd : Odd (continuedFractionPair l).2.natAbs) :
    ∃ P : ℂ[X][X], P.natDegree ≤ ((continuedFractionPair l).2.natAbs + 1) / 2 ∧
      P.coeff (((continuedFractionPair l).2.natAbs + 1) / 2) ≠ 0 ∧
      ∀ (R : Type) [CommRing R] [Algebra ℂ R] (u v : SL(2, R)), u.1.trace = v.1.trace →
        TwoBridgeRelation l (u, v) →
          Polynomial.eval₂ (Polynomial.aeval u.1.trace).toRingHom ((u * v).1.trace) P = 0 := by
  set p := (continuedFractionPair l).2.natAbs with hp
  let u₀ : SL(2, ℂ[X]) := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩
  let v₀ : SL(2, ℂ[X]) := ⟨!![Polynomial.C Complex.I, 0; Polynomial.X, -Polynomial.C Complex.I], by
    rw [Matrix.det_fin_two]; simp [← map_mul]⟩
  have hu : u₀.1.trace = 0 := by simp [u₀, Matrix.trace_fin_two]
  have hv : v₀.1.trace = 0 := by simp [v₀, Matrix.trace_fin_two]
  have huv : (u₀ * v₀).1.trace = Polynomial.X := by
    rw [SpecialLinearGroup.coe_mul]
    simp [u₀, v₀, Matrix.trace_fin_two]
  obtain ⟨j, D, hD, hD0, hDdeg⟩ := exists_halfWord hd hu hv huv
  let a : FreeGroup (Fin 2) := FreeGroup.of 0
  let b : FreeGroup (Fin 2) := FreeGroup.of 1
  obtain ⟨Q₁, hQ₁⟩ := exists_tracePolynomial
    ((a * b) ^ j * (pairEnds true l (a, b) 0 * pairEnds true l (a, b) 3))
  obtain ⟨Q₂, hQ₂⟩ := exists_tracePolynomial ((a * b) ^ j)
  have hval : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (u v : SL(2, R)), u.1.trace = v.1.trace →
      Polynomial.eval₂ (Polynomial.aeval u.1.trace).toRingHom ((u * v).1.trace) (Q₁ - Q₂) =
        ((u * v) ^ j * (pairEnds true l (u, v) 0 * pairEnds true l (u, v) 3)).1.trace -
          ((u * v) ^ j).1.trace := by
    intro R _ _ u v h
    have hmap := map_pairEnds (FreeGroup.lift ![u, v]) true l (a, b)
    rw [Polynomial.eval₂_sub, hQ₁ R u v h, hQ₂ R u v h]
    simp only [map_mul, map_zpow, a, b, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hmap ⊢
    rw [← hmap]
    rfl
  have hQ : (Q₁ - Q₂).map (Polynomial.evalRingHom 0) = D := by
    rw [← hD, ← hval ℂ[X] u₀ v₀ (hu.trans hv.symm), hu, huv,
      show (Polynomial.aeval (0 : ℂ[X])).toRingHom =
        Polynomial.C.comp (Polynomial.evalRingHom (0 : ℂ)) from
          Polynomial.ringHom_ext (fun c => by simp) (by simp),
      ← Polynomial.eval₂_map, Polynomial.eval₂_C_X]
  set F : ℂ[X][X] := relationPolynomial l Polynomial.X
  obtain ⟨ε, hε⟩ := exists_coeff_relationPolynomial (R := ℂ[X]) hd.pos Polynomial.X
  have hF : (Polynomial.C (((ε : ℤ) : ℂ[X])) * F).Monic :=
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one p
      ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_relationPolynomial_le l _))
      (by rw [Polynomial.coeff_C_mul, hε, ← Int.cast_mul, ← Units.val_mul,
        Int.units_mul_self]; simp)
  obtain ⟨P, hP, hPn, hPc⟩ :=
    exists_mem_span_coeff_ne_zero hF (Q := Q₁ - Q₂) (hQ ▸ hD0) (hQ ▸ hDdeg)
  refine ⟨P, hPn, hPc, fun R _ _ u v h hrel => ?_⟩
  obtain ⟨f, g, rfl⟩ := Ideal.mem_span_pair.1 hP
  have h1 : Polynomial.eval₂ (Polynomial.aeval u.1.trace).toRingHom ((u * v).1.trace) F = 0 := by
    rw [← Polynomial.eval_map, map_relationPolynomial]
    simpa using eval_relationPolynomial_eq_zero (l := l) rfl h.symm hrel
  have h2 : pairEnds true l (u, v) 0 * pairEnds true l (u, v) 3 = 1 := by
    rw [TwoBridgeRelation] at hrel
    rw [hrel, mul_inv_cancel]
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_mul, h1,
    hval R u v h, h2, mul_one, sub_self]
  simp

/-- In the character ring of a group with two elements of one trace that satisfy the relation of
a two-bridge knot the trace of their product satisfies that equation. -/
theorem exists_halfRelation_characterRing {G : Type} [Group G] {l : List ℤ}
    (hd : Odd (continuedFractionPair l).2.natAbs) {a b : G} (hrel : TwoBridgeRelation l (a, b))
    (hb : traceElement G b = traceElement G a) :
    ∃ P : ℂ[X][X], P.natDegree ≤ ((continuedFractionPair l).2.natAbs + 1) / 2 ∧
      P.coeff (((continuedFractionPair l).2.natAbs + 1) / 2) ≠ 0 ∧
      Polynomial.eval₂ (Polynomial.aeval (traceElement G a)).toRingHom (traceElement G (a * b))
        P = 0 := by
  obtain ⟨P, hP, hPc, hzero⟩ := exists_halfRelation hd
  refine ⟨P, hP, hPc, Subtype.ext ?_⟩
  set ρ := universalRepresentation G
  have hrel' : TwoBridgeRelation l (ρ a, ρ b) := by
    have h := map_pairEnds ρ true l (a, b)
    exact (congrFun h 3).symm.trans
      ((congrArg ρ hrel).trans ((map_inv _ _).trans (congrArg (·⁻¹) (congrFun h 0))))
  have h := hzero (representationRing G) (ρ a) (ρ b) (congrArg Subtype.val hb).symm hrel'
  rw [← map_mul] at h
  show (characterRing G).val.toRingHom _ = _
  rw [Polynomial.hom_eval₂]
  refine (Eq.trans ?_ h)
  congr 1
  exact RingHom.ext fun q =>
    (Polynomial.aeval_algHom_apply (characterRing G).val (traceElement G a) q).symm

end Canon.CharacterVariety

end
