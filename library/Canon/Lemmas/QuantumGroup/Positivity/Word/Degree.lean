/-
The degree functional on the classes of the configuration of a word.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Centred.LineModule
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.DividedDifference
import Canon.Lemmas.QuantumGroup.Positivity.Word.Configuration

/-!
# The degree functional of a word

The degree of the class of a polynomial in the line layer is, up to a sign, a coefficient of the
antisymmetrisation of its top coefficient modulo the relation of the word: the one at the monomial
with every coordinate raised to one less than the size of its block.

## Main definitions and results

* `QuantumGroup.PositivityRoute.wordRelation`, `QuantumGroup.PositivityRoute.antisymmetrise`
* `QuantumGroup.PositivityRoute.wordTrace`, `QuantumGroup.PositivityRoute.degree_wordMap`
-/

open Finset HodgeRiemann

namespace QuantumGroup.PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] (C : CartanDatum I) {ν : I → ℕ} {N : ℕ}

/-- The relation of the line layer of a word in the coordinates of the first chain. -/
noncomputable def wordRelation (w : Word ν) : Polynomial (MvPolynomial (Var ν ⊕ Var ν) ℝ) :=
  (relation C ν w).map (MvPolynomial.rename Sum.inl).toRingHom

variable (ν N) in
/-- The exponents one less than the size of the blocks. -/
noncomputable def topExponent : Var ν →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => N - 1

variable (ν) in
/-- The sum with signs over the permutations of the second set of variables, placed at the
first. -/
noncomputable def antisymmetrise : MvPolynomial (Var ν ⊕ Var ν) ℝ →ₗ[ℝ] Pol ν :=
  ∑ σ : ∀ i, Equiv.Perm (Fin (ν i)), ((levelSign σ : ℤ) : ℝ) •
    (MvPolynomial.rename (Sum.elim id (levelPerm ν σ))).toLinearMap

/-- The functional on polynomials in the line layer that gives the degree. -/
noncomputable def wordTrace (w : Word ν) (N : ℕ)
    (f : Polynomial (MvPolynomial (Var ν ⊕ Var ν) ℝ)) : ℝ :=
  ((cascadeSign ν : ℤ) : ℝ) *
    (antisymmetrise ν ((f %ₘ wordRelation C w).coeff (entryCount C w))).coeff (topExponent ν N)

/-- The variables of the two sets of coordinates and of the arrows. -/
abbrev ArrowVar (ν : I → ℕ) : Type :=
  (Var ν ⊕ Var ν) ⊕ Fin (Fintype.card (QuiverArrow C))

variable (w : Word ν)

variable (N) in
/-- The relation of the line layer with a parameter for every arrow. -/
noncomputable def paramRelation : Polynomial (MvPolynomial (ArrowVar C ν) ℝ) :=
  Polynomial.X * ∏ e : (Stage.tower ν N).config.Entry (wordArrows C w N),
    (Polynomial.X + Polynomial.C (MvPolynomial.X (Sum.inl (Sum.inl ⟨_, e.2.1.2⟩)) -
      MvPolynomial.X (Sum.inl (Sum.inl ⟨_, e.2.1.1⟩)) + MvPolynomial.X (Sum.inr e.1)))

theorem monic_paramRelation : (paramRelation C N w).Monic :=
  Polynomial.monic_X.mul (Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _)

theorem natDegree_paramRelation : (paramRelation C N w).natDegree =
    Fintype.card ((Stage.tower ν N).config.Entry (wordArrows C w N)) + 1 := by
  rw [paramRelation, Polynomial.monic_X.natDegree_mul
    (Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _),
    Polynomial.natDegree_X, Polynomial.natDegree_prod_of_monic _ _
      fun _ _ => Polynomial.monic_X_add_C _]
  simp only [Polynomial.natDegree_X_add_C, sum_const, card_univ, smul_eq_mul, mul_one]
  omega

variable (ν) in
/-- Setting the parameters of the arrows to zero. -/
noncomputable def forgetArrows :
    MvPolynomial (ArrowVar C ν) ℝ →ₐ[ℝ] MvPolynomial (Var ν ⊕ Var ν) ℝ :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X 0)

/-- Without parameters the relation is the one of the word. -/
theorem map_paramRelation :
    (paramRelation C N w).map (forgetArrows C ν).toRingHom = wordRelation C w := by
  let G : QuiverArrow C → Polynomial (MvPolynomial (Var ν ⊕ Var ν) ℝ) := fun q =>
    ∏ r : Fin (ν q.1.1), ∏ s : Fin (ν q.1.2), if (s : ℕ) < stair w.1 q.1.1 q.1.2 r then
      Polynomial.X + Polynomial.C (MvPolynomial.X (Sum.inl ⟨q.1.2, s⟩) -
        MvPolynomial.X (Sum.inl ⟨q.1.1, r⟩)) else 1
  rw [paramRelation, wordRelation, relation, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_X, Polynomial.map_prod, Fintype.prod_sigma]
  congr 1
  trans ∏ q, G q
  · rw [← (arrowIndex C).symm.prod_comp G]
    refine prod_congr rfl fun a _ => ?_
    simp only [G]
    rw [← Fintype.prod_prod_type', ← prod_filter]
    refine prod_bij' (fun rs _ => rs.1) (fun rs h => ⟨rs, by simpa using (mem_filter.1 h).2⟩)
      (fun rs _ => mem_filter.2 ⟨mem_univ _, by simpa using rs.2⟩) (fun _ _ => mem_univ _)
      (fun _ _ => rfl) (fun _ _ => rfl) fun rs _ => ?_
    simp [forgetArrows]
  · rw [Fintype.prod_sigma, Fintype.prod_prod_type, entryProduct]
    simp only [G, Polynomial.map_prod, Polynomial.map_pow]
    refine prod_congr rfl fun i _ => prod_congr rfl fun k _ => ?_
    refine (prod_eq_pow_card fun _ _ => ?_).trans
      (by rw [card_univ, Fintype.card_fin])
    refine prod_congr rfl fun r _ => prod_congr rfl fun s _ => ?_
    split_ifs <;> simp

/-- The configuration has as many entries as the word. -/
theorem card_entry : Fintype.card ((Stage.tower ν N).config.Entry (wordArrows C w N)) =
    entryCount C w := by
  have h1 : (wordRelation C w).natDegree = entryCount C w + 1 := by
    rw [wordRelation, Polynomial.natDegree_map_eq_of_injective
      (MvPolynomial.rename_injective _ Sum.inl_injective), (relation_monic_mem C w).2.2]
  have h2 := (monic_paramRelation C (N := N) w).natDegree_map (forgetArrows C ν).toRingHom
  rw [map_paramRelation, h1, natDegree_paramRelation] at h2
  omega

/-- The field of the localisation sums of the configuration of a word. -/
abbrev WordScalar (ν : I → ℕ) (N : ℕ) : Type :=
  (Stage.tower ν N).config.Scalar (Fintype.card (QuiverArrow C))

variable (N) in
/-- The values of the two sets of coordinates and of the parameters. -/
noncomputable def paramEval (z y : Var ν → Fin N) :
    MvPolynomial (ArrowVar C ν) ℝ →ₐ[ℝ] WordScalar C ν N :=
  MvPolynomial.aeval (Sum.elim
    (Sum.elim (fun v => scalarCoord ν N _ (v.1, z v)) fun v => scalarCoord ν N _ (v.1, y v))
    fun a => (Stage.tower ν N).config.toScalar _ (MvPolynomial.X (Sum.inr a)))

variable (N) in
/-- The values of one set of coordinates and of the parameters. -/
noncomputable def diagEval (β : Var ν → Fin N) :
    MvPolynomial (Var ν ⊕ Fin (Fintype.card (QuiverArrow C))) ℝ →ₐ[ℝ] WordScalar C ν N :=
  MvPolynomial.aeval (Sum.elim (fun v => scalarCoord ν N _ (v.1, β v))
    fun a => (Stage.tower ν N).config.toScalar _ (MvPolynomial.X (Sum.inr a)))

/-- At a flag point the nodal polynomial of the roots is the relation with parameters. -/
theorem map_paramRelation_eval (p : (Stage.tower ν N).config.FlagPoint) :
    (paramRelation C N w).map
        (paramEval C N ((Stage.tower ν N).start p.1.2) ((Stage.tower ν N).pos p.1.2)).toRingHom =
      Configuration.rootPoly (wordArrows C w N) p := by
  have hg := Stage.isGood_tower (ν := ν) (N := N)
  have hp := p.2.2.1
  rw [paramRelation, Configuration.rootPoly, Lagrange.nodal, Fintype.prod_option,
    Polynomial.map_mul, Polynomial.map_X, Polynomial.map_prod]
  congr 1
  · simp [Configuration.root]
  refine prod_congr rfl fun e _ => ?_
  obtain ⟨a, ⟨⟨r, s⟩, h⟩⟩ := e
  simp only [Configuration.root]
  rw [chern_chain_sub hg (hg.upSet_first _ hp) hg.first_block (hg.start_injective _ hp)
      (⟨_, r⟩ : Var ν),
    chern_chain_sub hg (hg.upSet_first _ hp) hg.first_block (hg.start_injective _ hp)
      (⟨_, s⟩ : Var ν)]
  simp [paramEval]
  ring

/-- A block sum of a power of its coordinates over the weights. -/
theorem exists_blockSum (k : ℕ) (hN : 0 < N) (i : I) (e : ℕ) :
    ∃ P : MvPolynomial ((Stage.tower ν N).config.Param k) ℝ,
      (∑ x, scalarCoord ν N k (i, x) ^ e /
        ∏ y ∈ univ.erase x, (scalarCoord ν N k (i, x) - scalarCoord ν N k (i, y))) =
          (Stage.tower ν N).config.toScalar k P ∧
      MvPolynomial.constantCoeff P = if e = N - 1 then 1 else 0 := by
  let A := MvPolynomial ((Stage.tower ν N).config.Param k) ℝ
  let v : Fin N → A := fun x => MvPolynomial.X (Sum.inl (i, x))
  have hinj : Set.InjOn (fun x => scalarCoord ν N k (i, x)) (univ : Finset (Fin N)) :=
    fun x _ y _ h => (Prod.ext_iff.1 (scalarCoord_injective k h)).2
  have hmap : (Lagrange.nodal univ v).map ((Stage.tower ν N).config.toScalar k) =
      Lagrange.nodal univ fun x => scalarCoord ν N k (i, x) := by
    simp [Lagrange.nodal, Polynomial.map_prod, v]
  refine ⟨((Polynomial.X ^ e : Polynomial A) %ₘ Lagrange.nodal univ v).coeff (N - 1), ?_, ?_⟩
  · have := Positivity.sum_eval_map_div_prod_sub ((Stage.tower ν N).config.toScalar k) hinj
      (Lagrange.nodal_monic (s := univ) (v := v)) hmap (Polynomial.X ^ e)
    simpa using this
  · have hz : (Lagrange.nodal univ v).map MvPolynomial.constantCoeff =
        (Polynomial.X : Polynomial ℝ) ^ N := by
      simp [Lagrange.nodal, Polynomial.map_prod, v]
    rw [← Polynomial.coeff_map, Polynomial.map_modByMonic _ Lagrange.nodal_monic, hz,
      Polynomial.map_pow, Polynomial.map_X]
    rcases lt_or_ge e N with h | h
    · rw [(Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow N)).2 (by
        rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow]; exact_mod_cast h),
        Polynomial.coeff_X_pow]
      exact if_congr eq_comm rfl rfl
    · rw [(Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow N)).2 (pow_dvd_pow _ h),
        Polynomial.coeff_zero, if_neg (by omega)]

/-- The sum over all coordinates of a polynomial in one set, divided by the weights. -/
theorem exists_sum_div_blockWeight (hN : 0 < N)
    (Q : MvPolynomial (Var ν ⊕ Fin (Fintype.card (QuiverArrow C))) ℝ) :
    ∃ P : MvPolynomial ((Stage.tower ν N).config.Param (Fintype.card (QuiverArrow C))) ℝ,
      ∑ β, diagEval C N β Q / Stage.blockWeight (scalarCoord ν N _) β =
        (Stage.tower ν N).config.toScalar _ P ∧
      MvPolynomial.constantCoeff P =
        (MvPolynomial.aeval (Sum.elim MvPolynomial.X 0) Q : Pol ν).coeff (topExponent ν N) := by
  induction Q using MvPolynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨P, hP, hP'⟩ := hf
    obtain ⟨R, hR, hR'⟩ := hg
    refine ⟨P + R, ?_, ?_⟩
    · simp only [map_add, add_div, sum_add_distrib, hP, hR]
    · rw [map_add, map_add, MvPolynomial.coeff_add, hP', hR']
  | monomial d a =>
    choose A hA hA' using fun v : Var ν =>
      exists_blockSum (ν := ν) (Fintype.card (QuiverArrow C)) hN v.1 (d (Sum.inl v))
    refine ⟨MvPolynomial.C a * (∏ t, MvPolynomial.X (Sum.inr t) ^ d (Sum.inr t)) * ∏ v, A v,
      ?_, ?_⟩
    · simp only [map_mul, map_prod, map_pow, ← hA, Fintype.prod_sum, mul_sum]
      refine sum_congr rfl fun β _ => ?_
      rw [diagEval, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
        Fintype.prod_sum_type, prod_div_distrib, ← Stage.blockWeight,
        IsScalarTower.algebraMap_apply ℝ
          (MvPolynomial ((Stage.tower ν N).config.Param (Fintype.card (QuiverArrow C))) ℝ)
          (WordScalar C ν N), MvPolynomial.algebraMap_eq]
      simp only [Sum.elim_inl, Sum.elim_inr]
      ring
    · rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
        Fintype.prod_sum_type]
      simp only [map_mul, map_prod, map_pow, MvPolynomial.constantCoeff_C, hA',
        MvPolynomial.constantCoeff_X, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
        MvPolynomial.algebraMap_eq]
      have h0 : ∏ t, (0 : Pol ν) ^ d (Sum.inr t) =
          MvPolynomial.C (∏ t, (0 : ℝ) ^ d (Sum.inr t)) := by simp
      have h1 : ∏ v : Var ν, (MvPolynomial.X v : Pol ν) ^ d (Sum.inl v) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun v => d (Sum.inl v)) 1 := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul,
          Finsupp.prod_fintype _ _ fun _ => pow_zero _]
        rfl
      simp only [h0, h1, MvPolynomial.coeff_C_mul]
      rw [mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
        Fintype.prod_ite_zero, mul_assoc]
      simp only [prod_const_one, topExponent, EmbeddingLike.apply_eq_iff_eq, funext_iff]

variable (N) in
/-- The top coefficient modulo the relation with parameters. -/
noncomputable def paramTrace (f : Polynomial (MvPolynomial (Var ν ⊕ Var ν) ℝ)) :
    MvPolynomial (ArrowVar C ν) ℝ :=
  ((f.map (MvPolynomial.rename Sum.inl :
      MvPolynomial (Var ν ⊕ Var ν) ℝ →ₐ[ℝ] MvPolynomial (ArrowVar C ν) ℝ).toRingHom) %ₘ
    paramRelation C N w).coeff
    (Fintype.card ((Stage.tower ν N).config.Entry (wordArrows C w N)))

/-- The sum over the roots of the class of a polynomial depends on the first and the current
coordinates alone. -/
theorem layerSum_wordMap (f : Polynomial (MvPolynomial (Var ν ⊕ Var ν) ℝ))
    (p : (Stage.tower ν N).config.FlagPoint) :
    Configuration.layerSum (wordArrows C w N) p
        ((Stage.tower ν N).config.polyValue _ p (wordMap ν N f)) =
      paramEval C N ((Stage.tower ν N).start p.1.2) ((Stage.tower ν N).pos p.1.2)
        (paramTrace C N w f) := by
  have hv : Set.InjOn
      (fun e => (Stage.tower ν N).config.toScalar _
        ((Stage.tower ν N).config.root (wordArrows C w N) p e))
      (univ : Finset (Option ((Stage.tower ν N).config.Entry (wordArrows C w N)))) :=
    fun e _ e' _ h => Configuration.root_injective _ (isValidWith_word C w).valid
      (isValidWith_word C w).arrow p (IsFractionRing.injective _ _ h)
  have hkey := Positivity.sum_eval_map_div_prod_sub _ hv (monic_paramRelation C w)
    (map_paramRelation_eval C w p) (f.map (MvPolynomial.rename Sum.inl :
      MvPolynomial (Var ν ⊕ Var ν) ℝ →ₐ[ℝ] MvPolynomial (ArrowVar C ν) ℝ).toRingHom)
  rw [card_univ, Fintype.card_option, Nat.add_sub_cancel] at hkey
  refine Eq.trans ?_ hkey
  rw [Configuration.layerSum, polyValue_wordMap, Polynomial.map_map]
  refine sum_congr rfl fun e _ => ?_
  have h := Lagrange.eval_nodal_derivative_eval_node_eq
    (v := fun e => (Stage.tower ν N).config.toScalar _
        ((Stage.tower ν N).config.root (wordArrows C w N) p e)) (mem_univ e)
  beta_reduce at h
  rw [Configuration.rootPoly, h, Lagrange.eval_nodal]
  congr 3
  refine MvPolynomial.ringHom_ext (fun r => ?_) fun v => ?_
  · simp [paramEval, evalPair]
  · rcases v with v | v <;> simp [paramEval, evalPair]

variable (N) in
/-- The localisation sum of the class of a polynomial. -/
theorem exists_localSum_wordMap (hN : 0 < N) (f : Polynomial (MvPolynomial (Var ν ⊕ Var ν) ℝ)) :
    ∃ P, (Stage.tower ν N).config.localSum (wordArrows C w N) (wordMap ν N f) =
        (Stage.tower ν N).config.toScalar _ P ∧
      MvPolynomial.constantCoeff P = wordTrace C w N f := by
  classical
  let u := scalarCoord ν N (Fintype.card (QuiverArrow C))
  let lift : MvPolynomial (Var ν ⊕ Var ν) ℝ →ₐ[ℝ] MvPolynomial (ArrowVar C ν) ℝ :=
    MvPolynomial.rename Sum.inl
  let R := paramTrace C N w f
  let Q : MvPolynomial (Var ν ⊕ Fin (Fintype.card (QuiverArrow C))) ℝ :=
    ∑ σ : ∀ i, Equiv.Perm (Fin (ν i)), ((levelSign σ : ℤ) : ℝ) •
      MvPolynomial.rename (Sum.map (Sum.elim id (levelPerm ν σ)) id) R
  obtain ⟨P, hP, hP'⟩ := exists_sum_div_blockWeight C hN Q
  refine ⟨MvPolynomial.C ((cascadeSign ν : ℤ) : ℝ) * P, ?_, ?_⟩
  · rw [Configuration.localSum_eq_integral, Configuration.integral]
    simp only [layerSum_wordMap]
    rw [flagSum_word ν N _ fun q => paramEval C N ((Stage.tower ν N).start q)
      ((Stage.tower ν N).pos q) R, total_tower u (scalarCoord_injective _)
        fun z y => paramEval C N z y R, map_mul, ← hP]
    congr 1
    · simp
    refine sum_congr rfl fun β _ => ?_
    congr 1
    simp only [Q, map_sum, map_smul]
    refine sum_congr rfl fun σ _ => ?_
    rw [Algebra.smul_def, map_intCast]
    congr 1
    rw [diagEval, MvPolynomial.aeval_rename, paramEval]
    congr 1
    refine MvPolynomial.algHom_ext fun v => ?_
    rcases v with (v | v) | v <;> simp
  · rw [map_mul, MvPolynomial.constantCoeff_C, hP', wordTrace, ← card_entry C (N := N) w]
    congr 2
    have hR : forgetArrows C ν R = (f %ₘ wordRelation C w).coeff
        (Fintype.card ((Stage.tower ν N).config.Entry (wordArrows C w N))) := by
      have hf : (forgetArrows C ν).toRingHom.comp lift.toRingHom = RingHom.id _ :=
        MvPolynomial.ringHom_ext (fun r => by simp [forgetArrows, lift])
          fun v => by simp [forgetArrows, lift]
      show (forgetArrows C ν).toRingHom
        (((f.map lift.toRingHom) %ₘ paramRelation C N w).coeff _) = _
      rw [← Polynomial.coeff_map, Polynomial.map_modByMonic _ (monic_paramRelation C w),
        map_paramRelation, Polynomial.map_map, hf, Polynomial.map_id]
    rw [← hR]
    simp only [Q, antisymmetrise, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      AlgHom.toLinearMap_apply]
    refine sum_congr rfl fun σ _ => congrArg _ ?_
    rw [forgetArrows, MvPolynomial.aeval_rename, ← AlgHom.comp_apply]
    congr 1
    refine MvPolynomial.algHom_ext fun v => ?_
    rcases v with v | v <;> simp

variable (N) in
/-- The degree of the class of a polynomial in the line layer. -/
theorem degree_wordMap (hN : 0 < N) (f : Polynomial (MvPolynomial (Var ν ⊕ Var ν) ℝ)) :
    (Stage.tower ν N).config.degree (wordArrows C w N) (wordMap ν N f) = wordTrace C w N f := by
  obtain ⟨P, hP, hP'⟩ := exists_localSum_wordMap C N w hN f
  have h : ∃ P, (Stage.tower ν N).config.localSum (wordArrows C w N) (wordMap ν N f) =
      algebraMap _ _ P := ⟨P, hP⟩
  rw [Configuration.degree, dif_pos h,
    IsFractionRing.injective _ _ (h.choose_spec.symm.trans hP), hP']

end QuantumGroup.PositivityRoute
