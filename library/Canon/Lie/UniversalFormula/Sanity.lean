import Canon.Lie.UniversalFormula
import Canon.Lie.KZAssociator
import Canon.Lie.LegPair
import Canon.Lemmas.DrinfeldCategory.AssociatorBridge
import Canon.Lemmas.DrinfeldCategory.AssociatorDescent
import Canon.Lemmas.DrinfeldCategory.AssociatorTwistSeq
import Canon.Lemmas.Lie.TensorPower
import Canon.Lemmas.Lie.PolynomialTerms
import Canon.Lemmas.Lie.UniversalFormula

/-!
# Tests for `LieAlgebra.NaturalFormula` and `LieAlgebra.UniversalFormula`

* The expressions of the source are natural formulas: scalar series, the elements `t_{ij}`
  of the leg notation, every series in the `t_{ij}` (in three factors: every series in `t₁₂`
  and `t₂₃`), the sum of the products `a i * b i` in one factor, sums, products, series
  assembled coefficient by coefficient, and so `exp(ℏ t / 2)` and `1 + (ℏ² / 24) [t₁₂, t₂₃]`.
* Consequences of the compatibility with homomorphisms: the value is fixed by the automorphisms
  that fix `t`, and the value at `t = 0` is one scalar series, the same for all Lie algebras.
* The expression: it is the value at the free Lie algebra on the symbols and the sum of the
  `x i ⊗ y i`, it determines the natural formula, and for `t_{ij}` it is the sum of the
  products of `x l` in the factor `i` and `y l` in the factor `j`.  The symbol `x 0` alone is
  not the expression of a natural formula.
* A family that is not a natural formula: the series that is `1` on abelian Lie algebras and
  `0` on the others.
* Associators: the Knizhnik–Zamolodchikov associator `Φ_KZ(ℏ t₁₂, ℏ t₂₃)` of complex Lie algebras
  is a natural formula; over a commutative `ℚ`-algebra there is a natural formula whose
  values at the symmetric invariant tensors are Drinfeld associators; the twist of a natural
  formula by a natural formula with invertible values is a natural formula.
-/

namespace LieAlgebra

open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

universe u

section Maps

variable (k : Type u) [CommRing k] {g g' : Type u} [LieRing g] [LieAlgebra k g] [LieRing g']
  [LieAlgebra k g']

/-- The homomorphism of tensor powers induced by `f` sends `x` placed in the factor `i` to
`f x` placed in the factor `i`. -/
theorem mapTensorPower_legι (f : g →ₗ⁅k⁆ g') (n : ℕ) (i : Fin n) (x : g) :
    UniversalEnvelopingAlgebra.mapTensorPower k f n (UniversalEnvelopingAlgebra.legι k g n i x) =
      UniversalEnvelopingAlgebra.legι k g' n i (f x) := by
  rw [UniversalEnvelopingAlgebra.legι_apply, UniversalEnvelopingAlgebra.legι_apply]
  refine (PiTensorProduct.liftCommute_single _ _ i _).trans ?_
  rw [AlgHom.comp_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- The homomorphism of tensor powers induced by `f` sends `t_{ij}` to `((f ⊗ f) t)_{ij}`. -/
theorem mapTensorPower_legPair (f : g →ₗ⁅k⁆ g') (n : ℕ) (i j : Fin n) (t : g ⊗[k] g) :
    UniversalEnvelopingAlgebra.mapTensorPower k f n
        (UniversalEnvelopingAlgebra.legPair k g n i j t) =
      UniversalEnvelopingAlgebra.legPair k g' n i j
        (TensorProduct.map (f : g →ₗ[k] g') (f : g →ₗ[k] g') t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s₁ s₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, map_add]
  | tmul a b =>
    simp only [UniversalEnvelopingAlgebra.legPair, TensorProduct.lift.tmul,
      LinearMap.compl₁₂_apply, LinearMap.mul_apply', TensorProduct.map_tmul, map_mul,
      mapTensorPower_legι]
    rfl

end Maps

section Examples

variable (k : Type u) [CommRing k]

/-- Every series with coefficients in `k` is a natural formula, not depending on `t`. -/
theorem NaturalFormula.exists_value_eq_scalar (n : ℕ) (c : PowerSeries k) :
    ∃ Ψ : NaturalFormula k n, ∀ (g : Type u) [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g),
      Ψ.value g t = PowerSeries.map
        (algebraMap k (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) c :=
  ⟨NaturalFormula.ofNatural (fun g _ _ _ => PowerSeries.map
      (algebraMap k (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) c)
    (fun f _ => by
      ext m
      simp only [PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.commutes]),
    fun _ _ _ _ => rfl⟩

/-- The element `t_{ij}` of the leg notation is a natural formula, and so is, for `i = j`, the
sum of the products `a b` over the terms `a ⊗ b` of `t`, placed in the factor `i`. -/
theorem NaturalFormula.exists_value_eq_legPair (n : ℕ) (i j : Fin n) :
    ∃ Ψ : NaturalFormula k n, ∀ (g : Type u) [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g),
      Ψ.value g t = PowerSeries.C (UniversalEnvelopingAlgebra.legPair k g n i j t) :=
  ⟨NaturalFormula.ofNatural
    (fun g _ _ t => PowerSeries.C (UniversalEnvelopingAlgebra.legPair k g n i j t))
    (fun f t => by
      rw [PowerSeries.map_C]
      exact congrArg _ (mapTensorPower_legPair k f n i j t).symm),
    fun _ _ _ _ => rfl⟩

/-- Every series in the `t_{ij}` is a natural formula: a series `S` in symbols that do not
commute, one for each pair `(i, j)`, with coefficients in `k`, gives the natural formula whose
value at `(g, t)` is `S` with `t_{ij}` put for the symbol of `(i, j)`. -/
theorem NaturalFormula.exists_value_eq_legSeries (n : ℕ)
    (S : PowerSeries (FreeAlgebra k (Fin n × Fin n))) :
    ∃ Ψ : NaturalFormula k n, ∀ (g : Type u) [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g),
      Ψ.value g t = PowerSeries.map (FreeAlgebra.lift k fun p : Fin n × Fin n =>
        UniversalEnvelopingAlgebra.legPair k g n p.1 p.2 t).toRingHom S :=
  ⟨NaturalFormula.ofNatural
    (fun g _ _ t => PowerSeries.map (FreeAlgebra.lift k fun p : Fin n × Fin n =>
      UniversalEnvelopingAlgebra.legPair k g n p.1 p.2 t).toRingHom S)
    (fun {g g'} _ _ _ _ f t => by
      have h : (UniversalEnvelopingAlgebra.mapTensorPower k f n).comp
          (FreeAlgebra.lift k fun p : Fin n × Fin n =>
            UniversalEnvelopingAlgebra.legPair k g n p.1 p.2 t) =
          FreeAlgebra.lift k fun p : Fin n × Fin n =>
            UniversalEnvelopingAlgebra.legPair k g' n p.1 p.2
              (TensorProduct.map (f : g →ₗ[k] g') (f : g →ₗ[k] g') t) := by
        refine FreeAlgebra.hom_ext (funext fun p => ?_)
        simp [mapTensorPower_legPair]
      rw [← h]
      ext m
      simp [PowerSeries.coeff_map]),
    fun _ _ _ _ => rfl⟩

/-- Every series in `t₁₂` and `t₂₃` is a natural formula in three factors: a series `S` in two
symbols that do not commute, with coefficients in `k`, gives the natural formula whose value
at `(g, t)` is `S` with `t₁₂` put for the first symbol and `t₂₃` for the second. -/
theorem NaturalFormula.exists_value_eq_series_legPair_legPair
    (S : PowerSeries (FreeAlgebra k (Fin 2))) :
    ∃ Ψ : NaturalFormula k 3, ∀ (g : Type u) [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g),
      Ψ.value g t = PowerSeries.map (FreeAlgebra.lift k
        ![UniversalEnvelopingAlgebra.legPair k g 3 0 1 t,
          UniversalEnvelopingAlgebra.legPair k g 3 1 2 t]).toRingHom S :=
  ⟨NaturalFormula.ofNatural
    (fun g _ _ t => PowerSeries.map (FreeAlgebra.lift k
      ![UniversalEnvelopingAlgebra.legPair k g 3 0 1 t,
        UniversalEnvelopingAlgebra.legPair k g 3 1 2 t]).toRingHom S)
    (fun {g g'} _ _ _ _ f t => by
      have h : (UniversalEnvelopingAlgebra.mapTensorPower k f 3).comp
          (FreeAlgebra.lift k ![UniversalEnvelopingAlgebra.legPair k g 3 0 1 t,
            UniversalEnvelopingAlgebra.legPair k g 3 1 2 t]) =
          FreeAlgebra.lift k ![UniversalEnvelopingAlgebra.legPair k g' 3 0 1
              (TensorProduct.map (f : g →ₗ[k] g') (f : g →ₗ[k] g') t),
            UniversalEnvelopingAlgebra.legPair k g' 3 1 2
              (TensorProduct.map (f : g →ₗ[k] g') (f : g →ₗ[k] g') t)] := by
        refine FreeAlgebra.hom_ext (funext fun p => ?_)
        fin_cases p <;> simp [mapTensorPower_legPair]
      rw [← h]
      ext m
      simp [PowerSeries.coeff_map]),
    fun _ _ _ _ => rfl⟩

/-- The sum of the products `a i * b i` over the terms `a i ⊗ b i` of `t`, placed in one factor,
is a natural formula: for `n = 1` it is the element `∑ i, a i * b i` of `U(g)`. -/
theorem NaturalFormula.exists_value_eq_sum_legι_mul_legι (n : ℕ) (j : Fin n) :
    ∃ Ψ : NaturalFormula k n, ∀ (g : Type u) [LieRing g] [LieAlgebra k g] (r : ℕ)
      (a b : Fin r → g),
      Ψ.value g (∑ i, a i ⊗ₜ[k] b i) = PowerSeries.C (∑ i,
        UniversalEnvelopingAlgebra.legι k g n j (a i) *
          UniversalEnvelopingAlgebra.legι k g n j (b i)) := by
  obtain ⟨Ψ, hΨ⟩ := NaturalFormula.exists_value_eq_legPair k n j j
  refine ⟨Ψ, fun g _ _ r a b => ?_⟩
  rw [hΨ, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ =>
    UniversalEnvelopingAlgebra.legPair_tmul k g n j j (a i) (b i))

variable {k}

/-- The sum of two natural formulas is a natural formula. -/
theorem NaturalFormula.exists_value_eq_add {n : ℕ} (Ψ₁ Ψ₂ : NaturalFormula k n) :
    ∃ Ψ : NaturalFormula k n, ∀ (g : Type u) [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g),
      Ψ.value g t = Ψ₁.value g t + Ψ₂.value g t :=
  ⟨NaturalFormula.ofNatural (fun g _ _ t => Ψ₁.value g t + Ψ₂.value g t)
    (fun f t => by rw [Ψ₁.natural, Ψ₂.natural, map_add]), fun _ _ _ _ => rfl⟩

/-- The product of two natural formulas is a natural formula. -/
theorem NaturalFormula.exists_value_eq_mul {n : ℕ} (Ψ₁ Ψ₂ : NaturalFormula k n) :
    ∃ Ψ : NaturalFormula k n, ∀ (g : Type u) [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g),
      Ψ.value g t = Ψ₁.value g t * Ψ₂.value g t :=
  ⟨NaturalFormula.ofNatural (fun g _ _ t => Ψ₁.value g t * Ψ₂.value g t)
    (fun f t => by rw [Ψ₁.natural, Ψ₂.natural, map_mul]), fun _ _ _ _ => rfl⟩

/-- A series whose coefficient of `ℏᵐ` is the coefficient of `ℏᵐ` in the `m`-th of a sequence
of natural formulas is a natural formula: limits of series of natural formulas are
natural formulas. -/
theorem NaturalFormula.exists_value_eq_mk {n : ℕ} (Ψs : ℕ → NaturalFormula k n) :
    ∃ Ψ : NaturalFormula k n, ∀ (g : Type u) [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g),
      Ψ.value g t = PowerSeries.mk fun m => PowerSeries.coeff m ((Ψs m).value g t) :=
  ⟨NaturalFormula.ofNatural
    (fun g _ _ t => PowerSeries.mk fun m => PowerSeries.coeff m ((Ψs m).value g t))
    (fun f t => by
      ext m
      rw [PowerSeries.coeff_mk, (Ψs m).natural, PowerSeries.coeff_map, PowerSeries.coeff_map,
        PowerSeries.coeff_mk]),
    fun _ _ _ _ => rfl⟩

variable (k)

/-- The series `exp(ℏ t / 2)` is a natural formula. -/
theorem NaturalFormula.exists_value_eq_expHalf [Algebra ℚ k] :
    ∃ Ψ : NaturalFormula k 2, ∀ (g : Type u) [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g),
      Ψ.value g t = UniversalEnvelopingAlgebra.expHalf k g t :=
  ⟨NaturalFormula.ofNatural (fun g _ _ t => UniversalEnvelopingAlgebra.expHalf k g t)
    (fun f t => by
      ext m
      simp only [UniversalEnvelopingAlgebra.expHalf, PowerSeries.coeff_map, PowerSeries.coeff_mk,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, map_pow, mapTensorPower_legPair]),
    fun _ _ _ _ => rfl⟩

/-- The first terms `1 + (ℏ² / 24) [t₁₂, t₂₃]` of a Drinfeld associator are a natural
formula. -/
theorem NaturalFormula.exists_value_eq_one_add_commutator [Algebra ℚ k] :
    ∃ Ψ : NaturalFormula k 3, ∀ (g : Type u) [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g),
      Ψ.value g t = 1 + PowerSeries.X ^ 2 * PowerSeries.C (algebraMap ℚ k (1 / 24) •
        (UniversalEnvelopingAlgebra.legPair k g 3 0 1 t *
            UniversalEnvelopingAlgebra.legPair k g 3 1 2 t -
          UniversalEnvelopingAlgebra.legPair k g 3 1 2 t *
            UniversalEnvelopingAlgebra.legPair k g 3 0 1 t)) :=
  ⟨NaturalFormula.ofNatural
    (fun g _ _ t => 1 + PowerSeries.X ^ 2 * PowerSeries.C (algebraMap ℚ k (1 / 24) •
        (UniversalEnvelopingAlgebra.legPair k g 3 0 1 t *
            UniversalEnvelopingAlgebra.legPair k g 3 1 2 t -
          UniversalEnvelopingAlgebra.legPair k g 3 1 2 t *
            UniversalEnvelopingAlgebra.legPair k g 3 0 1 t)))
    (fun f t => by
      simp only [map_add, map_one, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, map_sub, mapTensorPower_legPair]),
    fun _ _ _ _ => rfl⟩

end Examples

section Consequences

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The value of a natural formula is fixed by every automorphism of the Lie algebra that
fixes the tensor. -/
theorem NaturalFormula.map_value_eq_of_map_eq (Ψ : NaturalFormula k n) {g : Type u}
    [LieRing g] [LieAlgebra k g] (e : g ≃ₗ⁅k⁆ g) (t : g ⊗[k] g)
    (ht : TensorProduct.map ((e : g →ₗ⁅k⁆ g) : g →ₗ[k] g) ((e : g →ₗ⁅k⁆ g) : g →ₗ[k] g) t = t) :
    PowerSeries.map (UniversalEnvelopingAlgebra.mapTensorPower k (e : g →ₗ⁅k⁆ g) n).toRingHom
      (Ψ.value g t) = Ψ.value g t := by
  rw [← Ψ.natural, ht]

/-- The homomorphism of tensor powers induced by the zero homomorphism factors through the
scalars. -/
theorem mapTensorPower_zero {g g' : Type u} [LieRing g] [LieAlgebra k g] [LieRing g']
    [LieAlgebra k g'] (n : ℕ) (a : ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) :
    UniversalEnvelopingAlgebra.mapTensorPower k (0 : g →ₗ⁅k⁆ g') n a =
      algebraMap k (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g')
        (UniversalEnvelopingAlgebra.tensorChar n (fun _ => (0 : g →ₗ[k] k)) (fun _ _ _ => rfl)
          a) := by
  have h : (Algebra.ofId k (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g')).comp
      (UniversalEnvelopingAlgebra.tensorChar n (fun _ => (0 : g →ₗ[k] k))
        (fun _ _ _ => rfl)) =
      UniversalEnvelopingAlgebra.mapTensorPower k (0 : g →ₗ⁅k⁆ g') n := by
    unfold UniversalEnvelopingAlgebra.mapTensorPower
    refine PiTensorProduct.liftCommute_unique (R := k) (ι := Fin n)
      (A := fun _ => UniversalEnvelopingAlgebra k g) _ _ _ fun i => ?_
    refine UniversalEnvelopingAlgebra.hom_ext (R := k) (L := g) ?_
    ext x
    simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply]
    rw [← UniversalEnvelopingAlgebra.legι_apply, UniversalEnvelopingAlgebra.tensorChar_legι,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    simp [-PiTensorProduct.singleAlgHom_apply]
  rw [← h]
  rfl

/-- The value of a natural formula at `t = 0` is a series with coefficients in `k`, the same
for all Lie algebras. -/
theorem NaturalFormula.exists_value_zero_eq (Ψ : NaturalFormula k n) :
    ∃ c : PowerSeries k, ∀ (g : Type u) [LieRing g] [LieAlgebra k g],
      Ψ.value g 0 = PowerSeries.map
        (algebraMap k (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) c := by
  refine ⟨PowerSeries.map (UniversalEnvelopingAlgebra.tensorChar n
    (fun _ => (0 : k →ₗ[k] k)) (fun _ _ _ => rfl)).toRingHom (Ψ.value k 0), fun g _ _ => ?_⟩
  have h := Ψ.natural (0 : k →ₗ⁅k⁆ g) 0
  rw [map_zero] at h
  rw [h]
  ext m
  simp only [PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact mapTensorPower_zero n _

end Consequences

section Expression

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The homomorphism of tensor powers induced by the identity is the identity. -/
theorem mapTensorPower_id {g : Type u} [LieRing g] [LieAlgebra k g] (n : ℕ) :
    UniversalEnvelopingAlgebra.mapTensorPower k (LieHom.id : g →ₗ⁅k⁆ g) n =
      AlgHom.id k (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) := by
  refine PiTensorProduct.algHom_ext fun i => ?_
  refine UniversalEnvelopingAlgebra.hom_ext (R := k) (L := g) ?_
  ext x
  simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply]
  rw [UniversalEnvelopingAlgebra.mapTensorPower_single, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- The expression of a natural formula is its value at the free Lie algebra on the symbols
`x i`, `y i` and the sum of the `x i ⊗ y i`. -/
theorem NaturalFormula.expr_eq_value (Ψ : NaturalFormula k n) (r : ℕ) :
    Ψ.expr r = Ψ.value (FreeLieAlgebra k (Fin r ⊕ Fin r))
      (∑ i, FreeLieAlgebra.of k (Sum.inl i) ⊗ₜ[k] FreeLieAlgebra.of k (Sum.inr i)) := by
  have hid : FreeLieAlgebra.lift k (Sum.elim
      (fun i : Fin r => FreeLieAlgebra.of k (Sum.inl i : Fin r ⊕ Fin r))
      (fun i : Fin r => FreeLieAlgebra.of k (Sum.inr i : Fin r ⊕ Fin r))) = LieHom.id := by
    refine FreeLieAlgebra.hom_ext fun x => ?_
    rcases x with i | i <;> simp [FreeLieAlgebra.lift_of_apply]
  rw [Ψ.value_eq, hid, mapTensorPower_id]
  ext m
  simp

/-- A natural formula is determined by its expression: two natural formulas with the same
expressions have the same values. -/
theorem NaturalFormula.ext_expr {Ψ Ψ' : NaturalFormula k n}
    (h : ∀ r, Ψ.expr r = Ψ'.expr r) : Ψ = Ψ' := by
  obtain ⟨e, v, hv⟩ := Ψ
  obtain ⟨e', v', hv'⟩ := Ψ'
  obtain rfl : e = e' := funext h
  have : @v = @v' := by
    funext g _ _ t
    obtain ⟨r, a, b, rfl⟩ := exists_eq_sum_tmul t
    rw [hv, hv']
  subst this
  rfl

/-- The expression of `t_{ij}` is the sum of the products of `x l` placed in the factor `i` and
`y l` placed in the factor `j`; for `i = j` this is the sum of the `x l y l` in one factor. -/
theorem NaturalFormula.expr_eq_of_value_eq_legPair (Ψ : NaturalFormula k n) (i j : Fin n)
    (h : ∀ (g : Type u) [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g),
      Ψ.value g t = PowerSeries.C (UniversalEnvelopingAlgebra.legPair k g n i j t)) (r : ℕ) :
    Ψ.expr r = PowerSeries.C (∑ l : Fin r,
      UniversalEnvelopingAlgebra.legι k (FreeLieAlgebra k (Fin r ⊕ Fin r)) n i
          (FreeLieAlgebra.of k (Sum.inl l)) *
        UniversalEnvelopingAlgebra.legι k (FreeLieAlgebra k (Fin r ⊕ Fin r)) n j
          (FreeLieAlgebra.of k (Sum.inr l))) := by
  rw [NaturalFormula.expr_eq_value, h, map_sum]
  simp [UniversalEnvelopingAlgebra.legPair]

/-- The symbol `x 0` placed in the factor of the first tensor power is not the expression, for
tensors with one term, of a natural formula: the tensor `1 ⊗ 1` of the abelian Lie algebra of
rational numbers is also `2 ⊗ (1 / 2)`, and the two ways of writing it would give the values
`1` and `2`. -/
theorem NaturalFormula.not_exists_expr_one_eq_legι :
    ¬ ∃ Ψ : NaturalFormula ℚ 1, Ψ.expr 1 = PowerSeries.C
      (UniversalEnvelopingAlgebra.legι ℚ (FreeLieAlgebra ℚ (Fin 1 ⊕ Fin 1)) 1 0
        (FreeLieAlgebra.of ℚ (Sum.inl 0))) := by
  rintro ⟨Ψ, hΨ⟩
  have h1 := Ψ.value_eq ℚ 1 (fun _ => 1) (fun _ => 1)
  have h2 := Ψ.value_eq ℚ 1 (fun _ => 2) (fun _ => 1 / 2)
  have ht : (2 : ℚ) ⊗ₜ[ℚ] (1 / 2 : ℚ) = (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) := by
    have h := TensorProduct.smul_tmul (R := ℚ) (R' := ℚ) (2 : ℚ) (1 : ℚ) (1 / 2 : ℚ)
    simpa using h
  simp only [Finset.univ_unique, Finset.sum_singleton, hΨ, PowerSeries.map_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mapTensorPower_legι,
    FreeLieAlgebra.lift_of_apply, Sum.elim_inl] at h1 h2
  rw [ht, h1] at h2
  have h3 := congrArg (fun p => UniversalEnvelopingAlgebra.tensorChar 1
    (fun _ => (LinearMap.id : ℚ →ₗ[ℚ] ℚ))
    (fun _ x y => by rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self, map_zero])
    (PowerSeries.coeff 0 p)) h2
  simp [UniversalEnvelopingAlgebra.tensorChar_legι] at h3

end Expression

section NonExample

open Classical in
/-- The family of series that is `1` on the abelian Lie algebras and `0` on the others is not
a natural formula: the zero homomorphism from `𝔤𝔩₂` to the abelian Lie algebra `ℚ` does not
carry `0` to `1`. -/
theorem NaturalFormula.not_exists_value_eq_ite (n : ℕ) :
    ¬ ∃ Ψ : NaturalFormula ℚ n, ∀ (g : Type) [LieRing g] [LieAlgebra ℚ g] (t : g ⊗[ℚ] g),
      Ψ.value g t = if ∀ x y : g, ⁅x, y⁆ = 0 then 1 else 0 := by
  rintro ⟨Ψ, hΨ⟩
  have h := Ψ.natural (0 : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ ℚ) 0
  rw [map_zero, hΨ, hΨ, if_pos (fun x y : ℚ => by rw [Ring.lie_def, mul_comm, sub_self]),
    if_neg, map_zero] at h
  · have h2 := congrArg (fun p => UniversalEnvelopingAlgebra.tensorChar n
      (fun _ => (0 : ℚ →ₗ[ℚ] ℚ)) (fun _ _ _ => rfl) (PowerSeries.coeff 0 p)) h
    simp at h2
  · intro hab
    have h3 := hab (Matrix.single 0 1 1) (Matrix.single 1 0 1)
    rw [Ring.lie_def] at h3
    have h4 := congrFun (congrFun h3 0) 0
    simp at h4

end NonExample

section Associators

open UniversalEnvelopingAlgebra

/-- The Knizhnik–Zamolodchikov associator `Φ_KZ(ℏ t₁₂, ℏ t₂₃)` of the complex Lie algebras with a
two-tensor `t` is a natural formula. -/
theorem NaturalFormula.exists_value_eq_kzAssociator :
    ∃ Ψ : NaturalFormula ℂ 3, ∀ (g : Type) [LieRing g] [LieAlgebra ℂ g] (t : g ⊗[ℂ] g),
      Ψ.value g t = kzAssociator g t :=
  ⟨NaturalFormula.ofNatural (fun g _ _ t => kzSeries ℂ g t)
    (fun f t => (map_kzSeries ℂ f t).symm), fun _ _ _ _ => rfl⟩

/-- Over a commutative `ℚ`-algebra `k` there is a natural formula whose value at every Lie
algebra over `k` with a symmetric invariant tensor `t` is a Drinfeld associator of `(g, t)`. -/
theorem NaturalFormula.exists_forall_isDrinfeldAssociator_value (k : Type u) [CommRing k]
    [Algebra ℚ k] :
    ∃ Ψ : NaturalFormula k 3, ∀ (g : Type u) [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g),
      IsSymmInvariantTensor k t → IsDrinfeldAssociator k g t (Ψ.value g t) :=
  ⟨NaturalFormula.ofNatural (fun g _ _ t => ratAssociator k g t)
    (fun f t => (map_ratAssociator k f t).symm),
    fun g _ _ t ht => (isAlgAssociator_ratAssociator k g ht).isDrinfeldAssociator ht
      (coeff_one_ratAssociator k g t) (coeff_two_ratAssociator k g t)⟩

/-- The twist of a natural formula `Ψ` for elements of `U(g)^{⊗ 3}[[ℏ]]` by a natural formula
`Ξ` for elements of `U(g)^{⊗ 2}[[ℏ]]` with invertible values is a natural formula. -/
theorem NaturalFormula.exists_value_eq_twistedAssociator {k : Type u} [CommRing k]
    (Ξ : NaturalFormula k 2)
    (hΞ : ∀ (g : Type u) [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g), IsUnit (Ξ.value g t))
    (Ψ : NaturalFormula k 3) :
    ∃ Ψ' : NaturalFormula k 3, ∀ (g : Type u) [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g),
      Ψ'.value g t =
        UniversalEnvelopingAlgebra.twistedAssociator k g (hΞ g t).unit⁻¹ (Ψ.value g t) :=
  ⟨NaturalFormula.ofNatural
    (fun g _ _ t => UniversalEnvelopingAlgebra.twistedAssociator k g (hΞ g t).unit⁻¹ (Ψ.value g t))
    (fun {g g'} _ _ _ _ f t => by
      rw [map_mapTensorPower_twistedAssociator f (F := (hΞ g t).unit)
        (F' := (hΞ g' (TensorProduct.map (f : g →ₗ[k] g') (f : g →ₗ[k] g') t)).unit)
        (by rw [IsUnit.unit_spec, IsUnit.unit_spec, Ξ.natural]), Ψ.natural]),
    fun _ _ _ _ => rfl⟩

end Associators

section Universal

/-- The element `t_{ij}` of the leg notation is a universal formula. -/
theorem UniversalFormula.exists_value_eq_legPair (k : Type u) [CommRing k] [Algebra ℚ k] (n : ℕ)
    (i j : Fin n) :
    ∃ Ψ : UniversalFormula k n, ∀ (g : Type u) [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g),
      Ψ.value g t = PowerSeries.C (UniversalEnvelopingAlgebra.legPair k g n i j t) := by
  obtain ⟨Ψ, hΨ⟩ := NaturalFormula.exists_value_eq_legPair k n i j
  obtain ⟨Ψ', h⟩ := FormulaDegree.exists_universalFormula Ψ fun m =>
    ⟨2, fun r => FormulaDegree.mem_below_iff.2 (by
      rw [Ψ.expr_eq_of_value_eq_legPair i j hΨ, PowerSeries.coeff_C]
      split_ifs
      · rw [pow_two]
        exact Submodule.sum_mem _ fun l _ =>
          Submodule.mul_mem_mul (legι_of_mem_symbolSpan i _) (legι_of_mem_symbolSpan j _)
      · exact zero_mem _)⟩
  exact ⟨Ψ', fun g _ _ t => (h g t).trans (hΨ g t)⟩

/-- Over a commutative `ℚ`-algebra `k` there is a universal formula whose value at every Lie algebra
over `k` with a symmetric invariant tensor `t` is a Drinfeld associator of `(g, t)`. -/
theorem UniversalFormula.exists_forall_isDrinfeldAssociator_value (k : Type u) [CommRing k]
    [Algebra ℚ k] :
    ∃ Ψ : UniversalFormula k 3, ∀ (g : Type u) [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g),
      IsSymmInvariantTensor k t → IsDrinfeldAssociator k g t (Ψ.value g t) := by
  obtain ⟨Ψ, hΨ⟩ := FormulaDegree.exists_value_eq_ratAssociator k
  refine ⟨Ψ, fun g _ _ t ht => ?_⟩
  rw [hΨ]
  exact (isAlgAssociator_ratAssociator k g ht).isDrinfeldAssociator ht
    (coeff_one_ratAssociator k g t) (coeff_two_ratAssociator k g t)

end Universal

end LieAlgebra
