import Canon.Other.Proofs.Skein.QuantumTorus
import Canon.RingTheory.WeylAlgebra.Quantum

/-!
# The quantum torus and the `q`-torus algebra in one variable

The skew Laurent algebra `Canon.QuantumTorus` is the `q`-torus algebra with one pair of
generators, and the two actions on two-sided sequences agree.

## Main result

* `Published3.Links.quantumTorus_act`
-/

noncomputable section

namespace Published3.Links

open Canon.QuantumTorus QWeylAlgebra

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The images in the quantum torus of the four letters of the `q`-torus algebra. -/
private def torusLetter : (Unit ⊕ Unit) ⊕ (Unit ⊕ Unit) → Canon.QuantumTorus R q
  | .inl (.inl _) => M q
  | .inl (.inr _) => L q
  | .inr (.inl _) => ((M q)⁻¹ : (Canon.QuantumTorus R q)ˣ)
  | .inr (.inr _) => ((L q)⁻¹ : (Canon.QuantumTorus R q)ˣ)

/-- The letters of the `q`-Weyl algebra satisfy its relations in the quantum torus. -/
private theorem torusLetter_weyl {a b : FreeAlgebra R (Unit ⊕ Unit)}
    (h : QWeylAlgebra.Rel R q Unit a b) :
    FreeAlgebra.lift R (fun g => torusLetter q (.inl g)) a =
      FreeAlgebra.lift R (fun g => torusLetter q (.inl g)) b := by
  induction h with
  | QQ i j => rfl
  | EE i j => rfl
  | QE i j h => exact absurd (Subsingleton.elim i j) h
  | EQ i =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, torusLetter, L_mul_M, AlgHom.commutes,
      Algebra.smul_def]

/-- The homomorphism from the `q`-torus algebra to the quantum torus. -/
private def toQuantumTorus : QTorusAlgebra R q Unit →ₐ[R] Canon.QuantumTorus R q :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (torusLetter q), fun x y h => by
    obtain ⟨a, b, h, rfl, rfl⟩ | ⟨g, rfl, rfl⟩ | ⟨g, rfl, rfl⟩ := h
    · have e : (FreeAlgebra.lift R (torusLetter q)).comp
          (FreeAlgebra.lift R (FreeAlgebra.ι R ∘ Sum.inl)) =
          FreeAlgebra.lift R fun g => torusLetter q (.inl g) :=
        FreeAlgebra.hom_ext (funext fun g => by simp)
      exact (DFunLike.congr_fun e a).trans
        ((torusLetter_weyl q h).trans (DFunLike.congr_fun e b).symm)
    · rcases g with g | g <;> simp [torusLetter]
    · rcases g with g | g <;> simp [torusLetter]⟩

/-- Powers of two elements of a group that commute up to a central factor. -/
private theorem zpow_mul_zpow_of_central {G : Type*} [Group G] {e x z : G}
    (hz : ∀ g, Commute z g) (h : e * x = z * (x * e)) (a b : ℤ) :
    e ^ b * x ^ a = z ^ (a * b) * (x ^ a * e ^ b) := by
  have h1 : SemiconjBy e x (z * x) := h.trans (mul_assoc _ _ _).symm
  have h2 : e * x ^ a = z ^ a * x ^ a * e := by
    rw [← (hz x).mul_zpow a]
    exact h1.zpow_right a
  have h3 : SemiconjBy (x ^ a) e (z ^ (-a) * e) := by
    rw [SemiconjBy, mul_assoc, h2, ← mul_assoc, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero,
      one_mul]
  have h4 : x ^ a * e ^ b = z ^ (-(a * b)) * e ^ b * x ^ a := by
    rw [← neg_mul, zpow_mul, ← ((hz e).zpow_left (-a)).mul_zpow b]
    exact h3.zpow_right b
  rw [h4, ← mul_assoc, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]

/-- The first invertible generator of the `q`-torus algebra. -/
private def genQ : (QTorusAlgebra R q Unit)ˣ where
  val := RingQuot.mkAlgHom R (QTorusAlgebra.Rel R q Unit) (FreeAlgebra.ι R (.inl (.inl ())))
  inv := RingQuot.mkAlgHom R (QTorusAlgebra.Rel R q Unit) (FreeAlgebra.ι R (.inr (.inl ())))
  val_inv := by
    rw [← map_mul, RingQuot.mkAlgHom_rel R (QTorusAlgebra.Rel.inv_right (.inl ())), map_one]
  inv_val := by
    rw [← map_mul, RingQuot.mkAlgHom_rel R (QTorusAlgebra.Rel.inv_left (.inl ())), map_one]

/-- The second invertible generator of the `q`-torus algebra. -/
private def genE : (QTorusAlgebra R q Unit)ˣ where
  val := RingQuot.mkAlgHom R (QTorusAlgebra.Rel R q Unit) (FreeAlgebra.ι R (.inl (.inr ())))
  inv := RingQuot.mkAlgHom R (QTorusAlgebra.Rel R q Unit) (FreeAlgebra.ι R (.inr (.inr ())))
  val_inv := by
    rw [← map_mul, RingQuot.mkAlgHom_rel R (QTorusAlgebra.Rel.inv_right (.inr ())), map_one]
  inv_val := by
    rw [← map_mul, RingQuot.mkAlgHom_rel R (QTorusAlgebra.Rel.inv_left (.inr ())), map_one]

private theorem toQTorus_Q : toQTorus (Q () : QWeylAlgebra R q Unit) = genQ q :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (by simp [genQ])

private theorem toQTorus_E : toQTorus (E () : QWeylAlgebra R q Unit) = genE q :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (by simp [genE])

/-- The commutation rule of the generators, in the group of units. -/
private theorem genE_mul_genQ :
    genE q * genQ q = Units.map (algebraMap R (QTorusAlgebra R q Unit)).toMonoidHom q *
      (genQ q * genE q) := by
  have h := RingQuot.mkAlgHom_rel R (QTorusAlgebra.Rel.weyl (QWeylAlgebra.Rel.EQ (q := q) ()))
  refine Units.ext ?_
  simpa [genE, genQ] using h

/-- The commutation rule of the powers of the generators. -/
private theorem genE_zpow_mul (a b : ℤ) :
    ((genE q ^ b : (QTorusAlgebra R q Unit)ˣ) : QTorusAlgebra R q Unit) * (genQ q ^ a : (_)ˣ) =
      ((q ^ (a * b) : Rˣ) : R) • (((genQ q ^ a : (QTorusAlgebra R q Unit)ˣ) :
        QTorusAlgebra R q Unit) * (genE q ^ b : (_)ˣ)) := by
  have h := congrArg Units.val (zpow_mul_zpow_of_central (fun g => Units.ext
    (Algebra.commutes (q : R) (g : QTorusAlgebra R q Unit))) (genE_mul_genQ q) a b)
  rw [← map_zpow] at h
  simpa [Algebra.smul_def, -map_zpow] using h

/-- The linear map from the quantum torus that matches the monomials. -/
private def ofQuantumTorus : Canon.QuantumTorus R q →ₗ[R] QTorusAlgebra R q Unit :=
  (monomialBasis q).constr R fun p =>
    ((genQ q ^ p.1 * genE q ^ p.2 : (_)ˣ) : QTorusAlgebra R q Unit)

private theorem ofQuantumTorus_monomial (a b : ℤ) :
    ofQuantumTorus q (monomial q a b) =
      ((genQ q ^ a * genE q ^ b : (_)ˣ) : QTorusAlgebra R q Unit) := by
  rw [← monomialBasis_apply, ofQuantumTorus, Module.Basis.constr_basis]


/-- The monomials of the quantum torus are the products of powers of the generators. -/
private theorem zpow_mul_zpow (a b : ℤ) :
    ((M q ^ a * L q ^ b : (Canon.QuantumTorus R q)ˣ) : Canon.QuantumTorus R q) =
      monomial q a b := by
  have hM : ∀ a : ℤ, ((M q ^ a : (Canon.QuantumTorus R q)ˣ) : Canon.QuantumTorus R q) =
      monomial q a 0 := fun a => by
    induction a using Int.induction_on with
    | zero => simp [monomial_zero_zero]
    | succ k hk => rw [zpow_add_one, Units.val_mul, hk]; simp [M, monomial_mul_monomial]
    | pred k hk =>
      rw [zpow_sub_one, Units.val_mul, hk]
      simp [M, monomial_mul_monomial, sub_eq_add_neg]
  have hL : ∀ b : ℤ, ((L q ^ b : (Canon.QuantumTorus R q)ˣ) : Canon.QuantumTorus R q) =
      monomial q 0 b := fun b => by
    induction b using Int.induction_on with
    | zero => simp [monomial_zero_zero]
    | succ k hk => rw [zpow_add_one, Units.val_mul, hk]; simp [L, monomial_mul_monomial]
    | pred k hk =>
      rw [zpow_sub_one, Units.val_mul, hk]
      simp [L, monomial_mul_monomial, sub_eq_add_neg]
  rw [Units.val_mul, hM, hL, monomial_mul_monomial]
  simp

private theorem map_genQ : Units.map (toQuantumTorus q).toMonoidHom (genQ q) = M q :=
  Units.ext (by simp [toQuantumTorus, genQ, torusLetter])

private theorem map_genE : Units.map (toQuantumTorus q).toMonoidHom (genE q) = L q :=
  Units.ext (by simp [toQuantumTorus, genE, torusLetter])

private theorem toQuantumTorus_ofQuantumTorus (x : Canon.QuantumTorus R q) :
    toQuantumTorus q (ofQuantumTorus q x) = x := by
  have h : (toQuantumTorus q).toLinearMap ∘ₗ ofQuantumTorus q = LinearMap.id := by
    refine (monomialBasis q).ext fun ⟨a, b⟩ => ?_
    rw [monomialBasis_apply, LinearMap.comp_apply, ofQuantumTorus_monomial]
    change ((Units.map (toQuantumTorus q).toMonoidHom (genQ q ^ a * genE q ^ b) : (_)ˣ) :
      Canon.QuantumTorus R q) = _
    rw [map_mul, map_zpow, map_zpow, map_genQ, map_genE, zpow_mul_zpow]
    rfl
  exact LinearMap.congr_fun h x

/-- Multiplication by a monomial of the generators keeps the span of the monomials. -/
private theorem zpow_mul_mem (c d : ℤ) (y : Canon.QuantumTorus R q) :
    ((genQ q ^ c * genE q ^ d : (_)ˣ) : QTorusAlgebra R q Unit) * ofQuantumTorus q y ∈
      LinearMap.range (ofQuantumTorus q) := by
  have h : ⊤ ≤ (LinearMap.range (ofQuantumTorus q)).comap (LinearMap.mulLeft R
      ((genQ q ^ c * genE q ^ d : (_)ˣ) : QTorusAlgebra R q Unit) ∘ₗ ofQuantumTorus q) := by
    rw [← (monomialBasis q).span_eq, Submodule.span_le]
    rintro _ ⟨⟨a, b⟩, rfl⟩
    refine ⟨((q ^ (a * d) : Rˣ) : R) • monomial q (c + a) (d + b), ?_⟩
    rw [map_smul, ofQuantumTorus_monomial, monomialBasis_apply, LinearMap.comp_apply,
      ofQuantumTorus_monomial, LinearMap.mulLeft_apply]
    simp only [Units.val_mul, zpow_add, mul_assoc]
    rw [← mul_assoc ((genE q ^ d : (_)ˣ) : QTorusAlgebra R q Unit), genE_zpow_mul]
    simp [mul_assoc]
  exact h (Submodule.mem_top : y ∈ ⊤)

private theorem ofQuantumTorus_surjective : Function.Surjective (ofQuantumTorus q) := by
  have h : ∀ (a : FreeAlgebra R ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit))) (y : Canon.QuantumTorus R q),
      RingQuot.mkAlgHom R (QTorusAlgebra.Rel R q Unit) a * ofQuantumTorus q y ∈
        LinearMap.range (ofQuantumTorus q) := fun a => by
    induction a using FreeAlgebra.induction with
    | grade0 r =>
      intro y
      exact ⟨r • y, by rw [map_smul, AlgHom.commutes, Algebra.smul_def]⟩
    | grade1 g =>
      intro y
      obtain (⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩) := g
      · simpa [genQ] using zpow_mul_mem q 1 0 y
      · simpa [genE] using zpow_mul_mem q 0 1 y
      · simpa [genQ] using zpow_mul_mem q (-1) 0 y
      · simpa [genE] using zpow_mul_mem q 0 (-1) y
    | mul a b ha hb =>
      intro y
      obtain ⟨z, hz⟩ := hb y
      rw [map_mul, mul_assoc, ← hz]
      exact ha z
    | add a b ha hb =>
      intro y
      rw [map_add, add_mul]
      exact add_mem (ha y) (hb y)
  intro x
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R _ x
  have h1 : ofQuantumTorus q (monomial q 0 0) = 1 := by simp [ofQuantumTorus_monomial]
  simpa [h1] using h a (monomial q 0 0)

/-- The `q`-torus algebra in one variable is the quantum torus. -/
private def torusEquiv : QTorusAlgebra R q Unit ≃ₐ[R] Canon.QuantumTorus R q :=
  AlgEquiv.ofBijective (toQuantumTorus q) ⟨fun x y h => by
    obtain ⟨x, rfl⟩ := ofQuantumTorus_surjective q x
    obtain ⟨y, rfl⟩ := ofQuantumTorus_surjective q y
    rw [toQuantumTorus_ofQuantumTorus, toQuantumTorus_ofQuantumTorus] at h
    rw [h], fun x => ⟨_, toQuantumTorus_ofQuantumTorus q x⟩⟩

/-- **The actions of the quantum torus on two-sided sequences agree.** The `q`-torus algebra with
one pair of generators is the quantum torus, the generator `Q` matching `M` and `E` matching `L`,
and an element acts on a function of one integer variable as its image acts on the sequence. -/
theorem quantumTorus_act (V : Type*) [AddCommGroup V] [Module R V] :
    ∃ Φ : QTorusAlgebra R q Unit ≃ₐ[R] Canon.QuantumTorus R q,
      Φ (toQTorus (Q ())) = M q ∧ Φ (toQTorus (E ())) = L q ∧
        ∀ (x : QTorusAlgebra R q Unit) (f : ℤ → V) (n : ℤ),
          Canon.QuantumTorus.act q (Φ x) f n =
            QTorusAlgebra.act V x (fun m => f (m ())) fun _ => n := by
  refine ⟨torusEquiv q, ?_, ?_, fun x => ?_⟩
  · rw [toQTorus_Q]
    exact congrArg Units.val (map_genQ q)
  · rw [toQTorus_E]
    exact congrArg Units.val (map_genE q)
  · obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R _ x
    have hT : torusEquiv q (RingQuot.mkAlgHom R (QTorusAlgebra.Rel R q Unit) a) =
        FreeAlgebra.lift R (torusLetter q) a := RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _
    have hA : QTorusAlgebra.act V (RingQuot.mkAlgHom R (QTorusAlgebra.Rel R q Unit) a) =
        FreeAlgebra.lift R (QTorusAlgebra.ops V) a := RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _
    rw [hT, hA]
    clear hT hA
    induction a using FreeAlgebra.induction with
    | grade0 r =>
      intro f n
      have h : algebraMap R (Canon.QuantumTorus R q) r = term q (LaurentPolynomial.C r) 0 := rfl
      rw [AlgHom.commutes, AlgHom.commutes, h, act_term]
      simp [Module.algebraMap_end_apply]
    | grade1 g =>
      intro f n
      obtain (⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩) := g <;>
        simp [torusLetter, QTorusAlgebra.ops, M, L, act_monomial, QWeylAlgebra.ops, sub_eq_add_neg]
    | mul a b ha hb =>
      intro f n
      have hb' : (fun m : Unit → ℤ =>
          Canon.QuantumTorus.act q (FreeAlgebra.lift R (torusLetter q) b) f (m ())) =
          FreeAlgebra.lift R (QTorusAlgebra.ops V) b fun m => f (m ()) :=
        funext fun m => hb f (m ())
      simp only [map_mul, Module.End.mul_apply]
      rw [ha, hb']
    | add a b ha hb =>
      intro f n
      simp only [map_add, LinearMap.add_apply, Pi.add_apply, ha, hb]

end Published3.Links
