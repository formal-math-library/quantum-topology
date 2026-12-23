import Canon.Lemmas.QuantumGroup.OqSL2.Basic

/-!
# The Hopf algebra structure of `O_q(SL(2))` as algebra maps

The comultiplication and the counit of `QuantumGroup.OqSL2 R q` as algebra maps, and its antipode
as an algebra map to the opposite algebra; their values on the generators, coassociativity, the
counit axioms and the antipode axioms; the link with the structure maps of the classes
`Coalgebra` and `HopfAlgebra`; and the positivity of Kashiwara's basis for the coproduct.
-/

namespace QuantumGroup

open scoped TensorProduct

open MulOpposite

namespace OqSL2

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- The comultiplication of `O_q(SL(2))`: the algebra map `Δ` from `O_q(SL(2))` to its tensor
square with `Δ a = a ⊗ a + b ⊗ c`, `Δ b = a ⊗ b + b ⊗ d`, `Δ c = c ⊗ a + d ⊗ c` and
`Δ d = c ⊗ b + d ⊗ d`. -/
noncomputable def comul : OqSL2 R q →ₐ[R] OqSL2 R q ⊗[R] OqSL2 R q :=
  Presented.comul

/-- The counit of `O_q(SL(2))`: the algebra map `ε` from `O_q(SL(2))` to the ground ring with
`ε a = ε d = 1` and `ε b = ε c = 0`. -/
def counit : OqSL2 R q →ₐ[R] R :=
  Presented.counit

/-- The antipode of `O_q(SL(2))`, as an algebra map `S` to the opposite algebra: `S a = d`,
`S b = -q b`, `S c = -q⁻¹ c` and `S d = a`. -/
def antipode : OqSL2 R q →ₐ[R] (OqSL2 R q)ᵐᵒᵖ :=
  Presented.antipode

/-- The comultiplication of the coalgebra `O_q(SL(2))` is the algebra map `comul`. -/
theorem coalgebra_comul (x : OqSL2 R q) : Coalgebra.comul (R := R) x = comul x :=
  rfl

/-- The counit of the coalgebra `O_q(SL(2))` is the algebra map `counit`. -/
theorem coalgebra_counit (x : OqSL2 R q) : Coalgebra.counit (R := R) x = counit x :=
  rfl

/-- The antipode of the Hopf algebra `O_q(SL(2))` is the map underlying `antipode`. -/
theorem hopfAlgebra_antipode (x : OqSL2 R q) : HopfAlgebra.antipode R x = unop (antipode x) :=
  rfl

/-- The comultiplication of `a`. -/
@[simp]
theorem comul_a : comul (a : OqSL2 R q) = a ⊗ₜ a + b ⊗ₜ c := Presented.comul_a

/-- The comultiplication of `b`. -/
@[simp]
theorem comul_b : comul (b : OqSL2 R q) = a ⊗ₜ b + b ⊗ₜ d := Presented.comul_b

/-- The comultiplication of `c`. -/
@[simp]
theorem comul_c : comul (c : OqSL2 R q) = c ⊗ₜ a + d ⊗ₜ c := Presented.comul_c

/-- The comultiplication of `d`. -/
@[simp]
theorem comul_d : comul (d : OqSL2 R q) = c ⊗ₜ b + d ⊗ₜ d := Presented.comul_d

/-- The counit of `a`. -/
@[simp]
theorem counit_a : counit (a : OqSL2 R q) = 1 := Presented.counit_a

/-- The counit of `b`. -/
@[simp]
theorem counit_b : counit (b : OqSL2 R q) = 0 := Presented.counit_b

/-- The counit of `c`. -/
@[simp]
theorem counit_c : counit (c : OqSL2 R q) = 0 := Presented.counit_c

/-- The counit of `d`. -/
@[simp]
theorem counit_d : counit (d : OqSL2 R q) = 1 := Presented.counit_d

/-- The antipode of `a`. -/
@[simp]
theorem antipode_a : antipode (a : OqSL2 R q) = op d := Presented.antipode_a

/-- The antipode of `b`. -/
@[simp]
theorem antipode_b : antipode (b : OqSL2 R q) = op (-(q • b)) := Presented.antipode_b

/-- The antipode of `c`. -/
@[simp]
theorem antipode_c : antipode (c : OqSL2 R q) = op (-(q⁻¹ • c)) := Presented.antipode_c

/-- The antipode of `d`. -/
@[simp]
theorem antipode_d : antipode (d : OqSL2 R q) = op a := Presented.antipode_d

/-- The comultiplication of `O_q(SL(2))` is coassociative. -/
theorem comul_coassoc :
    (Algebra.TensorProduct.assoc R R R (OqSL2 R q) (OqSL2 R q) (OqSL2 R q)).toAlgHom.comp
      ((Algebra.TensorProduct.map comul (.id R (OqSL2 R q))).comp comul) =
      (Algebra.TensorProduct.map (.id R (OqSL2 R q)) comul).comp comul :=
  Presented.comul_coassoc

/-- The counit of `O_q(SL(2))` is a left counit for the comultiplication. -/
theorem counit_rTensor :
    (Algebra.TensorProduct.map counit (.id R (OqSL2 R q))).comp comul =
      (Algebra.TensorProduct.lid R (OqSL2 R q)).symm :=
  Presented.counit_rTensor

/-- The counit of `O_q(SL(2))` is a right counit for the comultiplication. -/
theorem counit_lTensor :
    (Algebra.TensorProduct.map (.id R (OqSL2 R q)) counit).comp comul =
      (Algebra.TensorProduct.rid R R (OqSL2 R q)).symm :=
  Presented.counit_lTensor

/-- The antipode of `O_q(SL(2))` satisfies `∑ S x₁ * x₂ = ε x`. -/
theorem mul_antipode_rTensor_comul (x : OqSL2 R q) :
    LinearMap.mul' R (OqSL2 R q) ((unopLinearMap antipode).rTensor (OqSL2 R q) (comul x)) =
      algebraMap R (OqSL2 R q) (counit x) :=
  Presented.mul_antipode_rTensor_comul x

/-- The antipode of `O_q(SL(2))` satisfies `∑ x₁ * S x₂ = ε x`. -/
theorem mul_antipode_lTensor_comul (x : OqSL2 R q) :
    LinearMap.mul' R (OqSL2 R q) ((unopLinearMap antipode).lTensor (OqSL2 R q) (comul x)) =
      algebraMap R (OqSL2 R q) (counit x) :=
  Presented.mul_antipode_lTensor_comul x

/-! ### Positivity of Kashiwara's basis for the coproduct -/

section positivity

variable (S : Subsemiring R)

/-- The tensor product of two combinations of elements of two sets, with coefficients in a
subsemiring, is a combination of the tensor products of the elements of the two sets with
coefficients in the subsemiring. -/
theorem tmul_mem_span_image2 {A B : Set (OqSL2 R q)} {y z : OqSL2 R q}
    (hy : y ∈ Submodule.span S A) (hz : z ∈ Submodule.span S B) :
    y ⊗ₜ[R] z ∈ Submodule.span S (Set.image2 (fun y z => y ⊗ₜ[R] z) A B) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    induction hz using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span ⟨y, hy, z, hz, rfl⟩
    | zero => rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
    | add z z' _ _ hz hz' => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hz hz'
    | smul s z _ hz =>
      rw [show y ⊗ₜ[R] (s • z) = s • (y ⊗ₜ[R] z) from TensorProduct.tmul_smul (s : R) y z]
      exact Submodule.smul_mem _ s hz
  | zero => rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem _
  | add y y' _ _ hy hy' => rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ hy hy'
  | smul s y _ hy =>
    rw [show (s • y) ⊗ₜ[R] z = s • (y ⊗ₜ[R] z) from (TensorProduct.smul_tmul' (s : R) y z)]
    exact Submodule.smul_mem _ s hy

variable (hq : (q : R) ∈ S) (hq' : ((q⁻¹ : Rˣ) : R) ∈ S)

include hq hq' in
/-- **Positivity of Kashiwara's basis for the coproduct.**  The coproduct of an element of
Kashiwara's basis of `O_q(SL(2))` is a combination of tensor products of two elements of the
basis with coefficients in any subsemiring containing `q` and `q⁻¹`, for instance the Laurent
polynomials in `q` with natural coefficients. -/
theorem comul_mem_span_kashiwaraBasis {x : OqSL2 R q} (hx : x ∈ kashiwaraBasis R q) :
    comul x ∈ Submodule.span S
      (Set.image2 (fun y z => y ⊗ₜ[R] z) (kashiwaraBasis R q) (kashiwaraBasis R q)) := by
  set Q := Submodule.span S
    (Set.image2 (fun y z => y ⊗ₜ[R] z) (kashiwaraBasis R q) (kashiwaraBasis R q)) with hQ
  have hgen := fun z (hz : z ∈ Submodule.span S (kashiwaraBasis R q)) =>
    generator_mul_mem_span_kashiwaraBasis S hq hq' hz
  -- left multiplication by a tensor product of two generators
  have htmul : ∀ g g' : OqSL2 R q,
      (∀ z ∈ Submodule.span S (kashiwaraBasis R q), g * z ∈ Submodule.span S (kashiwaraBasis R q)) →
      (∀ z ∈ Submodule.span S (kashiwaraBasis R q),
        g' * z ∈ Submodule.span S (kashiwaraBasis R q)) →
      ∀ X ∈ Q, (g ⊗ₜ[R] g') * X ∈ Q := by
    intro g g' hg hg' X hX
    induction hX using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨y, hy, z, hz, rfl⟩ := hX
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact tmul_mem_span_image2 S (hg y (Submodule.subset_span hy))
        (hg' z (Submodule.subset_span hz))
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add X Y _ _ hX hY => rw [mul_add]; exact Submodule.add_mem _ hX hY
    | smul s X _ hX =>
      rw [show (g ⊗ₜ[R] g') * s • X = s • ((g ⊗ₜ[R] g') * X) from
        mul_smul_comm (s : R) (g ⊗ₜ[R] g') X]
      exact Submodule.smul_mem _ s hX
  have ha : ∀ z ∈ Submodule.span S (kashiwaraBasis R q),
      a * z ∈ Submodule.span S (kashiwaraBasis R q) := fun z hz => (hgen z hz).1
  have hb : ∀ z ∈ Submodule.span S (kashiwaraBasis R q),
      b * z ∈ Submodule.span S (kashiwaraBasis R q) := fun z hz => (hgen z hz).2.1
  have hc : ∀ z ∈ Submodule.span S (kashiwaraBasis R q),
      c * z ∈ Submodule.span S (kashiwaraBasis R q) := fun z hz => (hgen z hz).2.2.1
  have hd : ∀ z ∈ Submodule.span S (kashiwaraBasis R q),
      d * z ∈ Submodule.span S (kashiwaraBasis R q) := fun z hz => (hgen z hz).2.2.2
  have hΔa : ∀ X ∈ Q, comul (a : OqSL2 R q) * X ∈ Q := fun X hX => by
    rw [comul_a, add_mul]
    exact Submodule.add_mem _ (htmul a a ha ha X hX) (htmul b c hb hc X hX)
  have hΔb : ∀ X ∈ Q, comul (b : OqSL2 R q) * X ∈ Q := fun X hX => by
    rw [comul_b, add_mul]
    exact Submodule.add_mem _ (htmul a b ha hb X hX) (htmul b d hb hd X hX)
  have hΔc : ∀ X ∈ Q, comul (c : OqSL2 R q) * X ∈ Q := fun X hX => by
    rw [comul_c, add_mul]
    exact Submodule.add_mem _ (htmul c a hc ha X hX) (htmul d c hd hc X hX)
  have hΔd : ∀ X ∈ Q, comul (d : OqSL2 R q) * X ∈ Q := fun X hX => by
    rw [comul_d, add_mul]
    exact Submodule.add_mem _ (htmul c b hc hb X hX) (htmul d d hd hd X hX)
  have hpow : ∀ G : OqSL2 R q ⊗[R] OqSL2 R q, (∀ X ∈ Q, G * X ∈ Q) → ∀ (k : ℕ), ∀ X ∈ Q,
      G ^ k * X ∈ Q := by
    intro G hG k
    induction k with
    | zero => intro X hX; simpa using hX
    | succ k ih => intro X hX; rw [pow_succ, mul_assoc]; exact ih _ (hG X hX)
  have h1 : (1 : OqSL2 R q ⊗[R] OqSL2 R q) ∈ Q :=
    Submodule.subset_span ⟨1, Or.inl ⟨0, 0, 0, by simp⟩, 1, Or.inl ⟨0, 0, 0, by simp⟩, rfl⟩
  rcases hx with ⟨l, m, n, rfl⟩ | ⟨l, m, n, -, rfl⟩
  · rw [map_mul, map_mul, map_pow, map_pow, map_pow, mul_assoc,
      ← mul_one (comul (b : OqSL2 R q) ^ n)]
    exact hpow _ hΔc l _ (hpow _ hΔa m _ (hpow _ hΔb n _ h1))
  · rw [map_mul, map_mul, map_pow, map_pow, map_pow, mul_assoc,
      ← mul_one (comul (b : OqSL2 R q) ^ n)]
    exact hpow _ hΔc l _ (hpow _ hΔd m _ (hpow _ hΔb n _ h1))

end positivity

end OqSL2

end QuantumGroup
