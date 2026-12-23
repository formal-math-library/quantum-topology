import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.Ideal

/-!
# Cyclotomic quotients

The quotient `CyclotomicAlgebra P n a` of the diagrams on `n` strands by the cyclotomic ideal,
its map to the quotient on one strand more, and the projection `unmixedPart` to the polynomials
over it in the last dot, which kills `killed`.
-/

noncomputable section

namespace Canon.KLR

universe u v

open scoped Classical

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type v}

namespace SizeAlgebra

section ring

variable [CommRing k] {P : KLRParameters D k} {n : ℕ} {a : I → Polynomial k}

variable (P n a) in
/-- The cyclotomic quotient of the diagrams on `n` strands. -/
abbrev CyclotomicAlgebra : Type (max u v) := SizeAlgebra P n ⧸ cyclotomicIdeal P n a

variable (P n a) in
/-- The projection to the cyclotomic quotient. -/
def cyclotomicMk : SizeAlgebra P n →ₐ[k] CyclotomicAlgebra P n a :=
  Ideal.Quotient.mkₐ k _

lemma cyclotomicMk_eq_zero {r : SizeAlgebra P n} :
    cyclotomicMk P n a r = 0 ↔ r ∈ cyclotomicIdeal P n a :=
  Ideal.Quotient.eq_zero_iff_mem

lemma cyclotomicMk_surjective : Function.Surjective (cyclotomicMk P n a) :=
  Ideal.Quotient.mkₐ_surjective k _

variable (P n a) in
/-- Adding a strand to the cyclotomic quotient. -/
def addStrandQuot : CyclotomicAlgebra P n a →ₐ[k] CyclotomicAlgebra P (n + 1) a :=
  Ideal.quotientMapₐ _ (addStrand P n) fun _ h => addStrand_mem_cyclotomicIdeal h

@[simp] lemma addStrandQuot_mk (r : SizeAlgebra P n) :
    addStrandQuot P n a (cyclotomicMk P n a r) = cyclotomicMk P (n + 1) a (addStrand P n r) :=
  rfl

variable (P n) in
/-- The idempotent of a weight. -/
def weightIdem (ν : SizeWeight I n) : SizeAlgebra P n := Pi.single ν 1

omit [Fintype I] in
lemma weightIdem_apply (μ ν : SizeWeight I n) :
    weightIdem P n ν μ = if μ = ν then 1 else 0 := by
  rcases eq_or_ne μ ν with rfl | h <;> simp [weightIdem, *]

omit [Fintype I] in
lemma commute_weightIdem (ν : SizeWeight I n) (r : SizeAlgebra P n) :
    Commute (weightIdem P n ν) r := funext fun μ => by
  rcases eq_or_ne μ ν with rfl | h <;> simp [weightIdem, *]

omit [Fintype I] in
lemma weightIdem_mul_self (ν : SizeWeight I n) :
    weightIdem P n ν * weightIdem P n ν = weightIdem P n ν := funext fun μ => by
  rcases eq_or_ne μ ν with rfl | h <;> simp [weightIdem, *]

omit [Fintype I] in
lemma sum_weightIdem [Fintype (SizeWeight I n)] : ∑ ν, weightIdem P n ν = 1 :=
  Finset.univ_sum_single 1

/-- The weight with one more strand. -/
def addWeight (ν : SizeWeight I n) (i : I) : SizeWeight I (n + 1) :=
  ⟨ν.1 + Finsupp.single i 1, by
    have := ν.2
    simp [size] at this ⊢
    omega⟩

/-- The weights on the two sides of a new strand. -/
lemma weightIdem_addWeight_mul_colour (ν : SizeWeight I n) (i : I) :
    weightIdem P (n + 1) (addWeight ν i) * colour P n i =
      addStrand P n (weightIdem P n ν) * colour P n i := by
  funext μ
  rw [Pi.mul_apply, Pi.mul_apply, addStrand_apply]
  rcases isEmpty_or_nonempty {p : Prev μ // p.1.2 = i} with hp | ⟨⟨p, hp⟩⟩
  · have hne : μ ≠ addWeight ν i := fun e => hp.elim ⟨⟨(ν, i), e ▸ rfl⟩, rfl⟩
    rw [weightIdem, Pi.single_eq_of_ne hne, zero_mul, Finset.sum_mul]
    refine (Finset.sum_eq_zero fun q _ => ?_).symm
    rw [← mul_one (weightIdem P n ν q.1.1), map_mul, addColour_one, mul_assoc, ← Pi.mul_apply,
      colour_mul_colour, if_neg fun e => hp.elim ⟨q, e⟩, Pi.zero_apply, mul_zero]
  · rw [Finset.sum_mul, Finset.sum_eq_single p]
    · subst hp
      rw [← mul_one (weightIdem P n ν p.1.1), map_mul, addColour_one, mul_assoc,
        ← Pi.mul_apply (colour P n p.1.2), colour_mul_self]
      rw [weightIdem_apply, weightIdem_apply]
      by_cases h : p.1.1 = ν
      · have : μ = addWeight ν p.1.2 := Subtype.ext (by rw [← h]; exact p.2.symm)
        rw [if_pos h, if_pos this, one_mul, addColour_one, ← Pi.mul_apply,
          colour_mul_self]
      · have : μ ≠ addWeight ν p.1.2 := fun e => h <| Subtype.ext <|
          add_right_cancel (p.2.trans (congrArg Subtype.val e))
        rw [if_neg this, if_neg h, zero_mul, map_zero, zero_mul]
    · intro q _ hq
      rw [← mul_one (weightIdem P n ν q.1.1), map_mul, addColour_one, mul_assoc, ← Pi.mul_apply,
        colour_mul_colour, if_neg fun e => hq (Prev.ext_colour (e.trans hp.symm)), Pi.zero_apply,
        mul_zero]
    · simp

variable (D) in
/-- The degree of the series of a loop of colour `i` around strands of weight `ν`. -/
def loopDegree (a : I → Polynomial k) (i : I) (ν : I →₀ ℕ) : ℤ :=
  (a i).natDegree - ∑ j, (ν j : ℤ) * D.a i j

omit [CommRing k] in
lemma loopDegree_add [CommRing k] (a : I → Polynomial k) (i j : I) (ν : I →₀ ℕ) :
    loopDegree D a i (ν + Finsupp.single j 1) = loopDegree D a i ν - D.a i j := by
  simp only [loopDegree, Finsupp.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib,
    sub_add_eq_sub_sub, sub_right_inj]
  simp [Finsupp.single_apply]

variable (P) in
/-- The leading coefficient of the series of a loop of colour `i` around strands of weight `ν`. -/
def loopLead (i : I) (ν : I →₀ ℕ) : k :=
  ∏ j, (if i = j then -1 else
    MvPolynomial.coeff (Finsupp.single 0 (-D.a i j).toNat) (P.Q i j)) ^ ν j

lemma isUnit_loopLead (i : I) (ν : I →₀ ℕ) : IsUnit (loopLead P i ν) :=
  IsUnit.prod_iff.2 fun j _ => IsUnit.pow _ (by
    split_ifs with h
    · exact isUnit_one.neg
    · exact P.isUnit_coeff h)

end ring

section field

variable [Field k] {P : KLRParameters D k} {n : ℕ} {a : I → Polynomial k}

variable (P n a) in
/-- The unmixed part of a diagram, over the cyclotomic quotient. -/
def unmixedPart : SizeAlgebra P (n + 1) →ₗ[k] I → Polynomial (CyclotomicAlgebra P n a) :=
  LinearMap.pi fun i => (Polynomial.mapAlgHom (cyclotomicMk P n a)).toLinearMap ∘ₗ
    LinearMap.proj i ∘ₗ topProj P n

lemma unmixedPart_apply (y : SizeAlgebra P (n + 1)) (i : I) :
    unmixedPart P n a y i = (topProj P n y i).map (cyclotomicMk P n a).toRingHom := rfl

lemma unmixedPart_addStrand_mul (r : SizeAlgebra P n) (y : SizeAlgebra P (n + 1)) (i : I) :
    unmixedPart P n a (addStrand P n r * y) i =
      Polynomial.C (cyclotomicMk P n a r) * unmixedPart P n a y i := by
  rw [unmixedPart_apply, unmixedPart_apply, topProj_addStrand_mul, Polynomial.map_mul,
    Polynomial.map_C]
  rfl

lemma unmixedPart_mul_addStrand (r : SizeAlgebra P n) (y : SizeAlgebra P (n + 1)) (i : I) :
    unmixedPart P n a (y * addStrand P n r) i =
      unmixedPart P n a y i * Polynomial.C (cyclotomicMk P n a r) := by
  rw [unmixedPart_apply, unmixedPart_apply, topProj_mul_addStrand, Polynomial.map_mul,
    Polynomial.map_C]
  rfl

lemma unmixedPart_eq_zero_of_mem_killed {y : SizeAlgebra P (n + 1)} (hy : y ∈ killed P n a) :
    unmixedPart P n a y = 0 := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r, hr, y, rfl | rfl⟩ := hz <;> funext i
    · rw [unmixedPart_addStrand_mul, cyclotomicMk_eq_zero.2 hr]; simp
    · rw [unmixedPart_mul_addStrand, cyclotomicMk_eq_zero.2 hr]; simp
  | zero => exact map_zero _
  | add x z _ _ hx hz => rw [map_add, hx, hz, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

lemma unmixedPart_eq_of_sub_mem_killed {y z : SizeAlgebra P (n + 1)}
    (h : y - z ∈ killed P n a) : unmixedPart P n a y = unmixedPart P n a z := by
  rw [← sub_eq_zero, ← map_sub]
  exact unmixedPart_eq_zero_of_mem_killed h

end field

end SizeAlgebra

end Canon.KLR

end
