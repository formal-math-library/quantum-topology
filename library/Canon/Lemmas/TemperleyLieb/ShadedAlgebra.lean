/-
The Temperley–Lieb algebras with two loop values: products of basis diagrams, the relations of
the generators, and the comparison with the algebras with one loop value.
-/
import Canon.TemperleyLieb.Shaded
import Canon.Lemmas.TemperleyLieb.ShadedGenerator
import Canon.Lemmas.TemperleyLieb.GeneratorAlgebra
import Canon.Lemmas.TemperleyLieb.Presentation

/-!
# The Temperley–Lieb algebras with two loop values

* `ShadedTL.basis_mul_basis`: the product of two basis diagrams;
* `ShadedTL.gen_mul_self`, `ShadedTL.gen_mul_gen_mul_gen`, `ShadedTL.gen_mul_gen_comm`: the
  relations of the generators, the square of a generator having the first loop value at even
  places and the second at odd places;
* `ShadedTL.adjoin_gen_eq_top`: the generators generate the algebra;
* `ShadedTL.equivTL`: with one loop value for both kinds of loops the algebra is the
  Temperley–Lieb algebra `TL`.
-/

namespace TemperleyLiebB

open Sum

universe u

namespace ShadedTL

variable {k : Type u} [CommRing k] {δ₁ δ₂ : k} {n : ℕ}

/-- A basis vector is the combination with coefficient one on its diagram. -/
theorem basis_apply (D : Diagram n n) : basis k δ₁ δ₂ n D = Finsupp.single D 1 :=
  congrFun Finsupp.coe_basisSingleOne D

/-- The basis vector of the identity diagram is the unit. -/
theorem basis_id : basis k δ₁ δ₂ n (Diagram.id n) = 1 :=
  basis_apply _

/-- The product of two basis diagrams: the left one is stacked on the right one, and each closed
loop gives a factor `δ₁` or `δ₂`, according to its kind. -/
theorem basis_mul_basis (a b : Diagram n n) :
    basis k δ₁ δ₂ n a * basis k δ₁ δ₂ n b =
      (δ₁ ^ (b.shadedLoops a).1 * δ₂ ^ (b.shadedLoops a).2) • basis k δ₁ δ₂ n (b.comp a) := by
  rw [basis_apply, basis_apply, basis_apply]
  show shadedCompose δ₁ δ₂ (Finsupp.single b (1 : k)) (Finsupp.single a 1) =
    (δ₁ ^ (b.shadedLoops a).1 * δ₂ ^ (b.shadedLoops a).2) •
      (Finsupp.single (b.comp a) (1 : k) : Diagram n n →₀ k)
  rw [shadedCompose_single_single]
  simp

/-- The product of two basis diagrams whose stacking closes no loop. -/
theorem basis_mul_basis_of_loops_eq_zero {a b : Diagram n n} (h : b.loops a = 0) :
    basis k δ₁ δ₂ n a * basis k δ₁ δ₂ n b = basis k δ₁ δ₂ n (b.comp a) := by
  rw [basis_mul_basis, Diagram.shadedLoops_eq_zero h]
  simp

/-- Every element is a combination of basis diagrams: induction principle. -/
theorem induction_on {P : ShadedTL k δ₁ δ₂ n → Prop} (x : ShadedTL k δ₁ δ₂ n) (zero : P 0)
    (basis : ∀ D, P (basis k δ₁ δ₂ n D)) (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (r : k) x, P x → P (r • x)) : P x := by
  have hx : x ∈ Submodule.span k (Set.range (ShadedTL.basis k δ₁ δ₂ n)) := by
    rw [(ShadedTL.basis k δ₁ δ₂ n).span_eq]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨D, rfl⟩ := hy; exact basis D
  | zero => exact zero
  | add y z _ _ hy hz => exact add y z hy hz
  | smul r y _ hy => exact smul r y hy

/-- A generator times a basis diagram with an arc joining the top points `i` and `i + 1`: the
diagram, times `δ₁` when `i` is even and `δ₂` when `i` is odd. -/
theorem gen_mul_basis_of_top_arc (i : ℕ) (h : i + 1 < n) (D : Diagram n n)
    (hD : D.1 (inr ⟨i, Nat.lt_of_succ_lt h⟩) = inr ⟨i + 1, h⟩) :
    gen k δ₁ δ₂ i h * basis k δ₁ δ₂ n D = (if Even i then δ₁ else δ₂) • basis k δ₁ δ₂ n D := by
  rw [gen, basis_mul_basis, Diagram.comp_cupCap_of_top_arc i h D hD,
    Diagram.shadedLoops_cupCap_of_top_arc i h D hD]
  split_ifs <;> simp

/-- The square of a generator: the generator, times `δ₁` at an even place and `δ₂` at an odd
place. -/
theorem gen_mul_self (i : ℕ) (h : i + 1 < n) :
    gen k δ₁ δ₂ i h * gen k δ₁ δ₂ i h = (if Even i then δ₁ else δ₂) • gen k δ₁ δ₂ i h :=
  gen_mul_basis_of_top_arc i h (Diagram.cupCap i h) (cupCapPartner_inr_left i h)

/-- Two neighbouring generators `u`, `v` satisfy `u v u = u`. -/
theorem gen_mul_gen_mul_gen (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n)
    (hij : j = i + 1 ∨ i = j + 1) :
    gen k δ₁ δ₂ i hi * gen k δ₁ δ₂ j hj * gen k δ₁ δ₂ i hi = gen k δ₁ δ₂ i hi := by
  have hu := isPairing_cupCapPartner i hi
  have hv := isPairing_cupCapPartner j hj
  have cu := isCupCapAt_cupCapPartner i hi
  have cv := isCupCapAt_cupCapPartner j hj
  have B : (stack (cupCapPartner i hi) (cupCapPartner j hj)).2 = 0 ∧
      stack (stack (cupCapPartner i hi) (cupCapPartner j hj)).1 (cupCapPartner i hi) =
        (cupCapPartner i hi, 0) := by
    rcases hij with rfl | rfl
    · exact (stack_cupCap_braid_general hv hu cv cu).2
    · exact (stack_cupCap_braid_general hu hv cu cv).1
  obtain ⟨b1, b2⟩ := B
  have e1 : gen k δ₁ δ₂ j hj * gen k δ₁ δ₂ i hi =
      basis k δ₁ δ₂ n ((Diagram.cupCap i hi).comp (Diagram.cupCap j hj)) :=
    basis_mul_basis_of_loops_eq_zero b1
  have h2 : ((Diagram.cupCap i hi).comp (Diagram.cupCap j hj)).loops (Diagram.cupCap i hi) = 0 :=
    congrArg Prod.snd b2
  have h3 : ((Diagram.cupCap i hi).comp (Diagram.cupCap j hj)).comp (Diagram.cupCap i hi) =
      Diagram.cupCap i hi := Diagram.ext (congrArg Prod.fst b2)
  rw [mul_assoc, e1, gen, basis_mul_basis_of_loops_eq_zero h2, h3]

/-- Generators that are not neighbours commute. -/
theorem gen_mul_gen_comm (i j : ℕ) (hj : j + 1 < n) (hij : i + 1 < j) :
    gen k δ₁ δ₂ i (by omega) * gen k δ₁ δ₂ j hj = gen k δ₁ δ₂ j hj * gen k δ₁ δ₂ i (by omega) := by
  have hi : i + 1 < n := by omega
  have h := TL.gen_mul_gen_comm (k := ℤ) (δ := 2) i j hj hij
  rw [TL.gen_eq, TL.gen_eq, TL.basis_mul_basis, TL.basis_mul_basis] at h
  have h' := congrArg (TL.basis ℤ 2 n).repr h
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one] at h'
  rcases (Finsupp.single_eq_single_iff _ _ _ _).mp h' with ⟨hc, hl⟩ | ⟨h0, -⟩
  · have hl' : (Diagram.cupCap j hj).loops (Diagram.cupCap i hi) =
        (Diagram.cupCap i hi).loops (Diagram.cupCap j hj) :=
      Int.pow_right_injective (by norm_num) hl
    rw [gen, gen, basis_mul_basis, basis_mul_basis,
      Diagram.shadedLoops_eq_of_comp_eq hc hl' (add_comm _ _), hc]
  · exact absurd h0 (pow_ne_zero _ (by norm_num))

/-- The generators generate the Temperley–Lieb algebra with two loop values. -/
theorem adjoin_gen_eq_top :
    Algebra.adjoin k {x : ShadedTL k δ₁ δ₂ n | ∃ (i : ℕ) (hi : i + 1 < n), x = gen k δ₁ δ₂ i hi} =
      ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine induction_on x (zero_mem _) (fun D => ?_) (fun x y hx hy => add_mem hx hy)
    (fun r x hx => Subalgebra.smul_mem _ hx r)
  induction D using Diagram.induction_cupCap with
  | hid =>
    rw [basis_id]
    exact one_mem _
  | hstep d i hi ih hloop =>
    have e : gen k δ₁ δ₂ i hi * basis k δ₁ δ₂ n d =
        basis k δ₁ δ₂ n (d.comp (Diagram.cupCap i hi)) :=
      basis_mul_basis_of_loops_eq_zero hloop
    rw [← e]
    exact mul_mem (Algebra.subset_adjoin ⟨i, hi, rfl⟩) ih

variable (k n) in
/-- With one loop value for both kinds of closed loops, the Temperley–Lieb algebra with two loop
values is the Temperley–Lieb algebra: the isomorphism is the identity on combinations of
diagrams. -/
noncomputable def equivTL (δ : k) : ShadedTL k δ δ n ≃ₐ[k] TL k δ n :=
  AlgEquiv.ofLinearEquiv (LinearEquiv.refl k (Diagram n n →₀ k)) rfl
    fun x y => shadedCompose_self δ y x

/-- The comparison isomorphism sends basis diagrams to basis diagrams. -/
theorem equivTL_basis (δ : k) (D : Diagram n n) :
    equivTL k n δ (basis k δ δ n D) = TL.basis k δ n D := by
  rw [basis_apply, TL.basis_apply]
  rfl

/-- The comparison isomorphism sends generators to generators. -/
theorem equivTL_gen (δ : k) (i : ℕ) (h : i + 1 < n) :
    equivTL k n δ (gen k δ δ i h) = TL.gen k δ i h :=
  equivTL_basis δ _

end ShadedTL

end TemperleyLiebB
