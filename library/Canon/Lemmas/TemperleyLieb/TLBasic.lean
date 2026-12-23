/-
Basic calculus in the Temperley–Lieb algebras: products of basis diagrams, the coefficient of
the identity diagram, reflection as an anti-automorphism, adding a strand as an algebra map, and
the absorption of a generator by a diagram that has an arc at the same place.
-/
import Canon.TemperleyLieb.Algebra
import Canon.Lemmas.TemperleyLieb.GeneratorDiagram

namespace TemperleyLiebB

open Sum

namespace TL

universe u

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-- The product of the Temperley–Lieb algebra is composition, with the left factor on top. -/
theorem mul_def (x y : TL k δ n) : x * y = compose δ y x :=
  rfl

/-- The unit of the Temperley–Lieb algebra is the identity diagram. -/
theorem one_def : (1 : TL k δ n) = Finsupp.single (Diagram.id n) 1 :=
  rfl

/-- A basis vector is the combination with coefficient one on its diagram. -/
theorem basis_apply (D : Diagram n n) : basis k δ n D = Finsupp.single D 1 :=
  congrFun Finsupp.coe_basisSingleOne D

/-- The basis vector of the identity diagram is the unit. -/
theorem basis_id : basis k δ n (Diagram.id n) = 1 :=
  basis_apply _

/-- The product of two basis diagrams: the left one is stacked on the right one and each closed
loop gives a factor `δ`. -/
theorem basis_mul_basis (a b : Diagram n n) :
    basis k δ n a * basis k δ n b = δ ^ b.loops a • basis k δ n (b.comp a) := by
  rw [basis_apply, basis_apply, basis_apply]
  show compose δ (Finsupp.single b (1 : k)) (Finsupp.single a 1) =
    δ ^ b.loops a • (Finsupp.single (b.comp a) (1 : k) : Diagram n n →₀ k)
  rw [compose_single_single]
  simp

/-- The coefficient of the identity diagram in a basis vector. -/
theorem eps_basis (D : Diagram n n) :
    eps k δ n (basis k δ n D) = if D = Diagram.id n then 1 else 0 := by
  classical
  rw [eps, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

/-- The coefficient of the identity diagram in the unit is one. -/
theorem eps_one : eps k δ n 1 = 1 := by
  rw [← basis_id, eps_basis, if_pos rfl]

/-- Every element is a combination of basis diagrams: induction principle. -/
theorem induction_on {P : TL k δ n → Prop} (x : TL k δ n) (zero : P 0)
    (basis : ∀ D, P (basis k δ n D)) (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (r : k) x, P x → P (r • x)) : P x := by
  have hx : x ∈ Submodule.span k (Set.range (TL.basis k δ n)) := by
    rw [(TL.basis k δ n).span_eq]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, rfl⟩ := hy
    exact basis D
  | zero => exact zero
  | add y z _ _ hy hz => exact add y z hy hz
  | smul r y _ hy => exact smul r y hy

/-- Reflection of diagrams in a horizontal line, as a linear automorphism of the
Temperley–Lieb algebra. -/
noncomputable def flip : TL k δ n ≃ₗ[k] TL k δ n :=
  LinearEquiv.ofInvolutive (flipLin (k := k) (m := n) (n := n)) flipLin_flipLin

/-- Reflection sends the basis vector of a diagram to that of the reflected diagram. -/
theorem flip_basis (D : Diagram n n) : flip (basis k δ n D) = basis k δ n D.flip := by
  rw [basis_apply, basis_apply]
  exact flipLin_single D 1

/-- Reflecting twice is the identity. -/
theorem flip_flip (x : TL k δ n) : flip (flip x) = x :=
  flipLin_flipLin x

/-- Reflection reverses products. -/
theorem flip_mul (x y : TL k δ n) : flip (x * y) = flip y * flip x :=
  flipLin_compose δ y x

/-- Adding a strand to a basis diagram. -/
theorem addStrand_basis (D : Diagram n n) :
    addStrand k δ n (basis k δ n D) = basis k δ (n + 1) (D.tensor (Diagram.id 1)) := by
  rw [basis_apply, basis_apply]
  show tensorLin (Finsupp.single D (1 : k)) (Finsupp.single (Diagram.id 1) 1) = _
  rw [tensorLin_single_single, mul_one]

/-- Adding a strand preserves the unit. -/
theorem addStrand_one : addStrand k δ n 1 = 1 := by
  rw [← basis_id, addStrand_basis, Diagram.tensor_id, basis_id]

/-- Adding a strand preserves products. -/
theorem addStrand_mul (x y : TL k δ n) :
    addStrand k δ n (x * y) = addStrand k δ n x * addStrand k δ n y := by
  have key : ∀ x y : Diagram n n →₀ k,
      tensorLin (compose δ y x) (Finsupp.single (Diagram.id 1) 1) =
        compose δ (tensorLin y (Finsupp.single (Diagram.id 1) 1))
          (tensorLin x (Finsupp.single (Diagram.id 1) 1)) := by
    intro x y
    rw [compose_tensorLin, compose_id_left]
  exact key x y

/-- Adding a strand on the right, as a homomorphism of algebras. -/
noncomputable def addStrandHom (k : Type u) [CommRing k] (δ : k) (n : ℕ) :
    TL k δ n →ₐ[k] TL k δ (n + 1) :=
  AlgHom.ofLinearMap (addStrand k δ n) addStrand_one addStrand_mul

/-- The algebra map that adds a strand is the linear map `addStrand`. -/
theorem addStrandHom_apply (x : TL k δ n) : addStrandHom k δ n x = addStrand k δ n x :=
  rfl

/-- A generator is the basis vector of its diagram. -/
theorem gen_eq (i : ℕ) (h : i + 1 < n) : gen k δ i h = basis k δ n (Diagram.cupCap i h) :=
  rfl

/-- Reflection fixes the generators. -/
theorem flip_gen (i : ℕ) (h : i + 1 < n) : flip (gen k δ i h) = gen k δ i h := by
  rw [gen_eq, flip_basis, Diagram.flip_cupCap]

/-- Adding a strand sends a generator to the generator at the same place. -/
theorem addStrand_gen (i : ℕ) (h : i + 1 < n) :
    addStrand k δ n (gen k δ i h) = gen k δ i (Nat.lt_succ_of_lt h) := by
  rw [gen_eq, addStrand_basis, Diagram.cupCap_tensor_id, gen_eq]

/-- A diagram with an arc joining the top points `i` and `i + 1` is multiplied by `δ` when the
generator at `i` is put on top of it. -/
theorem gen_mul_basis_of_top_arc (i : ℕ) (h : i + 1 < n) (D : Diagram n n)
    (hD : D.1 (inr ⟨i, Nat.lt_of_succ_lt h⟩) = inr ⟨i + 1, h⟩) :
    gen k δ i h * basis k δ n D = δ • basis k δ n D := by
  rw [gen_eq, basis_mul_basis, Diagram.comp_cupCap_of_top_arc i h D hD,
    Diagram.loops_cupCap_of_top_arc i h D hD, pow_one]

/-- The square of a generator is `δ` times the generator. -/
theorem gen_mul_self (i : ℕ) (h : i + 1 < n) : gen k δ i h * gen k δ i h = δ • gen k δ i h :=
  gen_mul_basis_of_top_arc i h (Diagram.cupCap i h) (cupCapPartner_inr_left i h)

end TL

end TemperleyLiebB
