/-
Ordered monomials of the quantum Weyl algebra of one arrow between lines.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Hom
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeEntries
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# The ordered monomials of `D_q(1 → 1)`

The products `x ^ a * ∂ ^ b` are a basis of the algebra of one arrow between lines, over any
commutative ring and for any unit `q`.

* `QuantumGroup.QuiverFrobenius.linearIndependent_lineMonomial`, `span_lineMonomial`: the two
  halves.

Route: they span, since their span is stable under left multiplication by `x` and by `∂`; they are
independent, since `x` and `∂` act on the free module on the pairs `(a, b)` as they would on the
monomials.
-/

noncomputable section

open Matrix SourceTargetQuiver Finset
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] (q : kˣ)

/-- The monomial `x ^ a * ∂ ^ b` of `D_q(1 → 1)`. -/
def lineMonomial (p : ℕ × ℕ) : QuantumQuiverAlgebra q oneArrow fun _ => 1 :=
  QuantumQuiverAlgebra.gen q oneArrow (fun _ => 1) (.inl 0) 0 0 ^ p.1 *
    QuantumQuiverAlgebra.gen q oneArrow (fun _ => 1) (.inr 0) 0 0 ^ p.2

/-- A pair of elements with `∂ x = q² x ∂ + q` gives the algebra of an arrow between lines. -/
theorem exists_lineHom {B : Type*} [Ring B] [Algebra k B] {X D : B}
    (h : D * X = (q : k) ^ 2 • (X * D) + (q : k) • 1) :
    ∃ φ : QuantumQuiverAlgebra q oneArrow (fun _ => 1) →ₐ[k] B,
      φ (QuantumQuiverAlgebra.gen q oneArrow (fun _ => 1) (.inl 0) 0 0) = X ∧
        φ (QuantumQuiverAlgebra.gen q oneArrow (fun _ => 1) (.inr 0) 0 0) = D := by
  let G : oneArrow.MatrixFamily (fun _ => 1) B :=
    fun x => Matrix.of fun _ _ => Sum.elim (fun _ => X) (fun _ => D) x
  have hrel : (↑q⁻¹ : k) • (D * X) = (q : k) • (X * D) + 1 := by
    rw [h, smul_add, smul_smul, smul_smul, pow_two, ← mul_assoc, q.inv_mul, one_mul, one_smul]
  have hG : IsQuiverFamily q (Q := oneArrow) (d := fun _ => 1) G := by
    refine ⟨fun e he => absurd he (by simp), fun e _ => ⟨?_, ?_, ?_⟩, fun x y hxy => ?_⟩
    · refine Matrix.ext fun ⟨i, j⟩ ⟨i', j'⟩ => ?_
      simp [Matrix.mul_apply, glRMatrix, G, Fintype.sum_prod_type,
        Fin.eq_zero i, Fin.eq_zero j, Fin.eq_zero i', Fin.eq_zero j']
      rw [mul_assoc, Algebra.commutes, mul_assoc]
    · refine Matrix.ext fun ⟨i, j⟩ ⟨i', j'⟩ => ?_
      simp [Matrix.mul_apply, glRMatrix, G, Fintype.sum_prod_type,
        Fin.eq_zero i, Fin.eq_zero j, Fin.eq_zero i', Fin.eq_zero j']
      rw [mul_assoc, Algebra.commutes, mul_assoc]
    · refine Matrix.ext fun ⟨i, j⟩ ⟨i', j'⟩ => ?_
      simp only [Matrix.mul_apply, Matrix.add_apply, G, Fintype.sum_prod_type, flipMat,
        Fin.eq_zero i, Fin.eq_zero j, Fin.eq_zero i', Fin.eq_zero j', Finset.univ_unique,
        Finset.sum_singleton]
      simpa [glRMatrix, Algebra.algebraMap_eq_smul_one] using! hrel
    · exact absurd hxy (by rcases x with e | e <;> rcases y with f | f <;>
        simp [Fin.eq_zero e, Fin.eq_zero f])
  exact ⟨quiverLift G hG, quiverLift_gen G hG _ _ _, quiverLift_gen G hG _ _ _⟩

/-- Left multiplication by `x` on the free module on the monomials. -/
def lineRaise : Module.End k (ℕ × ℕ →₀ k) :=
  Finsupp.lmapDomain k k fun p => (p.1 + 1, p.2)

/-- Left multiplication by `∂` on the free module on the monomials. -/
def lineDerive : Module.End k (ℕ × ℕ →₀ k) :=
  Finsupp.linearCombination k fun p => Finsupp.single (p.1, p.2 + 1) ((q : k) ^ (2 * p.1)) +
    Finsupp.single (p.1 - 1, p.2) ((q : k) * ∑ s ∈ range p.1, (q : k) ^ (2 * s))

theorem lineRaise_single (a b : ℕ) (r : k) :
    lineRaise (Finsupp.single (a, b) r) = Finsupp.single (a + 1, b) r := by
  simp [lineRaise]

theorem lineDerive_single (a b : ℕ) (r : k) :
    lineDerive q (Finsupp.single (a, b) r) =
      Finsupp.single (a, b + 1) (r * (q : k) ^ (2 * a)) +
        Finsupp.single (a - 1, b) (r * ((q : k) * ∑ s ∈ range a, (q : k) ^ (2 * s))) := by
  simp [lineDerive]

theorem lineDerive_mul_lineRaise :
    lineDerive q * lineRaise =
      (q : k) ^ 2 • (lineRaise * lineDerive q) + (q : k) • (1 : Module.End k (ℕ × ℕ →₀ k)) := by
  refine Finsupp.lhom_ext fun ⟨a, b⟩ r => ?_
  simp only [Module.End.mul_apply, lineRaise_single, lineDerive_single, LinearMap.add_apply,
    LinearMap.smul_apply, Module.End.one_apply, map_add, smul_add, Finsupp.smul_single,
    smul_eq_mul, Nat.add_sub_cancel]
  rcases a with _ | a
  · simp [add_comm, mul_comm, pow_succ]
  · have hg : ∑ s ∈ range (a + 1 + 1), (q : k) ^ (2 * s) =
        (q : k) ^ 2 * ∑ s ∈ range (a + 1), (q : k) ^ (2 * s) + 1 := by
      simp only [pow_mul]
      exact geom_sum_succ
    rw [add_assoc (Finsupp.single _ _), Nat.add_sub_cancel, ← Finsupp.single_add, hg]
    congr 2 <;> ring

/-- **The ordered monomials are independent.** -/
theorem linearIndependent_lineMonomial : LinearIndependent k (lineMonomial q) := by
  obtain ⟨φ, hX, hD⟩ := exists_lineHom q (B := Module.End k (ℕ × ℕ →₀ k))
    (X := lineRaise) (D := lineDerive q) (lineDerive_mul_lineRaise q)
  let ev : QuantumQuiverAlgebra q oneArrow (fun _ => 1) →ₗ[k] (ℕ × ℕ →₀ k) :=
    (LinearMap.applyₗ (Finsupp.single ((0, 0) : ℕ × ℕ) (1 : k))).comp φ.toLinearMap
  refine LinearIndependent.of_comp ev ?_
  have key : ev ∘ lineMonomial q = fun p => Finsupp.single p (1 : k) := by
    funext p
    obtain ⟨a, b⟩ := p
    have hb : ∀ b, (lineDerive q ^ b) (Finsupp.single ((0, 0) : ℕ × ℕ) (1 : k)) =
        Finsupp.single (0, b) 1 := by
      intro b
      induction b with
      | zero => simp
      | succ b ih =>
        rw [pow_succ', Module.End.mul_apply, ih, lineDerive_single]
        simp
    have ha : ∀ a, ((lineRaise (k := k)) ^ a) (Finsupp.single (0, b) 1) =
        Finsupp.single (a, b) (1 : k) := by
      intro a
      induction a with
      | zero => simp
      | succ a ih => rw [pow_succ', Module.End.mul_apply, ih, lineRaise_single]
    simp [ev, lineMonomial, hX, hD, hb, ha]
  rw [key]
  exact Finsupp.basisSingleOne.linearIndependent

/-- **The ordered monomials span.** -/
theorem span_lineMonomial : Submodule.span k (Set.range (lineMonomial q)) = ⊤ := by
  set x := QuantumQuiverAlgebra.gen q oneArrow (fun _ => 1) (.inl 0) 0 0 with hx
  set y := QuantumQuiverAlgebra.gen q oneArrow (fun _ => 1) (.inr 0) 0 0 with hy
  set S := Submodule.span k (Set.range (lineMonomial q))
  have mem : ∀ a b, x ^ a * y ^ b ∈ S := fun a b => Submodule.subset_span ⟨(a, b), rfl⟩
  have hyx : y * x = (q : k) ^ 2 • (x * y) + (q : k) • 1 := by
    have e := congrArg ((q : k) • ·) ((isQuiverFamily_gen (q := q) (Q := oneArrow)
      (d := fun _ => 1)).edge 0 (by simp) |>.sameIndex_both (0 : Fin 1) (0 : Fin 1))
    simpa [smul_smul, pow_two, ← hx, ← hy, show Finset.Iio (0 : Fin 1) = ∅ from rfl] using e
  have hmul : ∀ a b, y * (x ^ a * y ^ b) ∈ S := by
    intro a
    induction a with
    | zero => intro b; simpa [← pow_succ'] using mem 0 (b + 1)
    | succ a ih =>
      intro b
      have hxS : ∀ z ∈ S, x * z ∈ S := fun z hz => by
        induction hz using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨⟨c, e⟩, rfl⟩ := hz
          simpa [lineMonomial, ← hx, ← hy, ← mul_assoc, ← pow_succ'] using mem (c + 1) e
        | zero => simp
        | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
        | smul r _ _ h => rw [mul_smul_comm]; exact S.smul_mem r h
      rw [pow_succ', mul_assoc, ← mul_assoc y, hyx, add_mul, smul_mul_assoc, smul_mul_assoc,
        one_mul, mul_assoc]
      exact add_mem (S.smul_mem _ (hxS _ (ih b))) (S.smul_mem _ (mem a b))
  let π : FreeAlgebra k (oneArrow.Entry fun _ => 1) →ₐ[k]
      QuantumQuiverAlgebra q oneArrow fun _ => 1 := RingQuot.mkAlgHom k _
  have hπ : Function.Surjective π := RingQuot.mkAlgHom_surjective k _
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨w, rfl⟩ := hπ z
  suffices h : ∀ v ∈ S, π w * v ∈ S by simpa using h 1 (by simpa using mem 0 0)
  induction w using FreeAlgebra.induction with
  | grade0 r => intro v hv; rw [AlgHom.commutes, ← Algebra.smul_def]; exact S.smul_mem r hv
  | grade1 e =>
    intro v hv
    obtain ⟨e, i, j⟩ := e
    have hg : π (FreeAlgebra.ι k ⟨e, (i, j)⟩) = x ∨ π (FreeAlgebra.ι k ⟨e, (i, j)⟩) = y := by
      rcases e with e | e <;> obtain rfl : e = 0 := Subsingleton.elim _ _ <;>
        obtain rfl : i = 0 := Subsingleton.elim _ _ <;>
        obtain rfl : j = 0 := Subsingleton.elim _ _
      exacts [Or.inl rfl, Or.inr rfl]
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hv
      rcases hg with hg | hg <;> rw [hg]
      · simpa [lineMonomial, ← hx, ← hy, ← mul_assoc, ← pow_succ'] using mem (a + 1) b
      · exact hmul a b
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
    | smul r _ _ h => rw [mul_smul_comm]; exact S.smul_mem r h
  | mul a b ha hb =>
    intro v hv; rw [map_mul, mul_assoc]; exact ha trivial _ (hb trivial v hv)
  | add a b ha hb =>
    intro v hv; rw [map_add, add_mul]; exact add_mem (ha trivial v hv) (hb trivial v hv)

end QuantumGroup.QuiverFrobenius

end
