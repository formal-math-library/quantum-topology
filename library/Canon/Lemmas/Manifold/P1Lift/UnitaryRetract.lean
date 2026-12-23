/-
The symmetric unitary matrices have the homotopy type of a CW complex.
-/
import Canon.Lemmas.EilenbergMacLane.NeighbourhoodRetract
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Compact
import Canon.Lemmas.Manifold.P1Lift.RealForm
import Canon.Lemmas.RealAlgebraic.AlgebraicSet

/-!
# The homotopy type of the symmetric unitary matrices

The symmetric unitary matrices of determinant one are a compact real algebraic set, so they have the
homotopy type of a CW complex.

## Main results

* `Manifold.P1Fibre.isNbhdRetract_complexZeroSet`: the real zeros of complex polynomials.
* `Manifold.P1Fibre.hasCWHomotopyType_symmetricUnitary`: the homotopy type.
-/

open RealAlgebraic Topology

noncomputable section

namespace Manifold.P1Fibre

/-- The real and imaginary parts of a complex polynomial on the real points are polynomials. -/
theorem exists_eval_eq {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    ∃ p q : MvPolynomial (Fin n) ℝ, ∀ x : Fin n → ℝ, P.eval (fun i => (x i : ℂ)) =
      (p.eval x : ℝ) + (q.eval x : ℝ) * Complex.I := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨.C a.re, .C a.im, fun x => by simp⟩
  | add P Q hP hQ =>
    obtain ⟨p, q, h⟩ := hP
    obtain ⟨p', q', h'⟩ := hQ
    refine ⟨p + p', q + q', fun x => ?_⟩
    simp only [map_add, h, h', Complex.ofReal_add]
    ring
  | mul_X P i hP =>
    obtain ⟨p, q, h⟩ := hP
    refine ⟨p * .X i, q * .X i, fun x => ?_⟩
    simp only [map_mul, h, MvPolynomial.eval_X, Complex.ofReal_mul]
    ring

/-- **The real zeros of finitely many complex polynomials** are a neighbourhood retract. -/
theorem isNbhdRetract_complexZeroSet {n : ℕ} {ι : Type*} [Fintype ι]
    (P : ι → MvPolynomial (Fin n) ℂ) :
    IsNbhdRetract {x : Fin n → ℝ | ∀ i, (P i).eval (fun j => (x j : ℂ)) = 0} := by
  classical
  choose p q h using fun i => exists_eval_eq (P i)
  have := isNbhdRetract_zeroSet (Finset.univ.image p ∪ Finset.univ.image q)
  convert this using 1
  ext x
  have hx (i : ι) : (P i).eval (fun j => (x j : ℂ)) = 0 ↔ (p i).eval x = 0 ∧ (q i).eval x = 0 := by
    rw [h, Complex.ext_iff]
    simp
  simp only [Set.mem_ofPred_eq, hx, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun h r => by rintro (⟨i, rfl⟩ | ⟨i, rfl⟩); exacts [(h i).1, (h i).2],
    fun h i => ⟨h _ (.inl ⟨i, rfl⟩), h _ (.inr ⟨i, rfl⟩)⟩⟩

/-- The symmetric unitary matrices of determinant one are a compact space. -/
instance compactSpace_symmetricUnitary : CompactSpace symmetricUnitary := by
  refine isCompact_iff_compactSpace.1
    ((Gauge.isCompact_iff_isClosed_of_subset_unitaryGroup fun S hS => hS.1).2 ?_)
  exact (Gauge.isClosed_unitaryGroup 3).inter ((isClosed_eq (continuous_id.matrix_transpose)
    continuous_id).inter (isClosed_eq continuous_id.matrix_det continuous_const))

/-- **The symmetric unitary matrices have the homotopy type of a CW complex.** -/
theorem hasCWHomotopyType_symmetricUnitary : HasCWHomotopyType symmetricUnitary := by
  let κ := Fin 3 × Fin 3 × Bool
  let σ : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let e : symmetricUnitary → Fin (Fintype.card κ) → ℝ := fun S k =>
    bif (σ.symm k).2.2 then (S.1 (σ.symm k).1 (σ.symm k).2.1).re
      else (S.1 (σ.symm k).1 (σ.symm k).2.1).im
  let M : (Fin (Fintype.card κ) → ℝ) → Matrix (Fin 3) (Fin 3) ℂ := fun x =>
    .of fun i j => x (σ (i, j, true)) + x (σ (i, j, false)) * Complex.I
  have hM : ∀ S, M (e S) = S.1 := fun S => by
    ext i j
    simp [M, e, Complex.re_add_im]
  have heM : ∀ x, ∀ h : M x ∈ symmetricUnitary, e ⟨M x, h⟩ = x := fun x h => by
    ext k
    obtain ⟨⟨i, j, b⟩, rfl⟩ := σ.surjective k
    cases b <;> simp [M, e]
  have he : Continuous e := continuous_pi fun k => by
    have h : Continuous fun S : symmetricUnitary => S.1 (σ.symm k).1 (σ.symm k).2.1 :=
      (continuous_apply_apply _ _).comp continuous_subtype_val
    cases hb : (σ.symm k).2.2
    · exact (Complex.continuous_im.comp h).congr fun S => by simp [e, hb]
    · exact (Complex.continuous_re.comp h).congr fun S => by simp [e, hb]
  have hemb : IsClosedEmbedding e :=
    he.isClosedEmbedding fun S T h => Subtype.ext (by rw [← hM S, ← hM T, h])
  refine EilenbergMacLane.hasCWHomotopyType_of_isNbhdRetract hemb ?_
  let G : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin (Fintype.card κ)) ℂ) := .of fun i j =>
    .X (σ (i, j, true)) + .X (σ (i, j, false)) * .C Complex.I
  let G' : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin (Fintype.card κ)) ℂ) := .of fun i j =>
    .X (σ (j, i, true)) - .X (σ (j, i, false)) * .C Complex.I
  let P : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3) ⊕ Unit → MvPolynomial (Fin (Fintype.card κ)) ℂ :=
    Sum.elim (fun k => (G * G' - 1) k.1 k.2) (Sum.elim (fun k => (G.transpose - G) k.1 k.2)
      fun _ => G.det - 1)
  convert isNbhdRetract_complexZeroSet P using 1
  ext x
  let ε : MvPolynomial (Fin (Fintype.card κ)) ℂ →+* ℂ := MvPolynomial.eval fun k => (x k : ℂ)
  have hG : ε.mapMatrix G = M x := by
    ext i j
    simp [ε, G, M]
  have hG' : ε.mapMatrix G' = star (M x) := by
    ext i j
    simp [ε, G', M, Matrix.star_apply, sub_eq_add_neg]
  have hx : x ∈ Set.range e ↔ M x ∈ symmetricUnitary :=
    ⟨fun ⟨S, hS⟩ => hS ▸ (hM S).symm ▸ S.2, fun h => ⟨⟨M x, h⟩, heM x h⟩⟩
  have hz (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin (Fintype.card κ)) ℂ)) :
      (∀ k : Fin 3 × Fin 3, ε (A k.1 k.2) = 0) ↔ ε.mapMatrix A = 0 :=
    ⟨fun h => Matrix.ext fun i j => h (i, j), fun h k => congrFun (congrFun h k.1) k.2⟩
  have ht : ε.mapMatrix G.transpose = (M x).transpose := by rw [← hG]; rfl
  rw [hx]
  simp only [Set.mem_ofPred_eq, P, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  change _ ↔ (∀ k : Fin 3 × Fin 3, ε ((G * G' - 1) k.1 k.2) = 0) ∧
    (∀ k : Fin 3 × Fin 3, ε ((G.transpose - G) k.1 k.2) = 0) ∧ ∀ _ : Unit, ε (G.det - 1) = 0
  rw [hz, hz, map_sub, map_sub, map_sub, map_mul, map_one, map_one, ht, hG, hG', RingHom.map_det,
    hG, sub_eq_zero, sub_eq_zero, sub_eq_zero, forall_const, ← Matrix.mem_unitaryGroup_iff]
  rfl

end Manifold.P1Fibre
