/-
The action of `GL_d` on the functions on the framed representations of a quiver.
-/
import Canon.Lemmas.ChainFactorization.Quiver.LocusPoints
import Canon.QuantumGroup.QuantumQuiver.HamiltonianLocus

/-!
# The action of `GL_d` on `M_fr(Q, d)°`

The group `GL_d` acts on the representations of the doubled quiver by change of basis, and so on the
functions on `M_fr(Q, d)°`.  The moment map is equivariant, so the group preserves the ideals of its
fibres.

## Main definition

* `QuantumGroup.FramedLocusRing.changeBasis h`: the action of `h` on functions.

## Main results

* `QuantumGroup.FramedLocusRing.changeBasis_mul`: this is an action.
* `QuantumGroup.FramedLocusRing.map_momentMap_conj`: the moment map is equivariant.
* `QuantumGroup.FramedLocusRing.changeBasis_mem_fibreIdeal`: the action preserves the fibres.
-/

noncomputable section

universe u v w

open Matrix

namespace QuantumGroup.FramedLocusRing

open SourceTargetQuiver QuiverFrobenius

variable {Q : SourceTargetQuiver.{u, v}} [Fintype Q.I₁] {d : Q.I₀ → ℕ} {k : Type w} [CommRing k]

section Points

variable {B : Type*} [CommRing B] [Algebra k B]

/-- Two points with the same matrices are equal. -/
theorem algHom_ext {φ ψ : FramedLocusRing k Q d →ₐ[k] B}
    (h : ∀ a, (gen k Q d a).map φ = (gen k Q d a).map ψ) : φ = ψ :=
  IsLocalization.algHom_ext (R := k) (L := Localization.Away (locusDeterminant k Q d))
    (Submonoid.powers (locusDeterminant k Q d))
    (MvPolynomial.algHom_ext fun e => congrFun (congrFun (h e.1) e.2.1) e.2.2)

/-- A product of two matrices after a change of basis. -/
theorem mul_conj_mul {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] [DecidableEq m]
    {A : Matrix l l B} {C C' : Matrix m m B} {E : Matrix n n B} (hC : C' * C = 1)
    (X : Matrix l m B) (Y : Matrix m n B) : A * X * C' * (C * Y * E) = A * (X * Y) * E := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc C' C, hC, Matrix.one_mul]

/-- The matrix `1 + X Y` after a change of basis. -/
theorem one_add_conj {l m : Type*} [Fintype l] [Fintype m] [DecidableEq l] [DecidableEq m]
    {A A' : Matrix l l B} {C C' : Matrix m m B} (hA : A * A' = 1) (hC : C' * C = 1)
    (X : Matrix l m B) (Y : Matrix m l B) :
    1 + A * X * C' * (C * Y * A') = A * (1 + X * Y) * A' := by
  rw [mul_conj_mul hC, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hA]

/-- Two changes of basis. -/
theorem conj_conj {l m : Type*} [Fintype l] [Fintype m] (A C : Matrix l l B) (X : Matrix l m B)
    (C' A' : Matrix m m B) : A * C * X * (C' * A') = A * (C * X * C') * A' := by
  simp only [Matrix.mul_assoc]

/-- A difference with a scalar matrix after a change of basis. -/
theorem conj_sub_smul {l : Type*} [Fintype l] [DecidableEq l] {A A' : Matrix l l B}
    (hA : A * A' = 1) (M : Matrix l l B) (c : k) :
    A * (M - c • 1) * A' = A * M * A' - c • 1 := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hA]

variable {P P' : ∀ v, Matrix (Fin (d v)) (Fin (d v)) B} {φ ψ : FramedLocusRing k Q d →ₐ[k] B}

/-- A change of basis takes points of `M_fr(Q, d)°` to points. -/
theorem exists_conj (hP : ∀ v, P v * P' v = 1) (ψ : FramedLocusRing k Q d →ₐ[k] B) :
    ∃ φ : FramedLocusRing k Q d →ₐ[k] B, ∀ a, (gen k Q d a).map φ =
      P (Q.doubledSource a) * (gen k Q d a).map ψ * P' (Q.doubledTarget a) := by
  obtain ⟨φ, hφ⟩ := exists_locusPoint (k := k) (fun a => P (Q.doubledSource a) *
    (gen k Q d a).map ψ * P' (Q.doubledTarget a)) fun e => by
      let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) (FramedLocusRing k Q d) :=
        gen k Q d (.inl e)
      let Y : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) (FramedLocusRing k Q d) :=
        gen k Q d (.inr e)
      have e1 : (1 + P (Q.s e) * X.map ψ * P' (Q.t e) * (P (Q.t e) * Y.map ψ * P' (Q.s e))).det =
          ψ (1 + X * Y).det := by
        rw [one_add_conj (hP _) (mul_eq_one_comm.1 (hP _)), Matrix.det_mul, Matrix.det_mul,
          mul_right_comm, ← Matrix.det_mul, hP, Matrix.det_one, one_mul, AlgHom.map_det,
          AlgHom.mapMatrix_apply, Matrix.map_add _ (map_add ψ), Matrix.map_mul (f := ψ),
          Matrix.map_one _ (map_zero ψ) (map_one ψ)]
      exact (congrArg IsUnit e1).mpr ((isUnit_det_locus k d e).map ψ)
  exact ⟨φ, fun a => Matrix.ext fun i j => hφ a i j⟩

/-- A change of basis conjugates the factors of the moment map. -/
theorem map_momentFactor_conj (hP : ∀ v, P v * P' v = 1)
    (h : ∀ a, (gen k Q d a).map φ =
      P (Q.doubledSource a) * (gen k Q d a).map ψ * P' (Q.doubledTarget a)) (a : Q.I₁ ⊕ Q.I₁) :
    (momentFactor k Q d a).map φ =
      P (Q.doubledSource a) * (momentFactor k Q d a).map ψ * P' (Q.doubledSource a) := by
  have key {m n : ℕ} {A A' : Matrix (Fin m) (Fin m) B} {C C' : Matrix (Fin n) (Fin n) B}
      (hA : A * A' = 1) (hC : C * C' = 1) {X : Matrix (Fin m) (Fin n) (FramedLocusRing k Q d)}
      {Y : Matrix (Fin n) (Fin m) (FramedLocusRing k Q d)} (hX : X.map φ = A * X.map ψ * C')
      (hY : Y.map φ = C * Y.map ψ * A') : (1 + X * Y).map φ = A * (1 + X * Y).map ψ * A' := by
    rw [Matrix.map_add _ (map_add φ), Matrix.map_add _ (map_add ψ), Matrix.map_mul (f := φ),
      Matrix.map_mul (f := ψ), Matrix.map_one _ (map_zero φ) (map_one φ),
      Matrix.map_one _ (map_zero ψ) (map_one ψ), hX, hY, one_add_conj hA (mul_eq_one_comm.1 hC)]
  rcases a with e | e
  · exact key (hP (Q.s e)) (hP (Q.t e)) (h (.inl e)) (h (.inr e))
  · let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) (FramedLocusRing k Q d) :=
      gen k Q d (.inl e)
    let Y : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) (FramedLocusRing k Q d) :=
      gen k Q d (.inr e)
    have hu : IsUnit (1 + Y * X).det := by
      rw [Matrix.det_one_add_mul_comm]
      exact isUnit_det_locus k d e
    have e1 : (1 + Y * X).map φ = P (Q.t e) * (1 + Y * X).map ψ * P' (Q.t e) :=
      key (hP (Q.t e)) (hP (Q.s e)) (h (.inr e)) (h (.inl e))
    exact (map_nonsing_inv φ.toRingHom hu).trans (Matrix.inv_eq_right_inv (Eq.trans
      (congrArg (· * (P (Q.t e) * (1 + Y * X)⁻¹.map ψ * P' (Q.t e))) e1) (by
        rw [mul_conj_mul (mul_eq_one_comm.1 (hP _)), ← Matrix.map_mul (f := ψ),
          Matrix.mul_nonsing_inv _ hu, Matrix.map_one _ (map_zero ψ) (map_one ψ),
          Matrix.mul_one, hP])))

/-- **The moment map is equivariant**: a change of basis conjugates its values. -/
theorem map_momentMap_conj [DecidableEq Q.I₀] [LinearOrder Q.I₁] (hP : ∀ v, P v * P' v = 1)
    (h : ∀ a, (gen k Q d a).map φ =
      P (Q.doubledSource a) * (gen k Q d a).map ψ * P' (Q.doubledTarget a)) (v : Q.I₀) :
    (momentMap k Q d v).map φ = P v * (momentMap k Q d v).map ψ * P' v := by
  unfold momentMap
  induction (Finset.univ : Finset Q.I₁).sort.reverse.flatMap fun e => [Sum.inr e, Sum.inl e] with
  | nil => simp [hP]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, Matrix.map_mul (f := φ), Matrix.map_mul (f := ψ), ih,
      ← mul_conj_mul (mul_eq_one_comm.1 (hP v))]
    congr 1
    split_ifs with ha
    · subst ha
      exact map_momentFactor_conj hP h a
    · simp [hP]

end Points

/-- The transpose of a matrix of scalars, as a matrix of constant functions. -/
abbrev constTranspose {n : ℕ} (M : Matrix (Fin n) (Fin n) k) :
    Matrix (Fin n) (Fin n) (FramedLocusRing k Q d) :=
  Mᵀ.map (algebraMap k _)

/-- The transposes of a matrix and of its inverse are inverse to each other. -/
theorem constTranspose_mul_inv (h : ∀ v, GL (Fin (d v)) k) (v : Q.I₀) :
    constTranspose (Q := Q) (d := d) (h v).1 * constTranspose (h v)⁻¹.1 = 1 := by
  rw [← Matrix.map_mul (f := algebraMap k (FramedLocusRing k Q d)), ← Matrix.transpose_mul,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.transpose_one,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- **The action of `GL_d` on the functions on `M_fr(Q, d)°`**, which takes the function `f` to
`x ↦ f (h⁻¹ x)`.  The group acts on representations by change of basis: the linear map `X_a` of an
arrow `a` from `s` to `t` goes to `h_t X_a h_s⁻¹`.  The matrix of `X_a` having its rows at `s`, the
matrix of coordinates of `a` goes to `h_sᵀ X_a (h_t⁻¹)ᵀ` (`map_changeBasis`). -/
def changeBasis (h : ∀ v, GL (Fin (d v)) k) : FramedLocusRing k Q d →ₐ[k] FramedLocusRing k Q d :=
  (exists_conj (constTranspose_mul_inv h) (AlgHom.id k _)).choose

/-- The action on the coordinates. -/
theorem map_changeBasis (h : ∀ v, GL (Fin (d v)) k) (a : Q.I₁ ⊕ Q.I₁) :
    (gen k Q d a).map (changeBasis h) = constTranspose (h (Q.doubledSource a)).1 * gen k Q d a *
      constTranspose (h (Q.doubledTarget a))⁻¹.1 :=
  ((exists_conj (constTranspose_mul_inv h) (AlgHom.id k _)).choose_spec a).trans (by simp)

/-- The identity acts as the identity. -/
theorem changeBasis_one :
    changeBasis (1 : ∀ v, GL (Fin (d v)) k) = AlgHom.id k (FramedLocusRing k Q d) := by
  refine algHom_ext fun a => (map_changeBasis _ a).trans ?_
  simp [constTranspose]

/-- A product acts as its second factor followed by its first. -/
theorem changeBasis_mul (h h' : ∀ v, GL (Fin (d v)) k) :
    changeBasis (h * h') = (changeBasis (Q := Q) h).comp (changeBasis h') := by
  refine algHom_ext fun a => (map_changeBasis _ a).trans ?_
  have e : (gen k Q d a).map ((changeBasis h).comp (changeBasis h')) =
      ((gen k Q d a).map (changeBasis h')).map (changeBasis h) := rfl
  have e1 {n : ℕ} (M N : Matrix (Fin n) (Fin n) k) : constTranspose (Q := Q) (d := d) (M * N) =
      constTranspose N * constTranspose M := by
    rw [constTranspose, Matrix.transpose_mul,
      Matrix.map_mul (f := algebraMap k (FramedLocusRing k Q d))]
  have e2 {n : ℕ} (M : Matrix (Fin n) (Fin n) k) :
      (constTranspose (Q := Q) (d := d) M).map (changeBasis h) = constTranspose M :=
    Matrix.ext fun _ _ => (changeBasis h).commutes _
  rw [e, map_changeBasis, Matrix.map_mul (f := changeBasis h), Matrix.map_mul (f := changeBasis h),
    map_changeBasis, e2, e2]
  simp only [Pi.mul_apply, _root_.mul_inv_rev, Units.val_mul, e1]
  exact conj_conj ..

/-- The action preserves the ideal of a fibre of the moment map over scalar matrices. -/
theorem changeBasis_mem_fibreIdeal [DecidableEq Q.I₀] [LinearOrder Q.I₁] {g : Q.I₀ → k}
    (h : ∀ v, GL (Fin (d v)) k) {z : FramedLocusRing k Q d} (hz : z ∈ fibreIdeal k Q d g) :
    changeBasis h z ∈ fibreIdeal k Q d g := by
  suffices fibreIdeal k Q d g ≤ (fibreIdeal k Q d g).comap (changeBasis h) from this hz
  refine Ideal.span_le.2 ?_
  rintro _ ⟨v, i, j, rfl⟩
  have e : (momentMap k Q d v - g v • 1).map (changeBasis h) =
      constTranspose (h v).1 * (momentMap k Q d v - g v • 1) * constTranspose (h v)⁻¹.1 := by
    rw [Matrix.map_sub _ (map_sub _), map_momentMap_conj (ψ := AlgHom.id k _)
      (constTranspose_mul_inv h) fun a => (map_changeBasis h a).trans (by simp),
      Matrix.map_smul _ _ (map_smul _ _), Matrix.map_one _ (map_zero _) (map_one _)]
    exact (conj_sub_smul (constTranspose_mul_inv h v) _ (g v)).symm
  refine (congrArg (· ∈ fibreIdeal k Q d g) (congrFun (congrFun e i) j)).mpr ?_
  rw [Matrix.mul_apply]
  refine sum_mem fun l _ => Ideal.mul_mem_right _ _ ?_
  rw [Matrix.mul_apply]
  exact sum_mem fun m _ => Ideal.mul_mem_left _ _ (Submodule.subset_span ⟨v, m, l, rfl⟩)

end QuantumGroup.FramedLocusRing

end
