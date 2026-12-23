import Canon.Lemmas.Soergel.Yified.Strict

/-!
# The Lefschetz property of the second tautological operator for links

For a twisted action with one variable `y` for every cycle of its permutation, the second
tautological operator is `∑ c, G c ∂/∂y c + u 2 + ∑ A a b ξ a ξ b` for a linear form `G c` in the
variables `x` for every cycle and a matrix `A`, subject to one linear condition for every strand,
which makes it commute with the differential. It has the Lefschetz property when its powers map
the pieces of weight `γ - 2 m` bijectively onto those of weight `γ + 2 m`, the weight of
tridegree `(a, j, b)` being `a + 2 j` and `γ` the number of cycles less that of the strands.

## Main definitions

* `Soergel.IsClassDatum σ lab G A`: the condition on the linear forms and the matrix.
* `Soergel.classOperator`: the operator.
* `Soergel.IsLefschetz F P γ`: the Lefschetz property of an operator for a family of pieces.
* `Soergel.OperatorHomology.piece D P`: the tridegrees of the homology of an operator.
* `Soergel.TwistedAction.IsLefschetz T`: that of the second tautological operators of `T`.

## Main results

* `Soergel.commute_classOperator`: the operator commutes with the differential.
* `Soergel.TwistedAction.commute_labelledD_labelledClass`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

variable {k : Type} [CommRing k] {κ ι : Type} [Fintype κ]

section Datum

variable [DecidableEq κ] (σ : Equiv.Perm κ) (lab : κ → ι)

/-- The difference of the forms `x a` and `x (σ a)`. -/
def stepForm (a : κ) : κ → k :=
  Pi.single a 1 - Pi.single (σ a) 1

/-- The condition on a linear form for every label and a matrix that makes
`∑ c, G c ∂/∂y c + u 2 + ∑ A a b ξ a ξ b` commute with `d + ∑ i, y (lab i) ξ i`: at every strand
`j` the form of its label is `x j + x (σ j)` plus the contribution of the matrix. -/
def IsClassDatum (G : ι → κ → k) (A : κ → κ → k) : Prop :=
  ∀ j, Pi.single j 1 + Pi.single (σ j) 1 + ∑ a, (A a j - A j a) • stepForm σ a = G (lab j)

end Datum

variable [Fintype ι] {V : Type} [AddCommGroup V] [Module k V]

/-- The quadratic form in the homotopies with matrix `A`. -/
def quadraticPart {R : Type*} [Ring R] [Algebra k R] (ξ : κ → R) (A : κ → κ → k) : R :=
  ∑ a, ∑ b, A a b • (ξ a * ξ b)

/-- The operator `∑ c, G c ∂/∂y c + u + ∑ A a b ξ a ξ b` on `k[y] ⊗ V`. -/
def classOperator (x ξ : κ → Module.End k V) (u : Module.End k V) (G : ι → κ → k)
    (A : κ → κ → k) : Module.End k (MvPolynomial ι k ⊗[k] V) :=
  extensionClass id (fun c => Fintype.linearCombination k x (G c)) (u + quadraticPart ξ A)

section Commute

variable {R : Type*} [Ring R] [Algebra k R] [DecidableEq κ] {σ : Equiv.Perm κ} {x ξ : κ → R}
  {d u : R}

theorem linearCombination_stepForm (a : κ) :
    Fintype.linearCombination k x (stepForm σ a) = x a - x (σ a) := by
  simp [stepForm, Fintype.linearCombination_apply_single]

omit [DecidableEq κ] in
/-- The graded commutator of `d` with a quadratic form in the homotopies. -/
theorem mul_quadraticPart_sub (hxξ : ∀ i j, Commute (x i) (ξ j))
    (hdξ : ∀ i, d * ξ i + ξ i * d = x i - x (σ i)) (A : κ → κ → k) :
    d * quadraticPart ξ A - quadraticPart ξ A * d =
      ∑ j, (∑ a, (A a j - A j a) • (x a - x (σ a))) * ξ j := by
  have h : ∀ a b, d * (ξ a * ξ b) - ξ a * ξ b * d =
      (x a - x (σ a)) * ξ b - (x b - x (σ b)) * ξ a := fun a b => by
    have ha : d * ξ a = x a - x (σ a) - ξ a * d := eq_sub_of_add_eq (hdξ a)
    have hb : d * ξ b = x b - x (σ b) - ξ b * d := eq_sub_of_add_eq (hdξ b)
    rw [← mul_assoc, ha, sub_mul, mul_assoc (ξ a) d, hb, mul_sub (ξ a) (x b - x (σ b)),
      ((hxξ b a).sub_left (hxξ (σ b) a)).eq, mul_assoc (ξ a) (ξ b) d]
    abel
  simp only [quadraticPart, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    mul_smul_comm, smul_mul_assoc, ← smul_sub, h, sub_smul, sub_mul]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => smul_sub (A a b) _ _]
  simp only [Finset.sum_sub_distrib, smul_sub]
  rw [Finset.sum_comm (f := fun a b => A a b • (x a * ξ b)),
    Finset.sum_comm (f := fun a b => A a b • (x (σ a) * ξ b))]

end Commute

omit [Fintype ι] in
/-- The commutator of a derivative with `d + ∑ i, y (lab i) ξ i`. -/
theorem coeffDeriv_mul_extensionDifferential [DecidableEq ι] (lab : κ → ι) (d : Module.End k V)
    (ξ : κ → Module.End k V) (c : ι) :
    coeffDeriv V c * extensionDifferential lab d ξ =
      extensionDifferential lab d ξ * coeffDeriv V c +
        scalarEnd ι (∑ i, if lab i = c then ξ i else 0) := by
  have hc : ∀ (f : Module.End k V), Commute (coeffDeriv V c) (scalarEnd ι f) := fun f =>
    commute_coeffEnd_scalarEnd _ _
  rw [extensionDifferential, mul_add, add_mul, (hc d).eq, add_assoc, Finset.mul_sum,
    Finset.sum_mul, map_sum, ← Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [← mul_assoc, coeffDeriv_mul_coeffMulX, add_mul, mul_assoc, (hc (ξ i)).eq, ← mul_assoc]
  by_cases h : lab i = c
  · simp [h]
  · simp [h, Ne.symm h]

/-- The operator of a class datum commutes with the differential. -/
theorem commute_classOperator [DecidableEq κ] {σ : Equiv.Perm κ} {lab : κ → ι}
    {x ξ : κ → Module.End k V} {d u : Module.End k V}
    (hxd : ∀ i, Commute (x i) d) (hxξ : ∀ i j, Commute (x i) (ξ j))
    (hξξ : ∀ i j, ξ i * ξ j = -(ξ j * ξ i)) (huξ : ∀ i, Commute u (ξ i))
    (hdξ : ∀ i, d * ξ i + ξ i * d = x i - x (σ i))
    (hdu : d * u - u * d = ∑ i, (x i + x (σ i)) * ξ i)
    {G : ι → κ → k} {A : κ → κ → k} (h : IsClassDatum σ lab G A) :
    Commute (classOperator x ξ u G A) (extensionDifferential lab d ξ) := by
  classical
  set L := fun c => Fintype.linearCombination k x (G c) with hL
  have hLc : ∀ {f : Module.End k V}, (∀ i, Commute (x i) f) → ∀ c, Commute (L c) f :=
    fun {f} hf c => by
      simp only [hL, Fintype.linearCombination_apply]
      exact Commute.sum_left _ _ _ fun i _ => (hf i).smul_left _
  have hq : ∀ i, Commute (u + quadraticPart ξ A) (ξ i) := fun i =>
    (huξ i).add_left (Commute.sum_left _ _ _ fun a _ => Commute.sum_left _ _ _ fun b _ => by
      refine Commute.smul_left ?_ _
      rw [commute_iff_eq, mul_assoc, hξξ b i, mul_neg, ← mul_assoc, hξξ a i, neg_mul, neg_neg,
        mul_assoc])
  have hkey : d * (u + quadraticPart ξ A) - (u + quadraticPart ξ A) * d =
      ∑ j, L (lab j) * ξ j := by
    rw [mul_add, add_mul, add_sub_add_comm, hdu, mul_quadraticPart_sub hxξ hdξ,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_mul]
    simp only [hL]
    rw [← h j]
    simp only [map_add, map_sum, map_smul, linearCombination_stepForm,
      Fintype.linearCombination_apply_single, one_smul]
  set D := extensionDifferential lab d ξ
  have h1 : ∀ c, coeffDeriv V c * scalarEnd ι (L c) * D - D * (coeffDeriv V c *
      scalarEnd ι (L c)) = ∑ i, if lab i = c then scalarEnd ι (L c * ξ i) else 0 := by
    intro c
    have hs : Commute (scalarEnd ι (L c)) D :=
      commute_scalarEnd_extensionDifferential (hLc hxd c) (fun i => hLc (fun j => hxξ j i) c) lab
    rw [mul_assoc, hs.eq, ← mul_assoc (coeffDeriv V c) D, coeffDeriv_mul_extensionDifferential,
      add_mul, mul_assoc D]
    refine (add_sub_cancel_left _ _).trans ?_
    rw [← map_mul, ← (Commute.sum_right _ _ _ fun i _ => ?_ :
        Commute (L c) (∑ i, if lab i = c then ξ i else 0)).eq, Finset.mul_sum, map_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    · split_ifs
      · exact hLc (fun j => hxξ j i) c
      · exact Commute.zero_right _
  have h2 : scalarEnd ι (u + quadraticPart ξ A) * D - D * scalarEnd ι (u + quadraticPart ξ A) =
      -scalarEnd ι (d * (u + quadraticPart ξ A) - (u + quadraticPart ξ A) * d) := by
    have hm : ∀ i, Commute (scalarEnd ι (u + quadraticPart ξ A))
        (coeffMulX V (lab i) * scalarEnd ι (ξ i)) := fun i =>
      (commute_coeffEnd_scalarEnd _ _).symm.mul_right ((hq i).map _)
    simp only [D, extensionDifferential]
    rw [mul_add, add_mul, add_sub_add_comm, (Commute.sum_right _ _ _ fun i _ => hm i).eq, sub_self,
      add_zero, ← map_mul, ← map_mul, ← map_sub, ← map_neg, neg_sub]
  rw [commute_iff_eq, ← sub_eq_zero]
  change (∑ c, coeffDeriv V c * scalarEnd ι (L c) + scalarEnd ι (u + quadraticPart ξ A)) * D -
    D * (∑ c, coeffDeriv V c * scalarEnd ι (L c) + scalarEnd ι (u + quadraticPart ξ A)) = 0
  rw [add_mul, mul_add, add_sub_add_comm, h2, hkey, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_comm, map_sum,
    ← sub_eq_add_neg, sub_eq_zero]
  exact Finset.sum_congr rfl fun j _ => by simp

variable {κ' : Type} [Fintype κ'] {W : Type} [AddCommGroup W] [Module k W]

/-- A map of coefficients intertwines the operators of two data whose coefficients it
intertwines. -/
theorem lTensor_comp_classOperator {f : V →ₗ[k] W} {x ξ : κ → Module.End k V}
    {u : Module.End k V} {x' ξ' : κ' → Module.End k W} {u' : Module.End k W} {G : ι → κ → k}
    {A : κ → κ → k} {G' : ι → κ' → k} {A' : κ' → κ' → k}
    (hG : ∀ c, f ∘ₗ Fintype.linearCombination k x (G c) =
      Fintype.linearCombination k x' (G' c) ∘ₗ f)
    (hA : f ∘ₗ (u + quadraticPart ξ A) = (u' + quadraticPart ξ' A') ∘ₗ f) :
    LinearMap.lTensor (MvPolynomial ι k) f ∘ₗ classOperator x ξ u G A =
      classOperator x' ξ' u' G' A' ∘ₗ LinearMap.lTensor (MvPolynomial ι k) f :=
  TensorProduct.ext' fun p v => by
    have h₁ := fun c => LinearMap.congr_fun (hG c) v
    have h₂ := LinearMap.congr_fun hA v
    simp only [LinearMap.comp_apply] at h₁ h₂
    unfold classOperator
    generalize u + quadraticPart ξ A = a at h₂ ⊢
    generalize u' + quadraticPart ξ' A' = a' at h₂ ⊢
    simp [extensionClass, coeffDeriv, coeffEnd_tmul, scalarEnd_tmul, h₁, h₂]

/-- The Lefschetz property: for every `m`, the `m`-th power maps the pieces of weight `γ - 2 m`
bijectively onto those of weight `γ + 2 m`, the weight of `(a, j, b)` being `a + 2 j` and the
operator being of tridegree `(4, 0, -2)`. -/
def IsLefschetz {H : Type*} [AddCommGroup H] [Module k H] (F : Module.End k H)
    (P : ℤ → ℤ → ℤ → Submodule k H) (γ : ℤ) : Prop :=
  ∀ (a j b : ℤ) (m : ℕ), a + 2 * j = γ - 2 * m →
    Set.BijOn ⇑(F ^ m) (P a j b) (P (a + 4 * m) j (b - 2 * m))

/-- The classes of the cycles of one tridegree. -/
def OperatorHomology.piece {U : Type*} [AddCommGroup U] [Module k U] (D : Module.End k U)
    (P : ℤ → ℤ → ℤ → Submodule k U) (a j b : ℤ) : Submodule k (OperatorHomology D) :=
  ((P a j b).submoduleOf (LinearMap.ker D)).map
    ((LinearMap.range D).submoduleOf (LinearMap.ker D)).mkQ

namespace TwistedAction

open BimoduleComplex

variable {n : ℕ} {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}

/-- The second tautological operator of a class datum on the y-ified Hochschild complex for
labelled strands. -/
abbrev labelledClass (T : TwistedAction M σ) (G : ι → Fin n → k) (A : Fin n → Fin n → k) :
    Module.End k (MvPolynomial ι k ⊗[k] M.HochschildTotal Finset.univ) :=
  classOperator (hochschildX M Finset.univ) (T.hochschildXi Finset.univ)
    (T.hochschildU Finset.univ 2) G A

theorem commute_labelledD_labelledClass (T : TwistedAction M σ) {lab : Fin n → ι}
    {G : ι → Fin n → k} {A : Fin n → Fin n → k} (h : IsClassDatum σ lab G A) :
    Commute (T.labelledD lab) (T.labelledClass G A) := by
  rcases isEmpty_or_nonempty (Fin n) with he | ⟨⟨r⟩⟩
  · refine (commute_classOperator (σ := σ) (fun i => isEmptyElim i) (fun i => isEmptyElim i)
      (fun i => isEmptyElim i) (fun i => isEmptyElim i) (fun i => isEmptyElim i) ?_ h).symm
    rw [hochschildU, hochschildDifferential, ← map_mul, ← map_mul, ← map_sub]
    rw [show (⟨M.d, d_mem_biCentralizer M⟩ * ⟨T.u 2, T.u_mem_biCentralizer 2⟩ -
        ⟨T.u 2, T.u_mem_biCentralizer 2⟩ * ⟨M.d, d_mem_biCentralizer M⟩ : M.biCentralizer) = 0
      from Subtype.ext ?_, map_zero]
    · simp
    · simpa using T.isTwistedAction.d_u 2 le_top
  have h' := T.isTwistedAction_hochschild Finset.univ (r := r) (Finset.erase_subset _ _)
  refine (commute_classOperator h'.x_d h'.x_ξ h'.ξ_ξ (h'.u_ξ 2) h'.d_ξ ?_ h).symm
  rw [h'.d_u 2 le_top]
  exact Finset.sum_congr rfl fun i _ => by rw [hTwo_two, add_comm]

/-- The second tautological operator of a class datum on the homology for labelled strands. -/
abbrev labelledClassAct (T : TwistedAction M σ) {lab : Fin n → ι} {G : ι → Fin n → k}
    {A : Fin n → Fin n → k} (h : IsClassDatum σ lab G A) :
    Module.End k (T.LabelledHomology lab) :=
  OperatorHomology.act _ (T.commute_labelledD_labelledClass h)

/-- For every labelling of the cycles and every class datum the second tautological operator is
Lefschetz, the centre being the number of cycles less that of the strands. -/
def IsLefschetz (T : TwistedAction M σ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (lab : Fin n → ι), Function.Surjective lab →
    (∀ i j, lab i = lab j ↔ σ.SameCycle i j) →
    ∀ (G : ι → Fin n → k) (A : Fin n → Fin n → k) (h : IsClassDatum σ lab G A),
      Soergel.IsLefschetz (T.labelledClassAct h) (T.labelledPiece lab)
        ((Fintype.card ι : ℤ) - n)

/-- Reading an action with an equal permutation keeps the Lefschetz property. -/
theorem isLefschetz_cast_iff {τ : Equiv.Perm (Fin n)} (T : TwistedAction M σ) (h : σ = τ) :
    (T.cast h).IsLefschetz ↔ T.IsLefschetz := by
  subst h
  rfl

end TwistedAction

end Soergel
