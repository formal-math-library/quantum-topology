/-
The eigenvalues of the points of a reductive group are values of characters of a maximal torus.
-/
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.SatakeCategory.DualGroup.MaximalTorus

/-!
# Eigenvalues of points and characters of a torus

Lemmas only.  Let the class functions of an affine group restrict injectively to a torus.  For every
point of the group over an algebraically closed field there is a point of the torus with the same
values of all class functions, and the eigenvalues of the point in a representation are values of
characters there.

## Main results

* `StatementNotions.GenusOne.exists_character_eq_of_isRoot`: eigenvalues of points of the torus.
* `StatementNotions.GenusOne.exists_torus_point`: the point of the torus.
-/

noncomputable section

open HopfAlgebra SatakeCategory TensorProduct WithConv

universe u v w

namespace StatementNotions.GenusOne

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] {X : Type w}
  [AddCommGroup X] (φ : H →ₐc[k] AddMonoidAlgebra k X) {E : Type*} [Field E] [Algebra k E]

/-- A map to an algebraically closed field extends along an integral map, if it is zero on the
kernel. -/
theorem exists_ringHom_comp_eq {A B K : Type*} [CommRing A] [CommRing B] [IsDomain B] [Field K]
    [IsAlgClosed K]
    {f : A →+* B} (hf : f.IsIntegral) (y : A →+* K) (h : RingHom.ker f ≤ RingHom.ker y) :
    ∃ g : B →+* K, g.comp f = y := by
  let _ : Algebra A B := f.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hf⟩
  let p := RingHom.ker y
  have : p.IsPrime := RingHom.ker_isPrime _
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain p h
  have : q.LiesOver p := ⟨hqp.symm⟩
  let _ : Algebra (A ⧸ p) K := (RingHom.kerLift y).toAlgebra
  have : FaithfulSMul (A ⧸ p) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective _)
  let g : B ⧸ q →ₐ[A ⧸ p] K := IsAlgClosed.lift
  exact ⟨(g : B ⧸ q →+* K).comp (Ideal.Quotient.mk q),
    RingHom.ext fun a => g.commutes (Ideal.Quotient.mk p a)⟩

/-- The coefficient of a character in one factor of the coproduct. -/
theorem lid_map_coeff_comul (s : AddMonoidAlgebra k X →ₐ[k] E) (γ : X) (f : AddMonoidAlgebra k X) :
    TensorProduct.lid k E (TensorProduct.map
      ((Finsupp.lapply γ).comp (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap) s.toLinearMap
        (Coalgebra.comul f)) = f.coeff γ • s (AddMonoidAlgebra.single γ 1) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      add_smul]
  | single δ r =>
    have h : AddMonoidAlgebra.single δ r = r • AddMonoidAlgebra.single δ (1 : k) := by simp
    rw [h]
    simp only [map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_assoc]
    obtain rfl | h' := eq_or_ne δ γ
    · simp
    · simp [h']

/-- The eigenvalues of a point of a torus are values of characters. -/
theorem exists_character_eq_of_isRoot {N : ℕ} {c : Fin N → Fin N → H}
    (hc : FDComod.IsComatrix (k := k) c) (s : AddMonoidAlgebra k X →ₐ[k] E) {a : E}
    (ha : ((Matrix.of c).map fun f => s (φ f)).charpoly.IsRoot a) :
    ∃ γ : X, a = s (AddMonoidAlgebra.single γ 1) := by
  classical
  by_contra! h
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at ha
  obtain ⟨v, hv, hav⟩ := ha
  have hav' (l : Fin N) : ∑ j, s (φ (c l j)) * v j = a * v l := by
    have h1 := congrFun hav l
    rw [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h1
    simpa [Matrix.mulVec, dotProduct, Matrix.diagonal_apply] using h1.symm
  -- the part of the eigenvector of one weight
  have h0 (γ : X) (i : Fin N) : ∑ j, (φ (c i j)).coeff γ • v j = 0 := by
    have h1 (j : Fin N) : ∑ l, (φ (c i l)).coeff γ • s (φ (c l j)) =
        (φ (c i j)).coeff γ • s (AddMonoidAlgebra.single γ 1) := by
      rw [← lid_map_coeff_comul, ← CoalgHomClass.map_comp_comul_apply, hc.1]
      simp
    have h2 : a * ∑ j, (φ (c i j)).coeff γ • v j =
        s (AddMonoidAlgebra.single γ 1) * ∑ j, (φ (c i j)).coeff γ • v j := by
      simp only [Finset.mul_sum, mul_smul_comm, ← hav', Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← smul_mul_assoc, ← h1, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => (smul_mul_assoc ..).symm
    exact (mul_eq_mul_right_iff.1 h2).resolve_left (h γ)
  refine hv (funext fun i => ?_)
  let S := Finset.univ.biUnion fun j => (φ (c i j)).coeff.support
  have h1 (j : Fin N) : ∑ γ ∈ S, (φ (c i j)).coeff γ = if i = j then 1 else 0 := by
    rw [← hc.2, ← CoalgHomClass.counit_comp_apply φ]
    conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single (φ (c i j))]
    rw [Finsupp.sum_of_support_subset _ (s := S) (Finset.subset_biUnion_of_mem
      (fun j => (φ (c i j)).coeff.support) (Finset.mem_univ j)) _ (by simp), map_sum]
    simp
  have h2 : ∑ γ ∈ S, ∑ j, (φ (c i j)).coeff γ • v j = v i := by
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, h1]
  rw [← h2]
  exact Finset.sum_eq_zero fun γ _ => h0 γ i

variable [IsAlgClosed k] [Algebra.FiniteType k H] [IsReduced H]

/-- The restrictions of class functions to a torus. -/
def classRestriction : classFunctions k H →ₐ[k] AddMonoidAlgebra k X :=
  (φ : H →ₐ[k] AddMonoidAlgebra k X).comp (classFunctions k H).val

/-- The characters of a torus are integral over the class functions. -/
theorem isIntegral_classRestriction [IsDomain (AddMonoidAlgebra k X)]
    (hφ : Function.Surjective φ) : (classRestriction φ).toRingHom.IsIntegral := fun f => by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact (classRestriction φ).toRingHom.isIntegralElem_zero
  | add f g hf hg => exact hf.add _ hg
  | single γ r =>
    have := (Bialgebra.counitAlgHom k H).toRingHom.domain_nontrivial
    obtain ⟨M, hM⟩ := exists_isRoot_charpoly φ hφ AddMonoidAlgebra.span_isGroupLikeElem
      (AddMonoidAlgebra.isGroupLikeElem_single_one γ)
    obtain ⟨P, hP, -, hPm⟩ := Polynomial.lifts_and_degree_eq_and_monic
      (f := (classFunctions k H).val.toRingHom) (p := (coeffMatrix M).charpoly)
      ((Polynomial.lifts_iff_coeff_lifts _).2 fun n =>
        ⟨⟨_, charpoly_coeff_mem_classFunctions M n⟩, rfl⟩) (Matrix.charpoly_monic _)
    have h1 : (classRestriction φ).toRingHom.IsIntegralElem (AddMonoidAlgebra.single γ 1) := by
      refine ⟨P, hPm, ?_⟩
      rw [← Polynomial.eval_map]
      have h2 : P.map (classRestriction φ).toRingHom =
          ((coeffMatrix M).map (φ : H →ₐ[k] AddMonoidAlgebra k X)).charpoly := by
        change P.map ((φ : H →ₐ[k] AddMonoidAlgebra k X).toRingHom.comp
          (classFunctions k H).val.toRingHom) = _
        rw [← Polynomial.map_map, hP]
        exact (Matrix.charpoly_map _ _).symm
      rw [h2]
      exact hM
    have h3 : AddMonoidAlgebra.single γ r =
        (classRestriction φ).toRingHom (algebraMap k _ r) * AddMonoidAlgebra.single γ 1 := by
      change _ = classRestriction φ (algebraMap k _ r) * _
      rw [AlgHom.commutes, ← Algebra.smul_def]
      simp
    rw [h3]
    exact (RingHom.isIntegralElem_map _).mul _ h1

/-- The characteristic polynomial of a matrix of coefficients consists of class functions. -/
theorem charpoly_coeff_mem_classFunctions {N : ℕ} {c : Fin N → Fin N → H}
    (hc : FDComod.IsComatrix (k := k) c) (n : ℕ) :
    (Matrix.of c).charpoly.coeff n ∈ classFunctions k H := by
  refine mem_classFunctions.2 fun g => sub_eq_zero.1
    (OpenOrbit.eq_zero_of_forall_point (k := k) _ fun h => ?_)
  have hmap (f : H →ₐ[k] k) : f ((Matrix.of c).charpoly.coeff n) =
      ((Matrix.of c).map f).charpoly.coeff n :=
    ((congrArg (·.coeff n) (Matrix.charpoly_map (Matrix.of c) (f : H →+* k))).trans
      (Polynomial.coeff_map _ _)).symm
  have hconj (f : H) : h (pointConjugation g f) =
      (toConv g * toConv h * (toConv g)⁻¹).ofConv f := by
    rw [pointConjugation, AlgHom.comp_apply, apply_leftShift]
    exact apply_rightShift (pointInv g) (toConv g * toConv h).ofConv f
  rw [map_sub, sub_eq_zero, hconj, hmap, hmap, map_comatrix_convMul hc, map_comatrix_convMul hc,
    mul_assoc, Matrix.charpoly_mul_comm, mul_assoc, ← map_comatrix_convMul hc, inv_mul_cancel,
    map_comatrix_convOne hc, mul_one]

/-- **The eigenvalues of a point** are values of characters at a point of the torus. -/
theorem exists_character_eq_of_isRoot_charpoly {N : ℕ} {c : Fin N → Fin N → H}
    (hc : FDComod.IsComatrix (k := k) c) {x : H →ₐ[k] E} {s : AddMonoidAlgebra k X →ₐ[k] E}
    (hs : ∀ f ∈ classFunctions k H, s (φ f) = x f) {a : E}
    (ha : ((Matrix.of c).map x).charpoly.IsRoot a) :
    ∃ γ : X, a = s (AddMonoidAlgebra.single γ 1) := by
  have hmap (f : H →ₐ[k] E) (n : ℕ) : ((Matrix.of c).map f).charpoly.coeff n =
      f ((Matrix.of c).charpoly.coeff n) :=
    (congrArg (·.coeff n) (Matrix.charpoly_map (Matrix.of c) (f : H →+* E))).trans
      (Polynomial.coeff_map _ _)
  have h : ((Matrix.of c).map x).charpoly = ((Matrix.of c).map fun f => s (φ f)).charpoly :=
    Polynomial.ext fun n => ((hmap x n).trans
      (hs _ (charpoly_coeff_mem_classFunctions hc n)).symm).trans
        (hmap (s.comp (φ : H →ₐ[k] AddMonoidAlgebra k X)) n).symm
  exact exists_character_eq_of_isRoot φ hc s (h ▸ ha)

variable [IsAlgClosed E]

/-- **A point of the torus with the same class functions.** -/
theorem exists_torus_point [IsDomain (AddMonoidAlgebra k X)] (hφ : Function.Surjective φ)
    (hinj : ∀ f ∈ classFunctions k H, φ f = 0 → f = 0) (x : H →ₐ[k] E) :
    ∃ s : AddMonoidAlgebra k X →ₐ[k] E, ∀ f ∈ classFunctions k H, s (φ f) = x f := by
  obtain ⟨g, hg⟩ := exists_ringHom_comp_eq (isIntegral_classRestriction φ hφ)
    (x.comp (classFunctions k H).val).toRingHom fun f hf => by
      have h : f = 0 := Subtype.ext (hinj f.1 f.2 hf)
      exact h ▸ zero_mem _
  refine ⟨⟨g, fun r => ?_⟩, fun f hf => RingHom.congr_fun hg ⟨f, hf⟩⟩
  have h := RingHom.congr_fun hg (algebraMap k _ r)
  change g (classRestriction φ (algebraMap k _ r)) = x (algebraMap k H r) at h
  rwa [AlgHom.commutes, AlgHom.commutes] at h

end StatementNotions.GenusOne

end
