import Canon.Lemmas.QuantumGroup.ClusterRealisation.CartanShift
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HahnImplementation
import Canon.Lemmas.QuantumGroup.ClusterRealisation.QuasiRImage
import Canon.Lemmas.QuantumTorus.FlipRelations

/-!
# An algebra containing the Cartan factor

The shift of exponents by the Cartan factor is an automorphism of the lattice that keeps the form:
the images of the `K i` pair trivially among themselves, so it is unipotent. Hence `Ad_𝒦` is an
automorphism of `D_n ⊗ D_n`, and the completion lies in an algebra in which it is the conjugation
by an invertible element.

## Main results

* `form_cartanShift`: the shift keeps the form.
* `exists_cartanFactor_extension`: the algebra and the invertible element.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster Skein

variable {n : ℕ}

/-- The images of the `K i` on an exponent are the Cartan matrix at its weight. -/
theorem form_exponentK_eq (x : DiscVertex n → ℤ) (m : Fin n) :
    quiverForm (discMatrix n) (exponentK m) x = ∑ l, CartanMatrix.A n m l * pathWeight n x l := by
  obtain ⟨w, hw⟩ := exists_weight x
  rw [pathWeight_eq hw]
  exact hw m

/-- The images of the `K' i` on an exponent are minus the Cartan matrix at its weight. -/
theorem form_exponentK'_eq (x : DiscVertex n → ℤ) (m : Fin n) :
    quiverForm (discMatrix n) (exponentK' m) x =
      -∑ l, CartanMatrix.A n m l * pathWeight n x l := by
  have h := form_exponentK_add_exponentK' m x
  rw [map_add, AddMonoidHom.add_apply, ← form_exponentK_eq] at *
  omega

/-- A whole path has no weight. -/
theorem pathWeight_exponentK (i : Fin n) : pathWeight n (exponentK i) = 0 := by
  rw [exponentK, pathWeight_pathExponent false i le_rfl, pieceWeight, if_neg (by omega)]

/-- A whole path on the other side has no weight. -/
theorem pathWeight_exponentK' (i : Fin n) : pathWeight n (exponentK' i) = 0 := by
  rw [exponentK', pathWeight_pathExponent true i.rev le_rfl, pieceWeight, if_neg (by omega)]

/-- Moving two exponents along paths `κ` that have no weight and pair with every exponent through
`± A`: the change of the form. -/
theorem form_add_sum_smul {κ : Fin n → DiscVertex n → ℤ} {ε : ℤ}
    (hκ : ∀ m x, quiverForm (discMatrix n) (κ m) x =
      ε * ∑ l, CartanMatrix.A n m l * pathWeight n x l)
    (h0 : ∀ m, pathWeight n (κ m) = 0) (c d : Fin n → ℤ) (x y : DiscVertex n → ℤ) :
    quiverForm (discMatrix n) (x + ∑ i, c i • κ i) (y + ∑ i, d i • κ i) =
      quiverForm (discMatrix n) x y +
        ε * ∑ m, ∑ l, CartanMatrix.A n m l * (c m * pathWeight n y l - d m * pathWeight n x l) := by
  have hκ' : ∀ m z, quiverForm (discMatrix n) z (κ m) =
      -(ε * ∑ l, CartanMatrix.A n m l * pathWeight n z l) := fun m z => by
    rw [form_discMatrix_swap, hκ]
  simp only [map_add, AddMonoidHom.add_apply, map_sum, AddMonoidHom.finsetSum_apply, map_zsmul,
    AddMonoidHom.smul_apply, hκ, hκ', h0, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, smul_eq_mul, add_zero]
  simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
  simp only [mul_left_comm, sub_eq_add_neg, add_assoc]

/-- Pairing two vectors through the Cartan matrix is symmetric. -/
theorem sum_cartanA_comm (c d : Fin n → ℤ) :
    ∑ m, ∑ l, CartanMatrix.A n m l * (c m * d l) =
      ∑ m, ∑ l, CartanMatrix.A n m l * (d m * c l) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
  rw [cartanA_comm, mul_comm (c l)]

/-- The shift by the Cartan factor keeps the form. -/
theorem form_cartanShift (x y : DiscVertex n ⊕ DiscVertex n → ℤ) :
    quiverForm (doubleMatrix n) (cartanShift x) (cartanShift y) =
      quiverForm (doubleMatrix n) x y := by
  conv_rhs => rw [← Sum.elim_comp_inl_inr x, ← Sum.elim_comp_inl_inr y, form_doubleMatrix]
  rw [cartanShift_eq, cartanShift_eq, form_doubleMatrix]
  simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← neg_smul]
  rw [form_add_sum_smul (fun m z => (form_exponentK_eq z m).trans (one_mul _).symm)
      pathWeight_exponentK,
    form_add_sum_smul (fun m z => (form_exponentK'_eq z m).trans (neg_one_mul _).symm)
      pathWeight_exponentK']
  simp only [neg_mul, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [sum_cartanA_comm (pathWeight n (y ∘ Sum.inl)) (pathWeight n (x ∘ Sum.inr)),
    sum_cartanA_comm (pathWeight n (y ∘ Sum.inr)) (pathWeight n (x ∘ Sum.inl))]
  ring

/-- The shift by the Cartan factor is one to one and onto. -/
theorem cartanShift_bijective : Function.Bijective (cartanShift (n := n)) := by
  have hW : ∀ c : Fin n → ℤ, pathWeight n (∑ i, c i • exponentK i) = 0 ∧
      pathWeight n (∑ i, c i • exponentK' i) = 0 := fun c => by
    simp only [map_sum, map_zsmul, pathWeight_exponentK, pathWeight_exponentK', smul_zero,
      Finset.sum_const_zero, and_self]
  refine Function.bijective_iff_has_inverse.2 ⟨fun x => Sum.elim
    (x ∘ Sum.inl + ∑ i, pathWeight n (x ∘ Sum.inr) i • exponentK i)
    (x ∘ Sum.inr - ∑ j, pathWeight n (x ∘ Sum.inl) j • exponentK' j), fun x => ?_, fun x => ?_⟩ <;>
  · simp only [cartanShift_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, map_add, map_sub,
      (hW _).1, (hW _).2, add_zero, sub_zero, sub_add_cancel, add_sub_cancel_right,
      Sum.elim_comp_inl_inr]

variable {k : Type*} [Field k] (v : kˣ)

/-- Conjugation by the Cartan factor, as an algebra automorphism of `D_n ⊗ D_n`. -/
theorem exists_algEquiv_eq_adCartan :
    ∃ σ : DoubleTorus k v n ≃ₐ[k] DoubleTorus k v n, ∀ x, σ x = adCartan v x := by
  let C : (DiscVertex n ⊕ DiscVertex n → ℤ) ≃+ (DiscVertex n ⊕ DiscVertex n → ℤ) :=
    AddEquiv.ofBijective (AddMonoidHom.mk' cartanShift cartanShift_add) cartanShift_bijective
  let σ : DoubleTorus k v n ≃ₐ[k] DoubleTorus k v n :=
    QuantumTorus.FractionField.mapEquiv (R := k) (q := v) C form_cartanShift
  refine ⟨σ, fun x => DFunLike.congr_fun ((QuantumTorus.basis v (quiverForm (doubleMatrix n))).ext
    (f₁ := σ.toLinearMap) (f₂ := adCartan v) fun a => ?_) x⟩
  rw [adCartan, Module.Basis.constr_basis]
  simp only [AlgEquiv.toLinearMap_apply, QuantumTorus.basis_apply, σ]
  exact (QuantumTorus.FractionField.mapEquiv_e _ _ a).trans rfl

universe u

/-- The completion of `D_n ⊗ D_n` lies in an algebra in which conjugation by the Cartan factor is
the conjugation by an invertible element. -/
theorem exists_cartanFactor_extension {k : Type u} [Field k] (v : kˣ) (n : ℕ) :
    ∃ (S : Type u) (_ : Ring S) (_ : Algebra k S) (j : Completion k v n →ₐ[k] S) (R₀ : Sˣ),
      Function.Injective j ∧ ∀ x : DoubleTorus k v n, (R₀ : S) * j (toCompletion v x) =
        j (toCompletion v (adCartan v x)) * R₀ := by
  obtain ⟨σ, hσ⟩ := exists_algEquiv_eq_adCartan (n := n) v
  obtain ⟨S, i1, i2, j, R₀, hj, h⟩ :=
    QuasiRFactorisation.exists_conjugation_extends _ (totalDegree n) σ
  exact ⟨S, i1, i2, j, R₀, hj, fun x => by rw [← hσ, toCompletion_eq_torusToHahn]; exact h x⟩

end QuantumGroup.ClusterRealisation
