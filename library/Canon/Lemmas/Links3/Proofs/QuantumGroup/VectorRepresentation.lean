import Canon.Lemmas.QuantumGroup.RankOneVectorRep
import Canon.Lemmas.QuantumGroup.SigmaExistence
import Canon.Lemmas.QuantumGroup.Uqsl2Relations

/-!
# The vector representation of quantum `𝔰𝔩₂`

`QuantumGroup.Uq.vectorRep` represents the quantum group of `𝔰𝔩₂` with the torus of the weight
lattice, whose parameter is `q` to the power of the symmetrizer `d = 2 (m + 1)`.  The published
`QuantumGroup.Uqsl2.standardRep` represents the algebra on `E`, `F` and `K = K_α`, the torus of the
root lattice.  The first is the extension of the second in which the element `K_ω` of the
fundamental weight acts by `q ^ (m + 1)` and its inverse.

## Main results

* `Published3.Links.VectorRepresentation.exists_algHom_vectorRep_eq`: the restriction.
* `Published3.Links.VectorRepresentation.exists_algHom_eq_vectorRep_iff`: the extension.
-/

namespace Published3.Links.VectorRepresentation

open QuantumGroup

variable {k : Type*} [Field k] {q : kˣ} {m : ℕ} (hq : (q : k) ^ (4 * (m + 1)) ≠ 1)

/-- There is an algebra map from `U_{q'}(𝔰𝔩₂)`, `q' = q ^ (2 (m + 1))`, to the quantum group with
the torus of the weight lattice that keeps `E` and `F` and sends `K` to `K_α`, where the simple root
`α` is twice the fundamental weight, and along it the vector representation is the standard
representation. -/
theorem exists_algHom_vectorRep_eq :
    ∃ j : Uqsl2 (q ^ (2 * (m + 1))) →ₐ[k]
        Uq k q (LatticeDatum.weightLattice (CartanDatum.rankOneFin (2 * m + 1))),
      j (UqAt.gen _ _ _ (.E ())) = Uq.E k q _ 0 ∧ j (UqAt.gen _ _ _ (.F ())) = Uq.F k q _ 0 ∧
        j (UqAt.gen _ _ _ (.K ())) = Uq.K k q _ (fun _ => 2) ∧
        ∀ x, Matrix.toLin' (Uq.vectorRep k q m hq (j x)) = Uqsl2.standardRep _ x := by
  have hp : q ^ (LatticeDatum.weightLattice (CartanDatum.rankOneFin (2 * m + 1))).pairing 0
      (fun _ => 2) = (q ^ (2 * (m + 1))) ^ 2 := by
    rw [LatticeDatum.weightLattice_pairing, CartanDatum.rankOneFin_d, ← pow_mul, ← zpow_natCast]
    congr 1
  have hr : (LatticeDatum.weightLattice (CartanDatum.rankOneFin (2 * m + 1))).root 0 =
      fun _ => 2 := funext fun i => by
    rw [LatticeDatum.weightLattice_root, Subsingleton.elim i 0]
    rfl
  obtain ⟨j, hE, hF, hK, hK'⟩ := Uqsl2.Presentation.exists_algHom (q ^ (2 * (m + 1)))
    (Uq.E k q (LatticeDatum.weightLattice (CartanDatum.rankOneFin (2 * m + 1))) 0)
    (Uq.F k q _ 0) (Uq.K k q _ (fun _ => 2)) (Uq.K k q _ (-fun _ => 2))
    (Uq.K_mul_K_neg _) (Uq.K_neg_mul_K _)
    ((Uq.K_mul_E _ _).trans (by rw [hp])) ((Uq.K_mul_F _ _).trans (by rw [zpow_neg, hp])) (by
      rw [Uq.E_mul_F_sub, smul_smul, hr]
      refine (congrArg (· • _) ?_).trans (one_smul k _)
      refine mul_inv_cancel₀ ?_
      have h2 : (q : k) ^ (2 * (m + 1)) - ((q : k) ^ (2 * (m + 1)))⁻¹ ≠ 0 :=
        Uq.pow_symmetrizer_sub_inv_ne_zero k q m hq
      simpa using h2)
  refine ⟨j, hE, hF, hK, fun x => DFunLike.congr_fun (Uqsl2.Presentation.algHom_ext _
    (S := (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) k ≃ₐ[k] _).toAlgHom.comp
      ((Uq.vectorRep k q m hq).comp j)) (T := Uqsl2.standardRep _) fun g => ?_) x⟩
  rw [Uqsl2.standardRep_gen]
  refine congrArg Matrix.toLin' ?_
  change Uq.vectorRep k q m hq (j _) = _
  have hv : ((q ^ (((m : ℤ) + 1) * 2) : kˣ) : k) = ((q ^ (2 * (m + 1)) : kˣ) : k) := by
    rw [← zpow_natCast]
    congr 2
    push_cast
    ring
  rcases g with i | i | i | i
  · rw [hE, Uq.vectorRep_E]
    rfl
  · rw [hF, Uq.vectorRep_F]
    rfl
  · rw [hK, Uq.vectorRep_K]
    simp [Uq.vectorK, Uqsl2.standardMatrix, hv]
  · rw [hK', Uq.vectorRep_K]
    simp [Uq.vectorK, Uqsl2.standardMatrix, hv]

/-- A representation by matrices of the quantum group with the torus of the weight lattice is
determined by the matrices of `E`, `F` and of the element `K_ω` of the fundamental weight. -/
theorem algHom_ext {ρ σ : Uq k q (LatticeDatum.weightLattice
      (CartanDatum.rankOneFin (2 * m + 1))) →ₐ[k] Matrix (Fin 2) (Fin 2) k}
    (hE : ρ (Uq.E k q _ 0) = σ (Uq.E k q _ 0)) (hF : ρ (Uq.F k q _ 0) = σ (Uq.F k q _ 0))
    (hK : ρ (Uq.K k q _ fun _ => 1) = σ (Uq.K k q _ fun _ => 1)) : ρ = σ := by
  let f (τ : Uq k q (LatticeDatum.weightLattice (CartanDatum.rankOneFin (2 * m + 1))) →ₐ[k]
      Matrix (Fin 2) (Fin 2) k) : Multiplicative ℤ →* Matrix (Fin 2) (Fin 2) k :=
    { toFun := fun n => τ (Uq.K k q _ fun _ => n.toAdd)
      map_one' := (congrArg τ Uq.K_zero).trans (map_one τ)
      map_mul' := fun a b => (congrArg τ (Uq.K_mul_K _ _).symm).trans (map_mul τ _ _) }
  have h : f ρ = f σ := MonoidHom.ext_mint hK
  refine Uq.hom_ext (fun i => Subsingleton.elim 0 i ▸ hE) (fun i => Subsingleton.elim 0 i ▸ hF)
    fun μ => ?_
  rw [show μ = fun _ => μ 0 from funext fun i => congrArg μ (Subsingleton.elim i 0)]
  exact DFunLike.congr_fun h (Multiplicative.ofAdd (μ 0))

include hq in
/-- **The vector representation is an extension of the standard representation**: it is the one in
which the element `K_ω` of the fundamental weight `ω = α / 2` acts on the two basis vectors by
`q ^ (m + 1)`, a square root of the parameter `q'`, and by its inverse. -/
theorem exists_algHom_eq_vectorRep_iff :
    ∃ j : Uqsl2 (q ^ (2 * (m + 1))) →ₐ[k]
        Uq k q (LatticeDatum.weightLattice (CartanDatum.rankOneFin (2 * m + 1))),
      j (UqAt.gen _ _ _ (.E ())) = Uq.E k q _ 0 ∧ j (UqAt.gen _ _ _ (.F ())) = Uq.F k q _ 0 ∧
        j (UqAt.gen _ _ _ (.K ())) = Uq.K k q _ (fun _ => 2) ∧
        ∀ ρ, ρ = Uq.vectorRep k q m hq ↔
          (∀ x, Matrix.toLin' (ρ (j x)) = Uqsl2.standardRep _ x) ∧
            ρ (Uq.K k q _ fun _ => 1) =
              !![((q ^ (m + 1) : kˣ) : k), 0; 0, (((q ^ (m + 1))⁻¹ : kˣ) : k)] := by
  obtain ⟨j, hE, hF, hK, hj⟩ := exists_algHom_vectorRep_eq hq
  have hω : Uq.vectorRep k q m hq (Uq.K k q _ fun _ => 1) =
      !![((q ^ (m + 1) : kˣ) : k), 0; 0, (((q ^ (m + 1))⁻¹ : kˣ) : k)] := by
    rw [Uq.vectorRep_K, Uq.vectorK, mul_one, zpow_neg]
    norm_cast
  refine ⟨j, hE, hF, hK, fun ρ => ⟨fun h => h ▸ ⟨hj, hω⟩, fun h => ?_⟩⟩
  have hρ (x) : ρ (j x) = Uq.vectorRep k q m hq (j x) :=
    Matrix.toLin'.injective ((h.1 x).trans (hj x).symm)
  exact algHom_ext (hE ▸ hρ _) (hF ▸ hρ _) (h.2.trans hω.symm)

end Published3.Links.VectorRepresentation
