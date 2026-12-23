import Canon.Bridge.Proofs.QuantumLie.Antipode
import Canon.Lemmas.Links3.Proofs.QuantumGroup.RootDatum
import Canon.Lemmas.QuantumGroup.Presentation

/-!
# The quantum group of a root datum

For every root datum `R` the quantum group `Canon.QuantumGroup R q` is the official quantum group
`QuantumGroup.Uq` of the lattice data with the same simple roots, paired with the simple coroots
multiplied by the symmetrizers. The isomorphism keeps the generators `E i`, `F i` and `K γ`.

## Main definitions and results

* `latticeDatum R`: the lattice data; `exists_latticeDatum_eq_iff` says which ones arise.
* `quantumGroupEquiv R q`, with `quantumGroupEquiv_E`, `quantumGroupEquiv_F`,
  `quantumGroupEquiv_K`: the isomorphism.
-/

noncomputable section

namespace Published3.Links.RootDatum

open QuantumGroup

variable {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I} (R : Canon.RootDatum D X)

/-- The official lattice data of a root datum: the same simple roots, and the pairings
`γ ↦ d i * ⟨h_i, γ⟩` with them. -/
def latticeDatum : LatticeDatum (cartanDatum D) X :=
  LatticeDatum.mk R.root (fun i => (D.d i : ℤ) • coroot R i) fun i j => by
    simp [coroot_root, D.symmetrizable i j]

/-- The simple roots of the lattice data. -/
theorem latticeDatum_root (i : I) : (latticeDatum R).root i = R.root i := rfl

/-- The pairings of the lattice data with the simple roots. -/
theorem latticeDatum_pairing (i : I) (γ : X) :
    (latticeDatum R).pairing i γ = (D.d i : ℤ) * R.coroot i γ := rfl

/-- The lattice data that come from root data are those whose pairings with the `i`-th simple root
are divisible by the symmetrizer `d i`. -/
theorem exists_latticeDatum_eq_iff (L : LatticeDatum (cartanDatum D) X) :
    (∃ R : Canon.RootDatum D X, latticeDatum R = L) ↔ ∀ i γ, (D.d i : ℤ) ∣ L.pairing i γ := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨R, rfl⟩ i γ
    exact ⟨_, latticeDatum_pairing R i γ⟩
  · have hd : ∀ i, (D.d i : ℤ) ≠ 0 := fun i => by exact_mod_cast (D.d_pos i).ne'
    refine ⟨⟨L.root, fun i => (AddMonoidHom.mk' (fun γ => L.pairing i γ / D.d i) fun a b => by
      rw [map_add, Int.add_ediv_of_dvd_left (h i a)]).toIntLinearMap, fun i j => ?_⟩, ?_⟩
    · refine Int.ediv_eq_of_eq_mul_right (hd i) ?_
      rw [L.pairing_root, D.symmetrizable i j]
      rfl
    · refine Subtype.ext (Prod.ext rfl (funext fun i => AddMonoidHom.ext fun γ => ?_))
      exact Int.mul_ediv_cancel' (h i γ)

variable {k : Type*} [Field k] (q : kˣ)

/-- The map to the official quantum group that matches the generators. -/
private def toUq : Canon.QuantumGroup R q →ₐ[k] Uq k q (latticeDatum R) :=
  Canon.QuantumGroup.lift (Uq.E k q _) (Uq.F k q _) (Uq.K k q _) fun a b h => by
    cases h with
    | K_zero => exact Uq.K_zero
    | K_add γ δ => exact Uq.K_mul_K γ δ
    | K_mul_E γ i => exact Uq.K_mul_E γ i
    | K_mul_F γ i => exact Uq.K_mul_F γ i
    | E_mul_F_self i => exact Uq.E_mul_F_sub i
    | E_mul_F_ne i j h => exact Uq.E_mul_F_comm h
    | serre_E i j h =>
      exact (qSerre_eq_quantumSerre (cartanDatum D) q _ i j).symm.trans (Uq.qSerre_E h)
    | serre_F i j h =>
      exact (qSerre_eq_quantumSerre (cartanDatum D) q _ i j).symm.trans (Uq.qSerre_F h)

/-- The map from the official quantum group that matches the generators. -/
private def ofUq : Uq k q (latticeDatum R) →ₐ[k] Canon.QuantumGroup R q :=
  Uq.lift Canon.QuantumGroup.E Canon.QuantumGroup.F Canon.QuantumGroup.K
    Canon.QuantumGroup.K_zero Canon.QuantumGroup.K_mul_K Canon.QuantumGroup.K_mul_E
    Canon.QuantumGroup.K_mul_F Canon.QuantumGroup.E_mul_F_self
    (fun _ _ => Canon.QuantumGroup.E_mul_F_of_ne)
    (fun i j h => (qSerre_eq_quantumSerre (cartanDatum D) q _ i j).trans
      (Canon.QuantumGroup.quantumSerre_E h))
    fun i j h => (qSerre_eq_quantumSerre (cartanDatum D) q _ i j).trans
      (Canon.QuantumGroup.quantumSerre_F h)

private theorem toUq_E (i : I) : toUq R q (Canon.QuantumGroup.E i) = Uq.E k q _ i :=
  Canon.QuantumGroup.lift_E _ _ _ _ i

private theorem toUq_F (i : I) : toUq R q (Canon.QuantumGroup.F i) = Uq.F k q _ i :=
  Canon.QuantumGroup.lift_F _ _ _ _ i

private theorem toUq_K (γ : X) : toUq R q (Canon.QuantumGroup.K γ) = Uq.K k q _ γ :=
  Canon.QuantumGroup.lift_K _ _ _ _ γ

private theorem ofUq_E (i : I) : ofUq R q (Uq.E k q _ i) = Canon.QuantumGroup.E i :=
  Uq.lift_E _ _ _ _ _ _ _ _ _ _ _ i

private theorem ofUq_F (i : I) : ofUq R q (Uq.F k q _ i) = Canon.QuantumGroup.F i :=
  Uq.lift_F _ _ _ _ _ _ _ _ _ _ _ i

private theorem ofUq_K (γ : X) : ofUq R q (Uq.K k q _ γ) = Canon.QuantumGroup.K γ :=
  Uq.lift_K _ _ _ _ _ _ _ _ _ _ _ γ

/-- The isomorphism of the quantum groups that matches the generators. -/
def quantumGroupEquiv : Canon.QuantumGroup R q ≃ₐ[k] Uq k q (latticeDatum R) :=
  AlgEquiv.ofAlgHom (toUq R q) (ofUq R q)
    (Uq.hom_ext (fun i => (congrArg _ (ofUq_E R q i)).trans (toUq_E R q i))
      (fun i => (congrArg _ (ofUq_F R q i)).trans (toUq_F R q i))
      fun γ => (congrArg _ (ofUq_K R q γ)).trans (toUq_K R q γ))
    (Canon.QuantumGroup.algHom_ext (fun i => (congrArg _ (toUq_E R q i)).trans (ofUq_E R q i))
      (fun i => (congrArg _ (toUq_F R q i)).trans (ofUq_F R q i))
      fun γ => (congrArg _ (toUq_K R q γ)).trans (ofUq_K R q γ))

/-- The isomorphism keeps `E i`. -/
@[simp]
theorem quantumGroupEquiv_E (i : I) :
    quantumGroupEquiv R q (Canon.QuantumGroup.E i) = Uq.E k q (latticeDatum R) i :=
  toUq_E R q i

/-- The isomorphism keeps `F i`. -/
@[simp]
theorem quantumGroupEquiv_F (i : I) :
    quantumGroupEquiv R q (Canon.QuantumGroup.F i) = Uq.F k q (latticeDatum R) i :=
  toUq_F R q i

/-- The isomorphism keeps `K γ`. -/
@[simp]
theorem quantumGroupEquiv_K (γ : X) :
    quantumGroupEquiv R q (Canon.QuantumGroup.K γ) = Uq.K k q (latticeDatum R) γ :=
  toUq_K R q γ

end Published3.Links.RootDatum
