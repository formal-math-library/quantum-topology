import Canon.Lemmas.MainEquivalence.Frame.CharacteristicRules

/-!
# Frames over isomorphic rings

## Main definition and result

* `DifferentialFrame.ofRingEquiv`: a frame over an isomorphic ring of functions.
* `DifferentialFrame.isCharacteristic_ofRingEquiv_iff`: its covectors.
-/

noncomputable section

namespace DifferentialFrame

variable {R R' D : Type*} [CommRing R] [CommRing R'] [Ring D] {n : ℕ}

/-- A frame over an isomorphic ring. -/
def ofRingEquiv (Φ : DifferentialFrame R D n) (e : R' ≃+* R) : DifferentialFrame R' D n where
  coeff := Φ.coeff.comp e.toRingHom
  der i := Derivation.mk' ((e.symm.toAddMonoidHom.comp
      ((Φ.der i).toLinearMap.toAddMonoidHom.comp e.toAddMonoidHom)).toIntLinearMap) fun a b => by
    change e.symm (Φ.der i (e (a * b))) = a * e.symm (Φ.der i (e b)) + b * e.symm (Φ.der i (e a))
    simp
  op := Φ.op
  op_commute := Φ.op_commute
  op_coeff i f := by
    change Φ.op i * Φ.coeff (e f) = Φ.coeff (e f) * Φ.op i + Φ.coeff (e (e.symm (Φ.der i (e f))))
    rw [Φ.op_coeff, e.apply_symm_apply]
  normalForm_bijective := by
    convert Φ.normalForm_bijective.comp (MvPolynomial.mapEquiv (Fin n) e).bijective using 1
    funext p
    induction p using MvPolynomial.induction_on' with
    | monomial m a =>
      simp only [Function.comp_apply, MvPolynomial.mapEquiv_apply, MvPolynomial.map_monomial]
      unfold normalFormHom
      erw [AddMonoidAlgebra.liftNC_single, AddMonoidAlgebra.liftNC_single]
      rfl
    | add p q hp hq =>
      simp only [Function.comp_apply, map_add] at hp hq ⊢
      rw [hp, hq]

/-- Covectors in terms of a frame over an isomorphic ring. -/
theorem isCharacteristic_ofRingEquiv_iff {Φ : DifferentialFrame R D n} {e : R' ≃+* R} {M K : Type*}
    [AddCommGroup M] [Module D M] [CommRing K] [IsDomain K] {q : R →+* K} {η : Fin n → K} :
    (Φ.ofRingEquiv e).IsCharacteristic M (q.comp e.toRingHom) η ↔ Φ.IsCharacteristic M q η := by
  refine ⟨fun h => ?_, fun h => h.restrict (δ := .id D) (fun _ => rfl) (fun _ => rfl)
    fun _ _ => rfl⟩
  have h₁ := h.restrict (Ψ := Φ) (σ := e.symm.toRingHom) (δ := .id D)
    (fun r => congrArg Φ.coeff (e.apply_symm_apply r).symm) (fun _ => rfl) fun _ _ => rfl
  rwa [RingHom.comp_assoc, show e.toRingHom.comp e.symm.toRingHom = .id R from
    e.toRingHom_comp_symm_toRingHom] at h₁

end DifferentialFrame

end
