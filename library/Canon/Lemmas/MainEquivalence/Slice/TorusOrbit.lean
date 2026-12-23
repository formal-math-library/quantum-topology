import Canon.Lemmas.MainEquivalence.Slice.MapAction

/-!
# The orbit of a point under a torus

Let a torus act on the maps from a point `A` of a prestack in groupoids.  Over the functions on the
torus the universal point of the torus moves the constant map from `A`.  At the neutral element of
the torus this family of maps is the identity.

## Main results

* `MainEquivalence.MapAction.exists_orbit`
-/

universe u

open CategoryTheory DerivedGeometry

noncomputable section

namespace MainEquivalence

variable {k : Type u} [CommRing k] {P : ClassicalPrestack k} {A : P.obj} {Λ : Type u}
  [AddCommGroup Λ]

/-- **The orbit of a point** under a torus: over the functions on the torus the universal point of
the torus moves the constant map. -/
theorem MapAction.exists_orbit (T : MapAction P A Λ) :
    ∃ (B : P.obj) (t : Multiplicative Λ →* P.p.obj B) (m : A ⟶ B) (i : B ⟶ A),
      (Function.Bijective fun c : Λ →₀ P.p.obj A =>
        c.sum fun l a => (P.p.map m).hom a * t (.ofAdd l)) ∧
      (∀ l, (P.p.map i).hom (t l) = 1) ∧ m ≫ i = 𝟙 A ∧ T.move t m ≫ i = 𝟙 A := by
  obtain ⟨B, e, m, hm⟩ := P.exists_lift_equiv A
    (AddMonoidAlgebra.singleZeroAlgHom (R := k) (A := P.p.obj A) (M := Λ))
  let ε : AddMonoidAlgebra (P.p.obj A) Λ →ₐ[k] P.p.obj A :=
    (AddMonoidAlgebra.lift (P.p.obj A) (P.p.obj A) Λ 1).restrictScalars k
  have hε (l : Λ) (a : P.p.obj A) : ε (.single l a) = a :=
    (AddMonoidAlgebra.lift_single (1 : Multiplicative Λ →* P.p.obj A) l a).trans (by simp)
  obtain ⟨i, hi, hmi⟩ := P.exists_comp_eq m (𝟙 A) e AlgEquiv.refl ε fun a => by
    rw [hm, P.p.map_id]
    exact (hε 0 a).symm
  let t : Multiplicative Λ →* P.p.obj B :=
    e.symm.toMulEquiv.toMonoidHom.comp (AddMonoidAlgebra.of _ Λ)
  have ht (l) : e (t l) = .single l.toAdd 1 := e.apply_symm_apply _
  have hit (l) : (P.p.map i).hom (t l) = 1 := (hi _).trans ((congrArg ε (ht l)).trans (hε _ 1))
  refine ⟨B, t, m, i, ?_, hit, hmi, ?_⟩
  · refine (Function.Bijective.of_comp_iff' e.bijective _).1 ((congrArg Function.Bijective
      (funext fun c => ?_)).mpr (AddMonoidAlgebra.coeffEquiv (M := Λ)).symm.bijective)
    refine (map_finsuppSum e c _).trans (Eq.trans (Finset.sum_congr rfl fun l _ => ?_)
      (AddMonoidAlgebra.sum_coeff_single (.ofCoeff c)))
    refine (map_mul e _ _).trans ((congrArg₂ (· * ·) (hm (c l)) (ht _)).trans ?_)
    exact (AddMonoidAlgebra.single_mul_single ..).trans (by simp)
  · rw [T.move_comp, hmi]
    exact (congrArg (T.move · (𝟙 A)) (MonoidHom.ext hit)).trans (T.one_move _)

end MainEquivalence
