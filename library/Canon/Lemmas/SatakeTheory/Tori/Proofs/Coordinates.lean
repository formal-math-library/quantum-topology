import Canon.Lemmas.LanglandsTheory.Tori.Proofs.LocalSystemsProduct

/-!
# Coordinates of a split torus

An identification of the functions on a torus with the group algebra of `ℤ^r` gives `r`
homomorphisms to the multiplicative group. The points of the torus are the pairs of the first
coordinate and a point of the torus of the remaining ones.

## Main definitions

* `SatakeTheory.Tori.coordinate`: the coordinates;
* `SatakeTheory.Tori.remaining`: the homomorphism to the torus of the coordinates but the first.

## Main results

* `SatakeTheory.Tori.coordinate_succ`: the coordinates of the remaining torus.
* `SatakeTheory.Tori.bijective_pointsPair_coordinate`: points are pairs.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry HopfAlgebra LanglandsTheory

namespace SatakeTheory.Tori

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H] {r : ℕ}

/-- The homomorphism to the multiplicative group given by a coordinate, on functions. -/
def coordinate (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) (i : Fin r) :
    AddMonoidAlgebra k ℤ →ₐc[k] H :=
  (e.symm : AddMonoidAlgebra k (Fin r → ℤ) →ₐc[k] H).comp
    (AddMonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.single (fun _ => ℤ) i))

/-- The integral vectors whose first entry vanishes. -/
def consZero (r : ℕ) : (Fin r → ℤ) →+ (Fin (r + 1) → ℤ) where
  toFun x := Fin.cons 0 x
  map_zero' := by
    ext i
    exact Fin.cases rfl (fun _ => rfl) i
  map_add' x y := by
    ext i
    exact Fin.cases rfl (fun _ => rfl) i

/-- The homomorphism to the torus of the coordinates but the first, on functions. -/
def remaining (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin (r + 1) → ℤ)) :
    AddMonoidAlgebra k (Fin r → ℤ) →ₐc[k] H :=
  (e.symm : AddMonoidAlgebra k (Fin (r + 1) → ℤ) →ₐc[k] H).comp
    (AddMonoidAlgebra.mapDomainBialgHom k (consZero r))

/-- The later coordinates are the coordinates of the remaining torus. -/
theorem coordinate_succ (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin (r + 1) → ℤ)) (i : Fin r) :
    coordinate e i.succ = (remaining e).comp (coordinate (BialgEquiv.refl k _) i) := by
  have h : AddMonoidHom.single (fun _ : Fin (r + 1) => ℤ) i.succ =
      (consZero r).comp (AddMonoidHom.single (fun _ => ℤ) i) := by
    ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [consZero]
    · simp [consZero, Pi.single_apply]
  rw [coordinate, h, AddMonoidAlgebra.mapDomainBialgHom_comp]
  rfl

/-- Precomposition with a composite of homomorphisms of groups, on points. -/
theorem pointsPrecomp_comp {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
    [HopfAlgebra k H₂] (π : H₁ →ₐc[k] H) (ρ : H₂ →ₐc[k] H₁) (R : CommAlgCat.{u} k)
    (p : Points k H R) : pointsPrecomp (π.comp ρ) R p = pointsPrecomp ρ R (pointsPrecomp π R p) :=
  Units.ext rfl

/-- An isomorphism of groups is bijective on points. -/
theorem bijective_pointsPrecomp {H₁ : Type u} [CommRing H₁] [HopfAlgebra k H₁] (ε : H₁ ≃ₐc[k] H)
    (R : CommAlgCat.{u} k) : Function.Bijective (pointsPrecomp (ε : H₁ →ₐc[k] H) R) := by
  refine Function.bijective_iff_has_inverse.2 ⟨pointsPrecomp (ε.symm : H →ₐc[k] H₁) R,
    fun p => HopfPoint.ext fun a => ?_, fun p => HopfPoint.ext fun a => ?_⟩
  · exact congrArg p.1.ofConv (ε.apply_symm_apply a)
  · exact congrArg p.1.ofConv (ε.symm_apply_apply a)

/-- The integral vectors as pairs of a number and a vector, on group algebras. -/
def consEquiv (k : Type u) [CommRing k] (r : ℕ) :
    AddMonoidAlgebra k (ℤ × (Fin r → ℤ)) ≃ₐc[k] AddMonoidAlgebra k (Fin (r + 1) → ℤ) :=
  let E := (Fin.consLinearEquiv ℤ fun _ : Fin (r + 1) => ℤ).toAddEquiv
  BialgEquiv.ofBialgHom (AddMonoidAlgebra.mapDomainBialgHom k E.toAddMonoidHom)
    (AddMonoidAlgebra.mapDomainBialgHom k E.symm.toAddMonoidHom)
    (by rw [← AddMonoidAlgebra.mapDomainBialgHom_comp, ← AddMonoidAlgebra.mapDomainBialgHom_id]
        exact congrArg _ (AddMonoidHom.ext E.apply_symm_apply))
    (by rw [← AddMonoidAlgebra.mapDomainBialgHom_comp, ← AddMonoidAlgebra.mapDomainBialgHom_id]
        exact congrArg _ (AddMonoidHom.ext E.symm_apply_apply))

/-- **A point of a split torus is its first coordinate and a point of the remaining torus.** -/
theorem bijective_pointsPair_coordinate (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin (r + 1) → ℤ))
    (R : CommAlgCat.{u} k) :
    Function.Bijective fun p : Points k H R =>
      (pointsPrecomp (coordinate e 0) R p, pointsPrecomp (remaining e) R p) := by
  let ε := (consEquiv k r).trans e.symm
  have h₀ : coordinate e 0 = (ε : _ →ₐc[k] H).comp
      (AddMonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.inl ℤ (Fin r → ℤ))) := by
    have h : AddMonoidHom.single (fun _ : Fin (r + 1) => ℤ) 0 =
        (Fin.consLinearEquiv ℤ fun _ : Fin (r + 1) => ℤ).toAddEquiv.toAddMonoidHom.comp
          (AddMonoidHom.inl ℤ (Fin r → ℤ)) := by
      ext j
      exact Fin.cases (by simp) (fun j => by simp) j
    rw [coordinate, h, AddMonoidAlgebra.mapDomainBialgHom_comp]
    rfl
  have h₁ : remaining e = (ε : _ →ₐc[k] H).comp
      (AddMonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.inr ℤ (Fin r → ℤ))) := by
    have h : consZero r =
        (Fin.consLinearEquiv ℤ fun _ : Fin (r + 1) => ℤ).toAddEquiv.toAddMonoidHom.comp
          (AddMonoidHom.inr ℤ (Fin r → ℤ)) := rfl
    rw [remaining, h, AddMonoidAlgebra.mapDomainBialgHom_comp]
    rfl
  simp only [h₀, h₁, pointsPrecomp_comp]
  exact (bijective_pointsPair_characters ℤ (Fin r → ℤ) R).comp (bijective_pointsPrecomp ε R)

end SatakeTheory.Tori

end
