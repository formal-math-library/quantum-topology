import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedPoints
import Canon.MainEquivalence.ParabolicStack

/-!
# Functions under conjugation by a one-parameter group

A function on an affine group is a sum of parts of different weights under conjugation by a
one-parameter group of a torus.  On the attractor the parts of negative weight vanish, and the
invariant part comes from the Levi subgroup.

## Main definitions

* `MainEquivalence.innerPart`: the parts of a function.
* `MainEquivalence.oneParameterPoint`: the universal point of the one-parameter group.

## Main results

* `MainEquivalence.mk_innerPart_eq_zero`: the parts of negative weight vanish on the attractor.
* `MainEquivalence.IsLeviDatum.apply_innerPart_zero`: the invariant part, on the attractor.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra SatakeTheory SatakeTheory.Parabolic
open LaurentPolynomial (T)
open scoped TensorProduct

namespace MainEquivalence

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]

section Inner

variable (φ : H →ₐc[k] AddMonoidAlgebra k Λ) (l : Λ →+ ℤ)

/-- The part of a function of a given weight under conjugation by a one-parameter group. -/
def innerPart (n : ℤ) : H →ₗ[k] H :=
  Finsupp.lapply n ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap ∘ₗ
    (pointHom (orbit (innerAction φ) l (universalPoint k H))).toLinearMap

variable {φ l}

theorem innerPart_of_mem {x : Λ} {f : H} (hf : f ∈ (innerAction φ).grading x) (n : ℤ) :
    innerPart φ l n f = if l x = n then f else 0 := by
  change AddMonoidAlgebra.coeff (pointHom (orbit (innerAction φ) l (universalPoint k H)) f) n = _
  rw [pointHom_orbit_of_mem _ _ _ hf, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rfl

/-- The parts of a function under conjugation, in terms of the orbit of a point. -/
theorem apply_innerPart {R : Type u} [CommRing R] [Algebra k R] (ψ : H →ₐ[k] R) (n : ℤ) (f : H) :
    ψ (innerPart φ l n f) = AddMonoidAlgebra.coeff
      (pointHom (orbit (innerAction φ) l (Points.ofAlgHom k H ψ)) f) n := by
  refine LinearMap.congr_fun (linearMap_ext_grading (innerAction φ)
    (f := ψ.toLinearMap ∘ₗ innerPart φ l n) (g := Finsupp.lapply n ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap ∘ₗ
        (pointHom (orbit (innerAction φ) l (Points.ofAlgHom k H ψ))).toLinearMap)
          fun x f hf => ?_) f
  change ψ (innerPart φ l n f) = AddMonoidAlgebra.coeff
    (pointHom (orbit (innerAction φ) l (Points.ofAlgHom k H ψ)) f) n
  rw [innerPart_of_mem hf, pointHom_orbit_of_mem _ _ _ hf, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · rfl
  · exact map_zero ψ

/-- The invariant part of a function whose restriction is invariant. -/
theorem apply_innerPart_zero_of_eq {R : Type u} [CommRing R] [Algebra k R] {ψ : H →ₐ[k] R} {f : H}
    (h : pointHom (orbit (innerAction φ) l (Points.ofAlgHom k H ψ)) f = LaurentPolynomial.C (ψ f)) :
    ψ (innerPart φ l 0 f) = ψ f := by
  rw [apply_innerPart, h]
  exact Finsupp.single_eq_same

/-- The limit of a function on the attractor is its invariant part. -/
theorem limitHom_eq_mk_innerPart (f : H) :
    limitHom (innerAction φ) l f = Ideal.Quotient.mk _ (innerPart φ l 0 f) := by
  refine LinearMap.congr_fun (linearMap_ext_grading (innerAction φ)
    (f := (limitHom (innerAction φ) l).toLinearMap) (g := (Ideal.Quotient.mkₐ k
      (attractorIdeal (innerAction φ) l)).toLinearMap ∘ₗ innerPart φ l 0) fun x f hf => ?_) f
  change limitHom (innerAction φ) l f = Ideal.Quotient.mk _ (innerPart φ l 0 f)
  rw [innerPart_of_mem hf]
  split_ifs with h
  · exact limitHom_of_mem _ _ hf h
  · rw [map_zero]
    exact limitHom_eq_zero _ _ (Ideal.subset_span ⟨x, h, hf⟩)

/-- No function on the attractor has a negative weight under conjugation. -/
theorem mk_innerPart_eq_zero {n : ℤ} (hn : n < 0) (f : H) :
    Ideal.Quotient.mk (attractorIdeal (innerAction φ) l) (innerPart φ l n f) = 0 := by
  refine LinearMap.congr_fun (linearMap_ext_grading (innerAction φ)
    (f := (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction φ) l)).toLinearMap ∘ₗ
      innerPart φ l n) (g := 0) fun x f hf => ?_) f
  change Ideal.Quotient.mk (attractorIdeal (innerAction φ) l) (innerPart φ l n f) = 0
  rw [innerPart_of_mem hf]
  split_ifs with h
  · exact mk_eq_zero_of_neg _ _ hf (h ▸ hn)
  · exact map_zero _

section Points

variable {R : Type u} [CommRing R] [Algebra k R]

variable (φ l R) in
/-- The universal point of the one-parameter group. -/
abbrev oneParameterPoint : Points k H (LaurentPolynomial R) :=
  torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k Λ) (Parabolic.cocharacterPoint l R)

variable (k R) in
/-- The Laurent polynomials with constant coefficients. -/
abbrev laurentMap : AddMonoidAlgebra k ℤ →ₐ[k] LaurentPolynomial R :=
  AddMonoidAlgebra.lift k _ ℤ (Parabolic.cocharacterPoint (.id ℤ) R)

theorem laurentMap_single (n : ℤ) : laurentMap k R (.single n 1) = T n := by
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

theorem pointHom_oneParameterPoint (f : H) : pointHom (oneParameterPoint φ l R) f =
    laurentMap k R (((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) f) := by
  have h : (laurentMap k R).comp (AddMonoidAlgebra.mapDomainBialgHom k l : _ →ₐ[k] _) =
      AddMonoidAlgebra.lift k _ Λ (Parabolic.cocharacterPoint l R) := algHom_ext_single fun x => by
    have hx : AddMonoidAlgebra.mapDomainBialgHom k l (.single x 1) = .single (l x) 1 :=
      AddMonoidAlgebra.mapDomain_single ..
    refine (congrArg (laurentMap k R) hx).trans ?_
    rw [laurentMap_single, AddMonoidAlgebra.lift_single, one_smul]
    rfl
  exact (DFunLike.congr_fun h (φ f)).symm

end Points

end Inner

section Levi

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] B}
  {ρ : B →ₐc[k] A} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} {R : Type u} [CommRing R] [Algebra k R]

variable (R ζ) in
/-- The universal point of a one-parameter group. -/
abbrev centralPoint : Points k B (LaurentPolynomial R) :=
  Points.ofAlgHom k B ((laurentMap k R).comp (ζ : B →ₐ[k] AddMonoidAlgebra k ℤ))

namespace IsLeviDatum

variable (hD : IsLeviDatum φ l π ι ρ ζ)

include hD

/-- The one-parameter group lies in the Levi subgroup. -/
theorem comap_centralPoint :
    Points.comap (ι.comp π) (centralPoint ζ R) = oneParameterPoint φ l R :=
  Units.ext (WithConv.ext (AlgHom.ext fun f => (congrArg (laurentMap k R)
    (DFunLike.congr_fun hD.comp_comp_eq f)).trans (pointHom_oneParameterPoint f).symm))

/-- The one-parameter group is central in the Levi subgroup. -/
theorem conj_centralPoint (w : Points k B R) : centralPoint ζ R *
    pointsMap k B (IsScalarTower.toAlgHom k R (LaurentPolynomial R)) w *
      (centralPoint ζ R)⁻¹ =
        pointsMap k B (IsScalarTower.toAlgHom k R (LaurentPolynomial R)) w := by
  refine Units.ext (WithConv.ext (AlgHom.ext fun b => ?_))
  obtain ⟨f, hf⟩ := hD.surjective (ρ b)
  obtain rfl : ι (π f) = b := (congrArg ι hf).trans (DFunLike.congr_fun hD.comp_eq b)
  have h := (forall_fixedIdeal_iff (innerAction φ) l (Points.comap (ι.comp π) w)).1
    (fun a ha => (congrArg (pointHom w) (hD.ker_comp_eq.ge ha)).trans (map_zero _)) f
  change pointHom (Points.comap (ι.comp π) (centralPoint ζ R * pointsMap k B
    (IsScalarTower.toAlgHom k R (LaurentPolynomial R)) w * (centralPoint ζ R)⁻¹)) f = _
  rw [map_mul, map_mul, map_inv, hD.comap_centralPoint]
  exact h

/-- The orbit of the universal point of the attractor. -/
theorem orbit_eq : orbit (innerAction φ) l (Points.ofAlgHom k H (π : H →ₐ[k] A)) =
    Points.comap π (Points.comap ι (centralPoint ζ A) *
      pointsMap k A (IsScalarTower.toAlgHom k A (LaurentPolynomial A)) (universalPoint k A) *
        (Points.comap ι (centralPoint ζ A))⁻¹) := by
  have h : Points.ofAlgHom k H (π : H →ₐ[k] A) = Points.comap π (universalPoint k A) :=
    Units.ext rfl
  rw [map_mul, map_mul, map_inv, h]
  exact congrArg (fun t => t * pointsMap k H (IsScalarTower.toAlgHom k A (LaurentPolynomial A))
    (Points.comap π (universalPoint k A)) * t⁻¹) hD.comap_centralPoint.symm

/-- Functions from the Levi subgroup are invariant under conjugation by the one-parameter group. -/
theorem pointHom_orbit_of_eq {f : H} {b : B} (hf : π f = ρ b) :
    pointHom (orbit (innerAction φ) l (Points.ofAlgHom k H (π : H →ₐ[k] A))) f =
      LaurentPolynomial.C (π f) := by
  let t := Points.comap ι (centralPoint ζ A)
  let v := pointsMap k A (IsScalarTower.toAlgHom k A (LaurentPolynomial A)) (universalPoint k A)
  have ht : Points.comap ρ t = centralPoint ζ A := Units.ext (WithConv.ext (AlgHom.ext
    fun c => congrArg (laurentMap k A ∘ ζ) (DFunLike.congr_fun hD.comp_eq c)))
  have h : Points.comap ρ (t * v * t⁻¹) = Points.comap ρ v := by
    rw [map_mul, map_mul, map_inv, ht]
    exact hD.conj_centralPoint (Points.comap ρ (universalPoint k A))
  rw [hD.orbit_eq]
  change pointHom (t * v * t⁻¹) (π f) = _
  rw [hf]
  exact congrArg (pointHom · b) h

/-- A character of the attractor is invariant under conjugation by the one-parameter group. -/
theorem pointHom_orbit_of_isGroupLikeElem {f : H} (hf : IsGroupLikeElem k (π f)) :
    pointHom (orbit (innerAction φ) l (Points.ofAlgHom k H (π : H →ₐ[k] A))) f =
      LaurentPolynomial.C (π f) := by
  have h (x y : Points k A (LaurentPolynomial A)) :
      pointHom (x * y) (π f) = pointHom x (π f) * pointHom y (π f) := by
    rw [pointHom_mul, hf.comul_eq_tmul_self, Algebra.TensorProduct.lift_tmul]
  let t := Points.comap ι (centralPoint ζ A)
  let v := pointsMap k A (IsScalarTower.toAlgHom k A (LaurentPolynomial A)) (universalPoint k A)
  rw [hD.orbit_eq]
  change pointHom (t * v * t⁻¹) (π f) = pointHom v (π f)
  rw [h, h, mul_right_comm, ← h, mul_inv_cancel, pointHom_one, hf.counit_eq_one, map_one, one_mul]

/-- The invariant part of a function, on the attractor, comes from the Levi subgroup. -/
theorem apply_innerPart_zero (f : H) : π (innerPart φ l 0 f) = ρ (ι (π f)) := by
  obtain ⟨f', hf'⟩ := hD.surjective (ρ (ι (π f)))
  have h₁ : f - f' ∈ fixedIdeal (innerAction φ) l := hD.ker_comp_eq.le (by
    change ι (π (f - f')) = 0
    rw [map_sub, map_sub, hf', sub_eq_zero]
    exact (DFunLike.congr_fun hD.comp_eq _).symm)
  have h₂ : π (innerPart φ l 0 (f - f')) = 0 := hD.ker_eq.ge (Ideal.Quotient.eq_zero_iff_mem.1
    ((limitHom_eq_mk_innerPart _).symm.trans (limitHom_eq_zero _ _ h₁)))
  rw [map_sub, map_sub, sub_eq_zero] at h₂
  rw [h₂, ← hf']
  exact apply_innerPart_zero_of_eq (hD.pointHom_orbit_of_eq hf')

/-- Characters of the attractor come from the Levi subgroup. -/
theorem apply_of_isGroupLikeElem {f : H} (hf : IsGroupLikeElem k (π f)) : ρ (ι (π f)) = π f :=
  (hD.apply_innerPart_zero f).symm.trans
    (apply_innerPart_zero_of_eq (hD.pointHom_orbit_of_isGroupLikeElem hf))

/-- The parts of the functions in a space that is stable on both sides. -/
theorem innerPart_mem {E : Submodule k H}
    (hl : ∀ f ∈ E, (ι.comp π : H →ₗ[k] B).rTensor H (Coalgebra.comul f) ∈
      LinearMap.range (E.subtype.lTensor B))
    (hr : ∀ f ∈ E, Coalgebra.comul f ∈ LinearMap.range (E.subtype.rTensor H)) {f : H}
    (hf : f ∈ E) (n : ℤ) : innerPart φ l n f ∈ E := by
  let W : Submodule k (LaurentPolynomial H) :=
    ⨅ n, E.comap (Finsupp.lapply n ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap)
  have hW {P : LaurentPolynomial H} : P ∈ W ↔ ∀ n, AddMonoidAlgebra.coeff P n ∈ E :=
    Submodule.mem_iInf _
  have hT {P : LaurentPolynomial H} (hP : P ∈ W) (q : AddMonoidAlgebra k ℤ) :
      laurentMap k H q * P ∈ W := by
    induction q using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero, zero_mul]; exact W.zero_mem
    | add a b ha hb => rw [map_add, add_mul]; exact W.add_mem ha hb
    | single m c =>
      rw [AddMonoidAlgebra.lift_single, smul_mul_assoc]
      refine W.smul_mem c (hW.2 fun n => ?_)
      have h1 := hW.1 hP (-m + n)
      change AddMonoidAlgebra.coeff (AddMonoidAlgebra.single m 1 * P) n ∈ E
      rwa [AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  have hC {f : H} (hf : f ∈ E) : LaurentPolynomial.C f ∈ W := hW.2 fun n => by
    change AddMonoidAlgebra.coeff (AddMonoidAlgebra.single 0 f) n ∈ E
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs
    exacts [hf, E.zero_mem]
  let t := oneParameterPoint φ l H
  let x := pointsMap k H (IsScalarTower.toAlgHom k H (LaurentPolynomial H)) (universalPoint k H)
  have ht (a : H) : pointHom t a = laurentMap k H (ζ (ι (π a))) :=
    (pointHom_oneParameterPoint a).trans
      (congrArg (laurentMap k H) (DFunLike.congr_fun hD.comp_comp_eq a).symm)
  have h₁ {f : H} (hf : f ∈ E) : pointHom (x * t⁻¹) f ∈ W := by
    obtain ⟨z, hz⟩ := hr f hf
    rw [PositiveGradedBialgebra.pointHom_mul, ← hz]
    clear hz
    induction z with
    | zero => rw [map_zero, map_zero]; exact W.zero_mem
    | add a b ha hb => rw [map_add, map_add]; exact W.add_mem ha hb
    | tmul a b =>
      rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.lift_tmul, pointHom_inv,
        pointHom_oneParameterPoint, mul_comm]
      exact hT (hC a.2) _
  have h₂ (z : H ⊗[k] H) : Algebra.TensorProduct.lift (pointHom t) (pointHom (x * t⁻¹))
      (fun _ _ => Commute.all _ _) z = Algebra.TensorProduct.lift
        ((laurentMap k H).comp (ζ : B →ₐ[k] AddMonoidAlgebra k ℤ)) (pointHom (x * t⁻¹))
          (fun _ _ => Commute.all _ _) ((ι.comp π : H →ₗ[k] B).rTensor H z) := by
    induction z with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul,
        ht]
      rfl
  have h₃ : pointHom (t * (x * t⁻¹)) f ∈ W := by
    obtain ⟨z, hz⟩ := hl f hf
    rw [PositiveGradedBialgebra.pointHom_mul, h₂, ← hz]
    clear hz
    induction z with
    | zero => rw [map_zero, map_zero]; exact W.zero_mem
    | add a b ha hb => rw [map_add, map_add]; exact W.add_mem ha hb
    | tmul a b =>
      rw [LinearMap.lTensor_tmul, Algebra.TensorProduct.lift_tmul]
      exact hT (h₁ b.2) _
  rw [← mul_assoc] at h₃
  exact hW.1 h₃ n

end IsLeviDatum

end Levi

end MainEquivalence
