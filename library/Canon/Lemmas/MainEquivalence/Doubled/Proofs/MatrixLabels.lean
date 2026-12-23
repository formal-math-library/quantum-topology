import Canon.Lemmas.MainEquivalence.Doubled.DoubledMaps
import Canon.Lemmas.MainEquivalence.Doubled.MatrixOrbit
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.HighestMatrices
import Canon.Lemmas.MainEquivalence.Parabolic.LeviData
import Canon.Lemmas.MainEquivalence.Reducible.ImageValues
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.CharacterRepresentations

/-!
# Matrices as labels

The dual of a doubled group of type `A` acts on matrices.  The linear functions on matrices are a
highest part of a representation of the large group.

## Main results

* `MainEquivalence.IsOpenOrbit.exists_form`: the linear function of a point of an open orbit.
* `MainEquivalence.DoubledGroup.IsBlockLevi.exists_matrixLabel`: the linear functions on matrices.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory FDComod HopfAlgebra SatakeTheory.DerivedFoundations
  SatakeTheory.Parabolic SatakeTheory.MainEquivalence SatakeTheory BraidRep
open scoped TensorProduct

namespace MainEquivalence

section Forms

variable {k H P : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing P] [HopfAlgebra k P]
  {π : H →ₐc[k] P} {I : Type} [Fintype I]

/-- **The point of an orbit is a linear function** that the stabiliser fixes. -/
theorem IsOpenOrbit.exists_form {c : AffineCoaction k H (MvPolynomial I k)}
    {v : MvPolynomial I k →ₐ[k] k} {a : Ideal (MvPolynomial I k)} (hv : IsOpenOrbit c v π a)
    {J : FDComod.{u, u} k H} {b : Module.Basis I k J} {w : I → I → H}
    (hb : ∀ p, J.coact (b p) = ∑ q, b q ⊗ₜ w q p)
    (hc : ∀ p, c.coact (.X p) = ∑ q, antipode k (w q p) ⊗ₜ .X q) :
    ∃ ξ : (corestrict π.toCoalgHom).obj J ⟶ 𝟙_ _, ∀ p, Hom.toLinearMap ξ (b p) = v (.X p) := by
  have h (p : I) : ∑ q, v (.X q) • π (w q p) = v (.X p) • 1 := by
    have h₁ : π (orbitMap c v (.X p)) = v (.X p) • (1 : P) :=
      (DFunLike.congr_fun hv.comp_orbitMap _).trans (Algebra.algebraMap_eq_smul_one _)
    have h₂ : orbitMap c v (.X p) = ∑ q, v (.X q) • antipode k (w q p) := by
      change Algebra.TensorProduct.productMap (AlgHom.id k H) ((Algebra.ofId k H).comp v)
        (c.coact _) = _
      rw [hc, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def, mul_comm]
      rfl
    rw [h₂, map_sum] at h₁
    have h₃ := congrArg (antipode k) h₁
    simpa [Hopf.bialgHom_antipode, Hopf.antipode_antipode_of_comm] using h₃
  refine ⟨ofHom (M := (corestrict π.toCoalgHom).obj J) (N := 𝟙_ _)
    (b.constr k fun p => v (.X p) : J →ₗ[k] k) (b.ext fun p => ?_), fun p => b.constr_basis _ _ _⟩
  have h₁ : (corestrictObj π.toCoalgHom J).coact (b p) = ∑ q, b q ⊗ₜ π (w q p) := by
    change (π : H →ₐc[k] P).toCoalgHom.toLinearMap.lTensor J (J.coact (b p)) = _
    rw [hb, map_sum]
    rfl
  refine Eq.trans ?_ (congrArg (LinearMap.rTensor P (b.constr k fun p => v (.X p) : J →ₗ[k] k))
    h₁).symm
  change (b.constr k fun p => v (.X p) : J →ₗ[k] k) (b p) ⊗ₜ[k] (1 : P) = _
  have h₂ (q : I) (y : P) : v (.X q) ⊗ₜ[k] y = 1 ⊗ₜ (v (.X q) • y) := by
    rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  simp only [map_sum, LinearMap.rTensor_tmul, b.constr_basis]
  simp only [h₂, ← TensorProduct.tmul_sum, h]

/-- The line of the character of the equation of the complement is trivial on the stabiliser. -/
theorem IsOpenOrbit.nonempty_characterComodule_iso {R : Type u} [CommRing R] [Algebra k R]
    {c : AffineCoaction k H R} {v : R →ₐ[k] k} {r : R} (hv : IsOpenOrbit c v π (Ideal.span {r}))
    {χ : H} (hχ : IsGroupLikeElem k χ) (hr : c.coact r = χ ⊗ₜ r) :
    Nonempty ((corestrict π.toCoalgHom).obj (characterComodule χ hχ) ≅ 𝟙_ _) := by
  have h₁ : π χ = 1 := by
    have h := congrArg π hχ.antipode_mul_cancel
    rwa [map_mul, hv.map_eq_one hχ.antipode (by rw [hr, hχ.antipode_antipode]), one_mul,
      map_one] at h
  exact ⟨isoOfLinearEquiv (M := (corestrict π.toCoalgHom).obj (characterComodule χ hχ)) (N := 𝟙_ _)
    (.refl k k) (LinearMap.ext_ring (congrArg ((1 : k) ⊗ₜ[k] ·) h₁.symm))⟩

/-- Coordinates of isomorphic representations. -/
private theorem coact_basis_map {J J' : FDComod.{u, u} k H} (e : J' ≅ J) {b : Module.Basis I k J'}
    {w : I → I → H} (hb : ∀ p, J'.coact (b p) = ∑ q, b q ⊗ₜ w q p) (p : I) :
    J.coact (b.map (linearEquivOfIso e) p) = ∑ q, b.map (linearEquivOfIso e) q ⊗ₜ w q p := by
  refine (Hom.comm_apply e.hom (b p)).trans ?_
  rw [hb, map_sum]
  rfl

omit [Fintype I] in
/-- Multiples of a form. -/
private theorem exists_map_comp_eq {J : FDComod.{u, u} k H} (b : Module.Basis I k J)
    {ξ ξ' : (corestrict π.toCoalgHom).obj J ⟶ 𝟙_ _} {a : k}
    (h : ∀ p, Hom.toLinearMap ξ' (b p) = a • Hom.toLinearMap ξ (b p)) :
    ∃ s : J ⟶ J, (corestrict π.toCoalgHom).map s ≫ ξ = ξ' :=
  ⟨a • 𝟙 J, hom_ext (b.ext fun p =>
    ((Hom.toLinearMap ξ).map_smul a (b p)).trans (h p).symm)⟩

end Forms

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {Λ' : Type u} [AddCommGroup Λ'] [Module.Free ℤ Λ']
  [Module.Finite ℤ Λ'] {Hd₂ : Type u} [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)] {Z : Type u} [AddCommGroup Z] [Module.Free ℤ Z]
  [Module.Finite ℤ Z] {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {P' : Pinning k H' Λ'} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ')} {m : Module.Dual ℤ Λ' →+ ℤ}
  {hGd₂ : IsReductive k Hd₂} {hm : Pd₂.IsDominant m}
  {M : DoubledGroup Z P Pd P' (leviPinning hGd₂ Pd₂ hm)} {n : ℕ} {β : Fin n → Module.Dual ℤ Λ}
  {β' : Fin (2 * n + 1) → Module.Dual ℤ Λ'} (hM : M.IsBlockLevi Pd₂ m β β')
  -- the parabolic subgroup
  {m' : Module.Dual ℤ Λ' →+ ℤ} (hm' : Pd₂.IsDominant m') {A : Type u} [CommRing A] [HopfAlgebra k A]
  {π : Hd₂ →ₐc[k] A} {ι : A →ₐc[k] Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m}
  {ρ : Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m →ₐc[k] A}
  {ζ : Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m →ₐc[k] AddMonoidAlgebra k ℤ}
  (hD : IsLeviDatum Pd₂.torus m' π ι ρ ζ)
  (hι : ι.comp π = Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction Pd₂.torus) m))
  (D₀ : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k m').comp Pd₂.torus) (ι.comp π))

include hM hm' hD hι

/-- **Matrices as a highest part.**  The linear functions on matrices are a representation of the
dual of a doubled group that comes from the large group, and the two inverse images of a
representation of the blocks differ by polynomials in matrices. -/
theorem DoubledGroup.IsBlockLevi.exists_matrixLabel (hGd : IsReductive k Hd) :
    let L := Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m
    let δ := (Matrix.mvPolynomialX (Fin (n + 1)) (Fin (n + 1)) k).det
    let v : MvPolynomial (Fin (n + 1) × Fin (n + 1)) k →ₐ[k] k :=
      MvPolynomial.aeval fun p => if p.1 = p.2 then 1 else 0
    ∃ (J : _) (b : Module.Basis (Fin (n + 1) × Fin (n + 1)) k (D₀.functor.obj J))
      (w : Fin (n + 1) × Fin (n + 1) → Fin (n + 1) × Fin (n + 1) → L)
      (c : AffineCoaction k L (MvPolynomial (Fin (n + 1) × Fin (n + 1)) k)) (χ : L)
      (ξ : (corestrict M.diagonal.toCoalgHom).obj (D₀.functor.obj J) ⟶ 𝟙_ _),
      (∀ p, (D₀.functor.obj J).coact (b p) = ∑ q, b q ⊗ₜ w q p) ∧
      (∀ p, c.coact (.X p) = ∑ q, antipode k (w q p) ⊗ₜ .X q) ∧
      IsGroupLikeElem k χ ∧ c.coact δ = χ ⊗ₜ δ ∧ IsOpenOrbit c v M.diagonal (Ideal.span {δ}) ∧
      (∀ p, Hom.toLinearMap ξ (b p) = v (.X p)) ∧
      (∀ ξ', ∃ s : D₀.functor.obj J ⟶ D₀.functor.obj J,
        (corestrict M.diagonal.toCoalgHom).map s ≫ ξ = ξ') ∧
      ∀ V : FDComod.{u, u} k Hd, ∃ (K : FDComod.{u, u} k L)
        (y : (corestrict M.diagonal.toCoalgHom).obj K ≅ V),
        ∀ q ∈ ({M.fst, M.snd} : Set (Hd →ₐc[k] _)),
          ∃ (s : ℕ) (f : corestrictObj q.toCoalgHom V ⟶ K ⊗ tensorPow (D₀.functor.obj J) s),
            IsIso ((corestrict M.diagonal.toCoalgHom).map f ≫
              vectorMul _ y.hom (functionPower _ ξ s)) := by
  intro L δ v
  have hL := (hD.isReductive (P := Pd₂.toBorelTorus) hGd₂).isActSemisimple
  have h₁ := hM.exists_isOpenOrbit hGd hGd₂ hm
  obtain ⟨J', b', w, c, χ, hb', hc, hχ, hδ, hv, _, hJ', hξ'⟩ := h₁
  have h₂ := hM.exists_functor_obj_iso hm' hD hι D₀ hJ'
  obtain ⟨J, ⟨e⟩⟩ := h₂
  let b := b'.map (linearEquivOfIso e.symm)
  have hb : ∀ p, (D₀.functor.obj J).coact (b p) = ∑ q, b q ⊗ₜ w q p := coact_basis_map e.symm hb'
  have h₃ := hv.exists_form hb hc
  obtain ⟨ξ, hξ⟩ := h₃
  refine ⟨J, b, w, c, χ, ξ, hb, hc, hχ, hδ, hv, hξ, fun ξ' => ?_, fun V => ?_⟩
  · have h := hξ' ((corestrict M.diagonal.toCoalgHom).map e.inv ≫ ξ')
    obtain ⟨a, ha⟩ := h
    refine exists_map_comp_eq b (a := a) fun p => (ha p).trans ?_
    rw [hξ, MvPolynomial.aeval_X]
    split_ifs <;> simp
  · have h := hM.exists_retractionMaps hL hv hχ hδ hJ' hb' hc
      (j := (corestrict M.diagonal.toCoalgHom).map e.inv ≫ ξ) (fun p => hξ p) V
    obtain ⟨K, y, h⟩ := h
    refine ⟨K, y, fun q hq => ?_⟩
    obtain ⟨s, f, hf⟩ := h q hq
    refine ⟨s, f ≫ K ◁ tensorPowMap e.inv s, ?_⟩
    rwa [Functor.map_comp, Category.assoc, map_whiskerLeft_comp_vectorMul,
      map_tensorPowMap_comp_functionPower]

end MainEquivalence

end
