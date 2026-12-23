import Canon.Other.Proofs.Lemmas.KnotPolynomial.PotentialEvaluation
import Canon.Other.Proofs.Lemmas.Algebra.LaurentFactorial
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FoldedComplex
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LaurentCoverOrders
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.TopDifferential

/-!
# The torsion of a link exterior and the Alexander–Conway function

A complex of Laurent polynomials of dimension three with zero Euler characteristic and split last
differential, whose zeroth and first homology have the orders of a link exterior, has at every
point with no coordinate one the torsion of the Alexander–Conway function, up to a sign and a
monomial, and is acyclic exactly where that function does not vanish.

## Main results

* `Canon.BasedChainComplex.exists_sign_torsion_eq_alexanderConway`
* `Canon.CellularChainComplex.exists_sign_torsion_eq_alexanderConway`: the case of the maximal
  abelian covering of a finite complex with the group of the link.
-/

noncomputable section

open Complex Matrix

namespace Canon.BasedChainComplex

/-- A left inverse from a surjective transpose. -/
theorem exists_mul_eq_one_of_surjective_transpose {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (h : Function.Surjective Aᵀ.mulVecLin) :
    ∃ r : Matrix (Fin n) (Fin m) R, r * A = 1 := by
  classical
  choose y hy using fun i => h (Pi.single i 1)
  refine ⟨Matrix.of fun i j => y i j, ?_⟩
  ext i j
  have := congrFun (hy i) j
  simp only [mulVecLin_apply, mulVec, dotProduct, transpose_apply, Pi.single_apply] at this
  simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply]
  rw [if_congr eq_comm rfl rfl, ← this]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- A right inverse up to the multiplier from multiples of all chains of degree zero bounding. -/
theorem exists_mul_eq_smul_one_of_boundaries {R : Type*} [CommRing R] (C : BasedChainComplex R)
    {c : R} (h : ∀ z : C.Chains 0, c • z ∈ C.boundaries 0) :
    ∃ s : Matrix (Fin (C.rank 1)) (Fin (C.rank 0)) R, C.differential 0 * s = c • 1 := by
  classical
  choose y hy using fun j => h (Pi.single j 1)
  refine ⟨Matrix.of fun i j => y j i, ?_⟩
  ext i j
  have : (C.differential 0 *ᵥ y j) i = (c • Pi.single j 1 : C.Chains 0) i := congrFun (hy j) i
  simpa [Matrix.mul_apply, mulVec, dotProduct, Matrix.one_apply, Pi.single_apply] using this

variable {L : Link} {y : ↥L.complement}

/-- For a complex with the orders of the exterior of `L` one sign and one monomial serve at all
points `exp (2 u)` with no coordinate one: there it is acyclic exactly when the Alexander–Conway
function does not vanish at `u`, and then its torsion is that value times them. -/
theorem exists_sign_torsion_eq_alexanderConway
    [UniqueFactorizationMonoid (AddMonoidAlgebra ℤ (Fin L.numComponents → ℤ))]
    [IsNoetherianRing (AddMonoidAlgebra ℤ (Fin L.numComponents → ℤ))]
    (C : BasedChainComplex (AddMonoidAlgebra ℤ (Fin L.numComponents → ℤ)))
    (hlen : ∀ i, 3 < i → C.rank i = 0)
    (hχ : C.rank 0 + C.rank 2 = C.rank 1 + C.rank 3)
    (htop : Function.Surjective (C.differential 2)ᵀ.mulVecLin)
    (hann : ∀ (j : Fin L.numComponents) (z : C.Chains 0),
      (AddMonoidAlgebra.single (Pi.single j 1) (1 : ℤ) - 1 :
        AddMonoidAlgebra ℤ (Fin L.numComponents → ℤ)) • z ∈ C.boundaries 0)
    (h₀ : IsModuleOrder (AddMonoidAlgebra ℤ (Fin L.numComponents → ℤ)) (C.Homology 0)
      (if L.numComponents = 1 then AddMonoidAlgebra.single (fun _ => 1) (1 : ℤ) - 1 else 1))
    {φ : knotGroup L.sphereImage (L.complementMap y) →*
      Multiplicative (Fin L.numComponents → ℤ)} (hφ : L.IsLinkingHom y φ)
    {Δ : AddMonoidAlgebra ℤ (Fin L.numComponents → ℤ)}
    (hΔ : IsMultivariableAlexanderPolynomial φ Δ) (h₁ : IsModuleOrder _ (C.Homology 1) Δ)
    {f : (Fin L.numComponents → ℂ) → ℂ} (hf : L.IsUnsignedAlexanderConwayFunction f) :
    ∃ (ε : ℤˣ) (v : Fin L.numComponents → ℤ),
      ∀ u : Fin L.numComponents → ℂ, (∀ i, exp (2 * u i) ≠ 1) →
        ((C.baseChange ((squaresHom u).comp castExponents)).IsAcyclic ↔ f u ≠ 0) ∧
          ∀ h : (C.baseChange ((squaresHom u).comp castExponents)).IsAcyclic,
            h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * u i) * f u := by
  let j : Fin L.numComponents := ⟨0, Nat.pos_of_ne_zero hf.1⟩
  obtain ⟨s, hs⟩ := C.exists_mul_eq_smul_one_of_boundaries (hann j)
  obtain ⟨r, hr⟩ := exists_mul_eq_one_of_surjective_transpose _ htop
  let e : Fin (C.rank 1) ⊕ Fin (C.rank 3) ≃ Fin (C.rank 2) ⊕ Fin (C.rank 0) :=
    finSumFinEquiv.trans ((finCongr (by omega)).trans finSumFinEquiv.symm)
  obtain ⟨w, hw⟩ := exists_unit_isAcyclic_iff_and_torsion_eq.{0} hs hr hlen e h₀ h₁
  obtain ⟨z, c, hcu, hwc⟩ := exists_eq_single_of_isUnit w.isUnit
  obtain ⟨ε, v, hv⟩ := hf.exists_mul_eq_squaresHom hφ hΔ
  refine ⟨hcu.unit * ε, fun i => 2 * z i - v i, fun u hu => ?_⟩
  set g := (squaresHom u).comp castExponents
  have hg : ∀ v : Fin L.numComponents → ℤ,
      g (AddMonoidAlgebra.single v 1) = exp (2 * ∑ i, (v i : ℂ) * u i) := fun v => by
    simp [g, castExponents_single]
  set D : ℂ := if L.numComponents = 1 then ∏ i, (exp (2 * u i) - 1) else 1 with hDdef
  have hD : D ≠ 0 := by
    rw [hDdef]; split_ifs with h
    · exact Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (hu i)
    · exact one_ne_zero
  have hd₀ : g (if L.numComponents = 1 then AddMonoidAlgebra.single (fun _ => 1) (1 : ℤ) - 1
      else 1) = D := by
    rw [hDdef]; split_ifs with h
    · have : Subsingleton (Fin L.numComponents) := by rw [h]; infer_instance
      let i₀ : Fin L.numComponents := ⟨0, h ▸ one_pos⟩
      rw [map_sub, map_one, hg, Fintype.prod_subsingleton _ i₀, Fintype.sum_subsingleton _ i₀]
      simp
    · exact map_one g
  have hc : g (AddMonoidAlgebra.single (Pi.single j 1) (1 : ℤ) - 1) ≠ 0 := by
    rw [map_sub, map_one, hg, sub_ne_zero]
    simpa [Pi.single_apply] using hu j
  obtain ⟨hiff, htor⟩ := hw g hc (by rw [hd₀]; exact hD)
  have hfu := hv u hu
  rw [← hDdef, show squaresHom u (castExponents Δ) = g Δ from rfl] at hfu
  have hε : ((ε : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 ε.ne_zero
  refine ⟨hiff.trans ⟨fun h hf0 => h ?_, fun h h0 => h ?_⟩, fun h => ?_⟩
  · rw [hf0, zero_mul] at hfu
    exact (mul_eq_zero.1 hfu.symm).resolve_left (mul_ne_zero hε (exp_ne_zero _))
  · rw [h0, mul_zero] at hfu
    exact (mul_eq_zero.1 hfu).resolve_right hD
  · have hw := htor h
    rw [hd₀, hwc, show AddMonoidAlgebra.single z c = c • AddMonoidAlgebra.single z (1 : ℤ) by
        rw [AddMonoidAlgebra.smul_single', mul_one],
      map_zsmul, hg, zsmul_eq_mul] at hw
    refine mul_right_cancel₀ hD ?_
    rw [hw, mul_assoc _ (f u) D, hfu, Units.val_mul, IsUnit.unit_spec, Int.cast_mul,
      show ∑ i, ((2 * z i - v i : ℤ) : ℂ) * u i =
          2 * ∑ i, (z i : ℂ) * u i - ∑ i, (v i : ℂ) * u i by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by push_cast; ring,
      exp_sub]
    have hε2 : ((ε : ℤ) : ℂ) * ε = 1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    field_simp
    linear_combination (-(c : ℂ) * g Δ) * hε2

end Canon.BasedChainComplex

namespace Canon.CellularChainComplex

open Topology

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  [RelCWComplex.Finite (Set.univ : Set X)] {x : X} {P : MaximalAbelianCover X x}

/-- Let `X` be a finite complex of dimension three with zero Euler characteristic whose top
differential splits, with the group of the link `L`. One sign and one monomial serve at all
characters with the values `exp (2 u i)` on the meridians, none of them one: the complex is
acyclic exactly when `f u` is not zero, and then the torsion is `f u` times them. -/
theorem exists_sign_torsion_eq_alexanderConway (K : CellularChainComplex P)
    (hlen : ∀ i, 3 < i → K.complex.rank i = 0)
    (hχ : K.complex.rank 0 + K.complex.rank 2 = K.complex.rank 1 + K.complex.rank 3)
    (htop : Function.Surjective (K.complex.differential 2)ᵀ.mulVecLin)
    (L : Link) (y : ↥L.complement)
    (φ : knotGroup L.sphereImage (L.complementMap y) →*
      Multiplicative (Fin L.numComponents → ℤ)) (hφ : L.IsLinkingHom y φ)
    (e : FundamentalGroup X x ≃* knotGroup L.sphereImage (L.complementMap y))
    (a : Abelianization (FundamentalGroup X x) ≃* Multiplicative (Fin L.numComponents → ℤ))
    (ha : ∀ g, a (Abelianization.of g) = φ (e g))
    {f : (Fin L.numComponents → ℂ) → ℂ} (hf : L.IsUnsignedAlexanderConwayFunction f) :
    ∃ (ε : ℤˣ) (v : Fin L.numComponents → ℤ),
      ∀ (χ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* ℂ)
        (u : Fin L.numComponents → ℂ),
        (∀ h, χ (MonoidAlgebra.of ℤ _ h) = exp (2 * ∑ i, ((a h).toAdd i : ℂ) * u i)) →
        (∀ i, exp (2 * u i) ≠ 1) →
          ((K.complex.baseChange χ).IsAcyclic ↔ f u ≠ 0) ∧
            ∀ h : (K.complex.baseChange χ).IsAcyclic,
              h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * u i) * f u := by
  have hUFM := uniqueFactorizationMonoid_multiLaurent L.numComponents
  have : IsNoetherianRing (AddMonoidAlgebra ℤ (Fin L.numComponents → ℤ)) :=
    Algebra.FiniteType.isNoetherianRing ℤ _
  set σ := (groupRingEquivMultiLaurent a).toRingEquiv.toRingHom
  obtain ⟨p, x', ψ, hψ, ⟨Δ', k, hΔ', -⟩, -⟩ := hf.2.imp fun p hp => hp.1
  have hΔ := (hψ.isMultivariableAlexanderPolynomial_iff L hφ Δ').1 hΔ'
  have htop' : Function.Surjective ((K.laurentComplex a).differential 2)ᵀ.mulVecLin := by
    intro w
    obtain ⟨v, hv⟩ := htop ((groupRingEquivMultiLaurent a).symm ∘ w)
    refine ⟨σ ∘ v, funext fun i => ?_⟩
    show ((K.complex.differential 2)ᵀ.map σ *ᵥ (σ ∘ v)) i = w i
    refine (σ.map_mulVec _ v i).symm.trans ?_
    exact (congrArg σ (congrFun hv i)).trans
      ((groupRingEquivMultiLaurent a).apply_symm_apply (w i))
  have hann : ∀ (j : Fin L.numComponents) (z : (K.laurentComplex a).Chains 0),
      (AddMonoidAlgebra.single (Pi.single j 1) (1 : ℤ) - 1 :
        AddMonoidAlgebra ℤ (Fin L.numComponents → ℤ)) • z ∈
          (K.laurentComplex a).boundaries 0 := fun j z => by
    have := K.single_sub_one_smul_laurentComplex_zero a j
      ((K.laurentComplex a).homologyMk 0 ⟨z, trivial⟩)
    rw [← map_smul] at this
    exact (Submodule.Quotient.mk_eq_zero (((K.laurentComplex a).boundaries 0).comap
      ((K.laurentComplex a).cycles 0).subtype)
      (x := (AddMonoidAlgebra.single (Pi.single j 1) (1 : ℤ) - 1 :
        AddMonoidAlgebra ℤ (Fin L.numComponents → ℤ)) •
          (⟨z, trivial⟩ : (K.laurentComplex a).cycles 0))).1 this
  obtain ⟨ε, v, key⟩ := BasedChainComplex.exists_sign_torsion_eq_alexanderConway
    (K.laurentComplex a) hlen hχ htop' hann (K.isModuleOrder_laurentComplex_zero a hf.1) hφ hΔ
    ((K.isModuleOrder_laurentComplex_one_iff a Δ').2
      ((IsMultivariableAlexanderPolynomial.mulEquiv_iff e (φ := a.toMonoidHom.comp
        Abelianization.of) (ψ := φ) (fun g => (ha g).symm) Δ').2 hΔ)) hf
  refine ⟨ε, v, fun χ u hχu hu => ?_⟩
  have hfac : χ = ((squaresHom u).comp castExponents).comp σ := by
    refine MonoidAlgebra.ringHom_ext (fun n => DFunLike.congr_fun (RingHom.ext_int
      (χ.comp MonoidAlgebra.singleOneRingHom)
      ((((squaresHom u).comp castExponents).comp σ).comp MonoidAlgebra.singleOneRingHom)) n)
      fun h => ?_
    show χ (MonoidAlgebra.of ℤ _ h) =
      squaresHom u (castExponents (groupRingEquivMultiLaurent a (MonoidAlgebra.of ℤ _ h)))
    rw [hχu, groupRingEquivMultiLaurent_of, castExponents_single, squaresHom_single]
    simp
  rw [hfac, ← BasedChainComplex.baseChange_baseChange]
  exact key u hu

end Canon.CellularChainComplex

end
