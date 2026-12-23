import Canon.Lemmas.AffineGroup.Torsor.Descent
import Canon.Lemmas.MainEquivalence.Separated.EquivariantTangent

/-!
# The characteristic polynomial of a horizontal section

Let `T` be the algebra of a torsor of a reductive group over `S`, with a derivation over a
derivation of `S` that keeps no ideal, and let `c` be an equivariant map from the Lie algebra to `T`
with constant values.  Then the matrix of `c` in a faithful representation has a characteristic
polynomial with coefficients in the ground field.

## Main results

* `HopfAlgebra.exists_algebraMap_eq_of_derivation`: the constants of a derivation.
* `HopfAlgebra.IsReductive.exists_map_eq_charpoly`: the characteristic polynomial.
-/

noncomputable section

universe u

open TensorProduct Matrix WithConv Polynomial

namespace HopfAlgebra

/-- **The constants of a derivation that keeps no ideal** are the elements of the ground field. -/
theorem exists_algebraMap_eq_of_derivation {k S : Type*} [Field k] [IsAlgClosed k] [CommRing S]
    [Algebra k S] [Algebra.FiniteType k S] [Nontrivial S] {d : Derivation k S S}
    (hd : ∀ I : Ideal S, I ≠ ⊥ → (∀ a ∈ I, d a ∈ I) → I = ⊤) {s : S} (hs : d s = 0) :
    ∃ a : k, algebraMap k S a = s := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  obtain ⟨y, -⟩ := OpenOrbit.exists_ker_eq (k := k) m
  refine ⟨y s, by_contra fun h => ?_⟩
  have h0 : algebraMap k S (y s) - s ≠ 0 := sub_ne_zero.2 h
  have h1 := hd (Ideal.span {algebraMap k S (y s) - s}) (by simpa using h0) fun a ha =>
    LanglandsSpectral.derivation_mem_span_of_constants d (by
      rintro x rfl
      simp [hs]) ha
  have h2 : Ideal.span {algebraMap k S (y s) - s} ≤ RingHom.ker y := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp
  exact RingHom.ker_ne_top y (top_le_iff.1 (h1 ▸ h2))

/-- Conjugate tangent vectors have the same characteristic polynomial. -/
theorem WeightRep.charpoly_tangentAdjoint {k H X : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] {ι Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y}
    {n : ℕ} (V : WeightRep D.torus n) {R : Type*} [CommRing R] [Algebra k R] (g : Points k H R)
    (v : tangentSpace k H R) :
    (V.tangentMat (tangentAdjoint g v)).charpoly = (V.tangentMat v).charpoly := by
  have h := Matrix.charpoly_units_conj ⟨V.mat g, V.mat g⁻¹, V.mat_mul_inv g, V.mat_inv_mul g⟩
    (V.tangentMat v)
  rw [V.tangentMat_tangentAdjoint, ← h]
  congr 2
  exact (Matrix.inv_eq_right_inv (V.mat_mul_inv g)).symm

/-- Polynomials in a constant matrix are constant. -/
theorem derivation_aeval_apply {k T n : Type*} [Field k] [CommRing T] [Algebra k T] [Fintype n]
    [DecidableEq n] {δ : Derivation k T T} {M : Matrix n n T} (hM : ∀ i j, δ (M i j) = 0)
    (p : k[X]) (i j : n) : δ (aeval M p i j) = 0 := by
  have h1 : (flowAlgHom δ).mapMatrix M = (inlAlgHom k T).mapMatrix M := by
    ext i j <;> simp [hM]
  have h2 := congrFun₂ (congrArg (fun N : Matrix n n (DualNumber T) => aeval N p) h1) i j
  simp only [aeval_algHom_apply] at h2
  simpa using congrArg TrivSqZeroExt.snd h2

/-- The characteristic polynomial of a constant matrix is constant. -/
theorem derivation_coeff_charpoly {k T n : Type*} [Field k] [CommRing T] [Algebra k T] [Fintype n]
    [DecidableEq n] {δ : Derivation k T T} {M : Matrix n n T} (hM : ∀ i j, δ (M i j) = 0)
    (m : ℕ) : δ (M.charpoly.coeff m) = 0 := by
  have h1 : M.map (flowAlgHom δ : T →+* DualNumber T) =
      M.map (inlAlgHom k T : T →+* DualNumber T) := by
    ext i j <;> simp [hM]
  have h2 := congrArg (fun N => N.charpoly.coeff m) h1
  simp only [charpoly_map, coeff_map] at h2
  simpa using congrArg TrivSqZeroExt.snd h2

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι Y : Type*} [AddCommGroup X]
  [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} {V : WeightRep D.torus n} [IsAlgClosed k]
  [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Finite ι]
  [Module.Finite ℤ X] {S T : Type u} [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
  [Algebra S T] [IsScalarTower k S T] {ρ : RightComodule k H T} {hρ : ρ.IsAlgebraCoaction}
  {c : PointDerivation k H →ₗ[k] T}
  (hc : ∀ ξ, ρ.coact (c ξ) = c.rTensor H (show PointDerivation k H ⊗[k] H from
    (adjointComodule k H).toRightComodule.coact ξ)) {v : tangentSpace k H T}
  (hv : ∀ ξ, c ξ = (V.tangentMat v *
    V.tangentMat (tangentBaseChange (Algebra.ofId k T) (toTangent ξ))).trace)

include hc hv in
/-- The characteristic polynomial of an equivariant tangent vector has invariant coefficients. -/
theorem IsReductive.coeff_charpoly_mem_invariants (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    (hρ : ρ.IsAlgebraCoaction) (m : ℕ) : (V.tangentMat v).charpoly.coeff m ∈ ρ.invariants := by
  rw [RightComodule.mem_invariants]
  have h1 := congrArg (fun w => (V.tangentMat w).charpoly.coeff m) (hG.tangentBaseChange_act
    (hρ := hρ) hc hv hV (Algebra.TensorProduct.includeLeft : T →ₐ[k] T ⊗[k] H)
      (toConv Algebra.TensorProduct.includeRight))
  simp only [V.charpoly_tangentAdjoint, ← hρ.algHom_eq_act, V.map_tangentMat] at h1
  have h2 : ∀ f : T →ₐ[k] T ⊗[k] H,
      ((V.tangentMat v).map f).charpoly.coeff m = f ((V.tangentMat v).charpoly.coeff m) := fun f =>
    (congrArg (·.coeff m) (charpoly_map (V.tangentMat v) (f : T →+* T ⊗[k] H))).trans
      (coeff_map _ _)
  rwa [h2, h2] at h1

variable [Algebra.FiniteType k S] [Nontrivial S] (htor : hρ.IsTorsor S) {d : Derivation k S S}
  (hd : ∀ I : Ideal S, I ≠ ⊥ → (∀ a ∈ I, d a ∈ I) → I = ⊤) {δ : Derivation k T T}
  (hδ : ∀ s, δ (algebraMap S T s) = algebraMap S T (d s)) (hδc : ∀ ξ, δ (c ξ) = 0)

include hc hv htor hd hδ hδc in
/-- **The characteristic polynomial of a horizontal section is constant.** -/
theorem IsReductive.exists_map_eq_charpoly (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤) :
    ∃ p : k[X], p.Monic ∧ p.map (algebraMap k T) = (V.tangentMat v).charpoly := by
  have h1 : (V.tangentMat v).charpoly ∈ lifts (algebraMap k T) :=
    (lifts_iff_coeff_lifts _).2 fun m => by
      obtain ⟨s, hs⟩ := htor.mem_range_algebraMap
        (hG.coeff_charpoly_mem_invariants hc hv hV hρ m)
      have h2 := derivation_coeff_charpoly (hG.derivation_tangent hv hV hδc) m
      have := htor.faithfullyFlat
      rw [← hs, hδ] at h2
      obtain ⟨a, rfl⟩ := exists_algebraMap_eq_of_derivation hd
        (FaithfulSMul.algebraMap_injective S T (h2.trans (map_zero _).symm))
      exact ⟨a, (IsScalarTower.algebraMap_apply k S T a).trans hs⟩
  obtain ⟨p, hp, -, hm⟩ := lifts_and_natDegree_eq_and_monic h1 (charpoly_monic _)
  exact ⟨p, hm, hp⟩

end HopfAlgebra
