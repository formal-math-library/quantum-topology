import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CellularComplexExists
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ConjugationExponent
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoverExists
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ExponentRigidity
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LaurentFaces
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LinkingExponents
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SurgeryExterior

/-!
# The twisted simplices of a retract of a link complement

A finite complex of simplices that is a deformation retract of the complement of a link, twisted
by the linking exponents of the paths between the centres of its cells, is acyclic exactly where
the Alexander–Conway function does not vanish, and with one sign and one monomial its torsion is
there that function times them.

## Main results

* `Canon.Link.exists_sign_torsion_linkingExponents_eq_alexanderConway`
-/

noncomputable section

open Set Topology Complex
open Canon.BasedChainComplex (IsSquareZero twist ofFaces)

namespace Canon

variable {V : Type} [Fintype V] [LinearOrder V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] {h : X → V → ℝ} {face : ∀ n, Cell X n → Finset V}

/-- **The twisted simplices of a retract of a link complement.** One sign and one monomial serve at
all points with no coordinate giving the meridian the value one. -/
theorem Link.exists_sign_torsion_linkingExponents_eq_alexanderConway {L : Link}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hT : L.IsOpenTubeFamily τ)
    [Fintype (Σ n, Cell X n)] (hs : IsSimplicialCells h face)
    (hdim : ∀ n, 3 < n → IsEmpty (Cell X n)) {j : C(X, ↥(L.sphereImage)ᶜ)}
    {r : C(↥(L.sphereImage)ᶜ, X)} (hr : ∀ p, r (j p) = p)
    (hom : (j.comp r).Homotopic (ContinuousMap.id _))
    {f : (Fin L.numComponents → ℂ) → ℂ} (hf : L.IsUnsignedAlexanderConwayFunction f)
    {g : (Σ n, Cell X n) → (Σ n, Cell X n) → Fin L.numComponents → ℤ}
    (hg : ∀ r s : Σ n, Cell X n, face r.1 r.2 ⊆ face s.1 s.2 →
      ∀ γ : Path (cellCenter s.1 s.2) (cellCenter r.1 r.2),
        range γ ⊆ RelCWComplex.closedCell s.1 s.2 →
          ∀ i, g r s i = L.linkingCocycle i (Hurewicz.pathSimplex (γ.map j.continuous)))
    (hadd : ∀ r t s : Σ n, Cell X n, face r.1 r.2 ⊆ face t.1 t.2 →
      face t.1 t.2 ⊆ face s.1 s.2 → g r t + g t s = g r s) :
    ∃ (ε : ℤˣ) (v : Fin L.numComponents → ℤ), ∀ u : Fin L.numComponents → ℂ,
      (∀ i, exp (2 * u i) ≠ 1) → ∀ ha : IsSquareZero (fun a : Σ n, Cell X n => a.1)
        (twist (fun r s => simplexIncidence (face r.1 r.2) (face s.1 s.2))
          fun r s => exponentChar u (g r s) : _ → _ → ℂ),
      ((ofFaces _ _ ha).IsAcyclic ↔ f u ≠ 0) ∧
        ∀ hF : (ofFaces _ _ ha).IsAcyclic,
          hF.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * u i) * f u := by
  classical
  have hS := L.pathConnectedSpace_compl_sphereImage
  have : PathConnectedSpace X :=
    (show Function.Surjective r from fun p => ⟨j p, hr p⟩).pathConnectedSpace r.continuous
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨P⟩ := MaximalAbelianCover.nonempty (X := X) x
  obtain ⟨e₀, he₀⟩ := P.isQuotientCoveringMap.surjective x
  let x₀ : P.proj ⁻¹' {x} := ⟨e₀, he₀⟩
  let arc : ∀ a : Σ n, Cell X n, Path x (cellCenter a.1 a.2) := fun a =>
    PathConnectedSpace.somePath _ _
  obtain ⟨K, hlift⟩ := CellularChainComplex.exists_center_eq P fun i a =>
    P.isQuotientCoveringMap.isCoveringMap.monodromy
      (Path.Homotopic.Quotient.mk (arc ⟨i, a⟩)) x₀
  have hrank : ∀ i, 3 < i → K.complex.rank i = 0 := fun i hi =>
    haveI := hdim i hi
    (Fintype.card_fin _).symm.trans (Fintype.card_eq_zero_iff.2 (K.order i).isEmpty)
  obtain ⟨ε₀, v₀, key⟩ :=
    Link.exists_sign_torsion_retract_eq_alexanderConway hT K hrank hr hom hf
  -- the complex over the Laurent polynomials in the meridians
  let Ψ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+*
      AddMonoidAlgebra ℤ (Fin L.numComponents → ℤ) :=
    (MonoidAlgebra.lift ℤ (AddMonoidAlgebra ℤ (Fin L.numComponents → ℤ))
      (Abelianization (FundamentalGroup X x))
      ((AddMonoidAlgebra.of ℤ _).comp
        (Abelianization.lift ((L.angleHom (j x)).comp (FundamentalGroup.map j x))))).toRingHom
  let φ : (Fin L.numComponents → ℂ) →
      MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* ℂ := fun u =>
    ((squaresHom u).comp castExponents).comp Ψ
  have hφ : ∀ u γ, φ u (MonoidAlgebra.of ℤ _ (Abelianization.of γ)) =
      exp (2 * ∑ i, ((L.angleHom (j x) (FundamentalGroup.map j x γ)).toAdd i : ℂ) * u i) :=
    fun u γ => by
      simp [φ, Ψ, MonoidAlgebra.lift_single, AddMonoidAlgebra.of_apply, castExponents_single]
  set S : Fin L.numComponents → ℤ := fun i => ∑ s : Σ n, Cell X n, (-1 : ℤ) ^ s.1 *
    L.linkingCocycle i (Hurewicz.pathSimplex ((arc s).map j.continuous))
  have ha₀ := L.isSquareZero_twist_exponentChar hs hadd
  have hpoint : ∀ u : Fin L.numComponents → ℂ, (∀ i, exp (2 * u i) ≠ 1) →
      ((ofFaces _ _ (ha₀ u)).IsAcyclic ↔ f u ≠ 0) ∧
        ∀ hF : (ofFaces _ _ (ha₀ u)).IsAcyclic, ∃ ε : ℤˣ, hF.torsion =
          ((ε : ℤ) : ℂ) * exp (∑ i, ((v₀ - 2 • S) i : ℂ) * u i) * f u := fun u hu => by
    obtain ⟨hiff, ε₁, h₁⟩ :=
      L.exists_sign_torsion_eq_linkingExponents j K hs x₀ arc hlift hg (hφ u) (ha₀ u)
    obtain ⟨hiff₀, h₀⟩ := key (φ u) u (hφ u) hu
    refine ⟨hiff.symm.trans hiff₀, fun hF => ⟨ε₀ * ε₁, ?_⟩⟩
    have hK := hiff.2 hF
    have e := h₁ hK hF
    rw [h₀ hK] at e
    have hexp : exp (∑ i, ((v₀ - 2 • S) i : ℂ) * u i) * (exponentChar u S : ℂ) =
        exp (∑ i, (v₀ i : ℂ) * u i) := by
      rw [coe_exponentChar, ← exp_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by simp; ring)
    have hne : (exponentChar u S : ℂ) ≠ 0 := Units.ne_zero _
    rw [← hexp] at e
    rw [Units.val_mul, Int.cast_mul]
    have hsq : ((ε₁ : ℤ) : ℂ) * (ε₁ : ℤ) = 1 := by
      rcases Int.units_eq_one_or ε₁ with rfl | rfl <;> simp
    refine mul_left_cancel₀ hne ?_
    linear_combination -((ε₁ : ℤ) : ℂ) * e -
      hF.torsion * (exponentChar u S : ℂ) * hsq
  -- one sign at all points
  have hL : IsSquareZero (fun a : Σ n, Cell X n => a.1)
      (twist (fun r s => simplexIncidence (face r.1 r.2) (face s.1 s.2))
        (fun r s => monomialUnit (g r s)) :
        _ → _ → AddMonoidAlgebra ℤ (Fin L.numComponents → ℤ)) := by
    refine hs.isSquareZero_simplexIncidence.twist
      (BasedChainComplex.isCocycle_monomialUnit fun r t t' s h₁ h₂ h₃ h₄ => ?_)
    have hsub : ∀ {r s : Σ n, Cell X n}, simplexIncidence (face r.1 r.2) (face s.1 s.2) ≠ 0 →
        face r.1 r.2 ⊆ face s.1 s.2 := fun h0 => by
      obtain ⟨v, -, e⟩ := exists_erase_of_simplexIncidence_ne_zero h0
      exact e ▸ Finset.erase_subset _ _
    rw [hadd r t s (hsub h₁) (hsub h₂), hadd r t' s (hsub h₃) (hsub h₄)]
  obtain ⟨U, hU, hUmem⟩ : ∃ U : Set (Fin L.numComponents → ℂ), IsOpen U ∧
      ∀ x, x ∈ U ↔ ∀ i, exp (2 * x i) ≠ 1 :=
    ⟨⋂ i, {x | exp (2 * x i) ≠ 1},
      isOpen_iInter_of_finite fun i => isOpen_ne.preimage (by fun_prop), fun x => by simp⟩
  obtain ⟨ε, hε⟩ := BasedChainComplex.exists_sign_forall_torsion_eq_exp_mul
    (C := ofFaces _ _ hL) (D := K.complex.baseChange Ψ) hU (k := v₀ - 2 • S)
    (hf.continuousOn.mono fun x hx i => (hUmem x).1 hx i)
    (fun u hu => by
      rw [BasedChainComplex.baseChange_twist_monomialUnit u hL (ha₀ u)]
      exact hpoint u ((hUmem u).1 hu))
    ⟨ε₀, v₀, fun u hu => by
      rw [BasedChainComplex.baseChange_baseChange]
      exact key (φ u) u (hφ u) ((hUmem u).1 hu)⟩
  refine ⟨ε, v₀ - 2 • S, fun u hu ha => ⟨(hpoint u hu).1, fun hF => ?_⟩⟩
  have e := BasedChainComplex.baseChange_twist_monomialUnit u hL (ha₀ u)
  have h' := hε u ((hUmem u).2 hu) (e ▸ hF)
  convert h' using 2
  exact e.symm

end Canon

end
