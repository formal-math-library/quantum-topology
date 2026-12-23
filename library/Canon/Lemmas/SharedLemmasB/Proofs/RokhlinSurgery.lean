/-
The Rokhlin invariants of a 3-manifold, read on framed links with even framings.
-/
import Canon.Bridge.Proofs.Export.Surgery.MatrixSignature
import Canon.Bridge.Proofs.Surgery.FramedPresentation
import Canon.Lemmas.Knot.LinkingInertia
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Topology.ThreeManifold.QuantumInvariant.Refined
import Canon.WRT.KirbyMelvin.Proofs.SpinSum

/-!
# The Rokhlin invariant of surgery on an even framed link

`FramedLink.rokhlinInvariant` is the class modulo sixteen of the signature of an even linking
matrix, and `Manifold3.IsRokhlinInvariant` is read on a spin 4-manifold that the 3-manifold
bounds.  A connected closed oriented 3-manifold has the same values of both: those of its spin
structures are those of the even framed links on which surgery gives it.

## Main results

* `SharedLemmasB.RokhlinSurgery.intSignature_eq`: the signature of a matrix of integers does not
  change when rational vectors are replaced by real ones.
* `SharedLemmasB.RokhlinSurgery.exists_isRokhlinInvariant_iff`: the comparison.
-/

open scoped Manifold ContDiff
open Metric Module

namespace SharedLemmasB.RokhlinSurgery

/-- The form of a matrix of integers has as many positive squares on rational vectors as on real
ones, and as many negative squares. -/
theorem sigPos_sigNeg_cast {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) :
    sigPos (A.map (Int.cast : ℤ → ℚ)).toQuadraticForm' =
        sigPos (A.map (Int.cast : ℤ → ℝ)).toQuadraticForm' ∧
      sigNeg (A.map (Int.cast : ℤ → ℚ)).toQuadraticForm' =
        sigNeg (A.map (Int.cast : ℤ → ℝ)).toQuadraticForm' := by
  set Q := (A.map (Int.cast : ℤ → ℚ)).toQuadraticForm'
  set R := (A.map (Int.cast : ℤ → ℝ)).toQuadraticForm'
  have hcast : ∀ x : n → ℚ, R (fun j => (x j : ℝ)) = (Q x : ℝ) := fun x => by
    simp [Q, R, Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec]
  -- a rational orthogonal basis is a real orthogonal basis
  obtain ⟨v, hv⟩ :=
    LinearMap.BilinForm.exists_orthogonal_basis (QuadraticForm.associated_isSymm ℚ Q)
  let e : Fin (finrank ℝ (n → ℝ)) ≃ Fin (finrank ℚ (n → ℚ)) := finCongr (by simp)
  let b : Basis (Fin (finrank ℝ (n → ℝ))) ℝ (n → ℝ) :=
    ((v.baseChange ℝ).map (TensorProduct.piScalarRight ℚ ℝ ℝ n)).reindex e.symm
  have hb : ∀ i, b i = fun j => (v (e i) j : ℝ) := fun i => by
    ext j
    simp [b, Basis.baseChange_apply]
  have hbo : (QuadraticMap.associated (R := ℝ) R).IsOrthoᵢ b := fun i j hij => by
    have h := congrArg (fun q : ℚ => (q : ℝ))
      ((LinearMap.congr_fun₂ (QuadraticMap.two_nsmul_associated ℚ Q) (v (e i)) (v (e j))).symm.trans
        ((congrArg (2 • ·) (hv (e.injective.ne hij))).trans (smul_zero 2)))
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, Rat.cast_sub, ← hcast,
      Rat.cast_zero] at h
    refine (smul_eq_zero.1 ((LinearMap.congr_fun₂ (QuadraticMap.two_nsmul_associated ℝ R) (b i)
      (b j)).trans ?_)).resolve_left two_ne_zero
    simpa [QuadraticMap.polar, hb, Pi.add_def] using h
  have hw : ∀ i, R (b i) = (Q (v (e i)) : ℝ) := fun i => by rw [hb, hcast]
  have hn : ∀ s : Set (Fin (finrank ℚ (n → ℚ))), s.ncard = (e ⁻¹' s).ncard := fun s =>
    (Set.ncard_preimage_of_injective_subset_range e.injective fun i _ => e.surjective i).symm
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨Q.isometryEquivWeightedSumSquares v hv⟩,
    QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨R.isometryEquivWeightedSumSquares b hbo⟩,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨Q.isometryEquivWeightedSumSquares v hv⟩,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨R.isometryEquivWeightedSumSquares b hbo⟩]
  simp only [hw, Rat.cast_pos, Rat.cast_lt_zero]
  exact ⟨hn _, hn _⟩

/-- The signature of a matrix of integers, taken on rational vectors, is that of its form on real
vectors. -/
theorem intSignature_eq {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) :
    A.intSignature = Canon.IntegralForm.signature A := by
  obtain ⟨h1, h2⟩ := sigPos_sigNeg_cast A
  rw [Matrix.intSignature, h1, h2]
  rfl

variable (M : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier]
  (p₀ : Manifold.OrientedFrameBundle M.orientation)

/-- The spin structure that belongs to the empty sublink of an even framed link has the signature of
the link for its Rokhlin invariant. -/
theorem isRokhlinInvariant_of_presentsSpin {E : Canon.SpatialFramedLink}
    (hE : ∀ i, Even (E.framingNumber i)) {s : Canon.ManifoldSpinStructure M.toOther.orientation 3}
    (h : E.PresentsSpin ∅ s) :
    Manifold3.IsRokhlinInvariant
      ((Manifold.SpinStructureB.otherEquiv p₀ Canon.Bordism.finrank_three le_rfl).symm s)
      (Canon.IntegralForm.signature E.linkingMatrix : ZMod 16) := by
  have : ConnectedSpace M.toOther.carrier := ‹ConnectedSpace M.carrier›
  obtain ⟨W, _, τ, hτ⟩ := M.toOther.exists_spinFilling s
  obtain ⟨k, hk, hkm⟩ :=
    W.exists_hasSignature_residue hτ h (E.hasRokhlinResidue_empty_of_even hE)
  rw [← hkm]
  exact Manifold3.isRokhlinInvariant_of_isSpinExtension (M := M.toOther) p₀ hτ hk

/-- The Rokhlin invariants of the spin structures of a connected closed oriented 3-manifold are the
invariants of the even linking matrices of the framed links on which surgery gives it. -/
theorem exists_isRokhlinInvariant_iff (m : ZMod 16) :
    (∃ σ : Manifold.SpinStructureB M.orientation p₀, Manifold3.IsRokhlinInvariant σ m) ↔
      ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
        (Λ : {Λ : Matrix (Fin n) (Fin n) ℤ // Λ.IsSymm ∧ ∀ k, Even (Λ k k)}),
        Kirby.IsSurgery L M.carrier M.orientation ∧ L.toLink.linkingMatrix L.framing = Λ ∧
          FramedLink.rokhlinInvariant Λ = m := by
  have : ConnectedSpace M.toOther.carrier := ‹ConnectedSpace M.carrier›
  have hdiag : ∀ (E : Canon.SpatialFramedLink) i, E.linkingMatrix i i = E.framingNumber i :=
    fun E i => dif_pos rfl
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨E, hE, h⟩ := M.toOther.exists_even_presentsSpin
      (Manifold.SpinStructureB.otherEquiv p₀ Canon.Bordism.finrank_three le_rfl σ)
    have h1 := isRokhlinInvariant_of_presentsSpin M p₀ hE h
    rw [Equiv.symm_apply_apply] at h1
    obtain ⟨τ, ψ, θ, hτ, g, -⟩ := h
    refine ⟨E.numComponents, (Knot.IntFramedLink.ofPeriodOne E (Equiv.refl _)).toSphere,
      ⟨E.linkingMatrix, E.isSymm_linkingMatrix, fun i => (hdiag E i).symm ▸ hE i⟩,
      Kirby.isSurgery_of_isIntegralSurgery ⟨τ, ψ, θ, hτ, g⟩ (Equiv.refl _), ?_, ?_⟩
    · rw [Knot.IntFramedLink.linkingMatrix_toSphere_ofPeriodOne, Equiv.coe_refl,
        Matrix.submatrix_id_id]
    · rw [FramedLink.rokhlinInvariant, intSignature_eq]
      exact ((WRT.isKirbyMelvinValue_four_iff_eq_sum_rokhlin_proved M p₀).2.1 σ).unique h1 hσ
  · rintro ⟨n, L, ⟨Λ, hΛ, hL⟩, hM, rfl, rfl⟩
    obtain ⟨F, e, hF⟩ := Knot.IntFramedLink.exists_isotopicB_ofPeriodOne L
    obtain ⟨G, τ, ψ, θ, hFG, hτ, g⟩ := (hM.isPresentedBy_other (T := M.toOther)
      ⟨_, M.orientation.preserves_diffeomorph_refl⟩ hF rfl fun _ => rfl).exists_gluing
    have hG : ∀ i, Even (G.linkingMatrix i i) := fun i => by
      obtain ⟨a, s, hs⟩ := hFG.exists_linkingMatrix_eq
      obtain ⟨b, ε, -, hb⟩ := hF
      obtain ⟨j, rfl⟩ := a.surjective i
      obtain ⟨k, rfl⟩ := e.surjective j
      rw [hs, Int.units_mul_self, Units.val_one, one_mul, hdiag]
      have h := hL (b k)
      rw [Knot.Link.linkingMatrix_apply_self, ← hb] at h
      exact h
    have hsig : Canon.IntegralForm.signature G.linkingMatrix =
        Canon.IntegralForm.signature (L.toLink.linkingMatrix L.framing) := by
      rw [Canon.IntegralForm.signature, hFG.inertia_eq.1, hFG.inertia_eq.2,
        ← Export.signature_map_intCast_eq_integralFormSignature hΛ, Matrix.signature,
        ← hF.posInertia_linkingMatrix_eq, ← hF.negInertia_linkingMatrix_eq,
        Knot.IntFramedLink.posInertia_linkingMatrix_ofPeriodOne,
        Knot.IntFramedLink.negInertia_linkingMatrix_ofPeriodOne]
      rfl
    obtain ⟨s, hs⟩ := G.exists_spin_of_isCharacteristicSet hτ g
      ((Canon.isCharacteristicSet_empty_iff _).2 hG)
    rw [FramedLink.rokhlinInvariant, intSignature_eq, ← hsig]
    exact ⟨_, isRokhlinInvariant_of_presentsSpin M p₀ (fun i => hdiag G i ▸ hG i)
      ⟨τ, ψ, θ, hτ, g, hs⟩⟩

end SharedLemmasB.RokhlinSurgery
