/-
Signatures at characters on the nerves of a closed oriented manifold with an action.
-/
import Canon.Lemmas.TopologicalTheories.CG.Locality.FundamentalTranslation
import Canon.Lemmas.TopologicalTheories.Rho.Duality.Controlled

/-!
# Signatures at characters on a fine nerve

Let a finite commutative group act on a closed oriented four-manifold by isometries which keep
the orientation.  On the fine nerves the symmetrised cup product on the fundamental cycle, with
its controlled inverse and the matrices of the translations, satisfies the hypotheses of the
locality theorem.  So multiplying a character by one trivial on the isotropy groups keeps the
signature of the translated cup product on the cocycles of the nerve.

## Main definitions

* `FarTopology.CG.translations`: the matrices of the group on a nerve.

## Main results

* `FarTopology.CG.exists_radius_nerve_signature_eq`.
-/

open Matrix AlgebraicTopology TopologicalFour.LTwo FarTopology.Rho.Duality

noncomputable section

namespace FarTopology.CG

variable {X : Type} [MetricSpace X] {G : Type} [CommGroup G] [MulAction G X] [IsIsometricSMul G X]

/-- The matrices of the group on the complex of a nerve in dimension four. -/
def translations {ε : ℝ} (N : Nerve X ε) (g : G) : Matrix (Idx N 4) (Idx N 4) ℚ :=
  transport N 4 (translation g⁻¹)

/-- The translations form a translation family for the symmetrised cup product. -/
theorem isTranslationFamily_translations [CompactSpace X] {ε : ℝ} (hε : 0 < ε) (N : Nerve X ε)
    {O : singularChain X 4 → X → Prop} (hO : IsOrientation O)
    (hgO : ∀ g : G, MapsOrientation (translation (X := X) g) O O) {z : singularChain X 4}
    (hz : IsOrientedFundamentalChain O Set.univ z) {r : ℝ} {ψ : Matrix (Idx N 4) (Idx N 4) ℚ}
    (hψ : IsControlledDuality N z r ψ) (hεr : ε ≤ r) :
    IsTranslationFamily (idxPos N 4) (20 * r) (coboundary N 4) (symmetrise (cupMatrix N z))
      (translations (G := G) N) := by
  classical
  have hlg := isLocallyGenerating_of_fundamental (m := 3) hO hz
  have hP : IsShiftHomotopic (coboundary N 4) (idxPos N 4) (1 : G) r
      (symmetrise (cupMatrix N z)) (cupMatrix N z) := by
    obtain ⟨H, hH, e⟩ := hψ.form
    exact ⟨H, isShiftLocal_one_iff.2 hH, e⟩
  have hchain : ∀ g : G, coboundary N 4 * translations N g = translations N g * coboundary N 4 :=
    fun g => coboundary_mul_transport N 4 _
  have hloc : ∀ g : G, IsShiftLocal (idxPos N 4) g (3 * r) (translations N g) := fun g =>
    (isShiftLocal_transport N 4 g).mono (by linarith)
  have hsmall : ∀ σ ∈ (smallCycle N z).support, ∀ t u,
      dist (SingularSimplex.toMap σ t) (SingularSimplex.toMap σ u) ≤ ε := fun σ hσ t u =>
    (N.dist_lt_of_isSmall (isSmall_of_mem_smallCycle N hσ) t u).le
  refine ⟨hchain, fun g => (hloc g).mono (by linarith), fun g => ?_, fun a b => ?_⟩
  · obtain ⟨b, hb, hbs⟩ := exists_small_boundary N hO hz (hgO g)
    have hinv : IsShiftHomotopic (coboundary N 4) (idxPos N 4) g (20 * r)
        (cupMatrix N z * translations N g) ((translations N g⁻¹)ᵀ * cupMatrix N z) := by
      simp only [translations, inv_inv]
      exact (exists_cupPair_invariant (N := N) (m := 3) hε hε.le g
        (singularChainBoundary_smallCycle N (m := 3) hlg.1) hsmall hb hbs).mono (by linarith)
    have h1 := hP.mul_right (hloc g) (hchain g)
    have h2 : IsShiftHomotopic (coboundary N 4) (idxPos N 4) g (3 * r + r)
        ((translations N g⁻¹)ᵀ * symmetrise (cupMatrix N z))
        ((translations N g⁻¹)ᵀ * cupMatrix N z) := by
      have h := hP.mul_left (by simpa using (hloc g⁻¹).transpose)
        (show (coboundary N 4)ᵀ * (translations (G := G) N g⁻¹)ᵀ =
            (translations N g⁻¹)ᵀ * (coboundary N 4)ᵀ by
          rw [← transpose_mul, ← transpose_mul, hchain])
      rwa [mul_one] at h
    rw [one_mul] at h1
    exact ((h1.mono (by linarith)).trans hinv).trans (h2.symm.mono (by linarith))
  · obtain ⟨H, E, hH, hE, e⟩ := exists_transport_mul_transport N 4 hε a b
    have hφS : IsSupportedIn (fun i => ¬FarTopology.Rho.Duality.IsTop i)
        (symmetrise (cupMatrix N z)) :=
      isSupportedIn_of_degree fun i j h => by
        by_cases h' : cupMatrix N z i j = 0
        · exact (add_comm _ _).trans (isSupported_cupMatrix (z := z) j i fun h'' => h (by
            simp [symmetrise, h', h'']))
        · exact isSupported_cupMatrix i j h'
    refine ⟨symmetrise (cupMatrix N z) * H, ?_, ?_⟩
    · have h := (isShiftLocal_one_iff (G := G).2 hψ.isLocal_form).mul hH
      rw [one_mul] at h
      exact h.mono (by linarith)
    · have hd := hψ.pair.chain_φ
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hd
      simp only [translations]
      rw [Matrix.mul_assoc, ← Matrix.mul_sub, e, Matrix.mul_add, Matrix.mul_add,
        hφS.mul_eq_zero hE (fun i h h' => h h'), add_zero, ← Matrix.mul_assoc, ← hd,
        Matrix.mul_assoc, Matrix.mul_assoc (symmetrise _) H]

/-- **Multiplying a character by one trivial on the isotropy groups keeps the signature on a fine
nerve** of a closed oriented four-manifold. -/
theorem exists_radius_nerve_signature_eq [CompactSpace X] [Fintype G]
    (hX : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4)), x ∈ Φ.source)
    {O : singularChain X 4 → X → Prop} (hO : IsOrientation O)
    (hgO : ∀ g : G, MapsOrientation (translation (X := X) g) O O) {z : singularChain X 4}
    (hz : IsOrientedFundamentalChain O Set.univ z) (η : G →* Circle)
    (hη : ∀ (g : G) (x : X), g • x = x → η g = 1) :
    ∃ δ > 0, ∀ (ε : ℝ) (N : Nerve X ε), 0 < ε → ε ≤ δ → ∀ χ : G →* Circle,
      (realForm (∑ g, ((χ * η) g : ℂ) •
          (translatedForm (symmetrise (cupMatrix N z)) (translations N) g).map
            (Rat.castHom ℂ))).signatureOn (cycles ((coboundary N 4).map (Rat.castHom ℂ))) =
        (realForm (∑ g, (χ g : ℂ) •
          (translatedForm (symmetrise (cupMatrix N z)) (translations N) g).map
            (Rat.castHom ℂ))).signatureOn (cycles ((coboundary N 4).map (Rat.castHom ℂ))) := by
  classical
  obtain ⟨r₀, hr₀, hmain⟩ := exists_radius_signature_translatedForm_eq η hη
  set r := r₀ / 20 with hr_def
  have hr : 0 < r := div_pos hr₀ (by norm_num)
  obtain ⟨δ, hδ, hdual⟩ := exists_controlledDuality hX
    (isLocallyGenerating_of_fundamental (m := 3) hO hz) hr
  refine ⟨min δ r, lt_min hδ hr, fun ε N hε hεδ χ => ?_⟩
  obtain ⟨ψ, hψ⟩ := hdual ε N hε (hεδ.trans (min_le_left _ _))
  have hεr : ε ≤ r := hεδ.trans (min_le_right _ _)
  obtain ⟨H, hH, e⟩ := hψ.homotopy
  exact hmain (Idx N 4) (idxPos N 4) (20 * r) (coboundary N 4) (symmetrise (cupMatrix N z)) ψ
    (translations N) (by positivity) (le_of_eq (by rw [hr_def]; ring))
    ((isLocal_coboundary N 4).mono (by linarith)) (hψ.isLocal_form.mono (by linarith))
    (hψ.isLocal_inverse.mono (by linarith)) hψ.pair
    ⟨H, isShiftLocal_one_iff.2 (hH.mono (by linarith)), e⟩
    (isTranslationFamily_translations hε N hO hgO hz hψ hεr) χ

end FarTopology.CG

end
