/-
The parameters whose polarisation is transversal to a second Lagrangian.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Family.PolarisationFamily
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.TransversalPolarisation

/-!
# Transversal parameters

Fix a point of the Lagrangian of a family of words and an isotropic tangent space of half the
dimension there, the tangent space of a second Lagrangian. The parameters over the point whose
polarisation meets it in zero form a nonempty path connected set: so the universal family covers
the intersection of the two Lagrangians by charts with connected fibres.

## Main definitions

* `FarTopology.SkeinFloer.transversalParams`: the set.

## Main results

* `FarTopology.SkeinFloer.isPathConnected_transversalParams`
-/

open Matrix Filter Topology Set

noncomputable section

namespace FarTopology.SkeinFloer

variable {g : ℕ}

/-- The polarisation depends affinely on the symmetric map. -/
theorem polarisationFrame_eq_add {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (B : X →L[ℂ] X →L[ℂ] ℂ) (D : (Fin n → ℂ) →L[ℂ] X) (W : X →L[ℂ] Fin n → ℂ)
    (S : (Fin n → ℂ) →L[ℂ] Fin n → ℂ) (a : Fin n → ℂ) :
    polarisationFrame B D W S a = D (S a) + polarisationFrame B D W 0 a := by
  simp [polarisationFrame]
  abel

variable (v : Fin g ⊕ Fin g → FreeGroup (Fin g)) (w : Fin g → FreeGroup (Fin g ⊕ Fin g))

/-- The parameters over `m` whose polarisation is transversal to the range of `δ`. -/
def transversalParams (m : SurfaceTuple g) (δ : (Fin (g * 3) → ℂ) →L[ℂ] SurfaceTuple g) :
    Set (PolarisationParam g) :=
  {t ∈ polarisationParams g | wordMap v (paramTuple t.1) = m ∧
    ∀ a c, fderiv ℂ (polarisedMap v w) (t, 0) (0, (0 : Fin (g * 3) → ℂ), a) = δ c → c = 0}

variable {v w} (hv : FreeGroup.lift v (Surface.surfaceRelator g) = 1)
  (hw : ∀ j, FreeGroup.lift v (w j) = FreeGroup.of j)

/-- The form at a point depends on the parameter only through the point. -/
theorem pointForm_congr {t t' : PolarisationParam g} (ht : t ∈ polarisationParams g)
    (ht' : t' ∈ polarisationParams g) (h : paramTuple t.1 = paramTuple t'.1) :
    pointForm v t.1 = pointForm v t'.1 := by
  ext ξ η
  rw [pointForm_apply ht, pointForm_apply ht', h]

include hv hw in
/-- **The transversal parameters over a point form a nonempty path connected set.** -/
theorem isPathConnected_transversalParams {y : Fin g → Fin 2 → Fin 2 → ℂ}
    (hy : ∀ j, (Matrix.of (y j)).det = 1) {δ : (Fin (g * 3) → ℂ) →L[ℂ] SurfaceTuple g}
    (hinj : Function.Injective δ)
    (htr : ∀ c s, ((Matrix.of (wordMap v y s)).adjugate * Matrix.of (δ c s)).trace = 0)
    (hiso : ∀ c c', twistedSurfaceForm stabilise (wordMap v y) (δ c) (δ c') = 0) :
    IsPathConnected (transversalParams v w (wordMap v y) δ) := by
  set m := wordMap v y with hm
  have hmdet : ∀ s, (Matrix.of (m s)).det = 1 := det_wordMap hy
  let t₀ : PolarisationParam g := (y, 0)
  have ht₀ : t₀ ∈ polarisationParams g := fun j => by simp [t₀, hy j]
  have hy₀ : paramTuple t₀.1 = y := funext fun j => detNormalise_of_det_eq_one (hy j)
  set B := pointForm v t₀.1 with hB
  set D := lagrangianTangent v t₀.1 with hD
  set W := lagrangianRetraction v w t₀.1 with hW
  let N₀ := polarisationFrame B D W 0
  have hinv := isInvertible_pointForm hv ht₀
  have hDD := pointForm_lagrangianTangent hv ht₀ hw
  have hWD := lagrangianRetraction_tangent ht₀ hw
  -- coordinates in the frame with `S = 0`
  let T : (Fin (g * 3) → ℂ) × (Fin (g * 3) → ℂ) →ₗ[ℂ] Fin g ⊕ Fin g → Fin 3 → ℂ :=
    (D.toLinearMap.coprod N₀.toLinearMap)
  have hTinj : Function.Injective T := injective_polarisedFrame hinv (pointForm_skew t₀.1) hDD hWD
    (S := 0) (fun a b => by simp)
  let E := LinearEquiv.ofBijective T ⟨hTinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_pi_fintype]; ring)).1 hTinj⟩
  let d : (Fin (g * 3) → ℂ) →ₗ[ℂ] Fin g ⊕ Fin g → Fin 3 → ℂ :=
    (leftCoord m).toLinearMap ∘ₗ δ.toLinearMap
  have hδd : ∀ c, leftTangent m (d c) = δ c := fun c => leftTangent_leftCoord hmdet (htr c)
  let Q : (Fin (g * 3) → ℂ) →ₗ[ℂ] Fin (g * 3) → ℂ :=
    LinearMap.fst ℂ _ _ ∘ₗ E.symm.toLinearMap ∘ₗ d
  let P : (Fin (g * 3) → ℂ) →ₗ[ℂ] Fin (g * 3) → ℂ :=
    LinearMap.snd ℂ _ _ ∘ₗ E.symm.toLinearMap ∘ₗ d
  have hdQP : ∀ c, d c = D (Q c) + N₀ (P c) := fun c => (E.apply_symm_apply (d c)).symm
  set Qm := LinearMap.toMatrix' Q with hQm
  set Pm := LinearMap.toMatrix' P with hPm
  have hQP : (Pmᵀ * Qm).IsSymm := by
    have h : ∀ c c', P c ⬝ᵥ Q c' = P c' ⬝ᵥ Q c := fun c c' => by
      have h1 := form_polarisedFrame hinv (pointForm_skew t₀.1) hDD hWD (S := 0)
        (fun a b => by simp) (Q c, P c) (Q c', P c')
      have h2 : B (d c) (d c') = stdForm (g * 3) (Q c, P c) (Q c', P c') := by
        rw [hdQP c, hdQP c']
        simpa only [N₀, hB, hD, hW] using h1
      rw [stdForm_apply, hB, pointForm_apply ht₀, hy₀, hδd, hδd, hiso] at h2
      linear_combination -h2
    refine Matrix.IsSymm.ext fun i j => ?_
    simpa [Matrix.mul_apply, hQm, hPm, LinearMap.toMatrix'_apply, dotProduct] using
      h (Pi.single j 1) (Pi.single i 1)
  have hker : ∀ c, Qm *ᵥ c = 0 → Pm *ᵥ c = 0 → c = 0 := fun c hQc hPc => by
    rw [hQm, LinearMap.toMatrix'_mulVec] at hQc
    rw [hPm, LinearMap.toMatrix'_mulVec] at hPc
    refine hinj ?_
    rw [← hδd c, hdQP, hQc, hPc, map_zero, map_zero, add_zero, map_zero, map_zero]
  -- transversality is a determinant
  let σm : (Fin (g * 3) → Fin (g * 3) → ℂ) → Matrix (Fin (g * 3)) (Fin (g * 3)) ℂ :=
    fun σ => (1 / 2 : ℂ) • (Matrix.of σ + (Matrix.of σ)ᵀ)
  have htrans : ∀ t ∈ polarisationParams g, paramTuple t.1 = y →
      ((∀ a c, fderiv ℂ (polarisedMap v w) (t, 0) (0, (0 : Fin (g * 3) → ℂ), a) = δ c → c = 0) ↔
        (Qm + -σm t.2 * Pm).det ≠ 0) := by
    intro t ht hty
    have hNS : ∀ a, complementFrame v w t a = D (symmetricPart t.2 a) + N₀ a := fun a => by
      rw [complementFrame, pointForm_congr ht ht₀ (hty.trans hy₀.symm), polarisationFrame_eq_add]
      simp only [lagrangianTangent, lagrangianRetraction, hty, hy₀, N₀, hB, hD, hW]
    have hiff : ∀ a c, fderiv ℂ (polarisedMap v w) (t, 0) (0, (0 : Fin (g * 3) → ℂ), a) = δ c ↔
        symmetricPart t.2 a = Q c ∧ a = P c := by
      intro a c
      rw [fderiv_polarisedMap_base hv ht, hty, map_zero, zero_add, ← hδd c]
      refine ⟨fun h => ?_, fun h => by rw [hNS, h.1, hdQP, ← h.2]⟩
      have h1 := congrArg (leftCoord m) h
      rw [hm, leftCoord_leftTangent (det_wordMap hy), leftCoord_leftTangent (det_wordMap hy),
        hNS, hdQP] at h1
      exact Prod.ext_iff.1 (hTinj (a₁ := (symmetricPart t.2 a, a)) (a₂ := (Q c, P c)) h1)
    have hmat : ∀ c, (Qm + -σm t.2 * Pm) *ᵥ c = Q c - symmetricPart t.2 (P c) := fun c => by
      rw [Matrix.add_mulVec, Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
        LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, sub_eq_add_neg]
      rfl
    refine ⟨fun h hdet => ?_, fun h a c hac => ?_⟩
    · obtain ⟨c, hc, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
      rw [hmat, sub_eq_zero] at hc0
      exact hc (h (P c) c ((hiff _ _).2 ⟨hc0.symm, rfl⟩))
    · obtain ⟨h1, rfl⟩ := (hiff a c).1 hac
      by_contra hc
      exact h (Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, hc, by rw [hmat, h1, sub_self]⟩)
  -- the set is a product
  let F₁ : Set (Fin g → Fin 2 → Fin 2 → ℂ) :=
    Set.univ.pi fun j => {a | 0 < (Matrix.of a).det.re ∧ detNormalise a = y j}
  let F₂ : Set (Fin (g * 3) → Fin (g * 3) → ℂ) := {σ | (Qm + -σm σ * Pm).det ≠ 0}
  have hset : transversalParams v w m δ = F₁ ×ˢ F₂ := by
    ext t
    constructor
    · rintro ⟨ht, htm, htt⟩
      have hty : paramTuple t.1 = y := by
        rw [← wordMap_wordMap hw (det_paramTuple ht), htm, hm, wordMap_wordMap hw hy]
      exact ⟨fun j _ => ⟨ht j, congrFun hty j⟩, (htrans t ht hty).1 htt⟩
    · rintro ⟨h1, h2⟩
      have ht : t ∈ polarisationParams g := fun j => (h1 j trivial).1
      have hty : paramTuple t.1 = y := funext fun j => (h1 j trivial).2
      exact ⟨ht, by rw [hty], (htrans t ht hty).2 h2⟩
  rw [hset]
  refine IsPathConnected.prod ?_ ?_
  · refine ⟨y, fun j _ => ⟨by simp [hy j], detNormalise_of_det_eq_one (hy j)⟩, fun {x} hx => ?_⟩
    have hj := fun j => joinedIn_detNormalise (x := y j) (x' := x j) (by simp [hy j])
      (hx j trivial).1 (detNormalise_of_det_eq_one (hy j)) (hx j trivial).2
    choose γ hγ using hj
    exact ⟨Path.pi γ, fun s j _ => hγ j s⟩
  · have hsymm : ∀ σ, (σm σ).IsSymm := fun σ => Matrix.IsSymm.ext fun i j => by
      simp [σm]
      ring
    have hfix : ∀ S : Matrix (Fin (g * 3)) (Fin (g * 3)) ℂ, S.IsSymm →
        -σm (Matrix.of.symm (-S)) = S := fun S hS => by
      simp only [σm, Equiv.apply_symm_apply, Matrix.transpose_neg, hS.eq]
      module
    have hT := isPathConnected_setOf_det_add_mul_ne_zero hQP hker
    have himg := hT.image (f := fun S : Matrix (Fin (g * 3)) (Fin (g * 3)) ℂ =>
      Matrix.of.symm (-S)) (continuous_id.neg)
    obtain ⟨σ₀, hσ₀, hjoin⟩ := himg
    have hsub : (fun S : Matrix (Fin (g * 3)) (Fin (g * 3)) ℂ => Matrix.of.symm (-S)) ''
        {S | S.IsSymm ∧ (Qm + S * Pm).det ≠ 0} ⊆ F₂ := by
      rintro _ ⟨S, hS, rfl⟩
      show (Qm + -σm _ * Pm).det ≠ 0
      rw [hfix S hS.1]
      exact hS.2
    refine ⟨σ₀, hsub hσ₀, fun {σ} hσ => ?_⟩
    have h1 : JoinedIn F₂ (Matrix.of.symm (σm σ)) σ := by
      refine JoinedIn.of_segment_subset fun z hz => ?_
      obtain ⟨a, b, -, -, hab, rfl⟩ := hz
      show (Qm + -σm _ * Pm).det ≠ 0
      have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
      rw [show σm (a • Matrix.of.symm (σm σ) + b • σ) = σm σ from ?_]
      · exact hσ
      ext i j
      simp only [σm, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply,
        Pi.add_apply, Pi.smul_apply, Matrix.of_symm_apply,
        Complex.real_smul, smul_eq_mul]
      linear_combination (1 / 2 : ℂ) * (σ i j + σ j i) * hab'
    refine ((hjoin ⟨-σm σ, ⟨(hsymm σ).neg, hσ⟩, ?_⟩).mono hsub).trans h1
    simp

end FarTopology.SkeinFloer
