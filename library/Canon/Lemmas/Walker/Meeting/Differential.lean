/-
The differential of a map of classes of SU(2)-representations, from a map of representations.
-/
import Canon.Lemmas.SU2Rep.WordFamily
import Canon.Lemmas.Walker.BaseCase.ClassFamily
import Canon.Lemmas.Walker.Meeting.Sign
import Canon.Lemmas.Walker.Perturbation.Curve

/-!
# The differential of a map of classes of representations

A map of spaces of representations in `SU(2)` that is smooth in the matrix entries has a derivative
at every representation, a linear map of velocities.  If it commutes with conjugation, this
derivative gives the differential of the map that it induces on the irreducible locus of a free
group, in the form in which the sign of a meeting is computed from it.

## Main results

* `ComparisonTheorems.Walker.exists_velocityMap`: the derivative of a smooth map.
* `ComparisonTheorems.Walker.exists_curve_hasVelocity`: crossed homomorphisms of free groups are
  velocities.
* `ComparisonTheorems.Walker.exists_isFramePair`: the differential of the map of classes.
-/

open Matrix Casson Casson.HeegaardSign SU2Rep Casson.IsCassonOrientation
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {g k n : ℕ} {Γ G : Type*} [Group Γ] [Group G]
  {φ : (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}

/-- A map of spaces of representations that is smooth in the matrix entries carries the velocities
at a given representation linearly to velocities. -/
theorem exists_velocityMap
    (hφ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G) (F : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ σ, F (fun i p q => (σ (δ i)).1 p q) = fun p q => (φ σ γ).1 p q)
    (σ₀ : G →* specialUnitaryGroup (Fin 2) ℂ) :
    ∃ L : (G → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] Γ → Matrix (Fin 2) (Fin 2) ℂ,
      ∀ σ X, σ 0 = σ₀ → HasVelocity σ X → HasVelocity (fun t => φ (σ t)) (L X) := by
  choose k δ F hF hFφ using hφ
  let e : Γ → (G → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] Fin 2 → Fin 2 → ℂ := fun γ =>
    (fderiv ℝ (F γ) fun i p q => (σ₀ (δ γ i)).1 p q).toLinearMap ∘ₗ LinearMap.pi fun i =>
      (Matrix.ofLinearEquiv ℝ).symm.toLinearMap ∘ₗ
        LinearMap.mulRight ℝ (σ₀ (δ γ i)).1 ∘ₗ LinearMap.proj (δ γ i)
  refine ⟨LinearMap.pi fun γ => (LinearMap.mulRight ℝ ((φ σ₀ γ)⁻¹.1)) ∘ₗ
    (Matrix.ofLinearEquiv ℝ).toLinearMap ∘ₗ e γ, fun σ X h0 hX => ?_⟩
  subst h0
  refine hasVelocity_of_hasDerivAt fun γ i j => ?_
  have h1 : HasDerivAt (fun t => fun i p q => (σ t (δ γ i)).1 p q)
      (fun i p q => (X (δ γ i) * (σ 0 (δ γ i)).1) p q) 0 :=
    hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun p => hasDerivAt_pi.2 fun q =>
      hX.hasDerivAt (δ γ i) p q
  have h2 := ((hF γ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h3 := hasDerivAt_pi.1 (hasDerivAt_pi.1 h2 i) j
  simp only [Function.comp_def, hFφ] at h3
  exact h3

/-- The differential of a map of irreducible loci along the classes of a smooth curve of
representations. -/
theorem mfderiv_tangentOfCocycle_curve [HasTraceCharts G k] [HasTraceCharts Γ n]
    (hG : HasTangentCharts G k) (hΓ : HasTangentCharts Γ n)
    {r : irreducibleLocus G → irreducibleLocus Γ} (hrs : ContMDiff (𝓡 k) (𝓡 n) ∞ r)
    {τ : ℝ → G →* specialUnitaryGroup (Fin 2) ℂ} {θ : ℝ → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hτ : ∀ δ p q, ContDiff ℝ ∞ fun t => (τ t δ).1 p q)
    (hθ : ∀ δ p q, ContDiff ℝ ∞ fun t => (θ t δ).1 p q)
    (hr : ∀ t (h : RepSpace.mk (τ t) ∈ irreducibleLocus G), (r ⟨_, h⟩).1 = RepSpace.mk (θ t))
    (hτ0 : RepSpace.mk (τ 0) ∈ irreducibleLocus G) (hθ0 : RepSpace.mk (θ 0) ∈ irreducibleLocus Γ) :
    mfderiv (𝓡 k) (𝓡 n) r ⟨_, hτ0⟩ (tangentOfCocycle hτ0 (familyVelocity τ 0 1)) =
      tangentOfCocycle (n := n) hθ0 (familyVelocity θ 0 1) := by
  classical
  obtain ⟨γ₁, γ₂, hne⟩ :=
    (forall_invariant_iff_exists_not_commute (τ 0)).1 (mk_mem_irreducibleLocus_iff.1 hτ0)
  set S : Set ℝ := {t | (τ t γ₁).1 * (τ t γ₂).1 ≠ (τ t γ₂).1 * (τ t γ₁).1}
  have hS : IsOpen S := by
    have hc : ∀ δ, Continuous fun t => (τ t δ).1 := fun δ =>
      continuous_matrix fun p q => (hτ δ p q).continuous
    exact isOpen_ne_fun ((hc γ₁).mul (hc γ₂)) ((hc γ₂).mul (hc γ₁))
  have hS0 : (0 : ℝ) ∈ S := fun e => hne (Subtype.ext e)
  have hirr : ∀ t ∈ S, RepSpace.mk (τ t) ∈ irreducibleLocus G := fun t ht =>
    mk_mem_irreducibleLocus_iff.2 ((forall_invariant_iff_exists_not_commute _).2
      ⟨γ₁, γ₂, fun e => ht (congrArg Subtype.val e)⟩)
  set L : ℝ → irreducibleLocus G := fun t =>
    if ht : t ∈ S then ⟨_, hirr t ht⟩ else ⟨_, hτ0⟩ with hL
  have hLS : ∀ t ∈ S, (L t).1 = RepSpace.mk (τ t) := fun t ht => by simp [hL, dif_pos ht]
  have hL0 : L 0 = ⟨_, hτ0⟩ := Subtype.ext (hLS 0 hS0)
  have hMS : ∀ t ∈ S, ((r ∘ L) t).1 = RepSpace.mk (θ t) := fun t ht => by
    rw [Function.comp_apply, show L t = ⟨_, hirr t ht⟩ from Subtype.ext (hLS t ht), hr]
  have h1 := hG.mfderiv_of_family hS (fun δ p q => (hτ δ p q).contDiffOn) hLS hS0 hτ0 (1 : ℝ)
  have h2 := hΓ.mfderiv_of_family hS (fun δ p q => (hθ δ p q).contDiffOn) hMS hS0 hθ0 (1 : ℝ)
  have hLd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 k) L 0 :=
    (contMDiffAt_of_family (n := k) hS (fun δ p q => (hτ δ p q).contDiffOn) hLS
      hS0).mdifferentiableAt (by simp)
  rw [mfderiv_comp (0 : ℝ) (hrs.mdifferentiableAt (by simp)) hLd] at h2
  rw [← h1, ← h2]
  exact congrArg (fun x => mfderiv (𝓡 k) (𝓡 n) r x (mfderiv 𝓘(ℝ, ℝ) (𝓡 k) L 0 (1 : ℝ))) hL0.symm

/-- Every crossed homomorphism of a free group at a representation is the velocity of a smooth
curve. -/
theorem exists_curve_hasVelocity (c : FreeGroupBasis (Fin g) G)
    {σ : G →* specialUnitaryGroup (Fin 2) ℂ} {u : G → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ cocycles σ) : ∃ τ : ℝ → G →* specialUnitaryGroup (Fin 2) ℂ, τ 0 = σ ∧
      (∀ δ p q, ContDiff ℝ ∞ fun t => (τ t δ).1 p q) ∧ HasVelocity τ u := by
  set ρ : FreeGroup (Fin g) →* specialUnitaryGroup (Fin 2) ℂ := σ.comp (FreeGroup.lift c)
  have hc : ∀ δ, FreeGroup.lift c (c.repr δ) = δ := fun δ => by
    simpa using DFunLike.congr_fun (c.ext_hom ((FreeGroup.lift c).comp c.repr.toMonoidHom)
      (MonoidHom.id G) fun i => by simp) δ
  have hu' : freeCocycle ρ (su2Family _ (sideCoords c u)) = u ∘ FreeGroup.lift c := by
    rw [comp_eq_freeCocycle σ (FreeGroup.lift c) hu.2]
    congr 1
    funext i
    rw [su2Family_apply, FreeGroup.lift_apply_of]
    exact su2Mat_su2CoordLin (hu.1 (c i))
  have h0 : (wordFamily (fun i => ρ (FreeGroup.of i)) 0).comp c.repr.toMonoidHom = σ :=
    c.ext_hom _ _ fun i => by simp [wordFamily, genFamily_zero, ρ]
  refine ⟨fun t => (wordFamily (fun i => ρ (FreeGroup.of i)) (t • sideCoords c u)).comp
    c.repr.toMonoidHom, by simpa using h0, fun δ p q => (contDiff_wordFamily _ (c.repr δ) p q).comp
      (contDiff_id.smul contDiff_const), ?_⟩
  have h1 := hasVelocity_of_hasDerivAt (ρ := fun t => (wordFamily (fun i => ρ (FreeGroup.of i))
    (t • sideCoords c u)).comp c.repr.toMonoidHom) fun δ i j =>
      hasDerivAt_wordFamily_smul ρ (sideCoords c u) (c.repr δ) i j
  convert h1 using 1
  funext δ
  rw [hu', zero_smul, h0, Matrix.mul_assoc]
  simp [ρ, hc, coe_mul_coe_inv]

/-- The velocity of conjugation. -/
theorem hasVelocity_conj_su2Curve (σ : G →* specialUnitaryGroup (Fin 2) ℂ) (l : Fin 3) :
    HasVelocity (fun t => SU2Rep.conj (su2Curve (Pi.single l 1) t) σ) (orbitCocycle σ l) := by
  have hb : su2Mat ((Pi.single l 1 : Fin 3 → ℝ) 0) ((Pi.single l 1 : Fin 3 → ℝ) 1)
      ((Pi.single l 1 : Fin 3 → ℝ) 2) = su2Basis l := by
    rw [← sum_smul_su2Basis]
    simp [Pi.single_apply]
  have hA := hasDerivAt_su2Curve (Pi.single l 1)
  rw [hb] at hA
  have hs := star_eq_neg_of_hasDerivAt (su2Curve_zero _) hA
  have hB : ∀ i j, HasDerivAt (fun t => (su2Curve (Pi.single l 1) t)⁻¹.1 i j)
      ((-su2Basis l) i j) 0 := fun i j => by
    rw [← hs]
    exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hA j i) :)
  intro γ i j
  have h := hasDerivAt_entries_mul (hasDerivAt_entries_mul (hasDerivAt_entries_mul hA
    (B := fun _ => (σ γ).1) (B' := 0) fun _ _ => hasDerivAt_const _ _) hB)
    (B := fun _ => (σ γ)⁻¹.1) (B' := 0) (fun _ _ => hasDerivAt_const _ _) i j
  simp only [su2Curve_zero] at h
  convert h using 1
  · funext t
    simp [SU2Rep.conj, su2Curve_zero, Matrix.mul_assoc]
  · simp [orbitCocycle, Matrix.add_mul, Matrix.mul_assoc, coe_mul_coe_inv, sub_eq_add_neg]

/-- The velocity of a curve is its velocity as a family. -/
theorem HasVelocity.familyVelocity_eq {σ : ℝ → G →* specialUnitaryGroup (Fin 2) ℂ}
    {X : G → Matrix (Fin 2) (Fin 2) ℂ} (h : HasVelocity σ X) : familyVelocity σ 0 1 = X := by
  funext γ
  have h1 : Matrix.of (fun i j => fderiv ℝ (fun t => (σ t γ).1 i j) 0 1) = X γ * (σ 0 γ).1 := by
    ext i j
    exact (h.hasDerivAt γ i j).deriv
  rw [familyVelocity, h1, Matrix.mul_assoc, coe_mul_coe_inv, Matrix.mul_one]

/-- **The differential of a map of classes.**  A map `φ` of spaces of representations that is
smooth in the matrix entries and commutes with conjugation has a derivative `L` at every
irreducible representation of a free group, and the differential of the map of classes is given by
`L` in every positive frame of crossed homomorphisms. -/
theorem exists_isFramePair [HasTraceCharts G k] [HasTraceCharts Γ n] (hG : HasTangentCharts G k)
    (hΓ : HasTangentCharts Γ n) (c : FreeGroupBasis (Fin g) G)
    (hφ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G) (F : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ σ, F (fun i p q => (σ (δ i)).1 p q) = fun p q => (φ σ γ).1 p q)
    (hconj : ∀ u σ, φ (SU2Rep.conj u σ) = SU2Rep.conj u (φ σ))
    {r : irreducibleLocus G → irreducibleLocus Γ}
    (hr : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G), (r ⟨_, hσ⟩).1 = RepSpace.mk (φ σ))
    {σ : G →* specialUnitaryGroup (Fin 2) ℂ} (hσ : RepSpace.mk σ ∈ irreducibleLocus G)
    (hρ : RepSpace.mk (φ σ) ∈ irreducibleLocus Γ) :
    ∃ L : (G → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] Γ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ τ X, τ 0 = σ → HasVelocity τ X → HasVelocity (fun t => φ (τ t)) (L X)) ∧
      ∀ f K, (∀ p, f p ∈ cocycles σ) → (∀ l, ∑ p, K p l • f p = orbitCocycle σ l) →
        0 < (Matrix.of fun s p => sideCoords c (f p) s).det →
          IsFramePair (k := k) (n := n) c r hσ hρ f (fun p => L (f p)) K := by
  obtain ⟨L, hL⟩ := exists_velocityMap hφ σ
  refine ⟨L, hL, fun f K hf hK hpos => ?_⟩
  have hrs : ContMDiff (𝓡 k) (𝓡 n) ∞ r := by
    have h := contMDiff_classes (f := fun _ => φ) (n := n) (R := fun z => r z.2) hG (fun γ => by
      obtain ⟨k, δ, F, hF, h⟩ := hφ γ
      exact ⟨k, δ, fun z => F z.2, hF.comp contDiff_snd, fun _ σ => h σ⟩) fun _ σ hσ => hr σ hσ
    exact h.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  have hp : ∀ p, L (f p) ∈ cocycles (φ σ) ∧
      mfderiv (𝓡 k) (𝓡 n) r ⟨RepSpace.mk σ, hσ⟩ (tangentOfCocycle hσ (f p)) =
        tangentOfCocycle (n := n) hρ (L (f p)) := by
    intro p
    obtain ⟨τ, rfl, hτ, hτv⟩ := exists_curve_hasVelocity c (hf p)
    have hθ : ∀ γ i j, ContDiff ℝ ∞ fun t => (φ (τ t) γ).1 i j := fun γ i j => by
      obtain ⟨k, δ, F, hF, h⟩ := hφ γ
      have h1 : ContDiff ℝ ∞ fun t => F fun i p q => (τ t (δ i)).1 p q :=
        hF.comp (contDiff_pi.2 fun i => contDiff_pi.2 fun p => contDiff_pi.2 fun q => hτ (δ i) p q)
      simp only [h] at h1
      exact contDiff_pi.1 (contDiff_pi.1 h1 i) j
    have h1 := mfderiv_tangentOfCocycle_curve hG hΓ hrs hτ hθ (fun t h => hr _ h) hσ hρ
    have h2 := hL τ _ rfl hτv
    rw [hτv.familyVelocity_eq, h2.familyVelocity_eq] at h1
    refine ⟨?_, h1⟩
    rw [← h2.familyVelocity_eq]
    exact familyVelocity_mem_cocycles (fun γ i j => (h2.hasDerivAt γ i j).differentiableAt) 1
  refine ⟨Subtype.ext (hr σ hσ), hf, fun p => (hp p).1, fun p => (hp p).2, hK, fun l => ?_, hpos⟩
  have h0 : SU2Rep.conj (su2Curve (Pi.single l 1) 0) σ = σ := by
    ext1 γ
    simp [SU2Rep.conj, su2Curve_zero]
  have h1 := hL _ _ h0 (hasVelocity_conj_su2Curve σ l)
  simp only [hconj] at h1
  rw [← (hasVelocity_conj_su2Curve (φ σ) l).familyVelocity_eq, h1.familyVelocity_eq, ← hK l,
    map_sum]
  simp only [map_smul]

end ComparisonTheorems.Walker

end
