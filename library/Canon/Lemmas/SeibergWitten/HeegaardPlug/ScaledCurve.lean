/-
Charts of holomorphic curves in coordinates in which a field is scaled by a small number.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Coordinates
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartChange
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartOperator
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartUnion

/-!
# Curves in small balls

In a small ball a field of a three-manifold may look like a given field of three-space, scaled by a
small number. Charts of holomorphic curves for the field of three-space then give charts for the
field of the manifold, with bounds that do not depend on the scale.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsScaled.isComplexChart`: coordinates with an almost
  complex structure.
* `SeibergWitten.HeegaardPlug.ExactField.IsScaled.exists_isSurfaceChart`: **charts of curves**.
-/

open Complex Metric Set
open SeibergWitten.LargeField SeibergWitten.VortexPosition SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {N : ExactField o}
  {H : ExactField (Manifold.Orientation.euclidean 3)} {σ μ B : ℝ}
  {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M}

/-- Coordinates in which a curve is a part of the first complex line are a chart of it. -/
theorem ExactField.exists_isSurfaceChart {v : ℝ → M → Fin 3 → ℝ} {Ω : Set (ℂ × ℂ)}
    {G : ℂ × ℂ → ℝ × M} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hG : IsComplexChart N.isFrame v Ω G J)
    {K : ℝ} (hK : 0 ≤ K) {U : Set ℂ} (hU : IsOpen U) (hUΩ : ∀ z ∈ U, (z, 0) ∈ Ω)
    (hGi : InjOn (fun z => G (z, 0)) U) (hGK : ∀ z ∈ U, ∀ (a : ℂ × ℂ) (r : ℝ) (u : Fin 3 → ℝ),
      (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (z, 0) a : ℝ × EuclideanSpace ℝ (Fin 3)) =
        (r, N.vector u (G (z, 0)).2) →
      ‖a‖ ^ 2 ≤ K ^ 2 * (r ^ 2 + u ⬝ᵥ u) ∧ r ^ 2 + u ⬝ᵥ u ≤ K ^ 2 * ‖a‖ ^ 2) :
    ∃ E : ℂ → ℂ →L[ℝ] ℍ[ℝ], IsSurfaceChart N.isFrame v K U (fun z => G (z, 0)) E (curveLead J)
      (curveTurn J) (curveTerm J) ∧ ∀ z ∈ U, ∀ b : ℂ,
        mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (z, 0) ((0 : ℂ), b) =
          tangentVector N.frame (G (z, 0)) (E z b) := by
  have h1 (z) (hz : z ∈ U) (a : ℂ × ℂ) :
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (z, 0) a =
        tangentVector N.frame (G (z, 0)) (boxQuaternion N.isFrame G (z, 0) a) :=
    (boxDeriv_eq_mfderiv ((hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds
      (hUΩ z hz))).mdifferentiableAt (by simp)) a).symm.trans
        (tangentVector_boxQuaternion _ _ _).symm
  refine ⟨_, hG.isSurfaceChart hU hUΩ hGi fun z hz a => ?_, fun z hz b => h1 z hz (0, b)⟩
  set h := boxQuaternion N.isFrame G (z, 0) a
  have h2 := hGK z hz a h.re ![h.imI, h.imJ, h.imK] ((h1 z hz a).trans (Prod.ext rfl ?_))
  · have h3 : h.re ^ 2 + ![h.imI, h.imJ, h.imK] ⬝ᵥ ![h.imI, h.imJ, h.imK] = ‖h‖ ^ 2 := by
      rw [sq ‖h‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      simp [dotProduct, Fin.sum_univ_three]
      ring
    rw [h3, ← mul_pow, ← mul_pow] at h2
    exact ⟨le_of_sq_le_sq h2.1 (by positivity), le_of_sq_le_sq h2.2 (by positivity)⟩
  · rw [vector, Fin.sum_univ_three]
    rfl

namespace ExactField.IsScaled

/-- Tangent vectors in the scale `μ`. -/
theorem mfderiv_vector (h : N.IsScaled H σ μ B φ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ ball 0 B) (u : Fin 3 → ℝ) :
    mfderiv (𝓡 3) (𝓡 3) φ p (H.vector u p) = μ • N.vector u (φ p) := by
  simp only [vector, map_sum, map_smul, h.mfderiv_frame p hp, Finset.smul_sum, smul_comm μ]

/-- The derivative of coordinates in the scale `μ`. -/
theorem mfderiv_coordinates (h : N.IsScaled H σ μ B φ) {G : ℂ × ℂ → ℝ × EuclideanSpace ℝ (Fin 3)}
    {x : ℂ × ℂ} (hG : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G x)
    (hx : (G x).2 ∈ ball 0 B) (a : ℂ × ℂ) :
    let w : ℝ × EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G x a
    (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun x => (μ * (G x).1, φ (G x).2)) x a :
      ℝ × EuclideanSpace ℝ (Fin 3)) = (μ * w.1, mfderiv (𝓡 3) (𝓡 3) φ (G x).2 w.2) := by
  have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) φ (G x).2 := (h.isSmoothChart.contMDiffOn.contMDiffAt
    (φ.open_source.mem_nhds (h.source_eq ▸ hx))).mdifferentiableAt (by simp)
  have h2 := ((hasFDerivAt_id (𝕜 := ℝ) (G x).1).const_smul μ).hasMFDerivAt.comp x
    ((hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (x := G x)).comp x hG.hasMFDerivAt)
  have h3 := h1.hasMFDerivAt.comp x
    ((hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (x := G x)).comp x hG.hasMFDerivAt)
  exact congrArg (fun L : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) => L a) (h2.prodMk h3).mfderiv

/-- **Coordinates in the scale `μ`**, for a moving field. -/
theorem isComplexChart (h : N.IsScaled H σ μ B φ) {u : ℝ → EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ}
    {v : ℝ → M → Fin 3 → ℝ} {Ω : Set (ℂ × ℂ)} {G : ℂ × ℂ → ℝ × EuclideanSpace ℝ (Fin 3)}
    {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hG : IsComplexChart H.isFrame u Ω G J)
    (hΩ : ∀ x ∈ Ω, (G x).2 ∈ ball 0 B ∧
      v (μ * (G x).1) (φ (G x).2) = u (G x).1 (G x).2) :
    IsComplexChart N.isFrame v Ω (fun x => (μ * (G x).1, φ (G x).2)) J := by
  have h1 (x) (hx : x ∈ Ω) := hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds hx)
  have h2 (x) (hx : x ∈ Ω) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ (G x).2 :=
    h.isSmoothChart.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds (h.source_eq ▸ (hΩ x hx).1))
  have h3 (x) (hx : x ∈ Ω) := h.mfderiv_coordinates ((h1 x hx).mdifferentiableAt (by simp))
    (hΩ x hx).1
  refine ⟨hG.isOpen, fun x hx => ?_, hG.contDiffOn, fun x hx a => ?_⟩
  · exact (((contDiff_const_smul μ).contMDiff.contMDiffAt.comp x (h1 x hx).fst).prodMk
      ((h2 x hx).comp x (h1 x hx).snd)).contMDiffWithinAt
  · obtain ⟨hp, hv⟩ := hΩ x hx
    refine (congrArg _ (h3 x hx a)).trans (Eq.trans ?_ (h3 x hx (J x a)).symm)
    have h4 := hG.leftMul_apply x hx a
    set w : ℝ × EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G x a
    set w' : ℝ × EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G x (J x a)
    set c := H.coord (G x).2 w.2
    have h5 : w' = (-(u (G x).1 (G x).2 ⬝ᵥ c), H.vector (w.1 • u (G x).1 (G x).2 +
      u (G x).1 (G x).2 ⨯₃ c) (G x).2) :=
        h4.symm.trans (leftMul_apply H.isFrame (u (G x).1) (G x).2 w)
    have h6 : N.coord (φ (G x).2) (mfderiv (𝓡 3) (𝓡 3) φ (G x).2 w.2) = μ • c := by
      refine (congrArg (N.coord (φ (G x).2)) ((congrArg (mfderiv (𝓡 3) (𝓡 3) φ (G x).2)
        (H.vector_coord (G x).2 w.2).symm).trans (h.mfderiv_vector hp c))).trans ?_
      rw [map_smul, N.coord_vector]
    refine (leftMul_apply N.isFrame (v (μ * (G x).1)) (φ (G x).2)
      (μ * w.1, mfderiv (𝓡 3) (𝓡 3) φ (G x).2 w.2)).trans (Prod.ext ?_ ?_)
    · change -(v (μ * (G x).1) (φ (G x).2) ⬝ᵥ N.coord (φ (G x).2) _) = μ * w'.1
      rw [h6, hv, h5, dotProduct_smul, smul_eq_mul, mul_neg]
    · change N.vector ((μ * w.1) • v (μ * (G x).1) (φ (G x).2) +
        v (μ * (G x).1) (φ (G x).2) ⨯₃ N.coord (φ (G x).2) _) (φ (G x).2) =
          mfderiv (𝓡 3) (𝓡 3) φ (G x).2 w'.2
      rw [h6, hv, h5]
      refine Eq.trans ?_ (h.mfderiv_vector hp _).symm
      simp only [vector, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun k _ => congrArg (· • N.frame k (φ (G x).2)) ?_
      rw [map_smul]
      simp
      ring

/-- **Charts in the scale `μ`**, for a moving field in the direction of the given one. -/
theorem exists_isSurfaceChart (hN : N.IsScaled H σ μ B φ) (hσ : |σ| = 1) (hμ : 0 < μ)
    {v : ℝ → M → Fin 3 → ℝ} {Ω : Set (ℂ × ℂ)} {G : ℂ × ℂ → ℝ × EuclideanSpace ℝ (Fin 3)}
    {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hG : IsComplexChart H.isFrame
      (fun _ p => (σ / √(H.field p ⬝ᵥ H.field p)) • H.field p) Ω G J) {K : ℝ}
    {U : Set ℂ} (hU : IsOpen U) {z₀ : ℂ} {s : ℝ} (hs : s ∈ Icc (1 / 2) 1) {L : ℂ × ℂ → ℂ × ℂ}
    (hL : ∀ x, L x = (z₀ + (s / μ : ℝ) * x.1, ((μ⁻¹ : ℝ) : ℂ) * x.2))
    (hGK : ∀ z ∈ U, ∀ (a : ℂ × ℂ) (r : ℝ) (u : Fin 3 → ℝ),
      (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (L (z, 0)) a : ℝ × EuclideanSpace ℝ (Fin 3)) =
        (r, H.vector u (G (L (z, 0))).2) →
      ‖a‖ ^ 2 ≤ K * (r ^ 2 + u ⬝ᵥ u) ∧ r ^ 2 + u ⬝ᵥ u ≤ K * ‖a‖ ^ 2)
    {F : ℂ → ℝ × M} (hF : ∀ z ∈ U, L (z, 0) ∈ Ω ∧ (G (L (z, 0))).2 ∈ ball 0 B ∧
      F z = (μ * (G (L (z, 0))).1, φ (G (L (z, 0))).2) ∧ ∀ᶠ y : ℝ × M in 𝓝 (F z),
        v y.1 y.2 = (√(N.field y.2 ⬝ᵥ N.field y.2))⁻¹ • N.field y.2)
    (hFi : InjOn F U) : ∃ (E : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (A A' C : ℂ → ℂ →L[ℝ] ℂ),
      IsSurfaceChart N.isFrame v (4 * |K| + 1) U F E A A' C ∧ ∀ z ∈ U, ∀ b : ℂ,
        let w : ℝ × EuclideanSpace ℝ (Fin 3) :=
          mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (L (z, 0)) ((0 : ℂ), (μ⁻¹ : ℝ) * b)
        A z b = curveLead J (L (z, 0)).1 b ∧ A' z b = curveTurn J (L (z, 0)).1 b ∧
          C z b = (s / μ : ℝ) * curveTerm J (L (z, 0)).1 b ∧ tangentVector N.frame (F z) (E z b) =
            ((μ * w.1, mfderiv (𝓡 3) (𝓡 3) φ (G (L (z, 0))).2 w.2) :
              ℝ × EuclideanSpace ℝ (Fin 3)) := by
  have hs0 : 0 < s := one_half_pos.trans_le hs.1
  have hσσ : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  obtain ⟨hLc, hLd, J₁, hJ₁, hJ₂⟩ := hG.exists_affine (one_pow 2) (div_pos hs0 hμ) z₀
    (u := ((μ⁻¹ : ℝ) : ℂ)) (ofReal_ne_zero.2 (inv_pos.2 hμ).ne')
  have hsg (z : ℂ) : reSign 1 z = z := by rw [reSign_apply, one_mul]
  simp only [hsg, ← hL] at hLc hLd hJ₁ hJ₂
  -- the points near which the direction of the moving field is known
  obtain ⟨V, hV, hVv⟩ : ∃ V : Set (ℝ × M), IsOpen V ∧ ∀ p, (∀ᶠ y : ℝ × M in 𝓝 p,
      v y.1 y.2 = (√(N.field y.2 ⬝ᵥ N.field y.2))⁻¹ • N.field y.2) ↔ p ∈ V :=
    ⟨_, isOpen_setOfPred_eventually_nhds, fun _ => Iff.rfl⟩
  simp only [hVv] at hF
  have h1 := hJ₁.contMDiffOn.continuousOn
  have h2 := h1.isOpen_inter_preimage hJ₁.isOpen
    (isOpen_univ.prod (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := B)))
  have h3 : ContinuousOn (fun x => (μ * (G (L x)).1, φ (G (L x)).2))
      (L ⁻¹' Ω ∩ (fun x => G (L x)) ⁻¹' (univ ×ˢ ball 0 B)) := by
    have h3 := h1.mono (inter_subset_left : L ⁻¹' Ω ∩ (fun x => G (L x)) ⁻¹' (univ ×ˢ ball 0 B) ⊆ _)
    exact (continuousOn_const.mul (continuous_fst.comp_continuousOn h3)).prodMk
      (φ.continuousOn.comp (continuous_snd.comp_continuousOn h3) fun x hx => hN.source_eq ▸ hx.2.2)
  obtain ⟨Ω₁, hΩ₁, hΩ₂⟩ : ∃ Ω₁ : Set (ℂ × ℂ), IsOpen Ω₁ ∧ ∀ x, x ∈ Ω₁ ↔ L x ∈ Ω ∧
      (G (L x)).2 ∈ ball 0 B ∧ (μ * (G (L x)).1, φ (G (L x)).2) ∈ V :=
    ⟨_, h3.isOpen_inter_preimage h2 hV, fun x => by simp [and_assoc]⟩
  have h4 (x) (hx : x ∈ Ω₁) : x ∈ L ⁻¹' Ω := ((hΩ₂ x).1 hx).1
  have h5 : IsComplexChart H.isFrame (fun _ p => (σ / √(H.field p ⬝ᵥ H.field p)) • H.field p) Ω₁
      (fun x => G (L x)) J₁ := ⟨hΩ₁, hJ₁.contMDiffOn.mono h4, hJ₁.contDiffOn.mono h4,
        fun x hx => hJ₁.leftMul_apply x (h4 x hx)⟩
  have h6 := hN.isComplexChart (v := v) h5 fun x hx => by
    obtain ⟨-, h6, h7⟩ := (hΩ₂ x).1 hx
    refine ⟨h6, ((hVv _).2 h7).self_of_nhds.trans ?_⟩
    rw [hN.field_apply _ h6, smul_dotProduct, dotProduct_smul, smul_smul, smul_smul, hσσ, one_smul,
      div_eq_inv_mul]
  have h7 (z) (hz : z ∈ U) : (z, 0) ∈ Ω₁ := by
    obtain ⟨h7, h8, h9, h10⟩ := hF z hz
    exact (hΩ₂ _).2 ⟨h7, h8, h9 ▸ h10⟩
  -- tangent vectors
  have h8 (z) (hz : z ∈ U) (a : ℂ × ℂ) := hN.mfderiv_coordinates (G := fun x => G (L x))
    ((h5.contMDiffOn.contMDiffAt (hΩ₁.mem_nhds (h7 z hz))).mdifferentiableAt (by simp))
    ((hΩ₂ _).1 (h7 z hz)).2.1 a
  have h9 (z) (hz : z ∈ U) (a : ℂ × ℂ) := hG.mfderiv_comp (h4 _ (h7 z hz))
    (hLc.differentiable (by simp) _) a
  have hn (a x : ℂ × ℂ) : ‖a‖ ≤ 2 * μ * ‖fderiv ℝ L x a‖ ∧ μ * ‖fderiv ℝ L x a‖ ≤ ‖a‖ := by
    have h10 : μ * ‖fderiv ℝ L x a‖ = max (s * ‖a.1‖) ‖a.2‖ := by
      rw [hLd, Prod.norm_mk, mul_max_of_nonneg _ _ hμ.le, norm_mul, norm_mul, norm_real, norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      congr 1 <;> field_simp
    rw [mul_assoc, h10, Prod.norm_def]
    refine ⟨max_le ?_ ?_, max_le_max (mul_le_of_le_one_left (norm_nonneg _) hs.2) le_rfl⟩
    · nlinarith [le_max_left (s * ‖a.1‖) ‖a.2‖, norm_nonneg a.1, hs.1]
    · linarith [le_max_right (s * ‖a.1‖) ‖a.2‖, norm_nonneg a.2]
  obtain ⟨E, hE, hE'⟩ := N.exists_isSurfaceChart h6 (K := 4 * |K| + 1) (by positivity) hU h7
    (hFi.congr fun z hz => (hF z hz).2.2.1) fun z hz a r u hu => by
      obtain ⟨w, hw⟩ : ∃ w : ℝ × EuclideanSpace ℝ (Fin 3), mfderiv 𝓘(ℝ, ℂ × ℂ)
        (𝓘(ℝ, ℝ).prod (𝓡 3)) G (L (z, 0)) (fderiv ℝ L (z, 0) a) = w := ⟨_, rfl⟩
      have h10 : ((μ * w.1, mfderiv (𝓡 3) (𝓡 3) φ (G (L (z, 0))).2 w.2) :
          ℝ × EuclideanSpace ℝ (Fin 3)) = (r, N.vector u (φ (G (L (z, 0))).2)) :=
        (congrArg (fun w : ℝ × EuclideanSpace ℝ (Fin 3) => ((μ * w.1,
          mfderiv (𝓡 3) (𝓡 3) φ (G (L (z, 0))).2 w.2) : ℝ × EuclideanSpace ℝ (Fin 3)))
            ((h9 z hz a).trans hw)).symm.trans ((h8 z hz a).symm.trans hu)
      have hp := (hF z hz).2.1
      obtain ⟨u', hu'⟩ : ∃ u', H.coord (G (L (z, 0))).2 w.2 = u' := ⟨_, rfl⟩
      have h11 : w.2 = H.vector u' (G (L (z, 0))).2 := hu' ▸ (H.vector_coord _ _).symm
      have h12 : u = μ • u' := by
        have h12 := congrArg (N.coord (φ (G (L (z, 0))).2)) ((congrArg Prod.snd h10).symm.trans
          ((congrArg _ h11).trans (hN.mfderiv_vector hp u')))
        rwa [map_smul, N.coord_vector, N.coord_vector] at h12
      obtain ⟨h13, h14⟩ := hGK z hz (fderiv ℝ L (z, 0) a) w.1 u' (hw.trans (Prod.ext rfl h11))
      obtain ⟨h15, h16⟩ := hn a (z, 0)
      have h17 : 0 ≤ u' ⬝ᵥ u' := Finset.sum_nonneg fun i _ => mul_self_nonneg (u' i)
      have h18 : 4 * K ≤ (4 * |K| + 1) ^ 2 := by nlinarith [le_abs_self K, abs_nonneg K]
      have h19 : K ≤ (4 * |K| + 1) ^ 2 := by nlinarith [le_abs_self K, abs_nonneg K]
      have h20 : r = μ * w.1 := (congrArg Prod.fst h10).symm
      rw [h20, h12, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        show (μ * w.1) ^ 2 + μ * (μ * (u' ⬝ᵥ u')) = μ ^ 2 * (w.1 ^ 2 + u' ⬝ᵥ u') by ring]
      constructor
      · calc ‖a‖ ^ 2 ≤ (2 * μ * ‖fderiv ℝ L (z, 0) a‖) ^ 2 := by gcongr
          _ = 4 * μ ^ 2 * ‖fderiv ℝ L (z, 0) a‖ ^ 2 := by ring
          _ ≤ 4 * μ ^ 2 * (K * (w.1 ^ 2 + u' ⬝ᵥ u')) := by gcongr
          _ = 4 * K * (μ ^ 2 * (w.1 ^ 2 + u' ⬝ᵥ u')) := by ring
          _ ≤ _ := by gcongr
      · calc μ ^ 2 * (w.1 ^ 2 + u' ⬝ᵥ u') ≤ μ ^ 2 * (K * ‖fderiv ℝ L (z, 0) a‖ ^ 2) := by gcongr
          _ = K * (μ * ‖fderiv ℝ L (z, 0) a‖) ^ 2 := by ring
          _ ≤ (4 * |K| + 1) ^ 2 * (μ * ‖fderiv ℝ L (z, 0) a‖) ^ 2 := by gcongr
          _ ≤ _ := by gcongr
  refine ⟨E, _, _, _, hE.congr (F' := F) fun z hz => ⟨(hF z hz).2.2.1, rfl, rfl, rfl, rfl⟩,
    fun z hz b => ?_⟩
  intro w
  have hw : (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun x => G (L x)) (z, 0) ((0 : ℂ), b) :
      ℝ × EuclideanSpace ℝ (Fin 3)) = w := (h9 z hz _).trans (congrArg _ (by rw [hLd, mul_zero]))
  have hLz : (L (z, 0)).1 = z₀ + (s / μ : ℝ) * z := by rw [hL]
  obtain ⟨h10, h11, h12⟩ := hJ₂ z (by rw [← hL (z, 0)]; exact h4 _ (h7 z hz)) b
  have hm (Q : ℂ →L[ℝ] ℂ) : Q ((μ⁻¹ : ℝ) * b) = (μ⁻¹ : ℝ) * Q b := by
    rw [← real_smul, map_smul, real_smul]
  have hμ' : (((μ⁻¹ : ℝ) : ℂ)⁻¹ * (μ⁻¹ : ℝ)) = 1 :=
    inv_mul_cancel₀ (ofReal_ne_zero.2 (inv_pos.2 hμ).ne')
  rw [hm, ← mul_assoc, hμ', one_mul] at h10
  rw [hm, mul_assoc _ _ (_ * _), ← mul_assoc _ _ (curveTerm J _ b), hμ', one_mul, ofReal_one,
    one_mul] at h12
  rw [hLz]
  refine ⟨h10, h11.trans (by simp), h12, ?_⟩
  · refine (congrArg (fun y => tangentVector N.frame y (E z b)) (hF z hz).2.2.1).trans
      ((hE' z hz b).symm.trans ((h8 z hz _).trans ?_))
    exact congrArg (fun w : ℝ × EuclideanSpace ℝ (Fin 3) => ((μ * w.1,
      mfderiv (𝓡 3) (𝓡 3) φ (G (L (z, 0))).2 w.2) : ℝ × EuclideanSpace ℝ (Fin 3))) hw

end ExactField.IsScaled

end SeibergWitten.HeegaardPlug
