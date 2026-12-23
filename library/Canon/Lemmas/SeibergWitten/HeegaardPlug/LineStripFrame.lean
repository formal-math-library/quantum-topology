/-
Frames along the lines of an exact field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Chart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PushedFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Segment

/-!
# Frames along lines

* `SeibergWitten.HeegaardPlug.ExactField.IsLineStrip.isLocalDiffeomorphAt`: strips of lines are
  local coordinates.
* `SeibergWitten.HeegaardPlug.ExactField.IsLineStrip.exists_isLineFrame`: the frames along the lines
  are smooth, and the field has length one in them.
-/

open Complex Filter Manifold Matrix Set Topology
open scoped ContDiff Manifold Matrix

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {F : ExactField o} {τ w : ℝ}
  {D : Set (ℂ × ℝ)} {n : ℂ × ℝ → M} {p : ℂ × ℝ}

/-- The derivative of a strip of lines, in the frame of the field. -/
theorem ExactField.IsLineStrip.exists_coord_mfderiv (h : F.IsLineStrip τ w D n) (hp : p ∈ D) :
    ∃ (a b : Fin 3 → ℝ) (c : ℝ), 0 < c ∧ F.field (n p) ⬝ᵥ (a ⨯₃ b) = 1 ∧ ∀ v : ℂ × ℝ,
      F.coord (n p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v) =
        v.1.re • a + v.1.im • b + (v.2 * (τ * c)) • F.field (n p) := by
  obtain ⟨c, hc, h1⟩ := h.exists_smul p hp
  let L : ℂ × ℝ →ₗ[ℝ] Fin 3 → ℝ := (F.coord (n p)).toLinearMap ∘ₗ
    (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p).toLinearMap
  refine ⟨L (1, 0), L (I, 0), c, hc,
    (F.extDeriv_form_apply (n p) _ _).symm.trans (h.extDeriv_apply p hp), fun v => ?_⟩
  have h2 : v = v.1.re • (1, 0) + v.1.im • (I, 0) + v.2 • (0, 1) := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
  have h3 : L (0, 1) = (τ * c) • F.field (n p) :=
    (congrArg (F.coord (n p)) h1).trans ((map_smul _ _ _).trans (by rw [F.coord_vector]))
  change L v = _
  conv_lhs => rw [h2]
  rw [map_add, map_add, map_smul, map_smul, map_smul, h3, smul_smul]

/-- **Strips of lines are local coordinates.** -/
theorem ExactField.IsLineStrip.isLocalDiffeomorphAt (h : F.IsLineStrip τ w D n) (hτ : τ ≠ 0)
    (hp : p ∈ D) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ n p := by
  obtain ⟨a, b, c, hc, h1, h2⟩ := h.exists_coord_mfderiv hp
  have h3 : Function.Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h3 := h2 v
    rw [hv, map_zero] at h3
    have h4 : v.1.re = 0 := by
      have h4 := congrArg (fun e => F.field (n p) ⬝ᵥ (e ⨯₃ b)) h3
      simpa [h1] using h4.symm
    have h5 : v.1.im = 0 := by
      have h4 := congrArg (fun e => F.field (n p) ⬝ᵥ (a ⨯₃ e)) h3
      simpa [h1] using h4.symm
    have h6 : F.field (n p) ≠ 0 := fun h0 => by simp [h0] at h1
    rw [h4, h5, zero_smul, zero_smul, zero_add, zero_add, eq_comm, smul_eq_zero_iff_left h6,
      mul_eq_zero_iff_right (mul_ne_zero hτ hc.ne')] at h3
    exact Prod.ext (Complex.ext h4 h5) h3
  have h4 : Module.finrank ℝ (ℂ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [Complex.finrank_real_complex]
  exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (h.isOpen.mem_nhds hp) h.contMDiffAt)
    ⟨h3, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p).toLinearMap) h4).1 h3⟩

/-- The derivatives of a strip of lines at two points over the same point agree. -/
theorem ExactField.IsLineStrip.mfderiv_eq (h : F.IsLineStrip τ w D n) (hp : p ∈ D) {k : ℤ}
    (hk : (p.1 + k * w, p.2) ∈ D) :
    mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (p.1 + k * w, p.2) = mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p := by
  let T (q : ℂ × ℝ) : ℂ × ℝ := q + ((k * w : ℂ), (0 : ℝ))
  have hT (q : ℂ × ℝ) : T q = (q.1 + k * w, q.2) := Prod.ext rfl (add_zero q.2)
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) T p (ContinuousLinearMap.id ℝ (ℂ × ℝ)) :=
    ((hasFDerivAt_id p).add_const _).hasMFDerivAt
  have h2 : n =ᶠ[𝓝 p] n ∘ T := by
    have h3 : ∀ᶠ q in 𝓝 p, T q ∈ D :=
      h1.continuousAt (h.isOpen.mem_nhds (by rwa [hT]))
    filter_upwards [h.isOpen.mem_nhds hp, h3] with q hq hq'
    exact (h.eq_iff q (T q) hq hq').2 ⟨k, hT q⟩
  have h3 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (T p) :=
    (h.contMDiffAt _ (by rwa [hT])).mdifferentiableAt (by simp)
  rw [← hT]
  exact ((h3.hasMFDerivAt.comp p h1).congr_of_eventuallyEq h2).mfderiv.symm

/-- **Frames along the lines** of a strip: they are smooth, and the field has length one. -/
theorem ExactField.IsLineStrip.exists_isLineFrame (h : F.IsLineStrip τ w D n)
    (hτ : τ = 1 ∨ τ = -1) {ν : ℂ × ℝ → ℂ} (hν : ContDiffOn ℝ ∞ ν D) (hν0 : ∀ p ∈ D, 0 < (ν p).im)
    (hνw : ∀ p ∈ D, ∀ k : ℤ, ν (p.1 + k * w, p.2) = ν p) :
    IsOpen (n '' D) ∧ ∃ ℓ : Fin 3 → (x : M) → TangentSpace (𝓡 3) x,
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ ℓ (n '' D) ∧
        ∀ p ∈ D, IsLineFrame τ (ν p) n ℓ p ∧ 0 < (frameMatrix F.isFrame ℓ (n p)).det ∧
          ∑ k, extDeriv (𝓡 3) F.form (n p) ![ℓ (k + 1) (n p), ℓ (k + 2) (n p)] ^ 2 = 1 := by
  have hτ0 : τ ≠ 0 := by rcases hτ with rfl | rfl <;> simp
  have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> simp
  let r (p : ℂ × ℝ) : ℝ := (√(ν p).im)⁻¹
  have hr (p : ℂ × ℝ) (hp : p ∈ D) : r p * r p * (ν p).im = 1 := by
    have h1 := hν0 p hp
    rw [← mul_inv, Real.mul_self_sqrt h1.le, inv_mul_cancel₀ h1.ne']
  let e (p : ℂ × ℝ) : Fin 3 → ℂ × ℝ := ![τ • (0, 1), r p • (1, 0), r p • (ν p, 0)]
  let v (k : Fin 3) (p : ℂ × ℝ) : TangentSpace 𝓘(ℝ, ℂ × ℝ) p := e p k
  have hv : IsLocalFrameOn 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞ v D := by
    have h1 (p : ℂ × ℝ) (hp : p ∈ D) : LinearIndependent ℝ (e p) := by
      refine Fintype.linearIndependent_iff.2 fun g hg => ?_
      rw [Fin.sum_univ_three] at hg
      have h2 := congrArg Prod.snd hg
      have h3 := congrArg (re ∘ Prod.fst) hg
      have h4 := congrArg (im ∘ Prod.fst) hg
      have h5 : r p ≠ 0 := fun h0 => by simpa [h0] using hr p hp
      simp [e, hτ0, h5, (hν0 p hp).ne'] at h2 h3 h4
      simp [h4, h5] at h3
      intro i
      fin_cases i
      exacts [h2, h3, h4]
    refine ⟨fun {p} hp => h1 p hp,
      fun {p} hp => ((h1 p hp).span_eq_top_of_card_eq_finrank' (by simp)).ge, fun k => ?_⟩
    rw [contMDiffOn_vectorSpace_iff_contDiffOn]
    have h2 : ContDiffOn ℝ ∞ r D :=
      ((imCLM.contDiff.comp_contDiffOn hν).sqrt fun p hp => (hν0 p hp).ne').inv fun p hp =>
        (Real.sqrt_pos.2 (hν0 p hp)).ne'
    fin_cases k
    exacts [contDiffOn_const, h2.smul contDiffOn_const, h2.smul (hν.prodMk contDiffOn_const)]
  have hg (p : ℂ × ℝ) (hp : p ∈ D) : ∃ g : OpenPartialHomeomorph (ℂ × ℝ) M,
      IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) g ∧ ⇑g = n ∧ p ∈ g.source ∧ g.source ⊆ D := by
    obtain ⟨Φ, hpΦ, hΦ⟩ := h.isLocalDiffeomorphAt hτ0 hp
    obtain ⟨g, hg, hgs, hgn⟩ := exists_isSmoothChart (I := 𝓘(ℝ, ℂ × ℝ)) (I' := 𝓡 3)
      (Φ.open_source.inter h.isOpen) (fun x hx y hy hxy => Φ.injOn hx.1 hy.1
        ((hΦ hx.1).symm.trans (hxy.trans (hΦ hy.1)))) fun x hx => h.isLocalDiffeomorphAt hτ0 hx.2
    exact ⟨g, hg, hgn, hgs ▸ ⟨hpΦ, hp⟩, hgs ▸ inter_subset_right⟩
  let P : M → ℂ × ℝ := Function.invFunOn n D
  let ℓ (k : Fin 3) (x : M) : TangentSpace (𝓡 3) x := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (P x) (v k (P x))
  have hℓ (p : ℂ × ℝ) (hp : p ∈ D) (k : Fin 3) :
      ℓ k (n p) = mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p (e p k) := by
    have h1 : P (n p) ∈ D := Function.invFunOn_mem ⟨p, hp, rfl⟩
    obtain ⟨m, hm⟩ := (h.eq_iff p (P (n p)) hp h1).1 (Function.invFunOn_eq ⟨p, hp, rfl⟩).symm
    have h2 : e (P (n p)) k = e p k := by
      simp only [e, r]
      rw [hm, hνw p hp]
    change mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (P (n p)) (e (P (n p)) k) = _
    rw [h2]
    rw [hm] at h1 ⊢
    exact congrArg (fun A => A (e p k)) (h.mfderiv_eq hp h1)
  have hU (p : ℂ × ℝ) (hp : p ∈ D) : ∃ U ⊆ n '' D, IsOpen U ∧ n p ∈ U ∧
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ ℓ U := by
    obtain ⟨g, hgs, hgn, hpg, hgD⟩ := hg p hp
    refine ⟨g '' g.source, hgn ▸ image_mono hgD, g.image_source_eq_target ▸ g.open_target,
      ⟨p, hpg, congrFun hgn p⟩,
      (hgs.isLocalFrameOn_pushedFrame (hv.mono hgD) subset_rfl).congr ?_⟩
    rintro k _ ⟨q, hq, rfl⟩
    rw [pushedFrame_apply hq, hgn]
    exact (hℓ q (hgD hq) k).symm
  refine ⟨isOpen_iff_forall_mem_open.2 ?_, ℓ, ⟨?_, ?_, ?_⟩, fun p hp => ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨U, hUD, hUo, hpU, -⟩ := hU p hp
    exact ⟨U, hUD, hUo, hpU⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨U, -, -, hpU, hf⟩ := hU p hp
    exact hf.linearIndependent hpU
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨U, -, -, hpU, hf⟩ := hU p hp
    exact hf.generating hpU
  · rintro k _ ⟨p, hp, rfl⟩
    obtain ⟨U, -, hUo, hpU, hf⟩ := hU p hp
    exact (hf.contMDiffAt hUo hpU k).contMDiffWithinAt
  · exact (hℓ p hp 0).trans (map_smul _ _ _)
  · exact (hℓ p hp 1).trans (map_smul _ _ _)
  · exact (hℓ p hp 2).trans (map_smul _ _ _)
  · obtain ⟨a, b, c, hc, h1, h2⟩ := h.exists_coord_mfderiv hp
    let R : Fin 3 → Fin 3 → ℝ :=
      ![c • F.field (n p), r p • a, r p • ((ν p).re • a + (ν p).im • b)]
    have h3 (k : Fin 3) : F.coord (n p) (ℓ k (n p)) = R k := by
      rw [hℓ p hp, h2]
      fin_cases k <;> simp [e, R, smul_smul, ← mul_assoc, hττ]
    have h4 : frameMatrix F.isFrame ℓ (n p) = of R :=
      frameMatrix_eq_of_forall_eq_sum_smul F.isFrame fun i =>
        (F.vector_coord (n p) (ℓ i (n p))).symm.trans (by rw [h3]; rfl)
    have h5 : R 1 ⨯₃ R 2 = a ⨯₃ b := by
      simp [R, smul_smul, ← mul_assoc, hr p hp]
    refine ⟨?_, ?_⟩
    · rw [h4]
      refine hc.trans_eq (Eq.trans ?_ (triple_product_eq_det (R 0) (R 1) (R 2)))
      rw [h5]
      simp [R, h1]
    · simp only [F.extDeriv_form_apply, h3]
      rw [Fin.sum_univ_three]
      simp [R, h1, ← mul_assoc, hr p hp]

end SeibergWitten.HeegaardPlug
