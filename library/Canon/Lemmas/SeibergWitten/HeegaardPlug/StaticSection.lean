/-
The section of the spinor line bundle whose zeros are the lines of a generator and the short orbit.
-/
import Canon.Lemmas.SeibergWitten.ClassSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedClass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticStart
import Canon.Lemmas.SeibergWitten.VortexLine.Shrink
import Canon.Lemmas.SeibergWitten.VortexSurface.PhaseExtension

/-!
# The static section of a generator

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_staticSection`
-/

open Complex Filter HeegaardFloer Manifold Metric Set SeibergWitten.LargeField
open SeibergWitten.VortexLine SeibergWitten.VortexSurface SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Phase

/-- The quotient of two spinors in one line. -/
private theorem spinorSMul_quotient {v n : Fin 3 → ℝ} {a b : ℍ[ℝ]} (hn : n ⬝ᵥ n = 1)
    (ha : imQ v * a = a * imQ n) (hb : imQ v * b = b * imQ n) (hb0 : b ≠ 0) :
    spinorSMul n ((‖b‖ ^ 2)⁻¹ • quotientCLM n b a) b = a := by
  have h0 := norm_ne_zero_iff.2 hb0
  have h1 (t : ℝ) (z : ℂ) : spinorSMul n (t • z) b = t • spinorSMul n z b := by
    simp [spinorSMul, mul_sub, mul_smul, smul_sub, Quaternion.mul_coe_eq_smul, smul_comm t]
  have h2 : spinorQuotient n (‖b‖⁻¹ • b) a = ‖b‖⁻¹ • spinorQuotient n b a := by
    refine Complex.ext ?_ ?_ <;> simp [spinorQuotient, real_inner_smul_left]
  have h3 := spinorSMul_spinorQuotient hn (φ := ‖b‖⁻¹ • b) (by
    rw [mul_smul_comm, hb, smul_mul_assoc]) ha
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0])
  rw [spinorSMul_smul, h2, h1, smul_smul] at h3
  rw [quotientCLM_apply, h1, sq, mul_inv, h3]

/-- Complex multiplication commutes with the projection to the spinor line. -/
theorem alphaPart_spinorSMul (v n : Fin 3 → ℝ) (z : ℂ) (w : ℍ[ℝ]) :
    alphaPart v n (spinorSMul n z w) = spinorSMul n z (alphaPart v n w) := by
  have h1 : ((z.re : ℍ[ℝ]) - z.im • imQ n) * imQ n = imQ n * ((z.re : ℍ[ℝ]) - z.im • imQ n) := by
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Quaternion.coe_mul_eq_smul,
      Quaternion.mul_coe_eq_smul]
  rw [alphaPart, alphaPart, spinorSMul, spinorSMul, smul_mul_assoc, sub_mul, ← mul_assoc (imQ v),
    mul_assoc (imQ v * w), h1, ← mul_assoc]

/-- Two spinors in one line. -/
private theorem exists_ne_zero_of_line {m n : Fin 3 → ℝ} {a b : ℍ[ℝ]} (hn : n ⬝ᵥ n = 1)
    (ha0 : a ≠ 0) (ha : imQ m * a = -(a * imQ n)) (hb0 : b ≠ 0) (hb : imQ m * b = -(b * imQ n)) :
    ∃ z : ℂ, z ≠ 0 ∧ a = spinorSMul n z b := by
  have h1 {q : ℍ[ℝ]} (h : imQ m * q = -(q * imQ n)) : imQ (-m) * q = q * imQ n := by
    rw [show imQ (-m) = -imQ m from map_neg imQCLM m, neg_mul, h, neg_neg]
  have h2 := spinorSMul_quotient hn (h1 ha) (h1 hb) hb0
  exact ⟨_, fun h => ha0 (by rw [← h2, h]; simp [spinorSMul]), h2.symm⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {v n : M → Fin 3 → ℝ} {a b : M → ℍ[ℝ]} {f : M → ℂ} {K : Set M}

/-- The part `α` of a spinor is smooth in the field. -/
private theorem contDiff_alphaPart (n : Fin 3 → ℝ) (w : ℍ[ℝ]) :
    ContDiff ℝ ∞ fun v => alphaPart v n w :=
  (contDiff_const.sub ((imQCLM.contDiff.mul contDiff_const).mul contDiff_const)).const_smul _

/-- The quotient of two sections of the spinor line bundle with the same zeros. -/
private theorem exists_phase (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hn1 : ∀ y, n y ⬝ᵥ n y = 1) (h : ∀ y ∈ K,
      (∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ f z ∧ f z ≠ 0 ∧
        a z = spinorSMul (n z) (f z) (b z)) ∨
      (a y ≠ 0 ∧ b y ≠ 0 ∧ ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ a z ∧
        ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ b z ∧ imQ (v z) * a z = a z * imQ (n z) ∧
          imQ (v z) * b z = b z * imQ (n z))) :
    ∃ φ : M → ℂ, ∀ y ∈ K, ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ z ∧ φ z ≠ 0 ∧
      a z = spinorSMul (n z) (φ z) (b z) := by
  classical
  let q (z : M) : ℂ := (‖b z‖ ^ 2)⁻¹ • quotientCLM (n z) (b z) (a z)
  let W : Set M := {y | ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ f z ∧ f z ≠ 0 ∧
    a z = spinorSMul (n z) (f z) (b z)}
  refine ⟨fun z => if z ∈ W then f z else q z, fun y hy => ?_⟩
  obtain h1 | ⟨ha, hb, h1⟩ := h y hy
  · have h2 : (fun z => if z ∈ W then f z else q z) =ᶠ[𝓝 y] f :=
      (eventually_eventually_nhds.2 h1).mono fun z hz => if_pos hz
    filter_upwards [h1, eventually_eventually_nhds.2 h2] with z hz h3
    rw [h3.self_of_nhds]
    exact ⟨hz.1.congr_of_eventuallyEq h3, hz.2⟩
  · have h2 : ∀ᶠ z in 𝓝 y, b z ≠ 0 ∧ a z = spinorSMul (n z) (q z) (b z) := by
      filter_upwards [h1, h1.self_of_nhds.2.1.continuousAt.eventually_ne hb] with z h3 h4 using
        ⟨h4, (spinorSMul_quotient (hn1 z) h3.2.2.1 h3.2.2.2 h4).symm⟩
    have h3 : (fun z => if z ∈ W then f z else q z) =ᶠ[𝓝 y] q := by
      filter_upwards [h2] with z hz
      split_ifs with h3
      · have h4 := (h3.self_of_nhds.2.2).symm.trans hz.2
        have h5 : n z 0 ^ 2 + n z 1 ^ 2 + n z 2 ^ 2 = 1 := by
          simpa [dotProduct, Fin.sum_univ_three, sq] using hn1 z
        rw [← sub_eq_zero, ← Cylinder.spinorSMul_sub_left, ← norm_eq_zero,
          Cylinder.norm_spinorSMul_eq h5, mul_eq_zero, norm_eq_zero, norm_eq_zero,
          sub_eq_zero] at h4
        exact h4.resolve_right hz.1
      · rfl
    have hq {z : M} (hz : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ a z ∧ ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ b z)
        (hbz : b z ≠ 0) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ q z := by
      have h8 : ContDiffAt ℝ ∞ (fun p : (Fin 3 → ℝ) × ℍ[ℝ] × ℍ[ℝ] =>
          (‖p.2.1‖ ^ 2)⁻¹ • quotientCLM p.1 p.2.1 p.2.2) (n z, b z, a z) :=
        (((contDiff_norm_sq ℝ).comp contDiff_snd.fst).contDiffAt.inv
          (pow_ne_zero 2 (norm_ne_zero_iff.2 hbz))).smul
            ((contDiff_quotientCLM.comp (contDiff_fst.prodMk contDiff_snd.fst)).clm_apply
              contDiff_snd.snd).contDiffAt
      exact h8.comp_contMDiffAt (f := fun z => (n z, b z, a z))
        (hn.contMDiffAt.prodMk_space (hz.2.prodMk_space hz.1))
    filter_upwards [h1, h2, h1.self_of_nhds.1.continuousAt.eventually_ne ha,
      eventually_eventually_nhds.2 h3] with z h4 h5 h6 h7
    rw [h7.self_of_nhds]
    refine ⟨(hq ⟨h4.1, h4.2.1⟩ h5.1).congr_of_eventuallyEq h7, fun h8 => h6 ?_, h5.2⟩
    rw [h5.2, h8]
    simp [spinorSMul]

end Phase

/-- Tuples with one point on each curve. -/
private theorem mk_mem_torus {S : Type*} [TopologicalSpace S] {g : ℕ} {a : Fin g → Circle → S}
    {x : Fin g → S} {σ : Equiv.Perm (Fin g)} (h : ∀ k, x k ∈ range (a (σ k))) :
    SymmetricProductSpace.mk x ∈ torus (range ∘ a) :=
  ⟨x ∘ σ.symm, fun i => by simpa using h (σ.symm i),
    (mk_eq_mk_iff _ _).2 ⟨σ, by simp [Function.comp_assoc]⟩⟩

/-- The field of a handle grows slowly along the ray. -/
theorem Handle.one_le {w d : ℝ} (H : Handle w d) {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : r₀ < r₁)
    (hk : ∀ r ≥ r₀, H.speed r = 1) : 1 ≤ r₁ := by
  have h1 := H.isRayProfile.odd 0
  have h2 := (convex_Icc 0 r₀).image_sub_le_mul_sub_of_deriv_le (f := H.speed) (C := 1 / 4)
    H.isRayProfile.contDiff_length.continuous.continuousOn
    (H.isRayProfile.contDiff_length.differentiable (by simp)).differentiableOn (fun r hr => by
      rcases (H.isRayProfile.length_le_one r).lt_or_eq with h | h
      · exact (H.isRayProfile.deriv_mem_Icc r).2.trans_eq (by rw [H.isRayProfile.rate_eq_one r h])
      · rw [IsLocalMax.deriv_eq_zero (.of_forall fun t =>
          (H.isRayProfile.length_le_one t).trans_eq h.symm)]
        norm_num) 0 ⟨le_rfl, hr₀.le⟩ r₀ ⟨hr₀.le, le_rfl⟩ hr₀.le
  rw [neg_zero] at h1
  rw [hk r₀ le_rfl] at h2
  linarith

/-- **The winding near the short orbit** is linear in the coordinate across the orbit. -/
theorem PlugField.exists_winding_short {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
    [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
    {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
    (F : PlugField o ι a b c thin T L) (hT : 6 < T) (hTi : Irrational T) :
    ∃ (k : ℂ) (m : ℤ), k ≠ 0 ∧ ∀ p : ℝ × ℂ, ‖p.2‖ < F.short.radius →
      k * F.winding (F.short p) = exp (2 * Real.pi * I * m * p.1) * p.2 := by
  obtain ⟨k, hk, h⟩ := F.exists_winding_turn hT hTi
  obtain ⟨m, hm⟩ := F.short_rotation
  refine ⟨k, -m, hk, fun p hp => ?_⟩
  obtain ⟨q, rfl⟩ := F.turnDiffeomorph.surjective p
  change k * F.winding (F.short (F.turn q)) = exp (2 * Real.pi * I * (-m : ℤ) * (F.turn q).1) *
    (F.turn q).2
  change ‖(F.turn q).2‖ < _ at hp
  rw [F.norm_turn] at hp
  change _ = exp (2 * Real.pi * I * (-m : ℤ) * q.2) * (exp (q.2 * F.short.rotation 0 * I) * q.1)
  rw [h q hp, mul_div_cancel₀ _ hk, ← mul_assoc (exp _), ← exp_add, hm]
  have hT0 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  congr 2
  push_cast
  field_simp
  ring

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  (hD : IsPlugDiagram a b c T)
  (hFA : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
    F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) (hμ : 0 < μ)
  (hε : ε ∈ Ioo 0 (1 / 4)) (hd : 0 ≤ d) (hB : H.radius (d + 1) + 1 ≤ B)
  (hP : ∀ j, ∀ r : ℝ, P j r ∈ range (Sum.elim a b j)) {H₁ H₂ : Set M} (hF : F.HasClasses H₁ H₂)
  {x : Fin g → S} {σ τ : Equiv.Perm (Fin g)} (hxα : ∀ k, x k ∈ range (a (σ k)))
  (hxβ : ∀ k, x k ∈ range (b (τ k))) {K κ ℓ η : ℝ} (hℓ : 0 < ℓ) {G : ExactField o}
  {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V' : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
  (hG : N.IsGuided K κ ℓ η (fun _ => SymmetricProductSpace.mk x) (fun _ => G) ξ V')
  (hξ : ∀ j s, ∀ t ∈ Ico 0 (N.delay j), ξ j (s, t) = ξ j (0, t))
  (hξ0 : ∀ j, ∀ t ∈ Ico 0 (N.delay j), (ξ j (0, t)).im = 0)
  (hS : IsMovingCurve (fun _ => G) N.offAxes (N.surface (fun _ => SymmetricProductSpace.mk x) ξ))
  {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : r₀ < r₁) (hr₁H : r₁ ≤ H.tubeLength)
  (hk : ∀ r ≥ r₀, H.speed r = 1) (hm : ∀ r < r₁, 0 < H.rate r)
  {u : (x : M) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
  (hu0 : ∀ x, u x ≠ 0)
  (hux : IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) (ι (c.symm 0)) (ι ∘ x)
    (VectorFieldClass.mk u (isRelativeVectorField_of_contMDiff hu hu0)))
  {n₀ : Fin g ⊕ Fin g → Fin 3 → ℝ}

include hD hFA hμ hε hd hB hP hF hxα hxβ hℓ hG hξ hξ0 hS hr₀ hr₁ hr₁H hk hm hu hu0 hux

/-- The section without further conditions on its phase. -/
private theorem AlignedField.IsGuided.exists_section {r₂ : ℝ} (hr₂ : r₂ ∈ Ioo r₀ r₁)
    (hn₀ : ∀ j, ∀ r ∈ Icc 0 r₂,
      ∀ᶠ y in 𝓝 (N.handle j (spacePoint ((r : ℝ), 0))), direction N.isFrame u y = n₀ j)
    {T' : Empty → LinearTube N.frame} :
    let v (y : M) : Fin 3 → ℝ := (√(G.field y ⬝ᵥ G.field y))⁻¹ • G.field y
    let Z : Set M := {y | (0, y) ∈ N.surface (fun _ => SymmetricProductSpace.mk x) ξ}
    ∃ (s : M → ℍ[ℝ]) (w' : Fin g ⊕ Fin g → ℍ[ℝ]) (f : M → ℂ),
      (∀ j, w' j ≠ 0 ∧ imQ ![zeroSign j, 0, 0] * w' j = -(w' j * imQ (n₀ j))) ∧
      (∀ y, G.field y ≠ 0 → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s y ∧
        imQ (v y) * s y = s y * imQ (direction N.isFrame u y) ∧ (s y = 0 ↔ y ∈ Z)) ∧
      (∀ j, ∀ r ∈ Icc 0 r₂, ∀ᶠ y in 𝓝 (N.handle j (spacePoint ((r : ℝ), 0))),
        ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ f y ∧ f y ≠ 0 ∧
          s y = spinorSMul (direction N.isFrame u y) (f y) (alphaPart (v y) (n₀ j) (w' j))) ∧
      ∀ y, (∀ j, ∀ r ∈ Icc 0 r₀, N.handle j (spacePoint ((r : ℝ), 0)) ≠ y) → G.field y ≠ 0 ∧
        IsSectionAt N.isFrame u v T' 0 (univ ×ˢ Z) (fun _ => s) (0, y) := by
  intro v Z
  have hn := contMDiff_direction N.isFrame u hu hu0
  have hn1 (y : M) := dotProduct_direction_self N.isFrame u (hu0 y)
  have hR := H.strictMono_radius
  have hR1 : H.radius 1 < B := by
    linarith [hR.monotone (show (1 : ℝ) ≤ d + 1 by linarith)]
  have hR0 : H.radius 0 < B := (hR zero_lt_one).trans hR1
  have hcB : H.core < B := (H.le_radius 0 le_rfl).trans_lt hR0
  have hlR := H.tubeLength_le_core.trans (H.le_radius 0 le_rfl)
  have hr1 := H.one_le hr₀ hr₁ hk
  have hx := mem_inter (mk_mem_torus hxα) (mk_mem_torus hxβ)
  obtain ⟨s₀, p, w', hw', hp, hs₀, hs₀Z⟩ := hG.exists_isSectionAt_start hD hFA hμ hε hd hB hx hℓ hξ
    hS hr₀ hr₂ hr₁H (fun r hr => hk r (le_of_lt hr)) hm hn hn1 hn₀ (T' := T')
  obtain ⟨V, hV, hVx, hVr, hclass⟩ := hG.exists_isOpen_homologous hcB hF hxα hxβ hu hu0 hux
  have hZc : IsClosed Z := hG.isClosed_slice hD hFA hμ hε hd hB hx hℓ
  have hZV : Z ⊆ V := fun y hy => by
    obtain ⟨p, hp, hyp⟩ | hy := hG.mem_of_mem_surface hFA hμ hε hd hx hB hP hξ0 hy
    · obtain ⟨k, rfl⟩ := mem_points_mk.1 hp
      exact hVx k hyp
    · exact hVr hy
  have hGv (y : M) : G.field y = √(G.field y ⬝ᵥ G.field y) • v y := by
    by_cases hy : G.field y = 0
    · simp [hy]
    · exact (smul_inv_smul₀ (G.contMDiffAt_unit hy).1.ne' _).symm
  have hGq (y : M) (q : ℍ[ℝ])
      (h : G.field y ≠ 0 → imQ (v y) * q = q * imQ (direction N.isFrame u y)) :
      imQ (G.field y) * q =
        √(G.field y ⬝ᵥ G.field y) • (q * imQ (direction N.isFrame u y)) := by
    by_cases hy : G.field y = 0
    · rw [hy, show imQ 0 = 0 from map_zero imQCLM]
      simp
    · conv_lhs => rw [hGv y]
      rw [← h hy, show imQ (√(G.field y ⬝ᵥ G.field y) • v y) = _ from map_smul imQCLM _ _]
      exact smul_mul_assoc _ _ _
  have hray {r : ℝ} (hr : r ∈ Icc 0 r₂) : ((r : ℂ), (0 : ℝ)) ∈ rayDomain r₁ H.tubeWidth ∧
      spacePoint ((r : ℂ), 0) ∈ ball 0 (H.radius 0) := by
    refine ⟨?_, ?_⟩
    · rcases hr.1.eq_or_lt with h | h
      · exact .inl (by simp [← h])
      · exact .inr (by simpa [H.tubeWidth_pos] using ⟨h, hr.2.trans_lt hr₂.2⟩)
    · rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (H.radius_pos le_rfl).le,
        norm_spacePoint_sq]
      have h1 : r < H.radius 0 := ((hr.2.trans_lt hr₂.2).trans_le hr₁H).trans_le hlR
      simpa using pow_lt_pow_left₀ h1 hr.1 two_ne_zero
  have h₀ : ∀ᶠ y in 𝓝ˢ Z, imQ (G.field y) * s₀ y =
      √(G.field y ⬝ᵥ G.field y) • (s₀ y * imQ (direction N.isFrame u y)) ∧
        (G.field y ≠ 0 → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s₀ y) ∧ (s₀ y = 0 → y ∈ Z) := by
    refine eventually_nhdsSet_iff_forall.2 fun y hy => ?_
    by_cases hyr : ∀ j, ∀ r ∈ Icc 0 r₀, N.handle j (spacePoint ((r : ℝ), 0)) ≠ y
    · have h1 := hs₀Z y hy hyr
      have h2 : Tendsto (fun z : M => ((0 : ℝ), z)) (𝓝 y) (𝓝 (0, y)) :=
        (continuous_const.prodMk continuous_id).tendsto y
      filter_upwards [h2.eventually h1.eventually_contMDiffAt, h2.eventually h1.eventually_imQ_mul,
        h2.eventually h1.eventually_eq_zero_iff] with z h3 h4 h5
      refine ⟨hGq z _ fun _ => h4, fun _ => ?_, fun h6 => ?_⟩
      · exact h3.comp z (contMDiffAt_const.prodMk contMDiffAt_id)
      · have h7 := h5.1 h6
        simp only [Pi.zero_apply, ne_eq, not_true_eq_false, false_and, exists_false, or_false] at h7
        exact h7.2
    · push Not at hyr
      obtain ⟨j, r, hr, rfl⟩ := hyr
      have hr' : r ∈ Icc 0 r₂ := ⟨hr.1, hr.2.trans hr₂.1.le⟩
      have h1 := hG.eventually_eq_axis_of_alphaPart_eq_zero hμ (hw' j).1 (hw' j).2.1 hR0 hr1 hm
        (H.isFlatRay.mono hr₁H le_rfl) (p := (r, 0)) (hray hr').1 (hray hr').2
      · filter_upwards [eventually_eventually_nhds.2 (hs₀ j r hr'), hn₀ j r hr', h1] with z h2 h3 h4
        have h5 := h2.self_of_nhds
        refine ⟨hGq z _ fun h6 => ?_, fun h6 => ?_, fun h6 => ?_⟩
        · rw [h5, h3]
          exact imQ_mul_alphaPart (G.contMDiffAt_unit h6).2.2 (h3 ▸ hn1 z)
        · exact (((contDiff_alphaPart (n₀ j) (w' j)).contMDiff.contMDiffAt.comp z
            (G.contMDiffAt_unit h6).2.1)).congr_of_eventuallyEq h2
        · obtain ⟨r', hr', rfl⟩ := h4 (h5 ▸ h6)
          exact .inr ⟨j, r', hr', rfl⟩
  have hp' : ∀ y ∈ Z, G.field y ≠ 0 → imQ (G.field y) * p ≠
      √(G.field y ⬝ᵥ G.field y) • (p * imQ (direction N.isFrame u y)) := fun y hy hy0 h => by
    refine (hp y hy hy0).2 (smul_right_injective _ (G.contMDiffAt_unit hy0).1.ne' (Eq.trans ?_ h))
    conv_rhs => rw [hGv y, show imQ (√(G.field y ⬝ᵥ G.field y) • v y) = _ from map_smul imQCLM _ _]
    exact (smul_mul_assoc _ _ _).symm
  have h00 : spacePoint (((0 : ℝ) : ℂ), 0) = 0 := by
    ext k
    fin_cases k <;> simp [spacePoint]
  have h0 (y : M) (hy : G.field y = 0) :
      y ∈ Z ∧ ∃ w : ℍ[ℝ], 0 < ⟪p, w⟫ ∧ ∀ᶠ z in 𝓝 y, 0 ≤ ⟪s₀ z, w⟫ := by
    obtain ⟨j, rfl⟩ := hG.exists_handle_eq hcB 0 hy
    refine ⟨.inr ⟨j, 0, ⟨le_rfl, H.radius_pos le_rfl |>.le⟩, congrArg _ h00⟩, w' j, (hw' j).2.2, ?_⟩
    have h1 := hs₀ j 0 ⟨le_rfl, (hr₀.trans hr₂.1).le⟩
    have h2 := hn₀ j 0 ⟨le_rfl, (hr₀.trans hr₂.1).le⟩
    rw [h00] at h1 h2
    filter_upwards [h1, h2] with z h3 h4
    have h5 : n₀ j ⬝ᵥ n₀ j = 1 := h4 ▸ hn1 z
    replace h3 : s₀ z = alphaPart (v z) (n₀ j) (w' j) := h3
    rw [h3]
    by_cases h6 : G.field z = 0
    · have h7 : v z = 0 := by simp [v, h6]
      rw [h7, alphaPart, show imQ 0 = 0 from map_zero imQCLM, zero_mul, zero_mul, sub_zero,
        real_inner_smul_left]
      exact mul_nonneg (by norm_num) real_inner_self_nonneg
    · have h7 := inner_alphaPart_betaPart (φ := w' j) (G.contMDiffAt_unit h6).2.2 h5
      have h8 := alphaPart_add_betaPart (v z) (n₀ j) (w' j)
      set α := alphaPart (v z) (n₀ j) (w' j)
      rw [← h8, inner_add_right, h7, add_zero]
      exact real_inner_self_nonneg
  obtain ⟨s, f, hs, hsv, hsZ, hsf⟩ :=
    exists_section_of_homologous N.isFrame G.contMDiff hu hu0 hZc hZV hclass h₀ hp' h0
  have hsn (y : M) (hy : G.field y ≠ 0) :
      imQ (v y) * s y = s y * imQ (direction N.isFrame u y) := by
    refine smul_right_injective _ (G.contMDiffAt_unit hy).1.ne' (Eq.trans ?_ (hsv y))
    conv_rhs => rw [hGv y, show imQ (√(G.field y ⬝ᵥ G.field y) • v y) = _ from map_smul imQCLM _ _]
    exact (smul_mul_assoc _ _ _).symm
  have hsf' (y : M) (hy : y ∈ Z) := eventually_nhdsSet_iff_forall.1 hsf y hy
  have hs0 (y : M) (hy : G.field y ≠ 0) : s y = 0 ↔ y ∈ Z := by
    refine ⟨hsZ y, fun h => ?_⟩
    rw [(hsf' y h).self_of_nhds.2.2, (hp y h hy).1, spinorSMul, zero_mul]
  refine ⟨s, w', f, fun j => ⟨(hw' j).1, (hw' j).2.1⟩, fun y hy => ⟨hs y hy, hsn y hy, hs0 y hy⟩,
    fun j r hr => ?_, fun y hyr => ?_⟩
  · filter_upwards [hsf' _ (.inr ⟨j, r, ⟨hr.1, ((hr.2.trans hr₂.2.le).trans hr₁H).trans hlR⟩, rfl⟩),
      hs₀ j r hr] with y h1 h2
    exact ⟨h1.1, norm_ne_zero_iff.1 (by rw [h1.2.1]; exact one_ne_zero), h2 ▸ h1.2.2⟩
  · have hy0 : G.field y ≠ 0 := fun h => by
      obtain ⟨j, hj⟩ := hG.exists_handle_eq hcB 0 h
      exact hyr j 0 ⟨le_rfl, hr₀.le⟩ ((congrArg _ h00).trans hj)
    have hsnd := continuous_snd.tendsto ((0 : ℝ), y)
    refine ⟨hy0, ?_⟩
    by_cases hy : y ∈ Z
    · refine (IsMovingSectionAt.spinorSMul hn hn1 (fun i => i.elim) (hs₀Z y hy hyr)
        (a := fun _ => f) ?_ ?_).congr ?_
      · filter_upwards [hsnd.eventually (hsf' y hy)] with q hq
        exact hq.1.comp q contMDiffAt_snd
      · exact norm_ne_zero_iff.1 (by rw [(hsf' y hy).self_of_nhds.2.1]; exact one_ne_zero)
      · filter_upwards [hsnd.eventually (hsf' y hy)] with q hq using hq.2.2
    · refine isMovingSectionAt_of_ne_zero ?_ (mt (hs0 y hy0).1 hy) fun i => i.elim
      filter_upwards [hsnd.eventually (G.contMDiff.continuous.continuousAt.eventually_ne hy0),
        hsnd.eventually (hZc.isOpen_compl.mem_nhds hy)] with q h1 h2
      exact ⟨(hs _ h1).comp q contMDiffAt_snd, hsn _ h1, fun h => h2 h.2⟩

/-- **The static section of a generator.** Its zeros are the lines of the generator and the short
orbit, with the multiplicity `k`. Near the zeros of the field, in the set `D`, it is explicit. -/
theorem AlignedField.IsGuided.exists_staticSection [T2Space S] (hA : IsClosed A)
    (hAT : Disjoint A (F.short.image F.short.radius))
    (hFN : ∀ y ∈ F.short.image F.short.radius, ∀ k, N.frame k y = F.frame k y)
    (huT : ∀ y ∈ F.short.image F.short.radius, direction N.isFrame u y = ![-1, 0, 0])
    {D : Set (ℂ × ℝ)} (hDc : IsCompact D) (hDs : StarConvex ℝ 0 D)
    (hDr : ∀ q ∈ D, q.1.re < r₁) (hDH : ∀ q ∈ D, 0 < H.field (spacePoint q) 0 →
      H.field (spacePoint q) 1 = 0 → H.field (spacePoint q) 2 = 0 →
        0 ≤ q.1.re ∧ q.1.im = 0 ∧ q.2 = 0)
    (hDB : ∀ q ∈ D, spacePoint q ∈ ball 0 (H.radius 0))
    (hn₀ : ∀ j, ∀ q ∈ D ∪ {q | q.1.re ∈ Icc 0 r₁ ∧ q.1.im = 0 ∧ q.2 = 0},
      ∀ᶠ y in 𝓝 (N.handle j (spacePoint q)), direction N.isFrame u y = n₀ j)
    {w₀ : Fin g ⊕ Fin g → ℍ[ℝ]} (hw₀ : ∀ j, w₀ j ≠ 0)
    (hwn : ∀ j, imQ ![zeroSign j, 0, 0] * w₀ j = -(w₀ j * imQ (n₀ j))) {r : ℝ}
    (hrT : r < F.short.radius) (k : ℕ) :
    let v (y : M) : Fin 3 → ℝ := (√(G.field y ⬝ᵥ G.field y))⁻¹ • G.field y
    let Z : Set M := {y | (0, y) ∈ N.surface (fun _ => SymmetricProductSpace.mk x) ξ}
    ∃ (s : M → ℍ[ℝ]) (n : ℤ), (∀ y, G.field y ≠ 0 → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s y ∧
        imQ (v y) * s y = s y * imQ (direction N.isFrame u y) ∧
        (s y = 0 ↔ y ∈ Z ∨ (k ≠ 0 ∧ ∃ t, y = F.short (t, 0)))) ∧
      (∀ y, (∀ j, ∀ r ∈ Icc 0 r₀, N.handle j (spacePoint ((r : ℝ), 0)) ≠ y) →
        IsSectionAt N.isFrame u v (fun _ : Unit => F.short.congr hFN) (fun _ => k) (univ ×ˢ Z)
          (fun _ => s) (0, y)) ∧
      (∀ j, ∀ q ∈ D, ∀ᶠ y in 𝓝 (N.handle j (spacePoint q)),
        s y = alphaPart (v y) (n₀ j) (w₀ j)) ∧
      ∀ p : ℝ × ℂ, ‖p.2‖ < r →
        s (F.short p) = orbitSpinor (exp (2 * Real.pi * I * n * p.1) * p.2 ^ k) := by
  intro v Z
  have hn := contMDiff_direction N.isFrame u hu hu0
  have hn1 (y : M) := dotProduct_direction_self N.isFrame u (hu0 y)
  -- the points of `D` on the ray
  obtain ⟨r₂, hr₂, hr₂D⟩ : ∃ r₂ ∈ Ioo r₀ r₁, ∀ r : ℝ, 0 ≤ r → ((r : ℂ), (0 : ℝ)) ∈ D → r ≤ r₂ := by
    obtain rfl | hne := D.eq_empty_or_nonempty
    · obtain ⟨r₂, hr₂⟩ := exists_between hr₁
      exact ⟨r₂, hr₂, by simp⟩
    · obtain ⟨q, hq, hmax⟩ := hDc.exists_isMaxOn hne (f := fun q : ℂ × ℝ => q.1.re) (by fun_prop)
      obtain ⟨r₂, hr₂⟩ := exists_between (max_lt hr₁ (hDr q hq))
      exact ⟨r₂, ⟨(le_max_left _ _).trans_lt hr₂.1, hr₂.2⟩, fun r _ hr =>
        (hmax hr).trans ((le_max_right _ _).trans hr₂.1.le)⟩
  obtain ⟨s, w', f, hw', hs, hsf, hsS⟩ := hG.exists_section hD hFA hμ hε hd hB hP hF hxα hxβ hℓ hξ
    hξ0 hS hr₀ hr₁ hr₁H hk hm hu hu0 hux hr₂ (fun j r hr => hn₀ j _ (.inr (by
      simpa using ⟨hr.1, hr.2.trans hr₂.2.le⟩))) (T' := fun i => i.elim)
  have hR0 : H.radius 0 < B := by
    linarith [H.strictMono_radius.monotone (show (0 : ℝ) ≤ d + 1 by linarith)]
  -- the tube about the short orbit
  have hvT : ∀ y ∈ F.short.image F.short.radius, G.field y ≠ 0 ∧ v y = ![1, 0, 0] := fun y hy => by
    have h1 := disjoint_right.1 hAT hy
    obtain ⟨p, hp, rfl⟩ := hy
    have h2 : G.field (F.short p) = ![1, 0, 0] := by
      rw [(hG.eventually_field_eq_of_notMem hμ h1).self_of_nhds 0,
        (N.field_eq_of_notMem hA hR0 h1).1, F.field_short p hp]
    exact ⟨by simp [h2], by simp [v, h2]⟩
  have hpage : ∀ y ∈ F.short.image F.short.radius, ∀ p, (∃ i, p ∈ range (a i) ∨ p ∈ range (b i)) →
      ∀ t ∈ Ioo (1 : ℝ) 2, F.page (p, t) ≠ y := by
    rintro _ ⟨q, hq, rfl⟩ p ⟨i, hp⟩ t ht
    have h1 : closedBall (0 : ℂ) 1 ⊆ closedBall 0 2 := closedBall_subset_closedBall one_le_two
    refine F.page_ne_short hD.lt hD.irrational (h1.trans hD.closedBall_subset) (fun h2 => ?_) ht hq
    exact hp.elim (fun hp => disjoint_left.1 (hD.disjoint_lower i) hp (image_mono h1 h2))
      fun hp => disjoint_left.1 (hD.disjoint_upper i) hp (image_mono h1 h2)
  have hZT : ∀ y ∈ F.short.image F.short.radius, y ∉ Z := fun y hy hyZ => by
    obtain ⟨p, hp, hyp⟩ | hyr := hG.mem_of_mem_surface hFA hμ hε hd
      (mem_inter (mk_mem_torus hxα) (mk_mem_torus hxβ)) hB hP hξ0 hyZ
    · obtain ⟨k, rfl⟩ := mem_points_mk.1 hp
      obtain ⟨z, hz, ⟨_, t⟩, ⟨rfl, ht⟩, rfl⟩ :=
        mem_closure_iff.1 hyp _ (F.short.isOpen_image F.isFrame le_rfl) hy
      exact hpage _ hz _ ⟨_, .inl (hxα k)⟩ t ht rfl
    · obtain ⟨⟨p, t⟩, ⟨⟨i, hp⟩, ht⟩, rfl⟩ | ⟨⟨p, t⟩, ⟨⟨i, hp⟩, ht⟩, rfl⟩ := hyr
      · exact hpage _ hy p ⟨i, .inl hp⟩ t ⟨ht.1, by linarith [ht.2]⟩ rfl
      · exact hpage _ hy p ⟨i, .inr hp⟩ t ⟨by linarith [ht.1], ht.2⟩ rfl
  have hsT (y : M) (hy : y ∈ F.short.image F.short.radius) :
      orbitSpinor (firstValue (s y)) = s y := by
    have h1 : imQ (v y) * s y = _ := (hs y (hvT y hy).1).2.1
    rw [(hvT y hy).2, huT y hy] at h1
    exact orbitSpinor_firstValue h1
  have hn2 (y : M) : direction N.isFrame u y 0 ^ 2 + direction N.isFrame u y 1 ^ 2 +
      direction N.isFrame u y 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn1 y
  -- the phase in the tube
  obtain ⟨h₁, m₁, hh₁, hh₁0, -, hh₁s⟩ := exists_mul_eq_exp_in_tube F.isFrame F.short
    (max_lt hrT (half_lt_self F.short.radius_pos)) (φ := fun y => firstValue (s y)) fun y hy =>
      ⟨firstValue.contMDiff.contMDiffAt.comp y (hs y (hvT y hy).1).1, fun h =>
        hZT y hy ((hs y (hvT y hy).1).2.2.1 (by
          rw [← norm_eq_zero, ← hsT y hy, norm_orbitSpinor, h, norm_zero]))⟩
  obtain ⟨κ', m₂, hκ', hW⟩ := F.exists_winding_short hD.lt hD.irrational
  let C₁ (y : M) : ℂ := h₁ y * (κ' * F.winding y) ^ k
  have hC₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ C₁ :=
    (contDiff_fst.mul ((contDiff_const.mul contDiff_snd).pow k)).comp_contMDiff
      (f := fun y => (h₁ y, F.winding y)) (hh₁.prodMk_space F.contMDiff_winding)
  have hC₁0 (y : M) : C₁ y = 0 ↔ k ≠ 0 ∧ ∃ t, y = F.short (t, 0) := by
    simp only [C₁, mul_eq_zero, pow_eq_zero_iff', hh₁0 y, hκ', false_or, F.winding_eq_zero_iff,
      and_comm, ne_eq]
  -- the phase near the zeros of the field
  have hDs' (j : Fin g ⊕ Fin g) {q : ℂ × ℝ} (hq : q ∈ D) : spacePoint q ∈ (N.handle j).source :=
    (N.isScaled j).source_eq ▸ ball_subset_ball hR0.le (hDB q hq)
  have hDK := hDc.image isBoundedLinearMap_spacePoint.continuous
  have hDS (j : Fin g ⊕ Fin g) : spacePoint '' D ⊆ (N.handle j).source :=
    image_subset_iff.2 fun q hq => hDs' j hq
  have hDt (j : Fin g ⊕ Fin g) : N.handle j '' (spacePoint '' D) ⊆ (N.handle j).target :=
    image_subset_iff.2 (image_subset_iff.2 fun q hq => (N.handle j).map_source (hDs' j hq))
  have hAC (y : M) (hy : y ∈ A) : C₁ y ≠ 0 := fun h => by
    obtain ⟨t, rfl⟩ := ((hC₁0 y).1 h).2
    exact disjoint_left.1 hAT hy ⟨(t, 0), by simpa using F.short.radius_pos, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : M → ℂ, ∀ j, ∀ q ∈ D, ∀ᶠ y in 𝓝 (N.handle j (spacePoint q)),
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ y ∧ φ y ≠ 0 ∧
        spinorSMul (direction N.isFrame u y) (C₁ y) (s y) =
          spinorSMul (direction N.isFrame u y) (φ y) (alphaPart (v y) (n₀ j) (w₀ j)) := by
    have hn₀1 (j : Fin g ⊕ Fin g) : n₀ j ⬝ᵥ n₀ j = 1 := by
      rw [← (hn₀ j (0, 0) (.inr ⟨⟨le_rfl, (hr₀.trans hr₁).le⟩, rfl, rfl⟩)).self_of_nhds]
      exact hn1 _
    choose c hc0 hc using fun j => exists_ne_zero_of_line (hn₀1 j) (hw' j).1 (hw' j).2 (hw₀ j)
      (hwn j)
    have h1 (j : Fin g ⊕ Fin g) : ∃ φ : M → ℂ, ∀ y ∈ N.handle j '' (spacePoint '' D),
        ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ z ∧ φ z ≠ 0 ∧
          spinorSMul (direction N.isFrame u z) (C₁ z) (s z) =
            spinorSMul (direction N.isFrame u z) (φ z) (alphaPart (v z) (n₀ j) (w₀ j)) := by
      refine exists_phase (v := v) (f := fun z => c j * f z * C₁ z) hn hn1
        (forall_mem_image.2 (forall_mem_image.2 fun q hq => ?_))
      have hqt := (N.handle j).map_source (hDs' j hq)
      by_cases hqZ : N.handle j (spacePoint q) ∈ Z
      · obtain ⟨r', hr', h2⟩ := hG.exists_eq_axis_of_mem_surface hμ hR0 hℓ hd hε.1
          (fun x hx h => (hFA x hx h).1) (ball_subset_closedBall (hDB q hq)) hqZ
        obtain rfl : ((r' : ℂ), (0 : ℝ)) = q := Prod.ext
          (Complex.ext (by simpa [spacePoint] using congrArg (fun p => p 0) h2)
            (by simpa [spacePoint] using congrArg (fun p => p 1) h2))
          (by simpa [spacePoint] using congrArg (fun p => p 2) h2)
        left
        filter_upwards [hsf j r' ⟨hr'.1, hr₂D r' hr'.1 hq⟩, hn₀ j _ (.inl hq),
          (N.handle j).open_target.mem_nhds hqt] with z h3 h4 h5
        refine ⟨?_, mul_ne_zero (mul_ne_zero (hc0 j) h3.2.1) (hAC z (N.handle_subset j h5)), ?_⟩
        · exact ((contDiff_const.mul contDiff_fst).mul contDiff_snd).contDiffAt.comp_contMDiffAt
            (f := fun z => (f z, C₁ z)) (h3.1.prodMk_space hC₁.contMDiffAt)
        · rw [h3.2.2, hc j, h4, alphaPart_spinorSMul, spinorSMul_spinorSMul (h4 ▸ hn2 z),
            spinorSMul_spinorSMul (h4 ▸ hn2 z), mul_assoc]
      · have hq0 : G.field (N.handle j (spacePoint q)) ≠ 0 := fun h => by
          obtain ⟨i, hi⟩ := hG.exists_handle_eq ((H.le_radius 0 le_rfl).trans_lt hR0) 0 h
          refine hqZ (.inr ⟨i, 0, ⟨le_rfl, (H.radius_pos le_rfl).le⟩, Eq.trans (congrArg _ ?_) hi⟩)
          ext k
          fin_cases k <;> simp [spacePoint]
        have h2 := hG.field_apply_of_alphaPart_eq_zero hμ (hw₀ j) (hwn j) hR0
          (ball_subset_closedBall (hDB q hq))
        refine .inr ⟨fun h => ?_, fun h => ?_, ?_⟩
        · rw [← norm_eq_zero, Cylinder.norm_spinorSMul_eq (hn2 _), mul_eq_zero, norm_eq_zero,
            norm_eq_zero] at h
          exact h.elim (hAC _ (N.handle_subset j hqt)) fun h => hqZ ((hs _ hq0).2.2.1 h)
        · obtain ⟨h3, h4, h5⟩ := h2 h
          obtain ⟨h6, h7, h8⟩ := hDH q hq h3 h4 h5
          have h9 : q = ((q.1.re : ℂ), (0 : ℝ)) := Prod.ext (Complex.ext rfl (by simpa using h7)) h8
          refine hqZ (.inr ⟨j, q.1.re, ⟨h6, ?_⟩, by rw [← h9]⟩)
          exact ((le_abs_self _).trans (PiLp.norm_apply_le (spacePoint q) 0)).trans
            (mem_ball_zero_iff.1 (hDB q hq)).le
        · filter_upwards [G.contMDiff.continuous.continuousAt.eventually_ne hq0,
            hn₀ j _ (.inl hq)] with z h3 h4
          refine ⟨?_, ?_, imQ_mul_spinorSMul (hs z h3).2.1 _, ?_⟩
          · exact contDiff_spinorSMul.contDiffAt.comp_contMDiffAt
              (f := fun y => (direction N.isFrame u y, C₁ y, s y))
              (hn.contMDiffAt.prodMk_space (hC₁.contMDiffAt.prodMk_space (hs z h3).1))
          · exact (contDiff_alphaPart (n₀ j) (w₀ j)).contMDiff.contMDiffAt.comp z
              (G.contMDiffAt_unit h3).2.1
          · rw [h4]
            exact imQ_mul_alphaPart (G.contMDiffAt_unit h3).2.2 (hn₀1 j)
    choose φ hφ using h1
    obtain ⟨φ', hφ'⟩ := exists_eventuallyEq_of_isCompact
      (K := fun j => N.handle j '' (spacePoint '' D))
      (fun j => hDK.image_of_continuousOn ((N.handle j).continuousOn.mono (hDS j))) (f := φ)
      fun i j y hy => by
        obtain rfl | hij := eq_or_ne i j
        · rfl
        exact absurd (.inl (hDt j hy.2)) (disjoint_left.1 (N.disjoint hij) (.inl (hDt i hy.1)))
    refine ⟨φ', fun j q hq => ?_⟩
    have h2 := mem_image_of_mem (N.handle j) (mem_image_of_mem spacePoint hq)
    filter_upwards [hφ j _ h2, eventually_eventually_nhds.2 (hφ' j _ h2)] with y h3 h4
    rw [h4.self_of_nhds]
    exact ⟨h3.1.congr_of_eventuallyEq h4, h3.2⟩
  obtain ⟨h₂, hh₂, hh₂0, hh₂O, hh₂s⟩ := exists_mul_eq_one_near (f := N.handle)
    (fun j => (N.isScaled j).isSmoothChart) (K := fun _ => spacePoint '' D)
    (fun j => ⟨hDK, by
      have h1 := hDs.linear_image isBoundedLinearMap_spacePoint.toLinearMap
      rwa [map_zero] at h1, hDS j⟩)
    (fun i j hij => (N.disjoint hij).mono ((hDt i).trans subset_union_left)
      ((hDt j).trans subset_union_left))
    (O := ⋃ j, (N.handle j).target) (isOpen_iUnion fun j => (N.handle j).open_target)
    (fun j => (hDt j).trans (subset_iUnion (fun j => (N.handle j).target) j))
    (φ := φ) fun j => forall_mem_image.2 fun q hq => (hφ j q hq).mono fun y hy => ⟨hy.1, hy.2.1⟩
  let C (y : M) : ℂ := h₂ y * C₁ y
  have hC : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ C :=
    (contDiff_fst.mul contDiff_snd).comp_contMDiff (hh₂.prodMk_space hC₁)
  have hC0 (y : M) : C y = 0 ↔ k ≠ 0 ∧ ∃ t, y = F.short (t, 0) := by
    rw [mul_eq_zero, or_iff_right (hh₂0 y), hC₁0]
  let S' (y : M) : ℍ[ℝ] := spinorSMul (direction N.isFrame u y) (C y) (s y)
  have hS' (y : M) (hy : G.field y ≠ 0) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ S' y ∧
      imQ (v y) * S' y = S' y * imQ (direction N.isFrame u y) ∧
        (S' y = 0 ↔ y ∈ Z ∨ (k ≠ 0 ∧ ∃ t, y = F.short (t, 0))) := by
    refine ⟨contDiff_spinorSMul.contDiffAt.comp_contMDiffAt
      (f := fun y => (direction N.isFrame u y, C y, s y))
      (hn.contMDiffAt.prodMk_space (hC.contMDiffAt.prodMk_space (hs y hy).1)),
      imQ_mul_spinorSMul (hs y hy).2.1 _, ?_⟩
    rw [← norm_eq_zero, Cylinder.norm_spinorSMul_eq (hn2 y), mul_eq_zero, norm_eq_zero,
      norm_eq_zero, hC0, (hs y hy).2.2, or_comm]
  have hST (p : ℝ × ℂ) (hp : ‖p.2‖ < max r (F.short.radius / 2)) :
      S' (F.short p) = orbitSpinor (exp (2 * Real.pi * I * (m₁ + k * m₂ : ℤ) * p.1) * p.2 ^ k) := by
    have h1 : ‖p.2‖ < F.short.radius := hp.trans (max_lt hrT (half_lt_self F.short.radius_pos))
    have h2 : F.short p ∈ F.short.image F.short.radius := ⟨p, h1, rfl⟩
    have h3 : h₂ (F.short p) = 1 := hh₂O _ fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact disjoint_left.1 hAT (N.handle_subset j hj) h2
    have h4 := hh₁s p hp
    rw [F.short_period] at h4
    simp only [S', C, C₁]
    rw [huT _ h2, ← hsT _ h2, spinorSMul_orbitSpinor, h3, one_mul, hW p h1, mul_right_comm, h4,
      mul_pow, ← mul_assoc, ← exp_nat_mul, ← exp_add]
    congr 3
    push_cast
    ring
  refine ⟨S', m₁ + k * m₂, hS', fun y hy => ?_, fun j q hq => ?_, fun p hp =>
    hST p (hp.trans_le (le_max_left _ _))⟩
  · have hy0 := (hsS y hy).1
    have h0 : ∀ᶠ q : ℝ × M in 𝓝 (0, y), G.field q.2 ≠ 0 := (continuous_snd.tendsto _).eventually
      (G.contMDiff.continuous.continuousAt.eventually_ne hy0)
    have h1 : ∀ᶠ q : ℝ × M in 𝓝 (0, y), S' q.2 = 0 ↔ q ∈ univ ×ˢ Z ∨
        ∃ (_ : Unit) (t : ℝ), k ≠ 0 ∧ q.2 = F.short.congr hFN (t, 0) := h0.mono fun q hq => by
      rw [(hS' _ hq).2.2, mem_prod, and_iff_right (mem_univ _), exists_const, exists_and_left]
      rfl
    by_cases hCy : C y = 0
    · obtain ⟨-, t, hyt⟩ := (hC0 y).1 hCy
      have h2 : ∀ᶠ q : ℝ × M in 𝓝 (0, y), q.2 ∉ Z := (continuous_snd.tendsto (0, y)).eventually
        ((hG.isClosed_slice hD hFA hμ hε hd hB (mem_inter (mk_mem_torus hxα) (mk_mem_torus hxβ))
          hℓ).isOpen_compl.mem_nhds (hZT y ⟨(t, 0), by simpa using F.short.radius_pos, hyt.symm⟩))
      refine ⟨h0.mono fun q hq => (hS' _ hq).1.comp q contMDiffAt_snd,
        h0.mono fun q hq => (hS' _ hq).2.1, h1, h2.mono fun q hq h => absurd h.2 hq,
        fun h => absurd h.2 h2.self_of_nhds, fun _ t' _ _ =>
          ⟨fun q => exp (2 * Real.pi * I * (m₁ + k * m₂ : ℤ) * q.2.1), exp_ne_zero _, ?_⟩⟩
      have h3 : ∀ᶠ q : ℝ × ℝ × ℂ in 𝓝 (0, t', 0), ‖q.2.2‖ < max r (F.short.radius / 2) :=
        continuous_snd.snd.norm.continuousAt.eventually_lt continuousAt_const
          (by simpa using .inr F.short.radius_pos)
      filter_upwards [h3] with q hq
      exact ⟨(contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp q
        contDiffAt_snd.fst)).cexp, hST q.2 hq⟩
    · have h2 := IsMovingSectionAt.spinorSMul hn hn1 (fun i => i.elim) (hsS y hy).2
        (a := fun _ => C) (.of_forall fun q => hC.contMDiffAt.comp q contMDiffAt_snd) hCy
      exact ⟨h2.eventually_contMDiffAt, h2.eventually_imQ_mul, h1, h2.eventually_defect,
        h2.exists_ne_zero, fun _ t hk' ht => absurd ((hC0 y).2 ⟨hk', t, ht⟩) hCy⟩
  · filter_upwards [hφ j q hq, hh₂s j _ (mem_image_of_mem _ hq)] with y h1 h2
    have h3 : S' y = spinorSMul (direction N.isFrame u y) (h₂ y)
        (spinorSMul (direction N.isFrame u y) (C₁ y) (s y)) := by
      rw [spinorSMul_spinorSMul (hn2 y), mul_comm (C₁ y)]
    rw [h3, h1.2.2, spinorSMul_spinorSMul (hn2 y), mul_comm, h2]
    simp [spinorSMul]

end SeibergWitten.HeegaardPlug
