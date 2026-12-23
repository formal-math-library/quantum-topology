/-
Monopoles on a half-infinite flat neck.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.SpinorBound

/-!
# Monopoles on a half-infinite neck

On a half-infinite flat neck with periods of irrational slope the spinor of a monopole is bounded
at distance one from the end.  So with bounded energy it tends to the constant solution, and in
the unitary gauge its energy on pieces of length two falls off exponentially.  Every part of the
half neck is centred in a long neck, to which `exists_neckEnergy_le_of_bounded` applies after a
translation.

## Main results

* `SeibergWitten.Cylinder.seibergWittenAt_comp_add`: translations of flat monopoles.
* `SeibergWitten.Cylinder.norm_sq_le_of_slab`, `SeibergWitten.Cylinder.norm_sq_le_of_halfNeck`: the
  bound of the spinor.
* `SeibergWitten.Cylinder.exists_neckEnergy_le_of_halfNeck`: the decay.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

variable {r R : ℝ} {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}

/-- **A translate of a monopole of flat space is one.** -/
theorem seibergWittenAt_comp_add (hη : ∀ x k, η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] =
      r * (Pi.single 0 1 : Fin 3 → ℝ) k)
    {v : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ)} {p z : Fin 3 → ℝ}
    (h : seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η (z + p)
      (v (z + p), fun i => fderiv ℝ v (z + p) (Pi.single i 1)) = 0) :
    seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η z
      (v (z + p), fun i => fderiv ℝ (fun y => v (y + p)) z (Pi.single i 1)) = 0 := by
  simp only [fderiv_comp_add_right]
  exact (seibergWittenAt_flat_eq_zero_iff z (hη z) _ _
    (fun i => (fderiv ℝ v (z + p) (Pi.single i 1)).1)
    fun i => (fderiv ℝ v (z + p) (Pi.single i 1)).2).2
      ((seibergWittenAt_flat_eq_zero_iff (z + p) (hη _) _ _ _ _).1 h)

/-- A translate of the field in the unitary gauge. -/
theorem unitaryField_comp_add (r : ℝ) (ψ : (Fin 3 → ℝ) → ℍ[ℝ]) (a : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (p z : Fin 3 → ℝ) :
    unitaryField r (fun y => ψ (y + p)) (fun y => a (y + p)) z = unitaryField r ψ a (z + p) := by
  simp only [unitaryField, ← fderiv_comp_add_right]

/-- A translate of a box. -/
theorem setIntegral_box_comp_add (g : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) (z z' : ℝ) :
    ∫ y in Icc ![0, 0, z] ![1, 1, z'], g (y + p) =
      ∫ y in Icc ![p 0, p 1, z + p 2] ![p 0 + 1, p 1 + 1, z' + p 2], g y := by
  have h : (fun y => y + p) '' Icc ![0, 0, z] ![1, 1, z'] =
      Icc ![p 0, p 1, z + p 2] ![p 0 + 1, p 1 + 1, z' + p 2] := by
    have h0 : ∀ s r : ℝ, (![s, s, r] : Fin 3 → ℝ) + p = ![p 0 + s, p 1 + s, r + p 2] := fun s r => by
      funext i
      fin_cases i <;> simp [add_comm]
    rw [image_add_const_Icc, h0, h0]
    simp
  rw [← h, (measurePreserving_add_right volume _).setIntegral_image_emb
    (measurableEmbedding_addRight _)]

/-- **The spinor is bounded on a slab** at distance one from its ends, by `r` alone. -/
theorem norm_sq_le_of_slab (hr : 0 ≤ r) {L : Set (Fin 3 → ℝ)} (hL : ∀ l ∈ L, l 2 = 0)
    (hbox : ∀ x : Fin 3 → ℝ, ∃ l ∈ L, |(x + l) 0| ≤ R ∧ |(x + l) 1| ≤ R)
    (hη : ∀ x k, η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] =
      r * (Pi.single 0 1 : Fin 3 → ℝ) k)
    {ℓ : ℝ} {v : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ)} (hv : ContDiffOn ℝ ∞ v (slab ℓ))
    (hvL : ∀ l ∈ L, ∀ y ∈ slab ℓ, v (y + l) = v y)
    (hsw : ∀ y ∈ slab ℓ, seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η y
      (v y, fun i => fderiv ℝ v y (Pi.single i 1)) = 0)
    {y : Fin 3 → ℝ} (hy : |y 2| + 1 < ℓ) : ‖(v y).1‖ ^ 2 ≤ 4 * r + 112 := by
  obtain ⟨ℓ', hℓ', hℓ'ℓ⟩ := exists_between hy
  obtain ⟨f, hf, hfL, hfv⟩ := exists_periodic_extension (v := v) (ℓ' := ℓ')
    (show 0 < ℓ by linarith [abs_nonneg (y 2)]) hℓ'ℓ hv hL hvL
  have hd : ∀ z i, (fderiv ℝ (fun w => (f w).1) z (Pi.single i 1),
      fderiv ℝ (fun w => (f w).2) z (Pi.single i 1)) = fderiv ℝ f z (Pi.single i 1) := fun z i => by
    rw [fderiv.fst (hf.differentiable (by simp) z), fderiv.snd (hf.differentiable (by simp) z)]
    rfl
  have h := IsNeckMonopole.of_seibergWittenAt (r := r) (ℓ := ℓ') (Lat := L)
    (fun x _ => hη x) hf.fst hf.snd (fun z hz => by
      simp only [hd, Prod.mk.eta, (hfv z hz.le).fderiv_eq, (hfv z hz.le).eq_of_nhds]
      exact hsw z (mem_slab.2 (by linarith)))
    fun l hl _ z => by simp [hfL l hl z]
  have hb := h.alphaSq_add_betaSq_le
    (fun x => let ⟨l, hl, h0, h1⟩ := hbox x; ⟨l, hl, h0, h1, hL l hl⟩) hr hℓ'
  rwa [alphaSq_add_betaSq, (hfv y (by linarith)).eq_of_nhds] at hb

/-- **The spinor is bounded on a half neck** at distance one from its end. -/
theorem norm_sq_le_of_halfNeck (hr : 0 ≤ r) {L : Set (Fin 3 → ℝ)} (hL : ∀ l ∈ L, l 2 = 0)
    (hbox : ∀ x : Fin 3 → ℝ, ∃ l ∈ L, |(x + l) 0| ≤ R ∧ |(x + l) 1| ≤ R)
    (hη : ∀ x k, η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] =
      r * (Pi.single 0 1 : Fin 3 → ℝ) k)
    {v : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ)} (hv : ContDiffOn ℝ ∞ v {y | 0 < y 2})
    (hvL : ∀ l ∈ L, ∀ y : Fin 3 → ℝ, 0 < y 2 → v (y + l) = v y)
    (hsw : ∀ y : Fin 3 → ℝ, 0 < y 2 → seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η y
      (v y, fun i => fderiv ℝ v y (Pi.single i 1)) = 0)
    {y : Fin 3 → ℝ} (hy : 1 < y 2) : ‖(v y).1‖ ^ 2 ≤ 4 * r + 112 := by
  set p : Fin 3 → ℝ := Pi.single 2 (y 2)
  have hin : ∀ z ∈ slab (y 2), 0 < (z + p) 2 := fun z hz => by
    have := (abs_lt.1 (mem_slab.1 hz)).1
    simp [p]
    linarith
  have := norm_sq_le_of_slab hr hL hbox hη (v := fun z => v (z + p))
    (hv.comp (by fun_prop : ContDiff ℝ ∞ fun z : Fin 3 → ℝ => z + p).contDiffOn hin)
    (fun l hl z hz => by rw [add_right_comm]; exact hvL l hl _ (hin z hz))
    (fun z hz => seibergWittenAt_comp_add hη (hsw _ (hin z hz))) (y := y - p)
    (by simpa [p] using hy)
  simpa using this

/-- **Exponential decay on a half neck**: with periods of slice nets and bounded energy a
monopole tends to the constant solution, and in the unitary gauge it is as close and its energy
on pieces of length two falls off exponentially. -/
theorem exists_neckEnergy_le_of_halfNeck (hr : 0 < r) {𝓛 : Set (Set (Fin 3 → ℝ))}
    (hnets : HasSliceNets 𝓛) :
    ∃ δ θ B : ℝ, 0 < δ ∧ 0 < θ ∧ θ < 1 ∧ 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ E₀ : ℝ, ∃ D : ℝ,
      ∀ A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ), (∀ y, A y 2 = y 2) →
      ∀ L ∈ 𝓛, (∀ l ∈ L, l 2 = 0) → (∀ i : Fin 3, i ≠ 2 → A (Pi.single i 1) ∈ L) →
      ∀ η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ x k, η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] =
        r * (Pi.single 0 1 : Fin 3 → ℝ) k) →
      ∀ v : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ), ContDiffOn ℝ ∞ v {y | 0 < y 2} →
      (∀ l ∈ L, ∀ y : Fin 3 → ℝ, 0 < y 2 → v (y + l) = v y) →
      (∀ y : Fin 3 → ℝ, 0 < y 2 → seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η y
        (v y, fun i => fderiv ℝ v y (Pi.single i 1)) = 0) →
      (∀ p q z z' : ℝ, 1 < z → z ≤ z' → ∫ y in Icc ![p, q, z] ![p + 1, q + 1, z'],
        ((alphaSq (v y).1 - betaSq (v y).1) / 4 - r) ^ 2 ≤ E₀) →
      (∀ y : Fin 3 → ℝ, D ≤ y 2 →
        |alphaSq (v y).1 - 4 * r| ≤ ε ∧ betaSq (v y).1 ≤ ε ∧
        (unitaryField r (fun z => (v z).1) (fun z => (v z).2) y).1.imI = 0 ∧
        pairing (unitaryField r (fun z => (v z).1) (fun z => (v z).2) y)
          (unitaryField r (fun z => (v z).1) (fun z => (v z).2) y) ≤ (5 + 12 / r) * ε ∧
        (∑ j, (fderiv ℝ (unitaryField r (fun z => (v z).1) fun z => (v z).2) y
          (Pi.single j 1)).1.re ^ 2) ≤ (5 + 12 / r) * ε ∧
        seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η y
          ((((2 * √r : ℝ) : ℍ[ℝ]) + (unitaryField r (fun z => (v z).1) (fun z => (v z).2) y).1,
              (unitaryField r (fun z => (v z).1) (fun z => (v z).2) y).2),
            fun i => ((fderiv ℝ (unitaryField r (fun z => (v z).1) fun z => (v z).2) y
                (Pi.single i 1)).1,
              (fderiv ℝ (unitaryField r (fun z => (v z).1) fun z => (v z).2) y
                (Pi.single i 1)).2)) = 0) ∧
      ∀ (n : ℕ) (t : ℝ), 1 ≤ n → D + 2 * n ≤ t →
        neckEnergy A (unitaryField r (fun z => (v z).1) fun z => (v z).2) t (t + 2) ≤
          B * θ ^ n * ε := by
  obtain ⟨δ, θ, B, hδ, hθ, hθ1, hB, h⟩ :=
    exists_neckEnergy_le_of_bounded hr hnets
  refine ⟨δ, θ, B, hδ, hθ, hθ1, hB, fun ε hε hεδ E₀ => ?_⟩
  obtain ⟨D₀, hD⟩ := h ε hε hεδ (4 * r + 112) E₀
  obtain ⟨R, hR⟩ := hnets.exists_box
  refine ⟨max D₀ 0 + 3, fun A hA L hL𝓛 hL hAL η hη v hv hvL hsw hE => ?_⟩
  have hbox : ∀ x : Fin 3 → ℝ, ∃ l ∈ L, |(x + l) 0| ≤ R ∧ |(x + l) 1| ≤ R := fun x =>
    let ⟨l, hl, h0, h1, _⟩ := hR L hL𝓛 x
    ⟨l, hl, h0, h1⟩
  set W := unitaryField r (fun z => (v z).1) fun z => (v z).2
  set ps : ℝ → Fin 3 → ℝ := fun c => A (Pi.single 2 c)
  have hps : ∀ c, ps c 2 = c := fun c => by simp [ps, hA]
  -- the half neck seen from its points at depth `c`
  have hwin : ∀ c : ℝ, 1 < c →
      (∀ z : Fin 3 → ℝ, |z 2| ≤ c - 1 - D₀ → |alphaSq (v (z + ps c)).1 - 4 * r| ≤ ε ∧
        betaSq (v (z + ps c)).1 ≤ ε) ∧
      ∀ N : ℕ, (N : ℝ) + 1 ≤ c - 1 - D₀ → ∃ w : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ),
        (∀ y : Fin 3 → ℝ, |y 2| < N → w =ᶠ[𝓝 (A y)] (fun z => W (z + ps c)) ∧
          (w (A y)).1.imI = 0 ∧ pairing (w (A y)) (w (A y)) ≤ (5 + 12 / r) * ε ∧
          (∑ j, (fderiv ℝ w (A y) (Pi.single j 1)).1.re ^ 2) ≤ (5 + 12 / r) * ε ∧
          seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η (A y)
            ((((2 * √r : ℝ) : ℍ[ℝ]) + (w (A y)).1, (w (A y)).2),
              fun i => ((fderiv ℝ w (A y) (Pi.single i 1)).1,
                (fderiv ℝ w (A y) (Pi.single i 1)).2)) = 0) ∧
        ∀ k : ℕ, 1 ≤ k → 2 * k ≤ N → neckEnergy A w (-(N - 2 * k)) (N - 2 * k) ≤
          B * θ ^ k * ε := fun c hc => by
    have hin : ∀ z ∈ slab (c - 1), 1 < (z + ps c) 2 := fun z hz => by
      rw [Pi.add_apply, hps]
      linarith [(abs_lt.1 (mem_slab.1 hz)).1]
    obtain ⟨hclose, hdec⟩ := hD A hA L hL𝓛 hL hAL η hη (c - 1) (fun z => v (z + ps c))
      (hv.comp (by fun_prop : ContDiff ℝ ∞ fun z : Fin 3 → ℝ => z + ps c).contDiffOn
        fun z hz => zero_lt_one.trans (hin z hz))
      (fun l hl z hz => by
        rw [add_right_comm]
        exact hvL l hl _ (zero_lt_one.trans (hin z hz)))
      (fun z hz => seibergWittenAt_comp_add hη (hsw _ (zero_lt_one.trans (hin z hz))))
      (fun z hz => norm_sq_le_of_halfNeck hr.le hL hbox hη hv hvL hsw (hin z hz))
      fun z z' h1 h2 h3 => by
        rw [setIntegral_box_comp_add (fun y => ((alphaSq (v y).1 - betaSq (v y).1) / 4 - r) ^ 2)]
        exact hE _ _ _ _ (by rw [hps]; linarith) (by linarith)
    refine ⟨hclose, fun N hN => ?_⟩
    obtain ⟨w, -, -, hwu, hwk⟩ := hdec 0 N (by simpa using hN)
    refine ⟨w, fun y hy => ?_, fun k hk hkN => by simpa using hwk k hk hkN⟩
    obtain ⟨he, hrest⟩ := hwu y (by simpa using hy)
    exact ⟨he.trans (Eventually.of_forall fun z => unitaryField_comp_add r (fun z => (v z).1)
      (fun z => (v z).2) (ps c) z), hrest⟩
  refine ⟨fun y hy => ?_, fun n t hn ht => ?_⟩
  · obtain ⟨hclose, hw⟩ := hwin (y 2) (by linarith [le_max_right D₀ 0])
    obtain ⟨w, hwu, -⟩ := hw 1 (by push_cast; linarith [le_max_left D₀ 0])
    set y' := A.symm (y - ps (y 2))
    have hy' : A y' + ps (y 2) = y := by simp [y']
    have hy2 : y' 2 = 0 := by rw [← hA y']; simp [y', hps]
    obtain ⟨he, hI, hp, hd, heq⟩ := hwu y' (by simp [hy2])
    have hc := hclose (A y') (by rw [hA, hy2, abs_zero]; linarith [le_max_left D₀ 0])
    rw [hy'] at hc
    have hfd : fderiv ℝ (fun z => W (z + ps (y 2))) (A y') = fderiv ℝ W y := by
      rw [fderiv_comp_add_right, hy']
    rw [he.fderiv_eq, hfd] at hd heq
    rw [he.eq_of_nhds] at hI hp heq
    simp only [hy'] at hI hp heq
    have hiff := (seibergWittenAt_flat_eq_zero_iff (A y') (hη _) _ _ _ _).1 heq
    exact ⟨hc.1, hc.2, hI, hp, hd, (seibergWittenAt_flat_eq_zero_iff y (hη _) _ _ _ _).2 hiff⟩
  obtain ⟨-, hw⟩ := hwin (t + 1) (by linarith [le_max_right D₀ 0,
    (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  obtain ⟨w, hwu, hwk⟩ := hw (2 * n + 1) (by push_cast; linarith [le_max_left D₀ 0])
  refine le_of_eq_of_le ?_ (hwk n hn (by omega))
  push_cast
  rw [show (2 * (n : ℝ) + 1 - 2 * n) = 1 by ring, neckEnergy, neckEnergy]
  conv_lhs => rw [show t = -1 + (t + 1) by ring, show -1 + (t + 1) + 2 = 1 + (t + 1) by ring,
    ← setIntegral_neckBox_comp_add (fun y => energyDensity W (A y))]
  refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  have h2 := (mem_neckBox.1 hy).2.2
  obtain ⟨he, -⟩ := hwu y (abs_lt.2 ⟨by push_cast; linarith [h2.1, (Nat.one_le_cast (α := ℝ)).2 hn],
    by push_cast; linarith [h2.2, (Nat.one_le_cast (α := ℝ)).2 hn]⟩)
  have hA' : A (y + Pi.single 2 (t + 1)) = A y + ps (t + 1) := map_add _ _ _
  simp only [energyDensity, he.fderiv_eq, he.eq_of_nhds, fderiv_comp_add_right, hA']

end SeibergWitten.Cylinder
