/-
The flux of the curvature of the start lines of a rigid surface.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscFlux
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedVacuum
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MotionEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StartSequence

/-!
# The flux of the start lines

A rigid surface has a moving field that follows its disc, and for large multiples of this field
there are solutions near the surface. We compare the fluxes of their curvatures through the velocity
of the one-forms of the field with those of the vacua. They differ by at most a small multiple of
one plus the energy.

## Main result

* `SeibergWitten.HeegaardPlug.holds_abs_flux_le`
-/

open Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.MovingPath
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
  {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  {w δ₀ : ℝ} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **The flux of the lines near a rigid surface**, compared with that of the vacua, is small. -/
theorem holds_abs_flux_le (hD : IsPlugDiagram a b c T) (hF : IsThinning F) (ht : (F 0).HasTime)
    (hpos : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x)
    (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    (hw : 0 < w) (hA : IsAligning F w A P ν ε δ δ₀) {d : M → Fin 3 → ℝ}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    {x y : SymmetricProductSpace S g}
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hf : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x y f)
    (hf' : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) f) {ε₀ : ℝ}
    (hfine : (F 0).IsFine ε₀) {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ)
    (K : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ) {e : ℝ} (he : 0 < e) :
    HoldsForFineFields F w A P ν ε δ fun {_ l H _ _} η N =>
      ∀ (u : (y : M) → TangentSpace (𝓡 3) y) (G₁ G₂ : ExactField o) (k m i : ℕ) (δ₁ η₁ : ℝ)
        (σ₀ : Option ℂ) (R : N.RigidSurface (K l H.stretch H.radius) κ ℓ C η
          (fun ζ => stripForm f (ζ.re, ζ.im)) u G₁ G₂ x k m i δ₁ η₁ σ₀),
        direction N.isFrame u = d → m < T → ∀ x₁ x₂ z, R.AreLines y ε₀ x₁ x₂ z → ∀ E ≥ 0,
        (∀ᶠ r in atTop, ∀ t₀ t₁, t₀ ≤ t₁ →
          ∫ t in t₀..t₁, fieldNorm N.frame 0 (timeDeriv 1 (z r) t) ^ 2 ≤ E * r) →
        ∀ᶠ r in atTop, ∀ (W : ℝ → M → Fin 3 → ℝ) (τ : ℝ → M → Fin 3 → Fin 3 → ℝ),
          (∀ t, IsVacuumData N.isFrame u (stoppedField R.field G₁ G₂ (Real.log r ^ 2) t) (W t)
            (τ t)) →
          |∫ t, ∫ y, deriv (stoppedForm N.frame R.field G₁ G₂ (Real.log r ^ 2) · y) t ⬝ᵥ
            (starCurvature N.isFrame u (z r t).1 y - W t y) ∂frameVolume N.frame| ≤
              e * (1 + E) := by
  obtain ⟨δ₂, ⟨ℓ₁, hℓ₁, hcur⟩, hδ₂⟩ := ((eventually_exists_holds_isPageCurrent hD hF hshort hA hd
    hd1 hx hy hf hw hf').and (Ioo_mem_nhdsGT hA.pos)).exists
  have hℓ' : min ℓ₁ (1 / 8) ∈ Ioo (0 : ℝ) (1 / 4) :=
    ⟨lt_min hℓ₁ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hflux : HoldsForFineFields F w A P ν ε δ fun {n l H μ B} η N => 0 < μ ∧ H.radius 0 < B ∧
      Disjoint (A n) ((F n).inner (ε n)) ∧
      ∀ (u₀ : ℂ → SymmetricProductSpace S g) (G : ℝ → ExactField o)
        (ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) (W : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ) (ℓ'' : ℝ),
        N.IsGuided (K l H.stretch H.radius) κ ℓ'' η u₀ G ξ W →
        let X s x := deriv (fun s => formField N.frame (G s).form x) s
        IsSmoothFunctionFamily X →
        (∀ s x, ‖X s x‖ ≤ K l H.stretch H.radius * μ * Real.exp (-κ * |s|)) →
        ∀ (O : Set M) (Y : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) (Λ : PathForm M →ₗ[ℝ] ℝ),
          IsPositiveCurrent N.frame (fun s => (G s).field) Λ →
          N.IsPageCurrent δ₂ (min ℓ₁ (1 / 8)) O Y Λ → ∀ E ≥ 0,
          (∀ (C : ℝ) (X : ℝ → M → Fin 3 → ℝ), 0 ≤ C → PathForm.IsTest (X, 0) →
            (∀ s x, X s x ≠ 0 → (G s).field x ⬝ᵥ (G s).field x ∈ Icc (1 / 4) 4) →
            (∀ s x, X s x ⬝ᵥ X s x ≤ C * (X s x ⬝ᵥ (G s).field x)) → -(C * E) ≤ Λ (X, 0)) →
          ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ t, χ t ∈ Icc 0 1) →
            |Λ (fun s x => χ s • X s x, 0)| ≤ e / 2000 * (1 + E) := by
    refine .of_isFlat ⟨0, 3, 1, one_pos, fun _ l H a₀ a₁ b₁ _ hl _ _ _ => ?_⟩
    filter_upwards [hA.tendsto_right.eventually_le_const hδ₂.1,
      hA.tendsto.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num),
      hA.eventually_disjoint_inner hF hD hshort
        (hA.eventually_isProductAt.mono fun n h q hq hq2 => (h q hq hq2).1)] with n h2 h3 hdis
    refine .of_forall fun α H' _ _ => ?_
    filter_upwards [eventually_ge_atTop (H'.radius (l + 1) + 1), eventually_gt_atTop (H'.radius 0)]
      with B hB hB0
    have h4 (j : Fin g ⊕ Fin g) (z : ℂ) (t : ℝ) (hz : |z.im| < δ₂)
        (ht : t ∈ Ioo (-min ℓ₁ (1 / 8)) 0) :
        (P j z, 3 / 2 - zeroSign j * (1 / 2 - ε n + t)) ∈ (F n).page.source := by
      have h4 := hA.pos_left n
      refine PlugField.mem_page_source_of_mem_Ioo (fun h => hA.notMem j z (hz.trans hδ₂.2)
        ⟨0, by simp, h.symm⟩) ?_
      rcases j with j | j <;> constructor <;> simp only [zeroSign, Sum.elim_inl, Sum.elim_inr] <;>
        linarith [ht.1, ht.2, hℓ'.2]
    obtain ⟨η₁, hη₁, h5⟩ := AlignedField.exists_abs_apply_le_mul (F := F n) (A := A n) (H := H') hw
      (by linarith) ⟨hA.pos_right n, h2⟩ (fun j => (hA.isSqueeze j).mono hδ₂.2.le) hB hℓ'.1 hκ
        (show 0 < e / 2000 by positivity) h4 (K l H'.stretch H'.radius)
    filter_upwards [Ioc_mem_nhdsGT hη₁] with η hη
    filter_upwards [h5 η hη, self_mem_nhdsWithin] with μ hμ hμ0 N _
    exact ⟨hμ0, hB0, hdis, fun _ G _ _ _ h => hμ N _ G _ _ _ h (fun s => (G s).field)
      (fun s => (G s).contMDiff.continuous) fun s _ => subset_closedConvexHull (mem_range_self s)⟩
  refine ((((hflux.and (holds_isNearLabel hD hF hshort hA hd hd1 hx hy hf hfine hκ hℓ C)).and
    (hcur hfine hκ hℓ C)).and (hA.holds_lintegral_norm_sq_deriv_le hw hκ hℓ C
      (e := .ofReal (e / 24)) (by simpa))).and
    (hF.exists_eventually_integral_energyDensity_le hD hw hA ht hpos hshort)).mono
      fun {n l H μ B} η N _ ⟨⟨⟨⟨⟨hμ, hB, hdis, hflux⟩, hlab⟩, hcur⟩, hmot⟩, hen⟩ => ?_
  intro u G₁ G₂ k m i δ₁ η₁ σ₀ R hu hm x₁ x₂ z hz E hE hzE
  have hfr : G₁.frame = N.frame := (R.isMovingField.frame_eq 0).symm.trans (R.isGuided.frame_eq 0)
  have hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame u) := hu ▸ hd
  have hdir1 (x : M) : direction N.isFrame u x ⬝ᵥ direction N.isFrame u x = 1 := by rw [hu, hd1]
  have hfA (x : M) (hx : x ∉ A n) : (F n).field x ⬝ᵥ (F n).field x = 1 ∧
      ∀ s, (R.field s).field x = (F n).field x := by
    obtain ⟨h1, h2⟩ := N.field_eq_of_notMem (hA.isClosed n) hB hx
    exact ⟨h2, fun s => ((R.isGuided.eventually_field_eq_of_notMem hμ hx).self_of_nhds s).trans h1⟩
  by_contra hcon
  obtain ⟨r, hr, hr1⟩ := exists_seq_forall_of_frequently ((not_eventually.1 hcon).and_eventually
    (hzE.and hz.eventually_isMovingLine))
  simp only [not_forall, not_le, exists_prop] at hr1
  choose hbad hrE hrz using hr1
  choose W τ hW hbad using hbad
  have hflow (j : ℕ) : IsFlowOn N.isFrame u (fun t _ =>
      (r j • stoppedField R.field G₁ G₂ (Real.log (r j) ^ 2) t, 0)) univ (z (r j)) :=
    ⟨(hrz j).2.smooth, fun t _ => (hrz j).2.flow t⟩
  -- the sequence of paths over the plug
  have hdF := ExactField.direction_eq (G := (F n).toExactField) hd1
  choose σ hσ using fun j => LargeField.exists_isWindingForm (he := (F n).isFrame)
    (u := fun x => (F n).vector (d x) x) (v := (F n).field) (hdF.symm ▸ hd)
      (fun y => by rw [hdF, hd1]) (F n).contMDiff (z := scaledPath (r j) (z (r j)))
        ⟨(hflow j).1.1, ((√(r j))⁻¹ • ContinuousLinearMap.id ℝ _).contMDiff.comp (hflow j).1.2⟩
  obtain ⟨Q, hQF, hQd, rfl, hQz⟩ : ∃ Q : PathSequence o, (∀ j, Q.field j = (F n).toExactField) ∧
      Q.direction = d ∧ Q.strength = r ∧ ∀ j, Q.path j = scaledPath (r j) (z (r j)) :=
    ⟨⟨fun _ => (F n).toExactField, d, r, _, σ, hd, hd1, hr, hσ⟩, fun _ => rfl, rfl, rfl,
      fun _ => rfl⟩
  obtain ⟨R₀, hR₀⟩ := hlab _ u G₁ G₂ k m i δ₁ η₁ σ₀ R hu x₁ x₂ z hz Q hQF hQd hQz
  have hin : ∀ᶠ j in atTop, ∀ S, LargeField.IsPathOn (Q.field j).isFrame
      (fun y => (Q.field j).vector (Q.direction y) y) (Q.field j).field 0 (Q.strength j) E S
        ((F n).inner (ε n)) (Q.path j) := by
    filter_upwards [hr.eventually (hz.eventually_isPathOn hdir hdir1 (hA.isClosed n)
      ((hA.handles_subset n).trans interior_subset) hμ hB hzE), hr.eventually_ge_atTop 0]
      with j hj hj0 S
    rw [hQz, hQd, hQF]
    exact hu ▸ (hj (max S 1)).mono hj0 le_rfl hdis.subset_compl_left (le_max_left S 1) (by simp)
  obtain ⟨D, hD⟩ := hen R.isGuided R.isMovingField hdir hdir1 hQF hin ((hF.isFine_iff n).2 hfine)
    hx hy hR₀ (z := fun j => z (Q.strength j)) (s := 0) (fun _ => sq_nonneg _)
      (fun j t => by simp [hQz]) hflow hrE
  have hL := R.isMovingField.isLargeSequence_of_frame_eq hfr hr hflow hD
  choose τ' hτ' using fun j => exists_isZeroForm hdir hdir1
    ((hL.smooth j).const_smul (Q.strength j)) (hflow j).1
  -- the limit current
  obtain ⟨ψ, hψ, h4⟩ := hcur _ u G₁ G₂ k m i δ₁ η₁ σ₀ R hu hm x₁ x₂ z hz E hzE Q hQF hQd hQz
  obtain ⟨U, hU1⟩ := Ultrafilter.exists_le (map ψ atTop)
  have hU : (U : Filter ℕ) ≤ atTop := hU1.trans hψ.tendsto_atTop
  obtain ⟨Λ, hΛ, hΛ'⟩ := hL.exists_isPositiveCurrent hdir hdir1 hτ' U hU
  have hform : ∀ᶠ j in (U : Filter ℕ), ∀ p : ℝ × M, p.2 ∉ A n → τ' j p = Q.form j p := by
    filter_upwards [hU (hr.eventually_gt_atTop 0)] with j hj p hp
    have h6 := Q.isWindingForm j
    rw [hQz, hQF, hQd] at h6
    refine IsSameOn.eq_of_isZeroForm (v := (F n).field) (U := (A n)ᶜ) ⟨(hA.isClosed n).isOpen_compl,
      fun x hx k => N.frame_eq x hx k, fun x _ => ?_, fun _ _ => rfl⟩ hdir hdir1 (F n).contMDiff
        (fun x hx => (hfA x hx).1) (fun t x hx => R.isMovingField.stoppedField_mem
          (convex_singleton _) isClosed_singleton (hfA x hx).2 (sq_nonneg _) t) hj (hτ' j) h6 hp
    rw [hu, hdF]
  obtain ⟨O, Y, hY⟩ := h4 U hU1 hform hΛ _ ⟨hℓ'.1, min_le_left _ _⟩
  have hX : IsSmoothFunctionFamily fun s => formField N.frame (R.field s).form :=
    hfr ▸ R.isMovingField.contMDiff_form
  have hΛδ := hflux _ _ _ _ _ R.isGuided hX.deriv R.norm_deriv_le O Y Λ hΛ' hY (100 * E)
    (by positivity) fun C X hC hX h6 h7 => hL.neg_le_apply hdir hdir1 hτ' hU hΛ hC
      (fun R => .of_forall fun j => setIntegral_velocity_le N.isFrame (hflow j).1 (hrE j) _ _)
        hX h6 h7
  -- the flux
  have h8 : 4 * π * (e / 2000 * (1 + 100 * E)) + 12 * (e / 24) < e * (1 + E) := by
    nlinarith [Real.pi_lt_four, mul_nonneg he.le hE]
  have h9 : (fun s => (R.field s).field) = fun s =>
      AffineMap.lineMap G₂.field (R.field s).field (1 : ℝ) :=
    funext fun _ => (AffineMap.lineMap_apply_one _ _).symm
  rw [h9] at hL hΛ
  obtain ⟨j, hj⟩ := (R.isGuided.eventually_abs_integral_vacuum_le R.isMovingField hκ R.norm_deriv_le
    hdir hdir1 (m := fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) tendsto_const_nhds
    (fun _ _ => (AffineMap.lineMap_apply_one _ _).symm) hL hrE hD hτ' hU hΛ hW hΛδ (by positivity)
    (hmot _ _ _ _ _ _ _ _ _ _ _ _ R) h8).exists
  rw [one_mul] at hj
  exact (hbad j).not_ge hj

end SeibergWitten.HeegaardPlug
