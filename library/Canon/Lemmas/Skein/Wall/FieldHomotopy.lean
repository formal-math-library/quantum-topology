/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.ConvexFraming
import Canon.Lemmas.Skein.Wall.AffineGerm
import Canon.Lemmas.Skein.Wall.AffineWindow

/-!
# Homotopies of the field of an affine germ

Along a window of a core over a wall chart `ψ`, a germ of a tangle is *affine* with the field
`α` if it is `(s, t) ↦ ψ (γ s + t • α s)` for small `t`, where `γ` is the core read in the chart.
If the first coordinate of the shadow of the core has nonzero derivative along the window, every
nowhere vanishing field with vanishing first coordinate is transverse to the core.  Two affine
germs over the same base whose fields are never opposite have wall isotopic thin bands, and so
have two affine germs whose fields are joined by a homotopy of such fields which keeps the field
vertical and upward at the wall parameter of the window.

## Main results

* `Skein.KRel.thinWallEquiv_of_affine`: two affine germs with never opposite fields have
  equivalent thin bands.
* `Skein.KRel.thinWallEquiv_of_field_homotopy`: two affine germs with homotopic fields have
  equivalent thin bands.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}
  {o : Manifold.Orientation I S} {W X : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {c c' c₀ : Fin n → ℝ × ℝ → S × ℝ} {a a' a₀ : Fin m → ℝ × ℝ → S × ℝ} {k₀ : Fin n ⊕ Fin m}

/-- **Affine germs with never opposite fields.**  Let `(c₀, a₀)` be a germ of a tangle with cores
in good position, exactly vertical at the wall, and let `s₀` be a wall parameter in a window over
a wall chart along which the first coordinate of the shadow of the core has nonzero derivative.
Two germs of tangles with the cores of `(c₀, a₀)`, equal to it off the window and affine along
the window, with fields `α` and `α'` with vanishing first coordinate, vertical and upward at
`s₀`, no convex combination of which vanishes on the window, have equivalent thin bands. -/
theorem thinWallEquiv_of_affine [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) (hW : IsWallCurve I W) (hψ : IsWallChart o W e ψ)
    (hg₀ : IsTangleGerm I (I.boundary S) c₀ a₀) (hgood : IsCoreGood o W c₀ a₀)
    {s₀ δ τ τ' : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hτ : 0 < τ) (hτ' : 0 < τ')
    (hwin : Icc (s₀ - δ) (s₀ + δ) ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hsrc : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), (core c₀ a₀ k₀ s).1 ∈ e.source)
    (htr : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), deriv (fun s' => e (core c₀ a₀ k₀ s').1 0) s ≠ 0)
    (hs₀ : (core c₀ a₀ k₀ s₀).1 ∈ W) (hex : IsExactAtWall W c₀ a₀ τ)
    (hg : IsTangleGerm I (I.boundary S) c a) (hg' : IsTangleGerm I (I.boundary S) c' a')
    (hcore : SameCores c c₀ a a₀) (hcore' : SameCores c' c₀ a' a₀)
    (hoff : EqOffArc c c₀ a a₀ k₀ (s₀ - δ) (s₀ + δ))
    (hoff' : EqOffArc c' c₀ a' a₀ k₀ (s₀ - δ) (s₀ + δ))
    {α α' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hα0 : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), α s 0 = 0)
    (hα0' : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), α' s 0 = 0)
    (haff : ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ' →
      Sum.elim c a k₀ (s, t) = ψ (Fibred.fibreInv ψ (core c₀ a₀ k₀ s) + t • α s))
    (haff' : ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ' →
      Sum.elim c' a' k₀ (s, t) = ψ (Fibred.fibreInv ψ (core c₀ a₀ k₀ s) + t • α' s))
    {κ κ' : ℝ} (hκ : 0 < κ) (hκ' : 0 < κ') (hαs₀ : α s₀ = κ • EuclideanSpace.single 2 1)
    (hαs₀' : α' s₀ = κ' • EuclideanSpace.single 2 1)
    (hconv : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • α s + r • α' s ≠ 0) :
    ThinWallEquiv o W c c' a a' := by
  have hmem : s₀ ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  have hwin' : Icc (s₀ - δ) (s₀ + δ) ⊆ coreDom (n := n) (m := m) k₀ :=
    hwin.trans interior_subset
  have h0 : e (core c₀ a₀ k₀ s₀).1 0 = 0 := (hψ.mem_wall_iff _ (hsrc s₀ hmem)).1 hs₀
  have habs : |s₀ - s₀| ≤ δ := by simpa using hδ.le
  have hexc : IsExactAtWall W c a (min τ τ') :=
    isExactAtWall_of_affine hψ hg hex hcore hδ.le hoff hwin' hsrc htr h0 hκ fun t ht => by
      rw [← hαs₀]
      exact haff s₀ t habs ht
  have hexc' : IsExactAtWall W c' a' (min τ τ') :=
    isExactAtWall_of_affine hψ hg' hex hcore' hδ.le hoff' hwin' hsrc htr h0 hκ' fun t ht => by
      rw [← hαs₀']
      exact haff' s₀ t habs ht
  refine thinWallEquiv_of_convex hE o hW hψ hg hg' (hcore.trans hcore'.symm)
    (hgood.of_sameCores_on hg₀ hcore) (by linarith) (by linarith) hwin
    (fun s hs => by rw [hcore k₀ s (hwin' hs)]; exact hsrc s hs) (hoff.trans hoff'.symm)
    (lt_min hτ hτ') hexc hexc' fun s hs v J J' hv hJ hJ' r hr => ?_
  have hsabs : |s - s₀| ≤ δ := abs_sub_le_iff_mem_Icc.2 hs
  have hJα : J = α s :=
    hJ.unique (hψ.hasDerivAt_fibreInv_of_affine hτ' fun t ht => haff s t hsabs ht)
  have hJα' : J' = α' s :=
    hJ'.unique (hψ.hasDerivAt_fibreInv_of_affine hτ' fun t ht => haff' s t hsabs ht)
  have hv0 : v 0 ≠ 0 := by
    have h1 := hψ.hasDerivAt_chart_core hg (hwin' hs)
      (by rw [hcore k₀ s (hwin' hs)]; exact hsrc s hs) hv
    rw [← h1.deriv, hcore.deriv_chart_core_eq (hwin hs)]
    exact htr s hs
  rw [hJα, hJα']
  refine linearIndependent_pair_of_apply_zero hv0 ?_ (hconv s hs r hr)
  simp [hα0 s hs, hα0' s hs]

/-- **Affine germs with homotopic fields.**  Let `(c₀, a₀)` be a germ of a tangle with cores in
good position, exactly vertical at the wall and affine along a window about a wall parameter
`s₀`, with the field `α`.  Let `F r`, `0 ≤ r ≤ 1`, be smooth fields, jointly continuous in
`(r, s)` on the window, with vanishing first coordinate, nowhere zero on the window, equal to
`α` near its two ends, and vertical and upward at `s₀`.  Two germs of tangles with the cores of
`(c₀, a₀)`, equal to it off the window and affine along the window with the fields `F 0` and
`F 1`, have equivalent thin bands: the germs which are affine with the fields `F (i / N)` of a
fine subdivision have never opposite consecutive fields. -/
theorem thinWallEquiv_of_field_homotopy [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) (hW : IsWallCurve I W) (hψ : IsWallChart o W e ψ)
    {c₁ c₂ : Fin n → ℝ × ℝ → S × ℝ} {a₁ a₂ : Fin m → ℝ × ℝ → S × ℝ}
    (hg₀ : IsTangleGerm I (I.boundary S) c₀ a₀) (hgood : IsCoreGood o W c₀ a₀)
    {s₀ δ δ₁ τ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ < δ) (hδ2 : δ < 1 / 2) (hτ : 0 < τ)
    (hwin : Icc (s₀ - δ) (s₀ + δ) ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hsrc : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), (core c₀ a₀ k₀ s).1 ∈ e.source)
    (htr : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), deriv (fun s' => e (core c₀ a₀ k₀ s').1 0) s ≠ 0)
    (hs₀ : (core c₀ a₀ k₀ s₀).1 ∈ W) (hex : IsExactAtWall W c₀ a₀ τ)
    {α : ℝ → EuclideanSpace ℝ (Fin 3)}
    (haff₀ : ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ →
      Sum.elim c₀ a₀ k₀ (s, t) = ψ (Fibred.fibreInv ψ (core c₀ a₀ k₀ s) + t • α s))
    {F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hF : ∀ r ∈ Icc (0 : ℝ) 1, ContDiff ℝ ∞ (F r))
    (hFc : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (s₀ - δ) (s₀ + δ)))
    (hF0 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s, F r s 0 = 0)
    (hFne : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), F r s ≠ 0)
    (hFend : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s, δ₁ ≤ |s - s₀| → |s - s₀| ≤ δ → F r s = α s)
    (hFs₀ : ∀ r ∈ Icc (0 : ℝ) 1, ∃ κ : ℝ, 0 < κ ∧ F r s₀ = κ • EuclideanSpace.single 2 1)
    (hg₁ : IsTangleGerm I (I.boundary S) c₁ a₁) (hg₂ : IsTangleGerm I (I.boundary S) c₂ a₂)
    (hcore₁ : SameCores c₁ c₀ a₁ a₀) (hcore₂ : SameCores c₂ c₀ a₂ a₀)
    (hoff₁ : EqOffArc c₁ c₀ a₁ a₀ k₀ (s₀ - δ) (s₀ + δ))
    (hoff₂ : EqOffArc c₂ c₀ a₂ a₀ k₀ (s₀ - δ) (s₀ + δ))
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (haff₁ : ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ₁ →
      Sum.elim c₁ a₁ k₀ (s, t) = ψ (Fibred.fibreInv ψ (core c₀ a₀ k₀ s) + t • F 0 s))
    (haff₂ : ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ₂ →
      Sum.elim c₂ a₂ k₀ (s, t) = ψ (Fibred.fibreInv ψ (core c₀ a₀ k₀ s) + t • F 1 s)) :
    ThinWallEquiv o W c₁ c₂ a₁ a₂ := by
  -- two germs affine with the fields of two times whose convex combinations do not vanish
  have mix : ∀ r ∈ Icc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1,
      (∀ s ∈ Icc (s₀ - δ) (s₀ + δ), ∀ ρ ∈ Icc (0 : ℝ) 1, (1 - ρ) • F r s + ρ • F r' s ≠ 0) →
      ∀ (d d' : Fin n → ℝ × ℝ → S × ℝ) (b b' : Fin m → ℝ × ℝ → S × ℝ) (σ σ' : ℝ), 0 < σ →
      0 < σ' → IsTangleGerm I (I.boundary S) d b → IsTangleGerm I (I.boundary S) d' b' →
      SameCores d c₀ b a₀ → SameCores d' c₀ b' a₀ →
      EqOffArc d c₀ b a₀ k₀ (s₀ - δ) (s₀ + δ) → EqOffArc d' c₀ b' a₀ k₀ (s₀ - δ) (s₀ + δ) →
      (∀ s t, |s - s₀| ≤ δ → |t| ≤ σ →
        Sum.elim d b k₀ (s, t) = ψ (Fibred.fibreInv ψ (core c₀ a₀ k₀ s) + t • F r s)) →
      (∀ s t, |s - s₀| ≤ δ → |t| ≤ σ' →
        Sum.elim d' b' k₀ (s, t) = ψ (Fibred.fibreInv ψ (core c₀ a₀ k₀ s) + t • F r' s)) →
      ThinWallEquiv o W d d' b b' := by
    intro r hr r' hr' hconv d d' b b' σ σ' hσ hσ' hd hd' hc hc' ho ho' ha ha'
    obtain ⟨κ, hκ, hκe⟩ := hFs₀ r hr
    obtain ⟨κ', hκ', hκe'⟩ := hFs₀ r' hr'
    exact thinWallEquiv_of_affine hE o hW hψ hg₀ hgood (lt_trans hδ₁ hδ) hδ2 hτ (lt_min hσ hσ')
      hwin hsrc htr hs₀ hex hd hd' hc hc' ho ho' (fun s _ => hF0 r hr s)
      (fun s _ => hF0 r' hr' s)
      (fun s t hs ht => ha s t hs (ht.trans (min_le_left _ _)))
      (fun s t hs ht => ha' s t hs (ht.trans (min_le_right _ _))) hκ hκ' hκe hκe' hconv
  -- a fine subdivision of the homotopy
  obtain ⟨N, hN, hsub⟩ := exists_nat_forall_convex_ne_zero isCompact_Icc hFc hFne
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hmemI : ∀ i : ℕ, i ≤ N → ((i : ℝ) / N) ∈ Icc (0 : ℝ) 1 := fun i hi =>
    ⟨by positivity, by rw [div_le_one hNpos]; exact_mod_cast hi⟩
  have key : ∀ i : ℕ, i ≤ N → ∀ (d : Fin n → ℝ × ℝ → S × ℝ) (b : Fin m → ℝ × ℝ → S × ℝ)
      (σ : ℝ), 0 < σ → IsTangleGerm I (I.boundary S) d b → SameCores d c₀ b a₀ →
      EqOffArc d c₀ b a₀ k₀ (s₀ - δ) (s₀ + δ) →
      (∀ s t, |s - s₀| ≤ δ → |t| ≤ σ →
        Sum.elim d b k₀ (s, t) = ψ (Fibred.fibreInv ψ (core c₀ a₀ k₀ s) + t • F (i / N) s)) →
      ThinWallEquiv o W c₁ d a₁ b := by
    intro i
    induction i with
    | zero =>
      intro _ d b σ hσ hd hc ho ha
      have h00 : ((0 : ℕ) : ℝ) / N = 0 := by simp
      rw [h00] at ha
      have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      refine mix 0 hz 0 hz (fun s hs ρ _ => ?_) c₁ d a₁ b τ₁ σ hτ₁ hσ hg₁ hd hcore₁ hc hoff₁ ho
        haff₁ ha
      have : (1 - ρ) • F 0 s + ρ • F 0 s = F 0 s := by
        rw [← add_smul, sub_add_cancel, one_smul]
      rw [this]
      exact hFne 0 hz s hs
    | succ i ih =>
      intro hi d b σ hσ hd hc ho ha
      have hi' : i ≤ N := (Nat.le_succ i).trans hi
      have hr := hmemI i hi'
      obtain ⟨d', b', σ', hσ', hd', hc', ho', ha'⟩ := exists_affine_germ_of_field hψ hg₀ hδ₁ hδ
        hδ2 hτ hwin hsrc htr haff₀ (hF _ hr) (hF0 _ hr) (hFne _ hr) (hFend _ hr)
      refine (ih hi' d' b' σ' hσ' hd' hc' ho' ha').trans hd' ?_
      have hcast : ((i + 1 : ℕ) : ℝ) / N = ((i : ℝ) + 1) / N := by push_cast; rfl
      rw [hcast] at ha
      have hr' : ((i : ℝ) + 1) / N ∈ Icc (0 : ℝ) 1 := hcast ▸ hmemI (i + 1) hi
      exact mix _ hr _ hr' (fun s hs ρ hρ => hsub i hi s hs ρ hρ) d' d b' b σ' σ hσ' hσ hd' hd
        hc' hc ho' ho ha' ha
  refine key N le_rfl c₂ a₂ τ₂ hτ₂ hg₂ hcore₂ hoff₂ ?_
  rw [div_self hNpos.ne']
  exact haff₂

end Skein.KRel
