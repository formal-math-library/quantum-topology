/-
The monopoles of a large perturbation and the orbit sets.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Multiplicities
import Canon.Lemmas.SeibergWitten.VortexLine.OrbitVortex
import Canon.Lemmas.SeibergWitten.VortexLine.RealPart
import Canon.Lemmas.SeibergWitten.VortexLine.Uniqueness
import Canon.Lemmas.SeibergWitten.VortexLine.ZeroModeDecay
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionVacuum

/-!
# The generators

For a large perturbation along the Reeb field of a contact form the monopoles of bounded energy
correspond to the orbit sets of bounded action in the class of the spin-c structure.

## Main results

* `SeibergWitten.VortexLine.exists_vortexModel`: the model of an orbit set.
* `SeibergWitten.VortexLine.exists_generators`: the correspondence.
-/

open Complex Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.PlaneVortex SeibergWitten.LargeField SeibergWitten.SpinorFlow
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u X : (y : Y) → TangentSpace (𝓡 3) y} {v b l W : Y → Fin 3 → ℝ} {κ E L : ℝ} {g : ℕ → ℂ → ℝ}
  {ι : Type*} [Fintype ι] {T : ι → LinearTube e} {m : ι → ℕ} {k : Y → ℍ[ℝ]}
  [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The model of an orbit set**: for a large perturbation there is one solution near its vortices,
and it is nondegenerate. -/
theorem exists_vortexModel (hκ : 0 < κ) (hg : ∀ d, IsRadialVortex κ d (g d))
    (hv : IsStableField he v) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hb0 : ∀ y, FrameHodge.codifferential he (fun k x => b x k) y = 0)
    (hT : ∀ i, (T i).IsAdapted he u v b) (hL : IsFlatBelow v L T)
    (hm : ∀ i, (T i).shear ≠ 0 → m i ≤ 1) {x : MonopoleFloer.Field Y}
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ k) (hk1 : ∀ y, Quaternion.normSq (k y) = 1)
    (hX0 : ∀ y, X y ≠ 0)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, X y⟩ : TangentBundle (𝓡 3) Y))
    (hkX : ∀ y, imQ (direction he X y) = star (k y) * imQ (direction he u y) * k y)
    (hXT : ∀ i (p : ℝ × ℂ), ‖p.2‖ < (T i).radius → direction he X (T i p) = ![-1, 0, 0])
    (hx : LargeField.IsVacuum he X v (⋃ i, (T i).orbit) x)
    (hxT : ∀ i (p : ℝ × ℂ), p.2 ≠ 0 → ‖p.2‖ < (T i).radius →
      x.2 (T i p) = orbitSpinor ((p.2 / ‖p.2‖) ^ m i)) :
    ∃ D : VortexModel he u v T κ g m,
      (∃ C ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∃ w, IsApproximate T κ (fun i => realConnection (g (m i)))
          (fun i z => z ^ m i * Real.exp (g (m i) z)) D.vacuum D.correction C ρ w ∧
        gradient he D.field (perturbation v b (2 * κ * ρ ^ 2)) w = 0 ∧
        ∀ hn hs, Function.Bijective
          (sliceOperator (he := he) (u := D.field) (x := w) hn isSmoothMap_zero hs)) ∧
      ∃ δ ρ₀ : ℝ, 0 < δ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ w w',
        IsNear T κ (fun i => realConnection (g (m i)))
          (fun i z => z ^ m i * Real.exp (g (m i) z)) D.vacuum δ ρ w →
        IsNear T κ (fun i => realConnection (g (m i)))
          (fun i z => z ^ m i * Real.exp (g (m i) z)) D.vacuum δ ρ w' →
        gradient he D.field (perturbation v b (2 * κ * ρ ^ 2)) w = 0 →
        gradient he D.field (perturbation v b (2 * κ * ρ ^ 2)) w' = 0 →
        ∃ γ ∈ gaugeGroup Y, gaugeField he D.field γ w = w' := by
  have h0 (i : ι) : m i ≤ 1 ∨ ∃ ν : ℝ, ∀ t, (T i).rotation t = ν ∧ (T i).shear t = 0 := by
    obtain h | ⟨k, c, hc, h, h'⟩ := hL.normalForm i
    · exact .inr h
    · refine .inl (hm i fun h0 => ?_)
      have h2 := (h' 0).2
      rw [h0] at h2
      exact mul_ne_zero (ofReal_ne_zero.2 hc.ne') (exp_ne_zero _) h2.symm
  have hf (i : ι) := isFramed_pow hκ (hg (m i)).contDiff (hg (m i)).isVortex
  choose A Z hAZ μ B N hBN using fun i => (T i).exists_isModeFlow hκ (hg (m i)).contDiff
    (hg (m i)).isVortex (hg (m i)).eq_of_norm_eq (hL.isNondegenerate i) (h0 i)
  have hμ (i : ι) (j : Fin (m i)) := (hf i).isDecaying_of_mem_zeroModes hκ (μ i j).2
  have hXa (i : ι) : (T i).IsAdapted he X v b :=
    ⟨hXT i, (hT i).field_eq, (hT i).perturbation_eq⟩
  have hXs := contMDiff_direction he X hX hX0
  let D : VortexModel he u v T κ g m :=
    { turn := k
      field := X
      correction := fun i => Z i 1
      vacuum := x
      contMDiff_turn := hk
      normSq_turn := hk1
      contMDiff_field := hX
      field_ne_zero := hX0
      imQ_direction := hkX
      isVortexSet :=
        { isAdapted := fun i => ⟨hXT i, (hT i).field_eq, fun _ _ => rfl⟩
          contDiff := fun i => (hg (m i)).contDiff
          eq_of_norm_eq := fun i => (hg (m i)).eq_of_norm_eq
          isVortex := fun i => (hg (m i)).isVortex
          isCorrection := fun i => (hAZ i).isCorrection (hg (m i)).isVortex hκ.le
          le_one_or := fun i => (h0 i).imp_right fun ⟨ν, h⟩ =>
            ⟨funext fun t => (h t).2, ν, fun t => (h t).1⟩
          isVacuum := hx
          eq_orbitSpinor := hxT } }
  refine ⟨D, ?_, ?_⟩
  · obtain ⟨C, ρ₀, h⟩ := exists_gradient_eq_zero hXa hL.disjoint hκ hf hAZ μ hμ
      (fun i => ⟨B i, N i, hBN i⟩) hX hX0 hXs hv hb hb0 hx hxT
    refine ⟨C, ρ₀, fun ρ hρ => ?_⟩
    obtain ⟨w, hw, h1, h2⟩ := h ρ hρ
    exact ⟨w, hw, h1, fun _ _ => h2⟩
  · exact exists_gaugeField_eq hXa hL.disjoint hκ hf hAZ μ hμ
      (fun i => ⟨B i, N i, hBN i⟩) hX hX0 hXs hv hb hb0 hx hxT

/-- **The generators**: for a large perturbation the monopoles of energy at most `E` correspond to
the orbit sets of action less than `E` in the class of the spin-c structure. They are nondegenerate,
near vortices along their orbits, and their energy tends to the action. -/
theorem exists_generators (hκ : 0 < κ) (hg : ∀ d, IsRadialVortex κ d (g d))
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (hu0 : ∀ y, u y ≠ 0) (hv : IsStableField he v) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hb0 : ∀ y, FrameHodge.codifferential he (fun k x => b x k) y = 0)
    (hq : ∀ r, IsTame he u (perturbation v b r))
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l) (hlv : ∀ y, l y ⬝ᵥ v y = 1)
    (hcurl : ∀ y k, frameCurl he (fun i y => l y i) k y = v y k)
    (hW : ∀ U : Set Y, IsOpen U → ∀ x, LargeField.IsVacuum he u v Uᶜ x → ∀ y ∈ U,
      starCurvature he u x.1 y = W y)
    (hT : ∀ i, (T i).IsAdapted he u v b) (hL : IsFlatBelow v L T) (hE : E < L)
    (hE' : ∀ m : ι → ℕ, ∑ i, m i * (T i).period ≠ E) :
    ∃ (r : ℝ) (h0 : 0 < r) (hr : ∀ i, r ≤ (T i).radius)
      (D : ∀ m, IsOrbitMultiplicity he u v T E m →
        VortexModel he u v (fun i => (T i).shrink h0 (hr i)) κ g m) (C : (ι → ℕ) → ℝ) (δ : ℝ)
      (w : (ι → ℕ) → ℝ → MonopoleFloer.Field Y), 0 < δ ∧
      (∀ m (hm : IsOrbitMultiplicity he u v T E m), (∀ᶠ ρ in atTop,
          FurtherProofs.MonopoleKnot.IsMonopole he u (perturbation v b (2 * κ * ρ ^ 2)) (w m ρ) ∧
          MonopoleFloer.IsNondegenerate he u (perturbation v b (2 * κ * ρ ^ 2))
            (blowUp e (w m ρ)) ∧
          IsApproximate (fun i => (T i).shrink h0 (hr i)) κ (fun i => realConnection (g (m i)))
            (fun i z => z ^ m i * Real.exp (g (m i) z)) (D m hm).vacuum (D m hm).correction (C m) ρ
            (conjugateField he u (D m hm).turn (w m ρ))) ∧
        Tendsto (fun ρ => energy he u l W (w m ρ)) atTop (𝓝 (∑ i, m i * (T i).period))) ∧
      ∀ᶠ ρ in atTop, ∀ x,
        FurtherProofs.MonopoleKnot.IsMonopole he u (perturbation v b (2 * κ * ρ ^ 2)) x →
        energy he u l W x ≤ E →
        (∃! m, IsOrbitMultiplicity he u v T E m ∧
          ∃ γ ∈ gaugeGroup Y, gaugeField he u γ (w m ρ) = x) ∧
        ∀ m, IsOrbitMultiplicity he u v T E m →
          HasVortexNorm (fun i => (T i).shrink h0 (hr i)) g m δ ρ
            ((√(2 * κ * ρ ^ 2))⁻¹ • alphaPath he u v (fun _ => x) 0) →
          ∃ γ ∈ gaugeGroup Y, gaugeField he u γ (w m ρ) = x := by
  set S := {m : ι → ℕ // IsOrbitMultiplicity he u v T E m} with hS
  have hSf : Finite S := ((finite_setOf_sum_le (fun i => (T i).period_pos) E).subset
    fun m (hm : IsOrbitMultiplicity he u v T E m) => hm.sum_lt.le).to_subtype
  -- the vacua and a common radius
  have h1 (m : S) := m.2.exists_isOrbitSection.choose_spec.exists_vacuum hL.disjoint hu0 hu hT
    hv.codifferential_eq_zero
  choose k X x r₁ hk hk1 hX0 hX hkX hr₁ hXT hx hxT using h1
  obtain ⟨r₂, hr₂, hr₂'⟩ := Pi.exists_forall_pos_add_lt hr₁
  obtain ⟨r₃, hr₃, hr₃'⟩ := Pi.exists_forall_pos_add_lt fun i => (T i).radius_pos
  simp only [zero_add] at hr₂' hr₃'
  have h0 : 0 < min r₂ r₃ := lt_min hr₂ hr₃
  have hr (i : ι) : min r₂ r₃ ≤ (T i).radius := (min_le_right _ _).trans (hr₃' i).le
  set T' : ι → LinearTube e := fun i => (T i).shrink h0 (hr i) with hT'
  have hTa (i : ι) : (T' i).IsAdapted he u v b := (hT i).shrink h0 (hr i)
  have hTL : IsFlatBelow v L T' := hL.shrink h0 hr
  -- the models
  have h2 (m : ι → ℕ) (hm : IsOrbitMultiplicity he u v T E m) :=
    exists_vortexModel (T := T') hκ hg hv hb hb0 hTa hTL hm.le_one (hk ⟨m, hm⟩) (hk1 ⟨m, hm⟩)
      (hX0 ⟨m, hm⟩) (hX ⟨m, hm⟩) (hkX ⟨m, hm⟩)
      (fun i p hp => hXT ⟨m, hm⟩ i p (lt_of_lt_of_le hp ((min_le_left _ _).trans (hr₂' _).le)))
      (hx ⟨m, hm⟩) fun i p hp0 hp =>
        hxT ⟨m, hm⟩ i p hp0 (lt_of_lt_of_le hp ((min_le_left _ _).trans (hr₂' _).le))
  choose D hDC hDδ using h2
  choose! C ρ' hC using hDC
  choose δ₀ ρ₀ hδ₀ hD using hDδ
  -- their monopoles
  have hA (m : ι → ℕ) (hm : IsOrbitMultiplicity he u v T E m) :=
    (D m hm).exists_isMonopole hκ hTL.disjoint hu0 hu hq (hC m hm)
  choose ρ₃ hA using hA
  choose! w hw using hA
  have hN (m : ι → ℕ) (hm : IsOrbitMultiplicity he u v T E m) (ε : ℝ) (hε : 0 < ε) :=
    (D m hm).exists_forall_isNear hκ hg hu hu0 hv hb hl hlv hW hTa hTL.disjoint (C m) hε
  choose ρ₄ hN using hN
  -- monopoles with the length of the vortices
  have hB (m : ι → ℕ) (hm : IsOrbitMultiplicity he u v T E m) :=
    (D m hm).exists_gaugeField_eq hκ hg hu hu0 hv hb hq hl hlv hcurl hW hTa hTL hE (hδ₀ m hm)
      (hD m hm)
  choose δ₁ ρ₁ hδ₁ hB using hB
  obtain ⟨δ, hδ, hδ'⟩ := Pi.exists_forall_pos_add_lt fun m : S => hδ₁ m.1 m.2
  simp only [zero_add] at hδ'
  obtain ⟨N, hNm⟩ := (finite_range fun p : S × ι => p.1.1 p.2).bddAbove
  obtain ⟨δ₂, ρ₂, hδ₂, h2⟩ := exists_eq_of_hasVortexNorm T' hg N
  obtain ⟨ρ₅, h4⟩ := exists_isOrbitMultiplicity (T := T') hκ hg hu hu0 hv hb hl hlv hcurl hW hTa hTL
    hE hE' (lt_min hδ hδ₂)
  refine ⟨_, h0, hr, D, C, δ, w, hδ, fun m hm => ⟨?_, ?_⟩, ?_⟩
  · filter_upwards [eventually_ge_atTop (ρ₃ m hm)] with ρ hρ using hw m hm ρ hρ
  · refine Metric.tendsto_atTop'.2 fun ε hε => ⟨max (ρ₃ m hm) (ρ₄ m hm (ε / 2) (half_pos hε)),
      fun ρ hρ => ?_⟩
    obtain ⟨hρ3, hρ4⟩ := max_lt_iff.1 hρ
    obtain ⟨h5, -, h6⟩ := hw m hm ρ hρ3.le
    exact (hN m hm _ (half_pos hε) ρ hρ4.le _ h5 h6).2.2.trans_lt (half_lt_self hε)
  -- all monopoles of bounded energy
  have hev : ∀ᶠ ρ in atTop, ∀ m : S, max (ρ₁ m.1 m.2) (max (ρ₃ m.1 m.2)
      (ρ₄ m.1 m.2 (min (δ₀ m.1 m.2) δ₂) (lt_min (hδ₀ m.1 m.2) hδ₂))) ≤ ρ :=
    eventually_all.2 fun m => eventually_ge_atTop _
  filter_upwards [hev, eventually_ge_atTop (max 0 (max ρ₂ ρ₅))] with ρ hρm hρ x hx hxE
  simp only [max_le_iff] at hρ hρm
  obtain ⟨hρ0, hρ2, hρ5⟩ := hρ
  have h5 (m : ι → ℕ) (hm : IsOrbitMultiplicity he u v T E m)
      (hmx : HasVortexNorm T' g m δ ρ
        ((√(2 * κ * ρ ^ 2))⁻¹ • alphaPath he u v (fun _ => x) 0)) :
      ∃ γ ∈ gaugeGroup Y, gaugeField he u γ (w m ρ) = x := by
    obtain ⟨h1, h3, h4⟩ := hρm ⟨m, hm⟩
    obtain ⟨h6, -, h7⟩ := hw m hm ρ h3
    exact hB m hm ρ h1 x _ hx hxE (hmx.mono (hδ' ⟨m, hm⟩).le) h6
      ((hN m hm _ _ ρ h4 _ h6 h7).1.mono hρ0 (min_le_left _ _))
  refine ⟨?_, h5⟩
  obtain ⟨m, hm, hmx⟩ := h4 ρ hρ5 x hx hxE
  rw [isOrbitMultiplicity_shrink_iff] at hm
  refine ⟨m, ⟨hm, h5 m hm (hmx.mono (min_le_left _ _))⟩, fun m' hm' => ?_⟩
  obtain ⟨hm', γ, hγ, rfl⟩ := hm'
  obtain ⟨-, h3, h4⟩ := hρm ⟨m', hm'⟩
  obtain ⟨h6, -, h7⟩ := hw m' hm' ρ h3
  refine h2 ρ hρ2 _ m' m (fun i => ⟨hNm ⟨(⟨m', hm'⟩, i), rfl⟩, hNm ⟨(⟨m, hm⟩, i), rfl⟩⟩)
    (((hN m' hm' _ _ ρ h4 _ h6 h7).2.1.mono (min_le_right _ _)).congr fun y => ?_)
    (hmx.mono (min_le_right _ _))
  rw [Pi.smul_apply, Pi.smul_apply, norm_smul, norm_smul, alphaPath_gaugeField,
    norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) (hγ.2 y)]

end SeibergWitten.VortexLine
