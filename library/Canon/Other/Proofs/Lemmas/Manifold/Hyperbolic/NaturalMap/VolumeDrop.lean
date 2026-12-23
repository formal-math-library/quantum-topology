import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.CouplingAtoms
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.CouplingExists
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.CoverVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.CuspEnd
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.CuspLimit
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.CuspLimitParabolic
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.CuspLimitTrivial
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.CuspRetraction
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.FiniteCovolumeGroup
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.HolonomyOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.ImageMeasure
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.NaturalMapJacobian
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.OrientationSubgroup

/-!
# A lift with a kernel lowers the volume

The natural map of the homomorphism of a lift with a kernel has Jacobian less than one, and it
covers the target up to parts of arbitrarily small measure over the omitted points and high in the
cusps outside them. So the target has less volume than the source.

## Main results

* `Canon.CuspCover.measure_lt_of_lift`
-/

noncomputable section

open MeasureTheory Set Topology Filter
open scoped MatrixGroups ENNReal

namespace Canon

open UpperHalfSpace3


variable {ι : Type*} {Γ Δ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

namespace CuspCover

/-- A translation at a cusp shifts the base in its frame and keeps the height. -/
theorem base_height_translation (C : CuspCover Γ ι) (i : ι) (m n : ℤ) (x : UpperHalfSpace3) :
    ((C.frame i)⁻¹ • (C.translation i m n).1 x).base =
        ((C.frame i)⁻¹ • x).base + (m * C.first i + n * C.second i) ∧
      ((C.frame i)⁻¹ • (C.translation i m n).1 x).height = ((C.frame i)⁻¹ • x).height := by
  show ((C.frame i)⁻¹ • C.translation i m n • x).base = _ ∧ _
  rw [C.inv_smul_translation_smul]
  exact ⟨translationMatrix_smul_base _ _, C.height_translation_smul i m n x⟩

/-- Each cusp has retractions into arbitrarily small sets for the map given by barycentres; for a
cusp that is not filled the lift of the inclusion is fixed by them high up. -/
theorem exists_collar [Finite ι] (C : CuspCover Γ ι) {U : Set ι} {X : Type*} [TopologicalSpace X]
    (hΔ : IsUniformizingGroup Δ X) {D : Set UpperHalfSpace3}
    (hD : IsFundamentalDomain (Δ ⊓ toIsometryEquiv.range : Subgroup _) D hyperbolicMeasure)
    (hDf : hyperbolicMeasure D ≠ ⊤) (φ : Γ →* Δ) (hφ : Function.Surjective φ)
    {F₀ : UpperHalfSpace3 → UpperHalfSpace3} (h₀ : IsLocalHomeomorph F₀)
    (he₀ : ∀ (γ : Γ) x, F₀ (γ.1 x) = (φ γ).1 (F₀ x))
    (hfib : ∀ x y, F₀ x = F₀ y → ∃ γ : Γ, γ.1 x = y)
    (hcore : ∀ z ∉ Set.range F₀, ∀ T : ℝ, ∃ (i : ι) (δ : Δ), i ∉ U ∧ ∃ V ∈ 𝓝 z,
      V ∩ Set.range F₀ ⊆ (fun x => δ.1 (F₀ x)) '' {x | T < ((C.frame i)⁻¹ • x).height})
    {P : Measure (IdealSphere × IdealSphere)}
    (hP : IsBoundaryCoupling (Δ.subtype.comp φ) P)
    (hat : ∀ x, NullSingletonClass (targetMeasure P x)) {F : UpperHalfSpace3 → UpperHalfSpace3}
    (hF : ∀ x, IsBarycentre (targetMeasure P x) (F x)) (i : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : C(UpperHalfSpace3, UpperHalfSpace3)) (B A : Set UpperHalfSpace3) (T : ℝ),
      hyperbolicMeasure A ≤ ENNReal.ofReal ε ∧
        (∀ m n y, (φ (C.translation i m n)).1 (R y) = R ((φ (C.translation i m n)).1 y)) ∧
        (∀ x, T < ((C.frame i)⁻¹ • x).height →
          ∀ τ ∈ Icc (0 : ℝ) 1, segmentPoint (F x) (R (F x)) τ ∈ B) ∧
        (∀ y y', ∀ τ ∈ Icc (0 : ℝ) 1, segmentPoint (R y) (R y') τ ∈ B) ∧
        (∀ y ∈ B, ∃ δ : Δ, δ.1 y ∈ A) ∧
        (i ∈ U → ∀ x, T < ((C.frame i)⁻¹ • x).height → R (F₀ x) = F₀ x) := by
  set u := φ (C.translation i 1 0)
  set v := φ (C.translation i 0 1)
  have hcomm : Commute u v := (C.commute_translation i).map φ
  have hmap : ∀ m n, φ (C.translation i m n) = u ^ m * v ^ n := fun m n => by
    rw [C.translation_eq i m n, map_mul, map_zpow, map_zpow]
  have hΔ' := hΔ.of_le (inf_le_left : Δ ⊓ toIsometryEquiv.range ≤ Δ)
  have hlift : ∀ δ : (Δ ⊓ toIsometryEquiv.range : Subgroup _),
      ∃ A : SL(2, ℂ), toIsometryEquiv A = δ.1 := fun δ => δ.2.2
  have himage : ∀ m n, (φ (C.translation i m n)).1 ∈ Δ ⊓ toIsometryEquiv.range := fun m n =>
    ⟨(φ (C.translation i m n)).2, by
      obtain ⟨A, hA⟩ := exists_toIsometryEquiv_of_semiconj h₀
        (C.frame i * translationMatrix (m * C.first i + n * C.second i) * (C.frame i)⁻¹)
        (φ (C.translation i m n)).1
        fun x => by
          rw [mul_smul, mul_smul, ← C.inv_smul_translation_smul, smul_inv_smul]
          exact he₀ _ x
      exact ⟨A, hA⟩⟩
  set Λ : Set (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :=
    range fun p : ℤ × ℤ => (φ (C.translation i p.1 p.2)).1
  have hΛ : ∀ m n, (φ (C.translation i m n)).1 ∈ Λ := fun m n => ⟨(m, n), rfl⟩
  have hsmall : ∀ (g' : SL(2, ℂ)) (w : ℂ) (m n : ℤ), w ≠ 0 →
      (φ (C.translation i m n)).1 = frameTranslation g' w →
      ∀ η > (0 : ℝ), ∃ (L : ℝ) (A : Set UpperHalfSpace3), 0 < L ∧
        hyperbolicMeasure A ≤ ENNReal.ofReal η ∧
        ∀ y, L < (g'⁻¹ • y).height → ∃ δ : Δ, δ.1 y ∈ A := fun g' w m n hw hδ η hη => by
    obtain ⟨L, A, hL, hA, hmem⟩ :=
      hΔ'.exists_high_part_measure_le hlift hD hDf g' hw (hδ ▸ himage m n) hη
    refine ⟨L, A, hL, hA, fun y hy => ?_⟩
    obtain ⟨δ, hy'⟩ := hmem y hy
    exact ⟨⟨δ.1, δ.2.1⟩, hy'⟩
  have hlim : ∀ (g' : SL(2, ℂ)) (w : ℂ) (m n : ℤ), w ≠ 0 →
      (φ (C.translation i m n)).1 = frameTranslation g' w →
      ∀ L, ∃ T, ∀ x, T < ((C.frame i)⁻¹ • x).height → L < (g'⁻¹ • F x).height :=
    fun g' w m n hw hwφ L => hP.exists_height_lt_height_of_parabolic hF (C.frame i) g'
      (C.translation i m n) (C.base_height_translation i m n) hw (fun x => by
        rw [MonoidHom.comp_apply, Subgroup.coe_subtype, hwφ, inv_smul_frameTranslation]
        exact ⟨translationMatrix_smul_base _ _, translationMatrix_smul_height _ _⟩) L
  by_cases hi : i ∉ U
  swap
  · obtain ⟨g', w₁, w₂, hli, hw, hhigh⟩ := C.exists_cuspFrame hΔ
      (fun η => by
        obtain ⟨δ, θ, rfl, hδ⟩ := hΔ'.no_finite_orbit_of_measure_ne_top hlift hD hDf {η}
          (finite_singleton η) (singleton_nonempty η)
        exact ⟨⟨δ.1, δ.2.1⟩, δ.2.2, hδ⟩)
      φ hφ h₀ he₀ hfib (i := i) (fun K hK => C.exists_height_forall_notMem φ hφ h₀ he₀ hfib
        (fun z hz T => by
          obtain ⟨k, δ, hk, hV⟩ := hcore z hz T
          exact ⟨k, δ, fun hki => hi (hki ▸ hk), hV⟩) hK)
    have h₁ : w₁ ≠ 0 := hli.ne_zero 0
    have hu : (φ (C.translation i 1 0)).1 = frameTranslation g' w₁ := by simpa using hw 1 0
    obtain ⟨R, B, A, T, hA, hR, hcol, hconv, hBA, hfix⟩ := exists_collar_of_parabolic (Δ := Δ)
      (Λ := Λ) g' (by rintro _ ⟨p, rfl⟩; exact ⟨_, hw p.1 p.2⟩) (hsmall g' w₁ 1 0 h₁ hu)
      (hlim g' w₁ 1 0 h₁ hu) hhigh hε
    exact ⟨R, B, A, T, hA, fun m n y => hR _ (hΛ m n) y, hcol, hconv, hBA, fun _ => hfix⟩
  obtain ⟨hu1, hv1⟩ | ⟨-, m, n, l₁, l₂, c, hl, hc, hm₁, hm₂, hu₁, hu₂, hv₁, hv₂⟩ |
    ⟨g', w₁, w₂, hw, hu, hv⟩ := hΔ'.commuting_pair_cases_of_lift hlift
      (u := ⟨u.1, himage 1 0⟩) (v := ⟨v.1, himage 0 1⟩)
      (Subtype.ext (congrArg Subtype.val hcomm :))
  · replace hu1 : u = 1 := Subtype.ext (congrArg Subtype.val hu1 :)
    replace hv1 : v = 1 := Subtype.ext (congrArg Subtype.val hv1 :)
    obtain ⟨p, hp⟩ := hP.exists_tendsto_of_trivial hat hF (C.frame i) (C.linearIndependent i)
      (C.translation i 1 0) (C.translation i 0 1)
      (fun x => by simpa using C.base_height_translation i 1 0 x)
      (fun x => by simpa using C.base_height_translation i 0 1 x)
      (congrArg Subtype.val hu1) (congrArg Subtype.val hv1)
    obtain ⟨R, B, A, T, hA, hR, hcol, hconv, hBA⟩ := exists_collar_of_point (Δ := Δ) (Λ := Λ)
      (p := p) (by rintro _ ⟨q, rfl⟩; simp [hmap, hu1, hv1]) hp hε
    exact ⟨R, B, A, T, hA, fun m n y => hR _ (hΛ m n) y, hcol, hconv, hBA, fun h => absurd h hi⟩
  · replace hm₁ : formAction (u ^ m * v ^ n).1 l₁.1 = c • l₁.1 := by
      simp only [Subgroup.coe_mul, SubgroupClass.coe_zpow] at hm₁ ⊢
      exact hm₁
    replace hm₂ : formAction (u ^ m * v ^ n).1 l₂.1 = c⁻¹ • l₂.1 := by
      simp only [Subgroup.coe_mul, SubgroupClass.coe_zpow] at hm₂ ⊢
      exact hm₂
    replace hu₁ : u.1 • l₁ = l₁ := hu₁
    replace hu₂ : u.1 • l₂ = l₂ := hu₂
    replace hv₁ : v.1 • l₁ = l₁ := hv₁
    replace hv₂ : v.1 • l₂ = l₂ := hv₂
    have hz : ∀ {u : Δ} {l : IdealSphere}, u • l = l → ∀ k : ℤ, u ^ k • l = l :=
      fun {u l} hul k =>
        MulAction.mem_stabilizer_iff.1 (zpow_mem (MulAction.mem_stabilizer_iff.2 hul) k)
    obtain ⟨R, B, A, T, hA, hR, hcol, hconv, hBA⟩ := exists_collar_of_axis (Δ := Δ) (Λ := Λ) hl
      (by
        rintro _ ⟨q, rfl⟩
        simp only [hmap]
        exact ⟨show (u ^ q.1 * v ^ q.2) • l₁ = l₁ by rw [mul_smul, hz hv₁, hz hu₁],
          show (u ^ q.1 * v ^ q.2) • l₂ = l₂ by rw [mul_smul, hz hv₂, hz hu₂]⟩)
      (u ^ m * v ^ n) hc hm₁ hm₂
      (fun η hη => hP.exists_height_dist_axisProjection_lt hF (C.frame i) (C.translation i m n)
        (C.base_height_translation i m n) hl hc (by rw [← hmap] at hm₁; exact hm₁)
        (by rw [← hmap] at hm₂; exact hm₂) hη) hε
    exact ⟨R, B, A, T, hA, fun m n y => hR _ (hΛ m n) y, hcol, hconv, hBA, fun h => absurd h hi⟩
  have hall : ∀ m n : ℤ,
      (φ (C.translation i m n)).1 = frameTranslation g' (m * w₁ + n * w₂) := fun m n => by
    rw [hmap, frameTranslation_add, Subgroup.coe_mul, SubgroupClass.coe_zpow,
      SubgroupClass.coe_zpow, hu, hv]
  obtain ⟨m, n, hne⟩ : ∃ m n : ℤ, (m : ℂ) * w₁ + (n : ℂ) * w₂ ≠ 0 := by
    rcases hw with hw | hw
    exacts [⟨1, 0, by simpa using hw⟩, ⟨0, 1, by simpa using hw⟩]
  obtain ⟨R, B, A, T, hA, hR, hcol, hconv, hBA, -⟩ := exists_collar_of_parabolic (Δ := Δ)
    (Λ := Λ) g' (by rintro _ ⟨p, rfl⟩; exact ⟨_, hall p.1 p.2⟩)
    (hsmall g' _ m n hne (hall m n)) (hlim g' _ m n hne (hall m n)) (hlim g' _ m n hne (hall m n))
    hε
  exact ⟨R, B, A, T, hA, fun m n y => hR _ (hΛ m n) y, hcol, hconv, hBA, fun h => absurd h hi⟩

/-- If a lift between the universal covers is injective modulo a group with a cusp cover, misses
only points near which it comes from high in cusps outside `U`, is cocompact below the cusps in `U`,
and its homomorphism has a kernel, then the target has less volume. -/
theorem measure_lt_of_lift (C : CuspCover Γ ι) [Finite ι] {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (hΓ : IsUniformizingGroup Γ X) (hΔ : IsUniformizingGroup Δ Y)
    (φ : Γ →* Δ) (hφ : Function.Surjective φ) {F₀ : UpperHalfSpace3 → UpperHalfSpace3}
    (h₀ : IsLocalHomeomorph F₀) (he₀ : ∀ (γ : Γ) x, F₀ (γ.1 x) = (φ γ).1 (F₀ x))
    (hfib : ∀ x y, F₀ x = F₀ y → ∃ γ : Γ, γ.1 x = y) (hdense : Dense (Set.range F₀))
    (U : Set ι)
    (hcore : ∀ z ∉ Set.range F₀, ∀ T : ℝ, ∃ (i : ι) (δ : Δ), i ∉ U ∧ ∃ V ∈ 𝓝 z,
      V ∩ Set.range F₀ ⊆ (fun x => δ.1 (F₀ x)) '' {x | T < ((C.frame i)⁻¹ • x).height})
    (hK : ∀ T : ℝ, ∃ L : Set UpperHalfSpace3, IsCompact L ∧ ∀ z, ∃ δ : Δ,
      δ.1 z ∈ L ∨ ∃ i ∈ U, δ.1 z ∈ F₀ '' {x | T < ((C.frame i)⁻¹ • x).height})
    (hker : ¬Function.Injective φ) {s D : Set UpperHalfSpace3}
    (hs : IsFundamentalDomain Γ s hyperbolicMeasure) (hsf : hyperbolicMeasure s ≠ ⊤)
    (hD : IsFundamentalDomain Δ D hyperbolicMeasure) (hDf : hyperbolicMeasure D ≠ ⊤) :
    hyperbolicMeasure D < hyperbolicMeasure s := by
  have := hΓ.countable
  have hΔ' := hΔ.of_le (inf_le_left : Δ ⊓ toIsometryEquiv.range ≤ Δ)
  obtain ⟨D', -, hD'⟩ := hΔ'.exists_isFundamentalDomain
  have hD'f := hΔ.measure_inf_range_ne_top hD hDf hD'
  set ψ : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) := Δ.subtype.comp φ
  obtain ⟨P, hP⟩ := exists_isBoundaryCoupling hΓ ψ
  obtain ⟨s₀, hs₀m, hs₀u⟩ := hΓ.exists_measurableSet_existsUnique
  have hs₀ : IsFundamentalDomain Γ s₀ hyperbolicMeasure := .mk' hs₀m.nullMeasurableSet hs₀u
  have hs₀f : hyperbolicMeasure s₀ ≠ ⊤ := by rwa [← hs.measure_eq hs₀]
  have hat : ∀ x, NullSingletonClass (targetMeasure P x) :=
    hP.noAtoms_targetMeasure hΓ hs₀ hs₀f fun S hS hne => by
      obtain ⟨δ, η, hη, hδ⟩ :=
        hΔ'.no_finite_orbit_of_measure_ne_top (fun δ => δ.2.2) hD' hD'f S hS hne
      obtain ⟨γ, hγ⟩ := hφ ⟨δ.1, δ.2.1⟩
      exact ⟨γ, η, hη, by
        rw [MonoidHom.comp_apply, hγ]
        exact hδ⟩
  obtain ⟨F, hF, heF, hsm, hjac, hjac'⟩ := hP.exists_naturalMap hat
  have hninj : ¬Function.Injective ψ := fun hinj =>
    hker fun x y hxy => hinj (congrArg Δ.subtype hxy)
  have hle : hyperbolicMeasure D ≤ hyperbolicMeasure (F '' s₀) :=
    C.measure_le_of_collapse hΔ φ hφ h₀ he₀ hfib hdense
      (fun z hz T => let ⟨i, δ, _, hV⟩ := hcore z hz T; ⟨i, δ, hV⟩)
      U hK (continuous_of_continuousOn_coneLift hsm.continuousOn) heF
      (fun i ε hε => C.exists_collar hΔ hD' hD'f φ hφ h₀ he₀ hfib hcore hP hat hF i hε)
      (fun x => (hs₀u x).exists) hD
  rw [hs.measure_eq hs₀]
  refine hle.trans_lt ((hyperbolicMeasure_image_le_lintegral hsm hs₀m).trans_lt ?_)
  have hpos : hyperbolicMeasure s₀ ≠ 0 := fun h0 =>
    (hyperbolicMeasure_pos_of_isOpen isOpen_univ univ_nonempty).ne' <| by
      rw [hs₀.measure_eq_tsum univ]
      simp [h0]
  calc ∫⁻ p in s₀, ENNReal.ofReal |liftJacobian F p| ∂hyperbolicMeasure
      < ∫⁻ _ in s₀, 1 ∂hyperbolicMeasure := by
        refine lintegral_strict_mono (by simpa using hpos) aemeasurable_const ?_
          (Eventually.of_forall fun p => ?_)
        · exact ne_top_of_le_ne_top hs₀f ((lintegral_mono fun p =>
            ENNReal.ofReal_le_one.2 (hjac p)).trans (by simp))
        · exact (ENNReal.ofReal_lt_one).2 (hjac' hninj p)
    _ = hyperbolicMeasure s₀ := by simp

end CuspCover

end Canon

end
