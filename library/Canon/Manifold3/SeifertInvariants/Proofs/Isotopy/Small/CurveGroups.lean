/-
A core on a level that misses a disc below splits the levels above.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.LevelNotSpanned
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.LevelSplitting
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.AnnulusSweep.LevelPower
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Assembly
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.CurveExterior
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.CurveWinding

/-!
# The groups about an exceptional fibre on a level

An exceptional fibre of a small fibration on a level of genus two that misses an essential loop
null below is a member of a basis below. Each higher level of its band splits the group of the
exterior as the sweep needs.

## Main results

* `Manifold3.SeifertIsotopy.exists_splitting_of_disc_off`
-/

open Set Metric Function Topology FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

variable {α β a b : Fin 3 → ℤ} {B : SeifertBlocks o α β a b} {hβ : ∀ i, 0 < β i}

/-- **A core on a level that misses a disc below splits the levels above.** -/
theorem exists_splitting_of_disc_off {I : SeifertSymbol} (hI : I.IsNormalised)
    (hB : (B.fibration hβ).HasInvariants o I) (hsmall : I.IsSmallBase) (hβ2 : ∀ i, 2 ≤ β i)
    (h : M → ℝ) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (g : M ≃ₜ M) (i : Fin 3) (s u₀ u₁ : ℝ)
    (hsu : s < u₀) (hu : u₀ ≤ u₁)
    (hreg : ∀ x, h x ∈ Icc s u₁ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hgs : g '' coreSet B i ⊆ {x | h x = s}) (hG : GenusTwoSides h s)
    (d : C(Circle, {x | h x = s})) (hdn : ¬d.Nullhomotopic) (hdlo : IsNullIn {x | h x ≤ s} d)
    (hdc : ∀ ζ, (d ζ : M) ∉ g '' coreSet B i) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀,
      g '' (B.openTorus i '' {c | ‖c.1‖ < r}) ⊆ {x | h x < u₀} ∧
      ∀ u ∈ Icc u₀ u₁,
        IsPrimitivePowerIn {x | h x ≤ u} (fun ζ => g (B.openTorus i (0, ζ))) 1 ∧
        ∀ A : ℂ × ℝ → M,
          IsCablingAnnulus (g '' coreSet B i) (g '' (B.openTorus i '' {c | ‖c.1‖ < r})) A →
          (∃ D : SplitGroups {x | h x = u} ({x | h x ≤ u} \ g '' coreSet B i) {x | u ≤ h x}
              (fun ζ => A ((ζ : ℂ), 0)),
            ∃ e : FundamentalGroup {x | u ≤ h x} ⟨D.base, D.base.2.ge⟩ ≃* FreeGroup (Fin 2),
              D.fF = e.toMonoidHom.comp (FundamentalGroup.map
                (ContinuousMap.inclusion (fun y (hy : h y = u) => hy.ge)) D.base)) ∧
            IsNotSpanned ({x | h x ≤ u} \ g '' coreSet B i) fun w => A (w, 0) := by
  let e : ℂ × Circle → M := g ∘ B.openTorus i
  have he : IsOpenEmbedding e := g.isOpenEmbedding.comp (B.isOpenEmbedding_openTorus i)
  have hcoreT : (B.coreTube hβ i).core = coreSet B i := B.core_coreTube hβ i
  have hα : 2 ≤ (B.coreTube hβ i).α := by
    have h1 := B.coreTube_α hβ i
    have h2 := hβ2 i
    omega
  have hK : g '' coreSet B i = e '' {c | c.1 = 0} := by
    ext x
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨(0, Circle.exp t), rfl, congrArg g (B.openTorus_exp i 0 t)⟩
    · rintro ⟨⟨w, ζ⟩, rfl, rfl⟩
      exact ⟨_, ⟨Complex.arg (ζ : ℂ), rfl⟩, congrArg g
        ((B.openTorus_exp i 0 _).symm.trans (by rw [Circle.exp_arg]))⟩
  have hKs : ∀ x ∈ g '' coreSet B i, h x = s := fun x hx => hgs hx
  obtain ⟨Θ, t, δ, hΘ, hts, hut⟩ :=
    exists_isBandFlow_of_Icc hh (hsu.le.trans hu) hreg
  have hsI : s ∈ Ioo (t - δ) (t + δ) := ⟨hts, (hsu.trans_le hu).trans hut⟩
  let c : C(Circle, {x | h x = s}) :=
    ⟨fun v => ⟨e (0, v), hKs _ (hK.symm.subset ⟨(0, v), rfl, rfl⟩)⟩,
      (he.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hc : Injective c := fun v w e' =>
    congrArg Prod.snd (he.injective (congrArg Subtype.val e' :))
  -- the peripheral facts for every tube about the core
  have hper : ∀ (e' : ℂ × Circle → M) (he' : IsOpenEmbedding e') (K : Set M),
      g '' coreSet B i = K → ∀ (hK' : K = e' '' {c | c.1 = 0}) (x : puncturedTorus),
      IsPeripheral (FundamentalGroup.map (offCore he' hK') x)
        (FundamentalGroup.map longitudeCoord x) (B.coreTube hβ i).α := by
    intro e' he' K hKK hK' x
    rw [← hcoreT] at hKK
    subst hKK
    exact SeifertFibration.isPeripheral_offCore hI hB hsmall hα g he' hK' x
  obtain ⟨k, hk⟩ := exists_isPrimitivePowerIn_of_null hh (fun x hx => hreg x ⟨hx.ge,
    hx.le.trans (hsu.le.trans hu)⟩) hG c d (fun ζ ⟨v, hv⟩ => hdc ζ (hK.symm.subset
      ⟨(0, v), rfl, hv⟩)) hdn hdlo
  have hp : IsPrimitivePowerIn {x | h x ≤ s} (fun v => e (0, v)) 1 :=
    isPrimitivePowerIn_one hΘ hsI he hK hKs hα (hper e he _ rfl hK) hk
  -- the band
  obtain ⟨b, hb, hb0⟩ : ∃ b : Circle × ℝ → {x | h x = s}, IsOpenEmbedding b ∧
      ∀ z, b (z, 0) = c z := by
    obtain ⟨S, _, _, _, _, _, _, _, oS, -, ⟨E⟩⟩ := exists_smooth_genus_two hG.isOfType
    have hemb : IsEmbedding ((E : C({x | h x = s}, S)).comp c) :=
      ((E : C({x | h x = s}, S)).comp c).continuous.isClosedEmbedding
        (E.injective.comp hc) |>.isEmbedding
    obtain ⟨b, hb, hb0⟩ := Surface.FiniteOrderSimple.exists_collar oS hemb
    exact ⟨E.symm ∘ b, E.symm.isOpenEmbedding.comp hb, fun z =>
      (congrArg E.symm (hb0 z)).trans (E.symm_apply_apply _)⟩
  let C : CoreCollar h Θ t δ s :=
    { continuous := hh.continuous
      flow := hΘ
      η := min (u₀ - s) ((s - (t - δ)) / 2)
      η_pos := lt_min (by linarith) (by linarith)
      lower_le := by linarith [min_le_right (u₀ - s) ((s - (t - δ)) / 2)]
      le_upper := by linarith [min_le_left (u₀ - s) ((s - (t - δ)) / 2)]
      band := b
      isOpenEmbedding_band := hb }
  have hη : s + C.η ≤ u₀ := by
    show s + min _ _ ≤ u₀
    linarith [min_le_left (u₀ - s) ((s - (t - δ)) / 2)]
  have hloop : ∀ v, (C.coreLoop v : M) = e (0, v) := fun v => congrArg Subtype.val (hb0 v)
  have hcore : g '' coreSet B i = C.core := by
    rw [hK]
    ext x
    constructor
    · rintro ⟨⟨w, v⟩, rfl, rfl⟩
      exact ⟨v, hloop v⟩
    · rintro ⟨v, rfl⟩
      exact ⟨(0, v), rfl, (hloop v).symm⟩
  have hpC : IsPrimitivePowerIn {x | h x ≤ s} (fun v => C.coreLoop v) 1 := by
    rw [show (fun v => (C.coreLoop v : M)) = fun v => e (0, v) from funext hloop]
    exact hp
  obtain ⟨r₀, hr₀, hr₀N⟩ := exists_mapsTo_of_core he C.isOpenEmbedding_tube.isOpen_range (by
    rw [← hK, hcore, ← C.image_tube_core]
    exact image_subset_range _ _)
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  have himg : g '' (B.openTorus i '' {c | ‖c.1‖ < r}) = e '' {c | ‖c.1‖ < r} := image_image _ _ _
  have hU : e '' {c | ‖c.1‖ < r} ⊆ range C.tube := by
    rintro _ ⟨⟨z, v⟩, hz, rfl⟩
    exact hr₀N z v (hz.out.trans hr.2)
  refine ⟨fun x hx => ?_, fun u hu' => ?_⟩
  · obtain ⟨y, rfl⟩ := hU (himg ▸ hx)
    exact (C.height_tube y).trans_le hη
  have hηu : s + C.η ≤ u := hη.trans hu'.1
  have hut' : u < t + δ := hu'.2.trans_lt hut
  refine ⟨hp.shift hh.continuous hΘ (Ioo_subset_Icc_self hsI)
    ⟨by linarith [hts, C.η_pos], hut'.le⟩ (by linarith [C.η_pos]), fun A hA => ?_⟩
  rw [hcore, himg] at hA
  rw [hcore]
  have htc : ∀ (K : Set M), g '' (B.coreTube hβ i).core = K → ∀ x : ↥Kᶜ,
      (∀ (z : FundamentalGroup ↥Kᶜ x) (n : ℤ), n ≠ 0 → z ^ n = 1 → z = 1) ∧
        ∃ z z' : FundamentalGroup ↥Kᶜ x, ¬Commute z z' := by
    rintro K rfl x
    exact ⟨fun z n hn hz =>
        SeifertFibration.eq_one_of_zpow_compl_image_core hI hB hsmall hα g hn hz,
      SeifertFibration.exists_not_commute_compl_image_core hI hB hsmall hα g x⟩
  have htc := htc _ ((congrArg (g '' ·) hcoreT).trans hcore)
  refine ⟨C.exists_splitGroups hηu hut' hG hpC
    (fun x => (hper _ C.isOpenEmbedding_tube _ hcore C.image_tube_core.symm x).injective)
    (fun x => (htc x).1) (fun x => (htc x).2) hA, ?_⟩
  have : PathConnectedSpace {x | h x ≤ u} := C.pathConnectedSpace_lower
    (hG.shift hh.continuous hΘ C.mem_Icc ⟨by linarith [hts, C.η_pos], hut'.le⟩).isPathConnected
  obtain ⟨Ψ, hΨ⟩ := C.exists_latticeEquiv hηu hut'.le (hpC.shift hh.continuous hΘ C.mem_Icc
    ⟨by linarith [hts, C.η_pos], hut'.le⟩ (by linarith [C.η_pos]))
  exact C.isNotSpanned hηu hut'.le he (hcore.symm.trans hK) hr.1 hU Ψ hΨ hA

end Manifold3.SeifertIsotopy

end
