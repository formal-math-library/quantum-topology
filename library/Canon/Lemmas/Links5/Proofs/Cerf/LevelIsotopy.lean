/-
Isotopy extension in a regular level of a closed four-manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Level
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.IsotopicTubes
import Canon.Lemmas.Links5.Proofs.Cerf.FlatDisc
import Canon.Lemmas.Manifold.SubmanifoldRetraction

/-!
# Isotopy extension in a level

A smooth family of embeddings of a compact set into a regular level of a closed four-manifold is
followed by an isotopy of the level, which carries systems of tubes to isotopic ones.

## Main results

* `Links5.Cerf.exists_level_retraction`: a neighbourhood of the level retracts onto it.
* `Links5.Cerf.exists_level_isotopy_of_stationary`, `exists_level_isotopy`: isotopy extension.
* `Links5.Cerf.exists_level_thickening`: a disc in the level lies near its centre in a cylinder.
-/

open Set Filter Function Metric Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {h : M → ℝ}

/-- A neighbourhood of a regular level of a closed four-manifold retracts smoothly onto the
level. -/
theorem exists_level_retraction (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) :
    ∃ (U : Set M) (ρ : M → M), IsOpen U ∧ {x | h x = 0} ⊆ U ∧ ContMDiffOn (𝓡 4) (𝓡 4) ∞ ρ U ∧
      (∀ x ∈ U, h (ρ x) = 0) ∧ ∀ x, h x = 0 → ρ x = x := by
  rcases ({x | h x = 0} : Set M).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · exact ⟨∅, id, isOpen_empty, h0.subset, contMDiffOn_empty, fun x hx => absurd hx (by simp),
      fun x hx => absurd (show x ∈ {x | h x = 0} from hx) (by simp [h0])⟩
  have hZ := isRegularZeroSet_levelFun (c := 0) hh hreg
  let _ := hZ.chartedSpace
  have := hZ.isManifold
  have : CompactSpace (zeroSet (levelFun h 0)) := isCompact_iff_compactSpace.1 hZ.isClosed.isCompact
  have : Nonempty (zeroSet (levelFun h 0)) := ⟨⟨x₀, mem_zeroSet_levelFun.2 hx₀⟩⟩
  obtain ⟨U, p, hU, hUr, hp, hinv⟩ := exists_retraction_of_injective_immersion
    (I := 𝓡 4) hZ.contMDiff_val Subtype.val_injective (injective_mfderiv_val hZ)
  refine ⟨U, fun x => p x, hU, fun x hx => hUr ⟨⟨x, mem_zeroSet_levelFun.2 hx⟩, rfl⟩,
    hZ.contMDiff_val.comp_contMDiffOn hp, fun x _ => mem_zeroSet_levelFun.1 (p x).2,
    fun x hx => congrArg Subtype.val (hinv ⟨x, mem_zeroSet_levelFun.2 hx⟩)⟩

/-- **Isotopy extension in a level, with a standing part.**  A smooth family of maps into the level
which embed a compact set `K` and keep its points outside a compact subset `K₁` where they are is
followed by an isotopy of the level which keeps the points off an open set that holds the track of
`K₁`. -/
theorem exists_level_isotopy_of_stationary (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {F : ℝ × E' → M} {N : Set E'} (hN : IsOpen N)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E')) (𝓡 4) ∞ F (Icc (0 : ℝ) 1 ×ˢ N))
    (hlev : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N, h (F (t, x)) = 0) {K : Set E'} (hK : IsCompact K)
    (hKN : K ⊆ N) (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (fun x => F (t, x)) K)
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      Injective (mfderiv 𝓘(ℝ, E') (𝓡 4) (fun x => F (t, x)) x))
    {K₁ : Set E'} (hK₁ : IsCompact K₁) (hK₁K : K₁ ⊆ K)
    (hstat : ∀ x ∈ K, x ∉ K₁ → ∀ t ∈ Icc (0 : ℝ) 1, F (t, x) = F (0, x))
    {W : Set M} (hW : IsOpen W) (hFW : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K₁, F (t, x) ∈ W) :
    ∃ g : M → M, (∀ x ∈ K, g (F (0, x)) = F (1, x)) ∧ (∀ y ∉ W, g y = y) ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ g {x | h x = 0} ∧
      ∀ (m : ℕ) (T : Fin m → ℝ × ℂ → M), IsTubeSystem {x | h x = 0} T →
        AreIsotopicTubes {x | h x = 0} T fun i p => g (T i p) := by
  classical
  have hrefl : ∀ (m : ℕ) (T : Fin m → ℝ × ℂ → M), IsTubeSystem {x | h x = 0} T →
      AreIsotopicTubes {x | h x = 0} T fun i p => id (T i p) := fun m T hT => .refl hT
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨id, fun x hx => absurd hx (notMem_empty x), fun _ _ => rfl, contMDiff_id.contMDiffOn,
      hrefl⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hZ := isRegularZeroSet_levelFun (c := 0) hh hreg
  let _ := hZ.chartedSpace
  have := hZ.isManifold
  have : CompactSpace (zeroSet (levelFun h 0)) := isCompact_iff_compactSpace.1 hZ.isClosed.isCompact
  set F' : ℝ × E' → zeroSet (levelFun h 0) := fun q => if hq : h (F q) = 0 then
    ⟨F q, mem_zeroSet_levelFun.2 hq⟩ else
      ⟨F (0, x₀), mem_zeroSet_levelFun.2 (hlev 0 h01 x₀ (hKN hx₀))⟩ with hF'def
  have hval : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N, (F' (t, x) : M) = F (t, x) := fun t ht x hx => by
    simp only [hF'def, dif_pos (hlev t ht x hx)]
  have hF' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E')) (𝓡 3) ∞ F' (Icc (0 : ℝ) 1 ×ˢ N) :=
    hZ.contMDiffOn_of_comp_val (hF.congr fun q hq => hval q.1 hq.1 q.2 hq.2)
  have hF't : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffOn 𝓘(ℝ, E') (𝓡 3) ∞ (fun x => F' (t, x)) N :=
    fun t ht => hF'.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun x hx => ⟨ht, hx⟩
  have himm' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      Injective (mfderiv 𝓘(ℝ, E') (𝓡 3) (fun x => F' (t, x)) x) := fun t ht x hx => by
    have hev : (fun x => F (t, x)) =ᶠ[𝓝 x] Subtype.val ∘ fun x => F' (t, x) := by
      filter_upwards [hN.mem_nhds (hKN hx)] with y hy using (hval t ht y hy).symm
    have hi := himm t ht x hx
    rw [hev.mfderiv_eq, mfderiv_comp x ((hZ.contMDiff_val _).mdifferentiableAt (by simp))
      (((hF't t ht).contMDiffAt (hN.mem_nhds (hKN hx))).mdifferentiableAt (by simp))] at hi
    exact Injective.of_comp hi
  obtain ⟨Φ, σ, h₁, h₂, h₃, ⟨C, hC, hCW, hfix⟩, -, -, hσ1, -, hΦ⟩ :=
    HandleCalculus.Isotopy.exists_isotopy_of_family_of_stationary hN hF' hK hKN
      (fun t ht x hx y hy e => hinj t ht hx hy ((hval t ht x (hKN hx)).symm.trans
        ((congrArg Subtype.val e).trans (hval t ht y (hKN hy))))) himm' hK₁ hK₁K
      (fun x hx hx₁ t ht => Subtype.ext ((hval t ht x (hKN hx)).trans
        ((hstat x hx hx₁ t ht).trans (hval 0 h01 x (hKN hx)).symm)))
      (hW.preimage continuous_subtype_val) fun t ht x hx => by
        show (F' (t, x) : M) ∈ W
        rw [hval t ht x (hKN (hK₁K hx))]
        exact hFW t ht x hx
  refine ⟨fun y => if hy : h y = 0 then (Φ 1 ⟨y, mem_zeroSet_levelFun.2 hy⟩ : M) else y,
    fun x hx => ?_, fun y hy => ?_, ?_, fun m T hT => ?_⟩
  · have h0 := hlev 0 h01 x (hKN hx)
    simp only [dif_pos h0]
    have e : (⟨F (0, x), mem_zeroSet_levelFun.2 h0⟩ : zeroSet (levelFun h 0)) = F' (0, x) :=
      Subtype.ext (hval 0 h01 x (hKN hx)).symm
    rw [e, hΦ 1 x hx, hσ1, hval 1 (right_mem_Icc.2 zero_le_one) x (hKN hx)]
  · by_cases h0 : h y = 0
    · simp only [dif_pos h0]
      exact congrArg Subtype.val (hfix 1 ⟨y, mem_zeroSet_levelFun.2 h0⟩ fun h => hy (hCW h))
    · simp only [dif_neg h0]
  · have : Nonempty (zeroSet (levelFun h 0)) := ⟨F' (0, x₀)⟩
    obtain ⟨U, p, -, hUr, hp, hinv⟩ := exists_retraction_of_injective_immersion
      (I := 𝓡 4) hZ.contMDiff_val Subtype.val_injective (injective_mfderiv_val hZ)
    refine (hZ.contMDiff_val.comp_contMDiffOn ((Φ 1).contMDiff.comp_contMDiffOn
      (hp.mono fun y hy => hUr ⟨⟨y, mem_zeroSet_levelFun.2 hy⟩, rfl⟩))).congr fun y hy => ?_
    simp only [dif_pos (show h y = 0 from hy)]
    exact congrArg (fun z => (Φ 1 z : M)) (hinv ⟨y, mem_zeroSet_levelFun.2 hy⟩).symm
  · obtain ⟨τ, hτ, rfl⟩ := exists_isTubes_of_isTubeSystem hZ (K := T) hT
    let ε : Fin 0 → ℝ × ℂ → zeroSet (levelFun h 0) := fun a _ => a.elim0
    refine ⟨fun u i p => (Φ u (τ i p) : M), fun i => hZ.contMDiff_val.comp
      (h₁.comp (contMDiff_fst.prodMk ((hτ.contMDiff i).comp contMDiff_snd))), fun u => ?_, ?_, ?_⟩
    · refine IsTubeSystem.mono ((isTubes_iff_isTubeSystem hZ (τ := ε)).1
        ⟨⟨fun i => (Φ u).contMDiff.comp (hτ.contMDiff i), fun i t w => congrArg (Φ u)
          (hτ.periodic i t w), fun i p => ?_, fun i j s t w w' e =>
            hτ.injective i j s t w w' ((Φ u).injective e)⟩, fun _ a => a.elim0⟩) sdiff_subset
      show Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Φ u ∘ τ i) p)
      rw [mfderiv_comp p ((Φ u).contMDiff.mdifferentiableAt (by simp))
        ((hτ.contMDiff i).mdifferentiableAt (by simp))]
      exact ((Φ u).mfderivToContinuousLinearEquiv (by simp) _).bijective.comp
        (hτ.mfderiv_bijective i p)
    · exact funext fun i => funext fun p => congrArg Subtype.val (h₃ _)
    · refine funext fun i => funext fun p => ?_
      have h0 : h (τ i p) = 0 := hT.mem i p
      simp only [dif_pos h0]

/-- **Isotopy extension in a level.**  A smooth family of maps into the level which embed a compact
set is followed by an isotopy of the level which keeps the points off an open set that holds the
track. -/
theorem exists_level_isotopy (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {F : ℝ × E' → M} {N : Set E'} (hN : IsOpen N)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E')) (𝓡 4) ∞ F (Icc (0 : ℝ) 1 ×ˢ N))
    (hlev : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N, h (F (t, x)) = 0) {K : Set E'} (hK : IsCompact K)
    (hKN : K ⊆ N) (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (fun x => F (t, x)) K)
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      Injective (mfderiv 𝓘(ℝ, E') (𝓡 4) (fun x => F (t, x)) x))
    {W : Set M} (hW : IsOpen W) (hFW : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, F (t, x) ∈ W) :
    ∃ g : M → M, (∀ x ∈ K, g (F (0, x)) = F (1, x)) ∧ (∀ y ∉ W, g y = y) ∧
      ∀ (m : ℕ) (T : Fin m → ℝ × ℂ → M), IsTubeSystem {x | h x = 0} T →
        AreIsotopicTubes {x | h x = 0} T fun i p => g (T i p) :=
  let ⟨g, h1, h2, _, h3⟩ := exists_level_isotopy_of_stationary hh hreg hN hF hlev hK hKN hinj himm
    hK Subset.rfl (fun _ hx hx' => absurd hx hx') hW hFW
  ⟨g, h1, h2, h3⟩

omit [T2Space M] [CompactSpace M] in
/-- A disc in a regular level which is immersed at its centre is near the centre the middle section
of a cylinder embedded in the level. -/
theorem exists_level_thickening (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) {d : ℂ → M} {N : Set ℂ} (hN : IsOpen N)
    (h0 : 0 ∈ N) (hd : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 4) ∞ d N) (hlev : ∀ z ∈ N, h (d z) = 0)
    (himm : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 4) d 0)) {W : Set M} (hW : IsOpen W) (hdW : d 0 ∈ W) :
    ∃ (δ : ℝ) (G : ℂ × ℝ → M), 0 < δ ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ G {p | ‖p.1‖ < δ ∧ |p.2| < δ} ∧
      InjOn G {p | ‖p.1‖ < δ ∧ |p.2| < δ} ∧
      (∀ p ∈ {p : ℂ × ℝ | ‖p.1‖ < δ ∧ |p.2| < δ}, Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) G p)) ∧
      (∀ p ∈ {p : ℂ × ℝ | ‖p.1‖ < δ ∧ |p.2| < δ}, h (G p) = 0 ∧ G p ∈ W) ∧
      ∀ z : ℂ, ‖z‖ < δ → G (z, 0) = d z := by
  classical
  have hZ := isRegularZeroSet_levelFun (c := 0) hh hreg
  let _ := hZ.chartedSpace
  have := hZ.isManifold
  set d' : ℂ → zeroSet (levelFun h 0) := fun z => if hz : h (d z) = 0 then
    ⟨d z, mem_zeroSet_levelFun.2 hz⟩ else ⟨d 0, mem_zeroSet_levelFun.2 (hlev 0 h0)⟩ with hd'def
  have hval : ∀ z ∈ N, (d' z : M) = d z := fun z hz => by
    simp only [hd'def, dif_pos (hlev z hz)]
  have hd' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ d' N :=
    hZ.contMDiffOn_of_comp_val (hd.congr hval)
  have himm' : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d' 0) := by
    have hev : d =ᶠ[𝓝 0] Subtype.val ∘ d' := by
      filter_upwards [hN.mem_nhds h0] with y hy using (hval y hy).symm
    rw [hev.mfderiv_eq, mfderiv_comp (0 : ℂ) ((hZ.contMDiff_val _).mdifferentiableAt (by simp))
      ((hd'.contMDiffAt (hN.mem_nhds h0)).mdifferentiableAt (by simp))] at himm
    exact Injective.of_comp himm
  obtain ⟨δ, G, hδ, hG, hGi, hGd, hGW, hG0⟩ := exists_thickening_near hN h0 hd' himm'
    (hW.preimage continuous_subtype_val) (by
      show (d' 0 : M) ∈ W
      rwa [hval 0 h0])
  have hBo : IsOpen {p : ℂ × ℝ | ‖p.1‖ < δ ∧ |p.2| < δ} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  refine ⟨δ, fun p => G p, hδ, hZ.contMDiff_val.comp_contMDiffOn hG,
    fun p hp q hq e => hGi hp hq (Subtype.ext e), fun p hp => ?_,
    fun p hp => ⟨mem_zeroSet_levelFun.1 (G p).2, hGW hp⟩, fun z hz => ?_⟩
  · rw [show (fun p => (G p : M)) = Subtype.val ∘ G from rfl,
      mfderiv_comp p ((hZ.contMDiff_val _).mdifferentiableAt (by simp))
        ((hG.contMDiffAt (hBo.mem_nhds hp)).mdifferentiableAt (by simp))]
    exact (injective_mfderiv_val hZ _).comp (hGd p hp)
  · show (G (z, 0) : M) = d z
    rw [(hG0 z hz).2, hval z (hG0 z hz).1]

end Links5.Cerf
