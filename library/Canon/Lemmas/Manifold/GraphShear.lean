/-
Compactly supported isotopies of `ℂ × ℂ` moving a graph, with a field along it, to another.
-/
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Shears of graphs

Let `z`, `z'` be smooth functions on an open `V ⊆ ℂ`, and `ν`, `ν'` fields along their graphs,
nowhere tangent to them, the normal part of `ν'` being `exp ℓ` times that of `ν`.  If everything
agrees, and `ℓ` vanishes, off a compact `C ⊆ V`, and the segments from `(w, z w)` to `(w, z' w)`,
`w ∈ C`, lie in the open set `O`, then a family of diffeomorphisms supported in `O` ends with one
which carries the first graph and field to the second, point over point.

## Main results

* `Manifold.exists_supportedFamily_graphShear_path`: the family, with all its stages; the
  variant `_fixing` fixes the lines over a closed set where nothing changes.
* `Manifold.exists_supportedFamily_graphShear`: its last stage.
-/

open Set Function Filter
open scoped ContDiff Topology

noncomputable section

namespace Manifold

/-- The normal part of a vector at the point `(w, z w)` of the graph of `z`, read in the vertical
line. -/
def graphNormalPart (z : ℂ → ℂ) (w : ℂ) (v : ℂ × ℂ) : ℂ := v.2 - fderiv ℝ z w v.1

/-- A vector along a graph is tangent to it exactly when its normal part vanishes. -/
theorem graphNormalPart_eq_zero_iff (z : ℂ → ℂ) (w : ℂ) (v : ℂ × ℂ) :
    graphNormalPart z w v = 0 ↔ ∃ a, v = (a, fderiv ℝ z w a) := by
  refine ⟨fun h => ⟨v.1, Prod.ext rfl (sub_eq_zero.1 h)⟩, ?_⟩
  rintro ⟨a, rfl⟩
  simp [graphNormalPart]

/-- **Moving a graph and a field along it**, with all stages, fixing the lines over a closed set
where nothing changes. -/
theorem exists_supportedFamily_graphShear_path_fixing {V : Set ℂ} (hV : IsOpen V) {z z' ℓ : ℂ → ℂ}
    {ν ν' : ℂ → ℂ × ℂ} (hz : ContDiffOn ℝ ∞ z V) (hz' : ContDiffOn ℝ ∞ z' V)
    (hν : ContDiffOn ℝ ∞ ν V) (hν' : ContDiffOn ℝ ∞ ν' V) (hℓ : ContDiffOn ℝ ∞ ℓ V)
    (hne : ∀ w ∈ V, graphNormalPart z w (ν w) ≠ 0)
    (hrot : ∀ w ∈ V, graphNormalPart z' w (ν' w) =
      Complex.exp (ℓ w) * graphNormalPart z w (ν w))
    {C : Set ℂ} (hC : IsCompact C) (hCV : C ⊆ V)
    (hoff : ∀ w ∈ V \ C, z' w = z w ∧ ν' w = ν w ∧ ℓ w = 0)
    {O : Set (ℂ × ℂ)} (hO : IsOpen O)
    (hseg : ∀ w ∈ C, ∀ s ∈ Icc (0 : ℝ) 1, (w, z w + s • (z' w - z w)) ∈ O) {Z : Set ℂ}
    (hZ : IsClosed Z) (hZoff : ∀ w ∈ Z ∩ V, z' w = z w ∧ ν' w = ν w ∧ ℓ w = 0) :
    ∃ (Θ : ℝ → ℂ × ℂ → ℂ × ℂ) (τ : ℝ → ℝ) (C' : Set ℂ), IsCompact C' ∧ C' ⊆ V ∧
      IsSupportedFamily (O ∩ C' ×ˢ univ) Θ ∧ (∀ t, ∀ p : ℂ × ℂ, p.1 ∈ Z → Θ t p = p) ∧
      ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧ τ 1 = 1 ∧
      ∀ w ∈ V, (∀ t, Θ t (w, z w) = (w, z w + τ t • (z' w - z w))) ∧
        fderiv ℝ (Θ 1) (w, z w) (ν w) = ν' w := by
  obtain ⟨C₂, hC₂, hCC₂, hC₂V⟩ := exists_compact_between hC hV hCV
  set b : ℂ → ℂ := fun w => graphNormalPart z w (ν w)
  set c : ℂ → ℂ := fun w => (ν' w).1 - (ν w).1
  let A : ℂ × ℂ → ℂ := fun p => ((p.2 - z p.1) * (b p.1)⁻¹).re • c p.1
  let dz : ℝ → ℂ → ℂ →L[ℝ] ℂ := fun s w => fderiv ℝ z w + s • (fderiv ℝ z' w - fderiv ℝ z w)
  let f : ℝ → ℂ × ℂ → ℂ × ℂ := fun s p => (p.1 + s • A p,
    z p.1 + s • (z' p.1 - z p.1) + dz s p.1 (s • A p) +
      Complex.exp (s • ℓ p.1) * (p.2 - z p.1))
  have hfst : MapsTo (fun p : ℝ × ℂ × ℂ => p.2.1) (univ ×ˢ (V ×ˢ univ)) V := fun p hp => hp.2.1
  have hdz1 : ContDiffOn ℝ ∞ (fderiv ℝ z) V := hz.fderiv_of_isOpen hV le_rfl
  have hdz2 : ContDiffOn ℝ ∞ (fderiv ℝ z') V := hz'.fderiv_of_isOpen hV le_rfl
  have hb : ContDiffOn ℝ ∞ b V := hν.snd.sub (hdz1.clm_apply hν.fst)
  have hp1 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℂ => p.2.1 := contDiff_fst.comp contDiff_snd
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ (V ×ˢ univ)) := by
    have hv : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ × ℂ => p.2.2 - z p.2.1) (univ ×ˢ (V ×ˢ univ)) :=
      (contDiff_snd.comp contDiff_snd).contDiffOn.sub (hz.comp hp1.contDiffOn hfst)
    have hA : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ × ℂ => A p.2) (univ ×ˢ (V ×ˢ univ)) :=
      (Complex.reCLM.contDiff.comp_contDiffOn (hv.mul ((hb.inv hne).comp hp1.contDiffOn hfst))).smul
        ((hν'.fst.sub hν.fst).comp hp1.contDiffOn hfst)
    have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ × ℂ => p.1) (univ ×ˢ (V ×ˢ univ)) :=
      contDiff_fst.contDiffOn
    have hZ := hz.comp hp1.contDiffOn hfst
    have hdz : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ × ℂ => dz p.1 p.2.1) (univ ×ˢ (V ×ˢ univ)) :=
      (hdz1.comp hp1.contDiffOn hfst).add
        (hs.smul ((hdz2.sub hdz1).comp hp1.contDiffOn hfst))
    exact (hp1.contDiffOn.add (hs.smul hA)).prodMk
      (((hZ.add (hs.smul ((hz'.comp hp1.contDiffOn hfst).sub hZ))).add
        (hdz.clm_apply (hs.smul hA))).add
        ((Complex.contDiff_exp.comp_contDiffOn (hs.smul (hℓ.comp hp1.contDiffOn hfst))).mul hv))
  -- the differential along the graph
  have hd : ∀ s, ∀ w ∈ V, ∀ δ : ℂ × ℂ, fderiv ℝ (f s) (w, z w) δ =
      (δ.1 + s • (((b w)⁻¹ * (δ.2 - fderiv ℝ z w δ.1)).re • c w),
        dz s w (δ.1 + s • (((b w)⁻¹ * (δ.2 - fderiv ℝ z w δ.1)).re • c w)) +
          Complex.exp (s • ℓ w) * (δ.2 - fderiv ℝ z w δ.1)) := by
    intro s w hw δ
    have hn : V ∈ 𝓝 w := hV.mem_nhds hw
    have h1 : HasFDerivAt (fun p : ℂ × ℂ => p.1) (ContinuousLinearMap.fst ℝ ℂ ℂ) (w, z w) :=
      hasFDerivAt_fst
    have hg : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : ℂ → F},
        ContDiffOn ℝ ∞ φ V → HasFDerivAt (fun p : ℂ × ℂ => φ p.1)
          ((fderiv ℝ φ w).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) (w, z w) := fun {F} _ _ {φ} hφ =>
      (((hφ.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt).comp (w, z w) h1
    have hv : HasFDerivAt (fun p : ℂ × ℂ => p.2 - z p.1) (ContinuousLinearMap.snd ℝ ℂ ℂ -
        (fderiv ℝ z w).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) (w, z w) :=
      hasFDerivAt_snd.sub (hg hz)
    have hA : HasFDerivAt A _ (w, z w) :=
      (Complex.reCLM.hasFDerivAt.comp (w, z w) (hv.mul' (hg (hb.inv hne)))).smul
        (hg (hν'.fst.sub hν.fst))
    have hsA := hA.const_smul s
    have hX : HasFDerivAt (fun p : ℂ × ℂ => dz s p.1) _ (w, z w) :=
      (hg hdz1).add ((hg (hdz2.sub hdz1)).const_smul s)
    have key : HasFDerivAt (f s) _ (w, z w) :=
      (h1.add hsA).prodMk ((((hg hz).add (((hg hz').sub (hg hz)).const_smul s)).add
        (hX.clm_apply hsA)).add ((hg ((Complex.contDiff_exp.comp_contDiffOn
          (hℓ.const_smul s)))).mul' hv))
    rw [key.fderiv]
    simp only [ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', sub_self, zero_mul,
      Complex.reCLM_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.smulRight_apply, add_zero, zero_add, smul_eq_mul,
      op_smul_eq_smul, map_add, dz]
    have hA0 : A (w, z w) = 0 := by simp [A]
    ext <;> simp [hA0]
  have hbij : ∀ s, ∀ w ∈ V, Bijective (fderiv ℝ (f s) (w, z w)) := fun s w hw => by
    have hi : Injective (fderiv ℝ (f s) (w, z w)) := by
      rw [injective_iff_map_eq_zero]
      intro δ hδ
      rw [hd s w hw δ, Prod.mk_eq_zero] at hδ
      obtain ⟨h1, h2⟩ := hδ
      rw [h1, map_zero, zero_add, mul_eq_zero] at h2
      have h3 := h2.resolve_left (Complex.exp_ne_zero _)
      rw [h3] at h1
      simp only [mul_zero, Complex.zero_re, zero_smul, smul_zero, add_zero] at h1
      rw [h1, map_zero, sub_zero] at h3
      exact Prod.ext h1 h3
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  have hat : ∀ s w, f s (w, z w) = (w, z w + s • (z' w - z w)) := fun s w => by
    simp [f, A]
  have hfix0 : ∀ (s : ℝ) (p : ℂ × ℂ), z' p.1 = z p.1 → ν' p.1 = ν p.1 → ℓ p.1 = 0 → f s p = p :=
    fun s p h1 h2 h3 => by simp [f, A, c, h1, h2, h3]
  have hfixf : ∀ s, ∀ p : ℂ × ℂ, p.1 ∈ V \ C → f s p = p := fun s p hp =>
    hfix0 s p (hoff p.1 hp).1 (hoff p.1 hp).2.1 (hoff p.1 hp).2.2
  set K := (fun w => (w, z w)) '' C₂
  have hK : IsCompact K := hC₂.image_of_continuousOn
    (continuousOn_id.prodMk (hz.continuousOn.mono hC₂V))
  obtain ⟨Θ, τ, hΘ, -, -, hΘZ, hτ, hτ0, hτ1, -, hev⟩ :=
    exists_supportedFamily_extending_fixing (f := f) hK
    (hV.prod isOpen_univ) (by rintro _ ⟨w, hw, rfl⟩; exact ⟨hC₂V hw, trivial⟩) hf
    (fun p _ => by simp [f]) (hO.inter (isOpen_interior.prod isOpen_univ (s := interior C₂)))
    ((hV.inter hC.isClosed.isOpen_compl).prod isOpen_univ) (fun s p hp => hfixf s p hp.1.1)
    (fun s _ => by
      rintro _ ⟨w, -, rfl⟩ _ ⟨w', -, rfl⟩ e
      rw [hat, hat] at e
      have := congrArg Prod.fst e
      simp only at this
      rw [this])
    (fun s _ => by rintro _ ⟨w, hw, rfl⟩; exact hbij s w (hC₂V hw))
    (fun s hs => by
      rintro _ ⟨w, hw, rfl⟩
      by_cases hwC : w ∈ C
      · exact Or.inl (by rw [hat]; exact ⟨hseg w hwC s hs, hCC₂ hwC, trivial⟩)
      · exact Or.inr ⟨⟨hC₂V hw, hwC⟩, trivial⟩)
    (A₀ := Prod.fst ⁻¹' Z) (hZ.preimage continuous_fst)
    (fun s _ p hp => hfix0 s p (hZoff p.1 ⟨hp.1, hp.2.1⟩).1 (hZoff p.1 ⟨hp.1, hp.2.1⟩).2.1
      (hZoff p.1 ⟨hp.1, hp.2.1⟩).2.2)
    (fun s _ => by
      rintro _ ⟨w, -, rfl⟩ hm
      rwa [hat] at hm)
  refine ⟨Θ, τ, C₂, hC₂, hC₂V,
    hΘ.mono (inter_subset_inter_right _ (prod_mono interior_subset Subset.rfl)),
    fun s p hp => hΘZ s p hp, hτ, hτ0, hτ1,
    fun w hw => ?_⟩
  by_cases hw2 : w ∈ C₂
  · have heq : Θ 1 =ᶠ[𝓝 (w, z w)] f 1 :=
      (eventually_nhdsSet_iff_forall.1 hev (w, z w) ⟨w, hw2, rfl⟩).mono fun y hy => by
        rw [hy 1, hτ1]
    refine ⟨fun t => ?_, ?_⟩
    · rw [(eventually_nhdsSet_iff_forall.1 hev (w, z w) ⟨w, hw2, rfl⟩).self_of_nhds t, hat]
    rw [heq.fderiv_eq, hd 1 w hw (ν w)]
    have h1 : (b w)⁻¹ * ((ν w).2 - fderiv ℝ z w (ν w).1) = 1 := inv_mul_cancel₀ (hne w hw)
    have h2 : (ν w).1 + (1 : ℝ) • (((1 : ℂ)).re • c w) = (ν' w).1 := by simp [c]
    rw [h1, h2, one_smul ℝ (ℓ w), show (ν w).2 - fderiv ℝ z w (ν w).1 = b w from rfl, ← hrot w hw]
    refine Prod.ext rfl ?_
    simp [dz, graphNormalPart]
  · obtain ⟨-, -, -, C', hC', hC'O, hid⟩ := hΘ
    have hnot : (w, z w) ∉ C' := fun h => hw2 (interior_subset (hC'O h).2.1)
    have heq : Θ 1 =ᶠ[𝓝 (w, z w)] id := by
      filter_upwards [hC'.isClosed.isOpen_compl.mem_nhds hnot] with y hy using hid 1 y hy
    obtain ⟨h1, h2, -⟩ := hoff w ⟨hw, fun h => hw2 (interior_subset (hCC₂ h))⟩
    refine ⟨fun t => ?_, ?_⟩
    · rw [hid t _ hnot, h1, sub_self, smul_zero, add_zero]
    rw [heq.fderiv_eq, fderiv_id, h2]
    rfl

/-- **Moving a graph and a field along it**, with all stages: over a smooth time `τ` from `0` to
`1` the family carries `(w, z w)` along the segment to `(w, z' w)`, so the images of the graph stay
graphs, and at the end `ν w` goes to `ν' w`. -/
theorem exists_supportedFamily_graphShear_path {V : Set ℂ} (hV : IsOpen V) {z z' ℓ : ℂ → ℂ}
    {ν ν' : ℂ → ℂ × ℂ} (hz : ContDiffOn ℝ ∞ z V) (hz' : ContDiffOn ℝ ∞ z' V)
    (hν : ContDiffOn ℝ ∞ ν V) (hν' : ContDiffOn ℝ ∞ ν' V) (hℓ : ContDiffOn ℝ ∞ ℓ V)
    (hne : ∀ w ∈ V, graphNormalPart z w (ν w) ≠ 0)
    (hrot : ∀ w ∈ V, graphNormalPart z' w (ν' w) =
      Complex.exp (ℓ w) * graphNormalPart z w (ν w))
    {C : Set ℂ} (hC : IsCompact C) (hCV : C ⊆ V)
    (hoff : ∀ w ∈ V \ C, z' w = z w ∧ ν' w = ν w ∧ ℓ w = 0)
    {O : Set (ℂ × ℂ)} (hO : IsOpen O)
    (hseg : ∀ w ∈ C, ∀ s ∈ Icc (0 : ℝ) 1, (w, z w + s • (z' w - z w)) ∈ O) :
    ∃ (Θ : ℝ → ℂ × ℂ → ℂ × ℂ) (τ : ℝ → ℝ) (C' : Set ℂ), IsCompact C' ∧ C' ⊆ V ∧
      IsSupportedFamily (O ∩ C' ×ˢ univ) Θ ∧ ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧ τ 1 = 1 ∧
      ∀ w ∈ V, (∀ t, Θ t (w, z w) = (w, z w + τ t • (z' w - z w))) ∧
        fderiv ℝ (Θ 1) (w, z w) (ν w) = ν' w := by
  obtain ⟨Θ, τ, C', h1, h2, h3, -, h⟩ :=
    exists_supportedFamily_graphShear_path_fixing hV hz hz' hν hν' hℓ hne hrot hC hCV hoff hO hseg
      (Z := ∅) isClosed_empty (fun _ hw => hw.1.elim)
  exact ⟨Θ, τ, C', h1, h2, h3, h⟩

/-- **Moving a graph and a field along it.**  The family ends with a diffeomorphism that carries
`(w, z w)` to `(w, z' w)` and `ν w` to `ν' w` for `w ∈ V`, and that moves points over a compact
subset of `V` only. -/
theorem exists_supportedFamily_graphShear {V : Set ℂ} (hV : IsOpen V) {z z' ℓ : ℂ → ℂ}
    {ν ν' : ℂ → ℂ × ℂ} (hz : ContDiffOn ℝ ∞ z V) (hz' : ContDiffOn ℝ ∞ z' V)
    (hν : ContDiffOn ℝ ∞ ν V) (hν' : ContDiffOn ℝ ∞ ν' V) (hℓ : ContDiffOn ℝ ∞ ℓ V)
    (hne : ∀ w ∈ V, graphNormalPart z w (ν w) ≠ 0)
    (hrot : ∀ w ∈ V, graphNormalPart z' w (ν' w) =
      Complex.exp (ℓ w) * graphNormalPart z w (ν w))
    {C : Set ℂ} (hC : IsCompact C) (hCV : C ⊆ V)
    (hoff : ∀ w ∈ V \ C, z' w = z w ∧ ν' w = ν w ∧ ℓ w = 0)
    {O : Set (ℂ × ℂ)} (hO : IsOpen O)
    (hseg : ∀ w ∈ C, ∀ s ∈ Icc (0 : ℝ) 1, (w, z w + s • (z' w - z w)) ∈ O) :
    ∃ (Θ : ℝ → ℂ × ℂ → ℂ × ℂ) (C' : Set ℂ), IsCompact C' ∧ C' ⊆ V ∧
      IsSupportedFamily (O ∩ C' ×ˢ univ) Θ ∧ ∀ w ∈ V, Θ 1 (w, z w) = (w, z' w) ∧
        fderiv ℝ (Θ 1) (w, z w) (ν w) = ν' w := by
  obtain ⟨Θ, τ, C', hC', hC'V, hΘ, -, -, hτ1, h⟩ :=
    exists_supportedFamily_graphShear_path hV hz hz' hν hν' hℓ hne hrot hC hCV hoff hO hseg
  exact ⟨Θ, C', hC', hC'V, hΘ, fun w hw =>
    ⟨by rw [(h w hw).1, hτ1, one_smul, add_sub_cancel], (h w hw).2⟩⟩

end Manifold

end
