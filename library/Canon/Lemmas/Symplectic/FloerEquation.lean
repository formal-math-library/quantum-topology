/-
The rigid strips between Lagrangian submanifolds are solutions of Floer's equation.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Canon.Lemmas.Checks.HeegaardFloer.HolomorphicStrips
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Bounds.Confinement
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Canon.Lemmas.FloerAnalysis.TR.DiskSpace
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Kahler

/-!
# Floer's equation

Floer's equation for maps `v` of the strip `ℝ × [0, 1]` is `∂v/∂σ + I_τ ∂v/∂τ = 0`.  The edge of
time `0` goes to the first Lagrangian submanifold, that of time `1` to the second, and `v` tends to
common points for `σ → -∞` and `σ → +∞`.  The strips of `EmbeddedKahler.rigidStrips` are maps of the
closed disk.  Read on the strip they are the solutions of this equation.

## Main results

* `EmbeddedKahler.mem_rigidStrips_iff`: the rigid strips.
* `EmbeddedKahler.IsRegularPath.existsUnique_isCutOutWithIndex`: all solutions for a regular path.
* `EmbeddedKahler.IsFloerPath.exists_isCompact_forall_isFloerStrip`: the solutions for an admissible
  path lie in one compact set.
-/

open Checks.HolomorphicStrips FloerAnalysis Filter HeegaardFloer Manifold Set
open scoped ContDiff Topology

noncomputable section

namespace EmbeddedKahler

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {L₀ L₁ : Set X}
  {x y : X}

/-- The map `v` of the strip **solves Floer's equation** `∂v/∂σ + I_τ ∂v/∂τ = 0`, with the edge of
time `0` in `L₀` and that of time `1` in `L₁`, from `x` at `-∞` to `y` at `+∞`. -/
structure IsFloerStrip (I : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (L₀ L₁ : Set X) (x y : X)
    (v : ℝ × ℝ → X) : Prop where
  continuousOn : ContinuousOn v (univ ×ˢ Icc 0 1)
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v (univ ×ˢ Ioo 0 1)
  equation : ∀ p ∈ univ ×ˢ Ioo (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v p (1, 0) +
    I p.2 (v p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v p (0, 1)) = 0
  mem : ∀ σ : ℝ, v (σ, 0) ∈ L₀ ∧ v (σ, 1) ∈ L₁
  tendsto_atBot : Tendsto v (atBot ×ˢ 𝓟 (Icc 0 1)) (𝓝 x)
  tendsto_atTop : Tendsto v (atTop ×ˢ 𝓟 (Icc 0 1)) (𝓝 y)

private theorem add_apply_neg_eq_zero_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] (j : F →L[ℝ] F) (hj : ∀ c, j (j c) = -c) {a b : F} :
    b + j (-a) = 0 ↔ a + j b = 0 := by
  rw [map_neg, add_neg_eq_zero]
  exact ⟨fun h => by rw [h, hj, add_neg_cancel], eq_apply_of_add_apply_eq_zero j hj⟩

/-- The strip of Heegaard Floer theory in the coordinates of Floer's equation. -/
def turnStrip : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (1 - p.2, p.1)
  invFun p := (p.2, 1 - p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- **Floer's equation** in the coordinates of Heegaard Floer theory. -/
theorem isFloerStrip_comp_turnStrip_iff {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (z : X) (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) z),
      J s z (J s z v) = -v) {f : ℝ × ℝ → X} :
    IsFloerStrip (fun τ => J (1 - τ)) L₀ L₁ x y (f ∘ turnStrip) ↔
      IsHolomorphicStrip J L₀ L₁ x y f := by
  have hA : ContDiff ℝ ∞ turnStrip := contDiff_const.sub contDiff_snd |>.prodMk contDiff_fst
  have hB : ContDiff ℝ ∞ turnStrip.symm := contDiff_snd.prodMk (contDiff_const.sub contDiff_fst)
  have hA' (p : ℝ × ℝ) : HasFDerivAt turnStrip
      ((-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
    refine HasFDerivAt.prodMk ?_ hasFDerivAt_fst
    simpa using (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_sub (1 : ℝ)
  have hf : (f ∘ turnStrip) ∘ turnStrip.symm = f := funext fun p => by simp
  have m1 : MapsTo turnStrip (univ ×ˢ Icc 0 1) strip := fun p hp =>
    ⟨⟨sub_nonneg.2 hp.2.2, sub_le_self _ hp.2.1⟩, mem_univ _⟩
  have m2 : MapsTo turnStrip.symm strip (univ ×ˢ Icc 0 1) := fun p hp =>
    ⟨mem_univ _, sub_nonneg.2 hp.1.2, sub_le_self _ hp.1.1⟩
  have m3 : MapsTo turnStrip (univ ×ˢ Ioo 0 1) (Ioo 0 1 ×ˢ univ) := fun p hp =>
    ⟨⟨sub_pos.2 hp.2.2, sub_lt_self _ hp.2.1⟩, mem_univ _⟩
  have m4 : MapsTo turnStrip.symm (Ioo 0 1 ×ˢ univ) (univ ×ˢ Ioo 0 1) := fun p hp =>
    ⟨mem_univ _, sub_pos.2 hp.1.2, sub_lt_self _ hp.1.1⟩
  have key (hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ f (Ioo 0 1 ×ˢ univ)) {p : ℝ × ℝ}
      (hp : p ∈ univ ×ˢ Ioo (0 : ℝ) 1) :
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (f ∘ turnStrip) p (1, 0) +
          J (1 - p.2) ((f ∘ turnStrip) p)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (f ∘ turnStrip) p (0, 1)) = 0 ↔
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) f (turnStrip p) (1, 0) +
          J (turnStrip p).1 (f (turnStrip p))
            (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) f (turnStrip p) (0, 1)) = 0 := by
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) f (turnStrip p) :=
      (hs.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds (m3 hp))).mdifferentiableAt (by simp)
    have hc (a : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (f ∘ turnStrip) p a =
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) f (turnStrip p) (-a.2, a.1) := by
      rw [mfderiv_comp p hd (hA' p).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
        (hA' p).fderiv]
      rfl
    have h2 : ((-(1 : ℝ), (0 : ℝ)) : ℝ × ℝ) = -(1, 0) := by simp
    simp only [hc, neg_zero]
    rw [h2]
    exact (congrArg (fun c : Fin d → ℂ => _ + J (turnStrip p).1 (f (turnStrip p)) c = 0)
      (map_neg _ _)).to_iff.trans (add_apply_neg_eq_zero_iff (J (turnStrip p).1 _)
        (hJ _ (Ioo_subset_Icc_self (m3 hp).1) _))
  have hl (l : Filter ℝ) {z : X} : Tendsto (f ∘ turnStrip) (l ×ˢ 𝓟 (Icc 0 1)) (𝓝 z) ↔
      Tendsto f (comap Prod.snd l ⊓ 𝓟 strip) (𝓝 z) := by
    have h : l ×ˢ 𝓟 (Icc 0 1) = comap turnStrip (comap Prod.snd l ⊓ 𝓟 strip) := by
      rw [comap_inf, comap_comap, comap_principal, Filter.prod_eq_inf, comap_principal]
      congr 2
      ext p
      simp [turnStrip, strip, and_comm]
    rw [h, tendsto_comap'_iff (by simp [turnStrip.surjective.range_eq])]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hs := h.contMDiffOn.comp hB.contMDiff.contMDiffOn m4
    rw [hf] at hs
    exact
      { continuousOn := hf ▸ h.continuousOn.comp turnStrip.symm.continuous.continuousOn m2
        apply_one_mem := fun t => by simpa [turnStrip] using (h.mem t).1
        apply_zero_mem := fun t => by simpa [turnStrip] using (h.mem t).2
        tendsto_atBot := (hl atBot).1 h.tendsto_atBot
        tendsto_atTop := (hl atTop).1 h.tendsto_atTop
        contMDiffOn := hs
        equation := fun p hp => by
          have := (key hs (m4 ⟨hp, mem_univ p.2⟩)).1 (h.equation _ (m4 ⟨hp, mem_univ p.2⟩))
          rwa [Homeomorph.apply_symm_apply] at this }
  · exact
      { continuousOn := h.continuousOn.comp turnStrip.continuous.continuousOn m1
        contMDiffOn := h.contMDiffOn.comp hA.contMDiff.contMDiffOn m3
        equation := fun p hp => (key h.contMDiffOn hp).2 (h.equation _ (m3 hp).1)
        mem := fun t => by simpa [turnStrip] using ⟨h.apply_one_mem t, h.apply_zero_mem t⟩
        tendsto_atBot := (hl atBot).2 h.tendsto_atBot
        tendsto_atTop := (hl atTop).2 h.tendsto_atTop }

/-- A map of the disk, read on the strip in the coordinates of Floer's equation. -/
def floerStrip (u : C(Metric.closedBall (0 : ℂ) 1, X)) : ℝ × ℝ → X :=
  stripForm u ∘ turnStrip

variable {u w : C(Metric.closedBall (0 : ℂ) 1, X)}

omit [ChartedSpace (Fin d → ℂ) X] in
/-- The translates of a disk are those of its strip along the line. -/
theorem isTranslate_iff_floerStrip [T2Space X] : IsTranslate u w ↔
    ∃ c : ℝ, ∀ σ, ∀ τ ∈ Icc (0 : ℝ) 1, floerStrip w (σ, τ) = floerStrip u (σ + c, τ) := by
  refine isTranslate_iff.trans (exists_congr fun c => ⟨fun h σ τ hτ => ?_, fun h p hp => ?_⟩)
  · exact h ⟨⟨sub_nonneg.2 hτ.2, sub_le_self _ hτ.1⟩, mem_univ _⟩
  · simpa [floerStrip, turnStrip] using h p.2 (1 - p.1) ⟨sub_nonneg.2 hp.1.2, sub_le_self _ hp.1.1⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- A disk is holomorphic exactly when its strip solves Floer's equation. -/
theorem isFloerStrip_floerStrip_iff (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (h : IsWhitneyDisk L₀ L₁ x y u) :
    IsFloerStrip (fun τ => J (1 - τ)) L₀ L₁ x y (floerStrip u) ↔
      u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J L₀ L₁ x y (Quot.mk _ ⟨u, h⟩) :=
  (isFloerStrip_comp_turnStrip_iff hJ.1).trans
    ⟨fun hf => ⟨hJ, h, rfl, isHolomorphicDisk_of_strip hJ.1 (fun _ _ => rfl) hf.contMDiffOn
      fun z hz => hf.equation z hz.1⟩, isHolomorphicStrip_of_mem_moduliSpace⟩

/-- **The rigid strips are solutions of Floer's equation** for the path `I_τ = J_{1-τ}`, those that
are cut out transversally with index one, up to translations of `σ`. -/
theorem mem_rigidStrips_iff [T2Space X] (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    {O : Set C(Metric.closedBall (0 : ℂ) 1, X)} :
    O ∈ rigidStrips J L₀ L₁ x y ↔ ∃ (u : C(Metric.closedBall (0 : ℂ) 1, X))
      (h : IsWhitneyDisk L₀ L₁ x y u),
      IsFloerStrip (fun τ => J (1 - τ)) L₀ L₁ x y (floerStrip u) ∧
        IsCutOutWithIndex J (Quot.mk _ ⟨u, h⟩) u 1 ∧
        O = {w | ∃ c : ℝ, ∀ σ, ∀ τ ∈ Icc (0 : ℝ) 1,
          floerStrip w (σ, τ) = floerStrip u (σ + c, τ)} := by
  simp only [← isTranslate_iff_floerStrip]
  constructor
  · rintro ⟨φ, ⟨v, hv, rfl⟩, u, hu, h⟩
    obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq hu
    have hm := translate_mem_moduliSpace hv τ
    obtain ⟨-, hW, rfl, -⟩ := id hm
    exact ⟨_, hW, (isFloerStrip_floerStrip_iff hJ hW).2 hm, h, hu.setOf_eq.symm⟩
  · rintro ⟨u, hW, hF, h, rfl⟩
    exact ⟨_, ⟨u, (isFloerStrip_floerStrip_iff hJ hW).1 hF, rfl⟩, u, .refl u, h⟩

/-- A solution of Floer's equation between common points is the strip of exactly one disk, and this
disk is holomorphic. -/
theorem IsFloerStrip.exists_mem_moduliSpace [T2Space X] {v : ℝ × ℝ → X}
    (hv : IsFloerStrip (fun τ => J (1 - τ)) L₀ L₁ x y v)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hx : x ∈ L₀ ∩ L₁) (hy : y ∈ L₀ ∩ L₁) :
    ∃ φ : WhitneyClass L₀ L₁ x y, ∃ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J L₀ L₁ x y φ,
      ∀ w, EqOn (floerStrip w) v (univ ×ˢ Icc 0 1) ↔ w = u := by
  have hf : IsHolomorphicStrip J L₀ L₁ x y (v ∘ turnStrip.symm) :=
    (isFloerStrip_comp_turnStrip_iff hJ.1).1 (by
      rwa [Function.comp_assoc, turnStrip.symm_comp_self])
  have he (w : C(Metric.closedBall (0 : ℂ) 1, X)) : EqOn (floerStrip w) v (univ ×ˢ Icc 0 1) ↔
      EqOn (stripForm w) (v ∘ turnStrip.symm) strip := by
    refine ⟨fun h p hp => ?_, fun h p hp => ?_⟩
    · rw [Function.comp_apply, ← h ⟨mem_univ _, sub_nonneg.2 hp.1.2, sub_le_self _ hp.1.1⟩]
      simp [floerStrip]
    · simpa [floerStrip] using h (x := turnStrip p)
        ⟨⟨sub_nonneg.2 hp.2.2, sub_le_self _ hp.2.1⟩, mem_univ _⟩
  obtain ⟨u, ⟨⟨φ, hu⟩, huv⟩, -⟩ := existsUnique_mem_moduliSpace hJ hx hy hf
  refine ⟨φ, u, hu, fun w => (he w).trans ⟨fun hw => StripPath.stripArc_injective
    (ContinuousMap.ext fun t => ContinuousMap.ext fun s => ?_), fun h => h ▸ huv⟩⟩
  rw [StripPath.stripArc_eq_stripForm, StripPath.stripArc_eq_stripForm, hw ⟨s.2, mem_univ _⟩,
    huv ⟨s.2, mem_univ _⟩]

section Embedded

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : X → E} {L₀ L₁ : Set E}
  {v : ℝ × ℝ → X}

/-- **For a regular path** each solution of Floer's equation between common points is the strip of
exactly one disk, and this disk is cut out transversally. -/
theorem IsRegularPath.existsUnique_isCutOutWithIndex (hJ : IsRegularPath ι J L₀ L₁)
    (hx : ι x ∈ L₀ ∩ L₁) (hy : ι y ∈ L₀ ∩ L₁)
    (hv : IsFloerStrip (fun τ => J (1 - τ)) (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y v) :
    ∃! u : C(Metric.closedBall (0 : ℂ) 1, X), EqOn (floerStrip u) v (univ ×ˢ Icc 0 1) ∧
      ∃ (h : IsWhitneyDisk (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y u) (n : ℕ),
        IsCutOutWithIndex J (Quot.mk _ ⟨u, h⟩) u n := by
  have := hJ.1.2.2.2.1.isEmbedding.t2Space
  obtain ⟨φ, u, hu, h⟩ := hv.exists_mem_moduliSpace hJ.1.1 hx hy
  obtain ⟨-, hW, rfl, -⟩ := id hu
  exact ⟨u, ⟨(h u).2 rfl, hW, hJ.2.2 x hx y hy _ u hu⟩, fun w hw => (h w).1 hw.1⟩

/-- **The maximum principle.**  For an admissible path and compact Lagrangian submanifolds all
holomorphic disks lie in one compact set. -/
theorem IsFloerPath.exists_isCompact_forall_mem [FiniteDimensional ℂ E] (hJ : IsFloerPath ι J)
    (h₀ : IsCompact L₀) (h₁ : IsCompact L₁) : ∃ K : Set X, IsCompact K ∧
      ∀ (x y : X) (φ : WhitneyClass (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y),
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y φ, ∀ z, u z ∈ K := by
  obtain ⟨K, hK, hst⟩ := SeidelSmith.exists_eq_complexStructure hJ
  obtain ⟨R, hR⟩ := FurtherTheory.SymplecticKhovanov.exists_norm_holomorphicDisk_le hJ.2.2.2 hK hst
    (h₀.union h₁).isBounded
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have he : Topology.IsClosedEmbedding ι := ⟨hJ.2.2.2.1.isEmbedding, hJ.2.2.2.2.1⟩
  exact ⟨_, he.isCompact_preimage (isCompact_closedBall 0 R), fun x y φ u ⟨_, hu, _, hol⟩ z =>
    mem_closedBall_zero_iff.2 (hR u hol (fun w hw =>
      (le_total 0 (w : ℂ).re).imp (hu.2.2.1 w hw) (hu.2.2.2 w hw)) z)⟩

/-- **All solutions of Floer's equation** for an admissible path and compact Lagrangian submanifolds
lie in one compact set. -/
theorem IsFloerPath.exists_isCompact_forall_isFloerStrip [FiniteDimensional ℂ E]
    (hJ : IsFloerPath ι J) (h₀ : IsCompact L₀) (h₁ : IsCompact L₁) : ∃ K : Set X, IsCompact K ∧
      ∀ x y v, IsFloerStrip (fun τ => J (1 - τ)) (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y v →
        MapsTo v (univ ×ˢ Icc 0 1) K := by
  have := hJ.2.2.2.1.isEmbedding.t2Space
  have hι := hJ.2.2.2.1.isEmbedding.continuous
  obtain ⟨K, hK, h⟩ := hJ.exists_isCompact_forall_mem h₀ h₁
  refine ⟨K, hK, fun x y v hv p hp => ?_⟩
  have hl {l : Filter ℝ} [l.NeBot] {z : X} (hz : Tendsto v (l ×ˢ 𝓟 (Icc 0 1)) (𝓝 z)) :
      ι z ∈ L₀ ∩ L₁ :=
    ⟨(h₀.isClosed.preimage hι).mem_of_tendsto (hz.comp (tendsto_id.prodMk (tendsto_principal.2
      (.of_forall fun _ => left_mem_Icc.2 zero_le_one)))) (.of_forall fun σ => (hv.mem σ).1),
    (h₁.isClosed.preimage hι).mem_of_tendsto (hz.comp (tendsto_id.prodMk (tendsto_principal.2
      (.of_forall fun _ => right_mem_Icc.2 zero_le_one)))) (.of_forall fun σ => (hv.mem σ).2)⟩
  obtain ⟨φ, u, hu, huv⟩ := hv.exists_mem_moduliSpace hJ.1 (hl hv.tendsto_atBot)
    (hl hv.tendsto_atTop)
  rw [← (huv u).2 rfl hp]
  have hz : HeegaardFloer.stripMap ((turnStrip p).1 + (turnStrip p).2 * Complex.I) ∈
      Metric.closedBall (0 : ℂ) 1 := StripDisc.stripMap_mem_closedBall (by
    simpa [turnStrip] using And.symm hp.2)
  exact mem_of_eq_of_mem (StripDisc.diskExtension_apply hz) (h x y φ u hu ⟨_, hz⟩)

end Embedded

end EmbeddedKahler
