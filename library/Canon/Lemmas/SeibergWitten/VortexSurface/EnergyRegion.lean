/-
Trajectories of bounded energy for the monopole data of a contact form.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.NearPairs
import Canon.Lemmas.SeibergWitten.VortexSurface.NearEnergies

/-!
# Trajectories of bounded energy

For the monopole data of a contact form and a large perturbation, the monopoles whose energy is at
most `L` are gauge transforms of those of finitely many generators, and these are nondegenerate. So
a trajectory whose energy is at most `L` at early times tends to one of them at minus infinity.

## Main results

* `SeibergWitten.VortexSurface.IsVortexFamily.eventually_isMorse`: the functional is Morse where the
  energy is at most `L`.
* `SeibergWitten.VortexSurface.IsVortexFamily.eventually_exists_tendsToField_atBot`: the limits at
  minus infinity.
-/

open EmbeddedContact EmbeddedContact.Flat Filter Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {v : Y → Fin 3 → ℝ} {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ c : ℝ} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {g : ℕ → ℂ → ℝ}
  {x : ℝ → GeneratorBelow α Γ L → MonopoleFloer.Field Y} {k : GeneratorBelow α Γ L → ℤ}

/-- The pairs whose energy is at most `L`. -/
theorem IsReebPath.isRegion_setOf (hP : IsReebPath P o α v) (r L : ℝ) :
    IsRegion (P.datum r).isLocalFrameOn (P.datum r).field
      {x : MonopoleFloer.Field Y | IsSmoothField x ∧ reebEnergy P α c x ≤ L} := by
  constructor
  · intro g hg x hx
    exact ⟨isSmoothField_gaugeField (contMDiff_direction _ _ (P.datum r).contMDiff_field
      (P.datum r).field_ne_zero) hg hx.1, (hP.reebEnergy_gaugeField hx.1 hg r).trans_le hx.2⟩
  · intro y hy h
    refine ⟨hy, le_of_forall_pos_le_add fun ε hε => ?_⟩
    obtain ⟨C, hC, h1⟩ := hP.exists_abs_reebEnergy_sub_le (c := c)
    obtain ⟨A, hA, h2⟩ := exists_norm_le_fieldNorm (P.datum r).isLocalFrameOn
    obtain ⟨x, hx, hxs, h3⟩ := h 2 (ε / (C * (A + 1))) (by positivity)
    have h4 := h1 x y hxs hy _ fun p => (h2 _ (isSmoothField_sub hxs hy) p).1
    have h0 : 0 ≤ fieldNorm (P.datum r).frame 2 (x - y) := Real.sqrt_nonneg _
    have h5 : C * (A * fieldNorm (P.datum r).frame 2 (x - y)) ≤ ε :=
      calc _ ≤ C * ((A + 1) * (ε / (C * (A + 1)))) := by
            gcongr
            linarith
        _ = ε := by field_simp
    have h6 : reebEnergy P α c x ≤ L := hx.2
    have h7 := (abs_le.1 h4).1
    linarith

/-- **The functional is Morse** where the energy is at most `L`, for large perturbations. -/
theorem IsVortexFamily.eventually_isMorse [Finite (GeneratorBelow α Γ L)]
    (hP : IsReebPath P o α' v) (hx : IsVortexFamily P α' v c T g x k) : ∀ᶠ r in atTop,
    IsMorse (P.datum r).isLocalFrameOn (P.datum r).field (P.datum r).perturbation
      {y : MonopoleFloer.Field Y | IsSmoothField y ∧ reebEnergy P α' c y ≤ L} := by
  filter_upwards [eventually_all.2 hx.eventually_isMonopole, hx.eventually_existsUnique,
    hP.eventually_lt_reebEnergy (c := c) L] with r h1 h2 h3
  refine ⟨hP.isRegion_setOf r L, fun y hy h4 => ?_⟩
  obtain ⟨m, ⟨h, hh, rfl⟩, -⟩ := h2 y ⟨h4, fun h0 => (h3 y h4 h0).not_ge hy.2⟩ hy.2
  have hu := (P.datum r).contMDiff_field
  have hu0 := (P.datum r).field_ne_zero
  exact IsMorseAt.gaugeField hu hu0 (P.datum r).isTame ((h1 m).1.isMorseAt hu hu0 (P.datum r).isTame
    (h1 m).2.1) hh

/-- **Trajectories of finite energy** begin at a monopole of a generator, if the energy of their
connections is at most `L` at early times and the perturbation is large. -/
theorem IsVortexFamily.eventually_exists_tendsToField_atBot [Finite (GeneratorBelow α Γ L)]
    (hP : IsReebPath P o α' v) (hx : IsVortexFamily P α' v c T g x k) : ∀ᶠ r in atTop,
    ∀ (y : ℝ → MonopoleFloer.Field Y) (b E : ℝ), IsSmoothFamily y →
      (∀ t ≤ b, timeDeriv 1 y t = -gradient (P.datum r).isLocalFrameOn (P.datum r).field
        (P.datum r).perturbation (y t) ∧ reebEnergy P α' c (y t) ≤ L) →
      (∀ a ≤ b, ∫ t in a..b, fieldNorm (P.datum r).frame 0 (timeDeriv 1 y t) ^ 2 ≤ E) →
        ∃ m, ∃ g ∈ gaugeGroup Y, TendsToField (P.datum r).frame atBot y
          (gaugeField (P.datum r).isLocalFrameOn (P.datum r).field g (x r m)) := by
  filter_upwards [hx.eventually_isMorse hP, hx.eventually_existsUnique,
    hP.eventually_lt_reebEnergy (c := c) L] with r h1 h2 h3 y b E hy hyL hE
  have hs := isSmoothField_slice hy
  obtain ⟨δ, -, h4⟩ := h1.exists_tendsToField_atBot (P.datum r).contMDiff_field
    (P.datum r).field_ne_zero (P.datum r).isTame
  obtain ⟨w, hw, hyw, -⟩ := h4 y b E fun a _ =>
    ⟨⟨⟨hy, fun t ht => (hyL t ht.2).1⟩, fun t ht => ⟨hs t, (hyL t ht.2).2⟩⟩, hE a ‹_›⟩
  have hwL : reebEnergy P α' c w ≤ L := by
    refine ((hP.isRegion_setOf (c := c) r L).mem_of_near w hw.smooth fun k ε hε => ?_).2
    obtain ⟨t, h5, h6⟩ := (((tendsToField_iff (P.datum r).isLocalFrameOn hs hw.smooth).1 hyw
      k).eventually_le_const hε).and (eventually_le_atBot b) |>.exists
    exact ⟨y t, ⟨hs t, (hyL t h6).2⟩, hs t, h5⟩
  obtain ⟨m, ⟨h, hh, rfl⟩, -⟩ := h2 w ⟨hw, fun h0 => (h3 w hw h0).not_ge hwL⟩ hwL
  exact ⟨m, h, hh, hyw⟩

end SeibergWitten.VortexSurface
