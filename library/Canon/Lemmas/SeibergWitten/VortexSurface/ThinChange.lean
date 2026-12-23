/-
Thin changes of a contact form hardly change the levels of the monopole complexes.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Turn
import Canon.Lemmas.MonopoleFloer.Levels.PeriodInvariance
import Canon.Lemmas.MonopoleFloer.Levels.SlowClose
import Canon.Lemmas.SeibergWitten.VortexSurface.HighReducibles
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebPathExists
import Canon.Lemmas.SeibergWitten.VortexSurface.ThinPath
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedComplexes
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedPath

/-!
# Thin changes and levels

A contact form is changed in thin tubes around closed orbits.  The complexes of the old and of the
new form are close to each other, for large multiples of the Reeb field.  First the field of the
spin-c structure is turned, then the frame, and then the metric follows the contact form.

## Main result

* `SeibergWitten.VortexSurface.IsReebPath.eventually_isClose`
-/

open EmbeddedContact EmbeddedContact.Flat Filter Manifold MonopoleFloer MonopoleFloer.LevelComplex
open FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {v : Y → Fin 3 → ℝ} {P : DataPath Y} {N : ℕ}

/-- Data on a path with a factor, read in the opposite orientation. -/
private theorem datum_opposite_eq {Q P : DataPath Y} {r s t : ℝ}
    (hf : Q.frame s = P.frame t) (hd : Q.direction = P.direction) (hv : r • Q.form s = P.form t) :
    (Q.opposite.scale r).datum s = P.opposite.datum t :=
  DataPath.datum_eq (congrArg (fun e i y => -e i y) hf) hd hv

/-- **Thin changes** of the contact form hardly change the levels. -/
theorem IsReebPath.eventually_isClose (hP : IsReebPath P o α v) {c : ℝ}
    (hc : IsZeroEnergy P α v c) (hN : (P.datum 0).HasDegreePeriod N)
    (hN0 : (P.datum 0).HasDegreePeriod 0 → N = 0) {ι : Type} [Finite ι]
    {Ψ : ι → ℝ × ℂ → Y} {T ρ : ι → ℝ} {H : ι → ℝ × ℂ → ℝ} (hT : ∀ i, 0 < T i)
    (hΨ : ∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    {k g : Y → ℍ[ℝ]} (hk : IsUnitHomotopic k) (hg : IsUnitHomotopic g)
    (hkΨ : ∀ i t, turnedFrame k (P.frame 0) 0 (Ψ i (t, 0)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (1, 0) ∧
      turnedFrame k (P.frame 0) 1 (Ψ i (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, 1) ∧
      turnedFrame k (P.frame 0) 2 (Ψ i (t, 0)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, Complex.I)) (C a : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (P' : DataPath Y)
      (α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) (v' : Y → Fin 3 → ℝ) (c' : ℝ),
      IsReebPath P' o α' v' → IsZeroEnergy P' α' v' c' →
      IsThinChange Ψ k g C δ P P' α α' v v' →
      ∀ S : Set ℤ, S.Finite → ∀ᶠ r in atTop, ∃ δ > 0, ∀ K ∈ reebComplexes P N c r δ,
        ∀ K' ∈ reebComplexes P' N c' r δ, IsClose S a η K K' := by
  borelize Y
  -- the turned data
  have hh := hk.mul hg
  set h : Y → ℍ[ℝ] := fun y => k y * g y
  set n : Y → Fin 3 → ℝ := fun y => imVec (star (h y) * imQ (P.direction y) * h y)
  have hnq (y : Y) : imQ (n y) = star (h y) * imQ (P.direction y) * h y := imQ_conjVec _ _
  have hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n :=
    imVecCLM.contMDiff.comp (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (contMDiff_star_quaternion hh.contMDiff)
        (imQCLM.contMDiff.comp P.contMDiff_direction)) hh.contMDiff)
  have hn0 (y : Y) : n y ≠ 0 := fun h0 => P.direction_ne_zero y <| by
    have h1 := congrArg norm (hnq y)
    rw [norm_mul, norm_mul, norm_star, hh.norm_eq, one_mul, mul_one, h0,
      show imQ 0 = 0 from map_zero imQCLM, norm_zero] at h1
    rw [← imVec_imQ (P.direction y), norm_eq_zero.1 h1.symm]
    exact map_zero imVecCLM
  obtain ⟨P₁, hP₁, hf₁, hd₁, -⟩ := exists_isReebPath_of_isReebFrame hP.isReebFrame hn hn0
  obtain ⟨he₂, h₂, -⟩ := isReebFrame_turnedFrame hP.isReebFrame hk.contMDiff hk.norm_eq
  set v₂ : Y → Fin 3 → ℝ := fun y => imVec (star (k y) * imQ (v y) * k y)
  obtain ⟨P₂, hP₂, hf₂, hd₂, c₂, hc₂⟩ := exists_isReebPath_of_isReebFrame h₂ hn hn0
  have hf : P₁.frame = P.frame := funext fun t => by rw [hP₁.frame_eq, hP.frame_eq, hf₁]
  have hp : P₁.form = P.form := funext fun t => funext fun y => by rw [hP₁.form_eq, hP.form_eq]
  have hper (Q : DataPath Y) (hQ : Q.direction = n) (t : ℝ) : (Q.datum t).HasDegreePeriod N :=
    hasPeriod_of_conjugate hh.contMDiff hh.norm_eq (fun y => by rw [hQ, hnq]) hN
  have hper0 (Q : DataPath Y) (hQ : Q.direction = n) (t : ℝ) (h0 : (Q.datum t).HasDegreePeriod 0) :
      N = 0 := by
    refine hN0 (hasPeriod_of_conjugate hh.star.contMDiff hh.star.norm_eq (fun y => ?_) h0)
    have h1 : h y * star (h y) = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hh.norm_eq, one_mul,
        Quaternion.coe_one]
    have h2 : h y * (star (h y) * imQ (P.direction y) * h y) * star (h y) =
        h y * star (h y) * imQ (P.direction y) * (h y * star (h y)) := by simp only [mul_assoc]
    rw [hQ, hnq, star_star, h2, h1, one_mul, mul_one]
  -- the path of turned frames
  obtain ⟨Q₁, l₁, K₁, hQ₁, hQ₁n, hQ₁0, hQ₁1, hQ₁v, hQ₁v'⟩ := exists_isSlow_turnedFrame hP₁ hk
  obtain ⟨s₁, hs₁, H₁⟩ := DataPath.exists_isClose_of_isSlow (Y := Y) (N := N) K₁ a (|c₂| + 1)
    (by positivity : 0 < η / 3)
  replace H₁ := H₁ _ l₁ (hQ₁.mono hs₁.le) (fun r => hper (Q₁.opposite.scale r) (hQ₁n.trans hd₁))
    fun r => hper0 (Q₁.opposite.scale r) (hQ₁n.trans hd₁)
  -- the path of the thin change
  obtain ⟨K₂, hK₂⟩ := exists_isSlow_of_isFrameChange h₂ hT hΨ hd hkΨ hn hn0 C
  obtain ⟨s₂, hs₂, H₂⟩ := DataPath.exists_isClose_of_isSlow (Y := Y) (N := N) K₂ a (|c₂| + 1)
    (by positivity : 0 < η / 3)
  have hE := hc₂.eventually_abs_sub_le hP₂ hT hΨ hd (by rwa [hf₂]) C hs₂
  filter_upwards [hK₂ s₂ hs₂, hE] with δ h3 h4 P' α' v' c' hP' hc' hth
  have hd' : P'.direction = n := funext fun y => by
    rw [← imVec_imQ (P'.direction y), hth.imQ_direction]
  have hch := hth.isFrameChange
  obtain ⟨Q₂, l₂, hQ₂, hQ₂n, hQ₂0, hQ₂1, hQ₂v, hQ₂v'⟩ := h3 _ _ α' v' hP'.isReebFrame hch
  have h5 := h4 P' α' v' c' hP' hc' (hd'.trans hd₂.symm) (by rwa [hf₂])
  intro S hS
  obtain ⟨r₁, H₁⟩ := H₁ S hS
  obtain ⟨r₂, H₂⟩ := H₂ _ l₂ hQ₂ (fun r => hper (Q₂.opposite.scale r) hQ₂n)
    (fun r => hper0 (Q₂.opposite.scale r) hQ₂n) S hS
  have h6 := hc.tendsto_sub_turnShift hP hf hp hh (fun y => by rw [hd₁, hnq]) hP₂ hk.contMDiff
    hk.norm_eq hf₂ (hd₂.trans hd₁.symm) hc₂
  obtain ⟨M, hM⟩ := hS.bddAbove
  filter_upwards [eventually_ge_atTop r₁, eventually_ge_atTop r₂,
    h6 (Metric.closedBall_mem_nhds _ (lt_min one_pos hs₁)), eventually_ge_atTop (M + 4 : ℝ),
    eventually_gt_atTop 0, hP₁.eventually_hasHighReducibles,
    hQ₂.eventually_hasHighReducibles (isCompact_singleton (x := 0))] with r hr₁ hr₂ h7 hrM hr h8 h9
  set c₁ := c - (Real.pi * r)⁻¹ * turnShift P.opposite P₁.opposite h r
  replace h7 : |c₁ - c₂| ≤ min 1 s₁ := h7
  obtain ⟨δ₀, hδ₀, A₀⟩ := exists_isClose_conjugate (P := P.opposite) (P' := P₁.opposite) (N := N)
    (κ := (Real.pi * r)⁻¹) (c := c) (m := ⌊r⌋) (congrArg (fun e t i y => -e t i y) hf) hp hh
    (fun y => (congrArg imQ (congrFun hd₁ y)).trans (hnq y)) hS r a (fun h0 => ⟨hN0 <|
      hasPeriod_of_conjugate (P := P.opposite) (h := fun _ => 1) contMDiff_const
        (fun _ => norm_one) (fun y => by rw [star_one, one_mul, mul_one]; rfl)
        (SliceDatum.hasDegreePeriod_zero_iff.2 h0), fun k hk => by
          have h1 : (k : ℝ) ≤ M := by exact_mod_cast hM hk
          exact Int.le_floor.2 (by push_cast; linarith)⟩) (by positivity)
    (by positivity : 0 < η / 3)
  obtain ⟨δ₁, hδ₁, A₁⟩ := H₁ r hr₁ c₁ c₂
    (by linarith [abs_sub_abs_le_abs_sub c₁ c₂, h7.trans (min_le_left _ _)])
    (by rw [abs_sub_comm]; exact h7.trans (min_le_right _ _))
  obtain ⟨δ₂, hδ₂, A₂⟩ := H₂ r hr₂ c₂ c' (by linarith) h5
  -- the data at the ends of the two paths
  have e₁ : (Q₁.opposite.scale r).datum 0 = P₁.opposite.datum r := datum_opposite_eq
    (hQ₁0.trans (hP₁.frame_eq r).symm) hQ₁n (by
      rw [hQ₁v]
      exact funext fun y => (hP₁.form_eq r y).symm)
  have e₂ : (Q₁.opposite.scale r).datum 1 = (Q₂.opposite.scale r).datum 0 :=
    DataPath.datum_eq (congrArg (fun e i y => -e i y) (hQ₁1.trans ((congrArg _ hf₁).trans
      hQ₂0.symm))) (hQ₁n.trans (hd₁.trans hQ₂n.symm))
      (congrArg (r • ·) ((funext hQ₁v').trans hQ₂v.symm))
  have e₃ : (Q₂.opposite.scale r).datum 1 = P'.opposite.datum r := datum_opposite_eq
    (hQ₂1.trans (hP'.frame_eq r).symm) (hQ₂n.trans hd'.symm) (by
      rw [hQ₂v']
      exact funext fun y => (hP'.form_eq r y).symm)
  rw [e₁, e₂] at A₁
  rw [e₃] at A₂
  refine ⟨min δ₀ δ₂, lt_min hδ₀ hδ₂, fun K hK K' hK' => ?_⟩
  have hmono (D : SliceDatum) {κ c : ℝ} := D.monotone_complexes κ c ⌊r⌋ N ℤ
  obtain ⟨X₁, hX₁⟩ := DataPath.complexes_nonempty (P := P₁.opposite) (N := N) (R := ℤ)
    (κ := fun _ => (Real.pi * r)⁻¹) (c := fun _ => c₁) (m := (⌊·⌋)) (hper P₁.opposite hd₁ r) h8
    (lt_min hδ₀ hδ₁)
  obtain ⟨X₂, hX₂⟩ := DataPath.complexes_nonempty (P := Q₂.opposite.scale r) (N := N) (R := ℤ)
    (κ := fun _ => (Real.pi * r)⁻¹) (c := fun _ => c₂) (m := fun _ => ⌊r⌋)
    (hper (Q₂.opposite.scale r) hQ₂n 0) (h9 0 rfl) (lt_min hδ₁ hδ₂)
  have B₀ := A₀ K (hmono _ (min_le_left _ _) hK) X₁ (hmono _ (min_le_left _ _) hX₁)
  have B₁ := A₁ X₁ (hmono _ (min_le_right _ _) hX₁) X₂ (hmono _ (min_le_left _ _) hX₂)
  have B₂ := A₂ X₂ (hmono _ (min_le_right _ _) hX₂) K' (hmono _ (min_le_right _ _) hK')
  have h10 : 0 ≤ η / 3 := by positivity
  exact (B₀.trans h10 (by positivity) (B₁.trans h10 h10 B₂)).mono subset_rfl le_rfl (by linarith)

end SeibergWitten.VortexSurface
