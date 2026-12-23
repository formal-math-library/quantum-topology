/-
The counts at the ends of a path off the wall agree.
-/
import Canon.Lemmas.SeibergWitten.Invariance.Assembly
import Canon.Lemmas.SeibergWitten.Invariance.Kernel
import Canon.Lemmas.SeibergWitten.Invariance.ResidualAction
import Canon.Lemmas.SeibergWitten.Invariance.Sign.Ends
import Canon.Lemmas.SeibergWitten.Reduction.SameDirection

/-!
# The count is the same at both ends of a path

A path of data off the wall between two suitable perturbations gives equal counts: the parity
signs of the zeros on the slice are the signs of the monopoles they are carried to, and their sum
is the same at both ends.

## Main results

* `SeibergWitten.PathData.count_eq`: equality of the counts at the ends.
* `SeibergWitten.exists_count_eq_of_two_le_bettiNumber`: invariance for two frames of one
  orientation and homologous fields when `b₁ ≥ 2`.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
  Manifold.FrameHodge
  SymmetricFamilyCount
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- **The counts at the ends of a path agree.** -/
theorem PathData.count_eq (P : PathData he u) (hE : finrank ℝ E = 3)
    (hfs : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      fun p : ℝ × M => frameMatrix he (P.frame p.1) p.2 i j)
    (hpos : ∀ t x, (frameMatrix he (P.frame t) x).PosDef) {k : ℕ}
    (hP : ∀ t, P.pert t ∈ restrictedPerturbations (P.isFrame t) (P.field t) k) {a b : ℝ}
    (hab : a < b) (ha : IsSuitable (P.isFrame a) (P.field a) k (P.pert a))
    (hb : IsSuitable (P.isFrame b) (P.field b) k (P.pert b)) {n n' : ℤ}
    (hn : IsMonopoleCount (P.isFrame a) (P.field a) (P.pert a) n)
    (hn' : IsMonopoleCount (P.isFrame b) (P.field b) (P.pert b) n') : n = n' := by
  obtain ⟨J, JD, hskew, hcube, hlift, hJ, -⟩ :=
    exists_slicePhase he (contMDiff_direction he u P.base_regular.1 P.base_regular.2)
      fun x => sum_direction_sq he u (P.base_regular.2 x)
  obtain ⟨m, h, hh, horth, hexp⟩ := exists_harmonic_basis he
  obtain ⟨_, _, U, A, π, hL, hA, hincl, -, hU, him, horb, -⟩ :=
    exists_residualAction hE he P.base_regular hh horth hexp hskew hcube hJ
  have hgauge : ∀ g : residualGauge he, ∃ γ : M → ℂ, IsGaugeTransformation he γ ∧
      (∀ x : coclosedSlice he, IsGaugeImage he u γ x.1 (g • x).1) ∧
      ∀ y, ⇑(U g y : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
        fun x => spinorRightMul (spinorSMul (direction he u x) (starRingEnd ℂ (γ x)) 1)
          ((y : Lp TripleSpace 2 (frameVolume e)) x) :=
    fun g => ⟨_, isGaugeTransformation_of_smooth he g.2.1 fun x => Circle.norm_coe _, him g, hU g⟩
  obtain ⟨Ta, hTa⟩ := exists_configurationTransport he (P.isFrame a)
  obtain ⟨Tb, hTb⟩ := exists_configurationTransport he (P.isFrame b)
  obtain ⟨Ra, hRa, hRa', hca⟩ := P.exists_slice_representatives hE a ha.2.2.1 hTa
  obtain ⟨Rb, hRb, hRb', hcb⟩ := P.exists_slice_representatives hE b hb.2.2.1 hTb
  have hnd : ∀ z : ℝ × coclosedSlice he, P.family z = 0 → z.1 = a ∨ z.1 = b →
      ∃ c' : Configuration (P.isFrame z.1), (∀ᵐ x ∂frameVolume (P.frame z.1),
        c'.1 x = transportJet he (P.frame z.1) x (z.2.1.1 x)) ∧
      IsNondegenerate (P.isFrame z.1) (P.field z.1) (P.pert z.1) c' := by
    rintro ⟨t, x⟩ hz (rfl | rfl)
    · exact ⟨Ta x.1, hTa x.1, (ha.2.1 (Ta x.1)
        ((P.family_eq_zero_iff_isMonopole hE (z := (_, x)) (hTa x.1)).1 hz)).2⟩
    · exact ⟨Tb x.1, hTb x.1, (hb.2.1 (Tb x.1)
        ((P.family_eq_zero_iff_isMonopole hE (z := (_, x)) (hTb x.1)).1 hz)).2⟩
  have hsum := P.sum_paritySign_eq hE hJ hlift hL hA hincl hgauge hP
    (fun x y => (horb x y).1) hfs hab (fun z hz ht => by
      obtain ⟨c', hc', hd⟩ := hnd z hz ht
      exact fun w r h1 h2 =>
        PathData.eq_zero_of_spaceDeriv_add_phase P hJ hc' hd hE hz h1 h2) hRa hRb hRa' hRb'
  have hsa : ∀ r ∈ Ra, paritySign (sliceIncl he) J (spaceDeriv P.family) (a, 0) ((a, r), 0, 1) =
      monopoleSign (P.isFrame a) (P.field a) (Ta r.1) := fun r hr => by
    have h0 := (P.family_eq_zero_iff_isMonopole hE (z := (a, r)) (hTa r.1)).1 (hRa r hr)
    exact P.paritySign_eq_monopoleSign hE hJ hskew hcube hlift a (z := (a, r)) (hRa r hr) (hpos a)
      (hTa r.1) (ha.2.1 _ h0).2
  have hsb : ∀ r ∈ Rb, paritySign (sliceIncl he) J (spaceDeriv P.family) (a, 0) ((b, r), 0, 1) =
      monopoleSign (P.isFrame b) (P.field b) (Tb r.1) := fun r hr => by
    have h0 := (P.family_eq_zero_iff_isMonopole hE (z := (b, r)) (hTb r.1)).1 (hRb r hr)
    exact P.paritySign_eq_monopoleSign hE hJ hskew hcube hlift a (z := (b, r)) (hRb r hr) (hpos b)
      (hTb r.1) (hb.2.1 _ h0).2
  rw [(hca n).1 hn, (hcb n').1 hn', ← Finset.sum_congr rfl hsa, ← Finset.sum_congr rfl hsb]
  exact hsum

/-- **The count does not depend on the metric and the perturbation when `b₁ ≥ 2`.** -/
theorem exists_count_eq_of_two_le_bettiNumber (hE : finrank ℝ E = 3)
    (hb : 2 ≤ AlgebraicTopology.bettiNumber 1 M)
    {e' : Fin 3 → (x : M) → TangentSpace I x} (he' : IsLocalFrameOn I E ∞ e' univ)
    (hdet : ∀ x, 0 < (frameMatrix he e' x).det)
    {u' : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0)
    (hu' : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)))
    (hu'0 : ∀ x, u' x ≠ 0) (huu' : SmoothEulerStructure.Homologous I u u') {k : ℕ}
    {η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : IsSuitable he u k η) (hη' : IsSuitable he' u' k η') :
    ∃ n : ℤ, (∀ m : ℤ, IsMonopoleCount he u η m ↔ m = n) ∧
      ∀ m : ℤ, IsMonopoleCount he' u' η' m ↔ m = n := by
  refine exists_count_eq_of_posDef_of_direction hE he he' hdet hu hu0 hu' hu'0 huu' hη hη'
    fun e'' he'' u'' η'' hpos hdir hη'' n n' hn hn' => ?_
  obtain ⟨P, hfs, hp, hP, h1, h2, h3, h4, h5, h6⟩ := exists_pathData hE hb he hu hu0 he'' hpos
    hη''.2.2.2.1 hη''.2.2.2.2 (funext hdir) hη.1 hη''.1
  have key : ∀ {f g : Fin 3 → (x : M) → TangentSpace I x} {hf : IsLocalFrameOn I E ∞ f univ}
      (hg : IsLocalFrameOn I E ∞ g univ) {v w : (x : M) → TangentSpace I x}
      {ζ ξ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}, g = f → w = v → ξ = ζ →
      ∀ {m : ℤ}, IsSuitable hf v k ζ → IsMonopoleCount hf v ζ m →
        IsSuitable hg w k ξ ∧ IsMonopoleCount hg w ξ m := by
    rintro f g hf hg v w ζ ξ rfl rfl rfl m hs hc
    exact ⟨hs, hc⟩
  obtain ⟨ha, hca⟩ := key (P.isFrame 0) h1 h2 h3 hη hn
  obtain ⟨hb', hcb⟩ := key (P.isFrame 1) h4 h5 h6 hη'' hn'
  exact P.count_eq hE hfs hp hP one_pos ha hb' hca hcb

end SeibergWitten
