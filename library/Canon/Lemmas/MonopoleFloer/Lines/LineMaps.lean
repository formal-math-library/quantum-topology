/-
The degrees of the maps of a line between two data, and their relation to the action.
-/
import Canon.Lemmas.MonopoleFloer.Complex.Cancel
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.MonopoleFloer.Levels.HighClasses
import Canon.Lemmas.MonopoleFloer.Levels.Nearby
import Canon.Lemmas.MonopoleFloer.Lines.Degrees
import Canon.Lemmas.MonopoleFloer.Lines.Holonomy
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Action
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Homotopies

/-!
# The maps of a line

A line between two data with flat connections has maps between the complexes of all regular
perturbations of the data.  All of them change the degree by the same number.  They commute with the
actions up to a homotopy.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.IsMapOf.map_differential`: chain maps.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.exists_hasDegree`: the degree of the maps.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.exists_action_sub_eq`: the maps and the actions.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Manifold MonopoleFloer Filter Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The dimension is unique. -/
private theorem hasDimension_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {𝒯 : Theory T V W} {Λ Φ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Problem 𝒯 Λ Φ}
    {z : Λ × (M → V)} {n n' : ℤ} (h : P.HasDimension z n) (h' : P.HasDimension z n') : n = n' := by
  obtain ⟨L, hL, -, rfl⟩ := h
  obtain ⟨L', hL', -, rfl⟩ := h'
  rw [hL.eq hL']

/-- For finite sets of generators both maps of a matrix are the same. -/
theorem mapOfMatrix_eq_matrixEndomorphism {R G : Type*} [CommRing R] [Finite G]
    (k : G → G → R) : AdmissibleFloer.mapOfMatrix k = matrixEndomorphism k :=
  Finsupp.lhom_ext' fun _ => LinearMap.ext_ring <| Finsupp.ext fun b =>
    (AdmissibleFloer.mapOfMatrix_single_apply ..).trans ((one_mul _).trans
      (matrixEndomorphism_single_apply (toFinite _) b).symm)

namespace SpincBundle.Continuation.IsMapOf

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {N N' : CountedDatum} {W : S.Continuation N N'} {Q : Equation T}
  {B B' : Set (M → PairSpace)} {F : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ)}
  (hF : IsMapOf W Q B F)
include hF

theorem mono (hB : B ⊆ B') : IsMapOf W Q B' F :=
  let ⟨P, hr, hP, ⟨η, hη, h1⟩, h2⟩ := hF
  ⟨P, hr, hP, ⟨η, hB hη, h1⟩, h2⟩

/-- The maps of an equation are **chain maps**. -/
theorem map_differential (hE : finrank ℝ E = 4) (x : N.CriticalClass →₀ ℤ) :
    F (N.differential x) = N'.differential (F x) := by
  obtain ⟨P, hr, -, -, rfl⟩ := hF
  have h1 : P.IsRegularOver W (fun _ _ => ()) univ 1 :=
    hr.of_withLimits one_le_two hr.hasRegularEnds fun x => ⟨x, rfl⟩
  exact (LinearMap.congr_fun (differential_comp_map hE h1) x).symm

/-- An entry of a continuation map comes from a monopole of dimension zero. -/
theorem exists_isAsymptotic {a : N.CriticalClass} {b : N'.CriticalClass}
    (h : F (.single a 1) b ≠ 0) :
    ∃ (P : S.Family Unit) (v : M → PairSpace) (x : MonopoleFloer.Field N.Slice)
      (y : MonopoleFloer.Field N'.Slice), P.IsAdapted W.toEnd ∧
      (∀ z, ((P.metric ()).toFun z).PosDef) ∧ a.IsRepresentedBy x ∧ b.IsRepresentedBy y ∧
      IsAsymptotic W.toEnd v (Sum.rec (fun _ => x) fun _ => y) ∧
      (P.problem fun _ _ => ()).HasDimension ((), v) 0 := by
  obtain ⟨P, hP, hPo, -, rfl⟩ := hF
  have hC := S.theory.isCondition_of_contDiff (f := fun _ : Unit => ()) contDiff_const
  have := N'.isRegular.finite_criticalClass
  obtain ⟨l, v, hv, hz, hd⟩ := exists_isSolution_of_entries_ne_zero
    (hP := hP.hasRegularEnds.toIsCylindrical) (U := univ) (a := a) (b := b) fun h1 => h
      ((AdmissibleFloer.mapOfMatrix_single_apply _ _ _ _).trans ((one_mul _).trans h1))
  obtain ⟨w, hwf, hw, z, hzr, hzw⟩ := W.exists_isAsymptotic_of_mem_withLimits isRegular_slices
    hPo.isCylindrical.hasEnds hz hv
  exact ⟨P, w, z (.inl ()), z (.inr ()), hPo.isCylindrical.hasEnds.isAdapted, hPo.posDef (),
    hzr (.inl ()), hzr (.inr ()), (funext (Sum.rec (fun _ => rfl) fun _ => rfl) :
      (Sum.rec (fun _ => z (.inl ())) fun _ => z (.inr ())) = z) ▸ hzw,
    (P.isGaugeInvariant_problem hC).hasDimension hz.isField hwf hw hd⟩

end SpincBundle.Continuation.IsMapOf

namespace SliceDatum.Line

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The degree of the maps** of a line. -/
theorem exists_hasDegree {D D' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} (V : D.Line D' f f')
    (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (hf' : HasFlatConnection D'.isLocalFrameOn D'.field) : ∃ m : ℤ, ∀ {c : D.Change}
      {c' : D'.Change} {h : c.datum.IsRegular} {h' : c'.datum.IsRegular} {d d' Q B F},
      SpincBundle.Continuation.IsMapOf (N := h.counted d) (N' := h'.counted d') (V.change c c').ends
          Q B F →
        MonopoleFloer.HasDegree (fun a : c.datum.CriticalClass => c.datum.degree a.1)
          (fun b : c'.datum.CriticalClass => c'.datum.degree b.1 + m) 0 F := by
  obtain ⟨m, hm⟩ := V.exists_hasDimension
  obtain ⟨k₀, hk₀⟩ := D.exists_hasFlow FarTopology.InstantonClosed.zero_mem_symmOps
  obtain ⟨k₁, hk₁⟩ := D'.exists_hasFlow FarTopology.InstantonClosed.zero_mem_symmOps
  refine ⟨k₁ - k₀ - m, ?_⟩
  intro c c' h h' d d' Q B F hF a
  refine (Finsupp.mem_supported' _ _).2 fun b hb => of_not_not fun h0 => hb ?_
  obtain ⟨P, v, x, y, hP, hG, hx, hy, hv, hd⟩ := hF.exists_isAsymptotic h0
  have hC := V.bundle.theory.isCondition_of_contDiff (f := fun _ : Unit => ()) contDiff_const
  have h1 := hasDimension_unique (hm c c' (P := P) hP hG hC (h.isNondegenerate hx.isMonopole)
    (h'.isNondegenerate hy.isMonopole) (hasDegree_of_isRepresentedBy (D := c.datum) hf hk₀ hx)
    (hasDegree_of_isRepresentedBy (D := c'.datum) hf' hk₁ hy) hv) hd
  rw [add_sub_cancel_right] at h1
  show c'.datum.degree b.1 + (k₁ - k₀ - m) = c.datum.degree a.1 + 0
  linarith

/-- **The maps of a line and the actions** commute up to a homotopy. -/
theorem exists_action_sub_eq {N N' : CountedDatum} {f : N.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    {f' : N'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {V : N.Line N'.toSliceDatum f f'} {Q B F}
    (hF : SpincBundle.Continuation.IsMapOf V.ends Q B F) {p p'}
    (σ : {σ // IsGenericSection N.isLocalFrameOn N.field N.perturbation p σ})
    (σ' : {σ // IsGenericSection N'.isLocalFrameOn N'.field N'.perturbation p' σ}) :
    ∃ H : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ),
      F ∘ₗ matrixEndomorphism (fun a b : N.CriticalClass => integralCut N.orientation σ a b) -
        matrixEndomorphism (fun a b : N'.CriticalClass => integralCut N'.orientation σ' a b) ∘ₗ F =
          N'.differential ∘ₗ H + H ∘ₗ N.differential := by
  obtain ⟨P, hP, hPo, -, rfl⟩ := hF
  have := N.isRegular.finite_criticalClass
  have := N'.isRegular.finite_criticalClass
  obtain ⟨H, hH, -⟩ := SpincBundle.Continuation.exists_map_action_sub_eq (W := V.ends) (by simp) hPo
    hP (fun A A' _ _ ht ht' => V.exists_isSection A A' ht ht') σ σ'
  exact ⟨H, by simpa only [mapOfMatrix_eq_matrixEndomorphism] using hH⟩

end SliceDatum.Line

end FurtherProofs.MonopoleKnot
