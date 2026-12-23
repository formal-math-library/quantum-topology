/-
Blobs glued to themselves add no relation on the circle.
-/
import Canon.BlobComplex.Fields.Sanity
import Canon.BlobComplex.Glued
import Canon.Lemmas.BlobComplex.SkeinRelations
import Canon.Lemmas.BlobComplex.TwoArcs
import Canon.Models.QuantisationTheory.BlobSelfGlued.Loop

/-!
# Self-glued blobs on the circle

The field of a diagram with one blob glued to itself is a relation `u` on an interval with its
ends glued to one point.  A collar map on the second half of the interval is a relation on an
embedded arc; afterwards the last quarter is constant and `u` sits on the embedded rest.  So for
maps to a space, whatever the local relations, the one-blob diagrams on glued blobs span exactly
the relations of the skein module of the circle: in degree `0` both blob complexes have the same
homology.

## Main results

* `QuantisationTheory.BlobSelfGlued.gluedBlobLabels_one_le`: one glued blob on the circle gives
  skein relations.
* `QuantisationTheory.BlobSelfGlued.skeinRelations_le_iSup_gluedBlobLabels`: conversely, on any
  manifold.
* `QuantisationTheory.BlobSelfGlued.iSup_gluedBlobLabels_one`: the two agree on the circle.
-/

universe w

noncomputable section

open Set BlobComplex BlobComplex.ManifoldSanity BlobComplex.MapModel
open Finsupp (single)

namespace QuantisationTheory.BlobSelfGlued

/-- The first half of the interval, parametrised. -/
def low : C(unitInterval, unitInterval) :=
  ⟨fun s => ⟨(s : ℝ) / 2, by linarith [s.2.1], by linarith [s.2.2]⟩, by fun_prop⟩

/-- The second half of the interval, parametrised. -/
def high : C(unitInterval, unitInterval) :=
  ⟨fun s => ⟨(1 + (s : ℝ)) / 2, by linarith [s.2.1], by linarith [s.2.2]⟩, by fun_prop⟩

/-- The first half run at double speed, then constant at the end. -/
def hold : C(unitInterval, unitInterval) :=
  ⟨fun s => projIcc (0 : ℝ) 1 zero_le_one (2 * (s : ℝ)), continuous_projIcc.comp (by fun_prop)⟩

/-- The identity on the first half, the collar of `hold` on the second. -/
def squeeze : C(unitInterval, unitInterval) :=
  ⟨fun t => projIcc (0 : ℝ) 1 zero_le_one (max (t : ℝ) (2 * t - 1 / 2)),
    continuous_projIcc.comp (by fun_prop)⟩

theorem coe_hold (s : unitInterval) : (hold s : ℝ) = min 1 (2 * (s : ℝ)) := by
  show max (0 : ℝ) (min 1 _) = _
  exact max_eq_right (le_min zero_le_one (by linarith [s.2.1]))

theorem coe_squeeze (t : unitInterval) :
    (squeeze t : ℝ) = min 1 (max (t : ℝ) (2 * t - 1 / 2)) := by
  show max (0 : ℝ) (min 1 _) = _
  exact max_eq_right (le_min zero_le_one (t.2.1.trans (le_max_left _ _)))

theorem squeeze_low (s : unitInterval) : squeeze (low s) = low s := Subtype.ext <| by
  rw [coe_squeeze]
  show min 1 (max ((s : ℝ) / 2) (2 * (s / 2) - 1 / 2)) = s / 2
  rw [max_eq_left (by linarith [s.2.2]), min_eq_right (by linarith [s.2.2])]

theorem squeeze_high (s : unitInterval) : squeeze (high s) = high (hold s) := Subtype.ext <| by
  rw [coe_squeeze]
  show min 1 (max ((1 + (s : ℝ)) / 2) (2 * ((1 + s) / 2) - 1 / 2)) = (1 + (hold s : ℝ)) / 2
  rw [coe_hold, max_eq_right (by linarith [s.2.1])]
  rcases le_total (s : ℝ) (1 / 2) with h | h
  · rw [min_eq_right (by linarith), min_eq_right (by linarith)]; ring
  · rw [min_eq_left (by linarith), min_eq_left (by linarith)]; ring

theorem stretch_mem (t : unitInterval) :
    min (2 * (t : ℝ)) (min (t + 1 / 4) (t / 2 + 1 / 2)) ∈ unitInterval :=
  ⟨le_min (by linarith [t.2.1]) (le_min (by linarith [t.2.1]) (by linarith [t.2.1])),
    (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith [t.2.2]))⟩

/-- Slope `2` on the first quarter, `1` on the second, `1 / 2` on the second half. -/
def stretchFun : C(unitInterval, unitInterval) :=
  ⟨fun t => ⟨min (2 * (t : ℝ)) (min (t + 1 / 4) (t / 2 + 1 / 2)), stretch_mem t⟩, by fun_prop⟩

theorem bijective_stretchFun : Function.Bijective stretchFun := by
  refine ⟨StrictMono.injective fun s t h => ?_, fun s => ?_⟩
  · have h : (s : ℝ) < t := h
    show min (2 * (s : ℝ)) (min (s + 1 / 4) (s / 2 + 1 / 2)) <
      min (2 * (t : ℝ)) (min (t + 1 / 4) (t / 2 + 1 / 2))
    exact lt_min ((min_le_left _ _).trans_lt (by linarith)) (lt_min
      ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith)))
      ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))))
  rcases le_total (s : ℝ) (1 / 2) with h | h
  · refine ⟨⟨(s : ℝ) / 2, by linarith [s.2.1], by linarith [s.2.2]⟩, Subtype.ext ?_⟩
    show min (2 * ((s : ℝ) / 2)) (min (s / 2 + 1 / 4) (s / 2 / 2 + 1 / 2)) = s
    rw [min_eq_left (le_min (by linarith) (by linarith [s.2.1]))]
    ring
  · rcases le_total (s : ℝ) (3 / 4) with h' | h'
    · refine ⟨⟨(s : ℝ) - 1 / 4, by linarith, by linarith⟩, Subtype.ext ?_⟩
      show min (2 * ((s : ℝ) - 1 / 4)) (min (s - 1 / 4 + 1 / 4) ((s - 1 / 4) / 2 + 1 / 2)) = s
      rw [min_eq_left (by linarith : (s : ℝ) - 1 / 4 + 1 / 4 ≤ _),
        min_eq_right (by linarith)]
      ring
    · refine ⟨⟨2 * (s : ℝ) - 1, by linarith, by linarith [s.2.2]⟩, Subtype.ext ?_⟩
      show min (2 * (2 * (s : ℝ) - 1))
        (min (2 * s - 1 + 1 / 4) ((2 * s - 1) / 2 + 1 / 2)) = s
      rw [min_eq_right (by linarith : (2 * (s : ℝ) - 1) / 2 + 1 / 2 ≤ _),
        min_eq_right (by linarith)]
      ring

/-- The homeomorphism of the interval that takes the first half onto the first three quarters, so
that `squeeze` undoes it there. -/
def stretch : interval ≃ₜ interval :=
  (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective stretchFun bijective_stretchFun)
    stretchFun.continuous : unitInterval ≃ₜ unitInterval)

theorem coe_stretch_low (s : unitInterval) :
    ((show unitInterval from stretch (low s)) : ℝ) = min (s : ℝ) (s / 2 + 1 / 4) := by
  show min (2 * ((s : ℝ) / 2)) (min (s / 2 + 1 / 4) (s / 2 / 2 + 1 / 2)) = _
  rw [min_eq_left (by linarith [s.2.2] : (s : ℝ) / 2 + 1 / 4 ≤ s / 2 / 2 + 1 / 2),
    show 2 * ((s : ℝ) / 2) = s by ring]

theorem squeeze_stretch_low (s : unitInterval) :
    squeeze (show unitInterval from stretch (low s)) = s := Subtype.ext <| by
  rw [coe_squeeze, coe_stretch_low]
  rcases le_total (s : ℝ) (1 / 2) with h | h
  · rw [min_eq_left (by linarith : (s : ℝ) ≤ _), max_eq_left (by linarith),
      min_eq_right s.2.2]
  · rw [min_eq_right (by linarith : (s : ℝ) / 2 + 1 / 4 ≤ _), max_eq_right (by linarith),
      show 2 * ((s : ℝ) / 2 + 1 / 4) - 1 / 2 = s by ring, min_eq_right s.2.2]

theorem squeeze_stretch_high (s : unitInterval) :
    squeeze (show unitInterval from stretch (high s)) = 1 := Subtype.ext <| by
  have hv : ((show unitInterval from stretch (high s)) : ℝ) = 3 / 4 + (s : ℝ) / 4 := by
    show min (2 * ((1 + (s : ℝ)) / 2)) (min ((1 + s) / 2 + 1 / 4) ((1 + s) / 2 / 2 + 1 / 2)) = _
    rw [min_eq_right (by linarith [s.2.1] : ((1 + (s : ℝ)) / 2 / 2 + 1 / 2) ≤ _),
      min_eq_right (by linarith [s.2.1])]
    ring
  rw [coe_squeeze, hv, max_eq_right (by linarith [s.2.1]), min_eq_left (by linarith [s.2.1])]
  rfl

/-- Two copies of the interval, as two arcs. -/
def pairUp : interval.sum interval ≃ₜ twoPoints.prodInterval :=
  (pointArc.symm.sumCongr pointArc.symm).trans twoArcs

/-- The circle cut into the images of the two halves of the interval under `ψ`. -/
def arcs (ψ : interval ≃ₜ interval) (φ : circle ≃ₜ circle) :
    GluingSequence (interval.sum interval) circle :=
  .glue (joinArcs.precomp pairUp) (.glue (closeUp.precomp ψ) (.homeo φ))

theorem arcs_inl (ψ : interval ≃ₜ interval) (φ : circle ≃ₜ circle) (s : unitInterval) :
    (arcs ψ φ).proj (Sum.inl s) = φ (closeUp.proj (ψ (low s))) := by
  show φ (closeUp.proj (ψ (joinArcs.proj (false, s)))) = _
  congr 3
  apply Subtype.ext
  show ((if false = true then (1 : ℝ) else 0) + s) / 2 = (s : ℝ) / 2
  simp

theorem arcs_inr (ψ : interval ≃ₜ interval) (φ : circle ≃ₜ circle) (s : unitInterval) :
    (arcs ψ φ).proj (Sum.inr s) = φ (closeUp.proj (ψ (high s))) := by
  show φ (closeUp.proj (ψ (joinArcs.proj (true, s)))) = _
  congr 3

/-- The circle cut into halves, the second half first. -/
def swapped (φ : circle ≃ₜ circle) : GluingSequence (interval.sum interval) circle :=
  (GluingSequence.homeo (Homeomorph.sumComm interval interval)).append
    (arcs (Homeomorph.refl interval) φ)

theorem swapped_inl (φ : circle ≃ₜ circle) (s : unitInterval) :
    (swapped φ).proj (Sum.inl s) = φ (closeUp.proj (high s)) :=
  (GluingSequence.proj_homeo_append _ _ _).trans (arcs_inr (Homeomorph.refl interval) φ s)

theorem swapped_inr (φ : circle ≃ₜ circle) (s : unitInterval) :
    (swapped φ).proj (Sum.inr s) = φ (closeUp.proj (low s)) :=
  (GluingSequence.proj_homeo_append _ _ _).trans (arcs_inl (Homeomorph.refl interval) φ s)

/-- The interval closed up and moved by `φ`. -/
def loop (φ : circle ≃ₜ circle) : GluingSequence interval circle :=
  .glue closeUp (.homeo φ)

theorem injective_arcs_stretch (φ : circle ≃ₜ circle) :
    Function.Injective fun s => (arcs stretch φ).proj (Sum.inl s) := fun (s : unitInterval)
      (t : unitInterval) h => by
  change (arcs stretch φ).proj (Sum.inl s) = (arcs stretch φ).proj (Sum.inl t) at h
  rw [arcs_inl, arcs_inl] at h
  have hlt : ∀ u : unitInterval, ((show unitInterval from stretch (low u)) : ℝ) < 0 + 1 :=
      fun u => by
    rw [coe_stretch_low]; exact (min_le_right _ _).trans_lt (by linarith [u.2.2])
  have h' := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
    ⟨(show unitInterval from stretch (low s)).2.1, hlt s⟩
    ⟨(show unitInterval from stretch (low t)).2.1, hlt t⟩).1 (φ.injective h)
  rw [← squeeze_stretch_low s, ← squeeze_stretch_low t]
  exact congrArg squeeze (Subtype.ext h')

theorem injective_swapped (φ : circle ≃ₜ circle) :
    Function.Injective fun s => (swapped φ).proj (Sum.inl s) := fun (s : unitInterval)
      (t : unitInterval) h => by
  change (swapped φ).proj (Sum.inl s) = (swapped φ).proj (Sum.inl t) at h
  rw [swapped_inl, swapped_inl] at h
  have h' := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 1 / 4) (x := (1 + (s : ℝ)) / 2)
    (y := (1 + (t : ℝ)) / 2) ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
    ⟨by linarith [t.2.1], by linarith [t.2.2]⟩).1 (φ.injective h)
  exact Subtype.ext (by linarith)

variable {T : Type} [TopologicalSpace T] {K : Type w} [CommRing K]

/-- The circle has one boundary value. -/
theorem mem_withBoundary (c : (maps 1 T).Field circle.boundary)
    (v : (maps 1 T).LinearFields K circle) : v ∈ (maps 1 T).withBoundary K circle c :=
  (Finsupp.mem_supported K v).2 fun _ _ => MapField.ext fun p => isEmptyElim p

variable (U : (maps 1 T).LocalRelations K) (c : (maps 1 T).Field circle.boundary)

/-- Squeezing the second half of a loop onto its first half changes the loop by a relation on an
embedded arc. -/
theorem exists_squeezed (φ : circle ≃ₜ circle) (a : (maps 1 T).Field interval)
    (v : (maps 1 T).Field circle) (hv : ∀ t, v.1 (φ (closeUp.proj t)) = a.1 t) :
    ∃ v' : (maps 1 T).Field circle, (∀ t, v'.1 (φ (closeUp.proj t)) = a.1 (squeeze t)) ∧
      single v 1 - single v' 1 ∈ U.skeinRelations circle c := by
  have hends : a.1 (0 : unitInterval) = a.1 (1 : unitInterval) :=
    (hv _).symm.trans ((congrArg (fun p => v.1 (φ p)) closeUp_proj_ends).trans (hv _))
  have hs0 : squeeze 0 = 0 := Subtype.ext <| by
    rw [coe_squeeze]; norm_num
  have hs1 : squeeze 1 = 1 := Subtype.ext <| by
    rw [coe_squeeze]; norm_num
  obtain ⟨v₀, hv₀⟩ := (exists_glueMaps_iff closeUp
    (⟨a.1.comp squeeze, le_rfl⟩ : MapField 1 T interval)).2 fun _ => by
      show a.1 (squeeze 0) = a.1 (squeeze 1)
      rw [hs0, hs1, hends]
  refine ⟨(maps 1 T).map φ v₀, fun t => ?_, ?_⟩
  · exact (congrArg v₀.1 (φ.symm_apply_apply _)).trans (glueMaps_eq_some.1 hv₀ t)
  have hv' : ∀ t, ((maps 1 T).map φ v₀).1 (φ (closeUp.proj t)) = a.1 (squeeze t) := fun t =>
    (congrArg v₀.1 (φ.symm_apply_apply _)).trans (glueMaps_eq_some.1 hv₀ t)
  let x : (maps 1 T).Field interval := ⟨a.1.comp high, le_rfl⟩
  let y : (maps 1 T).Field interval := ⟨(a.1.comp high).comp hold, le_rfl⟩
  let r : (maps 1 T).Field interval := ⟨a.1.comp low, le_rfl⟩
  let e : (maps 1 T).Field point :=
    ⟨x.1.comp ((Manifold.boundaryIncl interval).comp FieldsSanity.shrink.incl), zero_le_one⟩
  let z : (maps 1 T).Field doubled := ⟨x.1.comp
    ⟨fun s : Icc (0 : ℝ) 2 => projIcc (0 : ℝ) 1 zero_le_one (s : ℝ),
      continuous_projIcc.comp continuous_subtype_val⟩, le_rfl⟩
  have hstep : (maps 1 T).IsCollarImage x y := by
    refine ⟨FieldsSanity.shrink, Nat.one_pos, e, z, glueMaps_eq_some.2 fun p => ?_,
      MapField.ext fun t => ?_⟩
    · rcases p with (t : unitInterval) | ⟨⟨⟩, (t : unitInterval)⟩
      · exact congrArg x.1 (projIcc_val zero_le_one t)
      · refine congrArg x.1 (Subtype.ext ?_)
        show max (0 : ℝ) (min 1 (1 + t)) = 1
        rw [min_eq_left (by linarith [t.2.1]), max_eq_right zero_le_one]
    · refine congrArg x.1 (congrArg (projIcc (0 : ℝ) 1 zero_le_one) ?_)
      show (((iccHomeoI (0 : ℝ) 2 two_pos).symm (show unitInterval from t) : Icc (0 : ℝ) 2) : ℝ) =
        2 * ((show unitInterval from t) : ℝ)
      rw [iccHomeoI_symm_apply_coe]
      ring
  have hbd : (maps 1 T).bd x = (maps 1 T).bd y := MapField.ext fun ⟨(t : unitInterval), ht⟩ => by
    have ht : t ∈ TopManifold.boundary 1 unitInterval := ht
    rw [TopManifold.boundary_unitInterval] at ht
    refine congrArg x.1 (show t = hold t from Subtype.ext ?_)
    rcases ht with rfl | rfl <;> rw [coe_hold] <;> norm_num
  have hrel := U.sub_mem_of_extendedIsotopic interval ConfigurationSanity.isBall_interval x y
    (Relation.EqvGen.rel _ _ ⟨hbd, Or.inr hstep⟩)
  have hx : (maps 1 T).glueAlong (swapped φ) ((maps 1 T).sumEquiv _ _ (x, r)) = some v :=
    (glueAlong_eq_some _ _ _).2 fun p => by
      rcases p with s | s
      · exact (congrArg v.1 (swapped_inl φ s)).trans (hv _)
      · exact (congrArg v.1 (swapped_inr φ s)).trans (hv _)
  have hy : (maps 1 T).glueAlong (swapped φ) ((maps 1 T).sumEquiv _ _ (y, r)) =
      some ((maps 1 T).map φ v₀) := (glueAlong_eq_some _ _ _).2 fun p => by
    rcases p with s | s
    · exact (congrArg _ (swapped_inl φ s)).trans
        ((hv' _).trans (congrArg a.1 (squeeze_high s)))
    · exact (congrArg _ (swapped_inr φ s)).trans
        ((hv' _).trans (congrArg a.1 (squeeze_low s)))
  refine Submodule.subset_span ⟨mem_withBoundary c _, interval, interval,
    ConfigurationSanity.isBall_interval, swapped φ, injective_swapped φ, _, _, r, hrel, ?_⟩
  simp [SystemOfFields.glueLinear, SystemOfFields.withField, Finsupp.mapDomain_sub, hx, hy]

/-- A relation on the interval with its ends glued is a skein relation of the circle. -/
theorem glueLinear_loop_mem (φ : circle ≃ₜ circle) {b : (maps 1 T).Field interval.boundary}
    {u : (maps 1 T).LinearFields K interval}
    (hu : u ∈ U.rel interval ConfigurationSanity.isBall_interval b) :
    (maps 1 T).glueLinear K (loop φ) u ∈ U.skeinRelations circle c := by
  classical
  have hub := U.rel_le interval _ b hu
  let e₀ : interval.boundary := endPoint 0 (Or.inl rfl) PUnit.unit
  let e₁ : interval.boundary := endPoint 1 (Or.inr rfl) PUnit.unit
  have hval : ∀ a : (maps 1 T).Field interval, (maps 1 T).bd a = b →
      a.1 (0 : unitInterval) = b.1 e₀ ∧ a.1 (1 : unitInterval) = b.1 e₁ := fun a ha => by
    subst ha; exact ⟨rfl, rfl⟩
  by_cases hb : b.1 e₀ = b.1 e₁
  · let r : (maps 1 T).Field interval := ⟨ContinuousMap.const _ (b.1 e₁), le_rfl⟩
    let Ψ := (maps 1 T).glueLinear K (arcs stretch φ) ∘ₗ (maps 1 T).withField K r
    have hΨ : Ψ u ∈ U.skeinRelations circle c := Submodule.subset_span
      ⟨mem_withBoundary c _, interval, interval, ConfigurationSanity.isBall_interval,
        arcs stretch φ, injective_arcs_stretch φ, b, u, r, hu, rfl⟩
    suffices hdiff : (maps 1 T).withBoundary K interval b ≤
        (U.skeinRelations circle c).comap ((maps 1 T).glueLinear K (loop φ) - Ψ) by
      simpa using add_mem (Submodule.mem_comap.1 (hdiff hub)) hΨ
    show Finsupp.supported K K _ ≤ _
    rw [Finsupp.supported_eq_span_single]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨h0, h1⟩ := hval a ha
    obtain ⟨v₀, hv₀⟩ := (exists_glueMaps_iff closeUp a).2 fun _ => (h0.trans hb).trans h1.symm
    have hv : ∀ t, ((maps 1 T).map φ v₀).1 (φ (closeUp.proj t)) = a.1 t := fun t =>
      (congrArg v₀.1 (φ.symm_apply_apply _)).trans (glueMaps_eq_some.1 hv₀ t)
    obtain ⟨v', hv', hmem⟩ := exists_squeezed U c φ a _ hv
    have e1 : (maps 1 T).glueAlong (loop φ) a = some ((maps 1 T).map φ v₀) :=
      (glueAlong_eq_some _ _ _).2 hv
    have e2 : (maps 1 T).glueAlong (arcs stretch φ) ((maps 1 T).sumEquiv _ _ (a, r)) = some v' :=
      (glueAlong_eq_some _ _ _).2 fun p => by
        rcases p with s | s
        · exact (congrArg v'.1 (arcs_inl stretch φ s)).trans
            ((hv' _).trans (congrArg a.1 (squeeze_stretch_low s)))
        · exact (congrArg v'.1 (arcs_inr stretch φ s)).trans
            ((hv' _).trans ((congrArg a.1 (squeeze_stretch_high s)).trans h1))
    show ((maps 1 T).glueLinear K (loop φ) - Ψ) (single a 1) ∈ U.skeinRelations circle c
    simpa [Ψ, SystemOfFields.glueLinear, SystemOfFields.withField, e1, e2] using hmem
  · suffices h0 : (maps 1 T).glueLinear K (loop φ) u = 0 by rw [h0]; exact zero_mem _
    refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun v hv => hb ?_)
    obtain ⟨a, ha, hav⟩ := (maps 1 T).exists_of_mem_support_glueLinear K hv
    obtain ⟨h0, h1⟩ := hval a ((Finsupp.mem_supported K u).1 hub ha)
    have hg := (glueAlong_eq_some (loop φ) a v).1 hav
    exact h0.symm.trans ((hg _).symm.trans
      ((congrArg (fun p => v.1 (φ p)) closeUp_proj_ends).trans ((hg _).trans h1)))

/-- A local relation glued along any decomposition of the circle from the ball and a rest is a
skein relation, whether the ball is embedded or glued to itself. -/
theorem glueLinear_withField_mem {P R : Manifold 1} (hP : P.IsBall)
    (d : GluingSequence (P.sum R) circle) {b : (maps 1 T).Field P.boundary}
    {u : (maps 1 T).LinearFields K P} (r : (maps 1 T).Field R) (hu : u ∈ U.rel P hP b) :
    (maps 1 T).glueLinear K d ((maps 1 T).withField K r u) ∈ U.skeinRelations circle c := by
  by_cases hinj : Function.Injective fun p => d.proj (Sum.inl p)
  · exact Submodule.subset_span
      ⟨mem_withBoundary c _, P, R, hP, d, hinj, b, u, r, hu, rfl⟩
  obtain ⟨hR, θ, φ, hθ⟩ := exists_loop hP d hinj
  have hu' : (maps 1 T).mapLinear K θ.symm u ∈
      U.rel interval ConfigurationSanity.isBall_interval
        ((maps 1 T).map (Manifold.boundaryMap θ.symm) b) :=
    U.map_rel P interval hP ConfigurationSanity.isBall_interval θ.symm b ▸
      Submodule.mem_map_of_mem hu
  have key : (maps 1 T).glueLinear K d ∘ₗ (maps 1 T).withField K r =
      (maps 1 T).glueLinear K (loop φ) ∘ₗ (maps 1 T).mapLinear K θ.symm := by
    refine Finsupp.lhom_ext fun a t => ?_
    have hsame : (maps 1 T).glueAlong d ((maps 1 T).sumEquiv P R (a, r)) =
        (maps 1 T).glueAlong (loop φ) ((maps 1 T).map θ.symm a) := Option.ext fun v => by
      refine (glueAlong_eq_some d _ v).trans (Iff.trans ?_ (glueAlong_eq_some (loop φ) _ v).symm)
      constructor
      · intro h s
        exact (congrArg v.1 (hθ s).symm).trans (h (Sum.inl (θ s)))
      · intro h p
        rcases p with p | p
        · obtain ⟨s, rfl⟩ := θ.surjective p
          exact (congrArg v.1 (hθ s)).trans (h s)
        · exact isEmptyElim p
    simp [SystemOfFields.glueLinear, SystemOfFields.withField, hsame]
  exact (LinearMap.congr_fun key u).symm ▸ glueLinear_loop_mem U c φ hu'

/-- The field of a diagram with one blob on the circle, the blob possibly glued to itself, is a
skein relation. -/
theorem gluedBlobLabels_one_le (B : Fin 1 → GluedBlob circle) :
    U.gluedBlobLabels circle c B ≤ U.skeinRelations circle c := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨-, -, M₀, h, y, -, -, rfl, htwig⟩
  obtain ⟨Z, P, R, d₁, d₂, e, hP, ⟨hstage, -, -⟩, hmem⟩ :=
    htwig 0 fun j => by rw [Subsingleton.elim j 0]; exact fun hs => hs.ne rfl
  set z := (maps 1 T).mapLinear K e.symm ((maps 1 T).glueLinear K d₁ y)
  set d : GluingSequence (P.sum R) circle := (GluingSequence.homeo e).append d₂
  have hz : (maps 1 T).glueLinear K h y = (maps 1 T).glueLinear K d z := by
    rw [SystemOfFields.LocalRelations.glueLinear_of_bind ((maps 1 T).glueAlong_stage hstage),
      LinearMap.comp_apply]
    have key : (maps 1 T).glueLinear K d ∘ₗ (maps 1 T).mapLinear K e.symm =
        (maps 1 T).glueLinear K d₂ := by
      refine Finsupp.lhom_ext fun a t => ?_
      simp [SystemOfFields.glueLinear, d, SystemOfFields.glueAlong_homeo_append,
        ← SystemOfFields.map_trans, SystemOfFields.map_refl]
    exact (LinearMap.congr_fun key _).symm
  obtain ⟨F, hF⟩ := (maps 1 T).exists_eq_sum_withField K z
  rw [SetLike.mem_coe, hz, hF, map_sum]
  refine Submodule.sum_mem _ fun r _ => ?_
  have hr : (maps 1 T).slice K r z ∈ ⨆ b, U.rel P hP b := (Submodule.mem_iInf _).1 hmem r
  generalize (maps 1 T).slice K r z = u at hr ⊢
  induction hr using Submodule.iSup_induction' with
  | mem b u hu => exact glueLinear_withField_mem U c hP d r hu
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | add u v _ _ hu hv => rw [map_add, map_add]; exact add_mem hu hv

/-- Every skein relation is a sum of fields of diagrams with one glued blob. -/
theorem skeinRelations_le_iSup_gluedBlobLabels {n : ℕ} {S : SystemOfFields (n + 1)}
    (U : S.LocalRelations K) (M : Manifold (n + 1)) (c : S.Field M.boundary) :
    U.skeinRelations M c ≤ ⨆ B : Fin 1 → GluedBlob M, U.gluedBlobLabels M c B := by
  refine (U.skeinRelations_le_iSup M c).trans (iSup_le fun B => Submodule.span_le.2 ?_)
  rintro x ⟨hc, -, M₀, h, y, -, hy, hx, htwig⟩
  obtain ⟨Z, P, R, d₁, d₂, e, hP, ⟨hstage, -, -, -⟩, hmem⟩ :=
    htwig 0 fun j => by rw [Subsingleton.elim j 0]; exact fun hs => hs.ne rfl
  refine Submodule.mem_iSup_of_mem (fun _ => parametrisations fun p => d₂.proj (e (Sum.inl p)))
    (Submodule.subset_span ⟨hc, fun i j _ => Subsingleton.elim i j, M₀, h, y, fun _ => ?_, hy,
      hx, fun _ _ => ?_⟩)
  · exact ⟨Z, P, R, d₁, d₂, e, hstage, hP, rfl⟩
  · exact ⟨Z, P, R, d₁, d₂, e, hP, ⟨hstage, hP, rfl⟩, hmem⟩

/-- On the circle the boundaries in degree `0` of the blob complex of glued blobs are the skein
relations: blobs glued to themselves add none. -/
theorem iSup_gluedBlobLabels_one :
    ⨆ B : Fin 1 → GluedBlob circle, U.gluedBlobLabels circle c B = U.skeinRelations circle c :=
  le_antisymm (iSup_le (gluedBlobLabels_one_le U c))
    (skeinRelations_le_iSup_gluedBlobLabels U circle c)

end QuantisationTheory.BlobSelfGlued

end
