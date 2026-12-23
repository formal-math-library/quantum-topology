/-
Diagrams that no gluing map reaches.
-/
import Canon.BlobComplex.Action
import Canon.Lemmas.BlobComplex.CircleGluing
import Canon.Lemmas.QuantisationTheory.BlobGlue.SignedChains
import Canon.Lemmas.FieldTheoryResults.BlobAction.EmptySummand
import Mathlib.Topology.UnitInterval

/-!
# The gluing maps are far from being onto

Every blob of a glued diagram has lifts to the manifold that is cut open, so a diagram with a
blob that crosses the seam lies outside the images of all the gluing maps together.  On the
circle, glued from the interval, the whole circle cut at a point other than the seam is such a
blob.

## Main results

* `QuantisationTheory.BlobGlue.gen_notMem_iSup_range_blobGlue`: a diagram with a blob without lift
  is outside the sum of the images.
* `QuantisationTheory.BlobGlue.not_exists_lift_cut`: the circle cut off the seam has no lift.
* `QuantisationTheory.BlobGlue.iSup_range_blobGlue_closeUp_ne_top`: gluing the ends of the interval
  is not onto, whatever the boundary values on the seam.
-/

open BlobComplex BlobComplex.SystemOfFields BlobComplex.SystemOfFields.LocalRelations
  BlobComplex.ManifoldSanity FieldTheoryResults.BlobAction Topology

universe w

noncomputable section

namespace QuantisationTheory.BlobGlue

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : S.LocalRelations K)

/-- A diagram with a non-zero label, one of whose blobs has a parametrisation without lift, is
outside the sum of the images of the gluing maps over all boundary values that glue to `c`. -/
theorem gen_notMem_iSup_range_blobGlue {X W : Manifold (n + 1)} (g : Gluing X W)
    (c : S.Field W.boundary) {m : ℕ} {B : Fin m → GluedBlob W} {x : S.LinearFields K W}
    (hx : x ∈ U.gluedBlobLabels W c B) (h0 : x ≠ 0) (hB : Function.Injective B) {i : Fin m}
    {b : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W)} (hb : b ∈ B i)
    (hlift : ∀ a : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, X),
      g.proj.comp a ≠ b) :
    SignedComplex.gen (fun _ B => U.gluedBlobLabels W c B)
        (fun B σ => U.gluedBlobLabels_comp_perm W c B σ) B x ∉
      ⨆ c' : {c' // S.GluesTo g c' c},
        LinearMap.range ((U.blobGlue g c'.1 c c'.2).f m).hom := by
  refine gen_notMem_span_range (L := S.LinearFields K X)
    (fun B σ => U.gluedBlobLabels_comp_perm W c B σ)
    (pushBlob (GluingSequence.glue g (.homeo (Homeomorph.refl W))).proj)
    (W := fun (c' : {c' // S.GluesTo g c' c}) _ B => U.gluedBlobLabels X c'.1 B)
    (fun c' _ B σ => U.gluedBlobLabels_comp_perm X c'.1 B σ)
    (fun _ => S.glueLinear K (.glue g (.homeo (Homeomorph.refl W))))
    (fun c' _ B _ hy => U.glueLinear_mem_gluedBlobLabels _ c'.1 c c'.2.exists_glueAlong B hy)
    hB (i := i) ?_ hx h0
  rintro ⟨A, hA⟩
  obtain ⟨a, -, ha⟩ : b ∈ pushBlob (GluingSequence.glue g (.homeo (Homeomorph.refl W))).proj A :=
    hA ▸ hb
  exact hlift a ha

/-- The circle cut at a point other than the seam does not lift to the interval. -/
theorem not_exists_lift_cut {q : UnitAddCircle} (hq : q ≠ 0) (a : C(unitInterval, unitInterval)) :
    ¬∀ t, ((a t : ℝ) : UnitAddCircle) = q + ((t : ℝ) : UnitAddCircle) := by
  intro h
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hz : ∀ t : unitInterval, ∃ z : ℤ, (z : ℝ) = (a t : ℝ) - (t : ℝ) - r := fun t => by
    have h0 : (((a t : ℝ) - (t : ℝ) - r : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, AddCircle.coe_sub, h t]
      abel
    obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff 1).1 h0
    exact ⟨z, by simpa using hz⟩
  choose z hz using hz
  have hc : Continuous z := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2
    (by simp only [Function.comp_def, hz]; fun_prop)
  have h01 : z 0 = z 1 := PreconnectedSpace.constant inferInstance hc
  have e0 := hz 0
  have e1 := hz 1
  simp only [Set.Icc.coe_zero, sub_zero] at e0
  simp only [Set.Icc.coe_one] at e1
  rw [h01] at e0
  have hr : r = ((-z 1 : ℤ) : ℝ) := by
    have := (a 0).2.1
    have := (a 1).2.2
    push_cast
    linarith
  refine hq ((AddCircle.coe_eq_zero_iff 1).2 ⟨-z 1, ?_⟩)
  simp [hr]

variable {S : SystemOfFields 1} (U : S.LocalRelations K)

/-- If the relations contain every combination and some field on the interval glues, then gluing
the ends of the interval is not onto in degree one, all boundary values on the seam together:
the whole circle cut elsewhere is missed. -/
theorem iSup_range_blobGlue_closeUp_ne_top [Nontrivial K]
    (hU : ∀ B hB b, U.rel B hB b = S.withBoundary K B b) (hball : interval.IsBall)
    (a : S.Field interval) (v : S.Field circle) (hv : S.glue closeUp a = some v)
    {q : UnitAddCircle} (hq : q ≠ 0) :
    ∃ c : S.Field circle.boundary,
      (⨆ c' : {c' // S.GluesTo closeUp c' c},
        LinearMap.range ((U.blobGlue closeUp c'.1 c c'.2).f 1).hom) ≠ ⊤ := by
  classical
  let f : circle ≃ₜ circle := @Homeomorph.addLeft UnitAddCircle _ _ _ q
  let cut : GluingSequence interval circle := .glue closeUp (.homeo f)
  let B : Fin 1 → GluedBlob circle :=
    ![parametrisations (P := interval) fun t => cut.proj (sumEmptyHomeo interval (Sum.inl t))]
  have hat : IsGluedBlobAt cut (B 0) (.homeo (Homeomorph.refl interval)) cut
      (sumEmptyHomeo interval) :=
    ⟨.here _, hball, rfl⟩
  have hcut : S.glueAlong cut a = some (S.map f v) := Option.bind_eq_some_iff.2 ⟨v, hv, rfl⟩
  have hx : Finsupp.single (S.map f v) (1 : K) ∈
      U.gluedBlobLabels circle (S.bd (S.map f v)) B := by
    refine Submodule.subset_span ⟨Finsupp.single_mem_supported K 1 rfl,
      Function.injective_of_subsingleton _, interval, cut, Finsupp.single a 1,
      fun i => Subsingleton.elim 0 i ▸ ⟨_, _, _, _, _, _, hat⟩, fun b hb => ?_, ?_,
      fun i _ => Subsingleton.elim 0 i ▸ ⟨_, _, _, _, _, _, hball, hat, ?_⟩⟩
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hb), hcut]
      rfl
    · simp [SystemOfFields.glueLinear, hcut]
    · simp only [SystemOfFields.restrictionMem, Submodule.mem_iInf, Submodule.mem_comap, hU]
      intro r
      refine (fun z : S.LinearFields K interval => (?_ : z ∈ _)) _
      rw [← z.sum_single]
      exact Submodule.sum_mem _ fun y _ => Submodule.mem_iSup_of_mem (S.bd y)
        (Finsupp.single_mem_supported K _ rfl)
  obtain ⟨ψ⟩ := hball
  refine ⟨S.bd (S.map f v), fun htop => ?_⟩
  refine gen_notMem_iSup_range_blobGlue U closeUp _ (i := 0) hx
    (Finsupp.single_ne_zero.2 one_ne_zero) (Function.injective_of_subsingleton _)
    (b := ⟨fun p => cut.proj (ψ.symm p), cut.proj.continuous.comp ψ.symm.continuous⟩)
    ⟨ψ.symm, rfl⟩ (fun l hl => ?_) (Submodule.eq_top_iff'.1 htop _)
  exact not_exists_lift_cut hq (l.comp ⟨ψ, ψ.continuous⟩) fun t =>
    (congrArg (fun c => c (ψ t)) hl).trans
      (congrArg (fun s : unitInterval => q + ((s : ℝ) : UnitAddCircle)) (ψ.symm_apply_apply t))

end QuantisationTheory.BlobGlue

end
