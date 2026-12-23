import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CollarFields
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TurnedSum

/-!
# Charge fields and their turned opposites

On a surgery presentation, a field of space that is the fixed field in the collars of the link and
its opposite turned there by the fixed data have invariants whose sum is one integer for each
boundary cycle in the collars and filling of its image. So the difference of the two invariants
of an adapted field, which gives the charge, is twice the invariant of the field less that
integer.

## Main results

* `Canon.Link.IsOpenTubeFamily.exists_filling`
* `Canon.Link.IsOpenTubeFamily.exists_fieldInvariant_add_turned`
* `Canon.Link.IsChargeField.isTurn`, `Canon.Link.IsChargeField.turnedField_eq`
* `Canon.Link.IsSurgeryGluing.exists_invariant_sub_turned_eq`
-/

noncomputable section

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric Module

namespace Canon.Link

open FieldDegree

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))}

namespace IsOpenTubeFamily

variable (hτ : L.IsOpenTubeFamily τ)
include hτ

theorem thinCollar_subset_complement {r : ℝ} : thinCollar τ r ⊆ L.complement := by
  rintro _ ⟨i, ⟨u, z⟩, hz, -, rfl⟩
  exact hτ.apply_notMem_image u hz

/-- A field which is the fixed field in the collars, turned there by the fixed data. -/
theorem isTurn_collar (hs : ∀ i, tubeSign (τ i) ≠ 0) {U : Set (EuclideanSpace ℝ (Fin 3))}
    {g : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))}
    (hUL : U ⊆ L.complement) (hg : ContinuousOn g U) (h0 : ∀ x ∈ U, g x ≠ 0)
    (hcol : EqOn g (collarField τ) (thinCollar τ (3 / 4))) :
    IsTurn U (L.complement \ thinCollar τ (3 / 4)) g (collarRadial τ) (turnWeight τ) where
  continuousOn_left := hg
  continuousOn_right := hτ.continuous_collarRadial.continuousOn
  continuousOn_weight := hτ.continuous_turnWeight.continuousOn
  ne_zero := h0
  independent x hx hC := by
    have hxc : x ∈ thinCollar τ (3 / 4) := by_contra fun h => hC ⟨hUL hx, h⟩
    rw [hcol hxc]
    exact hτ.linearIndependent_collar hs hxc
  weight_eq_one x hx := hτ.eventually_turnWeight_eq_one hx.1 hx.2

/-- A cycle in the collars has a filling, off the origin, of its image under the fixed field. -/
theorem exists_filling (hs : ∀ i, tubeSign (τ i) ≠ 0)
    {l : singularChains (EuclideanSpace ℝ (Fin 3)) 1}
    (hl : l ∈ chainsWithin (thinCollar τ (1 / 4)) 1)
        (hl0 : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 l = 0) :
    ∃ cb ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2,
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb = fieldPush (collarField τ) 1 l := by
  have hc : ContinuousOn (collarField τ) (thinCollar τ (1 / 4)) := by
    rintro _ ⟨i, p, -, -, rfl⟩
    refine (hτ.continuousAt_tubeExtend (fun i t z => by simp only [hτ.fderiv_add_one])
      (Continuous.continuousAt ?_)).continuousWithinAt
    exact (((hτ.smooth i).continuous_fderiv (by simp)).clm_apply
      (continuous_const.prodMk (continuous_const.mul continuous_snd))).const_smul (-tubeSign (τ i))
  have hne : MapsTo (collarField τ) (thinCollar τ (1 / 4)) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))
      := fun x hx =>
    (hτ.linearIndependent_collar hs (thinCollar_mono (by norm_num) hx)).ne_zero 0
  exact exists_boundary_eq_of_punctured (by simp) (by simp) (fieldPush_mem hc hne hl)
    (show singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 (fieldPush (collarField τ) 1 l) = 0 by
      rw [singularBoundary_fieldPush hc hl, hl0, map_zero])

/-- For a boundary cycle in the collars and a filling, all fields equal to the fixed one in the
collars have, with their turned opposites, the same sum of invariants. -/
theorem exists_fieldInvariant_add_turned (hs : ∀ i, tubeSign (τ i) ≠ 0)
    {l : singularChains (EuclideanSpace ℝ (Fin 3)) 1}
    (hl : l ∈ chainsWithin (thinCollar τ (1 / 4)) 1)
        {cb : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hcb : cb ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
    (hb : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb = fieldPush (collarField τ) 1 l) :
    ∃ c : ℤ, ∀ (g : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)))
        (U : Set (EuclideanSpace ℝ (Fin 3))), U ⊆ L.complement → ContinuousOn g U →
      (∀ x ∈ U, g x ≠ 0) → EqOn g (collarField τ) (thinCollar τ (3 / 4)) →
      ∀ S ∈ chainsWithin U 2, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S = l → ∀ η :
          singularChains (EuclideanSpace ℝ (Fin 3)) 1,
        fieldInvariant (FieldDegree.turnedField g (collarRadial τ) (turnWeight τ)) S cb (-η) +
          fieldInvariant g S cb η = c := by
  classical
  by_cases hex : ∃ (g : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)))
      (U : Set (EuclideanSpace ℝ (Fin 3))) (S : singularChains (EuclideanSpace ℝ (Fin 3)) 2), U ⊆ L.complement ∧
      ContinuousOn g U ∧ (∀ x ∈ U, g x ≠ 0) ∧ EqOn g (collarField τ) (thinCollar τ (3 / 4)) ∧
      S ∈ chainsWithin U 2 ∧ singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S = l
  · obtain ⟨g', U', S', hU', hc', h0', hcol', hS', hb'⟩ := hex
    refine ⟨fieldInvariant (FieldDegree.turnedField g' (collarRadial τ) (turnWeight τ)) S' cb (-0) +
      fieldInvariant g' S' cb 0, fun g U hU hc h0 hcol S hS hbS η => ?_⟩
    set K := thinCollar τ (1 / 4) ∩ U ∩ U'
    have hlU : l ∈ chainsWithin U 1 := hbS ▸ singularBoundary_mem_chainsWithin hS
    have hlU' : l ∈ chainsWithin U' 1 := hb' ▸ singularBoundary_mem_chainsWithin hS'
    have hlK : l ∈ chainsWithin K 1 :=
      mem_chainsWithin_inter (mem_chainsWithin_inter hl hlU) hlU'
    have hgb : EqOn g (collarField τ) K := fun x hx =>
      hcol (thinCollar_mono (by norm_num) hx.1.1)
    refine (hτ.isTurn_collar hs hU hc h0 hcol).fieldInvariant_add_turned_eq
      (hτ.isTurn_collar hs hU' hc' h0' hcol') (K := K) (fun x hx => hx.1.2) (fun x hx => hx.2)
      (fun x hx => (hgb hx).trans (hcol' (thinCollar_mono (by norm_num) hx.1.1)).symm)
      (fun x _ => rfl) (fun x _ => rfl) hS hS' (hbS.symm ▸ hlK) (hb'.trans hbS.symm) hcb ?_ hcb ?_
      η 0
    · rw [hbS, hb, fieldPush_congr hgb hlK]
    · rw [hbS, hb]
      exact fieldPush_congr (fun x hx => by
        simp [FieldDegree.turnedField, hτ.turnWeight_eq_zero hx.1.1, hgb hx]) hlK
  · exact ⟨0, fun g U hU hc h0 hcol S hS hbS η => absurd ⟨g, U, S, hU, hc, h0, hcol, hS, hbS⟩ hex⟩

end IsOpenTubeFamily

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {v : NonsingularVectorField 3 M}
  {w : ∀ x : M, TangentSpace (𝓡 3) x} {C : Link}

namespace IsChargeField

variable (hg : L.IsSurgeryGluing o τ ψ σ) (hc : L.IsChargeField τ ψ σ v w C)
include hg hc

/-- An adapted field read in space is the fixed field in the collars. -/
theorem eqOn_collarField :
    EqOn (pullVector (ψ ∘ toSphereThree) fun q => v q) (collarField τ) (thinCollar τ 1) :=
  hg.eqOn_pullVector_collarField hc.2.1

/-- The turn of an adapted field by its transverse field is the turn by the fixed data. -/
theorem turnedField_eq :
    FieldDegree.turnedField (pullVector (ψ ∘ toSphereThree) fun q => v q)
        (pullVector (ψ ∘ toSphereThree) w) (turnWeight τ) =
      FieldDegree.turnedField (pullVector (ψ ∘ toSphereThree) fun q => v q) (collarRadial τ)
        (turnWeight τ) := by
  funext x
  simp only [FieldDegree.turnedField, add_right_inj]
  by_cases hx : ∃ i p, τ i p = x
  · obtain ⟨i, ⟨u, z⟩, rfl⟩ := hx
    rw [hg.tubes.turnWeight_apply]
    rcases le_or_gt ‖z‖ (1 / 4) with hz | hz
    · simp [min_eq_right (show 4 * ‖z‖ - 1 ≤ 1 by linarith),
        max_eq_left (show 4 * ‖z‖ - 1 ≤ 0 by linarith)]
    rcases le_or_gt (1 / 2) ‖z‖ with hz2 | hz2
    · simp [min_eq_left (show 1 ≤ 4 * ‖z‖ - 1 by linarith)]
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    rw [(hc.pullVector_tube hg i u hz0 (by linarith)).2, hg.tubes.collarRadial_apply,
      show max 0 (min 1 (4 - 4 * ‖((u, z) : ℝ × ℂ).2‖)) = 1 by
        rw [min_eq_left (show (1 : ℝ) ≤ 4 - 4 * ‖z‖ by linarith), max_eq_right zero_le_one],
      one_smul]
  · push Not at hx
    rw [turnWeight, tubeExtend_of_notMem hx]
    simp

/-- An adapted field is turned by its transverse field off its locus. -/
theorem isTurn :
    IsTurn L.complement C.image (pullVector (ψ ∘ toSphereThree) fun q => v q)
      (pullVector (ψ ∘ toSphereThree) w) (turnWeight τ) where
  continuousOn_left x hx := (continuousAt_pullVector (hg.isLocalDiffeomorphAt_exterior hx)
    v.continuous_toFun).continuousWithinAt
  continuousOn_right x hx := (continuousAt_pullVector (hg.isLocalDiffeomorphAt_exterior hx)
    hc.1).continuousWithinAt
  continuousOn_weight := hg.tubes.continuous_turnWeight.continuousOn
  ne_zero x hx h := by
    have := differential_pullVector (s := fun q => v q) (hg.isLocalDiffeomorphAt_exterior hx)
    rw [h, map_zero] at this
    exact v.ne_zero _ this.symm
  independent x hx hC := hc.linearIndependent_pullVector hg hx hC
  weight_eq_one x hx := by
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    refine hg.tubes.eventually_turnWeight_eq_one (hc.2.2.2.1 j t) fun h => ?_
    obtain ⟨i, ⟨u, z⟩, hz, hz1, he⟩ := h
    exact hc.apply_notMem_locus hg u hz (lt_of_lt_of_le hz1 (by norm_num))
      (mem_iUnion.2 ⟨j, t, he.symm⟩)

end IsChargeField

/-- For a boundary cycle in the collars and a filling there is one integer `c` with which, for
every adapted field, the difference of the invariants of the field and of its turn is twice the
invariant less `c`, and which is the sum of the invariants of any field equal to the fixed one in
the collars and of its turned opposite. -/
theorem IsSurgeryGluing.exists_invariant_sub_turned_eq (hg : L.IsSurgeryGluing o τ ψ σ)
    (hs : ∀ i, tubeSign (τ i) ≠ 0) {l : singularChains (EuclideanSpace ℝ (Fin 3)) 1}
    (hl : l ∈ chainsWithin (thinCollar τ (1 / 4)) 1)
        {cb : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hcb : cb ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
    (hb : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb = fieldPush (collarField τ) 1 l) :
    ∃ c : ℤ,
      (∀ (g : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)))
          (P : Finset (EuclideanSpace ℝ (Fin 3))), IsSingularField L.complement g P →
        EqOn g (collarField τ) (thinCollar τ (3 / 4)) →
        ∀ S ∈ chainsWithin (L.complement \ ↑P) 2, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S =
            l →
        ∀ η : singularChains (EuclideanSpace ℝ (Fin 3)) 1,
          fieldInvariant (FieldDegree.turnedField g (collarRadial τ) (turnWeight τ)) S cb (-η) +
            fieldInvariant g S cb η = c) ∧
      ∀ (v : NonsingularVectorField 3 M) (w : ∀ x : M, TangentSpace (𝓡 3) x) (C : Link),
        L.IsChargeField τ ψ σ v w C →
        ∀ S ∈ chainsWithin L.complement 2, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S = l →
          fieldInvariant (pullVector (ψ ∘ toSphereThree) fun q => v q) S cb 0 -
              fieldInvariant (FieldDegree.turnedField (pullVector (ψ ∘ toSphereThree) fun q => v q)
                (pullVector (ψ ∘ toSphereThree) w) (turnWeight τ)) S cb 0 =
            2 * fieldInvariant (pullVector (ψ ∘ toSphereThree) fun q => v q) S cb 0 - c := by
  obtain ⟨c, hc⟩ := hg.tubes.exists_fieldInvariant_add_turned hs hl hcb hb
  refine ⟨c, fun g P hP hcol S hS hbS η => hc g _ sdiff_subset
    (hP.continuousOn.mono sdiff_subset) (fun x hx => hP.ne_zero x hx.1 hx.2) hcol S hS hbS η,
    fun v w C hcf S hS hbS => ?_⟩
  have h := hc _ _ subset_rfl (hcf.isTurn hg).continuousOn_left (hcf.isTurn hg).ne_zero
    ((hcf.eqOn_collarField hg).mono (thinCollar_mono (by norm_num))) S hS hbS 0
  rw [neg_zero, ← hcf.turnedField_eq hg] at h
  linarith

end Canon.Link

end
