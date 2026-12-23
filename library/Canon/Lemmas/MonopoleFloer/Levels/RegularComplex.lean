/-
The complex with levels of a regular datum of monopole Floer theory.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.MonopoleFloer.Levels.Period
import Canon.Lemmas.MonopoleFloer.Levels.RigidValue
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.ActionCommutes

/-!
# The complex of a regular datum

Trajectories of index one lower the degree by one, and those which a section cuts out lower it by
two.  So the signed numbers of a regular datum are the matrices of a complex with levels.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_isComplex`
-/

open MonopoleFloer FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- Products of integral matrices over another ring. -/
private theorem mapOfMatrix_comp_intCast {A R : Type*} [Finite A] [CommRing R] (f g : A → A → ℤ) :
    (mapOfMatrix fun a b => (g a b : R)) ∘ₗ (mapOfMatrix fun a b => (f a b : R)) =
      mapOfMatrix fun a b => ((mapOfMatrix g ∘ₗ mapOfMatrix f) (.single a 1) b : R) := by
  have := Fintype.ofFinite A
  exact Finsupp.lhom_ext fun x r => Finsupp.ext fun z => by
    simp [mapOfMatrix_comp, mapOfMatrix_single_apply]

variable {D : SliceDatum}

/-- Trajectories between classes whose moduli space has the dimension `n` connect monopoles with the
flow `n`. -/
private theorem IsRegular.exists_flow_eq (hD : D.IsRegular) {a b : D.CriticalClass}
    {γ : ℝ → BlownUp D.Slice} (hγ : IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ)
    {n : ℕ} (h : HasDimension D.isLocalFrameOn D.field D.perturbation γ n) :
    ∃ x y, a.IsRepresentedBy x ∧ b.IsRepresentedBy y ∧ D.flow x y = n := by
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := isTrajectory_iff.1 hγ
  exact ⟨x, y, hx, hy, ((hD.hasDimension_iff hx.isGenerator hy.isGenerator hz).1 h).symm⟩

/-- **The complex of a regular datum.** -/
theorem IsRegular.exists_isComplex (hD : D.IsRegular) {N : ℕ} (hN : D.HasDegreePeriod N)
    (d : D.OrientationData) {p : D.Slice}
    (σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ}) (κ c : ℝ)
    (R : Type*) [CommRing R] : ∃ (K : LevelComplex N R) (i : K.Generator ≃ D.CriticalClass),
      D.IsComplex d σ κ c K i := by
  have := hD.finite_criticalClass
  choose x hx using fun a : D.CriticalClass => a.exists_isRepresentedBy
  have hs {a : D.CriticalClass} {y} (hy : a.IsRepresentedBy y) := hy.isMonopole.smooth
  have hdeg {a : D.CriticalClass} {y} (hy : a.IsRepresentedBy y) : ∃ k, D.HasDegree y k :=
    exists_hasFlow (zeroPart_mem_symmOps (hs hy))
  choose k hk using fun a => hdeg (hx a)
  have hk' {a y l} (hy : a.IsRepresentedBy y) (hl : D.HasDegree y l) : (k a : ZMod N) = l := by
    obtain ⟨g, hg, rfl⟩ := (hx a).iff.1 hy
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).2 (hN _ _ _ g (hs (hx a)) hg (hk a) hl)).symm
  have hlower {a b : D.CriticalClass} {n : ℤ}
      (h : ∃ x y, a.IsRepresentedBy x ∧ b.IsRepresentedBy y ∧ D.flow x y = n) :
      (k b : ZMod N) = k a - n := by
    obtain ⟨y, z, hy, hz, rfl⟩ := h
    obtain ⟨l, hl⟩ := hdeg hy
    obtain ⟨m, hm⟩ := hdeg hz
    rw [hk' hy hl, hk' hz hm, ← hl.sub_eq_flow hm (hs hy) (hs hz)]
    push_cast
    ring
  have hne {m : D.CriticalClass → D.CriticalClass → ℤ} {a b : D.CriticalClass}
      (h : b ∈ (mapOfMatrix (fun a b => (m a b : R)) (.single a 1)).support) : m a b ≠ 0 := by
    rw [Finsupp.mem_support_iff, mapOfMatrix_single_apply, one_mul] at h
    exact fun h0 => h (by rw [h0, Int.cast_zero])
  let N' : CountedDatum := ⟨D, hD, d⟩
  let δ := mapOfMatrix fun a b : D.CriticalClass => (integralRigid d a b : R)
  let u := mapOfMatrix fun a b : D.CriticalClass => (integralCut d σ a b : R)
  have h1 : δ ∘ₗ δ = 0 := by
    have h : mapOfMatrix _ ∘ₗ mapOfMatrix _ = 0 := N'.differential_comp_self
    rw [mapOfMatrix_comp_intCast, h]
    exact Finsupp.lhom_ext fun x r => Finsupp.ext fun z => by simp [mapOfMatrix_single_apply]
  have h2 : u ∘ₗ δ = δ ∘ₗ u := by
    have h : mapOfMatrix _ ∘ₗ mapOfMatrix _ = mapOfMatrix _ ∘ₗ mapOfMatrix _ :=
      N'.commute_integralCut σ
    rw [mapOfMatrix_comp_intCast, h, ← mapOfMatrix_comp_intCast]
  refine ⟨{ Generator := D.CriticalClass
            degree := fun a => k a
            level := fun a l => κ * D.value (x a) (k a - l) + c
            differential := δ
            action := u
            differential_mem := fun a b hb => ?_
            action_mem := fun a b hb => ?_
            differential_differential := LinearMap.congr_fun h1
            action_differential := LinearMap.congr_fun h2 }, .refl _, ?_⟩
  · have h := hne hb
    rw [integralRigid_eq_signedCount] at h
    obtain ⟨-, γ, hγ, -, h3, -⟩ := nonempty_of_signedCount_ne_zero h
    exact_mod_cast hlower (hD.exists_flow_eq hγ h3)
  · have h := hne hb
    rw [integralCut, if_neg fun h => a.notMem_stableClasses h.1] at h
    obtain ⟨-, γ, hγ, h3, -⟩ := nonempty_of_signedCount_ne_zero h
    exact_mod_cast hlower (hD.exists_flow_eq hγ h3)
  · exact
      { differential_apply := fun a b => (mapOfMatrix_single_apply ..).trans (one_mul _)
        action_apply := fun a b => (mapOfMatrix_single_apply ..).trans (one_mul _)
        degree_eq := hk'
        level_eq := fun {a y l} hy hl m => by
          obtain ⟨g, hg, rfl⟩ := (hx a).iff.1 hy
          obtain ⟨l', h3, h4⟩ := (hk a).gaugeField (hs (hx a)) hg
          obtain rfl := hl.eq h3
          simp only [value] at h4 ⊢
          push_cast
          linear_combination (-κ) * h4 }

end FurtherProofs.MonopoleKnot.SliceDatum
