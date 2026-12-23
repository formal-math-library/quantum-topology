/-
A ball glued to itself in the circle.
-/
import Canon.BlobComplex.Configuration.Sanity
import Canon.Lemmas.BlobComplex.CircleCut
import Canon.Lemmas.QuantisationTheory.GluedBlob.Line
import Canon.Lemmas.TopManifold.Double

/-!
# A ball glued to itself in the circle

A component of a decomposition of the circle that is a ball and is not embedded is an interval
closed up at its ends: its image is the whole circle and nothing else is glued to it.

## Main results

* `QuantisationTheory.BlobSelfGlued.exists_loop`: such a ball is the interval closed up, moved by a
  homeomorphism of the circle, and the rest is empty.
-/

noncomputable section

open Set Topology BlobComplex BlobComplex.ManifoldSanity

namespace QuantisationTheory.BlobSelfGlued

/-- The two ends of the interval close up to one point. -/
theorem closeUp_proj_ends : closeUp.proj (0 : unitInterval) = closeUp.proj (1 : unitInterval) :=
  (closeUp.proj_eq_iff _ _).2 (Or.inr ⟨PUnit.unit, Or.inl ⟨rfl, rfl⟩⟩)

/-- A loop of the interval in the circle that takes no inner value twice goes round the whole
circle. -/
theorem surjective_of_loop {q : C(unitInterval, circle)} (h01 : q 0 = q 1)
    (hinner : ∀ s t : unitInterval, s ≠ 0 → s ≠ 1 → q s = q t → s = t) :
    Function.Surjective q := by
  intro x
  by_contra hx
  push Not at hx
  obtain ⟨a, rfl⟩ : ∃ a : ℝ, (a : UnitAddCircle) = x := Quotient.exists_rep (x : UnitAddCircle)
  let g : unitInterval → ℝ := fun t => (AddCircle.equivIco 1 a (q t : UnitAddCircle)).1
  have hg : Continuous g := continuous_subtype_val.comp <| continuous_iff_continuousAt.2 fun t =>
    (AddCircle.continuousAt_equivIco (1 : ℝ) a (hx t)).comp q.continuous.continuousAt
  let p : ℝ → unitInterval := fun y => projIcc (0 : ℝ) 1 zero_le_one ((y + 1) / 2)
  have hval : ∀ y ∈ Icc (-1 : ℝ) 1, (p y : ℝ) = (y + 1) / 2 := fun y hy =>
    congrArg Subtype.val
      (projIcc_of_mem (h := zero_le_one (α := ℝ)) ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  refine GluedBlob.ne_ends (h := fun y => g (p y))
    (hg.comp (continuous_projIcc.comp (by fun_prop))).continuousOn (fun y hy y' hy' he => ?_) ?_
  · have hy0 : (p y : ℝ) = (y + 1) / 2 := hval y (Ioo_subset_Icc_self hy)
    have h0 : p y ≠ 0 := fun e => by
      have : (p y : ℝ) = 0 := by rw [e]; rfl
      linarith [hy.1]
    have h1 : p y ≠ 1 := fun e => by
      have : (p y : ℝ) = 1 := by rw [e]; rfl
      linarith [hy.2]
    have h := congrArg Subtype.val
      (hinner _ _ h0 h1 ((AddCircle.equivIco 1 a).injective (Subtype.ext he)))
    linarith [hval y' hy']
  · have h0 : p (-1) = 0 := Subtype.ext <| (hval (-1) (by norm_num)).trans (by norm_num)
    have h1 : p 1 = 1 := Subtype.ext <| (hval 1 (by norm_num)).trans (by norm_num)
    show g (p (-1)) = g (p 1)
    rw [h0, h1]
    exact congrArg (fun z : UnitAddCircle => (AddCircle.equivIco 1 a z).1) h01

/-- A ball that a decomposition of the circle glues to itself is the interval closed up, moved by
a homeomorphism of the circle, and there is no rest. -/
theorem exists_loop {P R : Manifold 1} (hP : P.IsBall) (d : GluingSequence (P.sum R) circle)
    (hinj : ¬Function.Injective fun p => d.proj (Sum.inl p)) :
    IsEmpty R ∧ ∃ (θ : interval ≃ₜ P) (φ : circle ≃ₜ circle),
      ∀ t, d.proj (Sum.inl (θ t)) = φ (closeUp.proj t) := by
  obtain ⟨β⟩ := ConfigurationSanity.isBall_interval
  obtain ⟨γ⟩ := hP
  let θ : interval ≃ₜ P := β.trans γ.symm
  let q : C(unitInterval, circle) := ⟨fun t => d.proj (Sum.inl (θ t)),
    d.proj.continuous.comp (continuous_inl.comp θ.continuous)⟩
  have hinner : ∀ s t : unitInterval, s ≠ 0 → s ≠ 1 → q s = q t → s = t := fun s t h0 h1 he => by
    refine θ.injective (Sum.inl_injective (d.eq_of_proj_eq (fun hs => ?_) he))
    have hs' := (TopManifold.mem_boundary_iff_of_isOpenEmbedding θ.isOpenEmbedding s).1
      ((Manifold.inl_mem_boundarySet _).1 hs)
    change s ∈ TopManifold.boundary 1 unitInterval at hs'
    rw [TopManifold.boundary_unitInterval] at hs'
    rcases hs' with h | h
    exacts [h0 h, h1 h]
  have h01 : q 0 = q 1 := by
    by_contra hne
    refine hinj fun u v huv => ?_
    obtain ⟨s, rfl⟩ := θ.surjective u
    obtain ⟨t, rfl⟩ := θ.surjective v
    change unitInterval at s t
    refine congrArg θ ?_
    change q s = q t at huv
    by_cases hs0 : s = 0
    · by_cases ht0 : t = 0
      · exact hs0.trans ht0.symm
      by_cases ht1 : t = 1
      · subst hs0 ht1; exact (hne huv).elim
      exact (hinner t s ht0 ht1 huv.symm).symm
    · by_cases hs1 : s = 1
      · by_cases ht1 : t = 1
        · exact hs1.trans ht1.symm
        by_cases ht0 : t = 0
        · subst hs1 ht0; exact (hne huv.symm).elim
        exact (hinner t s ht0 ht1 huv.symm).symm
      exact hinner s t hs0 hs1 huv
  have hquot : IsQuotientMap closeUp.proj :=
    closeUp.proj.continuous.isClosedMap.isQuotientMap closeUp.proj.continuous
      closeUp.proj_surjective
  have hq : ∀ s t : unitInterval, closeUp.proj s = closeUp.proj t → q s = q t := fun s t h => by
    rcases (closeUp.proj_eq_iff s t).1 h with rfl | ⟨_, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩
    · rfl
    · rw [show s = 0 from hs, show t = 1 from ht, h01]
    · rw [show s = 1 from hs, show t = 0 from ht, h01]
  let f : C(circle, circle) := hquot.lift q hq
  have hf : ∀ t, f (closeUp.proj t) = q t := fun t =>
    ContinuousMap.congr_fun (hquot.lift_comp q hq) t
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy => ?_, fun x => ?_⟩
    · obtain ⟨s, rfl⟩ := closeUp.proj_surjective x
      obtain ⟨t, rfl⟩ := closeUp.proj_surjective y
      change unitInterval at s t
      replace hxy : q s = q t := (hf s).symm.trans (hxy.trans (hf t))
      by_cases hs0 : s = 0
      · by_cases ht0 : t = 0
        · rw [hs0, ht0]
        by_cases ht1 : t = 1
        · rw [hs0, ht1]; exact closeUp_proj_ends
        rw [hinner t s ht0 ht1 hxy.symm]
      · by_cases hs1 : s = 1
        · by_cases ht1 : t = 1
          · rw [hs1, ht1]
          by_cases ht0 : t = 0
          · rw [hs1, ht0]; exact closeUp_proj_ends.symm
          rw [hinner t s ht0 ht1 hxy.symm]
        rw [hinner s t hs0 hs1 hxy]
    · obtain ⟨t, rfl⟩ := surjective_of_loop h01 hinner x
      exact ⟨_, hf t⟩
  refine ⟨⟨fun r => ?_⟩, θ,
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) f.continuous,
    fun t => (hf t).symm⟩
  have : Nonempty R := ⟨r⟩
  obtain ⟨r₀, hr₀⟩ := (TopManifold.dense_compl_boundary_of_forall_exists_chart
    R.isTopologicalManifold.exists_halfSpace_chart).nonempty
  obtain ⟨t, ht⟩ := surjective_of_loop h01 hinner (d.proj (Sum.inr r₀))
  exact Sum.inr_ne_inl (d.eq_of_proj_eq (y := Sum.inl (θ t))
    (fun h => hr₀ ((Manifold.inr_mem_boundarySet _).1 h)) ht.symm)

end QuantisationTheory.BlobSelfGlued

end
