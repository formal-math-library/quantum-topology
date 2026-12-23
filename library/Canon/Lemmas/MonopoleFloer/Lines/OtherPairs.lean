/-
Data with labels and other allowed pairs.
-/
import Canon.Lemmas.MonopoleFloer.Complex.Cancel
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.MonopoleFloer.Lines.LabelledData
import Canon.Lemmas.MonopoleFloer.Push.Entries

/-!
# Other allowed pairs

The generators of small action do not change if other pairs are allowed for a perturbation, and
trajectories from them lead to pairs which are allowed in both cases.  So the complexes have the
same clusters.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.HasClusters.exists_label_eq`: classes of small action.
* `FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum.exists_isEquiv_of_isVariant`
* `FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum.exists_single`: single generators.
-/

open Finsupp MonopoleFloer Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

section Algebra

variable {C Λ : Type*} {P Q : C → Prop} {A : Λ → ℝ} {a : ℝ} {lab : {c // P c} → Λ}
  {deg : {c // P c} → ℤ} {lab' : {c // Q c} → Λ} {deg' : {c // Q c} → ℤ}

/-- The map between the chains on two sets of classes that is the identity on their common
elements. -/
private def restrict (P Q : C → Prop) : ({c // P c} →₀ ℤ) →ₗ[ℤ] ({c // Q c} →₀ ℤ) :=
  lsubtypeDomain {c | Q c} ∘ₗ lmapDomain ℤ ℤ Subtype.val

private theorem restrict_apply {x : {c // P c} →₀ ℤ} (c : {c // Q c}) (h : P c) :
    restrict P Q x c = x ⟨c, h⟩ :=
  mapDomain_apply Subtype.val_injective x ⟨c, h⟩

private theorem restrict_apply_of_not {x : {c // P c} →₀ ℤ} (c : {c // Q c}) (h : ¬P c) :
    restrict P Q x c = 0 :=
  mapDomain_of_notMem_range _ _ fun ⟨z, hz⟩ => h (hz ▸ z.2)

open Classical in
private theorem restrict_single_apply (c : {c // P c}) (c' : {c // Q c}) :
    restrict P Q (single c 1) c' = if c.1 = c'.1 then 1 else 0 := by
  by_cases h : P c'
  · rw [restrict_apply c' h, single_apply]
    exact if_congr Subtype.ext_iff rfl rfl
  · rw [restrict_apply_of_not c' h, if_neg fun h1 : c.1 = c' => h (h1 ▸ c.2)]

private theorem restrict_single {c : C} (h : P c) (h' : Q c) :
    restrict P Q (single ⟨c, h⟩ 1) = single ⟨c, h'⟩ 1 := by
  classical
  ext c'
  rw [restrict_single_apply, single_apply]
  exact if_congr (Subtype.ext_iff (a1 := ⟨c, h'⟩)).symm rfl rfl

/-- The map commutes with matrices whose rows have common elements only. -/
private theorem restrict_matrixEndomorphism [Finite {c // P c}] [Finite {c // Q c}]
    {k : C → C → ℤ} {c : C} (h : P c) (h' : Q c) (hk : ∀ c', k c c' ≠ 0 → Q c' → P c') :
    restrict P Q (matrixEndomorphism (fun a b : {c // P c} => k a b) (single ⟨c, h⟩ 1)) =
      matrixEndomorphism (fun a b : {c // Q c} => k a b) (restrict P Q (single ⟨c, h⟩ 1)) := by
  ext c'
  rw [restrict_single h h', matrixEndomorphism_single_apply (toFinite _)]
  by_cases h1 : P c'
  · rw [restrict_apply c' h1, matrixEndomorphism_single_apply (toFinite _)]
  · rw [restrict_apply_of_not c' h1]
    exact not_not.1 fun h2 => h1 (hk _ (Ne.symm h2) c'.2)

/-- The map is an equivalence of complexes with clusters if the elements of small action agree. -/
private theorem isActionEquiv_restrict (hP : Finite {c // P c}) (hQ : Finite {c // Q c})
    {k v : C → C → ℤ}
    (h : ∀ g, A (lab g) ≤ a → ∃ h : Q g, lab' ⟨g, h⟩ = lab g ∧ deg' ⟨g, h⟩ = deg g)
    (h' : ∀ g, A (lab' g) ≤ a → ∃ h : P g, lab ⟨g, h⟩ = lab' g ∧ deg ⟨g, h⟩ = deg' g)
    (hk : ∀ c c', P c → Q c → k c c' ≠ 0 ∨ v c c' ≠ 0 → (P c' ↔ Q c')) :
    IsActionEquiv A a lab deg lab' deg' (matrixEndomorphism fun a b : {c // P c} => k a b)
      (matrixEndomorphism fun a b => v a b) (matrixEndomorphism fun a b : {c // Q c} => k a b)
      (matrixEndomorphism fun a b => v a b) (restrict P Q) := by
  refine ⟨⟨restrict Q P, fun g hg g' h1 => ?_, fun g hg g' h1 => ?_, fun g hg => ?_,
    fun g hg => ?_, ⟨0, fun _ _ _ h1 => (h1 rfl).elim, fun g hg => ?_⟩,
    ⟨0, fun _ _ _ h1 => (h1 rfl).elim, fun g hg => ?_⟩⟩, 0, fun _ _ _ h1 => (h1 rfl).elim,
    fun g hg => ?_⟩
  · obtain ⟨h2, h3, h4⟩ := h g hg
    rw [restrict_single g.2 h2] at h1
    obtain rfl : g' = ⟨g, h2⟩ := by_contra fun h5 => h1 (single_eq_of_ne h5)
    exact .inl ⟨h3, h4.trans (add_zero _).symm⟩
  · obtain ⟨h2, h3, h4⟩ := h' g hg
    rw [restrict_single g.2 h2] at h1
    obtain rfl : g' = ⟨g, h2⟩ := by_contra fun h5 => h1 (single_eq_of_ne h5)
    exact .inl ⟨h3, h4.trans (add_zero _).symm⟩
  · obtain ⟨h2, -⟩ := h g hg
    exact restrict_matrixEndomorphism g.2 h2 fun c' h3 => (hk _ _ g.2 h2 (.inl h3)).2
  · obtain ⟨h2, -⟩ := h' g hg
    exact restrict_matrixEndomorphism g.2 h2 fun c' h3 => (hk _ _ h2 g.2 (.inl h3)).1
  · obtain ⟨h2, -⟩ := h g hg
    rw [restrict_single g.2 h2, restrict_single h2 g.2]
    simp
  · obtain ⟨h2, -⟩ := h' g hg
    rw [restrict_single g.2 h2, restrict_single h2 g.2]
    simp
  · obtain ⟨h2, -⟩ := h g hg
    have h3 := restrict_matrixEndomorphism g.2 h2 fun c' h3 => (hk _ _ g.2 h2 (.inr h3)).2
    simp [← h3]

end Algebra

variable {Λ : Type*} {A : Λ → ℝ} {D : SliceDatum}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {a : ℝ}

/-- **The classes of small action** do not depend on the allowed pairs. -/
theorem HasClusters.exists_label_eq {c : D.Change} {l deg} (hc : c.datum.HasClusters lab a l deg)
    {S : Set (MonopoleFloer.Field D.Slice)}
    {hS : ∀ g x, g ∈ gaugeGroup D.Slice → x ∈ S → gaugeField D.isLocalFrameOn D.field g x ∈ S}
    {l' deg'}
    (hc' : HasClusters (Change.datum { c with allowed := S, gaugeField_mem := hS }) lab a l' deg')
    (hm : ∀ {x m}, IsStationary D.isLocalFrameOn D.field c.perturbation x → x ∈ lab m →
      A m.label ≤ a → x ∈ S) (g : c.datum.CriticalClass) (hg : A (l g) ≤ a) :
    ∃ h : ∃ x ∈ S, g.1.IsRepresentedBy _ _ _ (blowUp D.frame x),
      l' ⟨g.1, h⟩ = l g ∧ deg' ⟨g.1, h⟩ = deg g := by
  obtain ⟨x, hx, m, hxm⟩ := hc.exists_mem hg
  obtain ⟨k, hk⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := c.datum) hx.isMonopole.smooth)
  obtain ⟨h1, h2⟩ := hc.eq_of_mem hx hk hxm
  have h3 : ∃ x ∈ S, g.1.IsRepresentedBy _ _ _ (blowUp D.frame x) :=
    ⟨x, hm hx.isMonopole.toIsStationary hxm (h1 ▸ hg), hx⟩
  obtain ⟨h4, h5⟩ := hc'.eq_of_mem (c := ⟨g.1, h3⟩) hx hk hxm
  exact ⟨h3, h4.trans h1.symm, h5.trans h2.symm⟩

/-- Trajectories from common classes lead to common classes. -/
private theorem IsRegular.exists_mem_of_isTrajectory {c : D.Change}
    {S : Set (MonopoleFloer.Field D.Slice)}
    {hS : ∀ g x, g ∈ gaugeGroup D.Slice → x ∈ S → gaugeField D.isLocalFrameOn D.field g x ∈ S}
    (hr : IsRegular (Change.datum { c with allowed := S, gaugeField_mem := hS }))
    {b b' : c.datum.CriticalClass} {γ} (h : IsTrajectory _ _ _ b.1 b'.1 γ)
    (hb : ∃ x ∈ S, b.1.IsRepresentedBy _ _ _ (blowUp D.frame x)) :
    ∃ x ∈ S, b'.1.IsRepresentedBy _ _ _ (blowUp D.frame x) := by
  obtain ⟨x, y, z, hx, hy, hz, -⟩ := isTrajectory_iff.1 h
  have h1 := CriticalClass.IsRepresentedBy.isGenerator
    (D := Change.datum { c with allowed := S, gaugeField_mem := hS }) (a := ⟨b.1, hb⟩) hx
  exact ⟨y, hr.mem_allowed h1.mem_allowed hz, hy⟩

open Classical in
/-- **Only the pairs of small action matter**: other allowed pairs do not change the clusters. -/
theorem LabelledDatum.exists_isEquiv_of_isVariant {X Y : D.LabelledDatum lab a}
    (h : X.IsVariant Y) : ∃ F, X.IsEquiv Y F ∧ ∀ g g', F (single g 1) g' =
      if ∃ x, g.IsRepresentedBy x ∧ g'.IsRepresentedBy x then 1 else 0 := by
  obtain ⟨S, hS, hr, l, deg, hc, hm, rfl⟩ := h
  refine ⟨_, isActionEquiv_restrict X.isRegular.finite_criticalClass hr.finite_criticalClass
    (X.hasClusters.exists_label_eq hc hm)
    (hc.exists_label_eq (hS := X.gaugeField_mem) X.hasClusters X.mem_allowed)
    fun c c' hP hQ h => ?_, fun g g' => ?_⟩
  · obtain ⟨γ, hγ⟩ := exists_isTrajectory_of_ne_zero (D := X.toChange.datum) h
    exact ⟨fun h4 => hr.exists_mem_of_isTrajectory (b := ⟨c, hP⟩) (b' := ⟨c', h4⟩) hγ hQ,
      fun h4 => X.isRegular.exists_mem_of_isTrajectory
        (c := { X.toChange with allowed := S, gaugeField_mem := hS }) (hS := X.gaugeField_mem)
        (b := ⟨c, hQ⟩) (b' := ⟨c', h4⟩) hγ hP⟩
  · refine (restrict_single_apply g g').trans
      (if_congr ⟨fun h => ?_, fun ⟨x, hx, hx'⟩ => ?_⟩ rfl rfl)
    · obtain ⟨x, hx⟩ := g.exists_isRepresentedBy
      exact ⟨x, hx, (congrArg (·.IsRepresentedBy _ _ _ (blowUp D.frame x)) h).mp hx⟩
    · exact hx.choose_spec.symm.trans hx'.choose_spec

/-- **Single generators** with a label do not depend on the allowed pairs. -/
theorem LabelledDatum.exists_single {X Y : D.LabelledDatum lab a}
    (h : Y.perturbation = X.perturbation) {l : Λ} (hl : A l ≤ a)
    {t : X.toChange.datum.CriticalClass}
    (ht : X.label t = l ∧ X.degree t = 0 ∧ ∀ g, X.label g = l → g = t) :
    ∃ t' : Y.toChange.datum.CriticalClass, Y.label t' = l ∧ Y.degree t' = 0 ∧
      ∀ g, Y.label g = l → g = t' := by
  obtain ⟨⟨q, hq, S, hS⟩, _, _, _, _, _, lX, dX, hX, hXS⟩ := X
  obtain ⟨⟨q', hq', S', hS'⟩, _, _, _, _, _, lY, dY, hY, hYS⟩ := Y
  obtain rfl : q' = q := h
  obtain ⟨rfl, h0, ht⟩ := ht
  obtain ⟨h1, h2, h3⟩ := hX.exists_label_eq hY hYS t hl
  refine ⟨⟨t.1, h1⟩, h2, h3.trans h0, fun g hg => ?_⟩
  obtain ⟨h4, h5, -⟩ := hY.exists_label_eq hX hXS g ((congrArg A hg).trans_le hl)
  exact Subtype.ext (Subtype.ext_iff.1 (ht ⟨g.1, h4⟩ (h5.trans hg)) :)

end FurtherProofs.MonopoleKnot.SliceDatum
