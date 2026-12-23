import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GluingOnCover
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TangentFields

/-!
# Families with fields agreeing at points

Two families of bordisms with fields agree at a pair of points when each part contains both or
neither and their values there are equal. Families over a fixed grid are determined by their
agreement over the box, and families agreeing over the common part of two open sets covering a box
glue.

## Main definitions

* `Canon.Bordism.StructuredFamily.AgreeAt`

## Main results

* `Canon.Bordism.StructuredFamily.exists_of_cover`
* `Canon.Bordism.StructuredFamily.eq_of_agreeAt`
-/

open CategoryTheory Set Filter
open scoped Topology

namespace Canon.Bordism.StructuredFamily

variable {n m : ℕ} {D : FieldType n} {k k' k'' : Fin n → ℕ} {a b c : SimplexCategory}
  {x : StructuredFamily (fieldStructure D) m k a}
  {y : StructuredFamily (fieldStructure D) m k' b}
  {z : StructuredFamily (fieldStructure D) m k'' c}
  {p : Point n a.len} {p' : Point n b.len} {p'' : Point n c.len}

/-- Two families with fields agree at a pair of points: the parts through the points have the same
labels and the values at the points are equal. -/
def AgreeAt (x : StructuredFamily (fieldStructure D) m k a) (p : Point n a.len)
    (y : StructuredFamily (fieldStructure D) m k' b) (p' : Point n b.len) : Prop :=
  (∀ e, p ∈ x.family.part e ↔ p' ∈ y.family.part e) ∧
    ∀ (hp : p ∈ x.family.total) (hp' : p' ∈ y.family.total),
      (x.str : TangentField D x.family.total).value ⟨p, hp⟩ =
        (y.str : TangentField D y.family.total).value ⟨p', hp'⟩

theorem AgreeAt.mem_total_iff (h : x.AgreeAt p y p') :
    p ∈ x.family.total ↔ p' ∈ y.family.total := by
  simp only [BordismFamily.total, mem_iUnion, h.1]

theorem AgreeAt.symm (h : x.AgreeAt p y p') : y.AgreeAt p' x p :=
  ⟨fun e ↦ (h.1 e).symm, fun hp hp' ↦ (h.2 hp' hp).symm⟩

theorem AgreeAt.trans (h : x.AgreeAt p y p') (h' : y.AgreeAt p' z p'') : x.AgreeAt p z p'' :=
  ⟨fun e ↦ (h.1 e).trans (h'.1 e), fun hp hp' ↦
    (h.2 hp (h.mem_total_iff.1 hp)).trans (h'.2 (h.mem_total_iff.1 hp) hp')⟩

/-- A reindexed family agrees with the family over the new box. -/
theorem agreeAt_reindex (y : StructuredFamily (fieldStructure D) m k' b)
    (g : ∀ i, Fin (k i + 1) →o Fin (k' i + 1)) (f : a ⟶ b) {p : Point n a.len}
    (hp : timeParam p ∈ (y.family.intervals.reindex g f).box) :
    (y.reindex some g f).AgreeAt p y (p.1, TopologicalSimplex.map f p.2) :=
  ⟨fun _ ↦ (y.family.mem_reindex_part g f).trans (and_iff_right hp), fun _ _ ↦ rfl⟩

/-- A restricted family agrees with the family over the new box. -/
theorem agreeAt_restrict (y : StructuredFamily (fieldStructure D) m k' b)
    (d : C(TopologicalSimplex a.len, TopologicalSimplex b.len)) (J : IntervalGrid k a.len)
    (h : J.Refines y.family.intervals d) {p : Point n a.len} (hp : timeParam p ∈ J.box) :
    (y.restrict d J h).AgreeAt p y (p.1, d p.2) :=
  ⟨fun _ ↦ and_iff_right hp, fun _ _ ↦ rfl⟩

/-- Families over the same grid which agree over its box are equal. -/
theorem eq_of_agreeAt {x x' : StructuredFamily (fieldStructure D) m k a}
    (hI : x.family.intervals = x'.family.intervals)
    (h : ∀ p, timeParam p ∈ x.family.intervals.box → x.AgreeAt p x' p) : x = x' := by
  refine eq_of_value_eq (BordismFamily.ext hI (funext fun e ↦ Set.ext fun p ↦
    ⟨fun hp ↦ ((h p ((x.family.isBordismFamily e).mem_box p hp)).1 e).1 hp,
      fun hp ↦ ((h p (hI ▸ (x'.family.isBordismFamily e).mem_box p hp)).1 e).2 hp⟩))
    fun p hp hp' ↦ ?_
  obtain ⟨e, he⟩ := mem_iUnion.1 hp
  exact (h p ((x.family.isBordismFamily e).mem_box p he)).2 hp hp'

/-- Families with fields agreeing over the common part of two open sets covering the box of a
grid, inside whose grids it lies there, glue to a family with a field over that grid. -/
theorem exists_of_cover {k₁ k₂ : Fin n → ℕ}
    (x₁ : StructuredFamily (fieldStructure D) m k₁ a)
    (x₂ : StructuredFamily (fieldStructure D) m k₂ a) {J : IntervalGrid k a.len}
    {U V : Set ((Fin n → ℝ) × TopologicalSimplex a.len)}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : J.box ⊆ U ∪ V)
    (hI₁ : J.RefinesOn x₁.family.intervals U) (hI₂ : J.RefinesOn x₂.family.intervals V)
    (hagree : ∀ p, timeParam p ∈ J.box → timeParam p ∈ U → timeParam p ∈ V →
      x₁.AgreeAt p x₂ p) :
    ∃ x : StructuredFamily (fieldStructure D) m k a, x.family.intervals = J ∧
      (∀ p, timeParam p ∈ J.box → timeParam p ∈ U → x.AgreeAt p x₁ p) ∧
      ∀ p, timeParam p ∈ J.box → timeParam p ∈ V → x.AgreeAt p x₂ p := by
  classical
  obtain ⟨σ, hσ, hσ₁, hσ₂⟩ := BordismFamily.exists_of_cover x₁.family x₂.family hU hV hcov hI₁ hI₂
    fun e p hp hpU hpV ↦ (hagree p hp hpU hpV).1 e
  let v₁ : TangentField D x₁.family.total := x₁.str
  let v₂ : TangentField D x₂.family.total := x₂.str
  have htot₁ : ∀ p, timeParam p ∈ J.box → timeParam p ∈ U →
      (p ∈ σ.total ↔ p ∈ x₁.family.total) := fun p hp hpU ↦ by
    simp only [BordismFamily.total, mem_iUnion, hσ₁ _ p hp hpU]
  have htot₂ : ∀ p, timeParam p ∈ J.box → timeParam p ∈ V →
      (p ∈ σ.total ↔ p ∈ x₂.family.total) := fun p hp hpV ↦ by
    simp only [BordismFamily.total, mem_iUnion, hσ₂ _ p hp hpV]
  have hbox : ∀ p : σ.total, timeParam p.1 ∈ J.box := fun p ↦ by
    obtain ⟨e, he⟩ := mem_iUnion.1 p.2
    exact hσ ▸ (σ.isBordismFamily e).mem_box _ he
  let v : σ.total → D.Value := fun p ↦
    if hp : timeParam p.1 ∈ U then v₁.value ⟨p.1, (htot₁ _ (hbox p) hp).1 p.2⟩
    else v₂.value ⟨p.1, (htot₂ _ (hbox p) ((hcov (hbox p)).resolve_left hp)).1 p.2⟩
  have hv₁ : ∀ (p : σ.total) (hp : timeParam p.1 ∈ U),
      v p = v₁.value ⟨p.1, (htot₁ _ (hbox p) hp).1 p.2⟩ := fun p hp ↦ dif_pos hp
  have hv₂ : ∀ (p : σ.total) (hp : timeParam p.1 ∈ V),
      v p = v₂.value ⟨p.1, (htot₂ _ (hbox p) hp).1 p.2⟩ := fun p hp ↦ by
    by_cases hpU : timeParam p.1 ∈ U
    · exact (hv₁ p hpU).trans ((hagree _ (hbox p) hpU hp).2 _ _)
    · exact dif_neg hpU
  have hcont : Continuous v := by
    refine continuous_iff_continuousAt.2 fun p ↦ ?_
    rcases hcov (hbox p) with hp | hp
    · refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_)
        ((hU.preimage (continuous_timeParam.comp continuous_subtype_val)).mem_nhds hp)
      exact (v₁.continuous_value.comp (Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) fun q ↦
          (htot₁ _ (hbox q.1) q.2).1 q.1.2)).congr fun q ↦ (hv₁ q.1 q.2).symm
    · refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_)
        ((hV.preimage (continuous_timeParam.comp continuous_subtype_val)).mem_nhds hp)
      exact (v₂.continuous_value.comp (Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) fun q ↦
          (htot₂ _ (hbox q.1) q.2).1 q.1.2)).congr fun q ↦ (hv₂ q.1 q.2).symm
  have htan : ∀ {W : Set ((Fin n → ℝ) × TopologicalSimplex a.len)} {T : Set (Point n a.len)},
      IsOpen W → (∀ q, timeParam q ∈ J.box → timeParam q ∈ W → (q ∈ σ.total ↔ q ∈ T)) →
      ∀ p : σ.total, timeParam p.1 ∈ W → verticalTangent σ.total p.1 = verticalTangent T p.1 :=
    fun {W T} hW h p hp ↦ verticalTangent_eq_of_eventually (c := _root_.id)
      ((((J.isOpen_box.inter hW).preimage continuous_timeParam).eventually_mem
        (⟨hbox p, hp⟩ : timeParam p.1 ∈ J.box ∩ W)).mono fun q hq ↦ h q hq.1 hq.2)
  let φ : TangentField D σ.total :=
    { value := v
      continuous_value := hcont
      isAdmissible := fun p ↦ by
        rcases hcov (hbox p) with hp | hp
        · rw [hv₁ p hp, htan hU htot₁ p hp]
          exact v₁.isAdmissible ⟨p.1, (htot₁ _ (hbox p) hp).1 p.2⟩
        · rw [hv₂ p hp, htan hV htot₂ p hp]
          exact v₂.isAdmissible ⟨p.1, (htot₂ _ (hbox p) hp).1 p.2⟩ }
  exact ⟨⟨σ, φ⟩, hσ, fun p hp hpU ↦ ⟨fun e ↦ hσ₁ e p hp hpU, fun hq _ ↦ hv₁ ⟨p, hq⟩ hpU⟩,
    fun p hp hpV ↦ ⟨fun e ↦ hσ₂ e p hp hpV, fun hq _ ↦ hv₂ ⟨p, hq⟩ hpV⟩⟩

end Canon.Bordism.StructuredFamily
