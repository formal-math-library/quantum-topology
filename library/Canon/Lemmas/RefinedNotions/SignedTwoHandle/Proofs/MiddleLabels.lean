/-
Labels between two exchanges of circles in a row.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CornerComposites
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.LabelSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.PointLabels
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.Proofs.TorsionSettings
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Proofs.ProductDegree

/-!
# Labels between two exchanges in a row

A rectangle of four families of circles is cut into two triangles, with torsion generators of the
last three families in two corners.  When the windings that the first and the third family have in
common come from those that the second or the fourth one has, too, the labels at the ends determine
the label in the middle.  So on an admissible multi-diagram the generators with one label are a
setting for the associativity of signed triangles, if the labels agree, and there are no such
triangles otherwise.

## Main results

* `RefinedNotions.apply_eq_of_triClass`: the labels of the corners of a triangle.
* `RefinedNotions.isRectangleSetting_labelGenerators`: labels that agree.
* `RefinedNotions.exists_label_between`: a label in the middle that agrees with those at the ends.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerTheory.AbsoluteGrading (circleSum)
open FurtherProofs.InvolutiveCobordism (isAttachingFamily_curve)
open FurtherProofs.FloerNaturality Bruschlinsky RefinedNotions.SignedNaturality

noncomputable section

namespace RefinedNotions

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l o : Fin N} {κ κ' κ'' : H1 D.Surface}

/-- **Each generator has a label.** -/
theorem exists_mem_labelGenerators (hk : D.k = 1) (m : Fin D.k) (hij : i ≠ j)
    (x : D.Generator i j) : ∃ κ, x ∈ labelGenerators D m κ i j := by
  have := D.isOfType.compactSpace
  have : Nonempty D.Surface := ⟨D.w m⟩
  have hg : D.genus = D.d := by have := D.d_add_one; omega
  exact exists_hasLabel (hg ▸ D.isOfType)
    (isAttachingFamily_curve hk m i)
    (isAttachingFamily_curve hk m j) (D.transverse i j hij) x.2

/-- **Labels of the first and the last corner** of a triangle with torsion generators of the upper
circles agree on the windings that all three families have in common. -/
theorem apply_eq_of_triClass (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {x : D.Generator i j}
    {y : D.Generator j l} {v : D.Generator i l} (hx : x ∈ labelGenerators D m κ i j)
    (hy : y ∈ torsionGenerators D m j l) (hv : v ∈ labelGenerators D m κ' i l)
    (ψ : D.TriClass x y v) {L : H1 D.Surface →ₗ[ℤ] ℤ} (hi : L ∈ familySpan D i)
    (hj : L ∈ familySpan D j) (hl : L ∈ familySpan D l) : L κ = L κ' :=
  HasLabel.apply_eq D.isOfType (by have := D.d_add_one; have := D.d_pos; have := m.pos; omega)
    (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.isCurveFamily_curve l)
    (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil)
    (fun k => (D.curve_isSmoothEmbedding i k).isEmbedding)
    (fun k => (D.curve_isSmoothEmbedding j k).isEmbedding)
    (fun k => (D.curve_isSmoothEmbedding l k).isEmbedding)
    (D.w_notMem_circle' m i) (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) hy ψ hx hv hi hj hl

/-- **Labels that agree** are a setting for the associativity of signed triangles. -/
theorem isRectangleSetting_labelGenerators (hk : D.k = 1) (hD : D.IsAdmissible) (hij : i ≠ j)
    (hjl : j ≠ l) (hlo : l ≠ o) (hil : i ≠ l) (hjo : j ≠ o) (hio : i ≠ o)
    (hspan : familySpan D i ⊓ familySpan D l ≤ familySpan D i ⊓ familySpan D l ⊓ familySpan D j ⊔
      familySpan D i ⊓ familySpan D l ⊓ familySpan D o)
    (hends : familySpan D j ⊓ familySpan D o ≤ familySpan D l)
    (h : ∀ L ∈ familySpan D i ⊓ familySpan D l ⊓ familySpan D j, L κ' = L κ)
    (h' : ∀ L ∈ familySpan D i ⊓ familySpan D l ⊓ familySpan D o, L κ' = L κ'') :
    IsRectangleSetting D (labelGenerators D m κ i j) (torsionGenerators D m j l)
      (torsionGenerators D m l o) (labelGenerators D m κ' i l) (torsionGenerators D m j o)
      (labelGenerators D m κ'' i o) where
  one := hk
  closed₁ := isClassClosed_labelGenerators
  closed₂ := isClassClosed_torsionGenerators m
  closed₃ := isClassClosed_torsionGenerators m
  closed := isClassClosed_labelGenerators
  mem {_ _ _ _ p} hx hy hz hv ψ ψ' := by
    obtain ⟨μ, hμ⟩ := exists_mem_labelGenerators hk m hil p
    refine labelGenerators_congr hil (fun L hL => ?_) ▸ hμ
    obtain ⟨A, hA, B, hB, rfl⟩ := Submodule.mem_sup.1 (hspan hL)
    rw [LinearMap.add_apply, LinearMap.add_apply, h A hA, h' B hB,
      apply_eq_of_triClass hij hjl hil hx hy hμ ψ hA.1.1 hA.2 hA.1.2,
      apply_eq_of_triClass hil hlo hio hμ hz hv ψ' hB.1.1 hB.1.2 hB.2]
  mem' {_ _ _ _ q} _ hy hz _ ψ _ := by
    rw [← labelGenerators_zero] at hy ⊢
    exact mem_labelGenerators_output hjl hlo hjo hz ψ hends hy
  antichain {x y z v} _ _ _ _ :=
    hasRectangleAntichain_of_isAdmissible hD hij hjl hlo hio x y z v

/-- **A label in the middle**: for labels at the ends that agree there is one that agrees with both,
when the windings of the first and the third family come from those that the second or the last one
has, too. -/
theorem exists_label_between (hk : D.k = 1) (m : Fin D.k)
    (hspan : familySpan D i ⊓ familySpan D l ≤ familySpan D i ⊓ familySpan D l ⊓ familySpan D j ⊔
      familySpan D i ⊓ familySpan D l ⊓ familySpan D o)
    (h : ∀ L ∈ familySpan D i ⊓ familySpan D j ⊓ familySpan D o, L κ = L κ'') :
    ∃ κ', (∀ L ∈ familySpan D i ⊓ familySpan D l ⊓ familySpan D j, L κ' = L κ) ∧
      ∀ L ∈ familySpan D i ⊓ familySpan D l ⊓ familySpan D o, L κ' = L κ'' := by
  have := D.isOfType.compactSpace
  have hg : D.genus = D.d := by have := D.d_add_one; omega
  have hi := isAttachingFamily_curve hk m i
  have key : ∀ L, ∃ n : ℤ, ∀ A ∈ familySpan D i ⊓ familySpan D l ⊓ familySpan D j,
      ∀ B ∈ familySpan D i ⊓ familySpan D l ⊓ familySpan D o, A + B = L → A κ + B κ'' = n := by
    intro L
    by_cases hL : ∃ A ∈ familySpan D i ⊓ familySpan D l ⊓ familySpan D j,
      ∃ B ∈ familySpan D i ⊓ familySpan D l ⊓ familySpan D o, A + B = L
    swap
    · exact ⟨0, fun A hA B hB e => (hL ⟨A, hA, B, hB, e⟩).elim⟩
    obtain ⟨A, hA, B, hB, rfl⟩ := hL
    refine ⟨A κ + B κ'', fun A' hA' B' hB' e => ?_⟩
    have e' : A' - A = B - B' := by rw [sub_eq_sub_iff_add_eq_add, e, add_comm]
    have h₁ := h (A' - A) ⟨⟨sub_mem hA'.1.1 hA.1.1, sub_mem hA'.2 hA.2⟩, e' ▸ sub_mem hB.2 hB'.2⟩
    rw [LinearMap.sub_apply, e', LinearMap.sub_apply] at h₁
    linarith
  choose f hf using key
  let s (p : Fin D.d → ℤ) := circleSum _ hi.isCurveFamily.continuous p
  have mem (p : Fin D.d → ℤ) : s p ∈ familySpan D i :=
    circleSum_mem_windingSpan (fun k => (hi.1 k).isEmbedding) p
  obtain ⟨κ', hκ'⟩ := exists_forall_circleSum_eq (c := fun p => f (s p)) (hg ▸ D.isOfType) hi
    (isAttachingFamily_curve hk m l) fun p q hp hq => by
      obtain ⟨A, hA, B, hB, e⟩ := Submodule.mem_sup.1 (hspan ⟨mem p, hp⟩)
      obtain ⟨A', hA', B', hB', e'⟩ := Submodule.mem_sup.1 (hspan ⟨mem q, hq⟩)
      have e₃ : s (p + q) = s p + s q := map_add
        (Fintype.linearCombination ℤ fun k => degree ⟨_, hi.isCurveFamily.continuous k⟩) p q
      rw [e₃, ← hf _ A hA B hB e, ← hf _ A' hA' B' hB' e', ← hf _ (A + A') (add_mem hA hA')
        (B + B') (add_mem hB hB') (by rw [← e, ← e']; abel), LinearMap.add_apply,
        LinearMap.add_apply]
      ring
  have hf' : ∀ L ∈ familySpan D i, L ∈ familySpan D l → L κ' = f L := fun L hL hL' => by
    obtain ⟨p, rfl⟩ := exists_circleSum_eq (fun k => (hi.1 k).isEmbedding) hL
    exact hκ' p hL'
  refine ⟨κ', fun L hL => ?_, fun L hL => ?_⟩
  · rw [hf' L hL.1.1 hL.1.2, ← hf L L hL 0 (zero_mem _) (add_zero L), LinearMap.zero_apply,
      add_zero]
  · rw [hf' L hL.1.1 hL.1.2, ← hf L 0 (zero_mem _) L hL (zero_add L), LinearMap.zero_apply,
      zero_add]

end RefinedNotions
