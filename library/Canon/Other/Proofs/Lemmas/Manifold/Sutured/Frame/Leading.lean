import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Basic

/-!
# The leading entries of the measure of a frame

The first five entries of the measure (labels, crossings of the squares, total index, deficits of
positive discs and of regions beside them) are those that drop along a sheet that does not die off
the discs of index zero. The rest only decide between frames in which these agree.

## Main definitions

* `Canon.Sutured.Frame.leading`, `Canon.Sutured.Frame.LeadingLT`

## Main results

* `Canon.Sutured.not_coreFamilyLT_self`, `Canon.Sutured.Frame.measureLT_of_leadingLT`
* `Canon.Sutured.Frame.leading_trans_of_label`
* `Canon.Sutured.Frame.measureLT_of_classRank`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- A family of cores is not below itself. -/
theorem not_coreFamilyLT_self {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {O : Set N} {S : Multiset (N → ℝ)} :
    ¬ CoreFamilyLT O S S := by
  rintro ⟨X, Y, Z, hZ, rfl, he, hstep⟩
  obtain rfl : Y = Z := add_left_cancel he
  have one : ∀ y z, CoreStep O y z → {x | 0 ≤ y x} ⊂ {x | 0 ≤ z x} := by
    rintro y z ⟨-, -, hsub, g, -, -, hno⟩
    obtain ⟨x, hx⟩ : {x | z x = 0}.Nonempty := nonempty_iff_ne_empty.2 fun h0 =>
      hno ⟨fun _ => 0, continuousOn_const, fun x hx => absurd hx (by rw [h0]; exact id)⟩
    exact ⟨fun w hw => (show 0 < z w from hsub hw).le, fun hle =>
      (show 0 < z x from hsub (hle (show 0 ≤ z x from le_of_eq hx.symm))).ne' hx⟩
  have key : ∀ y z, Relation.TransGen (CoreStep O) y z → {x | 0 ≤ y x} ⊂ {x | 0 ≤ z x} := by
    intro y z h
    induction h with
    | single h => exact one _ _ h
    | tail _ h ih => exact ih.trans (one _ _ h)
  classical
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hZ
  obtain ⟨m, hm, hmax⟩ := Finset.exists_maximalFor (fun y : N → ℝ => {x | 0 ≤ y x}) Y.toFinset
    ⟨z, Multiset.mem_toFinset.2 hz⟩
  obtain ⟨w, hw, hmw⟩ := hstep m (Multiset.mem_toFinset.1 hm)
  exact (key m w hmw).not_subset (hmax (Multiset.mem_toFinset.2 hw) (key m w hmw).subset)

namespace Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P P' : Piece N}

/-- The leading five entries of the measure. -/
def leading (F : Frame O P) : Multiset (N → ℝ) × ℕ × ℕ × ℕ × ℕ :=
  (Finset.univ.val.map F.label, F.collarIndex, F.total, F.total - F.posDiscs.ncard,
    2 * F.total - F.posRegions.ncard)

/-- The order of the leading entries. -/
def LeadingLT (O : Set N) :
    Multiset (N → ℝ) × ℕ × ℕ × ℕ × ℕ → Multiset (N → ℝ) × ℕ × ℕ × ℕ × ℕ → Prop :=
  Prod.Lex (CoreFamilyLT O) <| Prod.Lex (· < ·) <| Prod.Lex (· < ·) <| Prod.Lex (· < ·) (· < ·)

/-- A drop in the leading entries is a drop of the measure. -/
theorem measureLT_of_leadingLT {F : Frame O P} {F' : Frame O P'}
    (h : LeadingLT O F'.leading F.leading) : MeasureLT O F'.measure F.measure := by
  simp only [LeadingLT, leading, Prod.lex_def] at h
  simp only [MeasureLT, measure, Prod.lex_def]
  tauto

/-- With the same labels what is lower than a frame that is not higher is lower. -/
theorem leading_trans_of_label {P'' : Piece N} {F : Frame O P} {F' : Frame O P'}
    {F'' : Frame O P''}
    (hlab : Finset.univ.val.map F'.label = Finset.univ.val.map F.label)
    (hlab' : Finset.univ.val.map F''.label = Finset.univ.val.map F'.label)
    (h : Relation.ReflGen (LeadingLT O) F'.leading F.leading)
    (h' : Relation.ReflGen (LeadingLT O) F''.leading F'.leading) :
    Relation.ReflGen (LeadingLT O) F''.leading F.leading ∧
      (F''.leading = F.leading → F''.leading = F'.leading ∧ F'.leading = F.leading) := by
  rcases Relation.reflGen_iff _ _ _ |>.1 h with he | hlt
  · exact ⟨he ▸ h', fun h2 => ⟨h2.trans he, he.symm⟩⟩
  rcases Relation.reflGen_iff _ _ _ |>.1 h' with he' | hlt'
  · refine ⟨he' ▸ h, fun h2 => ⟨he'.symm, ?_⟩⟩
    rw [he', h2]
  simp only [LeadingLT, leading, Prod.lex_def, hlab', hlab, not_coreFamilyLT_self, false_or,
    true_and] at hlt hlt'
  refine ⟨.single ?_, fun h2 => ?_⟩
  · simp only [LeadingLT, leading, Prod.lex_def, hlab', hlab, not_coreFamilyLT_self, false_or,
      true_and]
    omega
  · simp only [leading, Prod.mk.injEq] at h2
    omega

/-- Where the leading entries are no higher, fewer classes, or as many classes and fewer that
vanish on the sutures, are a drop of the measure. -/
theorem measureLT_of_classRank {F : Frame O P} {F' : Frame O P'}
    (hle : Relation.ReflGen (LeadingLT O) F'.leading F.leading)
    (hr : P'.classRank ∅ < P.classRank ∅ ∨
      P'.classRank ∅ = P.classRank ∅ ∧ P'.classRank P'.sutures < P.classRank P.sutures) :
    MeasureLT O F'.measure F.measure := by
  rcases Relation.reflGen_iff _ _ _ |>.1 hle with he | hlt
  swap
  · exact measureLT_of_leadingLT hlt
  simp only [leading, Prod.mk.injEq] at he
  obtain ⟨e1, e2, e3, e4, e5⟩ := he
  simp only [MeasureLT, measure, Prod.lex_def]
  tauto

end Frame

end Canon.Sutured

end
