import Canon.Lemmas.ClassicalLanglands.DiscSubtuple
import Canon.Lemmas.MainEquivalence.Zeros.SectionIdeal
import Canon.Lemmas.MainEquivalence.Zeros.ZerosScheme

/-!
# Orderings of the zeros of a section

The orderings of the zeros of a section of a line on `X × S` are the points of a finite scheme over
`S`. The permutations act on it, and transitively on its fibres at geometric points.

## Main result

* `MainEquivalence.SectionOfLine.exists_orderedZeros`, and for an inverse image of a section
  `MainEquivalence.SectionOfLine.exists_orderedZeros_pullback`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands

namespace MainEquivalence

variable {k : Type u} [Field k] {X S S' : Over (Spec (CommRingCat.of k))}

/-- The ideal of the graphs of a tuple does not depend on the order. -/
theorem graphsIdeal_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (x : κ → (S ⟶ X)) : graphsIdeal (x ∘ e) = graphsIdeal x :=
  Fintype.prod_equiv e _ _ fun _ ↦ rfl

/-- The ideal of an inverse image of a section. -/
theorem SectionOfLine.comap_comap_pullback {L : SchemeTorsor (lineUnits k) (X ⊗ S)}
    {s : SectionOfLine L} {J : (X ⊗ S).left.IdealSheafData}
    (hJ : J.comap L.proj.left = (lineZero k).comap s.toFun.left) (a : S' ⟶ S) :
    (J.comap (X ◁ a).left).comap (L.pullback (X ◁ a)).proj.left =
      (lineZero k).comap (s.pullback (X ◁ a)).toFun.left := by
  rw [SectionOfLine.pullback, Over.comp_left, Scheme.IdealSheafData.comap_comp, ← hJ,
    ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, ← Over.comp_left,
    ← Over.comp_left, L.pullbackFst_proj]

/-- The zeros of the inverse images of a section, from its ideal. -/
theorem SectionOfLine.hasZeros_pullback_iff {L : SchemeTorsor (lineUnits k) (X ⊗ S)}
    {s : SectionOfLine L} {J : (X ⊗ S).left.IdealSheafData}
    (hJ : J.comap L.proj.left = (lineZero k).comap s.toFun.left) {ι : Type*} [Fintype ι]
    {a : S' ⟶ S} {x : ι → (S' ⟶ X)} :
    (s.pullback (X ◁ a)).HasZeros x ↔ J.comap (X ◁ a).left = graphsIdeal x := by
  have := (L.pullback (X ◁ a)).flat
  have := (L.pullback (X ◁ a)).surjective
  rw [HasZeros, ← comap_comap_pullback hJ]
  exact ⟨fun h ↦ (Scheme.IdealSheafData.eq_of_comap_eq _ h).symm, fun h ↦ h ▸ rfl⟩

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- Over an integral base the points of a tuple are known, up to their order, from the ideal of
their graphs. -/
theorem exists_perm_of_graphsIdeal_eq [IsIntegral S.left] {m : ℕ} {x y : Fin m → (S ⟶ X)}
    (h : graphsIdeal x = graphsIdeal y) : ∃ w : Equiv.Perm (Fin m), ∀ i, x (w i) = y i := by
  induction m with
  | zero => exact ⟨1, fun i ↦ i.elim0⟩
  | succ m ih =>
    have h₀ (z : Fin (m + 1) → (S ⟶ X)) : graphsIdeal z =
        graphsIdeal (fun _ : Unit ↦ z 0) * graphsIdeal fun i : Fin m ↦ z i.succ := by
      simp [graphsIdeal, Fin.prod_univ_succ]
    obtain ⟨j, hj⟩ := exists_eq_of_graphsIdeal_le x (y := y 0) <|
      h.trans_le <| (graphsIdeal_le_ker y 0).trans_eq (by simp [graphsIdeal])
    have hz₀ : (x ∘ Equiv.swap 0 j) 0 = y 0 := by simp [hj]
    rw [← graphsIdeal_comp_equiv (Equiv.swap 0 j) x, h₀ (x ∘ _), h₀ y, hz₀] at h
    obtain ⟨w, hw⟩ := ih (eq_of_graphsIdeal_mul_eq _ h)
    refine ⟨Equiv.swap 0 j * Equiv.Perm.decomposeFin.symm (0, w), fun i ↦ ?_⟩
    induction i using Fin.cases with
    | zero => simpa using hj
    | succ i => exact (congrArg x (by simp)).trans (hw i)

/-- **Orderings of the zeros of a section.** -/
theorem SectionOfLine.exists_orderedZeros {L : SchemeTorsor (lineUnits k) (X ⊗ S)}
    (s : SectionOfLine L) {ι : Type*} [Fintype ι]
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ S),
        ∃ x : ι → (_ ⟶ X), (s.pullback (X ◁ y)).HasZeros x) :
    ∃ (T : Over (Spec (CommRingCat.of k))) (p : T ⟶ S) (x : ι → (T ⟶ X))
      (a : Equiv.Perm ι → (T ⟶ T)), IsFinite p.left ∧ (s.pullback (X ◁ p)).HasZeros x ∧
      (∀ {Q : Over (Spec (CommRingCat.of k))} (q : Q ⟶ S) (y : ι → (Q ⟶ X)),
        (s.pullback (X ◁ q)).HasZeros y → ∃! f : Q ⟶ T, f ≫ p = q ∧ ∀ i, f ≫ x i = y i) ∧
      (∀ v w, a v ≫ a w = a (v * w)) ∧ (∀ w, a w ≫ p = p) ∧ (∀ w i, a w ≫ x i = x (w i)) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
        (y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ S),
          ∃ z, z ≫ p = y ∧ ∀ z', z' ≫ p = y → ∃ w, z ≫ a w = z' := by
  obtain ⟨J, hJ, hs⟩ := s.exists_ideal
  let e := Fintype.equivFin ι
  obtain ⟨T, p, x, hp, hx, hT⟩ := exists_scheme_zeros hJ (m := Fintype.card ι) fun K _ _ _ y ↦ by
    obtain ⟨x, hx⟩ := h K y
    exact ⟨x ∘ e.symm, ((hasZeros_pullback_iff hs).1 hx).trans (graphsIdeal_comp_equiv _ _).symm⟩
  have hx' {Q : Over (Spec (CommRingCat.of k))} (f : Q ⟶ T) :
      J.comap (X ◁ (f ≫ p)).left = graphsIdeal fun i ↦ f ≫ x i := by
    rw [MonoidalCategory.whiskerLeft_comp, Over.comp_left, Scheme.IdealSheafData.comap_comp, hx]
    exact comap_graphsIdeal f x
  have hext {Q : Over (Spec (CommRingCat.of k))} {f g : Q ⟶ T} (hfg : f ≫ p = g ≫ p)
      (h : ∀ i, f ≫ x i = g ≫ x i) : f = g :=
    (hT Q _ _ (hx' f)).unique ⟨rfl, fun i ↦ rfl⟩ ⟨hfg.symm, fun i ↦ (h i).symm⟩
  choose a ha ha' using fun w : Equiv.Perm ι ↦ (hT T p (x ∘ e.symm.permCongr.symm w) <|
    hx.trans (graphsIdeal_comp_equiv _ _).symm).exists
  refine ⟨T, p, x ∘ e, a, hp, (hasZeros_pullback_iff hs).2 <|
    hx.trans (graphsIdeal_comp_equiv _ _).symm, fun q y hy ↦ ?_, fun v w ↦ hext ?_ fun i ↦ ?_, ha,
    fun w i ↦ ?_, fun K _ _ _ y ↦ ?_⟩
  · obtain ⟨f, ⟨hf, hf'⟩, -⟩ := hT _ q (y ∘ e.symm) <|
      ((hasZeros_pullback_iff hs).1 hy).trans (graphsIdeal_comp_equiv _ _).symm
    exact ⟨f, ⟨hf, fun i ↦ by simp [hf']⟩, fun g hg ↦ hext (hg.1.trans hf.symm) fun i ↦ by
      simpa [hf'] using hg.2 (e.symm i)⟩
  · simp [ha]
  · simp [ha']
  · simp [ha']
  obtain ⟨x₀, hx₀⟩ := h K y
  obtain ⟨z, rfl, -⟩ := (hT _ y (x₀ ∘ e.symm) <|
    ((hasZeros_pullback_iff hs).1 hx₀).trans (graphsIdeal_comp_equiv _ _).symm).exists
  refine ⟨z, rfl, fun z' hz' ↦ ?_⟩
  have : IsIntegral ((algSpec (.of k)).obj (op (.of k K))).left :=
    inferInstanceAs (IsIntegral (Spec (.of K)))
  obtain ⟨w, hw⟩ := exists_perm_of_graphsIdeal_eq ((hx' z).symm.trans (hz' ▸ hx' z'))
  exact ⟨e.symm.permCongr w, hext (by simp [ha, hz']) fun i ↦ by simp [ha', hw]⟩

/-- Orderings of the zeros of an inverse image of a section. -/
theorem SectionOfLine.exists_orderedZeros_pullback {L : SchemeTorsor (lineUnits k) (X ⊗ S)}
    (s : SectionOfLine L) (u : S' ⟶ S) {ι : Type*} [Fintype ι]
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (z : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ S'),
        ∃ x : ι → (_ ⟶ X), (s.pullback (X ◁ (z ≫ u))).HasZeros x) :
    ∃ (T : Over (Spec (CommRingCat.of k))) (p : T ⟶ S') (x : ι → (T ⟶ X))
      (a : Equiv.Perm ι → (T ⟶ T)), IsFinite p.left ∧ (s.pullback (X ◁ (p ≫ u))).HasZeros x ∧
      (∀ {Q : Over (Spec (CommRingCat.of k))} (q : Q ⟶ S') (y : ι → (Q ⟶ X)),
        (s.pullback (X ◁ (q ≫ u))).HasZeros y → ∃! f : Q ⟶ T, f ≫ p = q ∧ ∀ i, f ≫ x i = y i) ∧
      (∀ v w, a v ≫ a w = a (v * w)) ∧ (∀ w, a w ≫ p = p) ∧ (∀ w i, a w ≫ x i = x (w i)) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
        (z : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ S'),
          ∃ t, t ≫ p = z ∧ ∀ t', t' ≫ p = z → ∃ w, t ≫ a w = t' := by
  obtain ⟨J, -, hs⟩ := s.exists_ideal
  have key {Q : Over (Spec (CommRingCat.of k))} (q : Q ⟶ S') (y : ι → (Q ⟶ X)) :
      ((s.pullback (X ◁ u)).pullback (X ◁ q)).HasZeros y ↔
        (s.pullback (X ◁ (q ≫ u))).HasZeros y := by
    rw [hasZeros_pullback_iff (comap_comap_pullback hs u), hasZeros_pullback_iff hs,
      MonoidalCategory.whiskerLeft_comp, Over.comp_left, Scheme.IdealSheafData.comap_comp]
  simpa only [key] using (s.pullback (X ◁ u)).exists_orderedZeros (ι := ι) fun K _ _ _ z ↦
    (h K z).imp fun y ↦ (key z y).2

end MainEquivalence
