import Canon.Lemmas.MainEquivalence.CurveBundle.BoundedDegrees

/-!
# The parts of a deep sequence of degrees

The bundles with one of the first bounds of a deep sequence form quasi-compact open parts of the
stack of bundles. They exhaust it. In terms of reduced Borel forms each part adds the bundles with
certain degrees.

## Main results

* `MainEquivalence.DeepSequence.isOpenPart_part`,
  `MainEquivalence.DeepSequence.isQuasiCompactPart_part`
* `MainEquivalence.DeepSequence.exists_forall_not_part_iff`: the bundles that a part adds.
* `MainEquivalence.DeepSequence.exists_forall_exists_part`: the parts exhaust the stack.
-/

noncomputable section

universe u

open AlgebraicGeometry AlgebraicSet CategoryTheory CurveField DerivedGeometry HopfAlgebra
open ClassicalLanglands ClassicalLanglands.BunG TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

namespace MainEquivalence.DeepSequence

variable {k H Λ : Type u} {ι Y : Type*} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [AddCommGroup Λ] [AddCommGroup Y]
  {D : CellDatum k H ι Λ Y} {b : D.P.Base} {n : b.support → ℕ}
  (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {δ r : ℕ} {κ : Fin r → H}
  (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a)) {g : ℕ}

/-- Each part contains the one before. -/
theorem part_le_succ {N : ℚ} (q : DeepSequence (CellDatum.weightMatrix V) N r) (m : ℕ) :
    q.part V κ δ g C m ≤ q.part V κ δ g C (m + 1) :=
  fun _ h y f hy ↦ (h y f hy).elim fun l hl ↦ ⟨⟨l, l.2.1, l.2.2.trans m.lt_succ_self⟩, hl⟩

variable [Finite ι]

include hκ

/-- The parts are open. -/
theorem isOpenPart_part {N : ℚ} (q : DeepSequence (CellDatum.weightMatrix V) N r) (m : ℕ) :
    (bunStack X _).IsOpenPart (q.part V κ δ g C m) :=
  ClassicalPrestack.isOpenPart_unionPart fun _ ↦ CellDatum.isOpenPart_hasDegreesLE V hκ _ _ _

/-- Over a field the parts consist of the bundles with one of the bounds. -/
theorem part_iff {N : ℚ} (q : DeepSequence (CellDatum.weightMatrix V) N r) {m : ℕ}
    {e : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (he : IsField e.algebra) :
    q.part V κ δ g C m e ↔
      ∃ l ∈ q.S, l < m ∧ D.HasDegreesLE V κ δ g (q.θ l) (q.d l) (restriction C e).family := by
  refine ⟨fun h ↦ ?_, fun ⟨l, hl, hlm, hle⟩ y f _ ↦ ⟨⟨l, hl, hlm⟩,
    (CellDatum.isOpenPart_hasDegreesLE V hκ _ _ _).of_hom f hle⟩⟩
  obtain ⟨⟨l, hl, hlm⟩, hle⟩ := h e (𝟙 e) he
  exact ⟨l, hl, hlm, hle⟩

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Module.Finite ℤ Λ] [D.P.IsReduced]
  (hH : IsReductive k H) {F : Type u} [Field F] [Algebra k F] [IsCurveField k F]
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ)
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k)))) {χ : Fin r → Λ}
  (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1)

include hH hψ hδ hκχ

/-- **The degrees of a bundle** decide which of the bounds of a deep sequence it satisfies. -/
theorem exists_forall_hasDegreesLE_iff :
    ∃ N : ℚ, ∀ (q : DeepSequence (CellDatum.weightMatrix V) N r)
      {e : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))},
      Function.Bijective (algebraMap k e.algebra) →
      ∃ (t : b.support → ℤ) (c : Fin r → ℤ), ∀ l ∈ q.S,
        (D.HasDegreesLE V κ δ (genus k F) (q.θ l) (q.d l) (restriction C e).family ↔
          t ≤ q.θ l ∧ c = q.d l) ∧
        (t ≤ q.θ l → ∀ i, ((restriction C e).family.LineDegreeLE (V i).c δ (genus k F)
          (q.θ l i - 1) ↔ t i ≤ q.θ l i - 1)) := by
  obtain ⟨N, hN⟩ := CellDatum.exists_forall_lineDegreeLE_iff (C := C.toTwoChartCurve) hψ hδ V
  refine ⟨N, fun q e he ↦ ?_⟩
  obtain ⟨T, s, β, hβ, hred, hT⟩ := CellDatum.exists_reducedForm hH V C hψ he
  refine ⟨fun i ↦ β.degree ((V i).weight 0), fun a ↦ β.degree (χ a), fun l hl ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hN (q.θ l) (q.deep l hl) T s β hβ hred
  refine ⟨?_, fun ht i ↦ (hT (V i).isComatrix _ _).symm.trans (h₂ ht i)⟩
  have h₃ : D.HasDegreesLE V κ δ (genus k F) (q.θ l) (q.d l) (restriction C e).family ↔
      D.HasDegreesLE V κ δ (genus k F) (q.θ l) (q.d l) T :=
    ⟨fun h ↦ ⟨fun i ↦ (hT (V i).isComatrix _ _).2 (h.weight_le i), fun a ↦ (hT (hκ a) _ _).2
      (h.character_le a), fun a ↦ (hT (hκ a).transpose_antipode _ _).2 (h.le_character a)⟩,
    fun h ↦ ⟨fun i ↦ (hT (V i).isComatrix _ _).1 (h.weight_le i), fun a ↦ (hT (hκ a) _ _).1
      (h.character_le a), fun a ↦ (hT (hκ a).transpose_antipode _ _).1 (h.le_character a)⟩⟩
  rw [h₃, CellDatum.hasDegreesLE_iff V hψ hβ hδ hκ hκχ, h₁, funext_iff]
  rfl

/-- **The bundles that a part adds** to the one before have the bounds of its number, and no smaller
ones at the simple roots where the bound is reached. -/
theorem exists_forall_not_part_iff :
    ∃ N : ℚ, ∀ (q : DeepSequence (CellDatum.weightMatrix V) N r) {m : ℕ} (_ : m ∈ q.S)
      {e : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))},
      Function.Bijective (algebraMap k e.algebra) → q.part V κ δ (genus k F) C (m + 1) e →
      (¬ q.part V κ δ (genus k F) C m e ↔
        D.HasDegreesLE V κ δ (genus k F) (q.θ m) (q.d m) (restriction C e).family ∧
        ∀ j ∈ q.J m, ¬ (restriction C e).family.LineDegreeLE (V j).c δ (genus k F)
          (q.θ m j - 1)) := by
  obtain ⟨N, hN⟩ := exists_forall_hasDegreesLE_iff V hκ hH hψ hδ hκχ
  refine ⟨N, fun q m hm e he h ↦ ?_⟩
  obtain ⟨t, c, ht⟩ := hN q he
  have he' : IsField e.algebra := (RingEquiv.ofBijective _ he).symm.isField (Field.toIsField k)
  rw [q.part_iff V hκ he'] at h ⊢
  refine ⟨fun hU ↦ ?_, fun ⟨hWe, hJ⟩ ⟨l, hl, hlm, hle⟩ ↦ ?_⟩
  · obtain ⟨l, hl, hlm, hle⟩ := h
    obtain rfl : l = m := by
      by_contra hne
      exact hU ⟨l, hl, by omega, hle⟩
    obtain ⟨h₁, h₂⟩ := (ht l hl).1.1 hle
    have h₃ := (q.forall_not_le_iff l hl t h₁).1 fun i hi hil hd hti ↦
      hU ⟨i, hi, hil, (ht i hi).1.2 ⟨hti, h₂.trans hd.symm⟩⟩
    refine ⟨hle, fun j hj h₄ ↦ ?_⟩
    have := ((ht l hl).2 h₁ j).1 h₄
    have := h₃ j hj
    omega
  · obtain ⟨h₁, h₂⟩ := (ht m hm).1.1 hWe
    obtain ⟨h₃, h₄⟩ := (ht l hl).1.1 hle
    refine (q.forall_not_le_iff m hm t h₁).2 (fun j hj ↦ le_antisymm (h₁ j) ?_) l hl hlm
      (h₄.symm.trans h₂) h₃
    by_contra h₅
    exact hJ j hj (((ht m hm).2 h₁ j).2 (by omega))

/-- **The parts of a deep sequence exhaust** the stack of bundles. -/
theorem exists_forall_exists_part :
    ∃ N : ℚ, ∀ (q : DeepSequence (CellDatum.weightMatrix V) N r)
      (e : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))),
      Algebra.FiniteType k e.algebra → ∃ m, q.part V κ δ (genus k F) C m e := by
  obtain ⟨N, hN⟩ := exists_forall_hasDegreesLE_iff V hκ hH hψ hδ hκχ
  refine ⟨N, fun q e he ↦ ?_⟩
  have : Algebra.FiniteType k ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj e) := he
  obtain ⟨s, hs⟩ := ClassicalPrestack.exists_finset_unionPart
    (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (U := fun (l : q.S) e ↦
      D.HasDegreesLE V κ δ (genus k F) (q.θ l) (q.d l) (restriction C e).family)
    (fun l ↦ CellDatum.isOpenPart_hasDegreesLE V hκ _ _ _) (x := e) fun y _ hy ↦ by
      obtain ⟨t, c, h⟩ := hN q hy
      obtain ⟨l, hl, hd, ht⟩ := q.exists_le t c
      exact ⟨⟨l, hl⟩, ((h l hl).1).2 ⟨ht, hd.symm⟩⟩
  refine ⟨s.sup Subtype.val + 1, fun y f hy ↦ ?_⟩
  obtain ⟨⟨l, hl⟩, hly⟩ := hs y f hy
  exact ⟨⟨l, l.2, Nat.lt_succ_of_le (Finset.le_sup (f := Subtype.val) hl)⟩, hly⟩

/-- The parts are quasi-compact. -/
theorem isQuasiCompactPart_part [Module.Free ℤ Λ] (hχ : ∀ x : Λ, ∃ N : ℕ, 0 < N ∧
      N • x ∈ AddSubgroup.closure (Set.range D.P.root ∪ Set.range χ)) {N : ℚ}
    (q : DeepSequence (CellDatum.weightMatrix V) N r) (m : ℕ) :
    (bunStack X _).IsQuasiCompactPart (q.part V κ δ (genus k F) C m) :=
  have : Finite {l // l ∈ q.S ∧ l < m} := (Set.finite_Iio m).subset fun _ hl ↦ hl.2
  ClassicalPrestack.isQuasiCompactPart_unionPart
    (fun _ ↦ CellDatum.isOpenPart_hasDegreesLE V hκ _ _ _)
    fun _ ↦ CellDatum.isQuasiCompactPart_hasDegreesLE V hκ hH hψ hδ hκχ hχ _ _

end MainEquivalence.DeepSequence

end
