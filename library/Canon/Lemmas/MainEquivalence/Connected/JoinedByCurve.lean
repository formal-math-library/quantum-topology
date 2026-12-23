import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ParabolicReduction
import Canon.Lemmas.MainEquivalence.Connected.ClassFamily
import Canon.Lemmas.MainEquivalence.Connected.CurveThroughPoints
import Canon.Lemmas.MainEquivalence.Connected.OpenIrreducible
import Canon.Lemmas.MainEquivalence.Separated.Coproduct
import Canon.MainEquivalence.CurveGenus
import Canon.MainEquivalence.IrreducibleCurve

/-!
# Irreducible local systems of one class are joined by a curve

On a curve of genus at least two the connections on a versal family of bundles form an irreducible
family. The irreducible members are an open set, and two of them lie on a smooth curve in it.

## Main results

* `ClassicalLanglands.Picard.TwoChartCover.exists_isFractionRing_genus_eq`: the field of fractions
  of the overlap of two charts.
* `ClassicalLanglands.LocalSystemPoint.joinedByCurve`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry CurveField HopfAlgebra SatakeTheory.MainEquivalence
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)

universe u

namespace ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- The functions on the overlap of two charts of a curve have a field of fractions of the genus of
the curve. -/
theorem Picard.TwoChartCover.exists_isFractionRing_genus_eq (C : TwoChartCover X.hom) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra k F) (_ : Algebra C.toTwoChartCurve.A F),
      IsScalarTower k C.toTwoChartCurve.A F ∧ IsFractionRing C.toTwoChartCurve.A F ∧
        genus k F = curveGenus X := by
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have : IsIntegral X.left := CurveBridge.isIntegral_of_connected X.hom
  have := C.nonempty_inf
  let _ := AlgebraicSet.functionFieldAlgebra X.hom
  have h : IsAffineOpen (C.U₀ ⊓ C.U₁) := C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t
  let _ : Algebra C.toTwoChartCurve.A X.left.functionField :=
    inferInstanceAs (Algebra Γ(X.left, C.U₀ ⊓ C.U₁) X.left.functionField)
  exact ⟨X.left.functionField, inferInstance, inferInstance, inferInstance,
    .of_algebraMap_eq fun c ↦ (CurveBridge.germToFunctionField_constants X.hom _ c).symm,
    functionField_isFractionRing_of_isAffineOpen X.left _ h, rfl⟩

namespace LocalSystemPoint

variable [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **Two irreducible local systems of one class** are joined by a curve. -/
theorem joinedByCurve (hH : IsReductive k H) [LieAlgebra.IsKilling k (PointDerivation k H)]
    (hX : 2 ≤ curveGenus X) {σ τ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (hσ : Function.Bijective (algebraMap k σ.toBunPoint.algebra))
    (hτ : Function.Bijective (algebraMap k τ.toBunPoint.algebra)) (hσ' : σ.IsIrreducible)
    (hτ' : τ.IsIrreducible) (h : σ.toBunPoint.SameClass τ.toBunPoint) : σ.JoinedByCurve τ := by
  have := hH.1
  obtain ⟨C, ⟨-, φ₀, hφ₀⟩, ⟨-, φ₁, hφ₁⟩, -⟩ :=
    LanglandsStatement.exists_coordinateChartCover (X := X)
  obtain ⟨E, hE₀, hE₁⟩ := LanglandsSpectral.exists_dualFields C.toTwoChartCurve φ₀ φ₁ hφ₀ hφ₁
  have hE : E.IsDual := ⟨⟨φ₀, hφ₀, hE₀⟩, ⟨φ₁, hφ₁, hE₁⟩⟩
  -- the two local systems over `k` itself
  let ρ : Fin 2 → LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ![σ, τ]
  have hρ : ∀ i, Function.Bijective (algebraMap k (ρ i).toBunPoint.algebra) :=
    Fin.forall_fin_two.2 ⟨hσ, hτ⟩
  have hρ' : ∀ i, (ρ i).IsIrreducible := Fin.forall_fin_two.2 ⟨hσ', hτ'⟩
  let j (i : Fin 2) : (ρ i).toBunPoint.algebra ≃ₐ[k] k :=
    (AlgEquiv.ofBijective (Algebra.ofId k _) (hρ i)).symm
  choose P c m hm using fun i ↦
    (⟨_, LanglandsSpectral.exists_baseChange_hom (ρ i) (CommAlgCat.ofHom (j i).toAlgHom)⟩ :
      ∃ P c, ∃ m : ρ i ⟶ ⟨⟨.of k k, P⟩, c⟩, m.toBunHom.map = CommAlgCat.ofHom (j i).toAlgHom)
  let ρ₀ (i : Fin 2) : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) :=
    ⟨⟨.of k k, P i⟩, c i⟩
  have n (i : Fin 2) : Nonempty (ρ₀ i ⟶ ρ i) := by
    obtain ⟨χ, -, -⟩ := exists_comp_eq (m i) (𝟙 (ρ i)) .refl (j i) (AlgHom.id k k) fun a ↦
      DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hm i)).symm a
    exact ⟨χ⟩
  -- a versal family with connection that contains both
  let W (i : Fin 2) : Restriction C (ρ₀ i).toBunPoint := restriction C _
  choose K hK using fun i ↦ MainEquivalence.exists_isConnectionOf E (W i) (c i)
  obtain ⟨w, _, _, hw, ⟨g₀⟩, ⟨g₁⟩⟩ :=
    (h : (ρ 0).toBunPoint.SameClass (ρ 1).toBunPoint).exists_isVersalFamily C hH hσ
  have g : ∀ i, Nonempty (w ⟶ (ρ₀ i).toBunPoint) :=
    Fin.forall_fin_two.2 ⟨⟨g₀ ≫ (m 0).toBunHom⟩, ⟨g₁ ≫ (m 1).toBunHom⟩⟩
  obtain ⟨F₀, _, _, _, _, _, hF₀⟩ := C.exists_isFractionRing_genus_eq
  obtain ⟨B, _, _, _, _, T', K', b, f, hf⟩ := hw.exists_family_connection (F₀ := F₀) hH (hF₀ ▸ hX)
    hE₀ hE₁ (fun i ↦ (restriction C w).hom (W i) (g i).some) K
  obtain ⟨Q, c', q₀, q₁, hq, hc'⟩ := MainEquivalence.exists_isConnectionOf_mk hE (R := .of k B) K'
  let A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨⟨.of k B, Q⟩, c'⟩
  have l (i : Fin 2) : ∃ l : A ⟶ ρ₀ i, l.toBunHom.map = CommAlgCat.ofHom (b i) := by
    obtain ⟨l, hl, -⟩ := MainEquivalence.exists_hom_of_isHorizontal (σ := A)
      (τ := ρ₀ i) (W := ⟨T', q₀, q₁, hq⟩) (W' := W i) hc' (hK i) hE
      (f := CommAlgCat.ofHom (b i)) (φ := f i) (hf i)
    exact ⟨l, hl⟩
  choose l hl using l
  -- a curve of irreducible members
  have : Algebra.FiniteType k A.toBunPoint.algebra := ‹Algebra.FiniteType k B›
  obtain ⟨U, hU⟩ := exists_opens_isIrreducible hH A
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 U.isOpen.isClosed_compl
  have hI' (p : PrimeSpectrum B) : p ∈ U ↔ ¬ I ≤ p.asIdeal := by
    rw [← SetLike.mem_coe, ← compl_compl (U : Set (PrimeSpectrum B)), hI]
    rfl
  have hb (i : Fin 2) : ¬ I ≤ RingHom.ker (b i) := by
    have h := (hU _ (l i)).2 (Field.toIsField k) ((hρ' i).of_hom (m i)) ⊥
    rw [hl] at h
    exact fun h' ↦ (hI' _).1 h h'
  obtain ⟨S, _, _, _, _, t, δ, φ, y, hδ, hφ, hy⟩ := MainEquivalence.exists_curve_derivation hb
  obtain ⟨P', c₁, a, ha⟩ : ∃ P' c₁, ∃ a : A ⟶ ⟨⟨.of k S, P'⟩, c₁⟩,
      a.toBunHom.map = CommAlgCat.ofHom φ := ⟨_, LanglandsSpectral.exists_baseChange_hom A _⟩
  have hirr := (hU _ a).1 fun p ↦ (hI' _).2 fun h' ↦ p.2.ne_top (top_unique (hφ ▸
    Ideal.map_le_iff_le_comap.2 (by
      rw [ha] at h'
      exact h')))
  have v (i : Fin 2) : Nonempty ((⟨⟨.of k S, P'⟩, c₁⟩ : LocalSystemPoint X _) ⟶ ρ i) := by
    obtain ⟨χ, -⟩ := exists_comp_eq a (l i) .refl .refl (y i) fun x ↦ by
      rw [ha, hl]
      exact (DFunLike.congr_fun (hy i) x).symm
    exact (n i).map (χ ≫ ·)
  exact ⟨hσ, hτ, ⟨⟨.of k S, P'⟩, c₁⟩, t, δ, ‹_›, ‹_›, hδ, hirr, v 0, v 1⟩

end LocalSystemPoint

end ClassicalLanglands
