import Canon.Lemmas.MainEquivalence.DeepBundles.BoundedCharts
import Canon.Lemmas.MainEquivalence.DeepBundles.StratumCharts
import Canon.Lemmas.MainEquivalence.PrincipalSteps.DeepSteps
import Canon.Lemmas.MainEquivalence.PrincipalSteps.LocalCover
import Canon.Lemmas.MainEquivalence.Regular.ChartFunctions
import Canon.MainEquivalence.SplitTower

/-!
# The stack of bundles on a curve is the union of a split tower

The parts of a deep sequence of degrees are quasi-compact open parts of the stack of bundles under a
connected reductive group. Each of them adds the zero sections of contracting charts to the one
before.

## Main results

* `MainEquivalence.DeepSequence.exists_forall_isSplitStep`: one step.
* `MainEquivalence.exists_isSplitTower`: the tower.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry AlgebraicSet CurveField DerivedGeometry HopfAlgebra TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open PositiveGradedBialgebra SatakeTheory.Parabolic

namespace MainEquivalence

section Steps

variable {k H Λ ι Y : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {D : CellDatum k H ι Λ Y} [D.P.IsReduced] (R : RootDecomposition D.torus D.P) {b : D.P.Base}
  {n : b.support → ℕ} (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {F : Type u} [Field F]
  [Algebra k F] [IsCurveField k F] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ)
  {δ : ℕ} (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  {r : ℕ} {κ : Fin r → H} {χ : Fin r → Λ}
  (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))
  (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1)

include R hψ hδ hκ hκχ

/-- **Each part of a deep sequence** adds the zero sections of contracting charts. -/
theorem DeepSequence.exists_forall_isSplitStep {l : Set b.support → Λ →+ ℤ}
    (hl : ∀ J : Set b.support, (∀ j ∈ J, l J (D.P.root j) < 0) ∧ ∀ j ∉ J, l J (D.P.root j) = 0) :
    ∃ N : ℚ, ∀ (q : DeepSequence (CellDatum.weightMatrix V) N r) {r' : ℕ},
      (∀ m ∈ q.S, (bunStack X (leviGroup (innerAction D.torus) (l (q.J m)))).IsBoundedPart r'
        (D.degreePart b (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal _ (l (q.J m)))) C ψ
          (D.degreeSet V χ (genus k F) (q.J m) (q.θ m) (q.d m)))) →
      ∀ m, (bunStack X _).IsSplitStep r' (q.part V κ δ (genus k F) C m)
        (q.part V κ δ (genus k F) C (m + 1)) := by
  obtain ⟨N₀, h₀⟩ := exists_forall_not_part_iff V hκ (R.isReductive b) hψ hδ hκχ
  choose N hN using fun J ↦ CellDatum.exists_isSplitStep R V hψ hδ (hl J).1 (hl J).2 hκ hκχ
  obtain ⟨M, hM⟩ := Finite.bddAbove_range N
  refine ⟨max N₀ M, fun q r' hr' m ↦ ?_⟩
  have h (m) (hm : m ∈ q.S) (i) := max_le_iff.1 (q.deep m hm i)
  by_cases hm : m ∈ q.S
  · exact hN (q.J m) (q.θ m) (q.d m) (fun i ↦ (hM ⟨_, rfl⟩).trans (h m hm i).2) (hr' m hm)
      (q.isOpenPart_part V hκ m) (q.part_le_succ V m)
      (fun e h y f _ ↦ ⟨⟨m, hm, m.lt_succ_self⟩,
        (CellDatum.isOpenPart_hasDegreesLE V hκ _ _ _).of_hom f h⟩)
      fun e ↦ h₀ { q with deep := fun m hm i ↦ (h m hm i).1 } hm
  · refine ⟨q.part_le_succ V m, ∅, by simp, fun e _ h h' ↦ absurd (fun y f hy ↦ ?_) h', by simp⟩
    obtain ⟨⟨l, hl, hlm⟩, hly⟩ := h y f hy
    exact ⟨⟨l, hl, (Nat.lt_succ_iff_lt_or_eq.1 hlm).resolve_right fun h ↦ hm (h ▸ hl)⟩, hly⟩

end Steps

/-- **The stack of bundles on a curve is the union of a split tower.** -/
theorem exists_isSplitTower {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] :
    ∃ (N r : ℕ) (U : ℕ → ObjectProperty (BunPoint X ((Spec (.of H)).asOver (Spec (.of k))))),
      (bunStack X _).IsSplitTower N r U := by
  classical
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 ‹_›
  obtain ⟨C, _⟩ := ClassicalLanglands.Picard.exists_twoChartCover_isLocalRing X
  have hψ := SatakeTheory.MainEquivalence.isFunctionField_ofOverlap C
  obtain ⟨Λ, _, _, _, ⟨P⟩⟩ := hH.exists_pinning
  obtain ⟨ι, _, D, b, R, hD, -, -, _, -⟩ := P.toBorelTorus.exists_cellDatum hH
  rw [← hD] at R
  choose n V using fun i : b.support ↦ CellDatum.exists_fundamentalRep D R b i.2
  replace V i := (V i).some
  obtain ⟨r, κ, χ, hκ, hκχ, hχ₀, hχ₁, hχ⟩ := CellDatum.exists_characters (D := D) R
  have := isDedekindDomain_self_tensor k C.toTwoChartCurve.A₀
  have := isDedekindDomain_self_tensor k C.toTwoChartCurve.A₁
  have hδ₀ := (poleDivisor_spec hψ.transcendental).2.2
  have hδ := Int.toNat_of_nonneg hδ₀.le
  choose l hl using exists_leviCoweight b
  obtain ⟨N₁, h₁⟩ := DeepSequence.exists_forall_isSplitStep R V hψ hδ hκ hκχ hl
  obtain ⟨N₂, h₂⟩ := DeepSequence.exists_isPrincipalStep hH V hψ hδ hκ hκχ hχ
  obtain ⟨N₃, h₃⟩ := DeepSequence.exists_forall_exists_part V hκ hH hψ hδ hκχ
  obtain ⟨q, hfin⟩ := CellDatum.exists_deepSequence V (Int.pos_iff_toNat_pos.1 hδ₀) hχ hχ₀ hχ₁
    (max 0 (max N₁ (max N₂ N₃)))
  obtain ⟨r', hr'⟩ := q.exists_isBoundedPart R hψ V hδ hH hχ (le_max_left _ _) hfin hl
  have hq {N : ℚ} (hN : N ≤ max 0 (max N₁ (max N₂ N₃))) (m) (hm : m ∈ q.S) (i) :=
    hN.trans (q.deep m hm i)
  obtain ⟨N, hN⟩ := h₂ { q with deep := hq (by simp) } hfin
  exact ⟨N, r', q.part V κ _ (genus k _) C, fun m ↦ q.isOpenPart_part V hκ m,
    fun m ↦ q.isQuasiCompactPart_part V hκ hH hψ hδ hκχ hχ m,
    h₁ { q with deep := hq (by simp) } hr', hN, fun e he h ↦ by
      obtain ⟨l, -, hl, -⟩ := (q.part_iff V hκ he).1 h
      exact absurd hl (Nat.not_lt_zero l), h₃ { q with deep := hq (by simp) }⟩

end MainEquivalence

end
