import Canon.Lemmas.MainEquivalence.Vacuum.Proofs.CleanPoints

/-!
# Koszul complexes of a crystal with the vacuum covector

A field acts on a half-twisted crystal that the operators of the weighted coordinates of a chart
along exponentials meet cleanly. The Koszul complexes of these operators on the modules of the
crystal are exact in all degrees but one, and not all exact in this degree if the covector at the
origin, with the values of the character, belongs to the crystal.

## Main results

* `SatakeTheory.MainEquivalence.exists_hom_coordinates_eq`: the coordinates of the covector.
* `SatakeTheory.MainEquivalence.exactAt_weightedKoszul`
* `SatakeTheory.MainEquivalence.exists_not_exactAt_weightedKoszul`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry TensorProduct RightComodule
open DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint SatakeTheory.CoarseFunctor.Presentation

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
  {N : StableHomotopy (isStableCategory_halfTwisted L)} {K : Type u} [Field K] [Algebra k K]
  (α : K →ₐ[k] End ((ofHalfTwisted L).obj N))

section Point

variable [Algebra.FiniteType k H] {w : SquareRootPoint L}
  [Algebra.Smooth k ((squareRootGerbe L).p.obj w)]
  (hw : (squareRootGerbe L).HasInfinitesimalLifting w) {n : ℕ}
  {c : CoordinateSystem k ((squareRootGerbe L).p.obj w) (Fin n)}
  (W : c.differentialFrame.WeightedCoordinates k)
  {E : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (hE : IsField E.algebra)
  {ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) E} (q : w.point ⟶ E)

include hw hE in
/-- **The covector at the origin** of weighted coordinates, with the values of the character, in the
characteristic variety of a half-twisted crystal. -/
theorem exists_asIdeal_eq_origin (hq : ∀ i, q.map.hom (W.coord i) = 0)
    (hξ : ∀ i, ξ.coordinates c q i = algebraMap k E.algebra (W.value i)) (h : IsCovectorOf α ξ) :
    ∃ i : ℤ, letI := coefficientModule (chartAction α w i)
      ∃ P ∈ (c.differentialFrame.withCoefficients W.coeff_algebraMap K).characteristicPrimes
        ((chartModule w).obj (((ofHalfTwisted L).obj N)⟦i⟧)),
        P.asIdeal = (W.withCoefficients K).origin := by
  obtain ⟨N', hN, sq, hs, m, rfl⟩ := LanglandsSpectral.exists_squareRootPoint_push w q
  obtain ⟨K', _, _, f, χ, i, h⟩ := (isCovectorOf_iff α (P := ⟨E, N', hN, sq, hs⟩) hE hw c m ξ).1 h
  refine ⟨i, ?_⟩
  let := coefficientModule (chartAction α w i)
  refine (W.withCoefficients K).exists_asIdeal_eq_origin h (fun i ↦ ?_) fun i ↦ ?_
  · refine (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans ?_
    rw [map_one, one_mul]
    exact (congrArg f (hq i)).trans (map_zero f)
  · refine ((congrArg f (hξ i)).trans (f.commutes _)).trans (Eq.symm ?_)
    refine (congrArg _ (IsScalarTower.algebraMap_apply k K _ (W.value i)).symm).trans ?_
    exact AlgHom.commutes _ _

end Point

section Chart

variable [Algebra.FinitePresentation k H] {C : TwoChartCover X.hom}
  {T₀ : TwoChartTorsor H C.toTwoChartCurve k} {R : Type u} [CommRing R] [IsDomain R] [Algebra k R]
  [Algebra.Smooth k R] {d n : ℕ} {V : RootedChart L T₀ R d n} {v : Fin (d + n) → k}
  {hv : ∀ i, V.weights i ≠ 1 → v i = 0} {s : ℕ} {J : Fin s ↪ Fin (d + n)}
  (hJ : ∀ i : ℤ, letI := coefficientModule (chartAction α V.rootPoint i)
    ((V.rootWeighted v hv).withCoefficients K).IsClean (Finset.univ.map J)
      ((chartModule V.rootPoint).obj (((ofHalfTwisted L).obj N)⟦i⟧)))

include hJ in
/-- **The Koszul complexes of a crystal** on a chart along exponentials that the operators meet
cleanly are exact in all degrees but one. -/
theorem exactAt_weightedKoszul {i m : ℤ} (hm : m ≠ -s) :
    (weightedKoszul (V.rootWeighted v hv)
      ((chartModule V.rootPoint).obj (((ofHalfTwisted L).obj N)⟦i⟧))).ExactAt m := by
  let : Module ℚ ((chartModule V.rootPoint).obj (((ofHalfTwisted L).obj N)⟦i⟧)) :=
    Module.compHom _ ((algebraMap k (differentialOperators k
      ((squareRootGerbe L).p.obj V.rootPoint))).comp (algebraMap ℚ k))
  exact (exactAt_weightedKoszul_iff _ (iSup_eigenspace_chartModule hv _) (hJ i)).2 fun h ↦
    (hm (h.trans (by simp))).elim

variable [Algebra.Smooth k H] {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
  {f : Module.Dual k (Module.End k T₀.P)}
  (hfv : ∀ i κ, IsKodairaSpencer V.toOrigin (V.coordinates.deriv i) κ → f κ = v i)
  {τ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of k)).asOver (Spec (.of k)))} {q₀ : T₀.P₀.torsor.tot ⟶ τ.tot}
  {q₁ : T₀.P₁.torsor.tot ⟶ τ.tot} (hτ : IsRealisation τ T₀ q₀ q₁) {ξ : T₀.AdjointForm}
  (hξ : ∀ κ η, (∀ a, κ.1 a = -η a) → f η = ξ.toFun κ)

include hfv hξ in
omit [∀ (R : Type u) [CommRing R] [Algebra k R],
  HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] [IsDomain R]
  [Algebra.Smooth k R] in
/-- **The coordinates of a covector at the origin** of a chart are the values of its linear form on
the Kodaira–Spencer classes of the coordinate fields. -/
theorem exists_hom_coordinates_eq :
    ∃ u : V.rootPoint.point ⟶ (⟨.of k k, τ⟩ : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))),
      u.map.hom = V.origin ∧ ∀ j, (AdjointForm.covector (b := ⟨.of k k, τ⟩) (B := ⟨T₀, q₀, q₁, hτ⟩)
        ξ hμ).coordinates V.rootCoordinates u j = v j := by
  let b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨.of k k, τ⟩
  let B : Restriction C b := ⟨T₀, q₀, q₁, hτ⟩
  obtain ⟨p, hp⟩ := V.restriction.exists_hom_eq B (f := CommAlgCat.ofHom V.origin) V.toOrigin
  let u : V.rootPoint.point ⟶ b := ⟨CommAlgCat.ofHom V.origin, p⟩
  refine ⟨u, rfl, fun j ↦ ?_⟩
  obtain ⟨κ, hκ⟩ := exists_isKodairaSpencer hμ V.toOrigin (V.coordinates.deriv j)
  obtain ⟨κ', hκ'⟩ := HopfAlgebra.AffineTorsor.exists_vertical_eq (fun _ ↦ rfl)
    (neg_mem (isKodairaSpencer_iff.1 hκ).1)
  exact (ξ.covector_apply hμ (A := V.restriction) (g := u)
    (D := V.coordinates.tangentVector V.origin j) (hp ▸ hκ.isLiftDifference hκ')).trans
      ((hξ κ' κ hκ').symm.trans (hfv j κ hκ))

include hJ hfv hξ in
/-- **They are not all exact in this degree** if the covector at the origin belongs to the
crystal. -/
theorem exists_not_exactAt_weightedKoszul
    (h : IsCovectorOf α (AdjointForm.covector (b := ⟨.of k k, τ⟩) (B := ⟨T₀, q₀, q₁, hτ⟩) ξ hμ)) :
    ∃ i : ℤ, ¬ (weightedKoszul (V.rootWeighted v hv)
      ((chartModule V.rootPoint).obj (((ofHalfTwisted L).obj N)⟦i⟧))).ExactAt (-s) := by
  obtain ⟨u, hu, hξ'⟩ := exists_hom_coordinates_eq hμ hfv hτ hξ
  obtain ⟨i, P, hP, hP'⟩ := exists_asIdeal_eq_origin α (V.hasInfinitesimalLifting hμ)
    (V.rootWeighted v hv) (Field.toIsField k) u (fun j ↦ hu ▸ RingHom.mem_ker.1
      (V.ker_origin ▸ Ideal.subset_span ⟨j, rfl⟩)) hξ' h
  let : Module ℚ ((chartModule V.rootPoint).obj (((ofHalfTwisted L).obj N)⟦i⟧)) :=
    Module.compHom _ ((algebraMap k (differentialOperators k
      ((squareRootGerbe L).p.obj V.rootPoint))).comp (algebraMap ℚ k))
  exact ⟨i, fun h ↦ (exactAt_weightedKoszul_iff _ (iSup_eigenspace_chartModule hv _) (hJ i)).1 h
    (by simp) P hP hP'⟩

end Chart

end SatakeTheory.MainEquivalence
